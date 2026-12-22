module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator

/-!
# A finite test of two sieve summaries

A prime start p is counted in (4096, 8192] even if its partner p+2
would lie beyond the upper endpoint. The two filters use exponents
1/4 and 3/11. Jointly the retained measurements guarantee 65 pairs.
Direct counting, kept separate, gives 70 pairs.
-/

@[expose] public section

namespace ShiftParity
open ArithmeticFunction
noncomputable section
variable {n k : ℕ}

def rough (k n : ℕ) := n < n.minFac^k

theorem countLimit (a : 2 ≤ n) (v : rough k n) : cardFactors n < k := by
  have u : n.minFac ^ cardFactors n ≤ n := by
    rw [cardFactors_apply]
    have h := List.pow_length_le_prod n.primeFactorsList n.minFac (by
      intro p b
      obtain ⟨pr,d⟩ := (Nat.mem_primeFactorsList (by omega : n ≠ 0)).mp b
      exact Nat.minFac_le_of_dvd pr.two_le d)
    rwa [Nat.prod_primeFactorsList (by omega : n ≠ 0)] at h
  by_contra! h
  exact Nat.not_le.mpr v ((Nat.pow_le_pow_right
    (Nat.minFac_prime (by omega : n ≠ 1)).pos h).trans u)

end
end ShiftParity

namespace ShiftTest
open Classical ArithmeticFunction Finset
noncomputable section
variable {X p n m : ℕ}

def band (X : ℕ) := Ioc X (2*X)
def primes (X : ℕ) := (band X).filter Nat.Prime
def passes (X p : ℕ) := 2*X+2 < (p+2).minFac^4
def Twins (p : ℕ) := p.Prime ∧ (p+2).Prime
def T (X : ℕ) := ((band X).filter Twins).card

/-- Keep exactly the integers whose prime divisors exceed (2X+2)^(1/4). -/
def clean (X n : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ n → 2*X+2 < q^4
def semiRows (X : ℕ) :=
  (primes X).filter fun p => clean X (p+2) ∧ cardFactors (p+2) = 2

def closeFactors (n : ℕ) : Prop := n ^ 99 ≤ n.minFac ^ 200

def nearCount (X : ℕ) := ((semiRows X).filter fun p => closeFactors (p+2)).card

theorem inside : p ∈ band X ↔ X < p ∧ p ≤ 2*X := mem_Ioc
theorem byLeast (h : 2 ≤ n) : clean X n ↔ passes X (n-2) := by
  rw [passes, Nat.sub_add_cancel h]
  refine ⟨fun u => u _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _),?_⟩
  intro a q pr v
  exact a.trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd pr.two_le v) _)

theorem atShift : clean X (p+2) ↔ passes X p := by
  simpa using (byLeast (X:=X) (n:=p+2) (by omega))


end
end ShiftTest

namespace Calculator.Nested
open ShiftTest Finset ArithmeticFunction
open Classical
noncomputable section

structure Cut where
  u : ℕ
  v : ℕ
  pos : 0 < u
  lo : v ≤ 4*u
  hi : 3*u ≤ v

def base : Cut := ⟨1,4,by decide,by decide,by decide⟩

def keep (c : Cut) (X p : ℕ) := (2*X+2)^c.u < (p+2).minFac^c.v
def rows (c : Cut) (X : ℕ) := (primes X).filter (keep c X)
def count (c : Cut) (X : ℕ) (i : ℕ) :=
  ((rows c X).filter fun p => cardFactors (p+2) = i).card
def pool (c : Cut) (X : ℕ) :=
  ((rows c X).filter fun p => cardFactors (p+2) ≠ 3).card
def close (c : Cut) (X : ℕ) :=
  ((rows c X).filter fun p => cardFactors (p+2) = 2 ∧ closeFactors (p+2)).card
def far (c : Cut) (X : ℕ) :=
  ((rows c X).filter fun p => cardFactors (p+2) = 2 ∧ ¬closeFactors (p+2)).card

def before (a b : Cut) := a.u*b.v ≤ b.u*a.v

theorem ordered {a b : Cut} (ab : before a b) (X p : ℕ) (ok : keep b X p) :
    keep a X p := by
  have av : 0 < a.v := by have := a.hi; have := a.pos; omega
  have bv : 0 < b.v := by have := b.hi; have := b.pos; omega
  unfold keep at *
  apply (Nat.pow_lt_pow_iff_left bv.ne').mp
  rw [←pow_mul,←pow_mul,mul_comm a.v]
  refine lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : 0 < 2*X+2) ab) ?_
  rw [pow_mul,pow_mul]
  exact Nat.pow_lt_pow_left ok av.ne'

theorem antitone {a b : Cut} (ab : before a b) (X : ℕ) : rows b X ⊆ rows a X :=
  fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, ordered ab X p (mem_filter.mp hp).2⟩

theorem passed {c : Cut} {X p : ℕ} (hp : p ∈ rows c X) : passes X p := by
  have earlier : before base c := by simpa [before,base,mul_comm] using c.lo
  simpa [keep,base,passes] using ordered earlier X p (mem_filter.mp hp).2

theorem above {c : Cut} {X p : ℕ} (a : 2*X+2 < (p+2).minFac^3) : keep c X p := by
  have one := (Nat.minFac_prime (by omega : p+2 ≠ 1)).pos
  unfold keep
  have h := Nat.pow_lt_pow_left a c.pos.ne'
  rw [←pow_mul] at h
  exact h.trans_le (Nat.pow_le_pow_right one c.hi)

theorem keep_prime {X p : ℕ} (c : Cut) (inside : X < p) (a : (p+2).Prime) :
    keep c X p := by
  apply above
  rw [a.minFac_eq]
  exact (by nlinarith : 2*X+2 ≤ (p+2)^2).trans_lt (Nat.pow_lt_pow_right a.one_lt (by decide))

theorem keep_near {X p : ℕ} (c : Cut) (big : 5 ≤ X) (inside : X < p)
    (a : closeFactors (p+2)) : keep c X p := by
  apply above
  apply (Nat.pow_lt_pow_iff_left (by decide : (200:ℕ) ≠ 0)).mp
  calc
    (2*X+2)^200 ≤ (2*(p+2))^200 := Nat.pow_le_pow_left (by omega) _
    _ < (p+2)^97 * (p+2)^200 := by
      rw [mul_pow]
      exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide : (2:ℕ)^200 < 8^97)
        (Nat.pow_le_pow_left (by omega) _)) (by positivity)
    _ = ((p+2)^99)^3 := by rw [←pow_add,←pow_mul]
    _ ≤ ((p+2).minFac^200)^3 := Nat.pow_le_pow_left a 3
    _ = ((p+2).minFac^3)^200 := by rw [←pow_mul,←pow_mul]

theorem common {X : ℕ} (big : 5 ≤ X) (c : Cut) : close c X = nearCount X := by
  unfold close nearCount
  congr 1
  ext p
  simp only [rows,semiRows,mem_filter,atShift]
  constructor
  · rintro ⟨⟨v,k⟩,a,z⟩
    exact ⟨⟨v,passed (c:=c) (mem_filter.mpr ⟨v,k⟩),a⟩,z⟩
  · rintro ⟨⟨v,_,a⟩,z⟩
    exact ⟨⟨v,keep_near c big (inside.mp (mem_filter.mp v).1).1 z⟩,a,z⟩

theorem triple_mono {a b : Cut} (ab : before a b) (X : ℕ) :
    count b X 3 ≤ count a X 3 := by
  apply card_le_card
  intro p hp
  exact mem_filter.mpr ⟨antitone ab X (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩

theorem pool_mono {a b : Cut} (ab : before a b) (X : ℕ) :
    pool b X ≤ pool a X := by
  apply card_le_card
  intro p hp
  exact mem_filter.mpr ⟨antitone ab X (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩

theorem decompose (c : Cut) (X : ℕ) : pool c X + count c X 3 = (rows c X).card := by
  rw [add_comm]
  exact card_filter_add_card_filter_not (s:=rows c X) (fun p => cardFactors (p+2) = 3)

theorem one_eq (c : Cut) (X : ℕ) : count c X 1 = T X := by
  unfold count T
  congr 1
  ext p
  simp only [rows,primes,mem_filter,cardFactors_eq_one_iff_prime,Twins]
  exact ⟨fun ⟨⟨⟨a,b⟩,_⟩,d⟩ => ⟨a,b,d⟩,
    fun ⟨a,b,d⟩ => ⟨⟨⟨a,b⟩,keep_prime c (inside.mp a).1 d⟩,d⟩⟩

theorem choices {p X : ℕ} {c : Cut} (hp : p ∈ rows c X) :
    cardFactors (p+2) = 1 ∨ cardFactors (p+2) = 2 ∨ cardFactors (p+2) = 3 := by
  have hi := (inside.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  have small := ShiftParity.countLimit (n:=p+2) (k:=4) (by omega)
      ((by omega : p+2 ≤ 2*X+2).trans_lt (passed hp))
  have pos := cardFactors_pos_iff_one_lt.mpr (by omega : 1 < p+2)
  omega

theorem split_pool {X : ℕ} (big : 5 ≤ X) (c : Cut) :
    T X + nearCount X + far c X = pool c X := by
  rw [← common big c,← one_eq c]
  have point (p : ℕ) (hp : p ∈ rows c X) :
      (if cardFactors (p+2) = 1 then 1 else 0) +
      (if cardFactors (p+2) = 2 ∧ closeFactors (p+2) then 1 else 0) +
      (if cardFactors (p+2) = 2 ∧ ¬closeFactors (p+2) then 1 else 0) =
      (if cardFactors (p+2) ≠ 3 then (1:ℕ) else 0) := by
    rcases choices hp with h|h|h <;> by_cases y : closeFactors (p+2) <;> simp [h,y]
  have s := sum_congr (s₁:=rows c X) rfl point
  simp only [sum_add_distrib,sum_boole,Nat.cast_id] at s
  exact s


end
end Calculator.Nested


/-! Two summaries of a finite interval. The joint bound is obtained
before the comparison to the exact twin count. No native compilation. -/
namespace Calculator.Measured
open ShiftTest Finset ArithmeticFunction Nested
set_option maxRecDepth 30000
set_option maxHeartbeats 640000

def primeB (p : ℕ) : Bool := decide (2 ≤ p) && decide (p.minFac = p)
def twoB (n : ℕ) := primeB (n/n.minFac)
def keepB (c : Cut) (x : ℕ) :=
  (Ioc x (2*x)).filter fun p => primeB p ∧ (2*x+2)^c.u < (p+2).minFac^c.v
def nearB (c : Cut) (x : ℕ) :=
  (keepB c x).filter fun p => twoB (p+2) ∧ (p+2)^99 ≤ (p+2).minFac^200
def farB (c : Cut) (x : ℕ) :=
  (keepB c x).filter fun p => twoB (p+2) ∧ ¬(p+2)^99 ≤ (p+2).minFac^200
def goodB (c : Cut) (x : ℕ) :=
  (keepB c x).filter fun p => twoB (p+2) ∨ primeB (p+2)
def observed (x : ℕ) := (Ioc x (2*x)).filter fun p => primeB p ∧ primeB (p+2)
def upper : Cut := ⟨3,11,by decide,by decide,by decide⟩

theorem prime_iff (p : ℕ) : primeB p ↔ p.Prime := by
  simp [primeB,Nat.prime_def_minFac]

theorem two_iff (p : ℕ) : twoB (p+2) ↔ cardFactors (p+2) = 2 := by
  rw [twoB,prime_iff,← cardFactors_eq_one_iff_prime]
  let n := p+2
  have h : n.minFac.Prime := Nat.minFac_prime (by unfold n; omega)
  have e : n.minFac * (n/n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have g : n/n.minFac ≠ 0 := by
    intro f
    rw [f,mul_zero] at e
    unfold n at e
    omega
  have u := cardFactors_mul h.ne_zero g
  rw [e,cardFactors_apply_prime h] at u
  change cardFactors (n/n.minFac) = 1 ↔ cardFactors n = 2
  omega

theorem kept (c : Cut) (x : ℕ) : keepB c x = rows c x := by
  ext p
  simp only [keepB,mem_filter,prime_iff,rows,primes,band,keep,and_assoc]

theorem near_eq (c : Cut) (x : ℕ) : (nearB c x).card = close c x := by
  unfold nearB close
  rw [kept]
  refine congrArg Finset.card (Finset.ext fun p => ?_)
  classical
  rw [mem_filter,mem_filter]
  simp only [two_iff,closeFactors]

theorem far_eq (c : Cut) (x : ℕ) : (farB c x).card = far c x := by
  unfold farB far
  rw [kept]
  refine congrArg Finset.card (Finset.ext fun p => ?_)
  classical
  rw [mem_filter,mem_filter]
  simp only [two_iff,closeFactors]

theorem good_eq (c : Cut) (x : ℕ) : (goodB c x).card = Nested.pool c x := by
  unfold goodB Nested.pool
  rw [kept]
  refine congrArg Finset.card (Finset.ext fun p => ?_)
  simp only [mem_filter,two_iff,prime_iff,← cardFactors_eq_one_iff_prime]
  refine and_congr_right fun m => ?_
  have := choices m
  omega

theorem measurements :
    nearCount 4096 = 2 ∧ far base 4096 = 63 ∧ Nested.pool base 4096 = 135 ∧
    (rows upper 4096).card = 128 ∧ count upper 4096 3 = 4 := by
  have A : (nearB base 4096).card = 2 ∧ (farB base 4096).card = 63 ∧
      (goodB base 4096).card = 135 := by decide +kernel
  have B : (keepB upper 4096).card = 128 ∧ (goodB upper 4096).card = 124 := by
    decide +kernel
  rw [near_eq,common (by decide),far_eq,good_eq] at A
  rw [kept,good_eq] at B
  have := decompose upper 4096
  omega

/-- Only the two reported summaries are used. -/
theorem combine {x : ℕ} (hx : 5 ≤ x) (a : 15*far base x ≤ 7*Nested.pool base x)
    (n : nearCount x ≤ 2) (u : 128 ≤ (rows upper x).card)
    (d : count upper x 3 ≤ 4) : 65 ≤ T x := by
  have := pool_mono (a:=base) (b:=upper) (by unfold before base upper; decide) x
  have := split_pool hx base
  have := decompose upper x
  omega

theorem recovered : 65 ≤ T 4096 := by
  obtain ⟨n,f,p,u,d⟩ := measurements
  exact combine (by decide) (by omega) n.le u.ge d.le

theorem direct : T 4096 = 70 := by
  classical
  have e : observed 4096 = (band 4096).filter Twins := by
    ext p
    simp only [observed,mem_filter,prime_iff,Twins,band]
  exact (congrArg Finset.card e.symm).trans (show (observed 4096).card = 70 from by decide +kernel)

/-- Exactly the information disclosed to the calculator.
The pair (a,b) selects the first and second summaries. -/
def summaries (a b : Bool) (t n f g d e : ℕ) : Prop :=
  e ≤ d ∧ g ≤ f ∧
  (a = true → 15*f ≤ 7*(t+n+f) ∧ n ≤ 2) ∧
  (b = true → 128 ≤ t+n+g+e ∧ e ≤ 4)

theorem sharp :
    summaries true false 0 0 0 0 0 0 ∧
    summaries false true 0 0 128 128 0 0 ∧
    summaries true true 65 2 57 57 4 4 ∧
    ∀ t n f g d e, summaries true true t n f g d e → 65 ≤ t := by
  refine ⟨by simp [summaries],by simp [summaries],by simp [summaries],?_⟩
  intro t n f g d e h
  simp only [summaries,forall_const] at h
  omega

end Calculator.Measured
