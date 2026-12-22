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

namespace ShiftTest
open Classical ArithmeticFunction Finset
noncomputable section
variable {X p n m : ℕ}

/-- Integer starts strictly above X and at most 2X. -/
def band (X : ℕ) := Ioc X (2*X)
/-- Prime starts in the interval. -/
def primes (X : ℕ) := (band X).filter Nat.Prime
/-- The fourth-root test written without a real root. -/
def passes (X p : ℕ) := 2*X+2 < (p+2).minFac^4
/-- Both the start and its shift by two are prime. -/
def Twins (p : ℕ) := p.Prime ∧ (p+2).Prime
/-- Number of starts giving a twin-prime pair. -/
def T (X : ℕ) := ((band X).filter Twins).card

/-- Keep exactly the integers whose prime divisors exceed (2X+2)^(1/4). -/
def clean (X n : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ n → 2*X+2 < q^4
/-- Prime starts with sifted partners having two prime factors counted with multiplicity. -/
def semiRows (X : ℕ) :=
  (primes X).filter fun p => clean X (p+2) ∧ cardFactors (p+2) = 2

/-- A least-factor test for two factors of comparable size. -/
def closeFactors (n : ℕ) : Prop := n ^ 99 ≤ n.minFac ^ 200

/-- Number of the sifted semiprimes satisfying the close-factor test. -/
def nearCount (X : ℕ) := ((semiRows X).filter fun p => closeFactors (p+2)).card

end
end ShiftTest

namespace Calculator.Nested
open ShiftTest Finset ArithmeticFunction
open Classical
noncomputable section

/-- An exponent u/v between one quarter and one third. -/
structure Cut where
  u : ℕ
  v : ℕ
  pos : 0 < u
  lo : v ≤ 4*u
  hi : 3*u ≤ v

/-- The first sieve exponent, one quarter. -/
def base : Cut := ⟨1,4,by decide,by decide,by decide⟩

/-- The least prime factor of the partner exceeds the cutoff. -/
def keep (c : Cut) (X p : ℕ) := (2*X+2)^c.u < (p+2).minFac^c.v
/-- The prime starts retained by the cutoff. -/
def rows (c : Cut) (X : ℕ) := (primes X).filter (keep c X)
/-- Number of retained partners with exactly i prime factors counted with multiplicity. -/
def count (c : Cut) (X : ℕ) (i : ℕ) :=
  ((rows c X).filter fun p => cardFactors (p+2) = i).card
/-- Number of retained partners other than triples. -/
def pool (c : Cut) (X : ℕ) :=
  ((rows c X).filter fun p => cardFactors (p+2) ≠ 3).card
/-- The number of retained close semiprimes. -/
def close (c : Cut) (X : ℕ) :=
  ((rows c X).filter fun p => cardFactors (p+2) = 2 ∧ closeFactors (p+2)).card
/-- The number of retained semiprimes failing the close test. -/
def far (c : Cut) (X : ℕ) :=
  ((rows c X).filter fun p => cardFactors (p+2) = 2 ∧ ¬closeFactors (p+2)).card

end
end Calculator.Nested

namespace Calculator.Measured
open ShiftTest Finset ArithmeticFunction Nested
/-- The second sieve exponent, 3/11. -/
def upper : Cut := ⟨3,11,by decide,by decide,by decide⟩

/-- Two filters give close, far, pool, retained and triple counts of 2, 63, 135, 128 and 4. -/
theorem measurements :
    nearCount 4096 = 2 ∧ far base 4096 = 63 ∧ Nested.pool base 4096 = 135 ∧
    (rows upper 4096).card = 128 ∧ count upper 4096 3 = 4 := by sorry

/-- Using just the two summaries yields at least 65 twin starts. -/
theorem recovered : 65 ≤ T 4096 := by sorry

/-- An independent count of both primality tests yields exactly 70 twin starts. -/
theorem direct : T 4096 = 70 := by sorry

/-- Exactly the information disclosed to the calculator.
The pair (a,b) selects the first and second summaries. -/
def summaries (a b : Bool) (t n f g d e : ℕ) : Prop :=
  e ≤ d ∧ g ≤ f ∧
  (a = true → 15*f ≤ 7*(t+n+f) ∧ n ≤ 2) ∧
  (b = true → 128 ≤ t+n+g+e ∧ e ≤ 4)

/-- Each summary alone allows zero. Their conjunction has exact integer minimum 65. -/
theorem sharp :
    summaries true false 0 0 0 0 0 0 ∧
    summaries false true 0 0 128 128 0 0 ∧
    summaries true true 65 2 57 57 4 4 ∧
    ∀ t n f g d e, summaries true true t n f g d e → 65 ≤ t := by sorry

end Calculator.Measured
