module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The sharp lower bound from nested sieve summaries

Each cutoff retains some shifted primes. The filters are nested along a finite
preorder. Given the summary constraints at each cutoff, how small could the
common twin count be? This is a relaxation over an ordered field. It says
what the summaries force even when the unknown counts need not be integers.
It does not supply asymptotic estimates for primes.
-/

@[expose] public section

namespace Calculator.Surface
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A lower bound h on the total, an upper bound d on triples, a ceiling
f on the far fraction, a score cap s and an optional second score cap w. -/
structure Input (K : Type) where
  h : K
  d : K
  f : K
  s : K
  w : Option K

variable (a b : Input K) (n t : K)

/-- Admissible rows have nonnegative total and triple bounds, fraction in [0,1] and score in [−1,1]. -/
def domain (a : Input K) : Prop :=
  0 ≤ a.h ∧ 0 ≤ a.d ∧ 0 ≤ a.f ∧ a.f ≤ 1 ∧ -1 ≤ a.s ∧ a.s ≤ 1

/-- P excludes three-factor partners, D counts precisely those.
N is common to both filters. The remaining P-T-N partners are the far ones. -/
def row (a : Input K) (t N P D : K) : Prop :=
  0 ≤ D ∧ D ≤ a.d ∧ a.h ≤ P+D ∧ t+N ≤ P ∧
  P-(t+N) ≤ a.f*P ∧ P-D-2*t ≤ a.s*(P+D) ∧
  (∀ w, a.w = some w → 3*P-D-12*t ≤ w)

/-- Complement of the permitted far fraction. -/
def r (a : Input K) := 1 - a.f
/-- The two linear score constraints after rearrangement. The second is optional. -/
def sums (a : Input K) (t p d : K) : Prop :=
  (1-a.s)*p ≤ 2*t+(1+a.s)*d ∧ (∀ w, a.w = some w → 3*p ≤ 12*t+d+w)
variable {a b n t}

/-- Lower bound on the common twin count obtained by solving the first score inequality. -/
def S (i : Input K) (p d : K) := ((1-i.s)*p-(1+i.s)*d)/2
/-- Bound from the second score inequality at the least pool size, or zero if absent. -/
def W (i : Input K) (p d : K) :=
  match i.w with
  | none => 0
  | some w => (3*p-d-w)/12
/-- Second score bound when the pool size equals the twin count, or zero if absent. -/
def W0 (i : Input K) (d : K) :=
  match i.w with
  | none => 0
  | some w => (-d-w)/9

end Calculator.Surface

/-! Exact elimination for any nonempty finite collection of ordered cutoffs.
An interval has common twins and common close products. Its pools and
triple counts can only shrink along the order. -/
namespace Calculator.Chain
open Surface Finset
noncomputable section

variable {ι K : Type} [Preorder ι] [Fintype ι] [Nonempty ι]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (a : ι → Input K)
open Classical

/-- The smallest triple ceiling at or before this cutoff. -/
def cap (i : ι) :=
  (univ.filter (· ≤ i)).inf' ⟨i,by simp⟩ (fun j => (a j).d)
/-- Maximum of zero and the residual total bounds at this or any later cutoff. -/
def floor (i : ι) :=
  max 0 ((univ.filter (i ≤ ·)).sup' ⟨i,by simp⟩ fun j => (a j).h - cap a j)
/-- Largest lower bound on the sum of twin and close counts from any row. -/
def shared := univ.sup' univ_nonempty (fun j => r (a j)*floor a j)
/-- Pool floor after enforcing the shared lower bound. -/
def lower (i : ι) := max (floor a i) (shared a)

/-- Some common close count N in [0,n] and decreasing pool and triple counts P,D satisfy every row at twin count t. -/
def feasible (n t : K) := ∃ (N : K) (P D : ι → K), 0 ≤ N ∧ N ≤ n ∧
  Antitone P ∧ Antitone D ∧ ∀ i, row (a i) t N (P i) (D i)

/-- The shared bound and all score inequalities at the pool floors and triple caps. -/
def tests (n t : K) := shared a ≤ t+n ∧ ∀ i, sums (a i) t (lower a i) (cap a i)

variable {a} {n t : K}

/-- Feasibility is equivalent to explicit tests on the summaries. -/
theorem iff_tests (ha : ∀ i, domain (a i)) (hn : 0 ≤ n) (ht : 0 ≤ t) :
    feasible a n t ↔ tests a n t ∧ ∀ i, W0 (a i) (cap a i) ≤ t := by sorry

/-- Strongest score bound at one cutoff, including the case when the twin count itself fixes the pool size. -/
def localBound (a : ι → Input K) (i : ι) :=
  max (S (a i) (lower a i) (cap a i))
    (max (W (a i) (lower a i) (cap a i)) (W0 (a i) (cap a i)))

/-- Maximum of zero, the shared bound less the close allowance, and every local score bound. -/
def minimum (a : ι → Input K) (n : K) :=
  max 0 (max (shared a-n) (univ.sup' univ_nonempty (localBound a)))

/-- The feasible nonnegative counts form the ray starting at the computed minimum. -/
theorem exact_minimum (ha : ∀ i, domain (a i)) (hn : 0 ≤ n) :
    0 ≤ t ∧ feasible a n t ↔ minimum a n ≤ t := by sorry

/-- A count table realizes the endpoint. -/
theorem attained (ha : ∀ i, domain (a i)) (hn : 0 ≤ n) :
    feasible a n (minimum a n) := by sorry

/-- A strengthened row accepts a subset of the original count tables. -/
def tightens (x y : Input K) : Prop :=
  y.h ≤ x.h ∧ x.d ≤ y.d ∧ x.f ≤ y.f ∧ x.s ≤ y.s ∧
    ∀ w, y.w = some w → ∃ v, x.w = some v ∧ v ≤ w

/-- Tightening the row constraints and the shared allowance cannot lower the bound. -/
theorem monotone {b : ι → Input K} {m : K}
    (ha : ∀ i, domain (a i)) (hb : ∀ i, domain (b i))
    (h : ∀ i, tightens (a i) (b i)) (hn : 0 ≤ n) (k : n ≤ m) :
    minimum b m ≤ minimum a n := by sorry

/-- With both score restrictions neutralized and the far fraction unrestricted, the minimum is zero. -/
theorem no_separator (ha : ∀ i, domain (a i)) (hn : 0 ≤ n)
    (h : ∀ i, (a i).f = 1 ∧ (a i).s = 1 ∧ (a i).w = none) :
    minimum a n = 0 := by sorry

end
end Calculator.Chain
