module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Tactic.LinearCombination

/-!
# Recovering a twin count from positive weighted sums

For the prime starts p in (X, 2X], weight p by r raised to the number
of prime factors of p+2, counted with multiplicity, minus one. The
constant coefficient counts twin starts. The statements describe exact
cancellation, stability under absolute error, and the limits of recovery
in the histogram model. None supplies estimates valid for every X.
-/

@[expose] public section
noncomputable section
open Finset Filter Real Classical
open ArithmeticFunction
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace Strip
/-- Prime starts strictly above X and no greater than twice X. -/
def primes (X : ℕ) := (Ioc X (2*X)).filter Nat.Prime
end Strip
open Strip

namespace GapTwo
namespace Tail
/-- Sum a test function of the number of prime factors of each partner p+2, with multiplicity. -/
def total (f : ℕ → ℝ) (X : ℕ) :=
  ∑ p ∈ primes X, f (cardFactors (p+2))
end Tail
namespace Soft
/-- Weighted prime sum with exponent equal to the factor count of the partner minus one. -/
def mass (r : ℝ) (X : ℕ) := Tail.total (fun k => r^(k-1)) X
/-- Prime starts in the interval whose partner two units away is also prime. -/
def twins (X : ℕ) := (primes X).filter fun p => Nat.Prime (p+2)
end Soft
namespace Shared
/-- Existence of twin primes beyond every bound, used in equivalences only. -/
def Goal : Prop := ∀ k : ℕ, ∃ p > k, Nat.Prime p ∧ Nat.Prime (p+2)
end Shared
namespace Drift
/-- The iterated natural logarithm of the left endpoint. -/
def scale (X : ℕ) := log (log X)
end Drift
namespace Moments
/-- The initial sampling rate as a function of the left endpoint. -/
def ratioRate (X : ℕ) := 1 / (2 * Drift.scale X)
/-- The predicate holds for arbitrarily large integer inputs. -/
def arbitrarily (P : ℕ → Prop) := ∀ N : ℕ, ∃ X ≥ N, P X
/-- First cancellation using the readings at r/2 and r. -/
def gap (r : ℝ) (X : ℕ) := 2 * Soft.mass (r/2) X - Soft.mass r X
end Moments
open Moments


namespace Lift

-- LiftKernel
/-- Unnormalized elimination of the first m positive powers. -/
def raw : ℕ → ℝ → ℕ → ℝ
  | 0, r, X => Soft.mass r X
  | m+1, r, X => raw m r X - 2^(m+1) * raw m (r/2) X

/-- Size of the constant multiplier before normalization. -/
def gain : ℕ → ℝ
  | 0 => 1
  | m+1 => (2^(m+1) - 1) * gain m

/-- Response of the unnormalized rule to the monomial of degree j. -/
def residual : ℕ → ℕ → ℝ
  | 0, _ => 1
  | m+1, j => (1 - 2^(m+1) / 2^j) * residual m j

theorem expansion (m : ℕ) (r : ℝ) (X : ℕ) :
    raw m r X = ∑ p ∈ primes X,
      residual m (cardFactors (p+2)-1) * r^(cardFactors (p+2)-1) := by sorry

theorem zero_after {m j : ℕ} (a : 0 < j) (b : j ≤ m) :
    residual m j = 0 := by sorry

theorem at_zero (m : ℕ) : residual m 0 = (-1:ℝ)^m * gain m := by sorry


-- LiftStable
/-- Normalized extrapolation of the reading function from successive halvings of the rate. -/
def extrapolate (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => f t
  | m+1, t => (2^(m+1)*extrapolate f m (t/2) - extrapolate f m t)/(2^(m+1)-1)

/-- Bound on the amplification of uniform absolute errors. -/
def sensitivity : ℕ → ℝ
  | 0 => 1
  | m+1 => (2^(m+1)+1)/(2^(m+1)-1)*sensitivity m

/-- At all orders the absolute error amplification is at most 8.26. -/
theorem stable (m : ℕ) : sensitivity m ≤ 8.26 := by sorry

theorem propagated (f g : ℝ → ℝ) (m : ℕ) (r δ : ℝ)
    (h : ∀ j : ℕ, j ≤ m → |f (r/2^j) - g (r/2^j)| ≤ δ) :
    |extrapolate f m r - extrapolate g m r| ≤ sensitivity m * δ := by sorry


-- LiftInterval
/-- Apply extrapolation to the exact weighted sums for this interval. -/
def estimate (m : ℕ) (r : ℝ) (X : ℕ) := extrapolate (fun t => Soft.mass t X) m r

/-- Uniform absolute error at the m+1 sample points, including the initial rate. -/
def accurate (X m : ℕ) (r δ : ℝ) (f : ℝ → ℝ) :=
  ∀ j : ℕ, j ≤ m → |f (r/2^j) - Soft.mass (r/2^j) X| ≤ δ

theorem monotone {r : ℝ} (u : 0 ≤ r) (X : ℕ) :
    Monotone (fun d => estimate (2*d+1) r X) := by sorry


-- LiftSharp
/-- Triangular number used in the dyadic error bound. -/
def tri : ℕ → ℕ
  | 0 => 0
  | m+1 => tri m + (m+1)

theorem triangle (m : ℕ) : 2*tri m = m*(m+1) := by sorry

theorem lead (m : ℕ) : residual m (m+1) * 2^tri m = gain m := by sorry

theorem step_ratio {m j : ℕ} (l : m < j) : residual m (j+1) ≤ 2 * residual m j := by sorry

theorem largest {m j : ℕ} (p : 0 < j) {t : ℝ} (u : 0 ≤ t) (b : t ≤ 1/2) :
    residual m j * t^j ≤ residual m (m+1) * t^(m+1) := by sorry


-- LiftSharpBound
/-- Scale of the first uncancelled power after m steps. -/
def miss (m : ℕ) (r : ℝ) := r^(m+1)/(2:ℝ)^tri m

theorem charge_starts {r : ℝ} (u : 0 ≤ r) (b : r ≤ 1/2) (d X : ℕ) :
    ((Soft.twins X).card:ℝ) - estimate (2*d+1) r X ≤
      miss (2*d+1) r * ((primes X).card - ((Soft.twins X).card:ℝ)) := by sorry


-- LiftCalibrate
/-- Endpoint bound used by the odd-order positivity test. -/
def capacity (m : ℕ) := (2:ℕ)^tri (m+1)

theorem safe {X d : ℕ} {r : ℝ} (a : 0 ≤ r) (h : r ≤ 1/2)
    (p : X ≤ capacity (2*d+1)) :
    0 < estimate (2*d+1) r X ↔ 0 < (Soft.twins X).card := by sorry

theorem enough (X : ℕ) : ∃ d, X ≤ capacity (2*d+1) := by
  refine ⟨X,?_⟩
  have t : X ≤ tri (2*X+1+1) := by rw [tri];omega
  exact (Nat.lt_two_pow_self (n:=X)).le.trans (Nat.pow_le_pow_right (by decide) t)

/-- Least d whose order 2d+1 meets the endpoint bound. -/
def choose (X : ℕ) := Nat.find (enough X)

theorem least (X : ℕ) : X ≤ capacity (2*choose X+1) ∧
    ∀ d < choose X, capacity (2*d+1) < X := by sorry

/-- Positive extrapolated value at the chosen odd order and rate. -/
def testAt (X : ℕ) := 0 < estimate (2*choose X+1) (ratioRate X) X

/-- For X at least 16 the finite test is positive precisely when the interval has a twin start. -/
theorem single {X : ℕ} (x : 16 ≤ X) :
    testAt X ↔ 0 < (Soft.twins X).card := by sorry

/-- Success for arbitrarily large endpoints is equivalent to unbounded twin primes. Neither side is asserted unconditionally. -/
theorem unbounded : arbitrarily testAt ↔ Shared.Goal := by sorry


-- LiftRobust
theorem prime_cap {X : ℕ} (x : 2 ≤ X) : (primes X).card ≤ X / 2 := by sorry

theorem rate_256 {X : ℕ} (x : 256 ≤ X) : ratioRate X ≤ 3/10 := by sorry


-- LiftCount
theorem full_precision {X : ℕ} (x : 16 ≤ X) :
    let m := 2*choose X+1
    ((Soft.twins X).card:ℝ) - estimate m (ratioRate X) X + sensitivity m * (1/20) < 1/2 := by sorry

theorem recover {X : ℕ} {f : ℝ → ℝ} (x : 16 ≤ X)
    (e : accurate X (2*choose X+1) (ratioRate X) (1/20) f) :
    |extrapolate f (2*choose X+1) (ratioRate X) - ((Soft.twins X).card:ℝ)| < 1/2 := by sorry


-- LiftEnvelope
theorem section_error {r δ : ℝ} {X m : ℕ} {f : ℝ → ℝ} (e : accurate X m r δ f)
    {i j : ℕ} (v : i+j ≤ m) :
    |extrapolate f j (r / 2^i) - estimate j (r / 2^i) X| ≤ sensitivity j * δ := by sorry


-- LiftTables
theorem odd_cell {y r u R P : ℝ} {d X : ℕ}
    (a : 0 ≤ r) (b : r ≤ R) (c : R ≤ 1/2)
    (p : ((primes X).card:ℝ) ≤ P) (e : |y - estimate (2*d+1) r X| ≤ u) :
    y-u ≤ ((Soft.twins X).card:ℝ) ∧
    ((Soft.twins X).card:ℝ) ≤ (y+u+miss (2*d+1) R * P)/(1+miss (2*d+1) R) := by sorry

theorem even_cell {y r u R P : ℝ} {d X : ℕ}
    (a : 0 ≤ r) (b : r ≤ R) (c : R ≤ 1/2)
    (p : ((primes X).card:ℝ) ≤ P) (e : |y - estimate (2*d) r X| ≤ u) :
    (y-u-miss (2*d) R * P)/(1-miss (2*d) R) ≤ ((Soft.twins X).card:ℝ) ∧
    ((Soft.twins X).card:ℝ) ≤ y+u := by sorry


-- LiftVariance
theorem variance {X : ℕ} {r : ℝ} (a : 0 ≤ r) (b : r ≤ 1/2) :
    (Soft.mass r X - (Soft.twins X).card)^2 ≤
      2*r * ((primes X).card - ((Soft.twins X).card:ℝ)) *
      (Soft.mass (r/2) X - (Soft.twins X).card) := by sorry

theorem variance_cell {X : ℕ} {r R a b P : ℝ}
    (w : 0 ≤ r) (h : r ≤ R) (u : R ≤ 1/2)
    (l : a ≤ Soft.mass r X) (t : Soft.mass (r/2) X ≤ b)
    (v : ((primes X).card:ℝ) ≤ P) :
    (max (a - ((Soft.twins X).card:ℝ)) 0)^2 ≤
      2*R * (P - ((Soft.twins X).card:ℝ)) * (b - ((Soft.twins X).card:ℝ)) := by sorry


-- LiftChoice
/-- Dyadic node corresponding to a factor-count exponent. -/
def node (j : ℕ) := (1:ℝ) / 2^j

theorem no_between (j k : ℕ) : 0 ≤ (node j - node k)*(node j - node (k+1)) := by sorry

/-- Quadratic combination of three observations with prescribed roots a and b. -/
def blend (a b x y z : ℝ) := (z-(a+b)*y+a*b*x)/((1-a)*(1-b))

/-- Combination of three odd-order estimates selected by adjacent dyadic nodes. -/
def adaptive (d k X : ℕ) (r : ℝ) :=
    blend (node k) (node (k+1)) (estimate (2*d+1) r X)
      (estimate (2*d+1) (r/2) X) (estimate (2*d+1) (r/2/2) X)

theorem ordinary {d X : ℕ} {r : ℝ} :
    adaptive d (2*d+2) X r = estimate (2*(d+1)+1) r X := by sorry

theorem valid {r : ℝ} {k : ℕ} (p : 0 ≤ r) (l : 0 < k) (d X : ℕ) :
    adaptive d k X r ≤ ((Soft.twins X).card:ℝ) := by sorry


-- LiftOptimal
/-- Normalized quadratic weights that are nonnegative at all remaining nodes. -/
def feasible (h : ℕ) (u v w : ℝ) :=
  u+v+w=1 ∧ ∀ j ≥ h, 0 ≤ u+v*node j+w*(node j)^2

/-- Two adjacent nodes bound the ratio of successive differences without dividing by it. -/
def bracket (k : ℕ) (x y z : ℝ) :=
  node (k+1)*(y-x) ≤ z-y ∧ z-y ≤ node k*(y-x)

theorem best {k h : ℕ} (s : 0 < h) (l : h ≤ k) {x y z : ℝ} (p : bracket k x y z)
    {u v w : ℝ} (good : feasible h u v w) :
    u*x+v*y+w*z ≤ blend (node k) (node (k+1)) x y z := by sorry

theorem maximize {h k : ℕ} (s : 0 < h) (l : h ≤ k)
    {x y z : ℝ} (p : bracket k x y z) {i : ℕ} (v : 0 < i) :
    blend (node i) (node (i+1)) x y z ≤ blend (node k) (node (k+1)) x y z := by sorry

theorem locate {h : ℕ} {x y z : ℝ} (w : 0 < z-y) (l : z-y ≤ node h * (y-x)) :
    ∃ k : ℕ, h ≤ k ∧ bracket k x y z := by sorry


-- LiftSpread
theorem consecutive {r : ℝ} (w : 0 ≤ r) (d X : ℕ) :
    estimate (2*d+1) r X ≤ estimate (2*d+1) (r/2) X ∧
    estimate (2*d+1) (r/2/2) X - estimate (2*d+1) (r/2) X ≤
      node (2*d+2) * (estimate (2*d+1) (r/2) X - estimate (2*d+1) r X) := by sorry

theorem exists_choice {r : ℝ} (w : 0 ≤ r) (d X : ℕ) :
    ∃ k, 2*d+2 ≤ k ∧ bracket k (estimate (2*d+1) r X)
      (estimate (2*d+1) (r/2) X) (estimate (2*d+1) (r/2/2) X) := by sorry

theorem dominates_fixed {r : ℝ} (p : 0 ≤ r) (d X : ℕ) :
    ∃ k, 2*d+2 ≤ k ∧ estimate (2*(d+1)+1) r X ≤ adaptive d k X r ∧
       adaptive d k X r ≤ ((Soft.twins X).card:ℝ) := by sorry


-- LiftNoisy
theorem lower_observed {x y z u r : ℝ} {k d X : ℕ} (p : 0 < k) (a : 0 ≤ r)
    (l : |x - estimate (2*d+1) r X| ≤ u)
    (m : |y - estimate (2*d+1) (r/2) X| ≤ u)
    (h : |z - estimate (2*d+1) (r/2/2) X| ≤ u) :
    blend (node k) (node (k+1)) (x-u) (y+u) (z-u) ≤ ((Soft.twins X).card:ℝ) := by sorry

theorem direct {x y z : ℝ} {k : ℕ} (l : 0 < k) (p : x ≤ y) (q : z ≤ y) :
    blend (node k) (node (k+1)) x y z ≤ z := by sorry

theorem example_gain :
    let f := fun t : ℝ => 1 + 32768*t^4
    let x := 2*f (1/4)-f (1/2)
    let y := 2*f (1/8)-f (1/4)
    let z := 2*f (1/16)-f (1/8)
    x = -1791 ∧ y = -111 ∧ z = -6 ∧ bracket 4 x y z ∧
    blend (node 2) (node 3) x y z = -31 ∧ blend (node 4) (node 5) x y z = 1 := by sorry


-- LiftHistogram
/-- Polynomial observation of a finite histogram with integer bin counts. -/
def reading (s : Finset ℕ) (N : ℕ → ℕ) (t : ℝ) :=
    ∑ j ∈ s, (N j:ℝ) * t^j


-- LiftPopulation
/-- The central binomial coefficient bounds the interval prime population. -/
theorem population {k X : ℕ} (a : 2^k ≤ X) :
    k * (primes X).card ≤ 2*X := by sorry

theorem rates {X k l : ℕ} {a b : ℝ} (lo : 2^k ≤ X) (hi : X ≤ 2^l)
    (p : 0 < a) (_q : 0 < b)
    (s : exp a ≤ k * 0.6931471803) (t : l * 0.6931471808 ≤ exp b) :
    1/(2*b) ≤ ratioRate X ∧ ratioRate X ≤ 1/(2*a) := by sorry

theorem trillion_rate : 1/8 ≤ ratioRate (10^12) ∧ ratioRate (10^12) ≤ 1/6 := by sorry


-- LiftCentre
theorem histogram_formula (s : Finset ℕ) (N : ℕ → ℕ) (m : ℕ) (r : ℝ) :
    (-1:ℝ)^m * extrapolate (reading s N) m r * gain m =
    ∑ j ∈ s, (N j:ℝ) * (residual m j * r^j) := by sorry

theorem histogram_bias {s : Finset ℕ} {N : ℕ → ℕ} {P r R : ℝ}
    (m : ℕ) (f : 0 ∈ s) (p : ((∑ j ∈ s, N j:ℕ):ℝ) ≤ P)
    (a : 0 ≤ r) (b : r ≤ R) (c : R ≤ 1/2) :
    let e := (-1:ℝ)^m * (extrapolate (reading s N) m r - (N 0:ℝ))
    0 ≤ e ∧ e ≤ miss m R * P := by sorry

/-- Shift the extrapolated value by half the signed one-sided error bound. -/
def centre (m : ℕ) (R P y : ℝ) := y - (-1:ℝ)^m * miss m R * P/2

theorem offset {s : Finset ℕ} {N : ℕ → ℕ} {P r R δ : ℝ} {m : ℕ} {g : ℝ → ℝ}
    (f : 0 ∈ s) (p : ((∑ j ∈ s, N j:ℕ):ℝ) ≤ P)
    (a : 0 ≤ r) (b : r ≤ R) (c : R ≤ 1/2)
    (obs : ∀ i : ℕ, i ≤ m → |g (r/2^i) - reading s N (r/2^i)| ≤ δ) :
    |centre m R P (extrapolate g m r) - (N 0:ℝ)| ≤
      sensitivity m * δ + miss m R * P / 2 := by sorry


-- LiftSeven
theorem population_limit {X k : ℕ} (a : 2^k ≤ X) (b : 0 < k) :
    (primes X).card ≤ 2*X/k := by sorry

theorem trillion_population : (primes (10^12)).card ≤ 51282051282 := by sorry

theorem seven_budget :
    sensitivity 6 * (1/20) + miss 6 (1/6) * 51282051282 / 2 < 0.444 := by sorry

theorem seven {s : Finset ℕ} {N : ℕ → ℕ} {r : ℝ} {g : ℝ → ℝ}
    (f : 0 ∈ s) (p : (∑ j ∈ s, N j) ≤ 51282051282)
    (a : 0 ≤ r) (b : r ≤ 1/6)
    (obs : ∀ i : ℕ, i < 7 → |g (r/2^i) - reading s N (r/2^i)| ≤ 1/20) :
    |centre 6 (1/6) 51282051282 (extrapolate g 6 r) - (N 0:ℝ)| < 0.444 := by sorry

/-- The seven-sample bound applies to the actual prime sum at X = 10^12 conditional on the stated sample accuracies. -/
theorem seven_actual {g : ℝ → ℝ} (e : accurate (10^12) 6 (ratioRate (10^12)) (1/20) g) :
    |centre 6 (1/6) 51282051282 (extrapolate g 6 (ratioRate (10^12))) -
      ((Soft.twins (10^12)).card:ℝ)| < 0.444 := by sorry


-- LiftCollision
/-- Finite polynomial with coefficients indexed from zero through n. -/
def poly (n : ℕ) (f : ℕ → ℝ) (z : ℝ) := ∑ j ∈ range (n+1), f j * z^j

/-- Coefficient update on multiplying a polynomial of degree at most n by 1+u z. -/
def widen (n : ℕ) (u : ℝ) (f : ℕ → ℝ) (j : ℕ) :=
  (if j ≤ n then f j else 0) + if j = 0 then 0 else u*f (j-1)

/-- Coefficients for the polynomial with roots at negative sampling nodes. -/
def coefs (u : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | n+1 => widen n (2^n*u) (coefs u n)

theorem coef_expansion (u z : ℝ) (n : ℕ) :
    poly n (coefs u n) z = ∏ i ∈ range n, (1+2^i*u*z) := by sorry

theorem vanishes {r : ℝ} (a : 0 < r) {n i : ℕ} (v : i < n) :
    poly n (coefs (1/r) n) (-(r/2^i)) = 0 := by sorry

theorem total_coef {u U : ℝ} (p : 0 ≤ u) (q : u ≤ U) (n : ℕ) :
    ∑ j ∈ range (n+1), coefs u n j ≤ ∏ i ∈ range n, (1+2^i*U) := by sorry


-- LiftQuantize
/-- Round nonnegative coefficients to the nearest natural number, with ties rounded up. -/
def nearest (a : ℕ → ℝ) (j : ℕ) := ⌊a j + 1/2⌋₊

theorem nearest_population {n : ℕ} {a : ℕ → ℝ} (p : ∀ j, 0 ≤ a j) (y : a 0 = 1) :
    (∑ j ∈ range (n+1), (nearest a j:ℝ)) ≤ (∑ j ∈ range (n+1), a j) + (n:ℝ)/2 := by sorry

theorem nearest_reading {n : ℕ} {a : ℕ → ℝ} {t : ℝ} (p : ∀ j, 0 ≤ a j) (y : a 0 = 1)
    (u : 0 ≤ t) (v : t ≤ 1) (root : poly n a (-t) = 0) :
    |(1-t)*poly n (fun j => (nearest a j:ℝ)) (-t)| ≤ t/2 := by sorry


-- LiftSplit
/-- Combine consecutive coefficients before separating even and odd indices. -/
def adjacent (n : ℕ) (a : ℕ → ℕ) (j : ℕ) :=
  (if j ≤ n then a j else 0) + if j = 0 then 0 else a (j-1)

/-- Even-indexed bins of the first witness histogram. -/
def plusBins (n : ℕ) (a : ℕ → ℕ) (j : ℕ) := if Even j then adjacent n a j else 0

/-- Odd-indexed bins of the second witness histogram. -/
def minusBins (n : ℕ) (a : ℕ → ℕ) (j : ℕ) := if Even j then 0 else adjacent n a j

theorem split_constant (n : ℕ) {a : ℕ → ℕ} (h : a 0 = 1) :
    plusBins n a 0 = 1 ∧ minusBins n a 0 = 0 := by sorry

theorem split_readings (n : ℕ) (a : ℕ → ℕ) (t : ℝ) :
    reading (range (n+2)) (plusBins n a) t - reading (range (n+2)) (minusBins n a) t =
    (1-t)*poly n (fun j => (a j:ℝ)) (-t) := by sorry

theorem split_counts (n : ℕ) (a : ℕ → ℕ) :
    (∑ j ∈ range (n+2), plusBins n a j) = ∑ j ∈ range (n+1), a j ∧
    (∑ j ∈ range (n+2), minusBins n a j) = ∑ j ∈ range (n+1), a j := by sorry


-- LiftHide
/-- A proposed reading function is consistent with the first n samples of a histogram. -/
def agrees (s : Finset ℕ) (N : ℕ → ℕ) (n : ℕ) (r δ : ℝ) (g : ℝ → ℝ) :=
  ∀ i : ℕ, i < n → |g (r/2^i) - reading s N (r/2^i)| ≤ δ

/-- Two bounded histograms with different constant terms admit the same noisy readings. -/
def hides (n : ℕ) (P r δ : ℝ) : Prop :=
  ∃ (s : Finset ℕ) (A B : ℕ → ℕ) (g : ℝ → ℝ),
    0 ∈ s ∧ A 0 = 1 ∧ B 0 = 0 ∧
    (∑ j ∈ s, A j) = (∑ j ∈ s, B j) ∧ ((∑ j ∈ s, A j:ℕ):ℝ) ≤ P ∧
    agrees s A n r δ g ∧ agrees s B n r δ g

/-- Sufficient population bound for the rounded witness construction. -/
def hideCost (n : ℕ) (U : ℝ) := (∏ i ∈ range n, (1+2^i*U)) + (n:ℝ)/2

theorem hides_pair {n : ℕ} {r U δ P : ℝ} (a : 0 < r) (b : r ≤ 1)
    (l : 1/r ≤ U) (d : r/4 ≤ δ) (p : hideCost n U ≤ P) :
    hides n P r δ := by sorry

theorem six_budget : hideCost 6 8 = 10880317308 := by sorry

/-- With six readings, the abstract histogram model admits two different constant terms at the stated error tolerance. -/
theorem six :
    hides 6 51282051282 (ratioRate (10^12)) (1/20) := by sorry


-- LiftPrice
/-- Product of the reciprocals of the sampled rates. -/
def volume (n : ℕ) (r : ℝ) := ∏ i ∈ range n, ((2:ℝ)^i/r)

theorem vol_price {r : ℝ} (p : 0 < r) (n : ℕ) :
    miss n r * volume n r = r/2^n := by sorry

theorem overhead {r : ℝ} (a : 0 < r) (b : r ≤ 1/5) (n : ℕ) :
    (∏ i ∈ range n, (1 + r/2^i)) * (1+1/2^n) ≤ 2 := by sorry

theorem hide_price {r : ℝ} (a : 0 < r) (b : r ≤ 1/5) (n : ℕ) :
    hideCost n (1/r) ≤ 3*volume n r := by sorry


-- LiftMinimax
/-- All admissible histograms matching common readings have equal constant terms. -/
def identifies (n : ℕ) (P r δ : ℝ) : Prop :=
  ∀ (s u : Finset ℕ) (A B : ℕ → ℕ) (g : ℝ → ℝ),
    0 ∈ s → 0 ∈ u →
    ((∑ j ∈ s, A j:ℕ):ℝ) ≤ P → ((∑ j ∈ u, B j:ℕ):ℝ) ≤ P →
    agrees s A n r δ g → agrees u B n r δ g → A 0 = B 0

/-- Total error allowance from amplified observation error and centered residual bias. -/
def budget (m : ℕ) (P R δ : ℝ) := sensitivity m * δ + miss m R * P / 2

theorem identifies_of_budget {P r R δ : ℝ} {m : ℕ}
    (a : 0 ≤ r) (b : r ≤ R) (c : R ≤ 1/2) (e : budget m P R δ < 1/2) :
    identifies (m+1) P r δ := by sorry

theorem not_identifies {P r δ : ℝ} {n k : ℕ} (w : hides n P r δ) (p : k ≤ n) :
    ¬ identifies k P r δ := by sorry

theorem one_step {r : ℝ} (a : 0 < r) (b : r ≤ 1/5) (n : ℕ) :
    budget n (hideCost n (1/r)) r (1/20) < 1/2 := by sorry

theorem failed_budget {r P : ℝ} {n : ℕ} (a : 0 < r) (b : r ≤ 1/5)
    (v : 1/2 ≤ budget n P r (1/20)) : hides n P r (1/20) := by sorry

theorem within_one {r P : ℝ} {n : ℕ} (a : 0 < r) (b : r ≤ 1/5)
    (v : 1/2 ≤ budget n P r (1/20)) (w : budget (n+1) P r (1/20) < 1/2) :
    hides n P r (1/20) ∧ identifies (n+2) P r (1/20) := by sorry

/-- Seven samples suffice at the stated population cap and error 1/20, while any smaller number can leave the constant term undetermined. -/
theorem seven_minimal :
    identifies 7 51282051282 (ratioRate (10^12)) (1/20) ∧
      ∀ k < 7, ¬identifies k 51282051282 (ratioRate (10^12)) (1/20) := by sorry


-- LiftExactSamples
theorem exact_hides {u n : ℕ} {P δ : ℝ} (p : 0 < u) (d : 0 ≤ δ)
    (q : (∏ i ∈ range n, (1+2^i*(u:ℝ))) ≤ P) :
    hides n P (1/u) δ := by sorry


-- LiftPlan
theorem budget_possible {P R δ : ℝ} (p : 0 ≤ P) (u : 0 ≤ R) (v : R ≤ 1/2)
    (d : δ ≤ 1/20) : ∃ m : ℕ, budget m P R δ < 1/2 := by sorry

/-- For rates up to 1/5 and noise 1/20, a successful plan uses at most one more reading than necessary. -/
theorem plan {P r : ℝ} (p : 0 ≤ P) (a : 0 < r) (b : r ≤ 1/5) :
    ∃ m : ℕ, budget m P r (1/20) < 1/2 ∧
      identifies (m+1) P r (1/20) ∧
      (∀ k < m, hides k P r (1/20) ∧ ¬identifies k P r (1/20)) := by sorry

/-- A certified error budget smaller than one half gives recovery by nearest-integer rounding. -/
theorem count_correct {X m : ℕ} {r R P δ : ℝ} {g : ℝ → ℝ}
    (p : ((primes X).card:ℝ) ≤ P) (a : 0 ≤ r) (b : r ≤ R) (c : R ≤ 1/2)
    (u : budget m P R δ < 1/2) (h : accurate X m r δ g) :
    |centre m R P (extrapolate g m r) - ((Soft.twins X).card:ℝ)| < 1/2 := by sorry

theorem threshold {T : ℕ} {z : ℝ} (h : |z - (T:ℝ)| < 1/2) : 1/2 < z ↔ 0 < T := by sorry

/-- Under the stated bounds and sample accuracy, the decision test succeeds at arbitrarily large endpoints exactly when the twin primes are unbounded. -/
theorem auto_goal (m : ℕ → ℕ) (R P δ : ℕ → ℝ) (g : ℕ → ℝ → ℝ)
    (settings : ∀ X ≥ 16, ((primes X).card:ℝ) ≤ P X ∧ ratioRate X ≤ R X ∧
      R X ≤ 1/2 ∧ budget (m X) (P X) (R X) (δ X) < 1/2 ∧
      accurate X (m X) (ratioRate X) (δ X) (g X)) :
    arbitrarily (fun X => 1/2 < centre (m X) (R X) (P X)
      (extrapolate (g X) (m X) (ratioRate X))) ↔ Shared.Goal := by sorry

end Lift
end GapTwo
end
