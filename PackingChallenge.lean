module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Linarith

/-!
# Packing a modulus into three factors

Logarithms turn a product of factors into a list of real exponents.
An admissible list can be distributed over three groups under the stated
capacity inequalities. Permutation counts equal factors with multiplicity.
These are deterministic inequalities used by the sieve, with all margins
and input bounds explicit. No distribution theorem for primes is assumed.
-/

@[expose] public section

namespace Calculator.Switching
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 3400

variable {L V W : List ℝ} {a b c s t u z r e h k : ℝ}

/-- An exponent list, read left to right. At every entry its double,
plus the sum of earlier entries, fits within the physical cap. -/
def Squares : List ℝ → ℝ → Prop
  | [], a => 0 ≤ a
  | s :: L, a => 0 ≤ s ∧ 2*s ≤ a ∧ Squares L (a-s)

/-- Every occurrence is used once. Enough even if two entries have
identical sizes. Products are represented by sums of their logarithms. -/
def Packed (L : List ℝ) (a b c : ℝ) :=
  ∃ A B C : List ℝ, L.Perm (A ++ B ++ C) ∧ A.sum ≤ a ∧ B.sum ≤ b ∧ C.sum ≤ c

/-- A transfer of at most t from the third group to the middle group is allowed.
The third group must still have nonnegative capacity after the transfer. -/
def Flex (L : List ℝ) (a b c t : ℝ) :=
  ∃ x : ℝ, 0 ≤ x ∧ x ≤ t ∧ x ≤ c ∧ Packed L a (b+x) (c-x)

/-- The permitted range of the medium exponent u and positive slack z. -/
def Medium (u z : ℝ) := 0 < z ∧ z ≤ 1/100000 ∧ 2*z ≤ u ∧ u ≤ 1/3+z/2

/-- A packing that satisfies the three final inequalities with margin ε. -/
def CanUse (L : List ℝ) (u ε : ℝ) :=
  ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ Packed L a b c ∧
     a ≤ u-ε ∧ 2*u+b+2*c ≤ 1-15*ε ∧ 2*u+5*b+2*c ≤ 2-40*ε

/-- A packing with intermediate margins that leave room for one more factor. -/
def Fits (L : List ℝ) (u z : ℝ) :=
  ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ Packed L a b c ∧
     a ≤ u-z ∧ 2*u+b+2*c ≤ 1-2*z ∧ 2*u+5*b+2*c ≤ 2-2*z

/-- Reserve a sublist for the middle group and divide the remainder between the outer groups. -/
theorem selected (perm : L.Perm (V++W)) (q : Squares W (a+c)) (t : V.sum ≤ b)
    (f : 0 ≤ a) (i : 0 ≤ c) : Packed L a b c := by sorry

/-- If every entry is at most t, a single transfer of at most t suffices to pack the full list. -/
theorem flexible (h : 0 ≤ t) (v : Squares L (a+b+c)) (small : ∀ x ∈ L, x ≤ t)
    (fa : 0 ≤ a) (fb : 0 ≤ b) (fc : 0 ≤ c) : Flex L a b c t := by sorry

/-- After reserving the first factor and fitting a prefix, the small tail can use the same limited transfer. -/
theorem delayed (h : 0 ≤ t) (v : Squares (s::(V++W)) (a+b+c))
    (first : s ≤ b) (early : Squares V (a+c)) (small : ∀ x ∈ W, x ≤ t)
    (fa : 0 ≤ a) (fc : 0 ≤ c) : Flex (s::(V++W)) a b c t := by sorry

/-- A new exponent between zero and z/2 can be added while retaining final margin z/40. -/
theorem attach (v : Fits L u z) (f : 0 ≤ r) (g : r ≤ z/2) :
    CanUse (r::L) u (z/40) := by sorry

/-- An admissible selected sublist and the stated exponent bounds give a packing with intermediate margins. -/
theorem fixed_branch (m : Medium u z) (d : 1/2 ≤ e) (h : e ≤ 5/8)
    (lo : 2*e-1 ≤ b) (hi : 3*b ≤ 2-2*e) (full : Squares L (e-2*z))
    (perm : L.Perm (V++W)) (size : V.sum ≤ b) (other : Squares W (e-2*z-b)) :
    Fits L u z := by sorry

/-- An initial factor, a controlled prefix and a small tail give a packing under the alternative exponent budget. -/
theorem delayed_branch (m : Medium u z) (d : 1/2 ≤ e) (ht : 0 ≤ t) (h : 8*e+3*t ≤ 5)
    (full : Squares (s::(V++W)) (e-2*z)) (first : s ≤ 2*e-1)
    (prefixFit : Squares V (1-e-2*z)) (tailSmall : ∀ i ∈ W, i ≤ t) :
    Fits (s::(V++W)) u z := by sorry

end
end Calculator.Switching
