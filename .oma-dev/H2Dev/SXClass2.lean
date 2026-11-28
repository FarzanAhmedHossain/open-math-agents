import Mathlib

/-!
# SXClass2: class-two commutator calculus (shared helper, Wave 0)

Package `P-class2`. Used by P-root (β bilinear, π polar rule), P-aut and P-lift.
Hypothesis form: every commutator is central (equivalently nilpotency class ≤ 2).
Mathlib convention `⁅x,y⁆ = x * y * x⁻¹ * y⁻¹`.
-/

namespace SuXia
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- SX-K1: `⁅x x', y⁆ = ⁅x,y⁆ ⁅x',y⁆` when commutators are central. -/
theorem commutatorElement_mul_left_of_central (hc : ∀ a b : G, ⁅a, b⁆ ∈ Subgroup.center G)
    (x x' y : G) : ⁅x * x', y⁆ = ⁅x, y⁆ * ⁅x', y⁆ := by
  sorry

/-- SX-K2: `⁅x, y y'⁆ = ⁅x,y⁆ ⁅x,y'⁆` when commutators are central. -/
theorem commutatorElement_mul_right_of_central (hc : ∀ a b : G, ⁅a, b⁆ ∈ Subgroup.center G)
    (x y y' : G) : ⁅x, y * y'⁆ = ⁅x, y⁆ * ⁅x, y'⁆ := by
  sorry

/-- SX-K3: `(x y)^n = x^n y^n ⁅y,x⁆^{C(n,2)}` when commutators are central. -/
theorem mul_pow_of_central (hc : ∀ a b : G, ⁅a, b⁆ ∈ Subgroup.center G) (x y : G) (n : ℕ) :
    (x * y) ^ n = x ^ n * y ^ n * ⁅y, x⁆ ^ n.choose 2 := by
  sorry

/-- SX-K4: commutators are central in a root-like group (`Φ ≤ Z`, all commutators in `Φ`). -/
theorem commutator_mem_center_of_frattini_le_center (hZ : frattini G ≤ Subgroup.center G)
    (hc : ∀ a b : G, ⁅a, b⁆ ∈ frattini G) (a b : G) : ⁅a, b⁆ ∈ Subgroup.center G :=
  hZ (hc a b)

end SuXia
