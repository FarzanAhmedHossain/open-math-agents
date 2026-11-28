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
  have h := Subgroup.mem_center_iff.mp (hc x' y)
  have h2 := Subgroup.mem_center_iff.mp (hc x y)
  have e : ⁅x * x', y⁆ = x * ⁅x', y⁆ * (y * x⁻¹ * y⁻¹) := by
    simp only [commutatorElement_def]; group
  rw [e, h x, show ⁅x', y⁆ * x * (y * x⁻¹ * y⁻¹) = ⁅x', y⁆ * ⁅x, y⁆ by
    rw [commutatorElement_def x y]; group]
  exact h2 _

/-- SX-K2: `⁅x, y y'⁆ = ⁅x,y⁆ ⁅x,y'⁆` when commutators are central. -/
theorem commutatorElement_mul_right_of_central (hc : ∀ a b : G, ⁅a, b⁆ ∈ Subgroup.center G)
    (x y y' : G) : ⁅x, y * y'⁆ = ⁅x, y⁆ * ⁅x, y'⁆ := by
  have h := Subgroup.mem_center_iff.mp (hc x y')
  have h2 := Subgroup.mem_center_iff.mp (hc x y)
  have e : ⁅x, y * y'⁆ = (x * y * x⁻¹) * ⁅x, y'⁆ * y⁻¹ := by
    simp only [commutatorElement_def]; group
  rw [e, show x * y * x⁻¹ * ⁅x, y'⁆ * y⁻¹ = x * y * x⁻¹ * (⁅x, y'⁆ * y⁻¹) by group,
    ← h y⁻¹, commutatorElement_def x y]
  group

/-- SX-K3: `(x y)^n = x^n y^n ⁅y,x⁆^{C(n,2)}` when commutators are central. -/
theorem mul_pow_of_central (hc : ∀ a b : G, ⁅a, b⁆ ∈ Subgroup.center G) (x y : G) (n : ℕ) :
    (x * y) ^ n = x ^ n * y ^ n * ⁅y, x⁆ ^ n.choose 2 := by
  have cz : ∀ (k : ℕ) (g : G), g * ⁅y, x⁆ ^ k = ⁅y, x⁆ ^ k * g := fun k g =>
    Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ (hc y x) k) g
  have hpow : ∀ k : ℕ, ⁅y ^ k, x⁆ = ⁅y, x⁆ ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, commutatorElement_mul_left_of_central hc, ih, pow_succ]
  have swap : ∀ k : ℕ, y ^ k * x = ⁅y, x⁆ ^ k * x * y ^ k := by
    intro k; rw [← hpow k, commutatorElement_def]; group
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    set C := ⁅y, x⁆
    calc x ^ n * y ^ n * C ^ n.choose 2 * (x * y)
        = x ^ n * y ^ n * (C ^ n.choose 2 * (x * y)) := by group
      _ = x ^ n * (y ^ n * x) * y * C ^ n.choose 2 := by rw [← cz _ (x * y)]; group
      _ = x ^ n * (C ^ n * x * y ^ n) * y * C ^ n.choose 2 := by rw [swap]
      _ = (x ^ n * C ^ n) * (x * y ^ n * y * C ^ n.choose 2) := by group
      _ = (C ^ n * x ^ n) * (x * y ^ n * y * C ^ n.choose 2) := by rw [cz]
      _ = C ^ n * (x ^ (n + 1) * y ^ (n + 1) * C ^ n.choose 2) := by group
      _ = x ^ (n + 1) * y ^ (n + 1) * C ^ n.choose 2 * C ^ n := by rw [← cz]
      _ = x ^ (n + 1) * y ^ (n + 1) * (C ^ n * C ^ n.choose 2) := by group
      _ = x ^ (n + 1) * y ^ (n + 1) * C ^ (n + 1).choose 2 := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right, pow_add C]

/-- SX-K4: commutators are central in a root-like group (`Φ ≤ Z`, all commutators in `Φ`). -/
theorem commutator_mem_center_of_frattini_le_center (hZ : frattini G ≤ Subgroup.center G)
    (hc : ∀ a b : G, ⁅a, b⁆ ∈ frattini G) (a b : G) : ⁅a, b⁆ ∈ Subgroup.center G :=
  hZ (hc a b)

end SuXia
