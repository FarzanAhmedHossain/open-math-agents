import OMAStatements.S_mo_14253
import Mathlib

/-!
Disproof. Credit: the MO answer to question 14253 observes that the diamond lemma finds no
missing relations for this presentation, so `ℝ[M]` is infinite-dimensional and no such `g₃`
exists; a comment there notes that the decomposition would force dimension at most 4.

Here: `g₁ ↦ [[0,1],[1,0]]`, `g₂ ↦ [[1,2],[0,0]]` defines a monoid hom `M → Mat₂(ℕ)`, and the
`(1,1)` entry of the image of `(g₁g₂)^k` is `2^k`, so `(g₁g₂)^k`, `k < 5`, are distinct. Their
basis vectors in `ℝ[M]` are five linearly independent vectors in the span of four vectors.
-/

open OMA.S_mo_14253

namespace OMA.P_mo_14253

def A : Matrix (Fin 2) (Fin 2) ℕ := !![0, 1; 1, 0]

def P : Matrix (Fin 2) (Fin 2) ℕ := !![1, 2; 0, 0]

theorem hA : A * A = 1 := by
  first
  | decide
  | (ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two])

theorem hP : P * P = P := by
  first
  | decide
  | (ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two])

theorem hB01 : (A * P) 0 1 = 0 := by
  first
  | decide
  | simp [A, P, Matrix.mul_apply, Fin.sum_univ_two]

theorem hB11 : (A * P) 1 1 = 2 := by
  first
  | decide
  | simp [A, P, Matrix.mul_apply, Fin.sum_univ_two]

theorem entry (k : ℕ) : ((A * P) ^ k) 1 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, hB01, hB11, ih, pow_succ]
    ring

/-- The matrix representation of `M`. -/
def φ : M →* Matrix (Fin 2) (Fin 2) ℕ :=
  PresentedMonoid.lift ![A, P] (by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [map_mul, map_one, FreeMonoid.lift_eval_of]
      exact hA
    · simp only [map_mul, FreeMonoid.lift_eval_of]
      exact hP)

theorem φ_x : φ (g1 * g2) = A * P := by
  rw [map_mul]
  rfl

/-- The five monoid elements `(g₁g₂)^k`, `k < 5`. -/
noncomputable def f : Fin 5 → M := fun k => (g1 * g2) ^ (k : ℕ)

theorem f_inj : Function.Injective f := by
  intro i j h
  have h' := congrArg (fun m => φ m 1 1) h
  simp only [f, map_pow, φ_x, entry] at h'
  exact Fin.ext (Nat.pow_right_injective (le_refl 2) h')

end OMA.P_mo_14253

open OMA.P_mo_14253 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_14253.main) := by
  rintro ⟨g3, hg3⟩
  let v : Fin 5 → MonoidAlgebra ℝ M := fun k => MonoidAlgebra.basis M ℝ (f k)
  have hli : LinearIndependent ℝ v := (MonoidAlgebra.basis M ℝ).linearIndependent.comp f f_inj
  let w : Fin 4 → MonoidAlgebra ℝ M :=
    ![1, MonoidAlgebra.of ℝ M g1, MonoidAlgebra.of ℝ M g2, g3]
  have hsub : Set.range v ⊆ Submodule.span ℝ (Set.range w) := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨a, b, c, d, h⟩ := hg3 (v k)
    rw [h]
    have h0 : (1 : MonoidAlgebra ℝ M) ∈ Submodule.span ℝ (Set.range w) :=
      Submodule.subset_span ⟨0, rfl⟩
    have h1 : MonoidAlgebra.of ℝ M g1 ∈ Submodule.span ℝ (Set.range w) :=
      Submodule.subset_span ⟨1, rfl⟩
    have h2 : MonoidAlgebra.of ℝ M g2 ∈ Submodule.span ℝ (Set.range w) :=
      Submodule.subset_span ⟨2, rfl⟩
    have h3 : g3 ∈ Submodule.span ℝ (Set.range w) := Submodule.subset_span ⟨3, rfl⟩
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ a h0) (Submodule.smul_mem _ b h1))
      (Submodule.smul_mem _ c h2)) (Submodule.smul_mem _ d h3)
  have h5 : Fintype.card (Fin 5) ≤ (Set.range v).finrank ℝ :=
    linearIndependent_iff_card_le_finrank_span.mp hli
  have hfin : Module.Finite ℝ (Submodule.span ℝ (Set.range w)) :=
    Module.Finite.span_of_finite (R := ℝ) (Set.finite_range w)
  have hle : (Set.range v).finrank ℝ ≤ (Set.range w).finrank ℝ :=
    Submodule.finrank_mono (Submodule.span_le.mpr hsub)
  have h4 := finrank_range_le_card (R := ℝ) w
  rw [Fintype.card_fin] at h5 h4
  omega
