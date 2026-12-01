import OMAStatements.S_mo_410423
import Mathlib

/-!
# Proof for mo-410423: the exact weighted trade-off for making `A` almost commute with `B`

Source: https://mathoverflow.net/questions/410423
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

Credit: the answer by Federico Poloni observes that for the Frobenius norm the problem
`min_{A'} α ‖A' - A‖² + ‖A' B - B A'‖²` is a linear least-squares (Tikhonov) problem. We solve it
in closed form in the eigenbasis of `B`. The comment by Christian Remling (the commutator
`[A', B]` cannot be small unless `[A, B]` is) is visible in the formula: the minimum is `0`
exactly when `Ãᵢⱼ = 0` whenever `bᵢ ≠ bⱼ`, i.e. when `[A, B] = 0`.

1. The squared Frobenius norm is `re tr (M Mᴴ)`, hence invariant under `M ↦ U* M U`.
2. With `X = U* A' U`, `Ã = U* A U`, `D = diag b`: the objective equals
   `α ‖X - Ã‖² + ‖X D - D X‖²`, and `(X D - D X)ᵢⱼ = (bⱼ - bᵢ) Xᵢⱼ`.
3. Entrywise, with `μ = (bᵢ - bⱼ)²`, completing the square:
   `(α + μ) (α |x - a|² + μ |x|²) - α μ |a|² = |(α + μ) x - α a|² ≥ 0`.
4. Equality at `Xᵢⱼ = α Ãᵢⱼ / (α + μᵢⱼ)`, a Hermitian matrix since `μ` is symmetric and `Ã`
   is Hermitian; then `A' = U X U*` is Hermitian and attains the bound.
-/

open OMA.S_mo_410423 Matrix

namespace OMA.P_mo_410423

variable {n : ℕ}

lemma frob_cast (M : Matrix (Fin n) (Fin n) ℂ) : ((frob M : ℝ) : ℂ) = (M * Mᴴ).trace := by
  unfold frob Matrix.trace
  push_cast
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  first
    | (rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring)
    | (apply Complex.ext <;> simp [Complex.sq_norm, Complex.normSq_apply, sq] <;> ring)

lemma frob_conj (V M : Matrix (Fin n) (Fin n) ℂ) (hV : V * star V = 1) :
    frob (star V * M * V) = frob M := by
  apply Complex.ofReal_injective
  rw [frob_cast, frob_cast, Matrix.star_eq_conjTranspose]
  have hV' : V * Vᴴ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hV
  have e : Vᴴ * M * V * (Vᴴ * M * V)ᴴ = Vᴴ * (M * Mᴴ) * V := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Vᴴ * M * V * (Vᴴ * (Mᴴ * V)) = Vᴴ * M * (V * Vᴴ) * (Mᴴ * V) := by
          simp only [Matrix.mul_assoc]
      _ = Vᴴ * (M * Mᴴ) * V := by rw [hV', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV', Matrix.one_mul]

lemma entry_ge (α μ : ℝ) (hα : 0 < α) (hμ : 0 ≤ μ) (x a : ℂ) :
    α * μ / (α + μ) * ‖a‖ ^ 2 ≤ α * ‖x - a‖ ^ 2 + μ * ‖x‖ ^ 2 := by
  have hs : 0 < α + μ := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hs]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  nlinarith [sq_nonneg ((α + μ) * x.re - α * a.re), sq_nonneg ((α + μ) * x.im - α * a.im)]

lemma entry_eq (α μ : ℝ) (hα : 0 < α) (hμ : 0 ≤ μ) (a : ℂ) :
    α * ‖((α / (α + μ) : ℝ) : ℂ) * a - a‖ ^ 2 + μ * ‖((α / (α + μ) : ℝ) : ℂ) * a‖ ^ 2
      = α * μ / (α + μ) * ‖a‖ ^ 2 := by
  have hs : 0 < α + μ := by linarith
  have h1 : ((α / (α + μ) : ℝ) : ℂ) * a - a = ((α / (α + μ) - 1 : ℝ) : ℂ) * a := by
    push_cast; ring
  rw [h1, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  field_simp
  ring

lemma comm_entry (X : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℝ) (i j : Fin n) :
    ‖(X * diagonal (fun k => (b k : ℂ)) - diagonal (fun k => (b k : ℂ)) * X) i j‖ ^ 2
      = (b i - b j) ^ 2 * ‖X i j‖ ^ 2 := by
  rw [Matrix.sub_apply, mul_diagonal, diagonal_mul]
  have h : X i j * (b j : ℂ) - (b i : ℂ) * X i j = ((b j - b i : ℝ) : ℂ) * X i j := by
    push_cast; ring
  rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The minimizer in the eigenbasis of `B`: `Xᵢⱼ = α Tᵢⱼ / (α + (bᵢ - bⱼ)²)`. -/
noncomputable def X0 (α : ℝ) (b : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ((α / (α + (b i - b j) ^ 2) : ℝ) : ℂ) * T i j

lemma X0_apply (α : ℝ) (b : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    X0 α b T i j = ((α / (α + (b i - b j) ^ 2) : ℝ) : ℂ) * T i j := rfl

lemma X0_herm (α : ℝ) (b : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsHermitian) :
    (X0 α b T).IsHermitian := by
  refine IsHermitian.ext fun i j => ?_
  have hTij := hT.apply i j
  simp only [Complex.star_def] at hTij
  simp only [X0_apply, star_mul', Complex.star_def, Complex.conj_ofReal, hTij]
  rw [show (b j - b i) ^ 2 = (b i - b j) ^ 2 by ring]

end OMA.P_mo_410423

open OMA.P_mo_410423

theorem OMA.solution : type_of% @OMA.S_mo_410423.main := by
  intro n A B hA _hB U hU b hB α hα
  subst hB
  have h1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  have h2 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.1 hU
  have key : ∀ A' : Matrix (Fin n) (Fin n) ℂ,
      α * frob (A' - A) + frob (A' * (U * diagonal (fun i => (b i : ℂ)) * star U) -
          U * diagonal (fun i => (b i : ℂ)) * star U * A') =
        ∑ i, ∑ j, (α * ‖(star U * A' * U) i j - (star U * A * U) i j‖ ^ 2 +
          (b i - b j) ^ 2 * ‖(star U * A' * U) i j‖ ^ 2) := by
    intro A'
    have f1 : frob (A' - A) = frob (star U * A' * U - star U * A * U) := by
      rw [← frob_conj U (A' - A) h2, Matrix.mul_sub, Matrix.sub_mul]
    have f2 : frob (A' * (U * diagonal (fun i => (b i : ℂ)) * star U) -
          U * diagonal (fun i => (b i : ℂ)) * star U * A') =
        frob (star U * A' * U * diagonal (fun i => (b i : ℂ)) -
          diagonal (fun i => (b i : ℂ)) * (star U * A' * U)) := by
      rw [← frob_conj U (A' * (U * diagonal (fun i => (b i : ℂ)) * star U) -
          U * diagonal (fun i => (b i : ℂ)) * star U * A') h2, Matrix.mul_sub, Matrix.sub_mul]
      congr 2
      · calc star U * (A' * (U * diagonal (fun i => (b i : ℂ)) * star U)) * U
              = star U * A' * U * diagonal (fun i => (b i : ℂ)) * (star U * U) := by
                simp only [Matrix.mul_assoc]
          _ = _ := by rw [h1, Matrix.mul_one]
      · calc star U * (U * diagonal (fun i => (b i : ℂ)) * star U * A') * U
              = (star U * U) * diagonal (fun i => (b i : ℂ)) * (star U * A' * U) := by
                simp only [Matrix.mul_assoc]
          _ = _ := by rw [h1, Matrix.one_mul]
    rw [f1, f2]
    unfold frob
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [comm_entry, Matrix.sub_apply]
  have hT : (star U * A * U).IsHermitian := by
    rw [Matrix.star_eq_conjTranspose]; exact isHermitian_conjTranspose_mul_mul U hA
  constructor
  · rw [Set.mem_setOf_eq]
    refine ⟨U * X0 α b (star U * A * U) * star U, ?_, ?_⟩
    · rw [Matrix.star_eq_conjTranspose]
      exact isHermitian_mul_mul_conjTranspose U (X0_herm α b _ hT)
    · rw [key]
      have hX : star U * (U * X0 α b (star U * A * U) * star U) * U = X0 α b (star U * A * U) := by
        calc star U * (U * X0 α b (star U * A * U) * star U) * U
            = (star U * U) * X0 α b (star U * A * U) * (star U * U) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [h1, Matrix.one_mul, Matrix.mul_one]
      rw [hX]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [X0_apply]
      exact (entry_eq α _ hα (sq_nonneg _) _).symm
  · rintro r ⟨A', _, rfl⟩
    rw [key]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact entry_ge α _ hα (sq_nonneg _) _ _
