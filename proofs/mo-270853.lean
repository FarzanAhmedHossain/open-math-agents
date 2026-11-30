import OMAStatements.S_mo_270853
import Mathlib

/-!
Proof for mo-270853. The nodes `A_j = exp((i - 1) a_j)` are pairwise distinct, because
`|A_j| = exp(-a_j)` is injective in `a_j`. Hence the first `m` columns of the matrix form an
invertible square Vandermonde matrix `W`, and padding `W⁻¹ b` with zeros gives a solution of
`A x = b` (equivalently: the coefficients of the Lagrange interpolation polynomial through the
points `(A_j, b_j)`, cf. the answer pointing to Turner's paper on the inverse of the Vandermonde
matrix). Rank-nullity then gives the dimension `n + 1 - m` of the kernel, confirming the
comment on the question that `x` is not uniquely determined.
-/

theorem OMA.solution : type_of% @OMA.S_mo_270853.main := by
  intro m n a hmn _hpos hinj
  -- the nodes are pairwise distinct
  have hre : ∀ t : ℝ, ((Complex.I - 1) * (t : ℂ)).re = -t := by
    intro t
    simp [Complex.mul_re]
  have hnode : Function.Injective (fun j => OMA.S_mo_270853.node (a j)) := by
    intro i j h
    apply hinj
    have h2 := congrArg (fun z : ℂ => ‖z‖) h
    simp only [OMA.S_mo_270853.node, Complex.norm_exp] at h2
    rw [hre, hre] at h2
    have h3 := Real.exp_injective h2
    linarith
  -- the square Vandermonde block
  set W : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.vandermonde (fun j => OMA.S_mo_270853.node (a j)) with hW
  have hdet : W.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hnode
  let E : Matrix (Fin (n + 1)) (Fin m) ℂ := fun k i => if (k : ℕ) = (i : ℕ) then 1 else 0
  have hVE : OMA.S_mo_270853.V m n a * E = W := by
    ext j i
    have hi : (i : ℕ) < n + 1 := by have := i.isLt; omega
    rw [Matrix.mul_apply, Finset.sum_eq_single (⟨i, hi⟩ : Fin (n + 1))]
    · simp [E, OMA.S_mo_270853.V, hW, Matrix.vandermonde]
    · intro k _ hk
      have hk' : (k : ℕ) ≠ (i : ℕ) := fun h => hk (Fin.ext h)
      simp [E, hk']
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hsol : ∀ b : Fin m → ℂ, ∃ x : Fin (n + 1) → ℂ,
      (OMA.S_mo_270853.V m n a).mulVec x = b := by
    intro b
    refine ⟨E.mulVec (W⁻¹.mulVec b), ?_⟩
    rw [Matrix.mulVec_mulVec, hVE, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv W (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  refine ⟨hsol, ?_⟩
  have hsurj : Function.Surjective (OMA.S_mo_270853.V m n a).mulVecLin := by
    intro b
    obtain ⟨x, hx⟩ := hsol b
    exact ⟨x, by rw [Matrix.mulVecLin_apply]; exact hx⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (OMA.S_mo_270853.V m n a).mulVecLin
  rw [LinearMap.range_eq_top.mpr hsurj] at h1
  simp only [finrank_top, Module.finrank_fin_fun] at h1
  omega
