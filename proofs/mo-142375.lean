import OMAStatements.S_mo_142375
import Mathlib

/-!
Proof for mo-142375: the Moore–Penrose pseudoinverse of the (abstract) Neumann Laplacian is a
bounded linear operator, it satisfies `0 ≤ ⟪A^† f, f⟫`, and it is coercive on `range A`.

Credit: the answer at https://mathoverflow.net/questions/142375 (closed range theorem gives a
bounded right inverse on the mean-free data) and the comment there that `A^†` gives the
zero-mean solution. The argument below is a Lax–Milgram version of that answer:

* `V = (ker A)ᗮ` is closed, hence complete. The form `a(u, w) = ⟪A u, w⟫` is coercive on `V`,
  so Lax–Milgram (`IsCoercive.continuousLinearEquivOfBilin`) gives `E : V ≃L V` with
  `⟪E u, w⟫ = a(u, w)`. Put `B f = E⁻¹ (P_V f)`.
* Symmetry gives `range A ⊆ V`; hence `⟪A (B f), w⟫ = ⟪f, w⟫` for `w ∈ V` yields
  `f - A (B f) ⊥ range A`.
* `⟪B f, f⟫ = ⟪A u, u⟫ ≥ c ‖u‖²` with `u = B f`; for `f ∈ range A`, `f = A u`, so
  `‖f‖ ≤ ‖A‖ ‖u‖` and `c' = c / (‖A‖² + 1)` works.
* Two pseudoinverses differ by an element of `ker A ∩ (ker A)ᗮ = 0`.
-/

open OMA.S_mo_142375
open scoped RealInnerProductSpace

namespace OMA.P_mo_142375

theorem range_mem {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (hA : ∀ u v : H, ⟪A u, v⟫ = ⟪u, A v⟫) (v : H) :
    A v ∈ (LinearMap.ker A)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro k hk
  have hk' : A k = 0 := LinearMap.mem_ker.mp hk
  rw [real_inner_comm, hA, hk', inner_zero_right]

theorem eq_zero_of_inner_self {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : H) (h : ⟪x, x⟫ = 0) : x = 0 := by
  rw [real_inner_self_eq_norm_sq] at h
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)

/-- Two pseudoinverses agree. -/
theorem pinv_unique {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (B₁ B₂ : H → H) (h₁ : IsPinv A B₁) (h₂ : IsPinv A B₂) : B₁ = B₂ := by
  funext f
  obtain ⟨m₁, o₁⟩ := h₁ f
  obtain ⟨m₂, o₂⟩ := h₂ f
  have hdm : B₁ f - B₂ f ∈ (LinearMap.ker A)ᗮ := sub_mem m₁ m₂
  have e : A (B₁ f - B₂ f) = (f - A (B₂ f)) - (f - A (B₁ f)) := by
    rw [map_sub]; abel
  have hAd : ⟪A (B₁ f - B₂ f), A (B₁ f - B₂ f)⟫ = 0 := by
    calc ⟪A (B₁ f - B₂ f), A (B₁ f - B₂ f)⟫
        = ⟪A (B₁ f - B₂ f), (f - A (B₂ f)) - (f - A (B₁ f))⟫ := by rw [← e]
      _ = 0 := by rw [inner_sub_right, o₂, o₁, sub_zero]
  have hker : B₁ f - B₂ f ∈ LinearMap.ker A :=
    LinearMap.mem_ker.mpr (eq_zero_of_inner_self _ hAd)
  have hdd : ⟪B₁ f - B₂ f, B₁ f - B₂ f⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hker hdm
  exact sub_eq_zero.mp (eq_zero_of_inner_self _ hdd)

theorem solution : type_of% @OMA.S_mo_142375.main := by
  intro H _ _ _ A hA hc
  obtain ⟨c, hc0, hcoer⟩ := hc
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℝ H, V = (LinearMap.ker A)ᗮ := ⟨_, rfl⟩
  haveI : CompleteSpace V := by subst hV; infer_instance
  rw [← hV] at hcoer
  have hrange : ∀ v, A v ∈ V := fun v => by rw [hV]; exact range_mem A hA v
  -- the restricted bilinear form `a(u, w) = ⟪A u, w⟫` on `V`
  let a₀ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u w : V => ⟪A (u : H), (w : H)⟫)
      (fun m₁ m₂ n => by simp only [Submodule.coe_add, map_add, inner_add_left])
      (fun r m n => by
        simp only [Submodule.coe_smul, map_smul, real_inner_smul_left, smul_eq_mul])
      (fun m n₁ n₂ => by simp only [Submodule.coe_add, inner_add_right])
      (fun r m n => by simp only [Submodule.coe_smul, real_inner_smul_right, smul_eq_mul])
  have hbd : ∀ x y : V, ‖a₀ x y‖ ≤ ‖A‖ * ‖x‖ * ‖y‖ := by
    intro x y
    show ‖⟪A (x : H), (y : H)⟫‖ ≤ ‖A‖ * ‖x‖ * ‖y‖
    calc ‖⟪A (x : H), (y : H)⟫‖ ≤ ‖A (x : H)‖ * ‖(y : H)‖ := norm_inner_le_norm _ _
      _ ≤ ‖A‖ * ‖(x : H)‖ * ‖(y : H)‖ :=
          mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)
      _ = ‖A‖ * ‖x‖ * ‖y‖ := rfl
  let a : V →L[ℝ] V →L[ℝ] ℝ := a₀.mkContinuous₂ ‖A‖ hbd
  have ha : ∀ u w : V, a u w = ⟪A (u : H), (w : H)⟫ := fun u w => rfl
  have hcoerV : IsCoercive a := by
    refine ⟨c, hc0, fun u => ?_⟩
    rw [ha]
    have h := hcoer (u : H) u.2
    have hn : ‖(u : H)‖ = ‖u‖ := rfl
    rw [hn] at h
    calc c * ‖u‖ * ‖u‖ = c * ‖u‖ ^ 2 := by ring
      _ ≤ _ := h
  let E : V ≃L[ℝ] V := hcoerV.continuousLinearEquivOfBilin
  have hE : ∀ v w : V, ⟪((E v : V) : H), (w : H)⟫ = ⟪A (v : H), (w : H)⟫ := by
    intro v w
    have h := hcoerV.continuousLinearEquivOfBilin_apply v w
    rw [ha] at h
    exact h
  let P : H →L[ℝ] V := V.orthogonalProjectionOnto
  let B : H →L[ℝ] H := V.subtypeL ∘L (E.symm : V →L[ℝ] V) ∘L P
  have hBf : ∀ f, B f = ((E.symm (P f) : V) : H) := fun f => rfl
  have hBmem : ∀ f, B f ∈ V := fun f => by rw [hBf]; exact (E.symm (P f)).2
  -- key identity: `⟪A (B f), w⟫ = ⟪f, w⟫` for `w ∈ V`
  have key : ∀ f : H, ∀ w ∈ V, ⟪A (B f), w⟫ = ⟪f, w⟫ := by
    intro f w hw
    have h1 : ⟪V.starProjection f, w⟫ = ⟪A ((E.symm (P f) : V) : H), w⟫ := by
      have h := hE (E.symm (P f)) ⟨w, hw⟩
      rw [ContinuousLinearEquiv.apply_symm_apply] at h
      exact h
    have h2 : ⟪f - V.starProjection f, w⟫ = 0 := Submodule.starProjection_inner_eq_zero f w hw
    rw [inner_sub_left, sub_eq_zero] at h2
    rw [hBf, ← h1, h2]
  have hpinv : IsPinv A ⇑B := by
    intro f
    refine ⟨by rw [← hV]; exact hBmem f, fun v => ?_⟩
    rw [inner_sub_right, real_inner_comm (A (B f)) (A v), key f (A v) (hrange v),
      real_inner_comm f (A v), sub_self]
  have hBff : ∀ f, ⟪B f, f⟫ = ⟪A (B f), B f⟫ := by
    intro f
    rw [key f (B f) (hBmem f)]
    exact real_inner_comm _ _
  have hcB : ∀ f, c * ‖B f‖ ^ 2 ≤ ⟪B f, f⟫ := by
    intro f
    rw [hBff]
    exact hcoer _ (hBmem f)
  refine ⟨B, hpinv, fun B' h' => pinv_unique A B' B h' hpinv, ?_, ?_⟩
  · intro f
    exact le_trans (mul_nonneg hc0.le (sq_nonneg _)) (hcB f)
  · have hpos : 0 < ‖A‖ ^ 2 + 1 := by positivity
    refine ⟨c / (‖A‖ ^ 2 + 1), div_pos hc0 hpos, ?_⟩
    intro f hf
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hf
    -- `A x = A (B (A x))`
    have hfix : A (B (A x)) = A x := by
      have h0 := (hpinv (A x)).2 (x - B (A x))
      rw [map_sub] at h0
      exact (sub_eq_zero.mp (eq_zero_of_inner_self _ h0)).symm
    have hnorm : ‖A x‖ ≤ ‖A‖ * ‖B (A x)‖ := by
      calc ‖A x‖ = ‖A (B (A x))‖ := by rw [hfix]
        _ ≤ ‖A‖ * ‖B (A x)‖ := A.le_opNorm _
    have hsq : ‖A x‖ ^ 2 ≤ (‖A‖ ^ 2 + 1) * ‖B (A x)‖ ^ 2 := by
      have h0 : 0 ≤ ‖A x‖ := norm_nonneg _
      have h3 : ‖A x‖ ^ 2 ≤ (‖A‖ * ‖B (A x)‖) ^ 2 := pow_le_pow_left₀ h0 hnorm 2
      nlinarith [sq_nonneg ‖B (A x)‖]
    calc c / (‖A‖ ^ 2 + 1) * ‖A x‖ ^ 2
        ≤ c / (‖A‖ ^ 2 + 1) * ((‖A‖ ^ 2 + 1) * ‖B (A x)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (div_pos hc0 hpos).le
      _ = c * ‖B (A x)‖ ^ 2 := by rw [← mul_assoc, div_mul_cancel₀ c hpos.ne']
      _ ≤ ⟪B (A x), A x⟫ := hcB (A x)

end OMA.P_mo_142375

theorem OMA.solution : type_of% @OMA.S_mo_142375.main := by
  exact OMA.P_mo_142375.solution
