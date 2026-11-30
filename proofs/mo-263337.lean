import OMAStatements.S_mo_263337
import Mathlib

/-!
Proof for mo-263337. Following the comment on the question that one gets "an isomorphism at
the level of Banach $C(X)$-modules": the induced map `H ⧸ ker T → ran T` is a continuous
`C(X)`-linear bijection, and it is open by the open mapping theorem (applied to the surjection
`H → ran T` of complex Banach spaces; `ran T` is complete since it is closed). Only the Banach
structure is used, not the inner products.
-/

/-- The first isomorphism theorem for a continuous linear map with closed range between
Banach spaces that are also `A`-modules compatibly with the complex scalars. -/
private theorem key {A H K : Type*} [Ring A] [SMul ℂ A]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [Module A H]
    [IsScalarTower ℂ A H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K] [Module A K] [IsScalarTower ℂ A K]
    (f : H →ₗ[A] K) (hf : Continuous f) (hT : IsClosed (LinearMap.range f : Set K)) :
    ∃ e : (H ⧸ LinearMap.ker f) ≃ₗ[A] LinearMap.range f,
      Continuous e ∧ Continuous e.symm ∧
        ∀ x : H, (e (Submodule.Quotient.mk x) : K) = f x := by
  let e := LinearMap.quotKerEquivRange f
  have he : ∀ x : H, (e (Submodule.Quotient.mk x) : K) = f x := fun x =>
    LinearMap.quotKerEquivRange_apply_mk f x
  haveI : CompleteSpace (LinearMap.range f) := hT.completeSpace_coe
  have gcont : Continuous ((f.rangeRestrict).restrictScalars ℂ) := by
    first
      | exact hf.subtype_mk fun x => LinearMap.mem_range_self f x
      | exact continuous_induced_rng.2 hf
  let g : H →L[ℂ] LinearMap.range f := ⟨(f.rangeRestrict).restrictScalars ℂ, gcont⟩
  have hgs : Function.Surjective g := f.surjective_rangeRestrict
  have hgo : IsOpenMap g := g.isOpenMap hgs
  have hge : (g : H → LinearMap.range f) = (e : _ → _) ∘ (LinearMap.ker f).mkQ := by
    funext x
    apply Subtype.ext
    exact (he x).symm
  have hcont : Continuous e := by
    rw [(Submodule.isQuotientMap_mkQ (LinearMap.ker f)).continuous_iff]
    first
      | (rw [← hge]; exact g.continuous)
      | (convert g.continuous using 1; exact hge.symm)
  have hopen : IsOpenMap e := by
    intro U hU
    have himg : (e : _ → _) '' U = g '' ((LinearMap.ker f).mkQ ⁻¹' U) := by
      rw [hge, Set.image_comp, Set.image_preimage_eq _ (Submodule.mkQ_surjective _)]
    rw [himg]
    exact hgo _ (hU.preimage (Submodule.isQuotientMap_mkQ _).continuous)
  let h := Homeomorph.homeomorphOfContinuousOpen e.toEquiv (by exact hcont) (by exact hopen)
  exact ⟨e, hcont, by exact h.symm.continuous, he⟩

theorem OMA.solution : type_of% @OMA.S_mo_263337.main := by
  intro X _ _ _ H K _ _ _ _ _ _ _ _ _ _ _ _ T hT
  exact key (T : H →ₗ[C(X, ℂ)] K) T.continuous hT
