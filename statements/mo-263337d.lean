import Mathlib

namespace DiagA
open scoped ComplexOrder
variable (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (H K : Type)
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [Module C(X, ℂ) H]
  [IsScalarTower ℂ C(X, ℂ) H] [CStarModule C(X, ℂ) H]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K] [Module C(X, ℂ) K]
  [IsScalarTower ℂ C(X, ℂ) K] [CStarModule C(X, ℂ) K]
  (T : H →L[C(X, ℂ)] K)
example : Submodule C(X, ℂ) H := LinearMap.ker T
example : Type := H ⧸ LinearMap.ker T
example : Module C(X, ℂ) (H ⧸ LinearMap.ker T) := inferInstance
example : TopologicalSpace (H ⧸ LinearMap.ker T) := inferInstance
example : Module C(X, ℂ) (LinearMap.range T) := inferInstance
example : Type := (H ⧸ LinearMap.ker T) ≃ₗ[C(X, ℂ)] LinearMap.range T
example : Type := (H ⧸ LinearMap.ker (T : H →ₗ[C(X, ℂ)] K)) ≃ₗ[C(X, ℂ)] LinearMap.range (T : H →ₗ[C(X, ℂ)] K)
end DiagA

namespace DiagB
variable (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (H K : Type)
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [Module C(X, ℂ) H]
  [IsScalarTower ℂ C(X, ℂ) H]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K] [Module C(X, ℂ) K]
  [IsScalarTower ℂ C(X, ℂ) K]
  (T : H →L[C(X, ℂ)] K)
example : Submodule C(X, ℂ) H := LinearMap.ker T
example : Type := H ⧸ LinearMap.ker T
example : Module C(X, ℂ) (H ⧸ LinearMap.ker T) := inferInstance
example : Type := (H ⧸ LinearMap.ker T) ≃ₗ[C(X, ℂ)] LinearMap.range T
end DiagB

namespace DiagC
variable (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (H K : Type)
  [NormedAddCommGroup H] [Module C(X, ℂ) H] [NormedAddCommGroup K] [Module C(X, ℂ) K]
  (T : H →L[C(X, ℂ)] K)
example : Type := H ⧸ LinearMap.ker T
example : Type := (H ⧸ LinearMap.ker T) ≃ₗ[C(X, ℂ)] LinearMap.range T
end DiagC

namespace DiagD
theorem key {A H K : Type*} [Ring A] [SMul ℂ A]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [Module A H]
    [IsScalarTower ℂ A H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] [Module A K] [IsScalarTower ℂ A K]
    (f : H →ₗ[A] K) (hf : Continuous f) (hT : IsClosed (LinearMap.range f : Set K)) :
    ∃ e : (H ⧸ LinearMap.ker f) ≃ₗ[A] LinearMap.range f,
      Continuous e ∧ Continuous e.symm ∧
        ∀ x : H, (e (Submodule.Quotient.mk x) : K) = f x := by
  let e := LinearMap.quotKerEquivRange f
  have he : ∀ x : H, (e (Submodule.Quotient.mk x) : K) = f x := fun x =>
    LinearMap.quotKerEquivRange_apply_mk f x
  haveI : CompleteSpace (LinearMap.range f) := hT.completeSpace_coe
  have gcont : Continuous ((f.rangeRestrict).restrictScalars ℂ) :=
    continuous_induced_rng.2 hf
  let g : H →L[ℂ] LinearMap.range f := ⟨(f.rangeRestrict).restrictScalars ℂ, gcont⟩
  have hgs : Function.Surjective g := f.surjective_rangeRestrict
  have hgo : IsOpenMap g := g.isOpenMap hgs
  have hge : (g : H → LinearMap.range f) = (e : _ → _) ∘ (LinearMap.ker f).mkQ := by
    funext x
    apply Subtype.ext
    exact (he x).symm
  have hcont : Continuous e := by
    rw [(Submodule.isQuotientMap_mkQ (LinearMap.ker f)).continuous_iff, ← hge]
    exact g.continuous
  have hopen : IsOpenMap e := by
    intro U hU
    have himg : (e : _ → _) '' U = g '' ((LinearMap.ker f).mkQ ⁻¹' U) := by
      rw [hge, Set.image_comp, Set.image_preimage_eq _ (Submodule.mkQ_surjective _)]
    rw [himg]
    exact hgo _ (hU.preimage (Submodule.isQuotientMap_mkQ _).continuous)
  let h := Homeomorph.homeomorphOfContinuousOpen e.toEquiv hcont hopen
  exact ⟨e, hcont, h.symm.continuous, he⟩
end DiagD
