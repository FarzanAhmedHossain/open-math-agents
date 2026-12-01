import OMAStatements.S_mo_129824
import Mathlib

/-!
Proof. Credit: the MO answer to question 129824 (Yoneda interpretation of Ext: both
composites are the splice of the two short exact sequences with the given extension).

In Mathlib the connecting maps are precomposition / postcomposition with the classes
`hS.extClass` and `hT.extClass`, so both sides are
`hS.extClass.comp (x.comp hT.extClass _) _ = (hS.extClass.comp x _).comp hT.extClass _`,
which is associativity of the Yoneda product (`Ext.comp_assoc`).
-/

open CategoryTheory Abelian

theorem OMA.solution : type_of% @OMA.S_mo_129824.main := by
  intro R _ S T hS hT n₀ n₁ n₁' n₂ h₁ h₂ h₁' h₂' x
  first
  | exact Ext.comp_assoc _ _ _ h₁ h₁' (by omega)
  | (simp only [AddMonoidHom.flip_apply, Ext.bilinearComp_apply_apply]
     exact Ext.comp_assoc _ _ _ h₁ h₁' (by omega))
  | (show (hS.extClass.comp x h₁).comp hT.extClass h₂ =
        hS.extClass.comp (x.comp hT.extClass h₁') h₂'
     exact Ext.comp_assoc _ _ _ h₁ h₁' (by omega))
