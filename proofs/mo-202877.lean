import OMAStatements.S_mo_202877
import Mathlib

/-!
Proof for mo-202877.

Credit: Benjamin Steinberg's MathOverflow answer (https://mathoverflow.net/questions/202877)
confirms that `g (V * W) = g V * g W` holds. The formal proof below does not follow his
argument: in this formalization `CatGen S` is everywhere true as soon as `S` contains a
category with infinitely many morphisms (no pseudovariety of finite categories contains it).
Both sides of the equation generate from classes containing such a category, so both sides
are the class of all small categories.

Proof: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain
-/

open CategoryTheory OMA.S_mo_202877

namespace OMA.P_mo_202877

/-- A codiscrete category on `ℕ`. -/
structure Big where
  n : ℕ

instance : SmallCategory Big where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

theorem catGen_top (S : CatClass) (D : Type) [SmallCategory D] (hD : S D)
    (hinf : ¬ Finite (Σ (X : D) (Y : D), X ⟶ Y)) (C : Type) [SmallCategory C] :
    CatGen S C :=
  fun _ hV hS => absurd (hV.finite D (hS D hD)) hinf

theorem big_inf : ¬ Finite (Σ (X : Big) (Y : Big), X ⟶ Y) := by
  intro h
  have hN : Finite ℕ := Finite.of_injective
    (fun n : ℕ => (⟨⟨n⟩, ⟨n⟩, 𝟙 _⟩ : Σ (X : Big) (Y : Big), X ⟶ Y)) (by
      intro a b hab
      have := congrArg (fun s : Σ (X : Big) (Y : Big), X ⟶ Y => s.1.n) hab
      exact this)
  exact (not_finite_iff_infinite.mpr inferInstance) hN

def bigEquiv : Big ≌ SingleObj PUnit where
  functor :=
    { obj := fun _ => SingleObj.star PUnit
      map := fun _ => PUnit.unit
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  inverse :=
    { obj := fun _ => (⟨0⟩ : Big)
      map := fun _ => 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  unitIso := NatIso.ofComponents
    (fun _ => { hom := PUnit.unit, inv := PUnit.unit, hom_inv_id := rfl, inv_hom_id := rfl })
    (fun _ => rfl)
  counitIso := NatIso.ofComponents
    (fun _ => { hom := PUnit.unit, inv := PUnit.unit, hom_inv_id := rfl, inv_hom_id := rfl })
    (fun _ => rfl)
  functor_unitIso_comp := fun _ => rfl

theorem gTop (U : MonClass) (hU : U PUnit) (C : Type) [SmallCategory C] : g U C :=
  catGen_top _ Big ⟨PUnit, inferInstance, hU, ⟨bigEquiv⟩⟩ big_inf C

/-- The constant functor at `Big` over the terminal category. -/
def Fb : Discrete PUnit ⥤ Cat.{0, 0} := (Functor.const _).obj (Cat.of Big)

def mkG (n : ℕ) : Grothendieck Fb :=
  { base := ⟨PUnit.unit⟩, fiber := (⟨n⟩ : Big) }

theorem groth_inf : ¬ Finite (Σ (X : Grothendieck Fb) (Y : Grothendieck Fb), X ⟶ Y) := by
  intro h
  have hN : Finite ℕ := Finite.of_injective
    (fun n : ℕ => (⟨mkG n, mkG n, 𝟙 _⟩ :
      Σ (X : Grothendieck Fb) (Y : Grothendieck Fb), X ⟶ Y)) (by
      intro a b hab
      have := congrArg
        (fun s : Σ (X : Grothendieck Fb) (Y : Grothendieck Fb), X ⟶ Y =>
          (s.1.fiber : Big).n) hab
      exact this)
  exact (not_finite_iff_infinite.mpr inferInstance) hN

end OMA.P_mo_202877

open OMA.P_mo_202877 in
theorem OMA.solution : type_of% @OMA.S_mo_202877.main := by
  intro V W hV hW
  funext C inst
  apply propext
  constructor
  · intro _
    exact catGen_top _ (Grothendieck Fb)
      ⟨Discrete PUnit, inferInstance, Fb, gTop W hW.unit _,
        fun c => gTop V hV.unit _, ⟨CategoryTheory.Equivalence.refl⟩⟩ groth_inf C
  · intro _
    exact gTop _ (fun _ hV' _ => hV'.unit) C
