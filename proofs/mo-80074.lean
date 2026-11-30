import OMAStatements.S_mo_80074

/-!
# mo-80074: Commuting Grothendieck topologies

Source: https://mathoverflow.net/questions/80074
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain
Credit: the counterexample is the one given in the answer by the MathOverflow user "name"
under the question.

Answer: no. Take the category `A → B ⇉ C → D` (with unique arrows `A → C`, `A → D`, `B → D`),
`J₁` = sieves containing every arrow out of `A, B, C` (only nontrivial cover: `C → D` covers `D`)
and `J₂` = sieves containing every arrow out of `A, C, D` (only nontrivial cover: `A → B` covers
`B`). Every `J₁ ⊔ J₂`-covering sieve is already `J₁`- or `J₂`-covering, so the two-stage
hypothesis holds. The presheaf `F` with `F A = F C = 1`, `F B = 2`, `F D = ∅` (the two arrows
`B → C` restricting to the two different points) is a `J₁`-sheaf. In its `J₂`-sheafification `P`
the two restrictions of the point `s` of `P C` to `B` agree (they agree on the `J₂`-cover
`A → B`), so the restrictions of `s` form a compatible family on the `J₁`-cover of `D`. If `P`
were a `J₁`-sheaf it would glue to a point of `P D`, which the lift of `F → G` to the `J₂`-sheaf
`G` (`G A = G B = G C = 1`, `G D = ∅`) would send to a point of the empty set.
-/

open CategoryTheory Opposite

namespace OMA.P_mo_80074

inductive Obj | A | B | C | D
  deriving DecidableEq

inductive Hom : Obj → Obj → Type
  | id (X : Obj) : Hom X X
  | a : Hom .A .B
  | ac : Hom .A .C
  | ad : Hom .A .D
  | h (i : Bool) : Hom .B .C
  | bd : Hom .B .D
  | g : Hom .C .D

def Hom.comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  | _, _, _, .id _, f => f
  | _, _, _, .a, .id _ => .a
  | _, _, _, .a, .h _ => .ac
  | _, _, _, .a, .bd => .ad
  | _, _, _, .ac, .id _ => .ac
  | _, _, _, .ac, .g => .ad
  | _, _, _, .ad, .id _ => .ad
  | _, _, _, .h i, .id _ => .h i
  | _, _, _, .h _, .g => .bd
  | _, _, _, .bd, .id _ => .bd
  | _, _, _, .g, .id _ => .g

instance : SmallCategory Obj where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

/-- Topology of sieves containing every arrow whose source satisfies `P`. -/
def JP (P : Obj → Prop) : GrothendieckTopology Obj where
  sieves X := {S | ∀ (Y : Obj) (f : Y ⟶ X), P Y → S.arrows f}
  top_mem' X := fun _ _ _ => trivial
  pullback_stable' X Y S f hS := fun Z k hZ => hS Z (k ≫ f) hZ
  transitive' X S hS R hR := fun Y f hY => by
    have := hR (hS Y f hY) Y (𝟙 Y) hY
    simpa [Sieve.pullback_apply] using this

theorem mem_JP {P : Obj → Prop} {X : Obj} {S : Sieve X} :
    S ∈ JP P X ↔ ∀ (Y : Obj) (f : Y ⟶ X), P Y → S.arrows f := Iff.rfl

theorem JP_mono {P Q : Obj → Prop} (h : ∀ Y, Q Y → P Y) : JP P ≤ JP Q :=
  GrothendieckTopology.le_def.2 fun _ _ hS =>
    mem_JP.2 fun Y f hY => mem_JP.1 hS Y f (h Y hY)

abbrev J₁ : GrothendieckTopology Obj := JP (fun Y => Y ≠ Obj.D)
abbrev J₂ : GrothendieckTopology Obj := JP (fun Y => Y ≠ Obj.B)

theorem mem_of_id {X Y : Obj} {S : Sieve X} (h : S.arrows (𝟙 X)) (f : Y ⟶ X) : S.arrows f := by
  simpa using S.downward_closed h f

theorem ts_of_J1 {X : Obj} {S : Sieve X} (hS : S ∈ J₁ X) : OMA.S_mo_80074.TwoStage J₁ J₂ S :=
  ⟨⊤, J₂.top_mem X, fun _ f _ => J₁.pullback_stable f hS⟩

theorem ts_of_J2 {X : Obj} {S : Sieve X} (hS : S ∈ J₂ X) : OMA.S_mo_80074.TwoStage J₁ J₂ S :=
  ⟨S, hS, fun _ f hf => mem_JP.2 fun _ k _ => S.downward_closed hf k⟩

theorem hyp : ∀ (X : Obj) (S : Sieve X), S ∈ (J₁ ⊔ J₂) X → OMA.S_mo_80074.TwoStage J₁ J₂ S := by
  intro X S hS
  have hle : J₁ ⊔ J₂ ≤ JP (fun Y => Y ≠ Obj.D ∧ Y ≠ Obj.B) :=
    sup_le (JP_mono fun _ h => h.1) (JP_mono fun _ h => h.2)
  have hS' := mem_JP.1 (GrothendieckTopology.le_def.1 hle X hS)
  cases X with
  | A => exact ts_of_J1 (mem_JP.2 fun _ f _ =>
      mem_of_id (hS' Obj.A (𝟙 _) ⟨by decide, by decide⟩) f)
  | C => exact ts_of_J1 (mem_JP.2 fun _ f _ =>
      mem_of_id (hS' Obj.C (𝟙 _) ⟨by decide, by decide⟩) f)
  | B =>
    refine ts_of_J2 (mem_JP.2 fun Y f hY => ?_)
    change Hom _ _ at f
    cases f
    · exact absurd rfl hY
    · exact hS' Obj.A Hom.a ⟨by decide, by decide⟩
  | D =>
    refine ts_of_J1 (mem_JP.2 fun Y f hY => ?_)
    change Hom _ _ at f
    cases f
    · exact absurd rfl hY
    · exact hS' Obj.A Hom.ad ⟨by decide, by decide⟩
    · exact S.downward_closed (hS' Obj.C Hom.g ⟨by decide, by decide⟩) (Hom.h true)
    · exact hS' Obj.C Hom.g ⟨by decide, by decide⟩

/-! The presheaves `F` and `G`. -/

def Fobj : Obj → Type
  | .A => Unit
  | .B => Bool
  | .C => Unit
  | .D => Empty

def Fmap : {X Y : Obj} → Hom X Y → Fobj Y → Fobj X
  | _, _, .id _ => fun x => x
  | _, _, .a => fun _ => ()
  | _, _, .ac => fun _ => ()
  | _, _, .ad => fun _ => ()
  | _, _, .h i => fun _ => i
  | _, _, .bd => fun e => Empty.elim e
  | _, _, .g => fun _ => ()

theorem Fmap_comp {X Y Z : Obj} (u : Hom X Y) (v : Hom Y Z) :
    Fmap (Hom.comp u v) = Fmap u ∘ Fmap v := by
  cases u <;> cases v <;> funext x <;> first | rfl | cases x

def F : Objᵒᵖ ⥤ Type where
  obj X := Fobj X.unop
  map f := TypeCat.ofHom (Fmap f.unop)
  map_id _ := rfl
  map_comp f g := by
    show TypeCat.ofHom (Fmap (Hom.comp g.unop f.unop)) = _
    rw [Fmap_comp]
    rfl

def Gobj : Obj → Type
  | .A => Unit
  | .B => Unit
  | .C => Unit
  | .D => Empty

def Gmap : {X Y : Obj} → Hom X Y → Gobj Y → Gobj X
  | _, _, .id _ => fun x => x
  | _, _, .a => fun _ => ()
  | _, _, .ac => fun _ => ()
  | _, _, .ad => fun _ => ()
  | _, _, .h _ => fun _ => ()
  | _, _, .bd => fun _ => ()
  | _, _, .g => fun _ => ()

theorem Gmap_comp {X Y Z : Obj} (u : Hom X Y) (v : Hom Y Z) :
    Gmap (Hom.comp u v) = Gmap u ∘ Gmap v := by
  cases u <;> cases v <;> funext x <;> first | rfl | cases x

def G : Objᵒᵖ ⥤ Type where
  obj X := Gobj X.unop
  map f := TypeCat.ofHom (Gmap f.unop)
  map_id _ := rfl
  map_comp f g := by
    show TypeCat.ofHom (Gmap (Hom.comp g.unop f.unop)) = _
    rw [Gmap_comp]
    rfl

def etaFun : (X : Obj) → Fobj X → Gobj X
  | .A => fun _ => ()
  | .B => fun _ => ()
  | .C => fun _ => ()
  | .D => fun e => e

theorem eta_nat {X Y : Obj} (f : Hom X Y) : etaFun X ∘ Fmap f = Gmap f ∘ etaFun Y := by
  cases f <;> funext x <;> first | rfl | cases x

def eta : F ⟶ G where
  app X := TypeCat.ofHom (etaFun X.unop)
  naturality X Y f := by
    show TypeCat.ofHom (etaFun Y.unop ∘ Fmap f.unop) = TypeCat.ofHom (Gmap f.unop ∘ etaFun X.unop)
    rw [eta_nat]

theorem isSheafFor_of_id {P : Objᵒᵖ ⥤ Type} {X : Obj} {S : Sieve X} (h : S.arrows (𝟙 X)) :
    Presieve.IsSheafFor P (S : Presieve X) := by
  obtain rfl := Sieve.id_mem_iff_eq_top.1 h
  exact Presieve.isSheafFor_top P

theorem F_isSheaf : Presheaf.IsSheaf J₁ F := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hS
  have hS' := mem_JP.1 hS
  cases X with
  | A => exact isSheafFor_of_id (hS' _ _ (by decide))
  | B => exact isSheafFor_of_id (hS' _ _ (by decide))
  | C => exact isSheafFor_of_id (hS' _ _ (by decide))
  | D =>
    intro x hx
    have hg : S.arrows Hom.g := hS' Obj.C Hom.g (by decide)
    have key : true = false := hx (Hom.h true) (Hom.h false) hg hg rfl
    exact absurd key (by decide)

theorem G_isSheaf : Presheaf.IsSheaf J₂ G := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hS
  have hS' := mem_JP.1 hS
  cases X with
  | A => exact isSheafFor_of_id (hS' _ _ (by decide))
  | C => exact isSheafFor_of_id (hS' _ _ (by decide))
  | D => exact isSheafFor_of_id (hS' _ _ (by decide))
  | B =>
    intro x _
    refine ⟨(), fun Y f hf => ?_, fun y _ => rfl⟩
    change Hom _ _ at f
    cases f <;> rfl

/-- The sieve on `B` of arrows out of `A`. -/
def SB : Sieve Obj.B where
  arrows Y _ := Y = Obj.A
  downward_closed {Y Z f} hY k := by
    subst hY
    change Hom _ _ at k
    cases k
    rfl

/-- The sieve on `D` of arrows out of objects other than `D`. -/
def SD : Sieve Obj.D where
  arrows Y _ := Y ≠ Obj.D
  downward_closed {Y Z f} hY k := by
    rintro rfl
    change Hom _ _ at k
    cases k
    exact hY rfl

def toC : (Y : Obj) → Y ≠ Obj.D → (Y ⟶ Obj.C)
  | .A, _ => Hom.ac
  | .B, _ => Hom.h true
  | .C, _ => Hom.id Obj.C
  | .D, h => absurd rfl h

end OMA.P_mo_80074

open OMA.P_mo_80074 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_80074.main) := by
  intro H
  obtain ⟨h1, -⟩ := H Obj J₁ J₂ hyp F F_isSheaf
  set P := J₂.sheafify F with hPdef
  have hP2 : Presieve.IsSheaf J₂ P :=
    (isSheaf_iff_isSheaf_of_type J₂ P).1 (J₂.sheafify_isSheaf F)
  have hP1 : Presieve.IsSheaf J₁ P := (isSheaf_iff_isSheaf_of_type J₁ P).1 h1
  let s : P.obj (op Obj.C) := (J₂.toSheafify F).app (op Obj.C) ()
  have hSB : SB ∈ J₂ Obj.B := by
    refine mem_JP.2 fun Y f hY => ?_
    change Hom _ _ at f
    cases f
    · exact absurd rfl hY
    · rfl
  have hB : P.map (Hom.h true : Obj.B ⟶ Obj.C).op s = P.map (Hom.h false : Obj.B ⟶ Obj.C).op s := by
    apply (hP2 SB hSB).isSeparatedFor.ext
    intro Y f hf
    change Y = Obj.A at hf
    subst hf
    change Hom _ _ at f
    cases f
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
    rfl
  have key : ∀ (Z : Obj) (u v : Z ⟶ Obj.C), P.map u.op s = P.map v.op s := by
    intro Z u v
    change Hom _ _ at u v
    cases u <;> cases v
    · rfl
    · rfl
    · rename_i i j
      cases i <;> cases j
      · rfl
      · exact hB.symm
      · exact hB
      · rfl
  have hSD : SD ∈ J₁ Obj.D := mem_JP.2 fun _ _ hY => hY
  let x : Presieve.FamilyOfElements P (SD : Presieve Obj.D) :=
    fun Y _ hf => P.map (toC Y hf).op s
  have hx : x.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ _
    simp only [x]
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
    exact key Z _ _
  obtain ⟨t, -, -⟩ := hP1 SD hSD x hx
  exact Empty.elim ((J₂.sheafifyLift eta G_isSheaf).app (op Obj.D) t)
