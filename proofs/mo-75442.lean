import OMAStatements.S_mo_75442

/-!
# mo-75442: Is a Nisnevich sheaf determined by its values at all residue-field points?

Source: https://mathoverflow.net/questions/75442
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain
Credit: the counterexample idea (nilpotent sections are invisible at residue fields) is the
questioner's own, @joaonevess, from their answer to the MathOverflow question.

Answer: no. Let `D = ℚ[ε]` be the dual numbers and `X = Spec D`. The representable presheaf
`yoneda.obj X` is a sheaf for the fppf topology (Mathlib: the fpqc topology is subcanonical), and
the Nisnevich topology of the statement is coarser than the fppf topology (its covering families
are étale, and étale morphisms are flat and locally of finite presentation), so it is a Nisnevich
sheaf. The two sections `𝟙 X` and `Spec.map φ`, where `φ : D → D` sends `a + bε` to `a`, are
distinct, but they agree after restriction to every `Spec κ(x)`: a ring map `g : D → K` to a field
kills `bε` (its square is `0`), so `g ∘ φ = g`.
-/

namespace OMA.P_mo_75442

open AlgebraicGeometry CategoryTheory Opposite OMA.S_mo_75442

/-- The dual numbers over `ℚ`. -/
abbrev D : Type := DualNumber ℚ

/-- The ring map `a + bε ↦ a` of the dual numbers. -/
noncomputable def φ : D →+* D :=
  (TrivSqZeroExt.inlHom ℚ ℚ).comp (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom

/-- The scheme `Spec ℚ[ε]`. -/
abbrev X : Scheme.{0} := Spec (CommRingCat.of D)

/-- Any ring map from the dual numbers to a field factors through `φ`. -/
theorem key (K : Type) [Field K] (g : D →+* K) (a : D) : g (φ a) = g a := by
  have h0 : g (TrivSqZeroExt.inr (TrivSqZeroExt.snd a)) = 0 := by
    have hsq : g (TrivSqZeroExt.inr (TrivSqZeroExt.snd a)) *
        g (TrivSqZeroExt.inr (TrivSqZeroExt.snd a)) = 0 := by
      rw [← map_mul, TrivSqZeroExt.inr_mul_inr]
      exact map_zero g
    exact mul_self_eq_zero.mp hsq
  conv_rhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq a]
  rw [map_add, h0, add_zero]
  rfl

theorem nisnevich_le_fppf : nisnevichTopology ≤ Scheme.fppfTopology := by
  apply Precoverage.toGrothendieck_mono
  have h1 : Scheme.etalePrecoverage ≤ Scheme.fppfPrecoverage :=
    Scheme.precoverage_mono (fun _ _ f (hf : Etale f) => ⟨inferInstance, inferInstance⟩)
  intro Y S hS
  exact h1 Y hS.1

theorem isSheaf_X : Presieve.IsSheaf nisnevichTopology (yoneda.obj X) :=
  Presieve.isSheaf_of_le _ nisnevich_le_fppf
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

end OMA.P_mo_75442

open AlgebraicGeometry CategoryTheory Opposite OMA.P_mo_75442 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75442.main) := by
  intro h
  have hinj := h (yoneda.obj X) isSheaf_X X
  have heq : 𝟙 X = Spec.map (CommRingCat.ofHom φ) := by
    apply hinj
    funext x
    show X.fromSpecResidueField x ≫ 𝟙 X = X.fromSpecResidueField x ≫ Spec.map (CommRingCat.ofHom φ)
    rw [Category.comp_id]
    generalize X.fromSpecResidueField x = f
    rw [← Spec.map_preimage f, ← Spec.map_comp]
    congr 1
    ext a
    exact (key _ (Spec.preimage f).hom a).symm
  have h2 : CommRingCat.ofHom φ = 𝟙 (CommRingCat.of D) := Spec.map_eq_id.mp heq.symm
  have h3 := congrArg (fun k : CommRingCat.of D ⟶ CommRingCat.of D =>
    TrivSqZeroExt.snd (k.hom DualNumber.eps)) h2
  change (0 : ℚ) = 1 at h3
  exact zero_ne_one h3
