import OMAStatements.S_mo_311851

/-!
# mo-311851: Continuous functions and representing measures on the weak dual

Source: https://mathoverflow.net/questions/311851
Formalization: AI-generated with claude-code (claude-sonnet-5-5), submitted by @FarzanAhmedHossain
Credit: the argument is the one of the self-answer under the MathOverflow question (joaonevess).

Take for the closed subset `S` the weak-star closed unit ball of `A*`. The point evaluations
`x ↦ ev_x` land in `S`, give a continuous map `δ : X → S`, and `ν` is the pushforward
`μ.map δ`. The integral identity is change of variables. For regularity: the variation of the
pushforward is at most the pushforward of the variation, and testing `F` against the unit ball
shows that their total masses agree (this is where `‖μ‖ = ‖F‖` is used), hence they are equal;
the pushforward of a regular finite measure by a continuous map into a Hausdorff space is regular.
-/

open scoped ZeroAtInfty
open MeasureTheory MeasureTheory.VectorMeasure

namespace OMA.P_mo_311851

variable {X 𝕜 : Type*} [TopologicalSpace X] [RCLike 𝕜]

lemma norm_apply_le (f : C₀(X, 𝕜)) (x : X) : ‖f x‖ ≤ ‖f‖ := by
  have h := f.toBCF.norm_coe_le_norm x
  rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at h
  exact h

/-- evaluation at `x` as a linear functional on `A`. -/
noncomputable def evalLin (A : Submodule 𝕜 C₀(X, 𝕜)) (x : X) : A →ₗ[𝕜] 𝕜 where
  toFun a := (a.val : C₀(X, 𝕜)) x
  map_add' a b := by first | rfl | simp
  map_smul' c a := by first | rfl | simp

/-- evaluation at `x` as a continuous functional on `A`. -/
noncomputable def evalAt (A : Submodule 𝕜 C₀(X, 𝕜)) (x : X) : StrongDual 𝕜 A :=
  LinearMap.mkContinuous (evalLin A x) 1 (fun a : A => by
    show ‖(a.val : C₀(X, 𝕜)) x‖ ≤ 1 * ‖a‖
    rw [one_mul]
    exact norm_apply_le a.val x)

lemma evalAt_apply (A : Submodule 𝕜 C₀(X, 𝕜)) (x : X) (a : A) :
    evalAt A x a = (a.val : C₀(X, 𝕜)) x := rfl

/-- the weak-star closed unit ball -/
def ballSet (A : Submodule 𝕜 C₀(X, 𝕜)) : Set (WeakDual 𝕜 A) :=
  {ℓ | ∀ a : A, ‖ℓ a‖ ≤ ‖a‖}

lemma isClosed_ballSet (A : Submodule 𝕜 C₀(X, 𝕜)) : IsClosed (ballSet A) := by
  have : ballSet A = ⋂ a : A, {ℓ : WeakDual 𝕜 A | ‖ℓ a‖ ≤ ‖a‖} := by
    ext ℓ
    simp [ballSet]
  rw [this]
  exact isClosed_iInter fun a =>
    isClosed_le ((WeakDual.eval_continuous a).norm) continuous_const

lemma continuous_evalAt (A : Submodule 𝕜 C₀(X, 𝕜)) :
    Continuous fun x : X => (StrongDual.toWeakDual (evalAt A x) : WeakDual 𝕜 A) := by
  refine WeakDual.continuous_of_continuous_eval fun a => ?_
  show Continuous fun x => (a.val : C₀(X, 𝕜)) x
  exact a.val.continuous

lemma evalAt_mem (A : Submodule 𝕜 C₀(X, 𝕜)) (x : X) :
    (StrongDual.toWeakDual (evalAt A x) : WeakDual 𝕜 A) ∈ ballSet A := by
  intro a
  show ‖(a.val : C₀(X, 𝕜)) x‖ ≤ ‖a‖
  exact norm_apply_le a.val x

noncomputable def delta (A : Submodule 𝕜 C₀(X, 𝕜)) : C(X, ballSet A) where
  toFun x := ⟨StrongDual.toWeakDual (evalAt A x), evalAt_mem A x⟩
  continuous_toFun := (continuous_evalAt A).subtype_mk _

noncomputable def Jmap (A : Submodule 𝕜 C₀(X, 𝕜)) : A →ₗ[𝕜] C(WeakDual 𝕜 A, 𝕜) where
  toFun a := ⟨fun ℓ => ℓ a, WeakDual.eval_continuous a⟩
  map_add' a b := by
    ext ℓ
    show ℓ (a + b) = ℓ a + ℓ b
    exact map_add ℓ a b
  map_smul' c a := by
    ext ℓ
    show ℓ (c • a) = c • ℓ a
    exact map_smul ℓ c a

lemma Jmap_apply (A : Submodule 𝕜 C₀(X, 𝕜)) (a : A) (ℓ : WeakDual 𝕜 A) :
    Jmap A a ℓ = ℓ a := rfl

lemma Jmap_injective (A : Submodule 𝕜 C₀(X, 𝕜)) : Function.Injective (Jmap A) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hne
  obtain ⟨g, -, hg⟩ := exists_dual_vector'' 𝕜 a
  have h1 : Jmap A a (StrongDual.toWeakDual g) = 0 := by simp [ha]
  have h2 : Jmap A a (StrongDual.toWeakDual g) = ((‖a‖ : ℝ) : 𝕜) := hg
  rw [h2] at h1
  have h3 : ‖a‖ = 0 := by exact_mod_cast h1
  have h4 : a = 0 := by
    first
      | exact norm_eq_zero.mp h3
      | simpa using h3
      | (rwa [norm_eq_zero] at h3)
  exact hne h4

variable [MeasurableSpace X] [BorelSpace X]

theorem final (A : Submodule 𝕜 C₀(X, 𝕜))
    [MeasurableSpace (ballSet A)] [BorelSpace (ballSet A)]
    (F : StrongDual 𝕜 A) (μ : VectorMeasure X 𝕜)
    (hfin : IsFiniteMeasure μ.variation) (hreg : μ.variation.Regular)
    (hnorm : (μ.variation Set.univ).toReal =
      sSup ((fun a : A => ‖F a‖) '' {a : A | ‖a‖ ≤ 1}))
    (hF : ∀ a : A, F a = μ.integral (fun x => a.val x) (ContinuousLinearMap.mul ℝ 𝕜)) :
    ∃ ν : VectorMeasure (ballSet A) 𝕜, ν.variation.Regular ∧
      (∀ E : Set (ballSet A), MeasurableSet E → ν E = μ ((delta A : X → ballSet A) ⁻¹' E)) ∧
      (∀ a : A, F a =
        ν.integral (fun s => Jmap A a s.val) (ContinuousLinearMap.mul ℝ 𝕜)) := by
  classical
  have hφ : Continuous (delta A) := (delta A).continuous
  have hφm : Measurable (delta A : X → ballSet A) := hφ.measurable
  obtain ⟨ν, hν⟩ : ∃ ν : VectorMeasure (ballSet A) 𝕜, ν = μ.map (delta A : X → ballSet A) :=
    ⟨_, rfl⟩
  haveI : IsFiniteMeasure ν.variation := by
    rw [hν]; infer_instance
  have hvar_le : ν.variation ≤ Measure.map (delta A : X → ballSet A) μ.variation := by
    rw [hν]; exact variation_map_le
  have happly : ∀ E : Set (ballSet A), MeasurableSet E →
      ν E = μ ((delta A : X → ballSet A) ⁻¹' E) := by
    intro E hE
    rw [hν]
    exact VectorMeasure.map_apply μ hφm hE
  have hint : ∀ a : A, F a =
      ν.integral (fun s => Jmap A a s.val) (ContinuousLinearMap.mul ℝ 𝕜) := by
    intro a
    rw [hF a, hν]
    have hfcont : Continuous (fun s : ballSet A => Jmap A a s.val) :=
      (Jmap A a).continuous.comp continuous_subtype_val
    have hfm : AEStronglyMeasurable (fun s : ballSet A => Jmap A a s.val)
        (Measure.map (delta A : X → ballSet A) μ.variation) :=
      hfcont.aestronglyMeasurable
    have hgm : AEStronglyMeasurable (fun x : X => (a.val : C₀(X, 𝕜)) x) μ.variation :=
      a.val.continuous.aestronglyMeasurable
    have hfi : μ.Integrable ((fun s : ballSet A => Jmap A a s.val) ∘ (delta A : X → ballSet A)) := by
      show Integrable (fun x : X => (a.val : C₀(X, 𝕜)) x) μ.variation
      refine Integrable.mono' (integrable_const ‖(a.val : C₀(X, 𝕜))‖) hgm ?_
      exact ae_of_all _ (fun x => norm_apply_le _ _)
    exact (integral_map hφm hfm hfi).symm
  have hbound : ∀ a : A, ‖a‖ ≤ 1 → ‖F a‖ ≤ ν.variation.real Set.univ := by
    intro a ha
    have hs : ∀ s : ballSet A, ‖Jmap A a s.val‖ ≤ 1 := fun s =>
      (s.property a).trans ha
    have h1 : ‖ν.integral (fun s => Jmap A a s.val) (ContinuousLinearMap.mul ℝ 𝕜)‖ ≤
        1 * ‖ContinuousLinearMap.mul ℝ 𝕜‖ * ν.variation.real Set.univ :=
      norm_integral_le_of_norm_le_const (ae_of_all _ hs)
    have hB : ‖ContinuousLinearMap.mul ℝ 𝕜‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ 𝕜
    have hr : 0 ≤ ν.variation.real Set.univ := ENNReal.toReal_nonneg
    rw [hint a]
    have := mul_le_mul_of_nonneg_right hB hr
    linarith
  have hle_real : (μ.variation Set.univ).toReal ≤ (ν.variation Set.univ).toReal := by
    rw [hnorm]
    apply csSup_le
    · exact ⟨‖F 0‖, 0, by simp, rfl⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact hbound a ha
  have hρuniv : (Measure.map (delta A : X → ballSet A) μ.variation) Set.univ =
      μ.variation Set.univ := by
    rw [Measure.map_apply hφm MeasurableSet.univ, Set.preimage_univ]
  have htot : (Measure.map (delta A : X → ballSet A) μ.variation) Set.univ ≤
      ν.variation Set.univ := by
    rw [hρuniv]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 hle_real
  have heq : ν.variation = Measure.map (delta A : X → ballSet A) μ.variation := by
    apply Measure.ext
    intro E hE
    have h1 : ν.variation E ≤ Measure.map (delta A : X → ballSet A) μ.variation E := hvar_le E
    have h2 : ν.variation Eᶜ ≤ Measure.map (delta A : X → ballSet A) μ.variation Eᶜ :=
      hvar_le Eᶜ
    have hs1 := measure_add_measure_compl (μ := ν.variation) hE
    have hs2 := measure_add_measure_compl
      (μ := Measure.map (delta A : X → ballSet A) μ.variation) hE
    have h4 : Measure.map (delta A : X → ballSet A) μ.variation E +
        Measure.map (delta A : X → ballSet A) μ.variation Eᶜ ≤
        ν.variation E + Measure.map (delta A : X → ballSet A) μ.variation Eᶜ := by
      calc Measure.map (delta A : X → ballSet A) μ.variation E +
            Measure.map (delta A : X → ballSet A) μ.variation Eᶜ
          = Measure.map (delta A : X → ballSet A) μ.variation Set.univ := hs2
        _ ≤ ν.variation Set.univ := htot
        _ = ν.variation E + ν.variation Eᶜ := hs1.symm
        _ ≤ ν.variation E + Measure.map (delta A : X → ballSet A) μ.variation Eᶜ := by
          gcongr
    exact le_antisymm h1 ((ENNReal.add_le_add_iff_right (measure_ne_top _ _)).1 h4)
  refine ⟨ν, ?_, happly, hint⟩
  rw [heq]
  haveI := hreg
  haveI : Measure.InnerRegularCompactLTTop (Measure.map (delta A : X → ballSet A) μ.variation) :=
    Measure.InnerRegularCompactLTTop.map_of_continuous hφ
  infer_instance

end OMA.P_mo_311851

theorem OMA.solution : type_of% @OMA.S_mo_311851.main := by
  intro X 𝕜 _ _ _ _ _ _ A _
  refine ⟨OMA.P_mo_311851.Jmap A, OMA.P_mo_311851.Jmap_injective A, fun a ℓ => rfl,
    OMA.P_mo_311851.ballSet A, OMA.P_mo_311851.isClosed_ballSet A, OMA.P_mo_311851.delta A,
    fun x a => rfl, ?_⟩
  intro mS F μ hfin hreg hnorm hF
  haveI : BorelSpace (OMA.P_mo_311851.ballSet A) := ⟨rfl⟩
  exact OMA.P_mo_311851.final A F μ hfin hreg hnorm hF
