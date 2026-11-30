import OMAStatements.S_mo_224130
import Mathlib

/-!
Proof for mo-224130: every atomless Borel probability measure `μ` on `ℝ` is isomorphic mod 0 to
Lebesgue measure on `[0,1]`.

Credit: the answer at https://mathoverflow.net/questions/224130 (there is only one atomless
Lebesgue-Rokhlin space, the unit interval with Lebesgue measure) and the comment there giving
the Cantor staircase as the isomorphism for the Cantor measure. The general argument below is
the standard one (cf. Bogachev, Example 3.6.2 and Theorem 9.4.7): the isomorphism is the
distribution function `F = cdf μ` itself (for the Cantor measure, the Cantor staircase), with
inverse mod 0 the quantile function `Q u = inf {x | u ≤ F x}` (for `u ∈ (0,1)`).

* Since `μ` has no atoms, `F` is continuous; it is monotone with limits `0` and `1`.
* For `u ∈ (0,1)`: `Q u ≤ x ↔ u ≤ F x`, and `F (Q u) = u` (intermediate value theorem).
* Hence `Q` is Borel, and `Q₊λ = μ` on half-lines `(-∞, a]`, where `λ` is Lebesgue on `[0,1]`.
* `F ∘ Q = id` `λ`-a.e., so `F₊μ = F₊Q₊λ = λ`, and `Q ∘ F = id` `μ = Q₊λ`-a.e.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace OMA.P_mo_224130

/-- The quantile function of `μ` on `(0,1)`, extended by `0`. -/
noncomputable def Q (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then sInf {x | u ≤ cdf μ x} else 0

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]

theorem cont : Continuous (cdf μ) := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  have h := (monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim (x := a)
  rw [StieltjesFunction.rightLim_eq] at h
  have h1 : (cdf μ).measure {a} = 0 := by
    rw [measure_cdf]
    exact measure_singleton a
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at h1
  have h2 := (monotone_cdf μ).leftLim_le (le_refl a)
  exact h.2 (le_antisymm h2 (by linarith))

theorem key {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    cdf μ (Q μ u) = u ∧ ∀ x, (Q μ u ≤ x ↔ u ≤ cdf μ x) := by
  have hQ : Q μ u = sInf {x | u ≤ cdf μ x} := if_pos hu
  obtain ⟨x1, hx1⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hu.2)).exists
  obtain ⟨x0, hx0⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hu.1)).exists
  have hne : ({x | u ≤ cdf μ x} : Set ℝ).Nonempty := ⟨x1, le_of_lt hx1⟩
  have hbdd : BddBelow {x | u ≤ cdf μ x} := by
    refine ⟨x0, fun x hx => ?_⟩
    by_contra h
    have h3 := monotone_cdf μ (le_of_lt (not_le.1 h))
    have hx' : u ≤ cdf μ x := hx
    linarith
  have hcl : IsClosed {x | u ≤ cdf μ x} := isClosed_le continuous_const (cont μ)
  have hmem : u ≤ cdf μ (sInf {x | u ≤ cdf μ x}) := hcl.csInf_mem hne hbdd
  obtain ⟨y, hy⟩ := (intermediate_value_univ x0 x1 (cont μ))
    (show u ∈ Icc (cdf μ x0) (cdf μ x1) from ⟨hx0.le, hx1.le⟩)
  have hle : sInf {x | u ≤ cdf μ x} ≤ y := csInf_le hbdd (show u ≤ cdf μ y from hy.ge)
  have heq : cdf μ (Q μ u) = u := by
    rw [hQ]
    exact le_antisymm ((monotone_cdf μ hle).trans hy.le) hmem
  refine ⟨heq, fun x => ⟨fun h => heq.symm.le.trans (monotone_cdf μ h),
    fun h => hQ.le.trans (csInf_le hbdd h)⟩⟩

theorem measQ : Measurable (Q μ) := by
  refine measurable_of_Iic fun a => ?_
  have h : Q μ ⁻¹' Iic a =
      (Ioo 0 1 ∩ Iic (cdf μ a)) ∪ ((Ioo 0 1)ᶜ ∩ {_u : ℝ | (0 : ℝ) ≤ a}) := by
    ext u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · have h1 := (key μ hu).2 a
      simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff, mem_setOf_eq]
      tauto
    · have hq : Q μ u = 0 := if_neg hu
      simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff, mem_setOf_eq, hq]
      tauto
  rw [h]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union
    (measurableSet_Ioo.compl.inter (MeasurableSet.const _))

theorem mapQ : (volume.restrict (Icc (0 : ℝ) 1)).map (Q μ) = μ := by
  refine (Measure.ext_of_Iic μ _ fun a => ?_).symm
  rw [Measure.map_apply (measQ μ) measurableSet_Iic,
    Measure.restrict_apply (measQ μ measurableSet_Iic), ← ofReal_cdf μ a]
  have hsub1 : Ioo 0 (cdf μ a) ⊆ Q μ ⁻¹' Iic a ∩ Icc 0 1 := by
    intro u hu
    have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, lt_of_lt_of_le hu.2 (cdf_le_one μ a)⟩
    exact ⟨((key μ hu').2 a).2 hu.2.le, hu'.1.le, hu'.2.le⟩
  have hsub2 : Q μ ⁻¹' Iic a ∩ Icc 0 1 ⊆ Icc 0 (cdf μ a) ∪ {1} := by
    rintro u ⟨hu, hu0, hu1⟩
    rcases eq_or_lt_of_le hu1 with h1 | h1
    · exact Or.inr h1
    rcases eq_or_lt_of_le hu0 with h0 | h0
    · refine Or.inl ⟨le_refl _, ?_⟩
      rw [← h0]
      exact cdf_nonneg μ a
    · exact Or.inl ⟨hu0, ((key μ ⟨h0, h1⟩).2 a).1 hu⟩
  apply le_antisymm
  · calc ENNReal.ofReal (cdf μ a) = volume (Ioo 0 (cdf μ a)) := by
          rw [Real.volume_Ioo, sub_zero]
      _ ≤ volume (Q μ ⁻¹' Iic a ∩ Icc 0 1) := measure_mono hsub1
  · calc volume (Q μ ⁻¹' Iic a ∩ Icc 0 1) ≤ volume (Icc 0 (cdf μ a) ∪ {1}) :=
          measure_mono hsub2
      _ ≤ volume (Icc 0 (cdf μ a)) + volume ({1} : Set ℝ) := measure_union_le _ _
      _ = ENNReal.ofReal (cdf μ a) := by
          rw [Real.volume_Icc, measure_singleton, add_zero, sub_zero]

theorem ae_Ioo : ∀ᵐ u ∂(volume.restrict (Icc (0 : ℝ) 1)), u ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have h : ({0, 1} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
    rw [compl_mem_ae_iff]
    exact (Set.toFinite _).measure_zero _
  filter_upwards [h] with u hu hu'
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hu
  exact ⟨lt_of_le_of_ne hu'.1 (Ne.symm hu.1), lt_of_le_of_ne hu'.2 hu.2⟩

theorem aeFQ : ∀ᵐ u ∂(volume.restrict (Icc (0 : ℝ) 1)), cdf μ (Q μ u) = u := by
  filter_upwards [ae_Ioo] with u hu
  exact (key μ hu).1

theorem mapF : μ.map (cdf μ) = volume.restrict (Icc (0 : ℝ) 1) := by
  calc μ.map (cdf μ) = ((volume.restrict (Icc (0 : ℝ) 1)).map (Q μ)).map (cdf μ) := by
        rw [mapQ μ]
    _ = (volume.restrict (Icc (0 : ℝ) 1)).map (cdf μ ∘ Q μ) :=
        Measure.map_map (cont μ).measurable (measQ μ)
    _ = (volume.restrict (Icc (0 : ℝ) 1)).map id := by
        apply Measure.map_congr
        filter_upwards [aeFQ μ] with u hu
        exact hu
    _ = volume.restrict (Icc (0 : ℝ) 1) := Measure.map_id

theorem aeQF : ∀ᵐ x ∂μ, Q μ (cdf μ x) = x := by
  have hE : MeasurableSet {x | Q μ (cdf μ x) = x} :=
    measurableSet_eq_fun ((measQ μ).comp (cont μ).measurable) measurable_id
  have h1 : ∀ᵐ x ∂((volume.restrict (Icc (0 : ℝ) 1)).map (Q μ)), Q μ (cdf μ x) = x := by
    rw [ae_map_iff (measQ μ).aemeasurable hE]
    filter_upwards [aeFQ μ] with u hu
    rw [hu]
  rwa [mapQ μ] at h1

end OMA.P_mo_224130

theorem OMA.solution : type_of% @OMA.S_mo_224130.main := by
  intro μ _ _
  unfold OMA.S_mo_224130.IsoModZero
  exact ⟨cdf μ, OMA.P_mo_224130.Q μ, (OMA.P_mo_224130.cont μ).measurable,
    OMA.P_mo_224130.measQ μ, OMA.P_mo_224130.mapF μ, OMA.P_mo_224130.mapQ μ,
    OMA.P_mo_224130.aeQF μ, OMA.P_mo_224130.aeFQ μ⟩
