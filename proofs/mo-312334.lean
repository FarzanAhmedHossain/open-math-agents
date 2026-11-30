import OMAStatements.S_mo_312334

/-!
# mo-312334: Bounding a mean difference by a Wasserstein distance

Source: https://mathoverflow.net/questions/312334
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain
Credit: the argument is that of the sole answer to the MathOverflow question (bound by
`Lip(f) · W₁(P ⊗ Q, J)`, and the remark that `W₁(P, Q)` alone cannot control the gap since `P`
and `Q` may coincide).

First part: for any coupling `π` of `P ⊗ Q` and `J`, the gap equals
`|∫ (f x.1 - f x.2) dπ| ≤ ∫ ‖f x.1 - f x.2‖ₑ dπ ≤ K ∫ edist x.1 x.2 dπ`; take the infimum.
Second part: on `ℝ` with `f (x, y) = |x - y|` (2-Lipschitz for the max metric), take
`P = Q = (δ₀ + δₜ)/2` and the diagonal joint law `J`. Then `W₁(P, P) = 0`, `∫ f dJ = 0` and
`∫ f d(P ⊗ P) = t/2`, so the gap is unbounded while the marginal distance stays `0`.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace OMA.P_mo_312334

open OMA.S_mo_312334

theorem part1 (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (J : Measure (X × X)) (K : ℝ≥0) (f : X × X → ℝ) (hf : LipschitzWith K f)
    (hPQ : Integrable f (P.prod Q)) (hJi : Integrable f J) :
    ENNReal.ofReal (meanGap P Q J f) ≤ K * W₁ (P.prod Q) J := by
  unfold W₁
  refine le_iInf fun π => ?_
  obtain ⟨π, h1, h2⟩ := π
  simp only
  unfold meanGap
  rw [← h1] at hPQ ⊢
  rw [← h2] at hJi ⊢
  have i1 : Integrable (fun x : (X × X) × (X × X) => f x.1) π :=
    (integrable_map_measure hPQ.1 measurable_fst.aemeasurable).1 hPQ
  have i2 : Integrable (fun x : (X × X) × (X × X) => f x.2) π :=
    (integrable_map_measure hJi.1 measurable_snd.aemeasurable).1 hJi
  rw [integral_map measurable_fst.aemeasurable hPQ.1,
    integral_map measurable_snd.aemeasurable hJi.1, ← integral_sub i1 i2]
  calc ENNReal.ofReal |∫ x, (f x.1 - f x.2) ∂π|
      = ‖∫ x, (f x.1 - f x.2) ∂π‖ₑ := (Real.enorm_eq_ofReal_abs _).symm
    _ ≤ ∫⁻ x, ‖f x.1 - f x.2‖ₑ ∂π := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ x, (K : ℝ≥0∞) * edist x.1 x.2 ∂π := by
        refine lintegral_mono fun x => ?_
        rw [← edist_eq_enorm_sub]
        exact hf x.1 x.2
    _ = (K : ℝ≥0∞) * ∫⁻ x, edist x.1 x.2 ∂π :=
        lintegral_const_mul' _ _ ENNReal.coe_ne_top

/-- The fixed test function `f (x, y) = |x - y|`. -/
noncomputable def g : ℝ × ℝ → ℝ := fun p => |p.1 - p.2|

theorem g_continuous : Continuous g :=
  continuous_abs.comp (continuous_fst.sub continuous_snd)

theorem g_lipschitz : LipschitzWith 2 g := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  simp only [g, Real.dist_eq, Prod.dist_eq]
  have hm1 := le_max_left |p.1 - q.1| |p.2 - q.2|
  have hm2 := le_max_right |p.1 - q.1| |p.2 - q.2|
  have key : |(p.1 - p.2) - (q.1 - q.2)| ≤ |p.1 - q.1| + |p.2 - q.2| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (p.1 - q.1), le_abs_self (p.2 - q.2)]
    · linarith [le_abs_self (p.1 - q.1), neg_abs_le (p.2 - q.2)]
  have h := abs_abs_sub_abs_le_abs_sub (p.1 - p.2) (q.1 - q.2)
  push_cast
  linarith

theorem example_family (t : ℝ) (ht : 0 < t) :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (J : Measure (ℝ × ℝ)),
      IsCoupling P P J ∧ W₁ P P = 0 ∧ Integrable g (P.prod P) ∧ Integrable g J ∧
      ∫ x, g x ∂(P.prod P) = t / 2 ∧ ∫ x, g x ∂J = 0 := by
  set P : Measure ℝ := (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac t) with hPdef
  have hP : IsProbabilityMeasure P := ⟨by
    simp [hPdef, one_add_one_eq_two, ENNReal.inv_mul_cancel]⟩
  have hd : Measurable (fun x : ℝ => (x, x)) := by fun_prop
  set J : Measure (ℝ × ℝ) := P.map (fun x : ℝ => (x, x)) with hJdef
  have hc : IsCoupling P P J := by
    refine ⟨?_, ?_⟩
    · rw [hJdef, Measure.map_map measurable_fst hd]
      exact Measure.map_id
    · rw [hJdef, Measure.map_map measurable_snd hd]
      exact Measure.map_id
  have hW : W₁ P P = 0 := by
    refine le_antisymm ?_ (zero_le _)
    refine iInf_le_of_le ⟨J, hc⟩ ?_
    simp only
    rw [hJdef, lintegral_map continuous_edist.measurable hd]
    simp
  have hgm : Measurable g := g_continuous.measurable
  have hL : ∫⁻ a, ENNReal.ofReal (g a) ∂(P.prod P)
      = 2⁻¹ * (2⁻¹ * ENNReal.ofReal t) + 2⁻¹ * (2⁻¹ * ENNReal.ofReal t) := by
    rw [lintegral_prod _ (ENNReal.measurable_ofReal.comp hgm).aemeasurable]
    simp [hPdef, g, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac,
      abs_of_pos ht]
    ring
  have hfin : 2⁻¹ * (2⁻¹ * ENNReal.ofReal t) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
  have hnn : 0 ≤ᵐ[P.prod P] g := ae_of_all _ fun _ => abs_nonneg _
  refine ⟨P, hP, J, hc, hW, ?_, ?_, ?_, ?_⟩
  · refine ⟨g_continuous.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2 ?_⟩
    rw [hL]
    exact lt_top_iff_ne_top.2 (ENNReal.add_ne_top.2 ⟨hfin, hfin⟩)
  · rw [hJdef, integrable_map_measure g_continuous.aestronglyMeasurable hd.aemeasurable]
    have : g ∘ (fun x : ℝ => (x, x)) = fun _ => 0 := by
      funext x; simp [g]
    rw [this]
    exact integrable_zero _ _ _
  · rw [integral_eq_lintegral_of_nonneg_ae hnn g_continuous.aestronglyMeasurable, hL,
      ENNReal.toReal_add hfin hfin]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal ht.le]
    norm_num
    ring
  · rw [hJdef, integral_map hd.aemeasurable g_continuous.aestronglyMeasurable]
    simp [g]

end OMA.P_mo_312334

open OMA.P_mo_312334

theorem OMA.solution : type_of% @OMA.S_mo_312334.main := by
  refine ⟨?_, ?_⟩
  · intro X _ _ _ P Q _ _ J _ _ K f hf hPQ hJi
    exact part1 X P Q J K f hf hPQ hJi
  · intro h
    obtain ⟨B, hB⟩ := h ℝ g g_lipschitz
    have ht : (0 : ℝ) < 2 * (|B 0| + 1) := by positivity
    obtain ⟨P, hP, J, hc, hW, hi1, hi2, hint1, hint2⟩ := example_family _ ht
    have hgap : OMA.S_mo_312334.meanGap P P J g = |B 0| + 1 := by
      unfold OMA.S_mo_312334.meanGap
      rw [hint1, hint2, sub_zero, abs_of_pos (by linarith)]
      ring
    have hne : J ≠ P.prod P := by
      intro hJ
      rw [hJ] at hint2
      rw [hint1] at hint2
      linarith
    have := @hB P P hP hP J hc hne hi1 hi2
    rw [hgap, hW] at this
    linarith [le_abs_self (B 0)]
