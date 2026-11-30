import OMAStatements.S_mo_154517
import Mathlib

/-!
Proof for mo-154517.

Credit: the expected-population formula `N · G((t, ∞)) + λ · E[min(Z, t)]` used as the model is
the computation in the answer at https://mathoverflow.net/questions/154517 (its formula
`E(N_t) = λ E(min(Z, t))` for the fish that arrived after time `0`). The counterexample and the
uniqueness argument below are written for this file.

* Part (1): `G₁ = δ₂` and `G₂ = (δ₁ + δ₂ + δ₃)/3` both have mean `2` and median set `{2}`.
  At `t = 3/2`, `P_{G₁} = N + (3/2) λ` and `P_{G₂} = (2/3) N + (4/3) λ`; the difference is
  `N/3 + λ/6 > 0`.
* Part (2): by the layer-cake formula, `E[min(Z, t)] = ∫₀ᵗ S(r) dr` with `S(r) = G((r, ∞))`.
  Put `D = S₁ - S₂`. Equal curves give `N · D(t) + λ ∫₀ᵗ D = 0` for `t ≥ 0`.
  If `N = 0`, then `∫₀ᵗ D = 0` for all `t ≥ 0`. Since `D` is right-continuous (a difference of
  cdfs), the right derivative of `t ↦ ∫₀ᵗ D` at `u` is `D(u)`, so `D(u) = 0`.
  If `N > 0`, then `|D(t)| ≤ c ∫₀ᵗ |D|` with `c = λ/N`, and iterating from `|D| ≤ 1` gives
  `|D(t)| ≤ (c t)ⁿ / n! → 0`.
  So the cdfs agree on `[0, ∞)`; on `(-∞, 0)` both vanish. Hence `G₁ = G₂`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology OMA.S_mo_154517

namespace OMA.P_mo_154517

/-- The uniform law on `{1, 2, 3}`. -/
noncomputable def G₂ : Measure ℝ :=
  (3⁻¹ : ENNReal) • (Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)

lemma int_G₂ (f : ℝ → ℝ) : ∫ x, f x ∂G₂ = (f 1 + f 2 + f 3) / 3 := by
  have h1 : Integrable f (Measure.dirac (1 : ℝ)) := integrable_dirac (by simp)
  have h2 : Integrable f (Measure.dirac (2 : ℝ)) := integrable_dirac (by simp)
  have h3 : Integrable f (Measure.dirac (3 : ℝ)) := integrable_dirac (by simp)
  rw [G₂, integral_smul_measure, integral_add_measure (h1.add_measure h2) h3,
    integral_add_measure h1 h2, integral_dirac, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

lemma prob_G₂ : IsProbabilityMeasure G₂ := by
  constructor
  rw [G₂, Measure.smul_apply, Measure.add_apply, Measure.add_apply]
  simp only [measure_univ, smul_eq_mul]
  rw [show (1 + 1 + 1 : ENNReal) = 3 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

lemma real_G₂ (s : Set ℝ) (hs : MeasurableSet s) :
    G₂.real s = (s.indicator 1 1 + s.indicator 1 2 + s.indicator 1 3) / 3 := by
  rw [← integral_indicator_one hs, int_G₂]

lemma real_dirac (a : ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
    (Measure.dirac a).real s = s.indicator 1 a := by
  rw [← integral_indicator_one hs, integral_dirac]

lemma life_G₁ : IsLifetimeLaw (Measure.dirac (2 : ℝ)) := by
  refine ⟨inferInstance, ?_, integrable_dirac (by simp)⟩
  rw [Measure.dirac_apply' _ measurableSet_Iio,
    Set.indicator_of_notMem (show (2 : ℝ) ∉ Iio 0 by norm_num)]

lemma life_G₂ : IsLifetimeLaw G₂ := by
  refine ⟨prob_G₂, ?_, ?_⟩
  · rw [G₂, Measure.smul_apply, Measure.add_apply, Measure.add_apply,
      Measure.dirac_apply' _ measurableSet_Iio, Measure.dirac_apply' _ measurableSet_Iio,
      Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_of_notMem (show (1 : ℝ) ∉ Iio 0 by norm_num),
      Set.indicator_of_notMem (show (2 : ℝ) ∉ Iio 0 by norm_num),
      Set.indicator_of_notMem (show (3 : ℝ) ∉ Iio 0 by norm_num)]
    simp
  · have h1 : Integrable (fun z : ℝ => z) (Measure.dirac (1 : ℝ)) := integrable_dirac (by simp)
    have h2 : Integrable (fun z : ℝ => z) (Measure.dirac (2 : ℝ)) := integrable_dirac (by simp)
    have h3 : Integrable (fun z : ℝ => z) (Measure.dirac (3 : ℝ)) := integrable_dirac (by simp)
    exact ((h1.add_measure h2).add_measure h3).smul_measure (by simp)

lemma medians_G₁ : medians (Measure.dirac (2 : ℝ)) = {2} := by
  ext m
  show (1 / 2 ≤ (Measure.dirac (2 : ℝ)).real (Iic m) ∧
      1 / 2 ≤ (Measure.dirac (2 : ℝ)).real (Ici m)) ↔ m = 2
  rw [real_dirac _ _ measurableSet_Iic, real_dirac _ _ measurableSet_Ici]
  simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_Ici, Pi.one_apply]
  constructor
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · by_contra hc
      push_neg at hc
      split_ifs at h2 <;> linarith
    · by_contra hc
      push_neg at hc
      split_ifs at h1 <;> linarith
  · rintro rfl
    constructor <;> split_ifs <;> linarith

lemma medians_G₂ : medians G₂ = {2} := by
  ext m
  show (1 / 2 ≤ G₂.real (Iic m) ∧ 1 / 2 ≤ G₂.real (Ici m)) ↔ m = 2
  rw [real_G₂ _ measurableSet_Iic, real_G₂ _ measurableSet_Ici]
  simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_Ici, Pi.one_apply]
  constructor
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · by_contra hc
      push_neg at hc
      split_ifs at h2 <;> linarith
    · by_contra hc
      push_neg at hc
      split_ifs at h1 <;> linarith
  · rintro rfl
    constructor <;> split_ifs <;> linarith

lemma part1 (N : ℕ) (rate : ℝ) (hr : 0 < rate) :
    ∃ G₁ G₂ : Measure ℝ, IsLifetimeLaw G₁ ∧ IsLifetimeLaw G₂ ∧
      mean G₁ = mean G₂ ∧ medians G₁ = medians G₂ ∧
      ∃ t : ℝ, 0 ≤ t ∧ expectedPop N rate G₁ t ≠ expectedPop N rate G₂ t := by
  refine ⟨Measure.dirac 2, G₂, life_G₁, life_G₂, ?_, by rw [medians_G₁, medians_G₂],
    3 / 2, by norm_num, ?_⟩
  · rw [mean, mean, integral_dirac, int_G₂]
    norm_num
  · intro heq
    rw [expectedPop, expectedPop, real_dirac _ _ measurableSet_Ioi, real_G₂ _ measurableSet_Ioi,
      integral_dirac, int_G₂] at heq
    beta_reduce at heq
    have e1 : (Ioi (3 / 2 : ℝ)).indicator (1 : ℝ → ℝ) 1 = 0 :=
      Set.indicator_of_notMem (by norm_num) _
    have e2 : (Ioi (3 / 2 : ℝ)).indicator (1 : ℝ → ℝ) 2 = 1 :=
      Set.indicator_of_mem (by norm_num) _
    have e3 : (Ioi (3 / 2 : ℝ)).indicator (1 : ℝ → ℝ) 3 = 1 :=
      Set.indicator_of_mem (by norm_num) _
    have m1 : min (1 : ℝ) (3 / 2) = 1 := min_eq_left (by norm_num)
    have m2 : min (2 : ℝ) (3 / 2) = 3 / 2 := min_eq_right (by norm_num)
    have m3 : min (3 : ℝ) (3 / 2) = 3 / 2 := min_eq_right (by norm_num)
    simp only [e1, e2, e3, m1, m2, m3] at heq
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith

/-- The survival function in terms of the cdf. -/
lemma surv_eq (G : Measure ℝ) [IsProbabilityMeasure G] (t : ℝ) :
    G.real (Ioi t) = 1 - cdf G t := by
  rw [cdf_eq_real, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]

/-- Layer-cake formula: `E[min(Z, t)] = ∫₀ᵗ G((r, ∞)) dr` for a lifetime law. -/
lemma layer (G : Measure ℝ) (hG : IsLifetimeLaw G) (t : ℝ) (ht : 0 ≤ t) :
    ∫ z, min z t ∂G = ∫ r in (0 : ℝ)..t, (1 - cdf G r) := by
  have := hG.1
  have hnn : 0 ≤ᵐ[G] fun z => min z t := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hG.2.1] with z hz
    simp only [Set.mem_Iio, not_lt] at hz
    exact le_min hz ht
  have hint : Integrable (fun z => min z t) G := by
    refine Integrable.mono' (hG.2.2.norm.add (integrable_const |t|))
      (continuous_id.min continuous_const).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    exact abs_min_le_max_abs_abs.trans
      (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
  rw [hint.integral_eq_integral_meas_lt hnn, intervalIntegral.integral_of_le ht,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    have hset : {a : ℝ | r < min a t} = Ioi r := by
      ext a
      simp only [Set.mem_setOf_eq, Set.mem_Ioi, lt_min_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, hr.2⟩⟩
    show G.real {a : ℝ | r < min a t} = 1 - cdf G r
    rw [hset, surv_eq]
  · intro r hr
    have hrt : t < r := by
      rcases hr with ⟨h1, h2⟩
      simp only [Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at h1 h2
      exact h2 h1
    have hset : {a : ℝ | r < min a t} = ∅ := by
      ext a
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (min_le_right a t).trans hrt.le
    show G.real {a : ℝ | r < min a t} = 0
    rw [hset, measureReal_empty]

lemma part2 (N : ℕ) (rate : ℝ) (hr : 0 < rate) (G₁ G₂ : Measure ℝ)
    (h₁ : IsLifetimeLaw G₁) (h₂ : IsLifetimeLaw G₂)
    (hP : ∀ t : ℝ, 0 ≤ t → expectedPop N rate G₁ t = expectedPop N rate G₂ t) : G₁ = G₂ := by
  have := h₁.1
  have := h₂.1
  set D : ℝ → ℝ := fun r => (1 - cdf G₁ r) - (1 - cdf G₂ r) with hDdef
  have anti1 : Antitone fun r => 1 - cdf G₁ r := fun a b hab => by
    have := monotone_cdf G₁ hab
    simp only
    linarith
  have anti2 : Antitone fun r => 1 - cdf G₂ r := fun a b hab => by
    have := monotone_cdf G₂ hab
    simp only
    linarith
  have iiD : ∀ a b : ℝ, IntervalIntegrable D volume a b := fun a b =>
    (anti1.intervalIntegrable).sub (anti2.intervalIntegrable)
  have key : ∀ t : ℝ, 0 ≤ t → (N : ℝ) * D t + rate * ∫ r in (0 : ℝ)..t, D r = 0 := by
    intro t ht
    have h := hP t ht
    rw [expectedPop, expectedPop, layer G₁ h₁ t ht, layer G₂ h₂ t ht, surv_eq G₁ t,
      surv_eq G₂ t] at h
    have hI : ∫ r in (0 : ℝ)..t, D r =
        (∫ r in (0 : ℝ)..t, (1 - cdf G₁ r)) - ∫ r in (0 : ℝ)..t, (1 - cdf G₂ r) :=
      intervalIntegral.integral_sub anti1.intervalIntegrable anti2.intervalIntegrable
    have hDt : D t = (1 - cdf G₁ t) - (1 - cdf G₂ t) := rfl
    rw [hI, hDt]
    linear_combination h
  have hD0 : ∀ t : ℝ, 0 ≤ t → D t = 0 := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      have hI : ∀ t : ℝ, 0 ≤ t → ∫ r in (0 : ℝ)..t, D r = 0 := by
        intro t ht
        have h := key t ht
        simp only [Nat.cast_zero, zero_mul, zero_add] at h
        rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' hr.ne'
        · exact h'
      intro u hu
      have hmeas : StronglyMeasurableAtFilter D (𝓝[Ioi u] u) :=
        (anti1.measurable.sub anti2.measurable).stronglyMeasurable.stronglyMeasurableAtFilter
      have hcont : ContinuousWithinAt D (Ioi u) u := by
        have c1 : ContinuousWithinAt (fun r => cdf G₁ r) (Ici u) u := (cdf G₁).right_continuous u
        have c2 : ContinuousWithinAt (fun r => cdf G₂ r) (Ici u) u := (cdf G₂).right_continuous u
        exact ((continuousWithinAt_const.sub c1).sub (continuousWithinAt_const.sub c2)).mono
          Ioi_subset_Ici_self
      have hder : HasDerivWithinAt (fun t => ∫ r in (0 : ℝ)..t, D r) (D u) (Ici u) u :=
        intervalIntegral.integral_hasDerivWithinAt_right (iiD 0 u) hmeas hcont
      have hzero : HasDerivWithinAt (fun t => ∫ r in (0 : ℝ)..t, D r) 0 (Ici u) u :=
        (hasDerivWithinAt_const (x := u) (s := Ici u) (c := (0 : ℝ))).congr
          (fun t ht => hI t (le_trans hu ht)) (hI u hu)
      exact (uniqueDiffWithinAt_Ici u).eq_deriv _ hder hzero
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      set c : ℝ := rate / N with hc
      have hc0 : 0 ≤ c := div_nonneg hr.le hNpos.le
      have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
      have hDeq : ∀ t : ℝ, 0 ≤ t → D t = -c * ∫ r in (0 : ℝ)..t, D r := by
        intro t ht
        have h := key t ht
        calc D t = (N : ℝ)⁻¹ * ((N : ℝ) * D t) := (inv_mul_cancel_left₀ hN0 (D t)).symm
          _ = (N : ℝ)⁻¹ * (-(rate * ∫ r in (0 : ℝ)..t, D r)) := by
              rw [show (N : ℝ) * D t = -(rate * ∫ r in (0 : ℝ)..t, D r) by linarith]
          _ = -c * ∫ r in (0 : ℝ)..t, D r := by rw [hc]; ring
      have bound : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → |D t| ≤ c ^ n * t ^ n / (n.factorial : ℝ) := by
        intro n
        induction n with
        | zero =>
          intro t _
          have a1 := cdf_nonneg G₁ t
          have a2 := cdf_le_one G₁ t
          have a3 := cdf_nonneg G₂ t
          have a4 := cdf_le_one G₂ t
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
          rw [abs_le]
          constructor
          · simp only [hDdef]
            linarith
          · simp only [hDdef]
            linarith
        | succ n ih =>
          intro t ht
          have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
          have i1 : |∫ r in (0 : ℝ)..t, D r| ≤ ∫ r in (0 : ℝ)..t, |D r| :=
            intervalIntegral.abs_integral_le_integral_abs ht
          have i2 : ∫ r in (0 : ℝ)..t, |D r| ≤ ∫ r in (0 : ℝ)..t, c ^ n * r ^ n / (n.factorial : ℝ) :=
            intervalIntegral.integral_mono_on ht (iiD 0 t).abs
              (by
                apply Continuous.intervalIntegrable
                fun_prop)
              (fun r hr => ih r hr.1)
          have i3 : ∫ r in (0 : ℝ)..t, c ^ n * r ^ n / (n.factorial : ℝ) =
              c ^ n / (n.factorial : ℝ) * (t ^ (n + 1) / (n + 1)) := by
            have hfun : (fun r : ℝ => c ^ n * r ^ n / (n.factorial : ℝ)) =
                fun r => (c ^ n / (n.factorial : ℝ)) * r ^ n := by
              funext r
              ring
            rw [hfun, intervalIntegral.integral_const_mul, integral_pow,
              zero_pow (Nat.succ_ne_zero n), sub_zero]
          rw [hDeq t ht, abs_mul, abs_neg, abs_of_nonneg hc0]
          calc c * |∫ r in (0 : ℝ)..t, D r|
              ≤ c * (c ^ n / (n.factorial : ℝ) * (t ^ (n + 1) / (n + 1))) := by
                rw [← i3]
                exact mul_le_mul_of_nonneg_left (i1.trans i2) hc0
            _ = c ^ (n + 1) * t ^ (n + 1) / ((n + 1).factorial : ℝ) := by
                rw [Nat.factorial_succ]
                push_cast
                field_simp
                ring
      intro t ht
      have hlim := FloorSemiring.tendsto_pow_div_factorial_atTop (c * t)
      have hle : |D t| ≤ 0 := ge_of_tendsto' hlim (fun n => by
        show |D t| ≤ (c * t) ^ n / (n.factorial : ℝ)
        rw [mul_pow]
        exact bound n t ht)
      exact abs_nonpos_iff.1 hle
  apply MeasureTheory.Measure.eq_of_cdf
  refine StieltjesFunction.ext fun t => ?_
  rcases le_or_gt 0 t with ht | ht
  · have h := hD0 t ht
    simp only [hDdef] at h
    linarith
  · have z1 : G₁ (Iic t) = 0 := measure_mono_null (Iic_subset_Iio.2 ht) h₁.2.1
    have z2 : G₂ (Iic t) = 0 := measure_mono_null (Iic_subset_Iio.2 ht) h₂.2.1
    rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def, z1, z2]

end OMA.P_mo_154517

theorem OMA.solution : type_of% @OMA.S_mo_154517.main :=
  ⟨OMA.P_mo_154517.part1, OMA.P_mo_154517.part2⟩
