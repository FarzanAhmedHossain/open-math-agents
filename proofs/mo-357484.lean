import OMAStatements.S_mo_357484
import Mathlib

/-!
Disproof for mo-357484: without independence, none of (1a), (1b), (2a), (2b) holds in general.

Credit: the answer by Iosif Pinelis at https://mathoverflow.net/questions/357484 (take
`X_i = X_1` for all `i`, with `E|X_1| < 1`). The concrete instance used here:
`Ω = Fin 4` with the uniform law, `Y = (0, 0, √2, -√2)`, and `X n ω i = Y ω` for all `n, i`.

* `E Y = 0`, `E Y^2 = 1`, `|Y| ≤ 2`; bounded variables are subgaussian with `c = log 2 / B^2`
  (for `t ≤ B` the bound `2 exp(-c t^2) ≥ 1`, for `t > B` the event is empty).
* `||X n||_2 = √n |Y|`, so `E ||X n||_2 = √n · √2/2`: (1a) and (1b) fail.
* On the two atoms where `Y = 0` the variables of (2a), (2b) have square `n ≥ 1`, resp. `1`;
  if `E exp(V^2/t^2) ≤ 2` then `(1 + 1/t^2)/2 ≤ 2`, forcing `t ≥ 1/2`. As the set of admissible
  `t` is nonempty (`t = 2B` works), every `ψ_2` here is `≥ 1/2`: (2a) and (2b) fail.
-/

open MeasureTheory Filter Topology OMA.S_mo_357484

namespace OMA.P_mo_357484

lemma tail_of_bounded {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Ω → ℝ) (B : ℝ) (hB0 : 0 < B) (hB : ∀ ω, |V ω| ≤ B) :
    TailBound P V (Real.log 2 / B ^ 2) := by
  unfold TailBound
  intro t ht
  by_cases htB : t ≤ B
  · have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : t ^ 2 ≤ B ^ 2 := by nlinarith
    have h2 : Real.log 2 / B ^ 2 * t ^ 2 ≤ Real.log 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have h3 : (1 : ℝ) ≤ 2 * Real.exp (-(Real.log 2 / B ^ 2 * t ^ 2)) := by
      have h4 : Real.exp (-Real.log 2) ≤ Real.exp (-(Real.log 2 / B ^ 2 * t ^ 2)) :=
        Real.exp_le_exp.2 (by linarith)
      rw [Real.exp_neg (Real.log 2), Real.exp_log (by norm_num : (0:ℝ) < 2)] at h4
      linarith
    calc P {ω | t ≤ |V ω|} ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal h3
  · push_neg at htB
    have hE : {ω | t ≤ |V ω|} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      linarith [hB ω]
    rw [hE, measure_empty]
    simp

lemma mem_psi_set {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Ω → ℝ) (B : ℝ) (hB0 : 0 < B) (hB : ∀ ω, |V ω| ≤ B) :
    (2 * B) ∈ {t : ℝ | 0 < t ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp (V ω ^ 2 / t ^ 2)) ∂P ≤ 2} := by
  simp only [Set.mem_setOf_eq]
  refine ⟨by positivity, ?_⟩
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (V ω ^ 2 / (2 * B) ^ 2)) ≤ 2 := by
    intro ω
    have hb := hB ω
    have hV : V ω ^ 2 ≤ B ^ 2 := by
      nlinarith [abs_nonneg (V ω), sq_abs (V ω),
        mul_nonneg (sub_nonneg.2 hb) (add_nonneg hB0.le (abs_nonneg (V ω)))]
    have h1 : V ω ^ 2 / (2 * B) ^ 2 ≤ Real.log 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left
        (show (1 : ℝ) ≤ 4 * Real.log 2 by linarith [Real.log_two_gt_d9]) (sq_nonneg B)]
    have h2 : Real.exp (V ω ^ 2 / (2 * B) ^ 2) ≤ 2 := by
      calc _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h1
        _ = 2 := Real.exp_log (by norm_num)
    calc ENNReal.ofReal _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal h2
      _ = 2 := by simp
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (V ω ^ 2 / (2 * B) ^ 2)) ∂P
      ≤ ∫⁻ _ω, (2 : ENNReal) ∂P := lintegral_mono hpt
    _ = 2 := by simp

section Fin4

variable (P : Measure (Fin 4)) [IsProbabilityMeasure P] (hP : ∀ ω, P {ω} = 4⁻¹)
include hP

lemma integral_four (f : Fin 4 → ℝ) : ∫ ω, f ω ∂P = (f 0 + f 1 + f 2 + f 3) / 4 := by
  have hr : ∀ ω, P.real {ω} = 1 / 4 := by
    intro ω
    rw [measureReal_def, hP, ENNReal.toReal_inv]
    norm_num
  have hi : Integrable f P := by
    first
    | exact Integrable.of_finite
    | exact integrable_of_fintype _ _
  (first | rw [integral_fintype f hi] | rw [integral_fintype f] | rw [integral_fintype])
  simp only [hr, Fin.sum_univ_four, smul_eq_mul]
  ring
  all_goals exact hi

lemma psi_lower (V : Fin 4 → ℝ) (h0 : 1 ≤ V 0 ^ 2) (h1 : 1 ≤ V 1 ^ 2) (t : ℝ)
    (ht : t ∈ {t : ℝ | 0 < t ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp (V ω ^ 2 / t ^ 2)) ∂P ≤ 2}) :
    1 / 2 ≤ t := by
  simp only [Set.mem_setOf_eq] at ht
  obtain ⟨htpos, hle⟩ := ht
  have hi : Integrable (fun ω => Real.exp (V ω ^ 2 / t ^ 2)) P := by
    first
    | exact Integrable.of_finite
    | exact integrable_of_fintype _ _
  have key : ∫⁻ ω, ENNReal.ofReal (Real.exp (V ω ^ 2 / t ^ 2)) ∂P
      = ENNReal.ofReal (∫ ω, Real.exp (V ω ^ 2 / t ^ 2) ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall (fun ω => (Real.exp_pos (V ω ^ 2 / t ^ 2)).le))).symm
  rw [key, integral_four P hP] at hle
  have hle' := (ENNReal.ofReal_le_iff_le_toReal (by simp)).1 hle
  have h2 : (2 : ENNReal).toReal = 2 := by simp
  rw [h2] at hle'
  have he0 : 1 + 1 / t ^ 2 ≤ Real.exp (V 0 ^ 2 / t ^ 2) := by
    have : 1 / t ^ 2 ≤ V 0 ^ 2 / t ^ 2 := by gcongr
    linarith [Real.add_one_le_exp (V 0 ^ 2 / t ^ 2)]
  have he1 : 1 + 1 / t ^ 2 ≤ Real.exp (V 1 ^ 2 / t ^ 2) := by
    have : 1 / t ^ 2 ≤ V 1 ^ 2 / t ^ 2 := by gcongr
    linarith [Real.add_one_le_exp (V 1 ^ 2 / t ^ 2)]
  have he2 := Real.exp_pos (V 2 ^ 2 / t ^ 2)
  have he3 := Real.exp_pos (V 3 ^ 2 / t ^ 2)
  have hu : 1 / t ^ 2 < 3 := by linarith
  by_contra hcon
  push_neg at hcon
  have ht2 : t ^ 2 < 1 / 4 := by nlinarith
  have h4 : 4 < 1 / t ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  linarith

lemma psi_ge (V : Fin 4 → ℝ) (B : ℝ) (hB0 : 0 < B) (hB : ∀ ω, |V ω| ≤ B)
    (h0 : 1 ≤ V 0 ^ 2) (h1 : 1 ≤ V 1 ^ 2) : 1 / 2 ≤ psi2 P V := by
  unfold psi2
  exact le_csInf ⟨2 * B, mem_psi_set P V B hB0 hB⟩ (fun t ht => psi_lower P hP V h0 h1 t ht)

end Fin4

/-- The random variable `Y = (0, 0, √2, -√2)` on `Fin 4`. -/
noncomputable def Yv : Fin 4 → ℝ := ![0, 0, Real.sqrt 2, -Real.sqrt 2]

lemma Yv0 : Yv 0 = 0 := by first | rfl | simp [Yv]
lemma Yv1 : Yv 1 = 0 := by first | rfl | simp [Yv]
lemma Yv2 : Yv 2 = Real.sqrt 2 := by first | rfl | simp [Yv]
lemma Yv3 : Yv 3 = -Real.sqrt 2 := by first | rfl | simp [Yv]

lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma sqrt2_lt : Real.sqrt 2 < 2 := by
  nlinarith [sqrt2_sq, Real.sqrt_nonneg 2]

lemma Yv_abs (ω : Fin 4) : |Yv ω| ≤ 2 := by
  have h4 : Yv ω ^ 2 ≤ 4 := by
    fin_cases ω <;> simp [Yv] <;> nlinarith [sqrt2_sq, Real.sqrt_nonneg 2]
  exact abs_le.2 ⟨by nlinarith [h4], by nlinarith [h4]⟩

lemma norm_const (n : ℕ) (y : ℝ) : euclNorm (fun _ : Fin n => y) = Real.sqrt n * |y| := by
  simp only [euclNorm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq_eq_abs]

lemma one_le_sqrt_nat (n : ℕ) (hn : 1 ≤ n) : 1 ≤ Real.sqrt n := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt n := Real.sqrt_le_sqrt this

section Fin4b

variable (P : Measure (Fin 4)) [IsProbabilityMeasure P] (hP : ∀ ω, P {ω} = 4⁻¹)
include hP

lemma adm : Admissible P (fun n ω (_ : Fin n) => Yv ω) := by
  have hi : ∀ f : Fin 4 → ℝ, Integrable f P := by
    intro f
    first
    | exact Integrable.of_finite
    | exact integrable_of_fintype _ _
  unfold Admissible
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    first
    | exact Measurable.of_discrete
    | exact measurable_of_countable _
    | exact measurable_of_finite _
    | exact measurable_pi_lambda _ (fun _ => measurable_of_countable _)
  · intro n i
    refine ⟨hi _, ?_⟩
    show ∫ ω, Yv ω ∂P = 0
    rw [integral_four P hP, Yv0, Yv1, Yv2, Yv3]
    ring
  · intro n i
    refine ⟨hi _, ?_⟩
    show ∫ ω, Yv ω ^ 2 ∂P = 1
    rw [integral_four P hP, Yv0, Yv1, Yv2, Yv3]
    nlinarith [sqrt2_sq]
  · exact ⟨Real.log 2 / 2 ^ 2, div_pos (Real.log_pos (by norm_num)) (by norm_num),
      fun n i => tail_of_bounded P _ 2 (by norm_num) (fun ω => Yv_abs ω)⟩
  · intro n x
    unfold Subgaussian
    refine ⟨Real.log 2 / (2 * |∑ i, x i| + 1) ^ 2,
      div_pos (Real.log_pos (by norm_num)) (by positivity),
      tail_of_bounded P _ (2 * |∑ i, x i| + 1) (by positivity) (fun ω => ?_)⟩
    show |∑ i, Yv ω * x i| ≤ 2 * |∑ i, x i| + 1
    rw [← Finset.mul_sum, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right (Yv_abs ω) (abs_nonneg (∑ i, x i))]

lemma EN (n : ℕ) : ∫ ω, euclNorm (fun _ : Fin n => Yv ω) ∂P
    = Real.sqrt n * (Real.sqrt 2 / 2) := by
  simp only [norm_const]
  rw [integral_four P hP, Yv0, Yv1, Yv2, Yv3, abs_zero, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg 2)]
  ring

lemma not_main : ¬ (Claim1a ∨ Claim1b ∨ Claim2a ∨ Claim2b) := by
  have hA := adm P hP
  rintro (h | h | h | h)
  · unfold Claim1a at h
    have hT := h (Fin 4) P _ hA
    have hev : ∀ᶠ n : ℕ in atTop,
        (∫ ω, euclNorm (fun _ : Fin n => Yv ω) ∂P) - Real.sqrt n ≤ Real.sqrt 2 / 2 - 1 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [EN P hP n]
      have hsn := one_le_sqrt_nat n hn
      have hs2 : Real.sqrt 2 / 2 ≤ 1 := by linarith [sqrt2_lt]
      nlinarith [mul_nonneg (sub_nonneg.2 hsn) (sub_nonneg.2 hs2)]
    have := le_of_tendsto hT hev
    linarith [sqrt2_lt]
  · unfold Claim1b at h
    have hT := h (Fin 4) P _ hA
    have hev : ∀ᶠ n : ℕ in atTop,
        (∫ ω, euclNorm (fun _ : Fin n => Yv ω) ∂P) / Real.sqrt n ≤ Real.sqrt 2 / 2 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [EN P hP n]
      have hsn := one_le_sqrt_nat n hn
      have hne : Real.sqrt n ≠ 0 := by positivity
      rw [mul_div_cancel_left₀ _ hne]
    have := le_of_tendsto hT hev
    linarith [sqrt2_lt]
  · unfold Claim2a at h
    have hT := h (Fin 4) P _ hA
    have hev : ∀ᶠ n : ℕ in atTop,
        1 / 2 ≤ psi2 P (fun ω => euclNorm (fun _ : Fin n => Yv ω) - Real.sqrt n) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hsn := one_le_sqrt_nat n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hb : ∀ ω, |euclNorm (fun _ : Fin n => Yv ω) - Real.sqrt n| ≤ 3 * Real.sqrt n + 1 := by
        intro ω
        rw [norm_const, abs_le]
        have hm := mul_le_mul_of_nonneg_left (Yv_abs ω) (Real.sqrt_nonneg (n : ℝ))
        have hm0 := mul_nonneg (Real.sqrt_nonneg (n : ℝ)) (abs_nonneg (Yv ω))
        constructor <;> linarith
      have h0 : 1 ≤ (euclNorm (fun _ : Fin n => Yv 0) - Real.sqrt n) ^ 2 := by
        rw [norm_const, Yv0, abs_zero, mul_zero, zero_sub, neg_sq,
          Real.sq_sqrt (Nat.cast_nonneg n)]
        exact hn1
      have h1 : 1 ≤ (euclNorm (fun _ : Fin n => Yv 1) - Real.sqrt n) ^ 2 := by
        rw [norm_const, Yv1, abs_zero, mul_zero, zero_sub, neg_sq,
          Real.sq_sqrt (Nat.cast_nonneg n)]
        exact hn1
      exact psi_ge P hP _ (3 * Real.sqrt n + 1) (by positivity) hb h0 h1
    have := ge_of_tendsto hT hev
    linarith
  · unfold Claim2b at h
    have hT := h (Fin 4) P _ hA
    have hev : ∀ᶠ n : ℕ in atTop,
        1 / 2 ≤ psi2 P (fun ω => euclNorm (fun _ : Fin n => Yv ω) / Real.sqrt n - 1) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hsn := one_le_sqrt_nat n hn
      have hne : Real.sqrt n ≠ 0 := by positivity
      have hb : ∀ ω, |euclNorm (fun _ : Fin n => Yv ω) / Real.sqrt n - 1| ≤ 3 := by
        intro ω
        rw [norm_const, mul_div_cancel_left₀ _ hne, abs_le]
        constructor <;> linarith [abs_nonneg (Yv ω), Yv_abs ω]
      have h0 : 1 ≤ (euclNorm (fun _ : Fin n => Yv 0) / Real.sqrt n - 1) ^ 2 := by
        rw [norm_const, Yv0]
        simp
      have h1 : 1 ≤ (euclNorm (fun _ : Fin n => Yv 1) / Real.sqrt n - 1) ^ 2 := by
        rw [norm_const, Yv1]
        simp
      exact psi_ge P hP _ 3 (by norm_num) hb h0 h1
    have := ge_of_tendsto hT hev
    linarith

end Fin4b

lemma unif_singleton (ω : Fin 4) : (PMF.uniformOfFintype (Fin 4)).toMeasure {ω} = 4⁻¹ := by
  first
  | rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [PMF.uniformOfFintype_apply]
  | simp [PMF.toMeasure_apply_singleton, PMF.uniformOfFintype_apply]

end OMA.P_mo_357484

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357484.main) :=
  OMA.P_mo_357484.not_main _ OMA.P_mo_357484.unif_singleton
