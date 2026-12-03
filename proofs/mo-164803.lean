import OMAStatements.S_mo_164803
import Mathlib

/-!
# Disproof for mo-164803: the error term is `O(1/log x)`, not `O(x^(-1/4))`

Source: https://mathoverflow.net/questions/164803
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

Credit: the third comment on the question gives the identity
`A₁ log t = -A₁ (1 + log (x/t)) + A₁ log x + A₁`, which produces the two main terms; the second
comment points out that the claimed error term is wrong (it should be `O(1/log x)`) and that
looking at the integral of the error from `3` to `4` shows it.

Here: `A₁ = A₂ = 1` and `S t = log t + 1 + 1_[3,4](t)`, so `|S t - (log t + 1)| ≤ 4 t^(-1/4)`
for all `t ≥ 1` (the uniform form of the lemma).
By the identity, `I(x) - claimed(x) = ∫_3^x 1_[3,4](t) / (t (1 + log x - log t)) dt`,
which for `x ≥ 4` is at least `1 / (4 (1 + log x))`. Since `log x = o(x^(1/4))`, this is not
`O(x^(-1/4))`.
-/

open Filter Asymptotics MeasureTheory OMA.S_mo_164803

namespace OMA.P_mo_164803

/-- The indicator of `[3,4]`. -/
noncomputable def ind : ℝ → ℝ := (Set.Icc (3 : ℝ) 4).indicator (fun _ => (1 : ℝ))

/-- The counterexample `S t = log t + 1 + 1_[3,4](t)`. -/
noncomputable def Sx (t : ℝ) : ℝ := Real.log t + 1 + ind t

theorem ind_integrable (a b : ℝ) : IntervalIntegrable ind volume a b := by
  have h : Integrable ind := by
    show Integrable ((Set.Icc (3 : ℝ) 4).indicator (fun _ => (1 : ℝ)))
    exact (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  exact h.intervalIntegrable

theorem ind_nonneg (t : ℝ) : 0 ≤ ind t :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) t

theorem D_ge {x t : ℝ} (h3 : 3 ≤ t) (htx : t ≤ x) : 1 ≤ 1 + Real.log x - Real.log t := by
  have := Real.log_le_log (by linarith) htx
  linarith

theorem sub_ne {b : ℝ} (hb : 3 ≤ b) : Set.uIcc (3 : ℝ) b ⊆ {0}ᶜ := by
  intro t ht
  rw [Set.uIcc_of_le hb] at ht
  rw [Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ne_of_gt (by linarith [ht.1])

theorem g_cont {x b : ℝ} (hb : 3 ≤ b) (hbx : b ≤ x) :
    ContinuousOn (fun t => 1 / (t * (1 + Real.log x - Real.log t))) (Set.uIcc 3 b) := by
  apply ContinuousOn.div continuousOn_const
  · exact continuousOn_id.mul (continuousOn_const.sub (Real.continuousOn_log.mono (sub_ne hb)))
  · intro t ht
    rw [Set.uIcc_of_le hb] at ht
    have h1 := D_ge (x := x) ht.1 (le_trans ht.2 hbx)
    exact ne_of_gt (mul_pos (by linarith [ht.1]) (by linarith))

theorem inv_cont {b : ℝ} (hb : 3 ≤ b) :
    ContinuousOn (fun t : ℝ => 1 / t) (Set.uIcc 3 b) := by
  apply ContinuousOn.div continuousOn_const continuousOn_id
  intro t ht
  exact sub_ne hb ht

theorem Sx_integrable (x : ℝ) (hx : 3 ≤ x) : IntervalIntegrable Sx volume 3 x := by
  have hlog : IntervalIntegrable Real.log volume 3 x :=
    (Real.continuousOn_log.mono (sub_ne hx)).intervalIntegrable
  have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 3 x :=
    continuous_const.intervalIntegrable 3 x
  show IntervalIntegrable (fun t => Real.log t + 1 + ind t) volume 3 x
  exact (hlog.add hc).add (ind_integrable 3 x)

theorem Sx_err : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
    |Sx t - (1 * Real.log t + 1)| ≤ C * t ^ (-(1 / 4 : ℝ)) := by
  refine ⟨4, fun t ht1 => ?_⟩
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have he : Sx t - (1 * Real.log t + 1) = ind t := by simp only [Sx]; ring
  rw [he]
  by_cases hm : t ∈ Set.Icc (3 : ℝ) 4
  · have h1 : ind t = 1 := Set.indicator_of_mem hm (fun _ => (1 : ℝ))
    rw [h1, abs_one, Real.rpow_neg ht0, ← div_eq_mul_inv]
    have hy : 0 < t ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hle : t ^ (1 / 4 : ℝ) ≤ t ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    rw [Real.rpow_one] at hle
    rw [one_le_div hy]
    linarith [hm.2]
  · have h0 : ind t = 0 := by
      first
      | exact Set.indicator_of_notMem hm _
      | simp [ind, hm]
    rw [h0, abs_zero]
    positivity

theorem key (x : ℝ) (hx : 3 ≤ x) : I Sx x - claimed 1 1 x =
    ∫ t in (3 : ℝ)..x, ind t * (1 / (t * (1 + Real.log x - Real.log t))) := by
  have hg := (g_cont (x := x) hx le_rfl).intervalIntegrable (μ := volume)
  have h1 := (inv_cont hx).intervalIntegrable (μ := volume)
  have hig := (ind_integrable 3 x).mul_continuousOn (g_cont (x := x) hx le_rfl)
  have h1n : IntervalIntegrable (fun t : ℝ => -(1 / t)) volume 3 x := h1.neg
  have hgc : IntervalIntegrable
      (fun t : ℝ => (Real.log x + 2) * (1 / (t * (1 + Real.log x - Real.log t)))) volume 3 x :=
    hg.const_mul _
  have hEq : Set.EqOn (fun t => Sx t / (t * (1 + Real.log x - Real.log t)))
      (fun t => -(1 / t) + (Real.log x + 2) * (1 / (t * (1 + Real.log x - Real.log t))) +
        ind t * (1 / (t * (1 + Real.log x - Real.log t)))) (Set.uIcc 3 x) := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := ne_of_gt (by linarith [ht.1])
    have hD : 1 + Real.log x - Real.log t ≠ 0 := ne_of_gt (by linarith [D_ge ht.1 ht.2])
    simp only [Sx]
    field_simp
    ring
  unfold I claimed
  rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_add (h1n.add hgc) hig,
    intervalIntegral.integral_add h1n hgc,
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  ring

theorem lower (x : ℝ) (hx : 4 ≤ x) : 1 / (4 * (1 + Real.log x)) ≤
    ∫ t in (3 : ℝ)..x, ind t * (1 / (t * (1 + Real.log x - Real.log t))) := by
  have hx3 : (3 : ℝ) ≤ x := by linarith
  have hig := (ind_integrable 3 x).mul_continuousOn (g_cont (x := x) hx3 le_rfl)
  have hig4 := (ind_integrable 3 4).mul_continuousOn (g_cont (x := x) (b := 4) (by norm_num) hx)
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hnn : ∀ t ∈ Set.Ioc (3 : ℝ) x,
      0 ≤ ind t * (1 / (t * (1 + Real.log x - Real.log t))) := by
    intro t ht
    have hD := D_ge (x := x) ht.1.le ht.2
    exact mul_nonneg (ind_nonneg t) (one_div_nonneg.mpr (mul_pos (by linarith [ht.1])
      (by linarith)).le)
  have hae : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioc (3 : ℝ) x)]
      (fun t => ind t * (1 / (t * (1 + Real.log x - Real.log t)))) := by
    first
    | exact ae_restrict_of_forall_mem measurableSet_Ioc hnn
    | exact (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hnn)
  calc 1 / (4 * (1 + Real.log x))
      = ∫ t in (3 : ℝ)..4, 1 / (4 * (1 + Real.log x)) := by
        rw [intervalIntegral.integral_const]; norm_num
    _ ≤ ∫ t in (3 : ℝ)..4, ind t * (1 / (t * (1 + Real.log x - Real.log t))) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
          (continuous_const.intervalIntegrable 3 4) hig4
        intro t ht
        have h1 : ind t = 1 := Set.indicator_of_mem ht (fun _ => (1 : ℝ))
        have hD := D_ge (x := x) ht.1 (le_trans ht.2 hx)
        have hlt : 0 ≤ Real.log t := Real.log_nonneg (by linarith [ht.1])
        have hDle : 1 + Real.log x - Real.log t ≤ 1 + Real.log x := by linarith
        have hpos : 0 < t * (1 + Real.log x - Real.log t) := mul_pos (by linarith [ht.1])
          (by linarith)
        have hle : t * (1 + Real.log x - Real.log t) ≤ 4 * (1 + Real.log x) :=
          mul_le_mul ht.2 hDle (by linarith) (by norm_num)
        rw [h1, one_mul]
        exact one_div_le_one_div_of_le hpos hle
    _ ≤ ∫ t in (3 : ℝ)..x, ind t * (1 / (t * (1 + Real.log x - Real.log t))) :=
        intervalIntegral.integral_mono_interval le_rfl (by norm_num) hx hae hig

end OMA.P_mo_164803

open OMA.P_mo_164803 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_164803.main) := by
  intro h
  have hO := h 1 1 one_pos one_pos Sx Sx_integrable Sx_err
  obtain ⟨C, hC⟩ := hO.bound
  set K : ℝ := |C| + 1 with hK
  have hKpos : 0 < K := by positivity
  set c : ℝ := 1 / (16 * K) with hcdef
  have hcpos : 0 < c := by positivity
  have hc : c * (16 * K) = 1 := one_div_mul_cancel (by positivity)
  have hlo0 : Real.log =o[atTop] (fun x : ℝ => x ^ (1 / 4 : ℝ)) := by
    first
    | exact isLittleO_log_rpow_atTop (by norm_num)
    | exact Real.isLittleO_log_rpow_atTop (by norm_num)
  have hlo := hlo0.bound hcpos
  have htend : Tendsto (fun x : ℝ => x ^ (1 / 4 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hbig := htend.eventually_ge_atTop (16 * K)
  obtain ⟨x, h1, h2, h3, h4⟩ :=
    (hC.and (hlo.and (hbig.and (eventually_ge_atTop (4 : ℝ))))).exists
  have hx0 : (0 : ℝ) < x := by linarith
  set y : ℝ := x ^ (1 / 4 : ℝ) with hydef
  set L : ℝ := Real.log x with hLdef
  have hy : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg hL0, Real.norm_of_nonneg hy.le] at h2
  rw [Real.rpow_neg hx0.le, ← hydef, Real.norm_of_nonneg (inv_nonneg.mpr hy.le)] at h1
  have hd : 1 / (4 * (1 + L)) ≤ C * y⁻¹ := by
    have hk := key x (by linarith)
    have hl : 1 / (4 * (1 + L)) ≤
        ∫ t in (3 : ℝ)..x, ind t * (1 / (t * (1 + Real.log x - Real.log t))) := lower x h4
    have hn : I Sx x - claimed 1 1 x ≤ ‖I Sx x - claimed 1 1 x‖ := by
      first
      | exact Real.le_norm_self _
      | (rw [Real.norm_eq_abs]; exact le_abs_self _)
    rw [hk] at hn h1
    linarith
  have e1 : y ≤ 4 * C * (1 + L) := by
    have hA : 0 < 4 * (1 + L) := by linarith
    have hm := mul_le_mul_of_nonneg_left hd (mul_pos hA hy).le
    have l1 : 4 * (1 + L) * y * (1 / (4 * (1 + L))) = y := by
      rw [mul_comm (4 * (1 + L)) y, mul_assoc, mul_one_div_cancel hA.ne', mul_one]
    have hyy : y * y⁻¹ = 1 := mul_inv_cancel₀ hy.ne'
    have l2 : 4 * (1 + L) * y * (C * y⁻¹) = 4 * C * (1 + L) := by
      calc 4 * (1 + L) * y * (C * y⁻¹) = 4 * (1 + L) * C * (y * y⁻¹) := by ring
        _ = 4 * C * (1 + L) := by rw [hyy]; ring
    linarith
  have hCabs : C ≤ |C| := le_abs_self C
  have e2 : y ≤ 4 * |C| * (1 + L) := by nlinarith
  have e0 : 1 ≤ c * y := by
    have := mul_le_mul_of_nonneg_left h3 hcpos.le
    linarith
  have e3 : 1 + L ≤ 2 * c * y := by linarith
  have e4 : y ≤ 8 * |C| * c * y := by
    have := mul_le_mul_of_nonneg_left e3 (abs_nonneg C)
    nlinarith
  have h16 : 16 * |C| * c < 1 := by
    have hCK : |C| < K := by linarith
    have := mul_lt_mul_of_pos_left hCK hcpos
    nlinarith
  have h5 := mul_lt_mul_of_pos_left h16 hy
  nlinarith
