import OMAStatements.S_mo_427093
import Mathlib

-- Problem: Hardy–Littlewood Tauberian theorem for Laplace transform (mo-427093)
-- Source: https://mathoverflow.net/questions/427093
-- Credit: @FarzanAhmedHossain (proof AI-generated with claude-code, claude-opus-5-5)
-- Disproof by the explicit density f t = 1 + cos t with p = 1. The thread's only answer points
-- to Widder; the counterexample itself is the classical remark that the density form needs a
-- Tauberian condition such as f ultimately monotone (Feller XIII.5, Theorem 4).

open OMA.S_mo_427093 MeasureTheory Set Filter Topology

/-! Counterexample: `p = 1` and `f t = 1 + cos t`. Its Laplace transform is
`1/s + s/(s^2+1)`, so `ω(τλ)/ω(τ) → 1/λ`, but `f` vanishes at `t = (2k+1)π`. -/

private theorem key (s : ℝ) :
    (fun t : ℝ => Real.exp (-(s * t)) * (1 + Real.cos t)) =
      fun t : ℝ => Real.exp (-s * t) + RCLike.re (Complex.exp ((-(s : ℂ) + Complex.I) * (t : ℂ))) := by
  funext t
  rw [RCLike.re_to_complex, Complex.exp_re]
  have hre : ((-(s : ℂ) + Complex.I) * (t : ℂ)).re = -s * t := by simp
  have him : ((-(s : ℂ) + Complex.I) * (t : ℂ)).im = t := by simp
  rw [hre, him, neg_mul]
  ring

private theorem hre (s : ℝ) (hs : 0 < s) : ((-(s : ℂ)) + Complex.I).re < 0 := by
  simpa using hs

private theorem integ (s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => Real.exp (-(s * t)) * (1 + Real.cos t)) (Ioi 0) := by
  rw [key s]
  exact Integrable.add (integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0)
    (Integrable.re (integrableOn_exp_mul_complex_Ioi (hre s hs) 0))

private theorem lap (s : ℝ) (hs : 0 < s) :
    laplace (fun t => 1 + Real.cos t) s = s⁻¹ + s / (s ^ 2 + 1) := by
  have h1 := integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0
  have h2 := integrableOn_exp_mul_complex_Ioi (hre s hs) 0
  show (∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * (1 + Real.cos t)) = _
  rw [key s, integral_add h1 (Integrable.re h2), integral_re h2,
    integral_exp_mul_Ioi (a := -s) (by linarith) 0, integral_exp_mul_complex_Ioi (hre s hs) 0]
  have hne : (-(s : ℂ) + Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  have hden : ((s ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (s ^ 2 + 1 : ℝ) ≠ 0)
  have hc : -Complex.exp ((-(s : ℂ) + Complex.I) * ((0 : ℝ) : ℂ)) / (-(s : ℂ) + Complex.I) =
      ((s : ℂ) + Complex.I) / ((s ^ 2 + 1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_eq_div_iff hne hden]
    push_cast
    linear_combination (-1 : ℂ) * Complex.I_sq
  have e1 : -Real.exp (-s * 0) / -s = s⁻¹ := by
    rw [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
  have e2 : ((s : ℂ) + Complex.I).re = s := by simp
  rw [hc, RCLike.re_to_complex, Complex.div_ofReal_re, e1, e2]

private theorem ratio (lam : ℝ) (hl : 0 < lam) :
    Tendsto (fun τ => laplace (fun t => 1 + Real.cos t) (τ * lam) /
      laplace (fun t => 1 + Real.cos t) τ) (𝓝[>] 0) (𝓝 (lam ^ (-(1 : ℝ)))) := by
  have hc : ContinuousAt (fun τ : ℝ => (lam⁻¹ * ((τ * lam) ^ 2 + 1) + τ ^ 2 * lam) * (τ ^ 2 + 1) /
      (((τ * lam) ^ 2 + 1) * (2 * τ ^ 2 + 1))) 0 := by
    exact ContinuousAt.div
      (f := fun τ : ℝ => (lam⁻¹ * ((τ * lam) ^ 2 + 1) + τ ^ 2 * lam) * (τ ^ 2 + 1))
      (g := fun τ : ℝ => ((τ * lam) ^ 2 + 1) * (2 * τ ^ 2 + 1)) (by fun_prop) (by fun_prop)
      (by norm_num)
  have h0 : lam ^ (-(1 : ℝ)) = (lam⁻¹ * ((0 * lam) ^ 2 + 1) + 0 ^ 2 * lam) * (0 ^ 2 + 1) /
      (((0 * lam) ^ 2 + 1) * (2 * 0 ^ 2 + 1)) := by
    rw [Real.rpow_neg_one]
    ring
  rw [h0]
  refine Tendsto.congr' ?_ (hc.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hτ' : 0 < τ := hτ
  rw [lap _ (mul_pos hτ' hl), lap _ hτ']
  field_simp
  ring

private theorem notEquiv : ¬ Asymptotics.IsEquivalent atTop
    (fun t => laplace (fun t => 1 + Real.cos t) (1 / t))
    (fun t => t * (fun t => 1 + Real.cos t) t * Real.Gamma 1) := by
  intro h
  have h' : ((fun t => laplace (fun t => 1 + Real.cos t) (1 / t)) -
      (fun t => t * (fun t => 1 + Real.cos t) t * Real.Gamma 1)) =o[atTop]
      (fun t => t * (fun t => 1 + Real.cos t) t * Real.Gamma 1) := h
  obtain ⟨T, hT⟩ := eventually_atTop.mp (h'.def (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨k, hk⟩ := exists_nat_gt T
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have htT : T ≤ (k : ℝ) * (2 * Real.pi) + Real.pi := by
    nlinarith [Real.pi_gt_three, hk, hk0,
      mul_nonneg hk0 (by linarith [Real.pi_gt_three] : (0 : ℝ) ≤ 2 * Real.pi - 1)]
  have htpos : 0 < (k : ℝ) * (2 * Real.pi) + Real.pi := by
    have := Real.pi_pos
    positivity
  have hcos := Real.cos_nat_mul_two_pi_add_pi k
  have hb := hT _ htT
  simp only [Pi.sub_apply, hcos, add_neg_cancel, mul_zero, zero_mul, sub_zero, norm_zero] at hb
  rw [lap (1 / ((k : ℝ) * (2 * Real.pi) + Real.pi)) (by positivity)] at hb
  have hp : 0 < (1 / ((k : ℝ) * (2 * Real.pi) + Real.pi))⁻¹ +
      1 / ((k : ℝ) * (2 * Real.pi) + Real.pi) /
        ((1 / ((k : ℝ) * (2 * Real.pi) + Real.pi)) ^ 2 + 1) := by
    positivity
  rw [Real.norm_eq_abs, abs_of_pos hp] at hb
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427093.main) := by
  intro H
  apply notEquiv
  exact H 1 (fun t => 1 + Real.cos t) one_pos
    (fun t _ => by
      show (0 : ℝ) ≤ 1 + Real.cos t
      linarith [Real.neg_one_le_cos t]) integ ratio
