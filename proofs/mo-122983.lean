import OMAStatements.S_mo_122983
import Mathlib

/-!
Proof for mo-122983: under `E[X] = a` the capacity of the channel `Y | X = x ~ Bernoulli(x)` is
the binary entropy `h(a)`, attained by the two-point law `(1-a) δ₀ + a δ₁`.

Credit: the answer at https://mathoverflow.net/questions/122983 treats the case `a = 1/2`
(the law `P(X=0) = P(X=1) = 1/2`); the general argument below is written for this file.

* Upper bound: for `x ∈ [0,1]` and any `c`, `x log (x/c) ≤ -x log c` (since `x log x ≤ 0`).
  Hence the integrand is at most `-x log a - (1-x) log (1-a)`, whose integral is `h(a)` because
  `∫ x dμ = a`. (If the integrand were not integrable the integral would be `0 ≤ h(a)`.)
* Attainment: for `μ = (1-a) δ₀ + a δ₁` the mean is `a` and
  `I = (1-a) log (1/(1-a)) + a log (1/a) = h(a)`.
-/

open MeasureTheory OMA.S_mo_122983

namespace OMA.P_mo_122983

theorem term_le (x c : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x * Real.log (x / c) ≤ -(x * Real.log c) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [Real.log_div hx hc]
  nlinarith [mul_nonneg hx0 (neg_nonneg.2 (Real.log_nonpos hx0 hx1))]

theorem upper (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (μ : Measure ℝ) (h : Admissible a μ) :
    mutualInfo μ ≤ Real.binEntropy a := by
  obtain ⟨hP, hs, hm⟩ := h
  have hae : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := mem_ae_iff.2 hs
  have hid : Integrable (fun x : ℝ => x) μ :=
    Integrable.mono' (integrable_const (1 : ℝ)) measurable_id.aestronglyMeasurable
      (by
        filter_upwards [hae] with x hx
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hx.1, hx.2])
  have hm' : ∫ x, x ∂μ = a := hm
  have h1 : Integrable (fun x : ℝ => x * (-Real.log a)) μ := hid.mul_const _
  have h2 : Integrable (fun x : ℝ => (1 - x) * (-Real.log (1 - a))) μ :=
    ((integrable_const (1 : ℝ)).sub hid).mul_const _
  have hR : Integrable (fun x : ℝ => x * (-Real.log a) + (1 - x) * (-Real.log (1 - a))) μ :=
    h1.add h2
  unfold mutualInfo
  rw [hm]
  by_cases hI : Integrable (fun x => klBern x a) μ
  · calc ∫ x, klBern x a ∂μ
        ≤ ∫ x, (x * (-Real.log a) + (1 - x) * (-Real.log (1 - a))) ∂μ := by
          refine integral_mono_ae hI hR ?_
          filter_upwards [hae] with x hx
          unfold klBern
          have e1 := term_le x a hx.1 hx.2
          have e2 := term_le (1 - x) (1 - a) (by linarith [hx.2]) (by linarith [hx.1])
          linarith
      _ = Real.binEntropy a := by
          rw [integral_add h1 h2, integral_mul_const, integral_mul_const,
            integral_sub (integrable_const (1 : ℝ)) hid, hm']
          simp [Real.binEntropy, Real.log_inv]
          ring
  · rw [integral_undef hI]
    exact Real.binEntropy_nonneg ha.1 ha.2

theorem integrable_dirac' (f : ℝ → ℝ) (hf : Measurable f) (b : ℝ) :
    Integrable f (Measure.dirac b) :=
  Integrable.mono' (integrable_const |f b|) hf.aestronglyMeasurable
    (by
      rw [ae_dirac_eq]
      exact Filter.eventually_pure.2 (le_of_eq (Real.norm_eq_abs _)))

theorem integral_two (f : ℝ → ℝ) (hf : Measurable f) (p q : ENNReal) (hp : p ≠ ⊤)
    (hq : q ≠ ⊤) :
    ∫ x, f x ∂(p • Measure.dirac (0 : ℝ) + q • Measure.dirac 1) =
      p.toReal * f 0 + q.toReal * f 1 := by
  rw [integral_add_measure ((integrable_dirac' f hf 0).smul_measure hp)
      ((integrable_dirac' f hf 1).smul_measure hq),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [smul_eq_mul]

/-- The optimal two-point law `(1-a) δ₀ + a δ₁`. -/
noncomputable def twoPoint (a : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - a) • Measure.dirac (0 : ℝ) + ENNReal.ofReal a • Measure.dirac 1

theorem twoPoint_mean (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) : mean (twoPoint a) = a := by
  unfold mean twoPoint
  rw [integral_two (fun x => x) measurable_id _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith [ha.2]), ENNReal.toReal_ofReal ha.1]
  ring

theorem twoPoint_adm (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) : Admissible a (twoPoint a) := by
  refine ⟨⟨?_⟩, ?_, twoPoint_mean a ha⟩
  · simp only [twoPoint, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith [ha.2]) ha.1]
    simp
  · simp [twoPoint, Measure.dirac_apply]

theorem twoPoint_info (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    mutualInfo (twoPoint a) = Real.binEntropy a := by
  unfold mutualInfo
  rw [twoPoint_mean a ha]
  unfold twoPoint
  rw [integral_two (fun x => klBern x a) (by unfold klBern; fun_prop) _ _
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith [ha.2]), ENNReal.toReal_ofReal ha.1]
  simp [klBern, Real.binEntropy, one_div]
  ring

end OMA.P_mo_122983

theorem OMA.solution : type_of% @OMA.S_mo_122983.main := by
  intro a ha
  refine ⟨⟨OMA.P_mo_122983.twoPoint a, OMA.P_mo_122983.twoPoint_adm a ha,
    OMA.P_mo_122983.twoPoint_info a ha⟩, ?_⟩
  rintro I ⟨μ, hμ, rfl⟩
  exact OMA.P_mo_122983.upper a ha μ hμ
