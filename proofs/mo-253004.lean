import OMAStatements.S_mo_253004
import Mathlib

/-!
Disproof of the uniqueness claim for MathOverflow 253004.

Idea from Christian Remling's comment on the question: lower-order contributions can be
shuffled around, `μ' + ν = (μ + ν((-∞, x]))'`. Concretely, on test functions
`D δ₀ + δ₀ = D (δ₀ + 1_[0,1] dx) + δ₁`, since `-φ'(0) + φ(0) = -φ'(0) - ∫₀¹ φ' + φ(1)`.
Both representations have minimal order 1 (no measure represents either distribution, nor
either first-order summand), yet their order-0 measures `δ₀` and `δ₁` differ.

Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain
-/

open MeasureTheory Set Filter Topology OMA.S_mo_253004

/-- Test functions `φ` with `φ 0 = 0`, `φ' 0 = 1`, `φ 1 = 0` but small pairing with a
given signed Radon measure: `φ(x) = x χ(x)` with `χ` a bump of radius `ε`. -/
private theorem key (p q : Measure ℝ) (hp : IsLocallyFiniteMeasure p)
    (hq : IsLocallyFiniteMeasure q) :
    ∃ φ : ℝ → ℝ, IsTest φ ∧ φ 0 = 0 ∧ deriv φ 0 = 1 ∧ φ 1 = 0 ∧ |pair p q φ| < 1 := by
  have hM : 0 ≤ p.real (Icc (-1 : ℝ) 1) + q.real (Icc (-1 : ℝ) 1) :=
    add_nonneg measureReal_nonneg measureReal_nonneg
  obtain ⟨ε, hε0, hε1, hεPQ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ε * (p.real (Icc (-1 : ℝ) 1) + q.real (Icc (-1 : ℝ) 1)) < 1 := by
    generalize p.real (Icc (-1 : ℝ) 1) + q.real (Icc (-1 : ℝ) 1) = M at hM
    refine ⟨1 / (M + 2), by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
      linarith
  let χ : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by positivity, by linarith⟩
  have hrOut : χ.rOut = ε := rfl
  let φ : ℝ → ℝ := fun x => x * χ x
  have hsupp : ∀ x : ℝ, ε ≤ |x| → φ x = 0 := by
    intro x hx
    have hz : χ x = 0 := χ.zero_of_le_dist (by rw [hrOut, Real.dist_eq, sub_zero]; exact hx)
    change x * χ x = 0
    rw [hz, mul_zero]
  have hbound : ∀ x : ℝ, ‖φ x‖ ≤ ε := by
    intro x
    rcases le_or_gt ε |x| with hx | hx
    · rw [hsupp x hx, norm_zero]
      exact hε0.le
    · change ‖x * χ x‖ ≤ ε
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (χ.nonneg' x)]
      have h1 : χ x ≤ 1 := χ.le_one
      calc |x| * χ x ≤ |x| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg x)
        _ ≤ ε := by linarith
  have htest : IsTest φ := by
    refine ⟨contDiff_id.mul χ.contDiff, ?_⟩
    have hc : HasCompactSupport (id * (χ : ℝ → ℝ)) := χ.hasCompactSupport.mul_left
    exact hc
  have h0 : φ 0 = 0 := by
    change (0 : ℝ) * χ 0 = 0
    rw [zero_mul]
  have h1 : φ 1 = 0 := hsupp 1 (by rw [abs_one]; exact hε1)
  have hev : φ =ᶠ[𝓝 0] id := by
    filter_upwards [χ.eventuallyEq_one] with x hx
    rw [Pi.one_apply] at hx
    change x * χ x = x
    rw [hx, mul_one]
  have hd : deriv φ 0 = 1 := by
    rw [hev.deriv_eq, deriv_id]
  have hint : ∀ μ : Measure ℝ, IsLocallyFiniteMeasure μ →
      ‖∫ x, φ x ∂μ‖ ≤ ε * μ.real (Icc (-1 : ℝ) 1) := by
    intro μ hμ
    have hz : ∀ x, x ∉ Icc (-1 : ℝ) 1 → φ x = 0 := by
      intro x hx
      apply hsupp
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · rw [abs_of_neg (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        linarith
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    exact norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top (fun x _ => hbound x)
  refine ⟨φ, htest, h0, hd, h1, ?_⟩
  have a := hint p hp
  have b := hint q hq
  rw [Real.norm_eq_abs] at a b
  obtain ⟨a1, a2⟩ := abs_le.1 a
  obtain ⟨b1, b2⟩ := abs_le.1 b
  have hm := mul_add ε (p.real (Icc (-1 : ℝ) 1)) (q.real (Icc (-1 : ℝ) 1))
  unfold pair
  rw [abs_lt]
  constructor <;> linarith

private noncomputable def R1 : Rep where
  n := 1
  pos := fun k => if k ≤ 1 then Measure.dirac 0 else 0
  neg := fun _ => 0
  pos_lf := fun k => by
    show IsLocallyFiniteMeasure (if k ≤ 1 then Measure.dirac (0 : ℝ) else 0)
    split_ifs <;> infer_instance
  neg_lf := fun _ => by
    show IsLocallyFiniteMeasure (0 : Measure ℝ)
    infer_instance

private noncomputable def R2 : Rep where
  n := 1
  pos := fun k => if k = 0 then Measure.dirac 1 else
    if k = 1 then Measure.dirac 0 + volume.restrict (Icc (0 : ℝ) 1) else 0
  neg := fun _ => 0
  pos_lf := fun k => by
    show IsLocallyFiniteMeasure (if k = 0 then Measure.dirac (1 : ℝ) else
      if k = 1 then Measure.dirac 0 + volume.restrict (Icc (0 : ℝ) 1) else 0)
    haveI : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
      isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
    split_ifs <;> infer_instance
  neg_lf := fun _ => by
    show IsLocallyFiniteMeasure (0 : Measure ℝ)
    infer_instance

private theorem R1pos0 : R1.pos 0 = Measure.dirac 0 := by simp [R1]
private theorem R1pos1 : R1.pos 1 = Measure.dirac 0 := by simp [R1]
private theorem R2pos0 : R2.pos 0 = Measure.dirac 1 := by simp [R2]
private theorem R2pos1 : R2.pos 1 = Measure.dirac 0 + volume.restrict (Icc (0 : ℝ) 1) := by
  simp [R2]
private theorem R1neg (k : ℕ) : R1.neg k = 0 := rfl
private theorem R2neg (k : ℕ) : R2.neg k = 0 := rfl

private theorem pair_dirac (a : ℝ) (f : ℝ → ℝ) : pair (Measure.dirac a) 0 f = f a := by
  simp [pair, integral_dirac]

private theorem act_order_one (R : Rep) (hn : R.n = 1) (φ : ℝ → ℝ) :
    R.act φ = pair (R.pos 0) (R.neg 0) φ - pair (R.pos 1) (R.neg 1) (deriv φ) := by
  simp only [Rep.act, hn, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Finset.sum_range_one, zero_add, pow_zero, pow_one, one_mul, iteratedDeriv_zero,
    iteratedDeriv_one]
  ring

private theorem act_order_zero (R : Rep) (hn : R.n = 0) (φ : ℝ → ℝ) :
    R.act φ = pair (R.pos 0) (R.neg 0) φ := by
  simp only [Rep.act, hn, zero_add, Finset.sum_range_one, pow_zero, one_mul,
    iteratedDeriv_zero]

/-- The fundamental theorem of calculus step: `∫ φ' d(δ₀ + 1_[0,1] dx) = φ'(0) + φ(1) - φ(0)`. -/
private theorem intR2 (φ : ℝ → ℝ) (hφ : IsTest φ) :
    pair (Measure.dirac 0 + volume.restrict (Icc (0 : ℝ) 1)) 0 (deriv φ) =
      deriv φ 0 + (φ 1 - φ 0) := by
  have h1 : ContDiff ℝ 1 φ := hφ.1.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hdc : Continuous (deriv φ) := h1.continuous_deriv le_rfl
  have hds : HasCompactSupport (deriv φ) := hφ.2.deriv
  have hdiff : Differentiable ℝ φ := h1.differentiable one_ne_zero
  have hI1 : Integrable (deriv φ) (Measure.dirac (0 : ℝ)) :=
    hdc.integrable_of_hasCompactSupport hds
  have hI2 : Integrable (deriv φ) (volume.restrict (Icc (0 : ℝ) 1)) :=
    (hdc.integrable_of_hasCompactSupport hds (μ := volume)).integrableOn
  have hftc : ∫ x in Icc (0 : ℝ) 1, deriv φ x = φ 1 - φ 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_deriv_eq_sub (fun x _ => hdiff x)
      (hdc.intervalIntegrable 0 1)
  unfold pair
  rw [integral_add_measure hI1 hI2, integral_dirac, hftc, integral_zero_measure, sub_zero]

private theorem actR1 (φ : ℝ → ℝ) : R1.act φ = φ 0 - deriv φ 0 := by
  rw [act_order_one R1 rfl, R1pos0, R1pos1, R1neg, R1neg, pair_dirac, pair_dirac]

private theorem actR2 (φ : ℝ → ℝ) (hφ : IsTest φ) :
    R2.act φ = φ 1 - (deriv φ 0 + (φ 1 - φ 0)) := by
  rw [act_order_one R2 rfl, R2pos0, R2pos1, R2neg, R2neg, pair_dirac, intR2 φ hφ]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253004.main) := by
  intro h
  have hsame : SameDist R1 R2 := fun φ hφ => by
    rw [actR1, actR2 φ hφ]
    ring
  -- (a) for R1: no order-0 representation of `φ ↦ φ 0 - φ' 0` exists.
  have hmin1 : MinimalOrder R1 := by
    intro R' hR'
    by_contra hlt
    change ¬ 1 ≤ R'.n at hlt
    have hn : R'.n = 0 := by omega
    obtain ⟨φ, hφ, h0, hd, -, hsmall⟩ := key (R'.pos 0) (R'.neg 0) (R'.pos_lf 0) (R'.neg_lf 0)
    have e := hR' φ hφ
    rw [actR1, h0, hd, act_order_zero R' hn] at e
    rw [e] at hsmall
    norm_num at hsmall
  have hmin2 : MinimalOrder R2 := by
    intro R' hR'
    exact hmin1 R' (fun φ hφ => (hR' φ hφ).trans (hsame φ hφ).symm)
  -- (b) for R1: `D δ₀` is not a measure.
  have hb1 : SummandsMinimal R1 := by
    rintro k hk1 hkn ⟨j, p, q, hj, hp, hq, hrep⟩
    change k ≤ 1 at hkn
    obtain rfl : k = 1 := by omega
    obtain rfl : j = 0 := by omega
    obtain ⟨φ, hφ, h0, hd, -, hsmall⟩ := key p q hp hq
    have e := hrep φ hφ
    rw [R1pos1, R1neg, iteratedDeriv_one, pair_dirac, hd, iteratedDeriv_zero] at e
    rw [pow_zero, one_mul] at e
    rw [← e] at hsmall
    norm_num at hsmall
  -- (b) for R2: `D (δ₀ + 1_[0,1] dx)` is not a measure.
  have hb2 : SummandsMinimal R2 := by
    rintro k hk1 hkn ⟨j, p, q, hj, hp, hq, hrep⟩
    change k ≤ 1 at hkn
    obtain rfl : k = 1 := by omega
    obtain rfl : j = 0 := by omega
    obtain ⟨φ, hφ, h0, hd, h1, hsmall⟩ := key p q hp hq
    have e := hrep φ hφ
    rw [R2pos1, R2neg, iteratedDeriv_one, intR2 φ hφ, hd, h0, h1, iteratedDeriv_zero] at e
    rw [pow_zero, one_mul] at e
    rw [← e] at hsmall
    norm_num at hsmall
  -- The order-0 measures differ: `δ₀ ≠ δ₁` on a bump centred at 0.
  have hall := h R1 R2 hmin1 hb1 hmin2 hb2 hsame 0 (Nat.zero_le _)
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have ht : IsTest (χ : ℝ → ℝ) := ⟨χ.contDiff, χ.hasCompactSupport⟩
  have e0 : χ 0 = 1 := χ.one_of_mem_closedBall (by
    show (0 : ℝ) ∈ Metric.closedBall 0 (1 / 4)
    rw [Metric.mem_closedBall, dist_self]
    norm_num)
  have e1 : χ 1 = 0 := χ.zero_of_le_dist (by
    show (1 / 2 : ℝ) ≤ dist (1 : ℝ) 0
    rw [Real.dist_eq]
    norm_num)
  have e := hall χ ht
  rw [R1pos0, R2pos0, R1neg, R2neg, pair_dirac, pair_dirac, e0, e1] at e
  norm_num at e
