import OMAStatements.S_mo_364296

/-!
# mo-364296: Integrability of the Fourier transform of a C¹ function with BV derivative

Source: https://mathoverflow.net/questions/364296
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain
Credit: the question is @joaonevess's; the argument is the classical one (Zygmund-type decay of
Fourier transforms of functions of bounded variation), as indicated in the MathOverflow answer.

Argument. Let `g = f'`, continuous with compact support, hence integrable. For a shift `h`,
`∫ |g(v) - g(v + h)| dv ≤ |h| · Var(g)`: cut the line into consecutive intervals of length `h`,
translate them all onto one interval, and bound the resulting telescoping-free sum pointwise by
the total variation. Writing `ĝ(ξ) = ½ ∫ e(-vξ) (g(v) - g(v + 1/(2ξ))) dv` (Mathlib's half period
translate from the Riemann-Lebesgue lemma) gives `|ĝ(ξ)| ≤ Var(g) / (4|ξ|)`. Since
`ĝ(ξ) = 2πiξ f̂(ξ)`, we get `ξ² |f̂(ξ)| ≤ Var(g) / (8π)`, and `|f̂(ξ)| ≤ ‖f‖₁` always, so
`|f̂(ξ)| ≤ C / (1 + ξ²)`, which is integrable.
-/

open MeasureTheory Set
open scoped FourierTransform Real

namespace OMA.P_mo_364296

/-- L¹ modulus of continuity of a continuous compactly supported function of bounded variation,
for a positive shift. -/
theorem shift_bound_pos (g : ℝ → ℂ) (hc : Continuous g) (hs : HasCompactSupport g)
    (hb : BoundedVariationOn g univ) {h : ℝ} (hh : 0 < h) :
    ∫ v, ‖g v - g (v + h)‖ ≤ h * (eVariationOn g univ).toReal := by
  obtain ⟨R, hR, hRg⟩ := hs.exists_pos_le_norm
  have key : ∀ x : ℝ, (x ≤ -R ∨ R ≤ x) → g x = 0 := by
    intro x hx
    apply hRg x
    rw [Real.norm_eq_abs]
    rcases hx with hx | hx
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact hx
  set V := (eVariationOn g univ).toReal with hV
  set φ : ℝ → ℝ := fun v => ‖g v - g (v + h)‖ with hφdef
  have hφc : Continuous φ := (hc.sub (hc.comp (continuous_add_right h))).norm
  have hφ0 : ∀ v, (v ≤ -R - h ∨ R ≤ v) → φ v = 0 := by
    intro v hv
    show ‖g v - g (v + h)‖ = 0
    rcases hv with hv | hv
    · rw [key v (Or.inl (by linarith)), key (v + h) (Or.inl (by linarith))]; simp
    · rw [key v (Or.inr hv), key (v + h) (Or.inr (by linarith))]; simp
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = -R - h := ⟨_, rfl⟩
  set N : ℕ := ⌈(2 * R + h) / h⌉₊ with hNdef
  have hN : (2 * R + h) / h ≤ N := Nat.le_ceil _
  have hNh : 2 * R + h ≤ N * h := (div_le_iff₀ hh).mp hN
  have hab : a ≤ a + N * h := by linarith
  have e1 : ∫ v, φ v = ∫ v in a..a + N * h, φ v := by
    rw [intervalIntegral.integral_of_le hab, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    apply hφ0
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hx | hx
    · left; linarith
    · right; linarith
  have e2 : ∫ v in a..a + N * h, φ v
      = ∑ k ∈ Finset.range N, ∫ v in (a + k * h)..(a + ((k + 1 : ℕ) : ℝ) * h), φ v := by
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := φ)
      (a := fun k : ℕ => a + k * h) (n := N) (fun k _ => hφc.intervalIntegrable _ _)
    simp only [Nat.cast_zero, zero_mul, add_zero] at this
    exact this.symm
  have e3 : ∀ k : ℕ, ∫ v in (a + k * h)..(a + ((k + 1 : ℕ) : ℝ) * h), φ v
      = ∫ t in a..a + h, φ (t + k * h) := by
    intro k
    rw [intervalIntegral.integral_comp_add_right]
    congr 1 <;> push_cast <;> ring
  have hsum : ∀ t : ℝ, ∑ k ∈ Finset.range N, φ (t + k * h) ≤ V := by
    intro t
    have hu : Monotone (fun i : ℕ => t + i * h) := by
      intro i j hij
      show t + (i : ℝ) * h ≤ t + (j : ℝ) * h
      have h1 : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
      have h2 := mul_le_mul_of_nonneg_right h1 hh.le
      linarith
    have hle := ENNReal.toReal_mono hb
      (eVariationOn.sum_le (f := g) (s := univ) (n := N) hu (fun _ => mem_univ _))
    rw [ENNReal.toReal_sum (fun _ _ => edist_ne_top _ _)] at hle
    refine le_trans (le_of_eq ?_) hle
    refine Finset.sum_congr rfl (fun k _ => ?_)
    show ‖g (t + k * h) - g (t + k * h + h)‖
      = (edist (g (t + ((k + 1 : ℕ) : ℝ) * h)) (g (t + k * h))).toReal
    rw [← dist_edist, dist_comm, dist_eq_norm,
      show t + ((k + 1 : ℕ) : ℝ) * h = t + k * h + h by push_cast; ring]
  have hcs : Continuous fun t : ℝ => ∑ k ∈ Finset.range N, φ (t + k * h) :=
    continuous_finset_sum _ fun k _ => hφc.comp (continuous_add_right _)
  calc ∫ v, φ v = ∑ k ∈ Finset.range N, ∫ t in a..a + h, φ (t + k * h) := by
        rw [e1, e2]; exact Finset.sum_congr rfl (fun k _ => e3 k)
    _ = ∫ t in a..a + h, ∑ k ∈ Finset.range N, φ (t + k * h) :=
        (intervalIntegral.integral_finsetSum
          (fun k _ => (hφc.comp (continuous_add_right _)).intervalIntegrable _ _)).symm
    _ ≤ ∫ _ in a..a + h, V :=
        intervalIntegral.integral_mono_on (by linarith) (hcs.intervalIntegrable _ _)
          intervalIntegrable_const (fun t _ => hsum t)
    _ = h * V := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- L¹ modulus of continuity for an arbitrary shift. -/
theorem shift_bound (g : ℝ → ℂ) (hc : Continuous g) (hs : HasCompactSupport g)
    (hb : BoundedVariationOn g univ) (h : ℝ) :
    ∫ v, ‖g v - g (v + h)‖ ≤ |h| * (eVariationOn g univ).toReal := by
  rcases lt_trichotomy h 0 with hneg | rfl | hpos
  · have := shift_bound_pos g hc hs hb (neg_pos.mpr hneg)
    rw [abs_of_neg hneg]
    calc ∫ v, ‖g v - g (v + h)‖ = ∫ v, ‖g (v + -h) - g (v + -h + h)‖ :=
          (integral_add_right_eq_self (fun v => ‖g v - g (v + h)‖) (-h)).symm
      _ = ∫ v, ‖g v - g (v + -h)‖ := by
          congr 1; ext v
          rw [show v + -h + h = v by ring, norm_sub_rev]
      _ ≤ _ := this
  · simp
  · rw [abs_of_pos hpos]; exact shift_bound_pos g hc hs hb hpos

/-- Quadratic decay of the Fourier transform. -/
theorem fourier_decay (f : ℝ → ℂ) (hfi : Integrable f) (hdiff : Differentiable ℝ f)
    (hgi : Integrable (deriv f)) (hgc : Continuous (deriv f)) (hgs : HasCompactSupport (deriv f))
    (hb : BoundedVariationOn (deriv f) univ) (ξ : ℝ) :
    ξ ^ 2 * ‖𝓕 f ξ‖ ≤ (eVariationOn (deriv f) univ).toReal / (8 * π) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [zero_pow two_ne_zero, zero_mul]
    exact div_nonneg ENNReal.toReal_nonneg (by positivity)
  set V := (eVariationOn (deriv f) univ).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hd := congrFun (Real.fourier_deriv hfi hdiff hgi) ξ
  have hc2 : ‖(2 * π * Complex.I * ξ : ℂ)‖ = 2 * π * |ξ| := by
    rw [norm_mul, norm_mul, norm_mul]
    simp [abs_of_pos Real.pi_pos]
  have hnorm : ‖𝓕 (deriv f) ξ‖ = 2 * π * |ξ| * ‖𝓕 f ξ‖ := by
    rw [hd, norm_smul, hc2]
  have hhp := fourierIntegral_eq_half_sub_half_period_translate (V := ℝ) (f := deriv f) hξ hgi
  have h1 : ‖𝓕 (deriv f) ξ‖
      ≤ 2⁻¹ * ∫ v, ‖deriv f v - deriv f (v + (1 / (2 * ‖ξ‖ ^ 2) : ℝ) • ξ)‖ := by
    rw [Real.fourier_eq, hhp, norm_smul, show ‖(1 / 2 : ℂ)‖ = 2⁻¹ by simp]
    gcongr
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; ext v; exact Circle.norm_smul _ _
  have ha : 0 < |ξ| := abs_pos.mpr hξ
  have hh : |(1 / (2 * ‖ξ‖ ^ 2) : ℝ) • ξ| = 1 / (2 * |ξ|) := by
    rw [smul_eq_mul, abs_mul, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * |ξ| ^ 2)),
      div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have h2 := shift_bound (deriv f) hgc hgs hb ((1 / (2 * ‖ξ‖ ^ 2) : ℝ) • ξ)
  rw [hh] at h2
  have hmain : 2 * π * |ξ| * ‖𝓕 f ξ‖ ≤ 2⁻¹ * (1 / (2 * |ξ|) * V) := by
    rw [← hnorm]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  have hX : 0 ≤ ‖𝓕 f ξ‖ := norm_nonneg _
  have hpi : 0 < π := Real.pi_pos
  have eq1 : ξ ^ 2 * ‖𝓕 f ξ‖ = (|ξ| / (2 * π)) * (2 * π * |ξ| * ‖𝓕 f ξ‖) := by
    rw [← sq_abs]; field_simp
  have eq2 : (|ξ| / (2 * π)) * (2⁻¹ * (1 / (2 * |ξ|) * V)) = V / (8 * π) := by
    field_simp; ring
  rw [eq1, ← eq2]
  exact mul_le_mul_of_nonneg_left hmain (by positivity)

end OMA.P_mo_364296

open OMA.P_mo_364296

theorem OMA.solution : type_of% @OMA.S_mo_364296.main := by
  intro f _ hcs hcd hbv
  have hfc : Continuous f := hcd.continuous
  have hfi : Integrable f := hfc.integrable_of_hasCompactSupport hcs
  have hgc : Continuous (deriv f) := hcd.continuous_deriv le_rfl
  have hgs : HasCompactSupport (deriv f) := hcs.deriv
  have hgi : Integrable (deriv f) := hgc.integrable_of_hasCompactSupport hgs
  have hdiff : Differentiable ℝ f := hcd.differentiable one_ne_zero
  refine ⟨hgi, ?_⟩
  set A := ∫ x, ‖f x‖ with hA
  set B := (eVariationOn (deriv f) univ).toReal / (8 * π) with hB
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ) Real.continuous_fourierChar
      continuous_inner hfi
  have hbound : ∀ ξ : ℝ, ‖𝓕 f ξ‖ ≤ (A + B) * (1 + ξ ^ 2)⁻¹ := by
    intro ξ
    have h0 : ‖𝓕 f ξ‖ ≤ A :=
      VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 volume (innerₗ ℝ) f ξ
    have h2 := fourier_decay f hfi hdiff hgi hgc hgs hbv ξ
    rw [le_mul_inv_iff₀ (by positivity)]
    nlinarith [h0, h2]
  exact (integrable_inv_one_add_sq.const_mul (A + B)).mono' hcont.aestronglyMeasurable
    (ae_of_all _ hbound)
