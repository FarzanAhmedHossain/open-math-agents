import OMAStatements.S_mo_83168
import Mathlib

/-!
# Disproof for mo-83168: solid angles of integer polytopal cones need not be rational

Source: https://mathoverflow.net/questions/83168
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

Credit: the comments on the question by the user then called Anonymous (now displayed as
'so-called friend Don') show that an irrational angle already occurs for `sl(3)`: if `θ` is a
rational multiple of `π` then `2 cos θ` is an algebraic integer. The asker's edit accepts that
`|C|` is not rational in general. We use a slightly different cone of `sl(3)` and Niven's
theorem (`niven` in Mathlib) for the irrationality.

1. In `𝔥 ⊆ ℝ³` take `u = (1,-1,0)` and `v = (3,-1,-2)` (both in `Λ`: their coordinate sums
   vanish) and `C = {det[u,x,1] ≥ 0} ∩ {det[v,x,1] ≤ 0}`.
2. The map `T x = ((x₀-x₁)/√2, (x₀+x₁-2x₂)/√6)` is a linear isometry `𝔥 ≃ ℝ²`, hence measure
   preserving. In these coordinates `(a, b)`, `C` is the sector `b ≥ 0`, `3 a/√6 - 2 b/√2 ≥ 0`,
   of angle `θ = arctan (√3/2)`.
3. In polar coordinates both `C ∩ B` and `B` have the same radial factor, and angular factors
   `θ` and `2π`; so `|C| = θ / (2π)`.
4. If `θ / (2π) = q ∈ ℚ` then `2θ = 4qπ` and `cos 2θ = 2 cos²θ - 1 = 1/7`, which Niven's
   theorem excludes.
-/

open OMA.S_mo_83168 MeasureTheory Real

namespace OMA.P_mo_83168

/-- Ambient space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

lemma mem_H {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : x ∈ H n ↔ ∑ i, x i = 0 := by
  rw [H, LinearMap.mem_ker]
  try rfl

lemma sum3 (x : H 3) : (x : E3) 0 + (x : E3) 1 + (x : E3) 2 = 0 := by
  have h := (mem_H (x : E3)).1 x.2
  simpa [Fin.sum_univ_three] using h

/-! ### The two lattice points -/

/-- `u = (1, -1, 0)`. -/
noncomputable def u0 : E3 := WithLp.toLp 2 ![1, -1, 0]
/-- `v = (3, -1, -2)`. -/
noncomputable def v0 : E3 := WithLp.toLp 2 ![3, -1, -2]

noncomputable def u : H 3 := ⟨u0, by rw [mem_H]; simp [u0, Fin.sum_univ_three] <;> norm_num⟩
noncomputable def v : H 3 := ⟨v0, by rw [mem_H]; simp [v0, Fin.sum_univ_three] <;> norm_num⟩

lemma u_mem : u ∈ Lam 3 := by
  refine ⟨![1, -1, 0], ?_⟩
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [u, u0, Fin.sum_univ_three] <;> norm_num

lemma v_mem : v ∈ Lam 3 := by
  refine ⟨![3, -1, -2], ?_⟩
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [v, v0, Fin.sum_univ_three] <;> norm_num

noncomputable def pu : Fin (3 - 2) → H 3 := fun _ => u
noncomputable def pv : Fin (3 - 2) → H 3 := fun _ => v

lemma f0 : ((0 : Fin 3) : ℕ) = 0 := rfl
lemma f1 : ((1 : Fin 3) : ℕ) = 1 := rfl
lemma f2 : ((2 : Fin 3) : ℕ) = 2 := rfl

lemma det_u (x : H 3) :
    (detMat 3 pu x).det = (x : E3) 0 + (x : E3) 1 - 2 * (x : E3) 2 := by
  rw [Matrix.det_fin_three]
  simp [detMat, pu, u, u0, f0, f1, f2] <;> ring

lemma det_v (x : H 3) :
    (detMat 3 pv x).det = -(x : E3) 0 + 5 * (x : E3) 1 - 4 * (x : E3) 2 := by
  rw [Matrix.det_fin_three]
  simp [detMat, pv, v, v0, f0, f1, f2] <;> ring

/-- The cone `C = {det[u,x,1] ≥ 0} ∩ {det[v,x,1] ≤ 0}`. -/
def Csec : Set (H 3) := halfSpace 3 pu true ∩ halfSpace 3 pv false

lemma Csec_cone : IsIntPolyCone 3 Csec :=
  IsIntPolyCone.inter (IsIntPolyCone.half pu (fun _ => u_mem) true)
    (IsIntPolyCone.half pv (fun _ => v_mem) false)

/-! ### The isometry `𝔥 ≃ ℝ²` -/

noncomputable def cc : ℝ := (√2)⁻¹
noncomputable def dd : ℝ := (√6)⁻¹

lemma cc_pos : 0 < cc := inv_pos.2 (Real.sqrt_pos.2 (by norm_num))
lemma dd_pos : 0 < dd := inv_pos.2 (Real.sqrt_pos.2 (by norm_num))

lemma hc : cc ^ 2 = 1 / 2 := by
  rw [cc, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma hd : dd ^ 2 = 1 / 6 := by
  rw [dd, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

noncomputable def Tfun (x : H 3) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![cc * ((x : E3) 0 - (x : E3) 1), dd * ((x : E3) 0 + (x : E3) 1 - 2 * (x : E3) 2)]

noncomputable def Tinv (y : EuclideanSpace ℝ (Fin 2)) : H 3 :=
  ⟨WithLp.toLp 2 ![cc * y 0 + dd * y 1, -(cc * y 0) + dd * y 1, -2 * (dd * y 1)], by
    rw [mem_H]; simp [Fin.sum_univ_three] <;> ring⟩

lemma Tinv_coe (y : EuclideanSpace ℝ (Fin 2)) :
    ((Tinv y : H 3) : E3) =
      WithLp.toLp 2 ![cc * y 0 + dd * y 1, -(cc * y 0) + dd * y 1, -2 * (dd * y 1)] := rfl

noncomputable def Tle : H 3 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := Tfun
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [Tfun] <;> ring
  map_smul' r x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [Tfun] <;> ring
  invFun := Tinv
  left_inv x := by
    show Tinv (Tfun x) = x
    have hx := sum3 x
    have h1 := hc
    have h2 := hd
    apply Subtype.ext
    rw [Tinv_coe]
    apply PiLp.ext
    intro i
    fin_cases i
    · simp [Tfun]
      linear_combination ((x : E3) 0 - (x : E3) 1) * h1 +
        ((x : E3) 0 + (x : E3) 1 - 2 * (x : E3) 2) * h2 - (1 / 3 : ℝ) * hx
    · simp [Tfun]
      linear_combination -((x : E3) 0 - (x : E3) 1) * h1 +
        ((x : E3) 0 + (x : E3) 1 - 2 * (x : E3) 2) * h2 - (1 / 3 : ℝ) * hx
    · simp [Tfun]
      linear_combination -2 * ((x : E3) 0 + (x : E3) 1 - 2 * (x : E3) 2) * h2 -
        (1 / 3 : ℝ) * hx
  right_inv y := by
    show Tfun (Tinv y) = y
    have h1 := hc
    have h2 := hd
    apply PiLp.ext
    intro i
    fin_cases i
    · simp [Tfun, Tinv_coe]
      linear_combination 2 * y 0 * h1
    · simp [Tfun, Tinv_coe]
      linear_combination 6 * y 1 * h2

lemma Tnorm (x : H 3) : ‖Tle x‖ = ‖x‖ := by
  have hx := sum3 x
  have h1 := hc
  have h2 := hd
  have hsq : ‖Tle x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [show ‖x‖ = ‖(x : E3)‖ from rfl, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
    show (Tfun x) 0 ^ 2 + (Tfun x) 1 ^ 2 = _
    simp [Tfun]
    linear_combination ((x : E3) 0 - (x : E3) 1) ^ 2 * h1 +
      ((x : E3) 0 + (x : E3) 1 - 2 * (x : E3) 2) ^ 2 * h2 -
      (1 / 3 : ℝ) * ((x : E3) 0 + (x : E3) 1 + (x : E3) 2) * hx
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

noncomputable def T : H 3 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := ⟨Tle, Tnorm⟩

lemma T0 (x : H 3) : (T x) 0 = cc * ((x : E3) 0 - (x : E3) 1) := rfl
lemma T1 (x : H 3) : (T x) 1 = dd * ((x : E3) 0 + (x : E3) 1 - 2 * (x : E3) 2) := rfl

/-- The coordinates `(a, b)` of a point of `𝔥`, as a point of `ℝ × ℝ`. -/
noncomputable def F (x : H 3) : ℝ × ℝ := ((T x) 0, (T x) 1)

lemma F_mp : MeasurePreserving F volume volume := by
  have h := (volume_preserving_finTwoArrow ℝ).comp
    ((PiLp.volume_preserving_ofLp (Fin 2)).comp T.measurePreserving)
  exact h

/-! ### The two planar regions -/

def Sdisc : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < 1}

def Ssec : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1} ∩
    ({p : ℝ × ℝ | 0 ≤ p.2} ∩ {p : ℝ × ℝ | 0 ≤ 3 * dd * p.1 - 2 * cc * p.2})

lemma Sdisc_meas : MeasurableSet Sdisc :=
  (isOpen_lt (by fun_prop) continuous_const).measurableSet

lemma Ssec_meas : MeasurableSet Ssec :=
  Sdisc_meas.inter ((isClosed_le continuous_const continuous_snd).measurableSet.inter
    (isClosed_le continuous_const (by fun_prop)).measurableSet)

lemma lt_one_iff_sq {a : ℝ} (ha : 0 ≤ a) : a < 1 ↔ a ^ 2 < 1 := by
  constructor <;> intro h <;> nlinarith

lemma ball_eq : Metric.ball (0 : H 3) 1 = F ⁻¹' Sdisc := by
  ext x
  rw [Metric.mem_ball, dist_zero_right]
  show ‖x‖ < 1 ↔ (T x) 0 ^ 2 + (T x) 1 ^ 2 < 1
  have h1 : ‖T x‖ = ‖x‖ := T.norm_map x
  have h2 : ‖T x‖ ^ 2 = (T x) 0 ^ 2 + (T x) 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [← h1, ← h2]
  exact lt_one_iff_sq (norm_nonneg _)

lemma mem_C (x : H 3) :
    x ∈ Csec ↔ 0 ≤ (T x) 1 ∧ 0 ≤ 3 * dd * (T x) 0 - 2 * cc * (T x) 1 := by
  show 0 ≤ (1 : ℝ) * (detMat 3 pu x).det ∧ 0 ≤ (-1 : ℝ) * (detMat 3 pv x).det ↔ _
  rw [T0, T1, det_u, det_v]
  have hc0 := cc_pos
  have hd0 := dd_pos
  have key : 3 * dd * (cc * ((x : E3) 0 - (x : E3) 1)) -
      2 * cc * (dd * ((x : E3) 0 + (x : E3) 1 - 2 * (x : E3) 2)) =
      (cc * dd) * ((-1 : ℝ) * (-(x : E3) 0 + 5 * (x : E3) 1 - 4 * (x : E3) 2)) := by ring
  rw [key, one_mul, mul_nonneg_iff_of_pos_left hd0,
    mul_nonneg_iff_of_pos_left (mul_pos hc0 hd0)]

lemma CB_eq : Csec ∩ Metric.ball (0 : H 3) 1 = F ⁻¹' Ssec := by
  ext x
  rw [Set.mem_inter_iff, mem_C, ball_eq]
  show (0 ≤ (T x) 1 ∧ 0 ≤ 3 * dd * (T x) 0 - 2 * cc * (T x) 1) ∧
      ((T x) 0 ^ 2 + (T x) 1 ^ 2 < 1) ↔ ((T x) 0 ^ 2 + (T x) 1 ^ 2 < 1) ∧
      (0 ≤ (T x) 1 ∧ 0 ≤ 3 * dd * (T x) 0 - 2 * cc * (T x) 1)
  tauto

/-! ### The sector angle -/

noncomputable def tt : ℝ := 3 * dd / (2 * cc)

lemma tt_pos : 0 < tt := div_pos (by have := dd_pos; positivity) (by have := cc_pos; positivity)

lemma h3 : 3 * dd = 2 * cc * tt := by
  have : 2 * cc ≠ 0 := by have := cc_pos; positivity
  rw [tt]
  exact (mul_div_cancel₀ _ this).symm

lemma tt_sq : tt ^ 2 = 3 / 4 := by
  rw [tt, div_pow, mul_pow, mul_pow, hc, hd]
  norm_num

/-- The sector angle `θ = arctan (√3 / 2)`. -/
noncomputable def th : ℝ := Real.arctan tt

lemma th_pos : 0 < th := Real.arctan_pos.2 tt_pos

lemma th_lt : th < π / 2 := Real.arctan_lt_pi_div_two tt

lemma cos_th_pos : 0 < cos th := Real.cos_arctan_pos tt

lemma ht : sin th = tt * cos th := by
  have h : tan th = tt := Real.tan_arctan tt
  rw [Real.tan_eq_sin_div_cos, div_eq_iff cos_th_pos.ne'] at h
  exact h

lemma cos_th_sq : cos th ^ 2 = 4 / 7 := by
  rw [th, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt (by positivity), tt_sq]
  norm_num

lemma sin_nonneg_iff' {ψ : ℝ} (h1 : -π < ψ) (h2 : ψ < π) : 0 ≤ sin ψ ↔ 0 ≤ ψ := by
  constructor
  · intro h
    by_contra hneg
    push_neg at hneg
    exact absurd h (not_le.2 (Real.sin_neg_of_neg_of_neg_pi_lt hneg h1))
  · intro h
    exact Real.sin_nonneg_of_nonneg_of_le_pi h h2.le

lemma polar_sq (r φ : ℝ) : (r * cos φ) ^ 2 + (r * sin φ) ^ 2 = r ^ 2 := by
  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

lemma disc_mem (r φ : ℝ) (hr : 0 < r) (_h1 : -π < φ) (_h2 : φ < π) :
    (r * cos φ, r * sin φ) ∈ Sdisc ↔ r < 1 ∧ φ ∈ (Set.univ : Set ℝ) := by
  show (r * cos φ) ^ 2 + (r * sin φ) ^ 2 < 1 ↔ r < 1 ∧ φ ∈ (Set.univ : Set ℝ)
  rw [polar_sq, ← lt_one_iff_sq hr.le]
  simp

lemma sec_mem (r φ : ℝ) (hr : 0 < r) (h1 : -π < φ) (h2 : φ < π) :
    (r * cos φ, r * sin φ) ∈ Ssec ↔ r < 1 ∧ φ ∈ Set.Icc 0 th := by
  have hθ0 := th_pos
  have hθ1 := th_lt
  have hcθ := cos_th_pos
  have hpi := Real.pi_pos
  have hkey : cos th * (3 * dd * (r * cos φ) - 2 * cc * (r * sin φ)) =
      2 * cc * r * sin (th - φ) := by
    rw [Real.sin_sub]
    linear_combination (r * cos th * cos φ) * h3 - (2 * cc * r * cos φ) * ht
  have hpos : 0 < 2 * cc * r := by have := cc_pos; positivity
  have e1 : (r * cos φ) ^ 2 + (r * sin φ) ^ 2 < 1 ↔ r < 1 := by
    rw [polar_sq, ← lt_one_iff_sq hr.le]
  have e2 : 0 ≤ r * sin φ ↔ 0 ≤ φ := by
    rw [mul_nonneg_iff_of_pos_left hr]
    exact sin_nonneg_iff' h1 h2
  have e3 : 0 ≤ φ → (0 ≤ 3 * dd * (r * cos φ) - 2 * cc * (r * sin φ) ↔ φ ≤ th) := by
    intro hφ
    rw [← mul_nonneg_iff_of_pos_left hcθ, hkey, mul_nonneg_iff_of_pos_left hpos,
      sin_nonneg_iff' (by linarith) (by linarith)]
    constructor <;> intro h <;> linarith
  show ((r * cos φ) ^ 2 + (r * sin φ) ^ 2 < 1 ∧ 0 ≤ r * sin φ ∧
      0 ≤ 3 * dd * (r * cos φ) - 2 * cc * (r * sin φ)) ↔ r < 1 ∧ 0 ≤ φ ∧ φ ≤ th
  rw [e1, e2]
  constructor
  · rintro ⟨h1', h2', h3'⟩
    exact ⟨h1', h2', (e3 h2').1 h3'⟩
  · rintro ⟨h1', h2', h3'⟩
    exact ⟨h1', h2', (e3 h2').2 h3'⟩

/-! ### Polar coordinates -/

/-- The common radial factor. -/
noncomputable def Irad : ENNReal :=
  ∫⁻ r in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) 1).indicator ENNReal.ofReal r

lemma key (A : Set ℝ) (hA : MeasurableSet A) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (hmem : ∀ r φ : ℝ, 0 < r → -π < φ → φ < π →
      ((r * cos φ, r * sin φ) ∈ S ↔ r < 1 ∧ φ ∈ A)) :
    volume S = Irad * volume (A ∩ Set.Ioo (-π) π) := by
  rw [← lintegral_indicator_one hS, ← lintegral_comp_polarCoord_symm]
  have hcongr : Set.EqOn
      (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • S.indicator 1 (polarCoord.symm p))
      (fun p : ℝ × ℝ => (Set.Ioo (0 : ℝ) 1).indicator ENNReal.ofReal p.1 *
        A.indicator (1 : ℝ → ENNReal) p.2) polarCoord.target := by
    intro p hp
    have hp' : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π := hp
    have h0 : 0 < p.1 := hp'.1
    have hm := hmem p.1 p.2 h0 hp'.2.1 hp'.2.2
    show ENNReal.ofReal p.1 • S.indicator 1 (polarCoord.symm p) =
      (Set.Ioo (0 : ℝ) 1).indicator ENNReal.ofReal p.1 * A.indicator (1 : ℝ → ENNReal) p.2
    rw [polarCoord_symm_apply]
    by_cases h1 : p.1 < 1
    · by_cases h2 : p.2 ∈ A
      · rw [Set.indicator_of_mem (hm.2 ⟨h1, h2⟩),
          Set.indicator_of_mem (show p.1 ∈ Set.Ioo (0 : ℝ) 1 from ⟨h0, h1⟩),
          Set.indicator_of_mem h2]
        simp
      · rw [Set.indicator_of_notMem (fun h => h2 (hm.1 h).2), Set.indicator_of_notMem h2]
        simp
    · rw [Set.indicator_of_notMem (fun h => h1 (hm.1 h).1),
        Set.indicator_of_notMem (fun h : p.1 ∈ Set.Ioo (0 : ℝ) 1 => h1 h.2)]
      simp
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul ((ENNReal.measurable_ofReal.indicator measurableSet_Ioo).aemeasurable)
      ((measurable_one.indicator hA).aemeasurable),
    lintegral_indicator_one hA, Measure.restrict_apply hA]
  rfl

lemma vol_disc : volume Sdisc = Irad * ENNReal.ofReal (2 * π) := by
  rw [key Set.univ MeasurableSet.univ Sdisc Sdisc_meas disc_mem, Set.univ_inter,
    Real.volume_Ioo, show π - -π = 2 * π by ring]

lemma vol_sec : volume Ssec = Irad * ENNReal.ofReal th := by
  rw [key (Set.Icc 0 th) measurableSet_Icc Ssec Ssec_meas sec_mem]
  have hsub : Set.Icc 0 th ∩ Set.Ioo (-π) π = Set.Icc 0 th := by
    apply Set.inter_eq_left.2
    intro y hy
    have := Real.pi_pos
    have := th_lt
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [hsub, Real.volume_Icc, sub_zero]

lemma solid : solidAngle 3 Csec = th / (2 * π) := by
  have hB : volume (Metric.ball (0 : H 3) 1) = Irad * ENNReal.ofReal (2 * π) := by
    rw [ball_eq, F_mp.measure_preimage Sdisc_meas.nullMeasurableSet, vol_disc]
  have hCB : volume (Csec ∩ Metric.ball (0 : H 3) 1) = Irad * ENNReal.ofReal th := by
    rw [CB_eq, F_mp.measure_preimage Ssec_meas.nullMeasurableSet, vol_sec]
  have hpos : volume (Metric.ball (0 : H 3) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume _ one_pos).ne'
  have hfin : volume (Metric.ball (0 : H 3) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have h2π : ENNReal.ofReal (2 * π) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hI0 : Irad ≠ 0 := by
    intro h
    apply hpos
    rw [hB, h, zero_mul]
  have hIt : Irad ≠ ⊤ := by
    intro h
    apply hfin
    rw [hB, h, ENNReal.top_mul h2π]
  have hIr : Irad.toReal ≠ 0 := (ENNReal.toReal_pos hI0 hIt).ne'
  unfold solidAngle
  rw [hCB, hB, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal th_pos.le,
    ENNReal.toReal_ofReal (by positivity), mul_div_mul_left _ _ hIr]

/-! ### Irrationality via Niven's theorem -/

lemma irr (q : ℚ) (hq : th / (2 * π) = q) : False := by
  have hπ : (2 * π) ≠ 0 := by positivity
  rw [div_eq_iff hπ] at hq
  have h2 : 2 * th = ((4 * q : ℚ) : ℝ) * π := by
    push_cast
    linear_combination 2 * hq
  have hc2 : cos (2 * th) = ((1 / 7 : ℚ) : ℝ) := by
    rw [Real.cos_two_mul, cos_th_sq]
    norm_num
  have hn := niven ⟨4 * q, h2⟩ ⟨1 / 7, hc2⟩
  rw [hc2] at hn
  norm_num [Set.mem_insert_iff, Set.mem_singleton_iff] at hn

end OMA.P_mo_83168

open OMA.P_mo_83168 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83168.main) := by
  intro h
  obtain ⟨q, hq⟩ := h 3 (by norm_num) Csec Csec_cone
  rw [solid] at hq
  exact irr q hq
