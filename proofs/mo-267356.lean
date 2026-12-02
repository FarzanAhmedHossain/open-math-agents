import OMAStatements.S_mo_267356
import Mathlib

/-!
# Proof for mo-267356: the asker's `T_3`-like operator takes `χ` to `χ^3`

Source: https://mathoverflow.net/questions/267356
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

Write `ζ = e^{2πi/8}`, so the constants are `ζ^5, ζ^2, ζ^3` and `ζ^8 = 1`. Put
`δ₀ = [[3,0],[0,1]], δ₁ = [[1,0],[0,3]], δ₂ = [[1,1],[0,3]], δ₃ = [[1,2],[0,3]]`, so that
`g = Σ c_j f ∘ δ_j` with `c = (1, 1, ζ^5, ζ^2)`. The coset bookkeeping is:

* under `T`: `δ₀T = T^3 δ₀`, `δ₁T = δ₂`, `δ₂T = δ₃`, `δ₃T = T δ₁`;
* under `R`: `δ₀R = -(T R⁻¹) δ₂`, `δ₁R = R^3 δ₁`, `δ₂R = (R T⁻¹)^3 δ₃`, `δ₃R = -(T R⁻¹ T) δ₀`.

Each word is applied one letter at a time, using the hypotheses at explicit points of the upper
half-plane (all of the form `(az+b)/(cz+d)` with integer entries and determinant 3), and the
resulting linear relations are collected with `linear_combination`.
-/

open OMA.S_mo_267356

namespace OMA.P_mo_267356

/-- `Im ((az+b)/(cz+d)) > 0` for real `a, b, c, d` with `ad - bc > 0` and `Im z > 0`. -/
lemma im_pos_of {z w : ℂ} (a b c d : ℝ) (hz : 0 < z.im) (hdet : 0 < a * d - b * c)
    (hw : w = ((a : ℂ) * z + b) / ((c : ℂ) * z + d)) : 0 < w.im := by
  subst hw
  have hre : ((c : ℂ) * z + d).re = c * z.re + d := by simp
  have him : ((c : ℂ) * z + d).im = c * z.im := by simp
  have hre' : ((a : ℂ) * z + b).re = a * z.re + b := by simp
  have him' : ((a : ℂ) * z + b).im = a * z.im := by simp
  have hne : ((c : ℂ) * z + d) ≠ 0 := by
    intro h
    have h1 := congrArg Complex.im h
    have h2 := congrArg Complex.re h
    rw [him, Complex.zero_im] at h1
    rw [hre, Complex.zero_re] at h2
    have hc : c = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · exact absurd h hz.ne'
    subst hc
    have hd : d = 0 := by simpa using h2
    subst hd
    simp at hdet
  have hN : 0 < Complex.normSq ((c : ℂ) * z + d) := Complex.normSq_pos.mpr hne
  rw [Complex.div_im, hre, him, hre', him', div_sub_div_same]
  apply div_pos _ hN
  have h : a * z.im * (c * z.re + d) - (a * z.re + b) * (c * z.im) =
      z.im * (a * d - b * c) := by ring
  rw [h]
  exact mul_pos hz hdet

/-- `cz + d ≠ 0` for real `c ≠ 0` and `Im z > 0`. -/
lemma lin_ne {z w : ℂ} (c d : ℝ) (hz : 0 < z.im) (hc : c ≠ 0)
    (hw : w = (c : ℂ) * z + d) : w ≠ 0 := by
  subst hw
  intro h
  have h1 := congrArg Complex.im h
  have him : ((c : ℂ) * z + d).im = c * z.im := by simp
  rw [him, Complex.zero_im] at h1
  rcases mul_eq_zero.mp h1 with h | h
  · exact hc h
  · exact hz.ne' h

/-- A point written as a fraction. -/
lemma frac_eq {x N D : ℂ} (hD : D ≠ 0) (h : x * D = N) : x = N / D := (eq_div_iff hD).mpr h

/-- `q = R p` for fractions `p = N/D`, `q = N'/D'`, reduced to a polynomial identity. -/
lemma relR {p q N D N' D' : ℂ} (hp : p = N / D) (hq : q = N' / D') (hD : D ≠ 0) (hD' : D' ≠ 0)
    (h : N' * (4 * N + D) = N * D') : q * (4 * p + 1) = p := by
  subst hp hq
  have ha : D * D⁻¹ = 1 := mul_inv_cancel₀ hD
  have hb : D' * D'⁻¹ = 1 := mul_inv_cancel₀ hD'
  linear_combination (D'⁻¹ * D⁻¹) * h - N' * D'⁻¹ * ha + N * D⁻¹ * hb

/-- `q = T p` for fractions `p = N/D`, `q = N'/D'`, reduced to a polynomial identity. -/
lemma relT {p q N D N' D' : ℂ} (hp : p = N / D) (hq : q = N' / D') (hD : D ≠ 0) (hD' : D' ≠ 0)
    (h : N' * D = (N + D) * D') : q = p + 1 := by
  subst hp hq
  have ha : D * D⁻¹ = 1 := mul_inv_cancel₀ hD
  have hb : D' * D'⁻¹ = 1 := mul_inv_cancel₀ hD'
  linear_combination (D⁻¹ * D'⁻¹) * h - N' * D'⁻¹ * ha + N * D⁻¹ * hb + D * D⁻¹ * hb + ha

end OMA.P_mo_267356

open OMA.P_mo_267356 in
theorem OMA.solution : type_of% @OMA.S_mo_267356.main := by
  intro f hT hR z hz
  -- the constants as powers of `ζ = e^{2πi/8}`
  have h5 : Complex.exp (10 * Real.pi * Complex.I / 8) =
      Complex.exp (2 * Real.pi * Complex.I / 8) ^ 5 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h2 : Complex.exp (4 * Real.pi * Complex.I / 8) =
      Complex.exp (2 * Real.pi * Complex.I / 8) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h3 : Complex.exp (6 * Real.pi * Complex.I / 8) =
      Complex.exp (2 * Real.pi * Complex.I / 8) ^ 3 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h8 : Complex.exp (2 * Real.pi * Complex.I / 8) ^ 8 = 1 := by
    rw [← Complex.exp_nat_mul]
    have e : ((8 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 8) = 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [e]
    exact Complex.exp_two_pi_mul_I
  simp only [heckeG]
  rw [h5, h2, h3]
  set ζ := Complex.exp (2 * Real.pi * Complex.I / 8) with hζ
  -- one letter at a time
  have hT' : ∀ p q : ℂ, 0 < p.im → q = p + 1 → f q = ζ * f p := by
    intro p q hp hq
    rw [hq]
    exact hT p hp
  have hR' : ∀ p q : ℂ, 0 < p.im → q * (4 * p + 1) = p → f q = ζ * f p := by
    intro p q hp hq
    have hne : 4 * p + 1 ≠ 0 := lin_ne 4 1 hp (by norm_num) (by push_cast <;> ring)
    have hq' : q = p / (4 * p + 1) := by
      rw [eq_div_iff hne]
      exact hq
    rw [hq']
    exact hR p hp
  -- nonvanishing denominators
  have n1 : 4 * z + 1 ≠ 0 := lin_ne 4 1 hz (by norm_num) (by push_cast <;> ring)
  have n2 : 4 * z + 3 ≠ 0 := lin_ne 4 3 hz (by norm_num) (by push_cast <;> ring)
  have n3 : 8 * z + 3 ≠ 0 := lin_ne 8 3 hz (by norm_num) (by push_cast <;> ring)
  have n4 : 12 * z + 3 ≠ 0 := lin_ne 12 3 hz (by norm_num) (by push_cast <;> ring)
  have n5 : 4 * z - 1 ≠ 0 := lin_ne 4 (-1) hz (by norm_num) (by push_cast <;> ring)
  have n6 : 8 * z + 1 ≠ 0 := lin_ne 8 1 hz (by norm_num) (by push_cast <;> ring)
  -- points of the upper half-plane used
  have i3z : 0 < (3 * z).im := im_pos_of 3 0 0 1 hz (by norm_num) (by push_cast <;> ring)
  have i3z1 : 0 < (3 * z + 1).im := im_pos_of 3 1 0 1 hz (by norm_num) (by push_cast <;> ring)
  have i3z2 : 0 < (3 * z + 2).im := im_pos_of 3 2 0 1 hz (by norm_num) (by push_cast <;> ring)
  have iz3 : 0 < (z / 3).im := im_pos_of 1 0 0 3 hz (by norm_num) (by push_cast <;> ring)
  have iv : 0 < ((-z - 1) / (4 * z + 1)).im :=
    im_pos_of (-1) (-1) 4 1 hz (by norm_num) (by push_cast <;> ring)
  have ib1 : 0 < (z / (4 * z + 3)).im :=
    im_pos_of 1 0 4 3 hz (by norm_num) (by push_cast <;> ring)
  have ib2 : 0 < (z / (8 * z + 3)).im :=
    im_pos_of 1 0 8 3 hz (by norm_num) (by push_cast <;> ring)
  have ip1 : 0 < ((z - 1) / 3).im :=
    im_pos_of 1 (-1) 0 3 hz (by norm_num) (by push_cast <;> ring)
  have ip3 : 0 < ((-3 * z) / (4 * z - 1)).im :=
    im_pos_of (-3) 0 4 (-1) hz (by norm_num) (by push_cast <;> ring)
  have ip5 : 0 < ((-5 * z - 1) / (8 * z + 1)).im :=
    im_pos_of (-5) (-1) 8 1 hz (by norm_num) (by push_cast <;> ring)
  have is2 : 0 < ((-3 * z - 1) / (12 * z + 3)).im :=
    im_pos_of (-3) (-1) 12 3 hz (by norm_num) (by push_cast <;> ring)
  constructor
  · -- the action of `T`
    have t1 := hT' (3 * z) (3 * z + 1) i3z (by ring)
    have t2 := hT' (3 * z + 1) (3 * z + 2) i3z1 (by ring)
    have t3 := hT' (3 * z + 2) (3 * (z + 1)) i3z2 (by ring)
    have t4 := hT' (z / 3) ((z + 1 + 2) / 3) iz3 (by ring)
    have e1 : f ((z + 1 + 1) / 3) = f ((z + 2) / 3) := by
      congr 1
      ring
    linear_combination t3 + ζ * t2 + ζ ^ 2 * t1 + ζ ^ 5 * e1 + ζ ^ 2 * t4 -
      f ((z + 1) / 3) * h8
  · -- the action of `R`
    have three_ne : (3 : ℂ) ≠ 0 := by norm_num
    have n13 : (4 * z + 1) * 3 ≠ 0 := mul_ne_zero n1 three_ne
    have m1 : (4 * z + 1) * (4 * z + 1)⁻¹ = 1 := mul_inv_cancel₀ n1
    -- δ₀ R = -(T R⁻¹) δ₂
    have a1 := hR' ((-z - 1) / (4 * z + 1)) ((z + 1) / 3) iv
      (relR rfl rfl n1 three_ne (by ring))
    have a2 := hT' ((-z - 1) / (4 * z + 1)) (3 * (z / (4 * z + 1))) iv
      (relT rfl (frac_eq (N := 3 * z) n1 (by linear_combination 3 * z * m1)) n1 n1 (by ring))
    -- δ₁ R = R^3 δ₁
    have b1 := hR' (z / 3) (z / (4 * z + 3)) iz3 (relR rfl rfl three_ne n2 (by ring))
    have b2 := hR' (z / (4 * z + 3)) (z / (8 * z + 3)) ib1 (relR rfl rfl n2 n3 (by ring))
    have b3 := hR' (z / (8 * z + 3)) (z / (4 * z + 1) / 3) ib2
      (relR rfl (frac_eq (N := z) n13 (by linear_combination z * m1)) n3 n13 (by ring))
    -- δ₂ R = (R T⁻¹)^3 δ₃
    have c1 := hT' ((z - 1) / 3) ((z + 2) / 3) ip1 (by ring)
    have c2 := hR' ((z - 1) / 3) ((z - 1) / (4 * z - 1)) ip1
      (relR rfl rfl three_ne n5 (by ring))
    have c3 := hT' (-3 * z / (4 * z - 1)) ((z - 1) / (4 * z - 1)) ip3
      (relT rfl rfl n5 n5 (by ring))
    have c4 := hR' (-3 * z / (4 * z - 1)) (3 * z / (8 * z + 1)) ip3
      (relR rfl rfl n5 n6 (by ring))
    have c5 := hT' ((-5 * z - 1) / (8 * z + 1)) (3 * z / (8 * z + 1)) ip5
      (relT rfl rfl n6 n6 (by ring))
    have c6 := hR' ((-5 * z - 1) / (8 * z + 1)) ((z / (4 * z + 1) + 1) / 3) ip5
      (relR rfl (frac_eq (N := 5 * z + 1) n13 (by linear_combination z * m1)) n6 n13
        (by ring))
    -- δ₃ R = -(T R⁻¹ T) δ₀
    have d1 := hT' (3 * z) (3 * z + 1) i3z (by ring)
    have d2 := hR' ((-3 * z - 1) / (12 * z + 3)) (3 * z + 1) is2
      (relR rfl (div_one (3 * z + 1)).symm n4 one_ne_zero (by ring))
    have d3 := hT' ((-3 * z - 1) / (12 * z + 3)) ((z / (4 * z + 1) + 2) / 3) is2
      (relT rfl (frac_eq (N := 9 * z + 2) n13 (by linear_combination z * m1)) n4 n13
        (by ring))
    linear_combination (a2 - a1) + (b3 + ζ * b2 + ζ ^ 2 * b1) +
      ζ ^ 5 * (c6 - c5 + c4 - c3 + c2 - c1) + ζ ^ 2 * (d3 - d2 + d1) - f ((z + 1) / 3) * h8
