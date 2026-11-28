import H2Dev.SXDefs

/-!
# SXNum: numerics of Su–Xia Lemmas 2.6 and 2.8

Package `P-num` (independent). Blueprint §7 (SX-N1 … SX-N4).
-/

namespace SuXia

/-- SX-N1: `λ(m) = 2m²(m−6)/27`. -/
theorem lam_eq (m : ℝ) : lam m = 2 * m ^ 2 * (m - 6) / 27 := by
  unfold lam; ring

/-- SX-N2 (Lemma 2.8 identity). -/
theorem lemma28_identity (x : ℝ) :
    2 / 27 - x ^ 2 * (1 - x) / 2 = (x - 2 / 3) ^ 2 * (x + 1 / 3) / 2 := by
  ring

/-- SX-N3: `x²(1−x)/2 ≤ 2/27` for `x ≥ 0` (true for `x ≥ −1/3`). -/
theorem quad_le (x : ℝ) (h0 : 0 ≤ x) : x ^ 2 * (1 - x) / 2 ≤ 2 / 27 := by
  nlinarith [mul_nonneg (sq_nonneg (x - 2/3)) h0]

/-- SX-N4 (the t = 0 exponent of Lemmas 2.7/2.8; the `|Γ|` normalisation loss, a factor ≤ 16 by
SX-G2, is handled separately): `s D_d − d² − s² ≤ λ(d+s) + (d+s+1)`. -/
theorem exponent_le (d s : ℕ) :
    (s : ℝ) * (d * (d + 1) / 2) - d ^ 2 - s ^ 2 ≤ lam (d + s) + (d + s + 1) := by
  have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hs : (0:ℝ) ≤ s := Nat.cast_nonneg s
  unfold lam
  nlinarith [mul_nonneg hd (sq_nonneg ((d:ℝ) - 2*s)), mul_nonneg hs (sq_nonneg ((d:ℝ) - 2*s)), sq_nonneg ((d:ℝ)-2*s-1), sq_nonneg ((d:ℝ) - 2*s + 1), mul_nonneg hd hs, sq_nonneg ((d:ℝ)-2*s-3/2)]

/-- SX-N5: `Dd` agrees with the real formula. -/
theorem Dd_cast (d : ℕ) : (Dd d : ℝ) = d * (d + 1) / 2 := by
  unfold Dd
  have h2 : 2 ∣ d * (d + 1) := (Nat.even_mul_succ_self d).two_dvd
  rw [Nat.cast_div h2 (by norm_num)]
  push_cast; ring

/-- SX-N6 (exact exponent of Prop 8.5): with `x = d − 2m/3`, LHS − RHS equals
`−x²(m+x)/2 − (5+2t)mx/6 − (5/2+t)x²` up to the `C(m+1)` term; `C = (5+2t)²/24 + 1` works. -/
theorem exponent_t_le (t : ℕ) : ∃ C : ℝ, ∀ d s : ℕ,
    (s : ℝ) * (d * (d + 1) / 2) - d ^ 2 - s ^ 2 + t * d * s
      ≤ lam (d + s) + 2 * t * ((d : ℝ) + s) ^ 2 / 9 + C * (d + s + 1) := by
  refine ⟨(5+2*(t:ℝ))^2/24+1, fun d s => ?_⟩
  have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hs : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have ht : (0:ℝ) ≤ t := Nat.cast_nonneg t
  unfold lam
  nlinarith [mul_nonneg hd (sq_nonneg ((d:ℝ) - 2*s)), mul_nonneg hs (sq_nonneg ((d:ℝ) - 2*s)), mul_nonneg hd hs, mul_nonneg ht hd, mul_nonneg ht hs,
    mul_nonneg ht (sq_nonneg ((d:ℝ)-2*s)), sq_nonneg ((d:ℝ)-2*s-(5+2*t)/2), sq_nonneg ((d:ℝ) - 2*s + (5+2*t)/2), mul_nonneg hs (sq_nonneg ((d:ℝ)-2*s-(5+2*t)/2)), mul_nonneg hd (sq_nonneg ((d:ℝ)-2*s+(5+2*t)/2))]

/-- SX-N7a (off-strip cubic deficit): if not `d ≤ 3s ∧ s ≤ d` then `s D_d ≤ 2m³/27 − m³/300 + m²`. -/
theorem offstrip_cubic (d s : ℕ) (h : ¬ (d ≤ 3 * s ∧ s ≤ d)) :
    (s : ℝ) * (d * (d + 1) / 2) ≤ 2 * ((d : ℝ) + s) ^ 3 / 27 - ((d : ℝ) + s) ^ 3 / 300 + ((d : ℝ) + s) ^ 2 := by
  have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hs : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have h' : (d:ℝ) ≥ 3*s ∨ (s:ℝ) ≥ d := by
    rcases Nat.lt_or_ge (3*s) d with h1 | h1
    · left; exact_mod_cast h1.le
    · right; have : d < s := by omega
      exact_mod_cast this.le
  rcases h' with h | h
  · nlinarith [mul_nonneg (mul_nonneg hs hs) (sub_nonneg.2 h), mul_nonneg (mul_nonneg hd hd) (sub_nonneg.2 h), mul_nonneg (mul_nonneg hd hs) (sub_nonneg.2 h), mul_nonneg hd hs, mul_nonneg (mul_nonneg hd hs) hs, mul_nonneg (mul_nonneg hd hs) hd, pow_nonneg hs 3, pow_nonneg hd 3]
  · nlinarith [mul_nonneg (mul_nonneg hs hs) (sub_nonneg.2 h), mul_nonneg (mul_nonneg hd hd) (sub_nonneg.2 h), mul_nonneg (mul_nonneg hd hs) (sub_nonneg.2 h), mul_nonneg hd hs, mul_nonneg (mul_nonneg hd hs) hs, mul_nonneg (mul_nonneg hd hs) hd, pow_nonneg hs 3, pow_nonneg hd 3]

/-- SX-N7 (off-strip exponent, trivial stabilizer bound `|Γ_y| ≤ p^{d²+s²}`). -/
theorem offstrip_exponent_le (t : ℕ) : ∃ C : ℝ, ∀ d s : ℕ, ¬ (d ≤ 3 * s ∧ s ≤ d) →
    (s : ℝ) * (d * (d + 1) / 2) + t * d * s + t * (d ^ 2 + s ^ 2)
      ≤ lam (d + s) + 2 * t * ((d : ℝ) + s) ^ 2 / 9 + C * (d + s + 1) := by
  refine ⟨75*((t:ℝ)+2)^2, fun d s h => ?_⟩
  have h1 := offstrip_cubic d s h
  have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hs : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have ht : (0:ℝ) ≤ t := Nat.cast_nonneg t
  have hm : (0:ℝ) ≤ d + s := by positivity
  have key := mul_nonneg hm (sq_nonneg (((d:ℝ)+s) - 150*(t+2)))
  unfold lam
  nlinarith [mul_nonneg ht (mul_nonneg hd hs), mul_nonneg ht (sq_nonneg ((d:ℝ)+s)), sq_nonneg ((d:ℝ)+s), mul_nonneg hd hs]

end SuXia
