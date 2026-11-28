import H2Dev.SXDefs

/-!
# SXNum: numerics of Su–Xia Lemmas 2.6 and 2.8

Package `P-num` (independent). Blueprint §7 (SX-N1 … SX-N4).
-/

namespace SuXia

/-- SX-N1: `λ(m) = 2m²(m−6)/27`. -/
theorem lam_eq (m : ℝ) : lam m = 2 * m ^ 2 * (m - 6) / 27 := by
  sorry

/-- SX-N2 (Lemma 2.8 identity). -/
theorem lemma28_identity (x : ℝ) :
    2 / 27 - x ^ 2 * (1 - x) / 2 = (x - 2 / 3) ^ 2 * (x + 1 / 3) / 2 := by
  sorry

/-- SX-N3: `x²(1−x)/2 ≤ 2/27` for `x ≥ 0` (true for `x ≥ −1/3`). -/
theorem quad_le (x : ℝ) (h0 : 0 ≤ x) : x ^ 2 * (1 - x) / 2 ≤ 2 / 27 := by
  sorry

/-- SX-N4 (the t = 0 exponent of Lemmas 2.7/2.8; the `|Γ|` normalisation loss, a factor ≤ 16 by
SX-G2, is handled separately): `s D_d − d² − s² ≤ λ(d+s) + (d+s+1)`. -/
theorem exponent_le (d s : ℕ) :
    (s : ℝ) * (d * (d + 1) / 2) - d ^ 2 - s ^ 2 ≤ lam (d + s) + (d + s + 1) := by
  sorry

/-- SX-N5: `Dd` agrees with the real formula. -/
theorem Dd_cast (d : ℕ) : (Dd d : ℝ) = d * (d + 1) / 2 := by
  sorry

/-- SX-N6 (exact exponent of Prop 8.5): with `x = d − 2m/3`, LHS − RHS equals
`−x²(m+x)/2 − (5+2t)mx/6 − (5/2+t)x²` up to the `C(m+1)` term; `C = (5+2t)²/24 + 1` works. -/
theorem exponent_t_le (t : ℕ) : ∃ C : ℝ, ∀ d s : ℕ,
    (s : ℝ) * (d * (d + 1) / 2) - d ^ 2 - s ^ 2 + t * d * s
      ≤ lam (d + s) + 2 * t * ((d : ℝ) + s) ^ 2 / 9 + C * (d + s + 1) := by
  sorry

/-- SX-N7a (off-strip cubic deficit): if not `d ≤ 3s ∧ s ≤ d` then `s D_d ≤ 2m³/27 − m³/300 + m²`. -/
theorem offstrip_cubic (d s : ℕ) (h : ¬ (d ≤ 3 * s ∧ s ≤ d)) :
    (s : ℝ) * (d * (d + 1) / 2) ≤ 2 * ((d : ℝ) + s) ^ 3 / 27 - ((d : ℝ) + s) ^ 3 / 300 + ((d : ℝ) + s) ^ 2 := by
  sorry

/-- SX-N7 (off-strip exponent, trivial stabilizer bound `|Γ_y| ≤ p^{d²+s²}`). -/
theorem offstrip_exponent_le (t : ℕ) : ∃ C : ℝ, ∀ d s : ℕ, ¬ (d ≤ 3 * s ∧ s ≤ d) →
    (s : ℝ) * (d * (d + 1) / 2) + t * d * s + t * (d ^ 2 + s ^ 2)
      ≤ lam (d + s) + 2 * t * ((d : ℝ) + s) ^ 2 / 9 + C * (d + s + 1) := by
  sorry

end SuXia
