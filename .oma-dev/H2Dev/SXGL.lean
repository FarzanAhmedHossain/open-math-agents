import H2Dev.SXParam

/-!
# SXGL: size of `Γ = GL_d × GL_s` and trivial stabilizer bounds

Package `P-gl` (Wave 1). `|GL_n(2)| ≥ 0.2887·2^{n²}`, so `|Γ_{2,d,s}| ≥ 2^{d²+s²}/12.01`; we use 16.
Sources: `Matrix.card_GL_field`, `H2Dev.Alt2` (`card_GL_le`).
-/

namespace SuXia

/-- SX-G1. -/
theorem card_gam_le (p : ℕ) [Fact p.Prime] (d s : ℕ) :
    Nat.card (Gam p d s) ≤ p ^ (d ^ 2 + s ^ 2) := by
  sorry

/-- SX-G2 (lower bound for `p = 2`). -/
theorem card_gam_ge (d s : ℕ) : 2 ^ (d ^ 2 + s ^ 2) ≤ 16 * Nat.card (Gam 2 d s) := by
  sorry

/-- SX-G3. -/
theorem card_stab_le {p : ℕ} [Fact p.Prime] {d s : ℕ} (y : Param p d s) :
    Nat.card (stab y) ≤ Nat.card (Gam p d s) := by
  sorry

/-- SX-G4: trivial moment bound (used off the central strip). -/
theorem stab_moment_trivial {p : ℕ} [Fact p.Prime] (h d s : ℕ) :
    ∑ᶠ y : Param p d s, Nat.card (stab y) ^ h ≤ Nat.card (Param p d s) * Nat.card (Gam p d s) ^ h := by
  sorry

end SuXia
