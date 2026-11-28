import H2Dev.SXCount
import H2Dev.SXStab
import H2Dev.SXGL
import H2Dev.SXNum

/-!
# SXRoots: roots-only Aut-moment bound (Su–Xia Prop 8.5 restricted to roots)

Package `P-roots`. Blueprint §10. `Σ_{roots, |Q| = 2^m} |Aut Q|^t ≤ 2^{λ(m) + (2t/9)m² + O(m)}`,
written ×27 in ℕ with the H1 slack factor `2^{8m²}` (the sharp factor `2^{12m²}` is also
provable from SX-N6, but not needed).
-/

namespace SuXia

/-- SX-M0a (central strip): C3 + S1 (h = t+1) + G2. -/
theorem autMoment_strip (t : ℕ) : ∃ C : ℕ, ∀ d s : ℕ, d ≤ 3 * s → s ≤ d →
    Nat.card (Σ x : rootClasses 2 d s, Fin t → MulAut (Quotient.out x.1 : FiniteGrp.{0}))
      * 2 ^ (d ^ 2 + s ^ 2) ≤ 2 ^ (C * (d + s + 1)) * 2 ^ (d * s * t + s * Dd d) := by
  sorry

/-- SX-M0b (everywhere): C3 + G4 + G1 + P3. -/
theorem autMoment_trivial (d s t : ℕ) :
    Nat.card (Σ x : rootClasses 2 d s, Fin t → MulAut (Quotient.out x.1 : FiniteGrp.{0}))
      ≤ 2 ^ (d * s * t + s * Dd d + t * (d ^ 2 + s ^ 2)) := by
  sorry

/-- SX-M1. From C6, M0a + N6 on the strip, M0b + N7 off it, `(m+1)` terms absorbed in `C`. -/
theorem roots_aut_moment (t : ℕ) : ∃ C : ℕ, ∀ m : ℕ,
    Nat.card (Σ x : rootClassesOrd 2 m, Fin t → MulAut (Quotient.out x.1 : FiniteGrp.{0})) ^ 27
      * 2 ^ (8 * m ^ 2) ≤ 2 ^ (2 * m ^ 3 + 6 * t * m ^ 2 + C * (m + 1)) := by
  sorry

end SuXia
