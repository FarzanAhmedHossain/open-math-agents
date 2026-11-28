import H2Dev.SXParam

/-!
# SXStab: stabilizer moments on the central strip (Su–Xia Lemma 3.2(a), 3.3, Lemma 8.1 crude)

Package `P-stab` (research core). Blueprint §9 (SX-S1). Only valid on a strip `s ≍ d`:
off it (e.g. `s = 0`, or `y = 0` with `s ≤ 1`) the stabilizer of `y = 0` is all of `Γ` and the
moment is huge. Off-strip parameters are handled by `SXGL.stab_moment_trivial` + SX-N7.
-/

namespace SuXia

/-- SX-S1: on the strip `d ≤ e s`, `s ≤ b d`: `Σ_{y ∈ P} |Γ_y|^h ≤ 2^{C(d+s+1)} |P|`.
SX-M1 uses `e = 3`, `b = 1`. -/
theorem stab_moment (h e b : ℕ) : ∃ C : ℕ, ∀ d s : ℕ, d ≤ e * s → s ≤ b * d →
    ∑ᶠ y : Param 2 d s, Nat.card (stab y) ^ h ≤ 2 ^ (C * (d + s + 1)) * Nat.card (Param 2 d s) := by
  sorry

end SuXia
