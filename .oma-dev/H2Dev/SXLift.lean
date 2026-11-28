import H2Dev.SXRoot
import H2Dev.SXClass2

/-!
# SXLift: same parameter ⇒ isomorphic (Su–Xia Lemma 2.3 lifting / Prop 2.4 injectivity)

Package `P-lift`. Blueprint §5 (SX-L1, SX-L2). Free-group-free proof via the diagonal
subgroup `D = ⟨(g_i,h_i)⟩ ≤ G × H` (cf. `H2Dev.Rigidity.diagSub`): `Φ(D)` lies in a graph so
`|D| ≤ p^{d+s}`, both projections are onto by Burnside, hence bijective.
-/

namespace SuXia

variable {p : ℕ} [hp : Fact p.Prime]

/-- SX-L1. -/
theorem nonempty_mulEquiv_of_presents {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    {d s : ℕ} (hG : IsRoot p G) (hH : IsRoot p H) {y : Param p d s}
    (hyG : Presents p G y) (hyH : Presents p H y) : Nonempty (G ≃* H) := by
  sorry

/-- SX-L2 (Prop 2.4, class ↦ orbit injective). Proof: `presents_act` (SX-R4) + SX-L1. -/
theorem nonempty_mulEquiv_of_sameOrbit {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    {d s : ℕ} (hG : IsRoot p G) (hH : IsRoot p H) {y y' : Param p d s}
    (hyG : Presents p G y) (hyH : Presents p H y') (h : SameOrbit y y') : Nonempty (G ≃* H) := by
  sorry

end SuXia
