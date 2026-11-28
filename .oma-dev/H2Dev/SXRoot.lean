import H2Dev.SXDefs
import H2Dev.SXClass2

/-!
# SXRoot: roots have parameters (Su–Xia §2.3, first half of Lemma 2.3 / Prop 2.4)

Package `P-root`. Blueprint §3 (nodes SX-R1 … SX-R5).
-/

namespace SuXia
open scoped commutatorElement

variable {p : ℕ} [hp : Fact p.Prime]

/-- SX-R1 (§2.3; Lemma 2.1 direction "⇐" content): every root with `|G/Φ| = p^d`,
`|Φ| = p^s` has a parameter `y_G ∈ P_{p,d,s}`. -/
theorem exists_presents {G : Type*} [Group G] [Finite G] {d s : ℕ} (hG : IsRoot p G)
    (hd : Nat.card (G ⧸ frattini G) = p ^ d) (hs : Nat.card (frattini G) = p ^ s) :
    ∃ y : Param p d s, Presents p G y := by
  sorry

/-- SX-R2 (§2.3, `y_G ∈ P*`): `Φ(G) = G^p[G,G]` is spanned by `π(V) ∪ β(V,V)`. -/
theorem adm_of_presents {G : Type*} [Group G] [Finite G] {d s : ℕ} (hG : IsRoot p G)
    {y : Param p d s} (hy : Presents p G y) : Adm y := by
  sorry

/-- SX-R3: parameters transport along isomorphisms. -/
theorem presents_of_mulEquiv {G H : Type*} [Group G] [Group H] {d s : ℕ}
    {y : Param p d s} (hy : Presents p G y) (e : G ≃* H) : Presents p H y := by
  sorry

/-- SX-R4 (§2.3: change of bases acts by `Γ`). -/
theorem presents_act {G : Type*} [Group G] {d s : ℕ} {y : Param p d s}
    (hy : Presents p G y) (g : Gam p d s) : Presents p G (act g y) := by
  sorry

/-- SX-R5 (§2.3: `y_G` is well defined up to `Γ`; "isomorphic ⇒ same orbit"). -/
theorem sameOrbit_of_presents {G : Type*} [Group G] [Finite G] {d s : ℕ} (hG : IsRoot p G)
    {y y' : Param p d s} (hy : Presents p G y) (hy' : Presents p G y') : SameOrbit y y' := by
  sorry

end SuXia
