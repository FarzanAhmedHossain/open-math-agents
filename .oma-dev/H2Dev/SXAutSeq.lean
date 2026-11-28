import H2Dev.SXDefs
import H2Dev.SXClass2

/-!
# SXAutSeq: `|Aut G| ≤ p^{ds} |Γ_{y_G}|` (Su–Xia Lemma 2.3, upper half)

Package `P-aut`. Blueprint §4 (SX-A1 … SX-A3). Only the injectivity half of the exact
sequence `1 → Hom(V,W) → Aut G → Γ_{y_G}` is needed for H1.
-/

namespace SuXia

variable {p : ℕ} [hp : Fact p.Prime]

/-- SX-A1: the induced pair `(P,Q)` of an automorphism stabilizes `y`, and each fibre has at most `p^{ds}`
elements. (The homomorphism property is not asserted and not needed by SX-A3.) -/
theorem exists_autHom {G : Type*} [Group G] [Finite G] {d s : ℕ} (hG : IsRoot p G)
    {y : Param p d s} (hy : Presents p G y) :
    ∃ f : MulAut G → Gam p d s, (∀ a, f a ∈ stab y) ∧
      ∀ g ∈ Set.range f, (f ⁻¹' {g}).ncard ≤ p ^ (d * s) := by
  sorry

/-- SX-A2 (Lemma 2.3, kernel ↪ `Hom(V,W)`, fibre count): automorphisms inducing the
identity on `G/Φ` number at most `p^{ds}` (for roots they are automatically the
identity on `Φ`). -/
theorem ncard_ker_le {G : Type*} [Group G] [Finite G] (hG : IsRoot p G) {d s : ℕ}
    (hd : Nat.card (G ⧸ frattini G) = p ^ d) (hs : Nat.card (frattini G) = p ^ s) :
    {a : MulAut G | (∀ x : G, (QuotientGroup.mk (a x) : G ⧸ frattini G) = QuotientGroup.mk x)}.ncard
      ≤ p ^ (d * s) := by
  sorry

/-- SX-A3 (Lemma 2.3, upper bound used in Prop 8.5). -/
theorem card_mulAut_le {G : Type*} [Group G] [Finite G] {d s : ℕ} (hG : IsRoot p G)
    {y : Param p d s} (hy : Presents p G y) :
    Nat.card (MulAut G) ≤ p ^ (d * s) * Nat.card (stab y) := by
  sorry

end SuXia
