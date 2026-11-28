import H2Dev.SXDefs
import H2Dev.SXClass2
import H2Dev.SXRoot

/-!
# SXAutSeq: `|Aut G| ≤ p^{ds} |Γ_{y_G}|` (Su–Xia Lemma 2.3, upper half)

Package `P-aut`. Blueprint §4 (SX-A1 … SX-A3). Only the injectivity half of the exact
sequence `1 → Hom(V,W) → Aut G → Γ_{y_G}` is needed for H1.
-/

namespace SuXia

variable {p : ℕ} [hp : Fact p.Prime]

lemma finite_mulAut {G : Type*} [Group G] [Finite G] : Finite (MulAut G) :=
  Finite.of_injective (fun a : MulAut G => (a : G ≃ G)) MulEquiv.toEquiv_injective

lemma finite_gam' {d s : ℕ} : Finite (Gam p d s) := by
  have h1 : Finite (Vsp p d ≃ₗ[ZMod p] Vsp p d) :=
    Finite.of_injective (fun e : Vsp p d ≃ₗ[ZMod p] Vsp p d => (e : Vsp p d → Vsp p d))
      DFunLike.coe_injective
  have h2 : Finite (Wsp p s ≃ₗ[ZMod p] Wsp p s) :=
    Finite.of_injective (fun e : Wsp p s ≃ₗ[ZMod p] Wsp p s => (e : Wsp p s → Wsp p s))
      DFunLike.coe_injective
  exact Finite.instProd

/-- SX-A2 (Lemma 2.3, kernel ↪ `Hom(V,W)`, fibre count): automorphisms inducing the
identity on `G/Φ` number at most `p^{ds}` (for roots they are automatically the
identity on `Φ`). -/
theorem ncard_ker_le {G : Type*} [Group G] [Finite G] (hG : IsRoot p G) {d s : ℕ}
    (hd : Nat.card (G ⧸ frattini G) = p ^ d) (hs : Nat.card (frattini G) = p ^ s) :
    {a : MulAut G | (∀ x : G, (QuotientGroup.mk (a x) : G ⧸ frattini G) = QuotientGroup.mk x)}.ncard
      ≤ p ^ (d * s) := by
  classical
  have hr : Group.rank G = d := by
    have h := OMA.SimsLite.card_quot_frattini hG.1
    rw [hd] at h
    exact (Nat.pow_right_injective hp.out.two_le h).symm
  obtain ⟨S, hSc, hS⟩ := Group.rank_spec G
  let toΦ : G → frattini G := fun g => if h : g ∈ frattini G then ⟨g, h⟩ else 1
  let F : MulAut G → (S → frattini G) := fun a i => toΦ ((a i)⁻¹ * i)
  have hle := Set.ncard_le_ncard_of_injOn (t := (Set.univ : Set (S → frattini G))) F
    (fun _ _ => Set.mem_univ _) ?_ (Set.toFinite _)
  · refine hle.trans (le_of_eq ?_)
    rw [Set.ncard_univ, Nat.card_fun, hs, Nat.card_eq_fintype_card, Fintype.card_coe, hSc, hr,
      ← pow_mul, mul_comm]
  · intro a ha b hb hab
    have hmem : ∀ c : MulAut G, (∀ x : G, (QuotientGroup.mk (c x) : G ⧸ frattini G) =
        QuotientGroup.mk x) → ∀ x : G, (c x)⁻¹ * x ∈ frattini G :=
      fun c hc x => QuotientGroup.eq.mp (hc x)
    have heq : ∀ i ∈ (S : Set G), a i = b i := by
      intro i hi
      have h := congrFun hab ⟨i, hi⟩
      simp only [F, toΦ, dif_pos (hmem a ha i), dif_pos (hmem b hb i)] at h
      have h' := congrArg Subtype.val h
      simpa using h'
    have := MonoidHom.eq_of_eqOn_dense hS (f := a.toMonoidHom) (g := b.toMonoidHom) heq
    exact MulEquiv.ext (fun x => DFunLike.congr_fun this x)

/-- SX-A1: the induced pair `(P,Q)` of an automorphism stabilizes `y`, and each fibre has at most `p^{ds}`
elements. (The homomorphism property is not asserted and not needed by SX-A3.) -/
theorem exists_autHom {G : Type*} [Group G] [Finite G] {d s : ℕ} (hG : IsRoot p G)
    {y : Param p d s} (hy : Presents p G y) :
    ∃ f : MulAut G → Gam p d s, (∀ a, f a ∈ stab y) ∧
      ∀ g ∈ Set.range f, (f ⁻¹' {g}).ncard ≤ p ^ (d * s) := by
  classical
  have hfin := finite_mulAut (G := G)
  obtain ⟨φ, ψ, hsurj, hk, hβ, hπ⟩ := hy
  have mΦ : ∀ (a : MulAut G) (x : G), x ∈ frattini G → a x ∈ frattini G := fun a x hx =>
    frattini_le_comap_frattini_of_surjective (φ := (a : G ≃* G).toMonoidHom) a.surjective hx
  have key : ∀ a : MulAut G, ∃ g : Gam p d s, act g y = y ∧
      (∀ x, g.1 (Multiplicative.toAdd (φ x)) = Multiplicative.toAdd (φ (a x))) := by
    intro a
    let rA : frattini G ≃* frattini G :=
      { toFun := fun z => ⟨a z, mΦ a z z.2⟩
        invFun := fun z => ⟨a.symm z, mΦ a⁻¹ z z.2⟩
        left_inv := fun z => by simp
        right_inv := fun z => by simp
        map_mul' := fun z z' => Subtype.ext (map_mul a _ _) }
    have hk' : (φ.comp (a : G ≃* G).toMonoidHom).ker = frattini G := by
      ext x
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, hk]
      refine ⟨fun h => ?_, mΦ a x⟩
      have := mΦ a⁻¹ _ h
      simpa using this
    obtain ⟨g, hg, hP, -⟩ := exists_gam_of_data (y := y) (y' := y) φ (φ.comp (a : G ≃* G).toMonoidHom)
      ψ (rA.trans ψ) hsurj (hsurj.comp a.surjective) hk hk' hβ hπ
      (by
        intro x x' h
        have h' : ⁅a x, a x'⁆ ∈ frattini G := by
          rw [← map_commutatorElement]; exact mΦ a _ h
        show Multiplicative.toAdd (ψ ⟨a ⁅x, x'⁆, mΦ a _ h⟩) = _
        rw [psi_congr ψ (map_commutatorElement a x x') _ h', hβ _ _ h']
        rfl)
      (by
        intro x h
        have h' : (a x) ^ p ∈ frattini G := by rw [← map_pow]; exact mΦ a _ h
        show Multiplicative.toAdd (ψ ⟨a (x ^ p), mΦ a _ h⟩) = _
        rw [psi_congr ψ (map_pow a x p) _ h', hπ _ h']
        rfl)
    exact ⟨g, hg, hP⟩
  choose f hf hfP using key
  refine ⟨f, hf, ?_⟩
  rintro _ ⟨a0, rfl⟩
  have hd : Nat.card (G ⧸ frattini G) = p ^ d := by
    rw [Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hk.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)).toEquiv]
    simp [Nat.card_eq_fintype_card]
  have hs : Nat.card (frattini G) = p ^ s := by
    rw [Nat.card_congr ψ.toEquiv]
    simp [Nat.card_eq_fintype_card]
  refine le_trans (Set.ncard_le_ncard_of_injOn (fun a => a * a0⁻¹) ?_ ?_ (Set.toFinite _))
    (ncard_ker_le hG hd hs)
  · intro a ha
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at ha
    simp only [Set.mem_setOf_eq]
    intro x
    have hφ : ∀ u, φ (a u) = φ (a0 u) := by
      intro u
      apply Multiplicative.toAdd.injective
      rw [← hfP a u, ← hfP a0 u, ha]
    apply QuotientGroup.eq.mpr
    rw [← hk, MonoidHom.mem_ker, map_mul, map_inv, MulAut.mul_apply, hφ, MulAut.inv_apply,
      MulEquiv.apply_symm_apply, inv_mul_cancel]
  · intro a _ b _ h
    exact mul_right_cancel h

/-- SX-A3 (Lemma 2.3, upper bound used in Prop 8.5). -/
theorem card_mulAut_le {G : Type*} [Group G] [Finite G] {d s : ℕ} (hG : IsRoot p G)
    {y : Param p d s} (hy : Presents p G y) :
    Nat.card (MulAut G) ≤ p ^ (d * s) * Nat.card (stab y) := by
  classical
  have := finite_mulAut (G := G)
  have := finite_gam' (p := p) (d := d) (s := s)
  have : Fintype (MulAut G) := Fintype.ofFinite _
  obtain ⟨f, hf, hfib⟩ := exists_autHom hG hy
  have h := Finset.card_le_mul_card_image (f := f) Finset.univ (p ^ (d * s)) (by
    intro b hb
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hb
    have e : (f ⁻¹' {f a}) = ↑(Finset.univ.filter (fun a' => f a' = f a)) := by
      ext; simp
    have := hfib (f a) ⟨a, rfl⟩
    rw [e, Set.ncard_coe_finset] at this
    exact this)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  rw [← Set.Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
  rw [Set.Nat.card_coe_set_eq]
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  intro g hg
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
  exact hf a

end SuXia
