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


open scoped commutatorElement

private lemma vsp_pow_p {d : ℕ} (m : Multiplicative (Vsp p d)) : m ^ p = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  simp

/-- L1 core (diagonal-subgroup trick, via the elementary abelian quotient of the fibre product). -/
private theorem lift_core {G H : Type*} [Group G] [Group H] {d s : ℕ} {y : Param p d s}
    (φG : G →* Multiplicative (Vsp p d)) (ψG : frattini G ≃* Multiplicative (Wsp p s))
    (hsG : Function.Surjective φG) (hkG : φG.ker = frattini G)
    (hbG : ∀ x x' : G, ∀ h : ⁅x, x'⁆ ∈ frattini G,
      Multiplicative.toAdd (ψG ⟨_, h⟩) = y.β (Multiplicative.toAdd (φG x)) (Multiplicative.toAdd (φG x')))
    (hpG : ∀ x : G, ∀ h : x ^ p ∈ frattini G,
      Multiplicative.toAdd (ψG ⟨_, h⟩) = y.π (Multiplicative.toAdd (φG x)))
    (φH : H →* Multiplicative (Vsp p d)) (ψH : frattini H ≃* Multiplicative (Wsp p s))
    (hsH : Function.Surjective φH) (hkH : φH.ker = frattini H)
    (hbH : ∀ x x' : H, ∀ h : ⁅x, x'⁆ ∈ frattini H,
      Multiplicative.toAdd (ψH ⟨_, h⟩) = y.β (Multiplicative.toAdd (φH x)) (Multiplicative.toAdd (φH x')))
    (hpH : ∀ x : H, ∀ h : x ^ p ∈ frattini H,
      Multiplicative.toAdd (ψH ⟨_, h⟩) = y.π (Multiplicative.toAdd (φH x))) :
    Nonempty (G ≃* H) := by
  classical
  have kerG : ∀ a : G, a ∈ frattini G ↔ φG a = 1 := by
    intro a; rw [← hkG]; rfl
  have kerH : ∀ a : H, a ∈ frattini H ↔ φH a = 1 := by
    intro a; rw [← hkH]; rfl
  let F : Subgroup (G × H) :=
    MonoidHom.eqLocus (φG.comp (MonoidHom.fst G H)) (φH.comp (MonoidHom.snd G H))
  have memF : ∀ x : G × H, x ∈ F ↔ φG x.1 = φH x.2 := fun x => Iff.rfl
  let ι : frattini G →* G × H := MonoidHom.prod (frattini G).subtype
    ((frattini H).subtype.comp (ψH.symm.toMonoidHom.comp ψG.toMonoidHom))
  let N : Subgroup (G × H) := ι.range
  have pairN : ∀ (a : G) (b : H) (ha : a ∈ frattini G) (hb : b ∈ frattini H),
      ψG ⟨a, ha⟩ = ψH ⟨b, hb⟩ → (a, b) ∈ N := by
    intro a b ha hb h
    have h2 : ψH.symm (ψG ⟨a, ha⟩) = ⟨b, hb⟩ := by rw [h]; simp
    refine ⟨⟨a, ha⟩, ?_⟩
    simp [ι, h2]
  have commN : ∀ x x' : G × H, x ∈ F → x' ∈ F → ⁅x, x'⁆ ∈ N := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ hx hx'
    rw [memF] at hx hx'
    have e : ⁅((a, b) : G × H), (a', b')⁆ = (⁅a, a'⁆, ⁅b, b'⁆) := rfl
    have ha : ⁅a, a'⁆ ∈ frattini G := by
      rw [kerG, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
    have hb : ⁅b, b'⁆ ∈ frattini H := by
      rw [kerH, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
    rw [e]
    refine pairN _ _ ha hb ?_
    apply Multiplicative.toAdd.injective
    rw [hbG a a' ha, hbH b b' hb]
    simp only at hx hx'
    rw [hx, hx']
  have powN : ∀ x : G × H, x ∈ F → x ^ p ∈ N := by
    rintro ⟨a, b⟩ hx
    rw [memF] at hx
    have e : ((a, b) : G × H) ^ p = (a ^ p, b ^ p) := by ext <;> simp
    have ha : a ^ p ∈ frattini G := by rw [kerG, map_pow, vsp_pow_p]
    have hb : b ^ p ∈ frattini H := by rw [kerH, map_pow, vsp_pow_p]
    rw [e]
    refine pairN _ _ ha hb ?_
    apply Multiplicative.toAdd.injective
    rw [hpG a ha, hpH b hb]
    simp only at hx
    rw [hx]
  let N' : Subgroup F := N.subgroupOf F
  have commN' : ∀ x x' : F, ⁅x, x'⁆ ∈ N' := fun x x' => by
    rw [Subgroup.mem_subgroupOf]
    exact commN x.1 x'.1 x.2 x'.2
  have hNn : N'.Normal := ⟨fun n hn g => by
    convert N'.mul_mem (commN' g n) hn using 1
    simp [commutatorElement_def, mul_assoc]⟩
  have hcommQ : ∀ a b : F ⧸ N', a * b = b * a := by
    intro a b
    induction a using QuotientGroup.induction_on with | H x => ?_
    induction b using QuotientGroup.induction_on with | H x' => ?_
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    convert commN' x'⁻¹ x⁻¹ using 1
    simp [commutatorElement_def, mul_assoc]
  have hpowQ : ∀ a : F ⧸ N', a ^ p = 1 := by
    intro a
    induction a using QuotientGroup.induction_on with | H x => ?_
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact powN x.1 x.2
  have hmod : ∀ (a : F ⧸ N') (n : ℕ), a ^ (n % p) = a ^ n := by
    intro a n
    conv_rhs => rw [← Nat.mod_add_div n p, pow_add, pow_mul, hpowQ, one_pow, mul_one]
  let _ : CommGroup (F ⧸ N') := { (inferInstance : Group (F ⧸ N')) with mul_comm := hcommQ }
  have hNG : N' ≤ (φG.comp ((MonoidHom.fst G H).comp F.subtype)).ker := by
    rintro x hx
    rw [Subgroup.mem_subgroupOf] at hx
    obtain ⟨z, hz⟩ := hx
    rw [MonoidHom.mem_ker]
    show φG x.1.1 = 1
    rw [← hz]
    exact (kerG _).1 z.2
  have hNH : N' ≤ (φH.comp ((MonoidHom.snd G H).comp F.subtype)).ker := by
    rintro x hx
    rw [Subgroup.mem_subgroupOf] at hx
    obtain ⟨z, hz⟩ := hx
    rw [MonoidHom.mem_ker]
    show φH x.1.2 = 1
    rw [← hz]
    exact (kerH _).1 (ψH.symm (ψG z)).2
  let τG : F ⧸ N' →* Multiplicative (Vsp p d) := QuotientGroup.lift N' _ hNG
  let τH : F ⧸ N' →* Multiplicative (Vsp p d) := QuotientGroup.lift N' _ hNH
  have τGmk : ∀ x : F, τG (x : F ⧸ N') = φG x.1.1 := fun x => rfl
  have τHmk : ∀ x : F, τH (x : F ⧸ N') = φH x.1.2 := fun x => rfl
  choose g hg using fun i : Fin d => hsG (Multiplicative.ofAdd (Pi.single i 1))
  choose h hh using fun i : Fin d => hsH (Multiplicative.ofAdd (Pi.single i 1))
  let xF : Fin d → F := fun i => ⟨(g i, h i), by rw [memF]; simp [hg, hh]⟩
  let q : Fin d → F ⧸ N' := fun i => (xF i : F ⧸ N')
  let σ : Multiplicative (Vsp p d) →* F ⧸ N' :=
    { toFun := fun c => ∏ i, q i ^ (Multiplicative.toAdd c i).val
      map_one' := by simp
      map_mul' := by
        intro c c'
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_add, toAdd_mul, Pi.add_apply, ZMod.val_add, hmod] }
  have sum_single : ∀ c : Vsp p d, (∑ i, (c i).val • (Pi.single i (1 : ZMod p) : Vsp p d)) = c := by
    intro c
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have τGσ : ∀ c, τG (σ c) = c := by
    intro c
    apply Multiplicative.toAdd.injective
    simp only [σ, MonoidHom.coe_mk, OneHom.coe_mk, map_prod, map_pow, q, τGmk, xF, hg,
      toAdd_prod, toAdd_pow, toAdd_ofAdd]
    exact sum_single _
  have τHσ : ∀ c, τH (σ c) = c := by
    intro c
    apply Multiplicative.toAdd.injective
    simp only [σ, MonoidHom.coe_mk, OneHom.coe_mk, map_prod, map_pow, q, τHmk, xF, hh,
      toAdd_prod, toAdd_pow, toAdd_ofAdd]
    exact sum_single _
  let D : Subgroup F := σ.range.comap (QuotientGroup.mk' N')
  have memD : ∀ x : F, x ∈ D ↔ ∃ c, σ c = (x : F ⧸ N') := fun x => Iff.rfl
  let pG : D →* G := (MonoidHom.fst G H).comp (F.subtype.comp D.subtype)
  let pH : D →* H := (MonoidHom.snd G H).comp (F.subtype.comp D.subtype)
  have bG : Function.Bijective pG := by
    constructor
    · rw [injective_iff_map_eq_one]
      rintro ⟨⟨⟨a, b⟩, hxF⟩, hxD⟩ hx
      change a = 1 at hx
      subst hx
      obtain ⟨c, hc⟩ := (memD _).1 hxD
      have hc1 : c = 1 := by
        have := congrArg τG hc
        rw [τGσ, τGmk] at this
        simpa using this
      subst hc1
      rw [map_one, eq_comm, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hc
      obtain ⟨z, hz⟩ := hc
      have hz1 : z = 1 := Subtype.ext (congrArg Prod.fst hz)
      subst hz1
      have hb : b = 1 := by
        have := congrArg Prod.snd hz
        simp [ι] at this
        exact this.symm
      subst hb
      rfl
    · intro a
      obtain ⟨y0, hy0⟩ := QuotientGroup.mk_surjective (σ (φG a))
      have e1 : φG y0.1.1 = φG a := by rw [← τGmk, hy0, τGσ]
      have hz : y0.1.1⁻¹ * a ∈ frattini G := by
        rw [kerG, map_mul, map_inv, e1, inv_mul_cancel]
      have hn : ι ⟨_, hz⟩ ∈ F := by
        rw [memF]
        simp only [ι, MonoidHom.prod_apply, Subgroup.subtype_apply, MonoidHom.comp_apply,
          MulEquiv.coe_toMonoidHom]
        rw [(kerG _).1 hz, (kerH _).1 (ψH.symm (ψG ⟨_, hz⟩)).2]
      let n : F := ⟨ι ⟨_, hz⟩, hn⟩
      have hnN : n ∈ N' := by rw [Subgroup.mem_subgroupOf]; exact ⟨_, rfl⟩
      refine ⟨⟨y0 * n, ?_⟩, ?_⟩
      · rw [memD]
        refine ⟨φG a, ?_⟩
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).2 hnN, mul_one, hy0]
      · show y0.1.1 * (y0.1.1⁻¹ * a) = a
        group
  have bH : Function.Bijective pH := by
    constructor
    · rw [injective_iff_map_eq_one]
      rintro ⟨⟨⟨a, b⟩, hxF⟩, hxD⟩ hx
      change b = 1 at hx
      subst hx
      obtain ⟨c, hc⟩ := (memD _).1 hxD
      have hc1 : c = 1 := by
        have := congrArg τH hc
        rw [τHσ, τHmk] at this
        simpa using this
      subst hc1
      rw [map_one, eq_comm, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hc
      obtain ⟨z, hz⟩ := hc
      have h2 : ψH.symm (ψG z) = 1 := Subtype.ext (by
        have := congrArg Prod.snd hz
        simpa [ι] using this)
      have hz1 : z = 1 := by
        have : ψG z = 1 := by simpa using congrArg ψH h2
        simpa using this
      subst hz1
      have ha : a = 1 := by
        have := congrArg Prod.fst hz
        simp [ι] at this
        exact this.symm
      subst ha
      rfl
    · intro b
      obtain ⟨y0, hy0⟩ := QuotientGroup.mk_surjective (σ (φH b))
      have e1 : φH y0.1.2 = φH b := by rw [← τHmk, hy0, τHσ]
      have hz : y0.1.2⁻¹ * b ∈ frattini H := by
        rw [kerH, map_mul, map_inv, e1, inv_mul_cancel]
      let z : frattini G := ψG.symm (ψH ⟨_, hz⟩)
      have hzz : ψH.symm (ψG z) = ⟨_, hz⟩ := by simp [z]
      have hn : ι z ∈ F := by
        rw [memF]
        simp only [ι, MonoidHom.prod_apply, Subgroup.subtype_apply, MonoidHom.comp_apply,
          MulEquiv.coe_toMonoidHom]
        rw [(kerG _).1 z.2, (kerH _).1 (ψH.symm (ψG z)).2]
      let n : F := ⟨ι z, hn⟩
      have hnN : n ∈ N' := by rw [Subgroup.mem_subgroupOf]; exact ⟨_, rfl⟩
      refine ⟨⟨y0 * n, ?_⟩, ?_⟩
      · rw [memD]
        refine ⟨φH b, ?_⟩
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).2 hnN, mul_one, hy0]
      · show y0.1.2 * (ψH.symm (ψG z)).1 = b
        rw [hzz]
        show y0.1.2 * (y0.1.2⁻¹ * b) = b
        group
  exact ⟨(MulEquiv.ofBijective pG bG).symm.trans (MulEquiv.ofBijective pH bH)⟩

/-- SX-L1. -/
theorem nonempty_mulEquiv_of_presents {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    {d s : ℕ} (hG : IsRoot p G) (hH : IsRoot p H) {y : Param p d s}
    (hyG : Presents p G y) (hyH : Presents p H y) : Nonempty (G ≃* H) := by
  obtain ⟨φG, ψG, h1, h2, h3, h4⟩ := hyG
  obtain ⟨φH, ψH, k1, k2, k3, k4⟩ := hyH
  exact lift_core φG ψG h1 h2 h3 h4 φH ψH k1 k2 k3 k4

/-- SX-L2 (Prop 2.4, class ↦ orbit injective). Proof: `presents_act` (SX-R4) + SX-L1. -/
theorem nonempty_mulEquiv_of_sameOrbit {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    {d s : ℕ} (hG : IsRoot p G) (hH : IsRoot p H) {y y' : Param p d s}
    (hyG : Presents p G y) (hyH : Presents p H y') (h : SameOrbit y y') : Nonempty (G ≃* H) := by
  obtain ⟨g, rfl⟩ := h
  exact nonempty_mulEquiv_of_presents hG hH (presents_act hyG g) hyH

end SuXia
