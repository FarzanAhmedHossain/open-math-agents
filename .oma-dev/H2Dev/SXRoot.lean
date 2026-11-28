import H2Dev.SXDefs
import H2Dev.SXClass2
import H2Dev.Frame

/-!
# SXRoot: roots have parameters (Su–Xia §2.3, first half of Lemma 2.3 / Prop 2.4)

Package `P-root`. Blueprint §3 (nodes SX-R1 … SX-R5).
-/

namespace SuXia
open scoped commutatorElement

variable {p : ℕ} [hp : Fact p.Prime]

section Aux

lemma pi_nsmul_p {n : ℕ} (v : Fin n → ZMod p) : p • v = 0 := by
  funext i
  simp [nsmul_eq_mul]

lemma two_choose_nsmul {n : ℕ} (x : Fin n → ZMod p) :
    p.choose 2 • (-x) = ((p.choose 2 : ℕ) : ZMod p) • x := by
  rw [Nat.cast_smul_eq_nsmul, smul_neg, neg_eq_iff_add_eq_zero, ← add_nsmul]
  have h2 : p.choose 2 + p.choose 2 = (p - 1) * p := by
    rw [Nat.choose_two_right, ← two_mul, Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd,
      mul_comm]
  rw [h2, mul_nsmul', pi_nsmul_p, nsmul_zero]

variable {G : Type*} [Group G] {d s : ℕ}

lemma comm_mem_of_ker (φ : G →* Multiplicative (Vsp p d)) (hk : φ.ker = frattini G) (a b : G) :
    ⁅a, b⁆ ∈ frattini G := by
  rw [← hk, MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact mul_comm _ _

lemma pow_mem_of_ker (φ : G →* Multiplicative (Vsp p d)) (hk : φ.ker = frattini G) (a : G) :
    a ^ p ∈ frattini G := by
  rw [← hk, MonoidHom.mem_ker, map_pow]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  exact pi_nsmul_p _

lemma psi_congr (ψ : frattini G ≃* Multiplicative (Wsp p s)) {a b : G} (h : a = b)
    (ha : a ∈ frattini G) (hb : b ∈ frattini G) :
    Multiplicative.toAdd (ψ ⟨a, ha⟩) = Multiplicative.toAdd (ψ ⟨b, hb⟩) := by
  subst h; rfl

/-- Extension of `toAdd ∘ ψ` by zero. -/
noncomputable def Tf (ψ : frattini G ≃* Multiplicative (Wsp p s)) (z : G) : Wsp p s :=
  open Classical in if h : z ∈ frattini G then Multiplicative.toAdd (ψ ⟨z, h⟩) else 0

lemma Tf_eq (ψ : frattini G ≃* Multiplicative (Wsp p s)) {z : G} (h : z ∈ frattini G) :
    Multiplicative.toAdd (ψ ⟨z, h⟩) = Tf ψ z := by
  unfold Tf; rw [dif_pos h]

lemma Tf_mul (ψ : frattini G ≃* Multiplicative (Wsp p s)) {z z' : G} (h : z ∈ frattini G)
    (h' : z' ∈ frattini G) : Tf ψ (z * z') = Tf ψ z + Tf ψ z' := by
  rw [← Tf_eq ψ h, ← Tf_eq ψ h', ← Tf_eq ψ (mul_mem h h')]
  rw [show (⟨z * z', mul_mem h h'⟩ : frattini G) = ⟨z, h⟩ * ⟨z', h'⟩ from rfl, map_mul, toAdd_mul]

lemma Tf_one (ψ : frattini G ≃* Multiplicative (Wsp p s)) : Tf ψ 1 = 0 := by
  rw [← Tf_eq ψ (one_mem _), show (⟨1, one_mem _⟩ : frattini G) = 1 from rfl, map_one, toAdd_one]

lemma Tf_pow (ψ : frattini G ≃* Multiplicative (Wsp p s)) {z : G} (h : z ∈ frattini G) (n : ℕ) :
    Tf ψ (z ^ n) = n • Tf ψ z := by
  induction n with
  | zero => simp [Tf_one]
  | succ n ih => rw [pow_succ, Tf_mul ψ (pow_mem h n) h, ih, succ_nsmul]

lemma smul_of_add {f : Vsp p d → Wsp p s} (hf : ∀ a b, f (a + b) = f a + f b) (c : ZMod p)
    (a : Vsp p d) : f (c • a) = c • f a :=
  ZMod.map_smul (AddMonoidHom.mk' f hf) c a

section Core

variable (hG : IsRoot p G) (φ : G →* Multiplicative (Vsp p d)) (hsurj : Function.Surjective φ)
  (hk : φ.ker = frattini G) (ψ : frattini G ≃* Multiplicative (Wsp p s))

include hG hk in
lemma eq_mul_central {a b : G} (h : φ a = φ b) : ∃ z ∈ Subgroup.center G, b = a * z ∧
    z ∈ frattini G := by
  refine ⟨a⁻¹ * b, hG.2.1 ?_, by group, ?_⟩ <;>
  · rw [← hk, MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]

include hG hk in
lemma comm_congr {a a' b b' : G} (ha : φ a = φ a') (hb : φ b = φ b') : ⁅a, b⁆ = ⁅a', b'⁆ := by
  have hc : ∀ x y : G, ⁅x, y⁆ ∈ Subgroup.center G := fun x y => hG.2.1 (comm_mem_of_ker φ hk x y)
  obtain ⟨z, hz, rfl, -⟩ := eq_mul_central hG φ hk ha
  obtain ⟨w, hw, rfl, -⟩ := eq_mul_central hG φ hk hb
  rw [commutatorElement_mul_left_of_central hc, commutatorElement_mul_right_of_central hc,
    commutatorElement_mul_right_of_central hc]
  have h1 : ⁅a, w⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
    (Subgroup.mem_center_iff.mp hw a)
  have h2 : ⁅z, b⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
    (Subgroup.mem_center_iff.mp hz b).symm
  have h3 : ⁅z, w⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
    (Subgroup.mem_center_iff.mp hz w).symm
  rw [h1, h2, h3]; group

include hG hk in
lemma pow_congr {a a' : G} (ha : φ a = φ a') : a ^ p = a' ^ p := by
  obtain ⟨z, hz, rfl, hzf⟩ := eq_mul_central hG φ hk ha
  have hcomm : Commute a z := (Subgroup.mem_center_iff.mp hz a)
  rw [hcomm.mul_pow, hG.2.2 z hzf, mul_one]

/-- Section of `φ`. -/
noncomputable def iota (v : Vsp p d) : G := Function.surjInv hsurj (Multiplicative.ofAdd v)

lemma phi_iota (v : Vsp p d) : φ (iota φ hsurj v) = Multiplicative.ofAdd v :=
  Function.surjInv_eq hsurj _

include hG hk in
lemma beta_add_left (v v' w : Vsp p d) :
    Tf ψ ⁅iota φ hsurj (v + v'), iota φ hsurj w⁆ =
      Tf ψ ⁅iota φ hsurj v, iota φ hsurj w⁆ + Tf ψ ⁅iota φ hsurj v', iota φ hsurj w⁆ := by
  have hc : ∀ x y : G, ⁅x, y⁆ ∈ Subgroup.center G := fun x y => hG.2.1 (comm_mem_of_ker φ hk x y)
  rw [comm_congr hG φ hk (a' := iota φ hsurj v * iota φ hsurj v') (b' := iota φ hsurj w)
    (by rw [map_mul, phi_iota, phi_iota, phi_iota]; rfl) rfl,
    commutatorElement_mul_left_of_central hc, Tf_mul ψ (comm_mem_of_ker φ hk _ _)
    (comm_mem_of_ker φ hk _ _)]

include hG hk in
lemma beta_add_right (v w w' : Vsp p d) :
    Tf ψ ⁅iota φ hsurj v, iota φ hsurj (w + w')⁆ =
      Tf ψ ⁅iota φ hsurj v, iota φ hsurj w⁆ + Tf ψ ⁅iota φ hsurj v, iota φ hsurj w'⁆ := by
  have hc : ∀ x y : G, ⁅x, y⁆ ∈ Subgroup.center G := fun x y => hG.2.1 (comm_mem_of_ker φ hk x y)
  rw [comm_congr hG φ hk (a' := iota φ hsurj v) (b' := iota φ hsurj w * iota φ hsurj w')
    rfl (by rw [map_mul, phi_iota, phi_iota, phi_iota]; rfl),
    commutatorElement_mul_right_of_central hc, Tf_mul ψ (comm_mem_of_ker φ hk _ _)
    (comm_mem_of_ker φ hk _ _)]

/-- The commutator form. -/
noncomputable def mkBeta : Vsp p d →ₗ[ZMod p] Vsp p d →ₗ[ZMod p] Wsp p s :=
  LinearMap.mk₂ (ZMod p) (fun v w => Tf ψ ⁅iota φ hsurj v, iota φ hsurj w⁆)
    (beta_add_left hG φ hsurj hk ψ)
    (fun c v w => smul_of_add (f := fun v => Tf ψ ⁅iota φ hsurj v, iota φ hsurj w⁆)
      (fun a b => beta_add_left hG φ hsurj hk ψ a b w) c v)
    (beta_add_right hG φ hsurj hk ψ)
    (fun c v w => smul_of_add (f := fun w => Tf ψ ⁅iota φ hsurj v, iota φ hsurj w⁆)
      (fun a b => beta_add_right hG φ hsurj hk ψ v a b) c w)

lemma mkBeta_apply (v w : Vsp p d) :
    mkBeta hG φ hsurj hk ψ v w = Tf ψ ⁅iota φ hsurj v, iota φ hsurj w⁆ := rfl

lemma mkBeta_alt (v : Vsp p d) : mkBeta hG φ hsurj hk ψ v v = 0 := by
  rw [mkBeta_apply, commutatorElement_self, Tf_one]

lemma mkBeta_swap (v w : Vsp p d) :
    mkBeta hG φ hsurj hk ψ w v = - mkBeta hG φ hsurj hk ψ v w := by
  have h := mkBeta_alt hG φ hsurj hk ψ (v + w)
  simp only [map_add, LinearMap.add_apply, mkBeta_alt, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

include hG hk in
lemma pi_polar (v w : Vsp p d) :
    Tf ψ (iota φ hsurj (v + w) ^ p) = Tf ψ (iota φ hsurj v ^ p) + Tf ψ (iota φ hsurj w ^ p) +
      ((p.choose 2 : ℕ) : ZMod p) • mkBeta hG φ hsurj hk ψ v w := by
  have hc : ∀ x y : G, ⁅x, y⁆ ∈ Subgroup.center G := fun x y => hG.2.1 (comm_mem_of_ker φ hk x y)
  rw [pow_congr hG φ hk (a' := iota φ hsurj v * iota φ hsurj w)
    (by rw [map_mul, phi_iota, phi_iota, phi_iota]; rfl), mul_pow_of_central hc,
    Tf_mul ψ (mul_mem (pow_mem_of_ker φ hk _) (pow_mem_of_ker φ hk _))
      (pow_mem (comm_mem_of_ker φ hk _ _) _),
    Tf_mul ψ (pow_mem_of_ker φ hk _) (pow_mem_of_ker φ hk _),
    Tf_pow ψ (comm_mem_of_ker φ hk _ _), ← two_choose_nsmul, ← mkBeta_swap]
  rfl

/-- The parameter built from the data `(φ, ψ)`. -/
noncomputable def mkParam : Param p d s where
  β := mkBeta hG φ hsurj hk ψ
  alt := mkBeta_alt hG φ hsurj hk ψ
  π v := Tf ψ (iota φ hsurj v ^ p)
  polar := pi_polar hG φ hsurj hk ψ

lemma presents_mkParam : Presents p G (mkParam hG φ hsurj hk ψ) := by
  refine ⟨φ, ψ, hsurj, hk, ?_, ?_⟩
  · intro x x' h
    show _ = Tf ψ _
    rw [Tf_eq ψ h]
    congr 1
    apply comm_congr hG φ hk <;> rw [phi_iota] <;> rfl
  · intro x h
    show _ = Tf ψ _
    rw [Tf_eq ψ h]
    congr 1
    apply pow_congr hG φ hk
    rw [phi_iota]; rfl

end Core

end Aux

/-- SX-R1 (§2.3; Lemma 2.1 direction "⇐" content): every root with `|G/Φ| = p^d`,
`|Φ| = p^s` has a parameter `y_G ∈ P_{p,d,s}`. -/
theorem exists_presents {G : Type*} [Group G] [Finite G] {d s : ℕ} (hG : IsRoot p G)
    (hd : Nat.card (G ⧸ frattini G) = p ^ d) (hs : Nat.card (frattini G) = p ^ s) :
    ∃ y : Param p d s, Presents p G y := by
  have hp2 : 2 ≤ p := hp.out.two_le
  -- V
  have hVc : Nat.card (OMA.SimsLite.VQ p G) = p ^ d := by
    rw [← hd]; exact (Nat.card_congr (OMA.SimsLite.vEquiv hG.1).toEquiv).symm
  have hVr : Module.finrank (ZMod p) (Additive (OMA.SimsLite.VQ p G)) = d := by
    have h := OMA.SimsLite.card_eq_pow_finrank_elemQ (p := p) (H := G) (OMA.SimsLite.pPhi p G)
    rw [hVc] at h
    exact (Nat.pow_right_injective hp2 h).symm
  have : Finite (OMA.SimsLite.VQ p G) :=
    Finite.of_surjective _ (OMA.SimsLite.piV_surjective (p := p) (G := G))
  have : Finite (Additive (OMA.SimsLite.VQ p G)) := inferInstance
  have : Module.Finite (ZMod p) (Additive (OMA.SimsLite.VQ p G)) := Module.Finite.of_finite
  let eV : Additive (OMA.SimsLite.VQ p G) ≃ₗ[ZMod p] Vsp p d :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hVr, Module.finrank_fin_fun])
  let φ : G →* Multiplicative (Vsp p d) :=
    { toFun := fun x => Multiplicative.ofAdd (eV (Additive.ofMul (OMA.SimsLite.piV p G x)))
      map_one' := by simp
      map_mul' := fun x y => by simp [ofMul_mul] }
  have hsurj : Function.Surjective φ := by
    intro v
    obtain ⟨x, hx⟩ := OMA.SimsLite.piV_surjective (p := p) (G := G)
      (Additive.toMul (eV.symm (Multiplicative.toAdd v)))
    refine ⟨x, ?_⟩
    show Multiplicative.ofAdd (eV (Additive.ofMul _)) = v
    rw [hx]; simp
  have hk : φ.ker = frattini G := by
    rw [← OMA.SimsLite.ker_piV_eq_frattini hG.1]
    ext x
    simp only [MonoidHom.mem_ker]
    show Multiplicative.ofAdd (eV (Additive.ofMul _)) = 1 ↔ _
    constructor
    · intro h
      have h' : eV (Additive.ofMul (OMA.SimsLite.piV p G x)) = 0 := by
        rw [← toAdd_ofAdd (eV _), h]; rfl
      rw [LinearEquiv.map_eq_zero_iff] at h'
      exact h'
    · intro h
      rw [h]; simp
  -- W
  have hc1 : commutator (frattini G) ≤ ⊥ := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact Subtype.ext (Subgroup.mem_center_iff.mp (hG.2.1 b.2) a)
  have hc2 : ∀ g : frattini G, g ^ p ∈ (⊥ : Subgroup (frattini G)) := fun g =>
    (Subgroup.mem_bot).mpr (Subtype.ext (hG.2.2 _ g.2))
  let eps := OMA.SimsLite.elemPi p (frattini G) ⊥
  have hinj : Function.Injective eps := by
    rw [← MonoidHom.ker_eq_bot_iff]; exact OMA.SimsLite.ker_elemPi hc1 hc2
  let epsE := MulEquiv.ofBijective eps ⟨hinj, OMA.SimsLite.elemPi_surjective _⟩
  have hEc : Nat.card (OMA.SimsLite.ElemQ p (frattini G) ⊥) = p ^ s := by
    rw [OMA.SimsLite.card_elemQ hc1 hc2, Subgroup.index_bot, hs]
  have hWr : Module.finrank (ZMod p) (Additive (OMA.SimsLite.ElemQ p (frattini G) ⊥)) = s := by
    have h := OMA.SimsLite.card_eq_pow_finrank_elemQ (p := p) (H := frattini G) ⊥
    rw [hEc] at h
    exact (Nat.pow_right_injective hp2 h).symm
  have : Finite (OMA.SimsLite.ElemQ p (frattini G) ⊥) :=
    Finite.of_surjective _ (OMA.SimsLite.elemPi_surjective (p := p) (⊥ : Subgroup (frattini G)))
  have : Finite (Additive (OMA.SimsLite.ElemQ p (frattini G) ⊥)) := inferInstance
  have : Module.Finite (ZMod p) (Additive (OMA.SimsLite.ElemQ p (frattini G) ⊥)) :=
    Module.Finite.of_finite
  let eW : Additive (OMA.SimsLite.ElemQ p (frattini G) ⊥) ≃ₗ[ZMod p] Wsp p s :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hWr, Module.finrank_fin_fun])
  let ψ : frattini G ≃* Multiplicative (Wsp p s) :=
    { toFun := fun z => Multiplicative.ofAdd (eW (Additive.ofMul (epsE z)))
      invFun := fun w => epsE.symm (Additive.toMul (eW.symm (Multiplicative.toAdd w)))
      left_inv := fun z => by simp
      right_inv := fun w => by simp
      map_mul' := fun z z' => by
        show Multiplicative.ofAdd (eW (Additive.ofMul (epsE z) + Additive.ofMul (epsE z'))) = _
        rw [map_add]; rfl }
  exact ⟨_, presents_mkParam hG φ hsurj hk ψ⟩

/-- SX-R2 (§2.3, `y_G ∈ P*`): `Φ(G) = G^p[G,G]` is spanned by `π(V) ∪ β(V,V)`. -/
theorem adm_of_presents {G : Type*} [Group G] [Finite G] {d s : ℕ} (hG : IsRoot p G)
    {y : Param p d s} (hy : Presents p G y) : Adm y := by
  obtain ⟨φ, ψ, hsurj, hk, hβ, hπ⟩ := hy
  set N := Submodule.span (ZMod p) (Set.range (fun vw : Vsp p d × Vsp p d => y.β vw.1 vw.2) ∪
    Set.range y.π) with hN
  let K : Subgroup G :=
    { carrier := {g | ∃ h : g ∈ frattini G, Multiplicative.toAdd (ψ ⟨g, h⟩) ∈ N}
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨mul_mem ha hb, ?_⟩
        rw [show (⟨a * b, mul_mem ha hb⟩ : frattini G) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, map_mul,
          toAdd_mul]
        exact N.add_mem ha' hb'
      one_mem' := ⟨one_mem _, by
        rw [show (⟨1, one_mem _⟩ : frattini G) = 1 from rfl, map_one, toAdd_one]
        exact N.zero_mem⟩
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        refine ⟨inv_mem ha, ?_⟩
        rw [show (⟨a⁻¹, inv_mem ha⟩ : frattini G) = (⟨a, ha⟩)⁻¹ from rfl, map_inv, toAdd_inv]
        exact N.neg_mem ha' }
  have hle : OMA.SimsLite.pPhi p G ≤ K := by
    apply sup_le
    · rw [Subgroup.closure_le]
      rintro _ ⟨g, rfl⟩
      have h := pow_mem_of_ker φ hk g
      refine ⟨h, ?_⟩
      rw [hπ g h]
      exact Submodule.subset_span (Or.inr ⟨_, rfl⟩)
    · rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      have h := comm_mem_of_ker φ hk a b
      refine ⟨h, ?_⟩
      rw [hβ a b h]
      exact Submodule.subset_span (Or.inl ⟨(_, _), rfl⟩)
  rw [Adm, ← hN, eq_top_iff]
  intro w _
  obtain ⟨z, hz⟩ := ψ.surjective (Multiplicative.ofAdd w)
  have hzK : (z : G) ∈ K := hle ((OMA.SimsLite.frattini_eq_pPhi hG.1) ▸ z.2)
  obtain ⟨h, hmem⟩ := hzK
  rw [show (⟨(z : G), h⟩ : frattini G) = z from rfl, hz] at hmem
  exact hmem

/-- SX-R3: parameters transport along isomorphisms. -/
theorem presents_of_mulEquiv {G H : Type*} [Group G] [Group H] {d s : ℕ}
    {y : Param p d s} (hy : Presents p G y) (e : G ≃* H) : Presents p H y := by
  obtain ⟨φ, ψ, hsurj, hk, hβ, hπ⟩ := hy
  have m1 : ∀ x : G, x ∈ frattini G → e x ∈ frattini H := fun x hx =>
    frattini_le_comap_frattini_of_surjective (φ := e.toMonoidHom) e.surjective hx
  have m2 : ∀ x : H, x ∈ frattini H → e.symm x ∈ frattini G := fun x hx =>
    frattini_le_comap_frattini_of_surjective (φ := e.symm.toMonoidHom) e.symm.surjective hx
  let eΦ : frattini H ≃* frattini G :=
    { toFun := fun z => ⟨e.symm z, m2 z z.2⟩
      invFun := fun z => ⟨e z, m1 z z.2⟩
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      map_mul' := fun z z' => Subtype.ext (map_mul e.symm _ _) }
  refine ⟨φ.comp e.symm.toMonoidHom, eΦ.trans ψ, hsurj.comp e.symm.surjective, ?_, ?_, ?_⟩
  · ext x
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, hk]
    exact ⟨fun h => by simpa using m1 _ h, m2 x⟩
  · intro x x' h
    have h' : ⁅e.symm x, e.symm x'⁆ ∈ frattini G := by
      rw [← map_commutatorElement]; exact m2 _ h
    show Multiplicative.toAdd (ψ ⟨e.symm ⁅x, x'⁆, m2 _ h⟩) =
      y.β (Multiplicative.toAdd (φ (e.symm x))) (Multiplicative.toAdd (φ (e.symm x')))
    rw [← hβ _ _ h']
    exact psi_congr ψ (map_commutatorElement e.symm x x') _ _
  · intro x h
    have h' : (e.symm x) ^ p ∈ frattini G := by rw [← map_pow]; exact m2 _ h
    show Multiplicative.toAdd (ψ ⟨e.symm (x ^ p), m2 _ h⟩) = y.π (Multiplicative.toAdd (φ (e.symm x)))
    rw [← hπ _ h']
    exact psi_congr ψ (map_pow e.symm x p) _ _

/-- SX-R4 (§2.3: change of bases acts by `Γ`). -/
theorem presents_act {G : Type*} [Group G] {d s : ℕ} {y : Param p d s}
    (hy : Presents p G y) (g : Gam p d s) : Presents p G (act g y) := by
  obtain ⟨φ, ψ, hsurj, hk, hβ, hπ⟩ := hy
  let P : Multiplicative (Vsp p d) ≃* Multiplicative (Vsp p d) :=
    AddEquiv.toMultiplicative g.1.toAddEquiv
  let Q : Multiplicative (Wsp p s) ≃* Multiplicative (Wsp p s) :=
    AddEquiv.toMultiplicative g.2.toAddEquiv
  refine ⟨P.toMonoidHom.comp φ, ψ.trans Q, P.surjective.comp hsurj, ?_, ?_, ?_⟩
  · ext x
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.map_eq_one_iff, ← MonoidHom.mem_ker, hk]
  · intro x x' h
    show g.2 (Multiplicative.toAdd (ψ _)) = g.2 (y.β (g.1.symm (g.1 _)) (g.1.symm (g.1 _)))
    rw [hβ x x' h]
    simp
  · intro x h
    show g.2 (Multiplicative.toAdd (ψ _)) = g.2 (y.π (g.1.symm (g.1 _)))
    rw [hπ x h]
    simp

/-- Transfer between two presentations of the same group (used by SX-R5 and SX-A1). -/
theorem exists_gam_of_data {G : Type*} [Group G] {d s : ℕ} {y y' : Param p d s}
    (φ φ' : G →* Multiplicative (Vsp p d)) (ψ ψ' : frattini G ≃* Multiplicative (Wsp p s))
    (hsurj : Function.Surjective φ) (hsurj' : Function.Surjective φ')
    (hk : φ.ker = frattini G) (hk' : φ'.ker = frattini G)
    (hβ : ∀ x x' : G, ∀ h : ⁅x, x'⁆ ∈ frattini G,
        Multiplicative.toAdd (ψ ⟨_, h⟩) = y.β (Multiplicative.toAdd (φ x)) (Multiplicative.toAdd (φ x')))
    (hπ : ∀ x : G, ∀ h : x ^ p ∈ frattini G,
        Multiplicative.toAdd (ψ ⟨_, h⟩) = y.π (Multiplicative.toAdd (φ x)))
    (hβ' : ∀ x x' : G, ∀ h : ⁅x, x'⁆ ∈ frattini G,
        Multiplicative.toAdd (ψ' ⟨_, h⟩) = y'.β (Multiplicative.toAdd (φ' x)) (Multiplicative.toAdd (φ' x')))
    (hπ' : ∀ x : G, ∀ h : x ^ p ∈ frattini G,
        Multiplicative.toAdd (ψ' ⟨_, h⟩) = y'.π (Multiplicative.toAdd (φ' x))) :
    ∃ g : Gam p d s, act g y = y' ∧
      (∀ x, g.1 (Multiplicative.toAdd (φ x)) = Multiplicative.toAdd (φ' x)) ∧
      (∀ z, g.2 (Multiplicative.toAdd (ψ z)) = Multiplicative.toAdd (ψ' z)) := by
  let e : Multiplicative (Vsp p d) ≃* Multiplicative (Vsp p d) :=
    ((QuotientGroup.quotientKerEquivOfSurjective φ hsurj).symm.trans
      (QuotientGroup.quotientMulEquivOfEq (hk.trans hk'.symm))).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ' hsurj')
  have he : ∀ x, e (φ x) = φ' x := by
    intro x
    simp only [e, MulEquiv.trans_apply]
    have h0 : (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).symm (φ x) =
        (x : G ⧸ φ.ker) := (MulEquiv.symm_apply_eq _).mpr rfl
    rw [h0]
    rfl
  let eA : Vsp p d ≃+ Vsp p d := MulEquiv.toAdditive e
  let P : Vsp p d ≃ₗ[ZMod p] Vsp p d := eA.toLinearEquiv (fun c v => ZMod.map_smul eA c v)
  let fA : Wsp p s ≃+ Wsp p s := MulEquiv.toAdditive (ψ.symm.trans ψ')
  let Q : Wsp p s ≃ₗ[ZMod p] Wsp p s := fA.toLinearEquiv (fun c v => ZMod.map_smul fA c v)
  have hP : ∀ x, P (Multiplicative.toAdd (φ x)) = Multiplicative.toAdd (φ' x) := by
    intro x
    show Multiplicative.toAdd (e (Multiplicative.ofAdd (Multiplicative.toAdd (φ x)))) = _
    rw [ofAdd_toAdd, he]
  have hQ : ∀ z, Q (Multiplicative.toAdd (ψ z)) = Multiplicative.toAdd (ψ' z) := by
    intro z
    show Multiplicative.toAdd (ψ' (ψ.symm (Multiplicative.ofAdd (Multiplicative.toAdd (ψ z))))) = _
    rw [ofAdd_toAdd, MulEquiv.symm_apply_apply]
  have hPs : ∀ x, P.symm (Multiplicative.toAdd (φ' x)) = Multiplicative.toAdd (φ x) := by
    intro x; rw [← hP, LinearEquiv.symm_apply_apply]
  refine ⟨(P, Q), ?_, hP, hQ⟩
  have hc : ∀ a b : G, ⁅a, b⁆ ∈ frattini G := comm_mem_of_ker φ hk
  have hpw : ∀ a : G, a ^ p ∈ frattini G := pow_mem_of_ker φ hk
  apply Param.ext
  · apply LinearMap.ext; intro v; apply LinearMap.ext; intro w
    obtain ⟨x, hx⟩ := hsurj' (Multiplicative.ofAdd v)
    obtain ⟨x', hx'⟩ := hsurj' (Multiplicative.ofAdd w)
    have hv : v = Multiplicative.toAdd (φ' x) := by rw [hx]; rfl
    have hw : w = Multiplicative.toAdd (φ' x') := by rw [hx']; rfl
    subst hv hw
    show Q (y.β (P.symm _) (P.symm _)) = _
    rw [hPs, hPs, ← hβ x x' (hc x x'), hQ, hβ']
  · funext v
    obtain ⟨x, hx⟩ := hsurj' (Multiplicative.ofAdd v)
    have hv : v = Multiplicative.toAdd (φ' x) := by rw [hx]; rfl
    subst hv
    show Q (y.π (P.symm _)) = _
    rw [hPs, ← hπ x (hpw x), hQ, hπ']

/-- SX-R5 (§2.3: `y_G` is well defined up to `Γ`; "isomorphic ⇒ same orbit"). -/
theorem sameOrbit_of_presents {G : Type*} [Group G] [Finite G] {d s : ℕ} (_hG : IsRoot p G)
    {y y' : Param p d s} (hy : Presents p G y) (hy' : Presents p G y') : SameOrbit y y' := by
  obtain ⟨φ, ψ, hsurj, hk, hβ, hπ⟩ := hy
  obtain ⟨φ', ψ', hsurj', hk', hβ', hπ'⟩ := hy'
  obtain ⟨g, hg, -⟩ := exists_gam_of_data φ φ' ψ ψ' hsurj hsurj' hk hk' hβ hπ hβ' hπ'
  exact ⟨g, hg⟩

end SuXia
