import H2Dev.Mult3
import H2Dev.CNT3Final
import H2Dev.Lift
import H2Dev.CNT3B

/-! # MULT3 transport: the saving of Remark 6.4 / Proposition 13.2 and the multiplicity of
Proposition 13.1 on Sims-code coefficient arrays

Li-Qiao, Remark 6.4 (p.43), Section 13.2 ((149)-(150)), Propositions 13.1 and 13.2 (pp.79-81),
the division step of Corollary 14.1 (pp.81-82), at class `3`, for any prime `p` (target `p = 2`).

## The K-strata of the commutator arrays

For recorded data `D` with three layers, `r1 = fibRk D (lfI0 h2)`, `r2 = fibRk D (lfI1 h2)`,
`s = D.2.1.val`, and a subspace `K ≤ F_p^r1`, `m3tRealizedCBK hp T D h2 B K` is the set of realised
commutator arrays `C` (`realizedCB`) whose leading matrix tuple mod `p` (`cbtTup p (lfPhi1 D h2 C).1`,
the matrix tuple of `β_G` in the bases of `V`, `W` given by the Sims generators) satisfies the
core-centraliser equations `Σ_t β_v(j, t) w_t = 0` for all `w ∈ K`, all core rows `j < s` and all
`v < r2` (`m3tKC`): `K` is (the coordinate image of) a subspace of the core centraliser (149).

## Main results (all proved)

* `m3t_realizedCBK_ncard_le` (Remark 6.4 + Proposition 13.2, the saving): if `K` meets the core
  coordinate space trivially (`K ∩ U = 0`, (150)), then
  `#(m3tRealizedCBK hp T D h2 B K) · p ^ (s · dim K · r2) ≤ RHS of lf_realizedCB_ncard_le`,
  i.e. the term-A count of `Lift.lf_realizedCB_ncard_le` with the factor `p ^ (- s k r2)`.
  Proof: the leading pairs are fibred over their values on all core pairs `j < k`, `j < s`
  (`lf_ncard_lead_le` with the core pairs prescribed, which keeps the outside-outside breadth
  saving), and the core-pair value tuples are counted by `m3t_img_count`: on `k` pivot outside
  columns (`exists_out_pivots`) the residues mod `p` of the core-outside entries are forced by the
  other entries (`m3t_kc_mod`), a loss of `p ^ r2` per pivot entry, `s k` pivot entries.
* `SimsGen.m3t_kc` (group level): every code of a `p`-group (with `d.s = simsRank G`) has its array
  in the stratum of `K = ` the coordinates (in the basis `bV` of `V` given by the weight-1 Sims
  generators) of the core centraliser `coreCent lamLin (coreImg u)` of its core, and
  `dim K = dim coreCent`, `K ∩ U = 0`.
* `m3t_strat_ncard_le`: for fixed `D`, `k`, the set `m3tE hp T D h2 k` of all realised pairs
  `(B, C)` whose `C` lies in some stratum `K` with `dim K = k`, `K ∩ U = 0`, satisfies
  `#E · p ^ (s k r2) ≤ p ^ PW(D) · (2 ^ r1 · p ^ (k (r1 - k))) · RHS of lf_realizedCB_ncard_le`
  (Theorem 3.1 for the power words, Lemma 2.7 (i) `ncard_grass_le_pivot` for the subspaces).
* `SimsGen.m3t_code_mem_E`: every code of a group of `T` (with `simsRank G = D.2.1.val`) lies in
  `m3tE hp T D h2 k` for `k = dim coreCent` of its core.
* `m3t_lamLin_eq_of_code` (transport of Proposition 13.1): two codes of the same group with the
  same recorded data, the same commutator array and the same weight-2 generators have the same
  values `β_G(x_j, x_t)` on corresponding weight-1 generators (the coefficients
  `c(1, j, k, 2, v) mod p` are the `W`-coordinates of `β_G` in the common basis of `W`).
* `m3t_mult_count` (Proposition 13.1 on codes): for a family of codes of one group, indexed by the
  ordered bases `x` of a subspace `Z ≤ V`, with common recorded data `D`, common core `u`, common
  weight-2 generators, and free weight-1 generators at positions `z0, ..., z0 + z - 1` lifting `x`,
  the number of distinct array pairs `(B, C)` is at least `p ^ (z (z - 1) - z dim K)`:
  `p ^ (z (z - 1)) ≤ #pairs · p ^ (z · dim coreCent)`.
* `m3t_classes_mul_le` (the division step of Corollary 14.1 with Proposition 2.4): if every group
  of `T` has at least `M` codes with data `D` and array pairs in `E`, then `#classes · M ≤ #E`.

* `m3t_family_code` (the family `S_Z0` of (148)): for a Sims core `u` (strict flag) and a complement
  `Z` of its image `U` in `V`, every ordered basis `x` of `Z` gives a Sims generating set with core
  `u`, layer-0 generators at `s + l` lifting `x l`, and layer-1 generators independent of `x`
  (`m3t_sims_gen_of_L0`: `sims_gen_of_core` with an arbitrary layer 0; `m3t_sLay_congr`).
  `m3t_exists_family_data`: such `u`, `Z` exist, with `dim Z + s = r1` (so `z = r1 - s`) and
  `dim coreCent + s ≤ r1` (so `k ≤ r1 - s`, the range of `k` in H2).
* `m3t_mult_count_full`, `m3t_group_codes`: the family gives a set `P` of full codes of `G` in
  `m3tEfull hp T s k` (core size `s = simsRank G`, `k = dim` core centraliser) with
  `p ^ (z (z - 1)) ≤ #P · p ^ (z k)`.
* `m3t_classes_mul_le_full`, `m3tEfull_ncard_le`, `m3t_classes_mult` (THE MULTIPLICITY CLASS COUNT):
  `#classes(T) · p ^ (z (z - 1)) ≤ (Σ_D #m3tED hp T k D) · p ^ (z k)`, and `m3tED hp T k D =
  m3tE hp T D h2 k` (`m3tED_eq`), empty for `D` with fewer than three layers.

## How these combine to `H2` (for the assembler)

For the `δ = 0` class-3 set `T`, split `T` by `k` (`T_k`: the groups with a core of centraliser
dimension `k`, via `m3t_exists_family_data`, `z = r1 - s`). `m3t_classes_mult` gives
`#classes(T_k) · 2 ^ (z (z - 1)) ≤ (Σ_D #m3tE T_k D k) · 2 ^ (z k)`; for each `D` with a code
(`cnt3Layers`, `cnt3_code_facts`) `m3t_strat_ncard_le` gives
`#m3tE · 2 ^ (s k r2) ≤ 2 ^ PW · 2 ^ r1 2 ^ (k (r1 - k)) · Σ_b A_b · deeper`, and `cnt3_cfactor_A`
identifies `Σ_b A_b · deeper` with `Σ_b 2 ^ cnt3A b`. The exponent is
`PW + A b2 + k (r1 - k) - s k r2 - z (z - 1) + z k + O(m)`, which at `z = r1 - s` equals
`PW + A b2 - (r1 - s)^2 + k (2 r1 - s - k - s r2) + (r1 - s) + O(m)` (`Mult3.mult3_exponent_eq`;
the extra `r1 - s ≤ m` goes into `C m (log m + 1)`). Left to the assembler: this real-arithmetic
assembly (sums over `D`, `k`, `b2`, the `2^O(m log m)` data count `hypData`). -/

namespace OMA.SimsLite

open scoped commutatorElement

open Module

universe u

/-! ### Pivots outside the core -/

section M3tPivot

variable {F : Type*} [Field F] {n : ℕ}

/-- The projection of `F^n` onto the outside coordinates `t ≥ s`. -/
def m3tOutProj (s : ℕ) : (Fin n → F) →ₗ[F] (Fin n → F) where
  toFun w := fun t => if s ≤ t.val then w t else 0
  map_add' := by
    intro a b
    funext t
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' := by
    intro c a
    funext t
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

lemma m3tOutProj_apply (s : ℕ) (w : Fin n → F) (t : Fin n) :
    m3tOutProj (F := F) s w t = if s ≤ t.val then w t else 0 := rfl

/-- Pivot columns outside the core: a subspace `K ≤ F^n` meeting the core coordinate space
`{w : w_t = 0 for t ≥ s}` trivially has `dim K` pivot columns `t ≥ s`, with vectors of `K` that are
unit vectors on the pivot columns. -/
theorem exists_out_pivots (s : ℕ) (K : Submodule F (Fin n → F))
    (hK : ∀ w ∈ K, (∀ t : Fin n, s ≤ t.val → w t = 0) → w = 0) :
    ∃ P : Finset (Fin n), P.card = finrank F K ∧ (∀ t ∈ P, s ≤ t.val) ∧
      ∀ t ∈ P, ∃ w ∈ K, ∀ t' ∈ P, w t' = if t' = t then 1 else 0 := by
  classical
  set f := m3tOutProj (F := F) (n := n) s with hf
  have hinj : Function.Injective (f.comp K.subtype) := by
    intro a b hab
    apply Subtype.ext
    have h := hK ((a : Fin n → F) - b) (K.sub_mem a.2 b.2) (fun t ht => by
      have h1 := congrFun hab t
      have e1 : (f.comp K.subtype) a t = (a : Fin n → F) t := by
        show m3tOutProj s (a : Fin n → F) t = _
        rw [m3tOutProj_apply, if_pos ht]
      have e2 : (f.comp K.subtype) b t = (b : Fin n → F) t := by
        show m3tOutProj s (b : Fin n → F) t = _
        rw [m3tOutProj_apply, if_pos ht]
      rw [e1, e2] at h1
      rw [Pi.sub_apply, h1, sub_self])
    exact sub_eq_zero.mp h
  have hdim : finrank F (LinearMap.range (f.comp K.subtype)) = finrank F K :=
    LinearMap.finrank_range_of_inj hinj
  obtain ⟨S, hS, -, hsurj⟩ := Alt2.exists_pivots (LinearMap.range (f.comp K.subtype))
  have hout : ∀ t ∈ S, s ≤ t.val := by
    intro t ht
    by_contra hlt
    obtain ⟨v, hv, hvt⟩ := hsurj (fun i => if i = ⟨t, ht⟩ then 1 else 0)
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hv
    have h1 := hvt ⟨t, ht⟩
    rw [if_pos rfl] at h1
    have h2 : (f.comp K.subtype) w t = 0 := by
      show m3tOutProj s (w : Fin n → F) t = 0
      rw [m3tOutProj_apply, if_neg hlt]
    exact zero_ne_one (h2.symm.trans h1)
  refine ⟨S, hS.trans hdim, hout, fun t ht => ?_⟩
  obtain ⟨v, hv, hvt⟩ := hsurj (fun i => if i = ⟨t, ht⟩ then 1 else 0)
  obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hv
  refine ⟨w, w.2, fun t' ht' => ?_⟩
  have h1 := hvt ⟨t', ht'⟩
  have h2 : (f.comp K.subtype) w t' = (w : Fin n → F) t' := by
    show m3tOutProj s (w : Fin n → F) t' = _
    rw [m3tOutProj_apply, if_pos (hout t' ht')]
  rw [← h2]
  refine h1.trans ?_
  by_cases htt : t' = t
  · rw [if_pos (Subtype.ext htt), if_pos htt]
  · rw [if_neg (fun h => htt (congrArg Subtype.val h)), if_neg htt]

/-- Submodules of a finite module form a finite type. -/
lemma m3t_finite_submodule {V : Type*} [AddCommGroup V] [Module F V] [Finite V] :
    Finite (Submodule F V) :=
  Finite.of_injective (fun q : Submodule F V => fun x : V => x ∈ q)
    (fun _ _ hpq => SetLike.ext fun x => Iff.of_eq (congrFun hpq x))

end M3tPivot

/-! ### The core-centraliser equations on a leading coefficient array -/

section M3tKC

/-- The core-centraliser equations (149) on a matrix tuple `M` (the matrix tuple of `β_G`):
`Σ_t M_v(j, t) w_t = 0` for every `w ∈ K`, every core row `j < s` and every `v`. -/
def m3tKC (p : ℕ) {r1 r2 : ℕ} (s : ℕ) (K : Submodule (ZMod p) (Fin r1 → ZMod p))
    (M : Fin r2 → Matrix (Fin r1) (Fin r1) (ZMod p)) : Prop :=
  ∀ w ∈ K, ∀ j : Fin r1, (j : ℕ) < s → ∀ v, ∑ t, M v j t * w t = 0

/-- The core pairs `j < k`, `j < s` (core-core and core-outside). -/
def m3tPc (r1 s : ℕ) : Finset (Fin r1 × Fin r1) :=
  Finset.univ.filter (fun q => q.1 < q.2 ∧ (q.1 : ℕ) < s)

lemma mem_m3tPc {r1 s : ℕ} {q : Fin r1 × Fin r1} :
    q ∈ m3tPc r1 s ↔ q.1 < q.2 ∧ (q.1 : ℕ) < s := by
  unfold m3tPc
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The core pairs and the outside pairs make up all the pairs `j < k`. -/
lemma m3t_card_Pc (r1 s : ℕ) : (m3tPc r1 s).card + (r1 - s).choose 2 = r1.choose 2 := by
  classical
  set T := (Finset.univ : Finset (Fin r1 × Fin r1)).filter (fun q => q.1 < q.2) with hTdef
  have hTc : T.card = r1.choose 2 := by
    have h0 := br_card_pairs_fin r1 0
    rw [Nat.sub_zero] at h0
    rw [← h0, hTdef]
    congr 1
    ext q
    simp
  have hPc : m3tPc r1 s = T.filter (fun q => (q.1 : ℕ) < s) := by
    ext q
    rw [mem_m3tPc, hTdef, Finset.mem_filter, Finset.mem_filter]
    simp
  have hPo : (T.filter (fun q => ¬ (q.1 : ℕ) < s)).card = (r1 - s).choose 2 := by
    rw [← br_card_pairs_fin r1 s, hTdef]
    congr 1
    ext q
    simp
  rw [hPc, ← hPo, Finset.card_filter_add_card_filter_not, hTc]

lemma m3t_cbtTup_apply (p : ℕ) {r n : ℕ} (x : Fin r → Fin r → Fin n → ℕ) (v : Fin n)
    (j k : Fin r) : cbtTup p x v j k =
      if j < k then ((x j k v : ℕ) : ZMod p) else if k < j then -((x k j v : ℕ) : ZMod p) else 0 :=
  rfl

variable {p : ℕ} [hpf : Fact p.Prime]

/-- The key step of Proposition 13.2: on a pivot column `t` (with `w ∈ K` the unit vector at `t`
on the pivot columns), the core-centraliser equations force the residue mod `p` of the
core-outside entry `(j, t)` from the entries off the pivot columns. -/
lemma m3t_kc_mod {r1 r2 s : ℕ} {K : Submodule (ZMod p) (Fin r1 → ZMod p)} {P : Finset (Fin r1)}
    (hP : ∀ t ∈ P, s ≤ t.val) {x x' : Fin r1 → Fin r1 → Fin r2 → ℕ}
    (hx : m3tKC p s K (cbtTup p x)) (hx' : m3tKC p s K (cbtTup p x'))
    (hag : ∀ j t', (j, t') ∈ m3tPc r1 s → t' ∉ P → x j t' = x' j t')
    {t : Fin r1} (ht : t ∈ P) {w : Fin r1 → ZMod p} (hwK : w ∈ K)
    (hw : ∀ t' ∈ P, w t' = if t' = t then 1 else 0) {j : Fin r1} (hj : (j : ℕ) < s)
    (v : Fin r2) : ((x j t v : ℕ) : ZMod p) = ((x' j t v : ℕ) : ZMod p) := by
  have e1 := hx w hwK j hj v
  have e2 := hx' w hwK j hj v
  have hst := hP t ht
  have hjt : j < t := Fin.lt_def.mpr (by omega)
  have key : ∑ t', (cbtTup p x v j t' - cbtTup p x' v j t') * w t' =
      (cbtTup p x v j t - cbtTup p x' v j t) * w t := by
    refine Finset.sum_eq_single t (fun t' _ ht' => ?_) (fun h => absurd (Finset.mem_univ t) h)
    by_cases htP : t' ∈ P
    · rw [hw t' htP, if_neg ht', mul_zero]
    · have hc : cbtTup p x v j t' = cbtTup p x' v j t' := by
        rw [m3t_cbtTup_apply, m3t_cbtTup_apply]
        by_cases h1 : j < t'
        · rw [if_pos h1, if_pos h1, hag j t' (mem_m3tPc.mpr ⟨h1, hj⟩) htP]
        · by_cases h2 : t' < j
          · have hq : (t', j) ∈ m3tPc r1 s :=
              mem_m3tPc.mpr ⟨h2, show (t' : ℕ) < s by have := Fin.lt_def.mp h2; omega⟩
            have hjP : j ∉ P := fun hjP => by have := hP j hjP; omega
            rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, hag t' j hq hjP]
          · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
      rw [hc, sub_self, zero_mul]
  have hsum : ∑ t', (cbtTup p x v j t' - cbtTup p x' v j t') * w t' = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [e1, e2, sub_self]
  rw [key, hw t ht, if_pos rfl, mul_one, sub_eq_zero, m3t_cbtTup_apply, m3t_cbtTup_apply,
    if_pos hjt, if_pos hjt] at hsum
  exact hsum

lemma m3t_div_lt {y a : ℕ} (ha : 1 ≤ a) (hy : y < p ^ a) : y / p < p ^ (a - 1) := by
  rw [Nat.div_lt_iff_lt_mul hpf.out.pos, ← pow_succ, Nat.sub_add_cancel ha]
  exact hy

/-- The count of the core-pair value tuples (Proposition 13.2 with Remark 6.4, at the level of
coefficient arrays): leading arrays with entries in the box `x_{j,k,v} < p ^ a(v)`, prescribed
values on the (core-core) defining pairs `Dp`, and satisfying the core-centraliser equations for a
`K` with `K ∩ U = 0`, take at most `p ^ (s_2 (|Pc| - |Dp|) - s dim K r_2)` values on the core
pairs `Pc` (`s_2 = Σ_v a(v)`). -/
theorem m3t_img_count {r1 r2 s : ℕ} (hs : s ≤ r1) (a : Fin r2 → ℕ) (ha : ∀ v, 1 ≤ a v)
    (K : Submodule (ZMod p) (Fin r1 → ZMod p))
    (hK : ∀ w ∈ K, (∀ t : Fin r1, s ≤ t.val → w t = 0) → w = 0)
    (Dp : Finset (Fin r1 × Fin r1)) (hDp : ∀ q ∈ Dp, q.1 < q.2 ∧ (q.2 : ℕ) < s)
    (wD : Fin r1 × Fin r1 → Fin r2 → ℕ)
    (Λ : Set (Fin r1 → Fin r1 → Fin r2 → ℕ))
    (hΛ : ∀ x ∈ Λ, m3tKC p s K (cbtTup p x) ∧ (∀ j k v, x j k v < p ^ a v) ∧
      ∀ q ∈ Dp, x q.1 q.2 = wD q) :
    ((fun x : Fin r1 → Fin r1 → Fin r2 → ℕ => fun q : ↥(m3tPc r1 s) => x q.1.1 q.1.2) '' Λ).ncard *
        p ^ (s * finrank (ZMod p) K * r2) ≤
      p ^ ((∑ v, a v) * ((m3tPc r1 s).card - Dp.card)) := by
  classical
  obtain ⟨P, hPc, hPo, hPw⟩ := exists_out_pivots (F := ZMod p) s K hK
  choose! wv hwvK hwv using hPw
  set Pc := m3tPc r1 s with hPcdef
  set Sc : Finset (Fin r1) := Finset.univ.filter (fun j : Fin r1 => (j : ℕ) < s) with hScdef
  set Pv : Finset (Fin r1 × Fin r1) := Sc ×ˢ P with hPvdef
  set A := (Pc \ Pv) \ Dp with hAdef
  have hPvPc : Pv ⊆ Pc := by
    intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq
    have hj : ((q.1 : Fin r1) : ℕ) < s := (Finset.mem_filter.mp h1).2
    have ht := hPo q.2 h2
    exact mem_m3tPc.mpr ⟨Fin.lt_def.mpr (by omega), hj⟩
  have hDpPv : Dp ⊆ Pc \ Pv := by
    intro q hq
    obtain ⟨h1, h2⟩ := hDp q hq
    refine Finset.mem_sdiff.mpr ⟨mem_m3tPc.mpr ⟨h1, by have := Fin.lt_def.mp h1; omega⟩, ?_⟩
    intro hv
    have := hPo q.2 (Finset.mem_product.mp hv).2
    omega
  have hcardS : Sc.card = s := by
    have e : Sc = (Finset.univ : Finset (Fin s)).map (Fin.castLEEmb hs) := by
      ext j
      rw [hScdef, Finset.mem_filter, Finset.mem_map]
      constructor
      · rintro ⟨-, hj⟩
        exact ⟨⟨j, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · rintro ⟨i, -, rfl⟩
        exact ⟨Finset.mem_univ _, i.isLt⟩
    rw [e, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hPvcard : Pv.card = s * finrank (ZMod p) K := by
    rw [hPvdef, Finset.card_product, hcardS, hPc]
  have hAcard : A.card + Dp.card + Pv.card = Pc.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hDpPv
    have h2 := Finset.card_sdiff_add_card_eq_card hPvPc
    rw [hAdef]
    omega
  have hAPc : ∀ q ∈ A, q ∈ Pc := fun q hq =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hq).1).1
  let ψ := fun x : Fin r1 → Fin r1 → Fin r2 → ℕ => fun q : ↥Pc => x q.1.1 q.1.2
  let Φ : (↥Pc → Fin r2 → ℕ) →
      (↥A → (v : Fin r2) → Fin (p ^ a v)) × (↥Pv → (v : Fin r2) → Fin (p ^ (a v - 1))) :=
    fun y => (fun q v => ⟨y ⟨q.1, hAPc q.1 q.2⟩ v % p ^ a v, Nat.mod_lt _ (pow_pos hpf.out.pos _)⟩,
      fun q v => ⟨(y ⟨q.1, hPvPc q.2⟩ v / p) % p ^ (a v - 1),
        Nat.mod_lt _ (pow_pos hpf.out.pos _)⟩)
  have hinj : Set.InjOn Φ (ψ '' Λ) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hΦ
    obtain ⟨hkx, hbx, hdx⟩ := hΛ x hx
    obtain ⟨hkx', hbx', hdx'⟩ := hΛ x' hx'
    have hagA : ∀ q (hq : q ∈ A), x q.1 q.2 = x' q.1 q.2 := by
      intro q hq
      funext v
      have h := congrArg (fun F => ((F.1 ⟨q, hq⟩ v : Fin _) : ℕ)) hΦ
      simp only [Φ, ψ] at h
      rwa [Nat.mod_eq_of_lt (hbx _ _ _), Nat.mod_eq_of_lt (hbx' _ _ _)] at h
    have hag : ∀ j t', (j, t') ∈ Pc → t' ∉ P → x j t' = x' j t' := by
      intro j t' hq ht'
      by_cases hD : (j, t') ∈ Dp
      · exact (hdx _ hD).trans (hdx' _ hD).symm
      · refine hagA (j, t') ?_
        rw [hAdef, Finset.mem_sdiff, Finset.mem_sdiff]
        exact ⟨⟨hq, fun hv => ht' (Finset.mem_product.mp hv).2⟩, hD⟩
    funext q v
    show x q.1.1 q.1.2 v = x' q.1.1 q.1.2 v
    have hqPc := mem_m3tPc.mp q.2
    by_cases hqv : q.1 ∈ Pv
    · have ht : q.1.2 ∈ P := (Finset.mem_product.mp hqv).2
      have hmod := m3t_kc_mod hPo hkx hkx' hag ht (hwvK _ ht) (hwv _ ht) hqPc.2 v
      rw [ZMod.natCast_eq_natCast_iff'] at hmod
      have hdiv := congrArg (fun F => ((F.2 ⟨q.1, hqv⟩ v : Fin _) : ℕ)) hΦ
      simp only [Φ, ψ] at hdiv
      rw [Nat.mod_eq_of_lt (m3t_div_lt (ha v) (hbx _ _ _)),
        Nat.mod_eq_of_lt (m3t_div_lt (ha v) (hbx' _ _ _))] at hdiv
      rw [← Nat.div_add_mod (x q.1.1 q.1.2 v) p, ← Nat.div_add_mod (x' q.1.1 q.1.2 v) p, hdiv,
        hmod]
    · refine congrFun (hag q.1.1 q.1.2 q.2 (fun ht => hqv ?_)) v
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqPc.2⟩, ht⟩
  have hle := Set.ncard_le_ncard_of_injOn Φ (fun _ _ => Set.mem_univ _) hinj
    (Set.toFinite (Set.univ : Set ((↥A → (v : Fin r2) → Fin (p ^ a v)) ×
      (↥Pv → (v : Fin r2) → Fin (p ^ (a v - 1))))))
  rw [Set.ncard_univ, Nat.card_prod, Nat.card_fun, Nat.card_fun, lf_card_box, lf_card_box,
    Nat.card_eq_fintype_card (α := ↥A), Fintype.card_coe, Nat.card_eq_fintype_card (α := ↥Pv),
    Fintype.card_coe] at hle
  have hsum1 : ∑ v, (a v - 1) + r2 = ∑ v, a v := by
    have e1 : ∑ v, a v = ∑ v, ((a v - 1) + 1) :=
      Finset.sum_congr rfl fun v _ => by have := ha v; omega
    rw [e1, Finset.sum_add_distrib]
    simp
  have hr2 : r2 ≤ ∑ v, a v := by omega
  calc (ψ '' Λ).ncard * p ^ (s * finrank (ZMod p) K * r2)
      ≤ ((p ^ ∑ v, a v) ^ A.card * (p ^ ∑ v, (a v - 1)) ^ Pv.card) *
          p ^ (s * finrank (ZMod p) K * r2) := Nat.mul_le_mul_right _ hle
    _ = p ^ ((∑ v, a v) * (Pc.card - Dp.card)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        have e2 : Pc.card - Dp.card = A.card + s * finrank (ZMod p) K := by omega
        have e3 : ∑ v, (a v - 1) = ∑ v, a v - r2 := by omega
        rw [e2, hPvcard, e3]
        obtain ⟨c, hc⟩ : ∃ c, ∑ v, a v = r2 + c := ⟨∑ v, a v - r2, by omega⟩
        rw [hc, Nat.add_sub_cancel_left]
        ring

end M3tKC

/-! ### The saving on the realised commutator arrays (Remark 6.4, Proposition 13.2) -/

section M3tSaving

variable {p : ℕ}

/-- The `K`-stratum of the realised commutator arrays: the arrays whose leading matrix tuple
mod `p` satisfies the core-centraliser equations of `K`. -/
def m3tRealizedCBK {m : ℕ} (hp : p.Prime) (T : Set FiniteGrp.{0}) (D : RecData m)
    (h2 : 2 < D.1.val) (B : Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin (p ^ m))
    (K : Submodule (ZMod p) (Fin (fibRk D (lfI0 h2)) → ZMod p)) :
    Set (Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin (p ^ m)) :=
  {C | C ∈ realizedCB hp T D B ∧ m3tKC p D.2.1.val K (cbtTup p (lfPhi1 D h2 C).1)}

lemma m3tRealizedCBK_subset {m : ℕ} (hp : p.Prime) (T : Set FiniteGrp.{0}) (D : RecData m)
    (h2 : 2 < D.1.val) (B : Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin (p ^ m))
    (K : Submodule (ZMod p) (Fin (fibRk D (lfI0 h2)) → ZMod p)) :
    m3tRealizedCBK hp T D h2 B K ⊆ realizedCB hp T D B := fun _ h => h.1

/-- The exponent bookkeeping of the saving. -/
lemma m3t_exp_eq (s2 r2 Pc X β : ℕ) (h1 : r2 ≤ Pc) (h2 : β ≤ s2) :
    s2 * (Pc - r2) + ((Pc + X - Pc) * s2 - X * β) = (Pc + X - r2) * s2 - X * β := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h2
  have e1 : r2 + e + X - (r2 + e) = X := by omega
  have e2 : r2 + e - r2 = e := by omega
  have e3 : r2 + e + X - r2 = e + X := by omega
  have e4 : X * (β + c) - X * β = X * c := by
    rw [show X * (β + c) = X * c + X * β by ring, Nat.add_sub_cancel]
  have e5 : (e + X) * (β + c) - X * β = e * (β + c) + X * c := by
    rw [show (e + X) * (β + c) = e * (β + c) + X * c + X * β by ring, Nat.add_sub_cancel]
  rw [e1, e2, e3, e4, e5]
  ring

/-- Remark 6.4 with Proposition 13.2 at class 3 (THE SAVING): for recorded data `D` with three
layers, a power word array `B`, and `K ≤ F_p^r1` with `K ∩ U = 0` (`U` the core coordinates
`t < s`), the commutator arrays of the stratum `K` number at most the term-A bound of
`lf_realizedCB_ncard_le` divided by `p ^ (s · dim K · r2)`. -/
theorem m3t_realizedCBK_ncard_le {m : ℕ} [Fact p.Prime] (hp : p.Prime) (T : Set FiniteGrp.{0})
    (D : RecData m) (h2 : 2 < D.1.val) (h3 : D.1.val = 3)
    (B : Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin (p ^ m))
    (K : Submodule (ZMod p) (Fin (fibRk D (lfI0 h2)) → ZMod p))
    (hK : ∀ w ∈ K, (∀ t : Fin (fibRk D (lfI0 h2)), D.2.1.val ≤ t.val → w t = 0) → w = 0) :
    (m3tRealizedCBK hp T D h2 B K).ncard *
        p ^ (D.2.1.val * finrank (ZMod p) K * fibRk D (lfI1 h2)) ≤
      (∑ β ∈ (Finset.range (min (∑ v, fibAk D ⟨lfI1 h2, v⟩)
          (∑ v, fibAk D ⟨lfI2 h2, v⟩) + 1)).filter
          (fun β => (∑ v, fibAk D ⟨lfI2 h2, v⟩) ≤ D.2.1.val * β),
        p ^ (D.2.1.val * (β * (fibRk D (lfI1 h2) + (∑ v, fibAk D ⟨lfI2 h2, v⟩) + 1 - β))) *
          p ^ (((fibRk D (lfI0 h2)).choose 2 - fibRk D (lfI1 h2)) *
              (∑ v, fibAk D ⟨lfI1 h2, v⟩) - (fibRk D (lfI0 h2) - D.2.1.val).choose 2 * β)) *
        p ^ (((fibRk D (lfI0 h2)).choose 2 - fibRk D (lfI1 h2)) *
          ∑ v, fibAk D ⟨lfI2 h2, v⟩) := by
  classical
  rcases (m3tRealizedCBK hp T D h2 B K).eq_empty_or_nonempty with hE | ⟨C0, hC0⟩
  · rw [hE, Set.ncard_empty, Nat.zero_mul]
    exact Nat.zero_le _
  obtain ⟨G0, -, u0, d0, X0, r0, hS0, hnm0, hs0, hsum0, e0⟩ := hC0.1
  obtain ⟨c1, c2, c3, -, -, -, c7, c8⟩ := hS0.lf_code hp hnm0 hs0 hsum0 e0
  have hn0 : d0.n = fOff r0 D.1.val := by rw [← c1]; exact hS0.nL_spec.symm
  have hr00 : r0 0 = fibR D 0 := c3 0 (by rw [c1]; omega)
  have hr01 : r0 1 = fibR D 1 := c3 1 (by rw [c1]; omega)
  have hsr0 := (hS0.lf_core hn0 (by omega) hS0.lf_hcore).1
  have hsr : D.2.1.val ≤ fibRk D (lfI0 h2) := by
    show D.2.1.val ≤ fibR D 0
    rw [← c2, ← hr00]
    exact hsr0
  -- every realised commutator array is good, with the core indices of `G0`
  have hgood : ∀ C ∈ realizedCB hp T D B, LfGood p hp.pos D h2 B (brCo d0 r0) C := by
    rintro C ⟨G, -, u, d, X, r, hS, hnm, hs2, hsum, e⟩
    obtain ⟨g1, g2, g3, -, -, -, g7, -⟩ := hS.lf_code hp hnm hs2 hsum e
    refine hS.lf_good hp hnm hs2 hsum e h2 h3 _
      (lf_brCo_common hS hS0 hs2 (g2.trans c2.symm) ?_ ?_)
    · rw [g3 1 (by rw [g1]; omega), hr01]
    · intro k hk
      rw [g7 k hk, c7 k (by rw [c2, ← g2]; exact hk)]
  -- the defining pairs of `G0`
  have hjr : ∀ j : Fin (fibRk D (lfI1 h2)), j.val < r0 1 := fun j => by
    have : j.val < fibR D 1 := j.isLt
    omega
  have hDp : ∀ q ∈ lfDp D h2 (lfFa D) (brCo d0 r0), q.1 < q.2 ∧ (q.2 : ℕ) < D.2.1.val := by
    intro q hq
    obtain ⟨j, hj1, hj2⟩ := (Finset.mem_filter.mp hq).2
    rw [← c8 _ (hjr j)] at hj1
    refine ⟨?_, ?_⟩
    · show q.1.val < q.2.val
      rw [hj1, hj2]
      exact hS0.lf_brPa_lt_brCo hs0 (hjr j)
    · rw [hj2, ← c2]
      exact (hS0.brCo_bounds hs0 j.val (hjr j)).2
  have hb1 : ∀ j : Fin (fibRk D (lfI1 h2)), lfFa D j.val < fibRk D (lfI0 h2) := by
    intro j
    show lfFa D j.val < fibR D 0
    rw [← c8 _ (hjr j), ← hr00]
    have := hS0.brPa_lt hs0 j.val (hjr j)
    omega
  have hb2 : ∀ j : Fin (fibRk D (lfI1 h2)), brCo d0 r0 j.val < fibRk D (lfI0 h2) := by
    intro j
    show brCo d0 r0 j.val < fibR D 0
    rw [← hr00]
    have := hS0.brCo_bounds hs0 j.val (hjr j)
    omega
  obtain ⟨F, hF⟩ : ∃ F : Fin (fibRk D (lfI1 h2)) →
      Fin (fibRk D (lfI0 h2)) × Fin (fibRk D (lfI0 h2)),
      ∀ j, (F j).1.val = lfFa D j.val ∧ (F j).2.val = brCo d0 r0 j.val :=
    ⟨fun j => (⟨_, hb1 j⟩, ⟨_, hb2 j⟩), fun j => ⟨rfl, rfl⟩⟩
  have hFinj : Function.Injective F := by
    intro j j' hjj
    have e1 : lfFa D j.val = lfFa D j'.val := by rw [← (hF j).1, ← (hF j').1, hjj]
    have e2 : brCo d0 r0 j.val = brCo d0 r0 j'.val := by rw [← (hF j).2, ← (hF j').2, hjj]
    rw [← c8 _ (hjr j), ← c8 _ (hjr j')] at e1
    exact Fin.ext (hS0.lf_pair_inj hs0 (hjr j) (hjr j') e1 e2)
  have himg : lfDp D h2 (lfFa D) (brCo d0 r0) = Finset.univ.image F := by
    ext q
    simp only [lfDp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨j, h1, h2'⟩
      exact ⟨j, Prod.ext (Fin.ext ((hF j).1.trans h1.symm)) (Fin.ext ((hF j).2.trans h2'.symm))⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, (hF j).1, (hF j).2⟩
  have hDcard : (lfDp D h2 (lfFa D) (brCo d0 r0)).card = fibRk D (lfI1 h2) := by
    rw [himg, Finset.card_image_of_injective _ hFinj, Finset.card_univ, Fintype.card_fin]
  -- the counted leading pairs of the stratum
  set Λ := lfLam p D h2 (lfBB D B (lfI0 h2)) (lfBB D B (lfI1 h2)) (lfBB D B (lfI2 h2))
    (lfDp D h2 (lfFa D) (brCo d0 r0)) (lfW D h2 (lfFa D) (brCo d0 r0)) with hΛdef
  set ΛK : Set (LfLeadT D h2) := {x | x ∈ Λ ∧ m3tKC p D.2.1.val K (cbtTup p x.1)} with hΛKdef
  set M := ∑ β ∈ (Finset.range (min (∑ v, fibAk D ⟨lfI1 h2, v⟩)
          (∑ v, fibAk D ⟨lfI2 h2, v⟩) + 1)).filter
          (fun β => (∑ v, fibAk D ⟨lfI2 h2, v⟩) ≤ D.2.1.val * β),
        p ^ (D.2.1.val * (β * (fibRk D (lfI1 h2) + (∑ v, fibAk D ⟨lfI2 h2, v⟩) + 1 - β))) *
          p ^ (((fibRk D (lfI0 h2)).choose 2 -
              (m3tPc (fibRk D (lfI0 h2)) D.2.1.val).card) *
              (∑ v, fibAk D ⟨lfI1 h2, v⟩) - (fibRk D (lfI0 h2) - D.2.1.val).choose 2 * β) with hM
  -- the fibres over the core-pair values: `lf_ncard_lead_le` with all core pairs prescribed
  have hfib : ∀ y, (ΛK ∩ (fun x : LfLeadT D h2 =>
      fun q : ↥(m3tPc (fibRk D (lfI0 h2)) D.2.1.val) => x.1 q.1.1 q.1.2) ⁻¹' {y}).ncard ≤ M := by
    intro y
    refine lf_ncard_lead_le (p := p) (c := D.1.val) (r := fibRk D) (a := fibAk D) hp h2
      (lfBB D B (lfI0 h2)) (lfBB D B (lfI1 h2)) (lfBB D B (lfI2 h2)) (s := D.2.1.val) hsr
      (m3tPc (fibRk D (lfI0 h2)) D.2.1.val) (fun q hq => mem_m3tPc.mp hq)
      (fun q v => if h : q ∈ m3tPc (fibRk D (lfI0 h2)) D.2.1.val then y ⟨q, h⟩ v else 0)
      _ (fun x hx => ?_)
    have hy : (fun q : ↥(m3tPc (fibRk D (lfI0 h2)) D.2.1.val) => x.1 q.1.1 q.1.2) = y := hx.2
    obtain ⟨G, iG, iF, g, S, hb0, hb1', hb2', hl, hcore, -, hxe⟩ := hx.1.1.1
    refine ⟨G, iG, iF, g, S, hb0, hb1', hb2', hl, hcore, fun q hq => ?_, hxe⟩
    funext v
    show S.lfLead1 h2 q.1 q.2 v =
      (if h : q ∈ m3tPc (fibRk D (lfI0 h2)) D.2.1.val then y ⟨q, h⟩ v else 0)
    rw [dif_pos hq, ← hy]
    show S.lfLead1 h2 q.1 q.2 v = x.1 q.1 q.2 v
    rw [hxe]
  have hcnt := br_ncard_le_image_mul ΛK (fun x : LfLeadT D h2 =>
      fun q : ↥(m3tPc (fibRk D (lfI0 h2)) D.2.1.val) => x.1 q.1.1 q.1.2) M hfib
  -- the core-pair values: `m3t_img_count`
  have himgc := m3t_img_count (p := p) hsr (fun v => fibAk D ⟨lfI1 h2, v⟩)
    (fun v => fibAk_pos D _) K hK (lfDp D h2 (lfFa D) (brCo d0 r0)) hDp
    (lfW D h2 (lfFa D) (brCo d0 r0)) (Prod.fst '' ΛK) (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨⟨⟨G, iG, iF, g, S, -, -, -, -, -, hDw, hxe⟩, hbd, -⟩, hkc⟩ := hx
      refine ⟨hkc, hbd, fun q hq => ?_⟩
      rw [← hDw q hq, hxe])
  have hψ : (fun x : LfLeadT D h2 =>
      fun q : ↥(m3tPc (fibRk D (lfI0 h2)) D.2.1.val) => x.1 q.1.1 q.1.2) '' ΛK =
      (fun x : Fin (fibRk D (lfI0 h2)) → Fin (fibRk D (lfI0 h2)) → Fin (fibRk D (lfI1 h2)) → ℕ =>
        fun q : ↥(m3tPc (fibRk D (lfI0 h2)) D.2.1.val) => x q.1.1 q.1.2) '' (Prod.fst '' ΛK) := by
    rw [Set.image_image]
  rw [← hψ, hDcard] at himgc
  -- the pair counts
  have hPcard := m3t_card_Pc (fibRk D (lfI0 h2)) D.2.1.val
  have hDsub : lfDp D h2 (lfFa D) (brCo d0 r0) ⊆ m3tPc (fibRk D (lfI0 h2)) D.2.1.val :=
    fun q hq => mem_m3tPc.mpr ⟨(hDp q hq).1, by
      have := Fin.lt_def.mp (hDp q hq).1
      have := (hDp q hq).2
      omega⟩
  have hr2Pc : fibRk D (lfI1 h2) ≤ (m3tPc (fibRk D (lfI0 h2)) D.2.1.val).card := by
    rw [← hDcard]
    exact Finset.card_le_card hDsub
  -- the bound on the leading pairs of the stratum
  have hΛK : ΛK.ncard * p ^ (D.2.1.val * finrank (ZMod p) K * fibRk D (lfI1 h2)) ≤
      ∑ β ∈ (Finset.range (min (∑ v, fibAk D ⟨lfI1 h2, v⟩)
          (∑ v, fibAk D ⟨lfI2 h2, v⟩) + 1)).filter
          (fun β => (∑ v, fibAk D ⟨lfI2 h2, v⟩) ≤ D.2.1.val * β),
        p ^ (D.2.1.val * (β * (fibRk D (lfI1 h2) + (∑ v, fibAk D ⟨lfI2 h2, v⟩) + 1 - β))) *
          p ^ (((fibRk D (lfI0 h2)).choose 2 - fibRk D (lfI1 h2)) *
              (∑ v, fibAk D ⟨lfI1 h2, v⟩) - (fibRk D (lfI0 h2) - D.2.1.val).choose 2 * β) := by
    calc ΛK.ncard * p ^ (D.2.1.val * finrank (ZMod p) K * fibRk D (lfI1 h2))
        ≤ (((fun x : LfLeadT D h2 =>
            fun q : ↥(m3tPc (fibRk D (lfI0 h2)) D.2.1.val) => x.1 q.1.1 q.1.2) '' ΛK).ncard * M) *
          p ^ (D.2.1.val * finrank (ZMod p) K * fibRk D (lfI1 h2)) :=
          Nat.mul_le_mul_right _ hcnt
      _ = (((fun x : LfLeadT D h2 =>
            fun q : ↥(m3tPc (fibRk D (lfI0 h2)) D.2.1.val) => x.1 q.1.1 q.1.2) '' ΛK).ncard *
          p ^ (D.2.1.val * finrank (ZMod p) K * fibRk D (lfI1 h2))) * M := by
          ring
      _ ≤ p ^ ((∑ v, fibAk D ⟨lfI1 h2, v⟩) *
            ((m3tPc (fibRk D (lfI0 h2)) D.2.1.val).card - fibRk D (lfI1 h2))) * M :=
          Nat.mul_le_mul_right _ himgc
      _ = _ := by
          rw [hM, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β hβ => ?_
          obtain ⟨hβ1, -⟩ := Finset.mem_filter.mp hβ
          have hβs2 : β ≤ ∑ v, fibAk D ⟨lfI1 h2, v⟩ := by
            have := Finset.mem_range.mp hβ1
            have := min_le_left (∑ v, fibAk D ⟨lfI1 h2, v⟩) (∑ v, fibAk D ⟨lfI2 h2, v⟩)
            omega
          rw [mul_left_comm, ← pow_add]
          congr 2
          have hC : (fibRk D (lfI0 h2)).choose 2 =
              (m3tPc (fibRk D (lfI0 h2)) D.2.1.val).card +
                (fibRk D (lfI0 h2) - D.2.1.val).choose 2 := hPcard.symm
          rw [hC]
          exact m3t_exp_eq _ _ _ _ _ hr2Pc hβs2
  -- the deeper count
  have hDeep := br_deeper_count_fin (Γ := LfDeepG p D h2)
    (lf_card_box (p := p) (fun v : Fin (fibRk D (lfI2 h2)) => fibAk D ⟨lfI2 h2, v⟩))
    (lfDp D h2 (lfFa D) (brCo d0 r0)) (fun q hq => (hDp q hq).1)
    (fun _ _ => ⟨0, pow_pos hp.pos _⟩)
  rw [hDcard] at hDeep
  -- finiteness of the counted leading pairs
  have hΛfin : ΛK.Finite := by
    refine (Set.finite_range (fun y : (Fin (fibRk D (lfI0 h2)) → Fin (fibRk D (lfI0 h2)) →
        (v : Fin (fibRk D (lfI1 h2))) → Fin (p ^ fibAk D ⟨lfI1 h2, v⟩)) ×
        (Fin (fibRk D (lfI1 h2)) → Fin (fibRk D (lfI0 h2)) →
          (v : Fin (fibRk D (lfI2 h2))) → Fin (p ^ fibAk D ⟨lfI2 h2, v⟩)) =>
        ((fun j k v => (y.1 j k v).val, fun j k v => (y.2 j k v).val) : LfLeadT D h2))).subset ?_
    rintro x ⟨⟨-, hx1, hx2⟩, -⟩
    exact ⟨(fun j k v => ⟨x.1 j k v, hx1 j k v⟩, fun j k v => ⟨x.2 j k v, hx2 j k v⟩), rfl⟩
  have hinj : Set.InjOn (fun C => (lfPhi1 D h2 C, lfPhi3 hp.pos D h2 C))
      (m3tRealizedCBK hp T D h2 B K) := by
    intro C hC C' hC' he
    exact lf_phi_inj hp.pos h2 (hgood C hC.1) (hgood C' hC'.1) (congrArg Prod.fst he)
      (congrArg Prod.snd he)
  have hmaps : ∀ C ∈ m3tRealizedCBK hp T D h2 B K,
      (fun C => (lfPhi1 D h2 C, lfPhi3 hp.pos D h2 C)) C ∈
      (lfTrunc D h2 (brCo d0 r0) '' ΛK) ×ˢ
        lfDset p hp.pos D h2 (lfDp D h2 (lfFa D) (brCo d0 r0)) := by
    intro C hC
    obtain ⟨x, hx, hxe⟩ := (hgood C hC.1).lead
    have hkc : m3tKC p D.2.1.val K (cbtTup p x.1) := by
      have h := hC.2
      rw [hxe, cbt_tup_trunc] at h
      exact h
    show (lfPhi1 D h2 C, lfPhi3 hp.pos D h2 C) ∈ _
    exact Set.mk_mem_prod ⟨x, ⟨hx, hkc⟩, hxe.symm⟩ (hgood C hC.1).deep
  have hCB : (m3tRealizedCBK hp T D h2 B K).ncard ≤ ΛK.ncard *
      (lfDset p hp.pos D h2 (lfDp D h2 (lfFa D) (brCo d0 r0))).ncard :=
    calc (m3tRealizedCBK hp T D h2 B K).ncard
        ≤ ((lfTrunc D h2 (brCo d0 r0) '' ΛK) ×ˢ
            lfDset p hp.pos D h2 (lfDp D h2 (lfFa D) (brCo d0 r0))).ncard :=
          Set.ncard_le_ncard_of_injOn _ hmaps hinj
            ((hΛfin.image (lfTrunc D h2 (brCo d0 r0))).prod (Set.toFinite _))
      _ = (lfTrunc D h2 (brCo d0 r0) '' ΛK).ncard *
            (lfDset p hp.pos D h2 (lfDp D h2 (lfFa D) (brCo d0 r0))).ncard := Set.ncard_prod
      _ ≤ ΛK.ncard * (lfDset p hp.pos D h2 (lfDp D h2 (lfFa D) (brCo d0 r0))).ncard :=
          Nat.mul_le_mul_right _ (Set.ncard_image_le hΛfin)
  calc (m3tRealizedCBK hp T D h2 B K).ncard *
        p ^ (D.2.1.val * finrank (ZMod p) K * fibRk D (lfI1 h2))
      ≤ (ΛK.ncard * (lfDset p hp.pos D h2 (lfDp D h2 (lfFa D) (brCo d0 r0))).ncard) *
          p ^ (D.2.1.val * finrank (ZMod p) K * fibRk D (lfI1 h2)) :=
        Nat.mul_le_mul_right _ hCB
    _ = (ΛK.ncard * p ^ (D.2.1.val * finrank (ZMod p) K * fibRk D (lfI1 h2))) *
          (lfDset p hp.pos D h2 (lfDp D h2 (lfFa D) (brCo d0 r0))).ncard := by ring
    _ ≤ _ := Nat.mul_le_mul hΛK hDeep

end M3tSaving

/-! ### Group level: the reindexed Sims generators, the bases of `V` and `W`, and the matrix
tuple of `β_G` -/

section M3tBasis

variable {G : Type u} [Group G] {p c : ℕ} {r : Fin c → ℕ} {a : SimsIdx c r → ℕ}
  {g : SimsIdx c r → G}

/-- `SimsGenSet.cbt_basisW`, also recording the basis vectors: the images of the weight-1 Sims
generators. -/
theorem SimsGenSet.m3t_basisW [hp : Fact p.Prime] [Finite G] (S : SimsGenSet p a g)
    (h1 : 1 < c) (hr1 : p ^ r ⟨1, h1⟩ * Nat.card (pN p G) = Nat.card (lcs G 1)) :
    ∃ bW : Basis (Fin (r ⟨1, h1⟩)) (ZMod p) (Additive (WQ p G)),
      (∀ v, bW v = Additive.ofMul (piW p G ⟨g ⟨⟨1, h1⟩, v⟩, S.mem ⟨⟨1, h1⟩, v⟩⟩)) ∧
      ∀ (x : G) (hx : x ∈ lcs G 1) (v : Fin (r ⟨1, h1⟩)),
        bW.repr (Additive.ofMul (piW p G ⟨x, hx⟩)) v =
          ((S.nf.coord x ⟨⟨1, h1⟩, v⟩ : ℕ) : ZMod p) := by
  have : Finite (WQ p G) := Finite.of_surjective _ piW_surjective
  have : Finite (Additive (WQ p G)) := inferInstance
  have : Module.Finite (ZMod p) (Additive (WQ p G)) := inferInstance
  let w : Fin (r ⟨1, h1⟩) → Additive (WQ p G) := fun v =>
    Additive.ofMul (piW p G ⟨g ⟨⟨1, h1⟩, v⟩, S.mem ⟨⟨1, h1⟩, v⟩⟩)
  have key : ∀ (x : G) (hx : x ∈ lcs G 1), Additive.ofMul (piW p G ⟨x, hx⟩) =
      ∑ v, ((S.nf.coord x ⟨⟨1, h1⟩, v⟩ : ℕ) : ZMod p) • w v := by
    intro x hx
    have hb := S.lf_pi_block ⟨1, h1⟩ (piW p G) (fun y hy => piW_eq_one_of (lcs_two_le_pN p hy))
      (fun v => (S.nf.coord x ⟨⟨1, h1⟩, v⟩).val)
      (deeper_mem g S.mem (fun h => (S.nf.coord x h).val) ⟨1, h1⟩) hx
      (S.lf_sims_lift ⟨1, h1⟩ hx)
    calc Additive.ofMul (piW p G ⟨x, hx⟩) = Additive.ofMul (∏ v : Fin (r ⟨1, h1⟩),
          piW p G ⟨g ⟨⟨1, h1⟩, v⟩, S.mem ⟨⟨1, h1⟩, v⟩⟩ ^ (S.nf.coord x ⟨⟨1, h1⟩, v⟩).val) :=
          congrArg Additive.ofMul hb
      _ = ∑ v, ((S.nf.coord x ⟨⟨1, h1⟩, v⟩ : ℕ) : ZMod p) • w v := by
          rw [ofMul_prod]
          exact Finset.sum_congr rfl fun v _ =>
            (ofMul_pow _ _).trans (Nat.cast_smul_eq_nsmul (ZMod p) _ _).symm
  have hspan : ⊤ ≤ Submodule.span (ZMod p) (Set.range w) := by
    intro y _
    obtain ⟨⟨x, hxm⟩, hx⟩ := piW_surjective (p := p) (G := G) (Additive.toMul y)
    have e : y = Additive.ofMul (piW p G ⟨x, hxm⟩) := by
      rw [hx]
      rfl
    rw [e, key x hxm]
    exact sum_mem fun v _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  have hcard : Fintype.card (Fin (r ⟨1, h1⟩)) = Module.finrank (ZMod p) (Additive (WQ p G)) := by
    rw [Fintype.card_fin]
    have h := card_lcs_one_eq (p := p) (G := G)
    rw [← hr1, mul_comm (p ^ r ⟨1, h1⟩)] at h
    have hpos : 0 < Nat.card (pN p G) := Nat.card_pos
    exact Nat.pow_right_injective hp.out.two_le (Nat.eq_of_mul_eq_mul_left hpos h)
  have hbw : ∀ v, basisOfTopLeSpanOfCardEqFinrank w hspan hcard v = w v := fun v => by
    rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  refine ⟨basisOfTopLeSpanOfCardEqFinrank w hspan hcard, hbw, fun x hx v => ?_⟩
  have hs : (∑ v, ((S.nf.coord x ⟨⟨1, h1⟩, v⟩ : ℕ) : ZMod p) • w v) =
      ∑ v, ((S.nf.coord x ⟨⟨1, h1⟩, v⟩ : ℕ) : ZMod p) •
        basisOfTopLeSpanOfCardEqFinrank w hspan hcard v :=
    Finset.sum_congr rfl fun v _ => by rw [hbw v]
  rw [key x hx, hs, Basis.repr_sum_self]

end M3tBasis

section M3tReindex

variable {G : Type u} [Group G] {p : ℕ} {u : ℕ → G} {d : SimsData} {X : Fin d.n → G}
  {r : ℕ → ℕ}

/-- `SimsGen.lf_reindex`, also recording the reindexed generators: `g' (i, j) = X (fOff r i + j)`. -/
theorem SimsGen.m3t_reindex [Finite G] (hp : p.Prime) (hS : SimsGen p u d X r) {c : ℕ}
    (hn : d.n = fOff r c) (h2 : 2 < c) (r' : Fin c → ℕ) (hr : ∀ i : Fin c, r i.val = r' i)
    (a' : SimsIdx c r' → ℕ) (ha : ∀ k : SimsIdx c r', a' k = brA d (fOff r k.1.val + k.2.val)) :
    ∃ (g' : SimsIdx c r' → G) (S : SimsGenSet p a' g'),
      (∀ (i : Fin c) (j v : Fin (r' i)), (S.powerWords ⟨i, j⟩ ⟨i, v⟩).val =
        brB d (fOff r i.val + j.val) (fOff r i.val + v.val)) ∧
      (∀ (j k : Fin (r' (lfI0 h2))) (v : Fin (r' (lfI1 h2))), j < k →
        S.lfLead1 h2 j k v = brCm d (fOff r 0 + j.val) (fOff r 0 + k.val) (fOff r 1 + v.val)) ∧
      (∀ k : SimsIdx c r', g' k = simsU d X (fOff r k.1.val + k.2.val)) := by
  have hr' : brR r c = r' := funext hr
  subst hr'
  have ha' : a' = fun k => d.a (hS.brEquiv hn k) :=
    funext fun k => (ha k).trans (hS.brA_brEquiv hn k)
  subst ha'
  refine ⟨fun k => X (hS.brEquiv hn k), hS.toSimsGenSet hp hn, fun i j v => ?_,
    fun j k v hjk => ?_, fun k => ?_⟩
  · exact (hS.brB_eq_powerWords hp hn ⟨i, j⟩ ⟨i, v⟩).symm
  · exact (hS.lf_lead1_eq_brCm hp hn h2 j k hjk v).symm
  · show X (hS.brEquiv hn k) = _
    rw [← hS.val_brEquiv hn k, simsU_val]

end M3tReindex

section M3tTuple

variable {G : Type} [Group G] [Finite G] {p : ℕ} {u : ℕ → G} {d : SimsData} {X : Fin d.n → G}
  {r : ℕ → ℕ}

/-- The matrix tuple of a code (as in `SimsGen.cbt_tuple`), with the bases recorded: `bV` is the
basis of `V` of the weight-1 Sims generators, `bW` the basis of `W` of the weight-2 Sims
generators, and the leading coefficients mod `p` are the matrix tuple of `β_G` in these bases. -/
theorem SimsGen.m3t_tuple [Fact p.Prime] (hp : p.Prime) (hS : SimsGen p u d X r) {m : ℕ}
    (hnm : d.n ≤ m) (hs2 : 2 ≤ d.s) (hsum : ∑ t, d.a t = m) {D : RecData m}
    {B : Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin (p ^ m)}
    {C : Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin (p ^ m)}
    (e : hS.enc hp m hnm hs2 hsum = ⟨D, (B, C)⟩) (h2 : 2 < D.1.val) (hG : IsPGroup p G) :
    ∃ (bV : Basis (Fin (fibRk D (lfI0 h2))) (ZMod p) (Additive (VQ p G)))
      (bW : Basis (Fin (fibRk D (lfI1 h2))) (ZMod p) (Additive (WQ p G)))
      (hw : ∀ v : Fin (fibRk D (lfI1 h2)), simsU d X (fibR D 0 + v.val) ∈ lcs G 1),
      (∀ j : Fin (fibRk D (lfI0 h2)), bV j = Additive.ofMul (piV p G (simsU d X j.val))) ∧
      (∀ v, bW v = Additive.ofMul (piW p G ⟨simsU d X (fibR D 0 + v.val), hw v⟩)) ∧
      cbtTup p (lfPhi1 D h2 C).1 = Alt2.matTuple (lamLin (p := p) (G := G)) bV bW := by
  obtain ⟨cf1, -, cf3, cf4, cf5, cf6, -, -⟩ := hS.lf_code hp hnm hs2 hsum e
  have hn : d.n = fOff r D.1.val := by rw [← cf1]; exact hS.nL_spec.symm
  have hfo : ∀ w ≤ D.1.val, fOff r w = fOff (fibR D) w :=
    fOff_congr (fun w hw => cf3 w (by rw [cf1]; exact hw))
  have f1 := hfo 1 (by omega)
  have e0 : fOff r 0 = 0 := rfl
  have e0' : fOff (fibR D) 0 = 0 := rfl
  have f1r : fOff r 1 = fibR D 0 := by
    rw [fOff_succ, e0, Nat.zero_add]
    exact cf3 0 (by rw [cf1]; omega)
  obtain ⟨g', S, -, hl1, hg'⟩ := hS.m3t_reindex hp hn h2 (fibRk D)
    (fun i => cf3 i.val (by rw [cf1]; exact i.isLt)) (fibAk D) (fun k => by
      show fibA D (fOff (fibR D) k.1.val + k.2.val) = _
      rw [cf4, hfo _ k.1.isLt.le])
  have hg0 : ∀ j : Fin (fibRk D (lfI0 h2)), g' ⟨lfI0 h2, j⟩ = simsU d X j.val := by
    intro j
    rw [hg' ⟨lfI0 h2, j⟩]
    show simsU d X (fOff r 0 + j.val) = _
    rw [e0, Nat.zero_add]
  have hg1 : ∀ v : Fin (fibRk D (lfI1 h2)), g' ⟨lfI1 h2, v⟩ = simsU d X (fibR D 0 + v.val) := by
    intro v
    rw [hg' ⟨lfI1 h2, v⟩]
    show simsU d X (fOff r 1 + v.val) = _
    rw [f1r]
  have hr0 : p ^ fibRk D ⟨0, by omega⟩ * Nat.card (pPhi p G) = Nat.card G := by
    have h := hS.layer_card 0
    rw [cf3 0 (by rw [cf1]; omega), lcs_zero, Subgroup.card_top] at h
    exact h
  have hr1 : p ^ fibRk D ⟨1, by omega⟩ * Nat.card (pN p G) = Nat.card (lcs G 1) := by
    have h := hS.layer_card 1
    rw [cf3 1 (by rw [cf1]; omega)] at h
    exact h
  obtain ⟨bW, hbWv, hbW⟩ := S.m3t_basisW (by omega) hr1
  obtain ⟨bV, hbV⟩ := S.cbt_basisV (by omega) hr0
  have hlead : ∀ j k : Fin (fibRk D (lfI0 h2)), j < k → ∀ v : Fin (fibRk D (lfI1 h2)),
      (lfPhi1 D h2 C).1 j k v = S.lfLead1 h2 j k v := by
    intro j k hjk v
    rw [hl1 j k v hjk]
    show lfCn D C (fOff (fibR D) 0 + j.val) (fOff (fibR D) 0 + k.val)
      (fOff (fibR D) 1 + v.val) = _
    rw [cf5, e0', ← f1, e0]
  have hM := Alt2.simsRk_lamLin_tuple hG bV bW
  have heq : cbtTup p (lfPhi1 D h2 C).1 = Alt2.matTuple (lamLin (p := p) (G := G)) bV bW := by
    refine cbtTupZ_eq_of_alt _ _ hM.1 fun j k hjk v => ?_
    show bW.repr (lamLin (bV j) (bV k)) v = (((lfPhi1 D h2 C).1 j k v : ℕ) : ZMod p)
    rw [hbV j, hbV k, lamLin_mk]
    refine (hbW _ (cw (g' ⟨lfI0 h2, j⟩) (g' ⟨lfI0 h2, k⟩)).2 v).trans ?_
    rw [hlead j k hjk v]
    rfl
  have hw : ∀ v : Fin (fibRk D (lfI1 h2)), simsU d X (fibR D 0 + v.val) ∈ lcs G 1 := by
    intro v
    rw [← hg1 v]
    exact S.mem ⟨lfI1 h2, v⟩
  refine ⟨bV, bW, hw, fun j => ?_, fun v => ?_, heq⟩
  · rw [hbV j]
    show Additive.ofMul (piV p G (g' ⟨lfI0 h2, j⟩)) = _
    rw [hg0 j]
  · rw [hbWv v]
    exact congrArg (fun y : lcs G 1 => Additive.ofMul (piW p G y)) (Subtype.ext (hg1 v))

/-- (149)-(150) at code level: every code of a `p`-group whose recorded core size is its Sims rank
has its commutator array in the stratum of the coordinate image `K` (in the basis `bV`) of the core
centraliser of its core, with `dim K = dim coreCent` and `K ∩ U = 0`. -/
theorem SimsGen.m3t_kc [Fact p.Prime] (hp : p.Prime) (hS : SimsGen p u d X r) {m : ℕ}
    (hnm : d.n ≤ m) (hs2 : 2 ≤ d.s) (hsum : ∑ t, d.a t = m) {D : RecData m}
    {B : Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin (p ^ m)}
    {C : Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin (p ^ m)}
    (e : hS.enc hp m hnm hs2 hsum = ⟨D, (B, C)⟩) (h2 : 2 < D.1.val) (hG : IsPGroup p G)
    (hsr : d.s = simsRank G) :
    ∃ K : Submodule (ZMod p) (Fin (fibRk D (lfI0 h2)) → ZMod p),
      finrank (ZMod p) K = finrank (ZMod p) (Mult3.coreCent (lamLin (p := p) (G := G))
        (Mult3.coreImg (p := p) (fun j : Fin d.s => u j.val))) ∧
      (∀ w ∈ K, (∀ t : Fin (fibRk D (lfI0 h2)), D.2.1.val ≤ t.val → w t = 0) → w = 0) ∧
      m3tKC p D.2.1.val K (cbtTup p (lfPhi1 D h2 C).1) := by
  have : Finite (VQ p G) := Finite.of_surjective _ piV_surjective
  have : Finite (Additive (VQ p G)) := inferInstance
  have : Module.Finite (ZMod p) (Additive (VQ p G)) := inferInstance
  obtain ⟨bV, bW, -, hbV, -, heq⟩ := hS.m3t_tuple hp hnm hs2 hsum e h2 hG
  obtain ⟨-, cf2, -⟩ := hS.lf_code hp hnm hs2 hsum e
  set U := Mult3.coreImg (p := p) (fun j : Fin d.s => u j.val) with hUdef
  set KC := Mult3.coreCent (lamLin (p := p) (G := G)) U with hKCdef
  have hUb : ∀ j : Fin (fibRk D (lfI0 h2)), j.val < D.2.1.val → bV j ∈ U := by
    intro j hj
    have hjs : j.val < d.s := by rw [cf2]; exact hj
    have hjn : j.val < d.n := lt_of_lt_of_le hjs hS.valid.s_le
    rw [hbV j, simsU_of_lt d X hjn, hS.core ⟨j.val, hjn⟩ hjs]
    exact Submodule.subset_span ⟨⟨j.val, hjs⟩, rfl⟩
  have hrange : Set.range (fun j : Fin d.s => u j.val) = u '' Set.Iio d.s := by
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j.val, j.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  have hcore : lcs G 1 ≤ ⁅Subgroup.closure (Set.range (fun j : Fin d.s => u j.val)),
      Subgroup.closure (Set.range (fun j : Fin d.s => u j.val))⁆ ⊔ lcs G 2 := by
    rw [hrange]
    exact hS.lf_hcore
  have hbot := (Mult3.group_coreCent_inf_eq_bot (p := p) hG
    (fun j : Fin d.s => u j.val) hcore hsr).1
  refine ⟨KC.map (bV.equivFun : Additive (VQ p G) ≃ₗ[ZMod p] _).toLinearMap,
    LinearEquiv.finrank_map_eq _ _, fun w hw hout => ?_, fun w hw j hj v => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hw
    have hxU : x ∈ U := by
      have hx' : x = ∑ t, bV.equivFun x t • bV t := (bV.sum_equivFun x).symm
      rw [hx']
      refine Submodule.sum_mem _ fun t _ => ?_
      by_cases ht : D.2.1.val ≤ t.val
      · have h0 : bV.equivFun x t = 0 := hout t ht
        rw [h0, zero_smul]
        exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (hUb t (by omega))
    have hx0 : x ∈ KC ⊓ U := Submodule.mem_inf.mpr ⟨hx, hxU⟩
    rw [hbot, Submodule.mem_bot] at hx0
    rw [hx0, map_zero]
  · obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hw
    have key : ∀ y : Additive (VQ p G), bW.repr (lamLin (p := p) (G := G) (bV j) y) v =
        ∑ t, Alt2.matTuple (lamLin (p := p) (G := G)) bV bW v j t * bV.equivFun y t := by
      intro y
      conv_lhs => rw [← bV.sum_equivFun y]
      rw [map_sum, map_sum]
      simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
        smul_eq_mul, Alt2.matTuple]
      exact Finset.sum_congr rfl fun t _ => mul_comm _ _
    rw [heq]
    show ∑ t, Alt2.matTuple (lamLin (p := p) (G := G)) bV bW v j t * bV.equivFun x t = 0
    rw [← key x]
    have h0 : lamLin (p := p) (G := G) x (bV j) = 0 :=
      (Mult3.mem_coreCent.mp hx) _ (hUb j hj)
    rw [Mult3.skew_of_alt _ Mult3.lamLin_alt (bV j) x, h0, neg_zero, map_zero,
      Finsupp.coe_zero, Pi.zero_apply]

end M3tTuple

/-! ### The strata of all realised pairs, and the code-level membership -/

section M3tStrat

variable {p : ℕ}

/-- The realised pairs `(B, C)` with recorded data `D` whose commutator array lies in the stratum
of some `K` with `dim K = k` and `K ∩ U = 0`. -/
def m3tE {m : ℕ} (hp : p.Prime) (T : Set FiniteGrp.{0}) (D : RecData m) (h2 : 2 < D.1.val)
    (k : ℕ) :
    Set ((Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin (p ^ m)) ×
      (Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin (p ^ m))) :=
  {y | y.1 ∈ realizedB hp T D ∧ ∃ K : Submodule (ZMod p) (Fin (fibRk D (lfI0 h2)) → ZMod p),
    finrank (ZMod p) K = k ∧
    (∀ w ∈ K, (∀ t : Fin (fibRk D (lfI0 h2)), D.2.1.val ≤ t.val → w t = 0) → w = 0) ∧
    y.2 ∈ m3tRealizedCBK hp T D h2 y.1 K}

lemma m3t_ncard_biUnion_le {ι α : Type*} [DecidableEq ι] (I : Finset ι) (S : ι → Set α) :
    (⋃ i ∈ I, S i).ncard ≤ ∑ i ∈ I, (S i).ncard := by
  refine Finset.induction_on I ?_ ?_
  · simp
  · intro a J ha ih
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- The stratified count of the realised pairs (Remark 6.4, Proposition 13.2 with Lemma 2.7 (i)
and Theorem 3.1): for fixed recorded data `D` with three layers and fixed `k`,
`#E_k · p ^ (s k r2) ≤ p ^ PW(D) · 2 ^ r1 p ^ (k (r1 - k)) · (term-A bound of
lf_realizedCB_ncard_le)`. -/
theorem m3t_strat_ncard_le {m : ℕ} [Fact p.Prime] (hp : p.Prime) (T : Set FiniteGrp.{0})
    (D : RecData m) (h2 : 2 < D.1.val) (h3 : D.1.val = 3) (k : ℕ) :
    (m3tE hp T D h2 k).ncard * p ^ (D.2.1.val * k * fibRk D (lfI1 h2)) ≤
      p ^ pwBound2 (fibAk D) * (2 ^ fibRk D (lfI0 h2) * p ^ (k * (fibRk D (lfI0 h2) - k))) *
      ((∑ β ∈ (Finset.range (min (∑ v, fibAk D ⟨lfI1 h2, v⟩)
          (∑ v, fibAk D ⟨lfI2 h2, v⟩) + 1)).filter
          (fun β => (∑ v, fibAk D ⟨lfI2 h2, v⟩) ≤ D.2.1.val * β),
        p ^ (D.2.1.val * (β * (fibRk D (lfI1 h2) + (∑ v, fibAk D ⟨lfI2 h2, v⟩) + 1 - β))) *
          p ^ (((fibRk D (lfI0 h2)).choose 2 - fibRk D (lfI1 h2)) *
              (∑ v, fibAk D ⟨lfI1 h2, v⟩) - (fibRk D (lfI0 h2) - D.2.1.val).choose 2 * β)) *
        p ^ (((fibRk D (lfI0 h2)).choose 2 - fibRk D (lfI1 h2)) *
          ∑ v, fibAk D ⟨lfI2 h2, v⟩)) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite (Submodule (ZMod p) (Fin (fibRk D (lfI0 h2)) → ZMod p)) := m3t_finite_submodule
  set R := (∑ β ∈ (Finset.range (min (∑ v, fibAk D ⟨lfI1 h2, v⟩)
          (∑ v, fibAk D ⟨lfI2 h2, v⟩) + 1)).filter
          (fun β => (∑ v, fibAk D ⟨lfI2 h2, v⟩) ≤ D.2.1.val * β),
        p ^ (D.2.1.val * (β * (fibRk D (lfI1 h2) + (∑ v, fibAk D ⟨lfI2 h2, v⟩) + 1 - β))) *
          p ^ (((fibRk D (lfI0 h2)).choose 2 - fibRk D (lfI1 h2)) *
              (∑ v, fibAk D ⟨lfI1 h2, v⟩) - (fibRk D (lfI0 h2) - D.2.1.val).choose 2 * β)) *
        p ^ (((fibRk D (lfI0 h2)).choose 2 - fibRk D (lfI1 h2)) *
          ∑ v, fibAk D ⟨lfI2 h2, v⟩) with hR
  set Gr : Set (Submodule (ZMod p) (Fin (fibRk D (lfI0 h2)) → ZMod p)) :=
    {K | finrank (ZMod p) K = k ∧
      ∀ w ∈ K, (∀ t : Fin (fibRk D (lfI0 h2)), D.2.1.val ≤ t.val → w t = 0) → w = 0} with hGr
  set IB := (Set.toFinite (realizedB hp T D)).toFinset with hIB
  set IK := (Set.toFinite Gr).toFinset with hIK
  have hsub : m3tE hp T D h2 k ⊆ ⋃ B ∈ IB, ⋃ K ∈ IK,
      (({B} : Set _) ×ˢ m3tRealizedCBK hp T D h2 B K) := by
    rintro ⟨B, C⟩ ⟨hB, K, hKk, hK, hC⟩
    refine Set.mem_iUnion₂.mpr ⟨B, (Set.toFinite _).mem_toFinset.mpr hB, ?_⟩
    exact Set.mem_iUnion₂.mpr ⟨K, (Set.toFinite _).mem_toFinset.mpr ⟨hKk, hK⟩,
      Set.mk_mem_prod rfl hC⟩
  have hKb : ∀ B, ∀ K ∈ IK, (m3tRealizedCBK hp T D h2 B K).ncard *
      p ^ (D.2.1.val * k * fibRk D (lfI1 h2)) ≤ R := fun B K hK => by
    obtain ⟨hKk, hK'⟩ := (Set.toFinite _).mem_toFinset.mp hK
    have h := m3t_realizedCBK_ncard_le hp T D h2 h3 B K hK'
    rwa [hKk] at h
  have hGrc : IK.card ≤ 2 ^ fibRk D (lfI0 h2) * p ^ (k * (fibRk D (lfI0 h2) - k)) := by
    have h := Alt2.ncard_grass_le_pivot (F := ZMod p) (n := fibRk D (lfI0 h2)) k
    rw [Nat.card_zmod] at h
    calc IK.card = Gr.ncard := (Set.ncard_eq_toFinset_card Gr (Set.toFinite Gr)).symm
      _ ≤ _ := Set.ncard_le_ncard (fun K hK => hK.1) (Set.toFinite _)
      _ ≤ _ := h
  have hIB' : IB.card ≤ p ^ pwBound2 (fibAk D) := by
    calc IB.card = (realizedB hp T D).ncard :=
          (Set.ncard_eq_toFinset_card _ (Set.toFinite (realizedB hp T D))).symm
      _ ≤ _ := (ncard_realizedB_le hp T D).trans
            (liqiao_thm_3_1 (p := p) D.1.val (fibRk D) (fibAk D) (fibAk_pos D))
  calc (m3tE hp T D h2 k).ncard * p ^ (D.2.1.val * k * fibRk D (lfI1 h2))
      ≤ (∑ B ∈ IB, ∑ K ∈ IK, (m3tRealizedCBK hp T D h2 B K).ncard) *
          p ^ (D.2.1.val * k * fibRk D (lfI1 h2)) := by
        refine Nat.mul_le_mul_right _ ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_)
        refine (m3t_ncard_biUnion_le IB _).trans (Finset.sum_le_sum fun B _ => ?_)
        refine (m3t_ncard_biUnion_le IK _).trans (Finset.sum_le_sum fun K _ => ?_)
        exact le_of_eq (by rw [Set.ncard_prod, Set.ncard_singleton, Nat.one_mul])
    _ = ∑ B ∈ IB, ∑ K ∈ IK, (m3tRealizedCBK hp T D h2 B K).ncard *
          p ^ (D.2.1.val * k * fibRk D (lfI1 h2)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun B _ => Finset.sum_mul _ _ _
    _ ≤ ∑ _B ∈ IB, ∑ _K ∈ IK, R :=
        Finset.sum_le_sum fun B _ => Finset.sum_le_sum fun K hK => hKb B K hK
    _ = IB.card * (IK.card * R) := by
        rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    _ ≤ p ^ pwBound2 (fibAk D) * ((2 ^ fibRk D (lfI0 h2) * p ^ (k * (fibRk D (lfI0 h2) - k))) *
          R) := Nat.mul_le_mul hIB' (Nat.mul_le_mul_right _ hGrc)
    _ = _ := by ring

/-- Every code of a group of `T` (with `simsRank G = D.2.1.val`) lies in the stratum set
`m3tE hp T D h2 k` for `k` the dimension of the core centraliser of its core. -/
theorem SimsGen.m3t_code_mem_E {m : ℕ} [Fact p.Prime] (hp : p.Prime) (T : Set FiniteGrp.{0})
    {G : FiniteGrp.{0}} (hGT : G ∈ T) (hG : IsPGroup p G) {u : ℕ → G} {d : SimsData}
    {X : Fin d.n → G} {r : ℕ → ℕ} (hS : SimsGen p u d X r)
    (hnm : d.n ≤ m) (hs2 : 2 ≤ d.s) (hsum : ∑ t, d.a t = m) {D : RecData m}
    {B : Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin (p ^ m)}
    {C : Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin (p ^ m)}
    (e : hS.enc hp m hnm hs2 hsum = ⟨D, (B, C)⟩) (h2 : 2 < D.1.val)
    (hsr : simsRank G = D.2.1.val) :
    (B, C) ∈ m3tE hp T D h2 (finrank (ZMod p) (Mult3.coreCent (lamLin (p := p) (G := G))
        (Mult3.coreImg (p := p) (fun j : Fin d.s => u j.val)))) := by
  obtain ⟨-, cf2, -⟩ := hS.lf_code hp hnm hs2 hsum e
  have hcode : SimsCode hp m G (⟨D, (B, C)⟩ : FullData p m) := ⟨u, d, X, r, hS, hnm, hs2, hsum, e⟩
  obtain ⟨K, hKk, hK, hkc⟩ := hS.m3t_kc hp hnm hs2 hsum e h2 hG (cf2.trans hsr.symm)
  exact ⟨⟨G, hGT, C, hcode⟩, K, hKk, hK, ⟨G, hGT, hcode⟩, hkc⟩

end M3tStrat

/-! ### Proposition 13.1 on codes: the transport and the multiplicity -/

section M3tMult

variable {p : ℕ}

/-- Transport of Proposition 13.1: two codes of the same `p`-group with the same recorded data,
the same commutator array and the same weight-2 generators have the same values of `β_G` on
corresponding weight-1 generators. -/
theorem m3t_lamLin_eq_of_code [Fact p.Prime] (hp : p.Prime) {G : Type} [Group G] [Finite G]
    (hG : IsPGroup p G) {u₁ : ℕ → G} {d₁ : SimsData} {X₁ : Fin d₁.n → G} {r₁ : ℕ → ℕ}
    {u₂ : ℕ → G} {d₂ : SimsData} {X₂ : Fin d₂.n → G} {r₂ : ℕ → ℕ}
    (hS₁ : SimsGen p u₁ d₁ X₁ r₁) (hS₂ : SimsGen p u₂ d₂ X₂ r₂) {m : ℕ}
    (hnm₁ : d₁.n ≤ m) (hs₁ : 2 ≤ d₁.s) (hsum₁ : ∑ t, d₁.a t = m)
    (hnm₂ : d₂.n ≤ m) (hs₂ : 2 ≤ d₂.s) (hsum₂ : ∑ t, d₂.a t = m) {D : RecData m}
    {B₁ B₂ : Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin (p ^ m)}
    {C : Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin (p ^ m)}
    (e₁ : hS₁.enc hp m hnm₁ hs₁ hsum₁ = ⟨D, (B₁, C)⟩)
    (e₂ : hS₂.enc hp m hnm₂ hs₂ hsum₂ = ⟨D, (B₂, C)⟩) (h2 : 2 < D.1.val)
    (hW : ∀ v < fibR D 1, simsU d₁ X₁ (fibR D 0 + v) = simsU d₂ X₂ (fibR D 0 + v))
    {j t : ℕ} (hj : j < fibR D 0) (ht : t < fibR D 0) :
    lamLin (p := p) (G := G) (Additive.ofMul (piV p G (simsU d₁ X₁ j)))
        (Additive.ofMul (piV p G (simsU d₁ X₁ t))) =
      lamLin (p := p) (G := G) (Additive.ofMul (piV p G (simsU d₂ X₂ j)))
        (Additive.ofMul (piV p G (simsU d₂ X₂ t))) := by
  obtain ⟨bV₁, bW₁, hw₁, hbV₁, hbW₁, heq₁⟩ := hS₁.m3t_tuple hp hnm₁ hs₁ hsum₁ e₁ h2 hG
  obtain ⟨bV₂, bW₂, hw₂, hbV₂, hbW₂, heq₂⟩ := hS₂.m3t_tuple hp hnm₂ hs₂ hsum₂ e₂ h2 hG
  have hbW : ∀ v, bW₁ v = bW₂ v := by
    intro v
    rw [hbW₁ v, hbW₂ v]
    exact congrArg (fun y : lcs G 1 => Additive.ofMul (piW p G y))
      (Subtype.ext (hW v.val v.isLt))
  let jj : Fin (fibRk D (lfI0 h2)) := ⟨j, hj⟩
  let tt : Fin (fibRk D (lfI0 h2)) := ⟨t, ht⟩
  have h1 : lamLin (p := p) (G := G) (bV₁ jj) (bV₁ tt) =
      ∑ v, cbtTup p (lfPhi1 D h2 C).1 v jj tt • bW₁ v := by
    rw [heq₁]
    exact (bW₁.sum_repr _).symm
  have h2' : lamLin (p := p) (G := G) (bV₂ jj) (bV₂ tt) =
      ∑ v, cbtTup p (lfPhi1 D h2 C).1 v jj tt • bW₂ v := by
    rw [heq₂]
    exact (bW₂.sum_repr _).symm
  have e1 : bV₁ jj = Additive.ofMul (piV p G (simsU d₁ X₁ j)) := hbV₁ jj
  have e2 : bV₁ tt = Additive.ofMul (piV p G (simsU d₁ X₁ t)) := hbV₁ tt
  have e3 : bV₂ jj = Additive.ofMul (piV p G (simsU d₂ X₂ j)) := hbV₂ jj
  have e4 : bV₂ tt = Additive.ofMul (piV p G (simsU d₂ X₂ t)) := hbV₂ tt
  rw [e1, e2] at h1
  rw [e3, e4] at h2'
  rw [h1, h2']
  exact Finset.sum_congr rfl fun v _ => by rw [hbW v]

/-- Proposition 13.1 on codes (the multiplicity): a family of codes of one `p`-group, indexed by the
ordered bases `x` of a subspace `Z ≤ V`, with common recorded data `D`, common core `u`, common
weight-2 generators `y`, and free weight-1 generators at positions `z0 + l` lifting `x l`, produces
at least `p ^ (z (z - 1) - z dim K)` distinct array pairs (`z = dim Z`, `K` the core centraliser of
`u`). -/
theorem m3t_mult_count [Fact p.Prime] (hp : p.Prime) {G : Type} [Group G] [Finite G]
    (hG : IsPGroup p G) {m : ℕ} (D : RecData m) (h2 : 2 < D.1.val) {s : ℕ} (u : Fin s → G)
    (hs : s ≤ fibR D 0) (Z : Submodule (ZMod p) (Additive (VQ p G))) (z0 : ℕ)
    (hz0 : z0 + finrank (ZMod p) Z ≤ fibR D 0) (y : ℕ → G)
    (F : {x : Fin (finrank (ZMod p) Z) → Z // LinearIndependent (ZMod p) x} →
      (Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin (p ^ m)) ×
        (Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin (p ^ m)))
    (hF : ∀ x, ∃ (u' : ℕ → G) (d : SimsData) (X : Fin d.n → G) (r : ℕ → ℕ)
      (hS : SimsGen p u' d X r) (hnm : d.n ≤ m) (hs2 : 2 ≤ d.s) (hsum : ∑ t, d.a t = m),
      hS.enc hp m hnm hs2 hsum = ⟨D, F x⟩ ∧ (∀ j : Fin s, simsU d X j.val = u j) ∧
      (∀ l : Fin (finrank (ZMod p) Z),
        Additive.ofMul (piV p G (simsU d X (z0 + l.val))) = ((x.1 l : Z) : Additive (VQ p G))) ∧
      ∀ v < fibR D 1, simsU d X (fibR D 0 + v) = y v) :
    Nat.card (ZMod p) ^ (finrank (ZMod p) Z * (finrank (ZMod p) Z - 1)) ≤
      Nat.card (Set.range F) * Nat.card (ZMod p) ^ (finrank (ZMod p) Z *
        finrank (ZMod p) (Mult3.coreCent (lamLin (p := p) (G := G)) (Mult3.coreImg (p := p) u))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite (VQ p G) := Finite.of_surjective _ piV_surjective
  have : Finite (Additive (VQ p G)) := inferInstance
  have : Module.Finite (ZMod p) (Additive (VQ p G)) := inferInstance
  have hpc := Mult3.prop_13_1_count (lamLin (p := p) (G := G)) Mult3.lamLin_alt
    (fun j => Additive.ofMul (piV p G (u j))) Z
  refine hpc.trans (Nat.mul_le_mul_right _ ?_)
  set R := fun x : {x : Fin (finrank (ZMod p) Z) → Z // LinearIndependent (ZMod p) x} =>
    Mult3.coreRow (lamLin (p := p) (G := G)) (fun j => Additive.ofMul (piV p G (u j)))
      (fun l => (x.1 l : Additive (VQ p G))) with hRdef
  have hRF : ∀ x x', F x = F x' → R x = R x' := by
    intro x x' hxx
    obtain ⟨u1, d1, X1, r1', hS1, hnm1, hs21, hsum1, e1, hc1, hz1, hw1⟩ := hF x
    obtain ⟨u2, d2, X2, r2', hS2, hnm2, hs22, hsum2, e2, hc2, hz2, hw2⟩ := hF x'
    rw [hxx] at e1
    funext l j
    show lamLin (p := p) (G := G) (Additive.ofMul (piV p G (u j))) (x.1 l : Additive (VQ p G)) =
      lamLin (p := p) (G := G) (Additive.ofMul (piV p G (u j))) (x'.1 l : Additive (VQ p G))
    conv_lhs => rw [← hz1 l, ← hc1 j]
    conv_rhs => rw [← hz2 l, ← hc2 j]
    exact m3t_lamLin_eq_of_code hp hG hS1 hS2 hnm1 hs21 hsum1 hnm2 hs22 hsum2
      (B₁ := (F x').1) (B₂ := (F x').1) (C := (F x').2) e1 e2 h2
      (fun v hv => (hw1 v hv).trans (hw2 v hv).symm) (by have := j.isLt; omega)
      (by have := l.isLt; omega)
  let g : Set.range F → Set.range R := fun yy => ⟨R (Classical.choose yy.2), _, rfl⟩
  have hg : Function.Surjective g := by
    rintro ⟨_, x, rfl⟩
    refine ⟨⟨F x, x, rfl⟩, Subtype.ext ?_⟩
    exact hRF _ _ (Classical.choose_spec (⟨x, rfl⟩ : ∃ x', F x' = F x))
  exact Nat.card_le_card_of_surjective g hg

end M3tMult

/-! ### The division step of Corollary 14.1 on codes -/

section M3tDiv

variable {p : ℕ}

/-- The division step of Corollary 14.1 with Proposition 2.4 (`simsCode_rigid`): if every group
of `T` has at least `M` array pairs in `E` that are codes of it with recorded data `D`, then
`#classes(T) · M ≤ #E`. -/
theorem m3t_classes_mul_le {m : ℕ} (hp : p.Prime) (T : Set FiniteGrp.{0}) (D : RecData m)
    (E : Set ((Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin (p ^ m)) ×
      (Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin (p ^ m)))) (M : ℕ)
    (hT : ∀ G ∈ T, ∃ P ⊆ E, M ≤ P.ncard ∧
      ∀ y ∈ P, SimsCode hp m G (⟨D, y⟩ : FullData p m)) :
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' T).ncard * M ≤ E.ncard := by
  classical
  rcases T.eq_empty_or_nonempty with hT0 | ⟨G0, -⟩
  · rw [hT0, Set.image_empty, Set.ncard_empty, Nat.zero_mul]
    exact Nat.zero_le _
  have : Nonempty FiniteGrp.{0} := ⟨G0⟩
  set Q := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' T with hQdef
  rcases Q.finite_or_infinite with hQf | hQi
  swap
  · rw [hQi.ncard, Nat.zero_mul]
    exact Nat.zero_le _
  have hsel : ∀ q ∈ Q, ∃ G ∈ T, Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) G = q :=
    fun q hq => hq
  choose! Gs hGsT hGsq using hsel
  have hP : ∀ q ∈ Q, ∃ P ⊆ E, M ≤ P.ncard ∧ ∀ y ∈ P, SimsCode hp m (Gs q) (⟨D, y⟩ : FullData p m) :=
    fun q hq => hT (Gs q) (hGsT q hq)
  choose! Ps hPE hPM hPc using hP
  have h := Mult3.cor_14_1_div hQf.toFinset (fun q => (Set.toFinite (Ps q)).toFinset)
    (fun q hq q' hq' hne => by
      rw [Finset.disjoint_left]
      intro y hy hy'
      apply hne
      have hq1 := hQf.mem_toFinset.mp hq
      have hq2 := hQf.mem_toFinset.mp hq'
      obtain ⟨e⟩ := simsCode_rigid hp (hPc q hq1 y ((Set.toFinite _).mem_toFinset.mp hy))
        (hPc q' hq2 y ((Set.toFinite _).mem_toFinset.mp hy'))
      rw [← hGsq q hq1, ← hGsq q' hq2]
      exact Quotient.sound ⟨CategoryTheory.InducedCategory.isoMk (MulEquiv.toGrpIso e)⟩)
    (Set.toFinite E).toFinset
    (fun q hq => by
      intro y hy
      exact (Set.toFinite E).mem_toFinset.mpr
        (hPE q (hQf.mem_toFinset.mp hq) ((Set.toFinite _).mem_toFinset.mp hy)))
    M (fun q hq => by
      rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      exact hPM q (hQf.mem_toFinset.mp hq))
  rwa [← Set.ncard_eq_toFinset_card _ hQf, ← Set.ncard_eq_toFinset_card _ (Set.toFinite E)] at h

end M3tDiv


/-! ### The family `S_Z0` of (148): Sims codes with a prescribed completion of the core -/

section M3tFamily

variable {G : Type u} [Group G]

/-- Above layer `0`, the layer construction only sees the core part `x_0, ..., x_{s-1}` of
layer `0`. -/
theorem m3t_sLay_congr (p s : ℕ) (u : ℕ → G) {L0 L0' : SLay G} (hs : 0 < s)
    (h : ∀ a < s, L0.x a = L0'.x a) (w : ℕ) :
    sLay p s u L0 (w + 1) = sLay p s u L0' (w + 1) := by
  induction w with
  | zero =>
    show sLay p s u L0 1 = sLay p s u L0' 1
    rw [sLay_one, sLay_one]
    have hc : cVal s u 0 L0 = cVal s u 0 L0' := by
      funext j
      unfold cVal
      have e1 : cPar s 0 j = j % s := cPar_zero
      rw [e1, h (j % s) (Nat.mod_lt _ hs)]
      by_cases hc : j % s < cCor s 0 j <;> simp [hc]
    rw [hc, cN_zero, cN_zero]
  | succ w ih =>
    rw [sLay_succ p s u L0 (w + 1), sLay_succ p s u L0' (w + 1), ih]

/-- `sims_gen_of_core` with an arbitrary layer `0` (a completion `L0` of the core modulo
`Φ(G)`), also recording the positions of layers `0` and `1`. -/
theorem m3t_sims_gen_of_L0 [Finite G] {p m : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ m)
    {s : ℕ} (hs : 2 ≤ s) (u : ℕ → G) (hstrict : StrictChainN (pN p G) u s)
    (hW : WkN (pN p G) u s = lcs G 1) (L0 : SLay G) (hx0 : ∀ a < s, L0.x a = u a)
    (hr0 : s ≤ L0.r) (hgen0 : Subgroup.closure (L0.x '' Set.Iio L0.r) = ⊤)
    (hind0 : ∀ i < L0.r, L0.x i ∉ Subgroup.closure (L0.x '' Set.Iio i) ⊔ pPhi p G) :
    ∃ (d : SimsData) (X : Fin d.n → G) (r : ℕ → ℕ), d.s = s ∧ d.n ≤ m ∧ ∑ t, d.a t = m ∧
      r 0 = L0.r ∧ r 1 = (sLay p s u L0 1).r ∧ SimsGen p u d X r ∧
      (∀ i < L0.r, simsU d X i = L0.x i) ∧
      (∀ v < (sLay p s u L0 1).r, simsU d X (L0.r + v) = (sLay p s u L0 1).x v) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p G := IsPGroup.of_card hG
  have : Group.IsNilpotent G := hpg.isNilpotent
  have hs0 : 0 < s := by omega
  have hcore := core_lieE hp hG hW
  have hU := sLay_lcs p s u L0 hp hG hs0 hx0 (by rw [hgen0, top_sup_eq]) hcore hr0
  obtain ⟨N, hN⟩ : ∃ N, lcs G N = ⊥ := Subgroup.nilpotent_iff_lowerCentralSeries.mp inferInstance
  have hL : lcs G (N + 1 + 1) = ⊥ :=
    le_bot_iff.mp (hN ▸ lcs_antitone (D := G) (show N ≤ N + 1 + 1 by omega))
  have Hind : ∀ w i, i < (sLay p s u L0 w).r → (sLay p s u L0 w).x i ∉
      Subgroup.closure ((sLay p s u L0 w).x '' Set.Iio i) ⊔ layK p G w := by
    intro w i hi
    rcases w with _ | w
    · exact hind0 i hi
    · exact sLay_indep p s u L0 w hi
  have Heq : ∀ w, Subgroup.closure ((sLay p s u L0 w).x '' Set.Iio (sLay p s u L0 w).r) ⊔
      layK p G w = lcs G w := by
    intro w
    rcases w with _ | w
    · show Subgroup.closure (L0.x '' Set.Iio L0.r) ⊔ pPhi p G = lcs G 0
      rw [hgen0, top_sup_eq, lcs_zero]
    · apply le_antisymm
      · refine sup_le ?_ (layK_le_lcs p w)
        rw [Subgroup.closure_le]
        rintro _ ⟨i, -, rfl⟩
        exact sLay_mem p s u L0 (w + 1) i
      · exact (hU w).trans (sup_le_sup_left (lcs_succ_le_layK p (w + 1)) _)
  have Hcard : ∀ w, p ^ (sLay p s u L0 w).r * Nat.card (layK p G w) = Nat.card (lcs G w) := by
    intro w
    have hmem : ∀ i, (sLay p s u L0 w).x i ∈ lcs G w := fun i => sLay_mem p s u L0 w i
    have hN' : ∀ j, (Subgroup.closure ((sLay p s u L0 w).x '' Set.Iio j) ⊔
        layK p G w).Normal :=
      fun j => layK_normal_sup p w _ (by rintro _ ⟨i, -, rfl⟩; exact hmem i)
    have h1 := card_growth hp hG (layK p G w) (v := (sLay p s u L0 w).x) (sLay p s u L0 w).r
      (fun k hk => Hind w k hk)
    have h2 := card_closure_sup_le_of hp.pos (layK p G w) (sLay p s u L0 w).x hN'
      (fun j => pow_mem_layK p w _ (hmem j)) (sLay p s u L0 w).r
    rw [Heq w] at h1 h2
    exact le_antisymm h1 h2
  have Hpa : ∀ w i, i < (sLay p s u L0 (w + 1)).r →
      (sLay p s u L0 (w + 1)).par i < (sLay p s u L0 w).r :=
    fun w i hi => (sLay_gen p s u L0 hs0 hr0 w hi).1
  have Hco : ∀ w i, i < (sLay p s u L0 (w + 1)).r → (sLay p s u L0 (w + 1)).cor i < s :=
    fun w i hi => (sLay_gen p s u L0 hs0 hr0 w hi).2.1
  have H1 : ∀ i, i < (sLay p s u L0 1).r → (sLay p s u L0 1).par i < (sLay p s u L0 1).cor i :=
    fun i hi => (sLay_gen p s u L0 hs0 hr0 0 hi).2.2.1 rfl
  have Hx : ∀ w i, i < (sLay p s u L0 (w + 1)).r → (sLay p s u L0 (w + 1)).x i =
      ⁅(sLay p s u L0 w).x ((sLay p s u L0 (w + 1)).par i),
        (sLay p s u L0 0).x ((sLay p s u L0 (w + 1)).cor i)⁆ := by
    intro w i hi
    obtain ⟨-, hc, -, he⟩ := sLay_gen p s u L0 hs0 hr0 w hi
    have e0 : (sLay p s u L0 0).x ((sLay p s u L0 (w + 1)).cor i) =
        u ((sLay p s u L0 (w + 1)).cor i) := hx0 _ hc
    rw [e0]
    exact he
  have HS1 : ∀ k ≤ s, ∀ a b, a < b → b < k → ⁅u a, u b⁆ ∈
      Subgroup.closure ((sLay p s u L0 1).x ''
        {i | i < (sLay p s u L0 1).r ∧ (sLay p s u L0 1).cor i < k}) ⊔ pN p G :=
    fun k hk a b hab hb => sLay_span_one p s u L0 hs0 hx0 hk hab hb
  have Hmono : ∀ i i', i ≤ i' → i' < (sLay p s u L0 1).r →
      (sLay p s u L0 1).cor i ≤ (sLay p s u L0 1).cor i' :=
    fun i i' h hi' => sLay_one_cor_mono p s u L0 h hi'
  have Hinj : ∀ i i', i < (sLay p s u L0 1).r → i' < (sLay p s u L0 1).r →
      (sLay p s u L0 1).par i = (sLay p s u L0 1).par i' →
      (sLay p s u L0 1).cor i = (sLay p s u L0 1).cor i' → i = i' :=
    fun i i' hi hi' hp' hc => sLay_one_inj p s u L0 hi hi' hp' hc
  have Hw3 : ∀ i, i < (sLay p s u L0 2).r →
      (sLay p s u L0 2).cor i ≤ (sLay p s u L0 1).cor ((sLay p s u L0 2).par i) :=
    fun i hi => sLay_w3 p s u L0 hi
  obtain ⟨d, X, hds, hspec, hpos⟩ := flat_final (L := N + 1)
    (r := fun w => (sLay p s u L0 w).r) (xs := fun w i => (sLay p s u L0 w).x i)
    (pa := fun w i => (sLay p s u L0 w).par i) (co := fun w i => (sLay p s u L0 w).cor i)
    hp hG u hr0 Hpa Hco H1 Hx hx0 hgen0 (fun w _ => hU w) hL (by omega) Hind
    (fun w _ => Hcard w) HS1 Hmono Hinj hstrict Hw3
  have hsum : ∑ t, d.a t = m := by
    have h1 := hspec.realizes.card
    rw [hG] at h1
    exact (Nat.pow_right_injective hp.two_le h1).symm
  refine ⟨d, X, fLen (N + 1) (fun w => (sLay p s u L0 w).r), hds, ?_, hsum, ?_, ?_, hspec, ?_, ?_⟩
  · rw [← hsum]
    exact hspec.n_le_sum
  · exact fLen_of_le (Nat.zero_le _)
  · exact fLen_of_le (by omega)
  · intro i hi
    have h := hpos 0 i (Nat.zero_le _) hi
    have e : ∀ q : ℕ → ℕ, fOff q 0 + i = i := fun q => Nat.zero_add i
    rw [e] at h
    exact h
  · intro v hv
    have h := hpos 1 v (by omega) hv
    rw [fOff_one] at h
    exact h

/-- Layer `0` with a prescribed completion of the core: `u_0, ..., u_{s-1}, y_0, ..., y_{z-1}`. -/
def m3tL0 (s z : ℕ) (u y : ℕ → G) : SLay G where
  r := s + z
  x := fun i => if i < s then u i else y (i - s)
  par := id
  cor := id

lemma m3tL0_x_lt {s z : ℕ} {u y : ℕ → G} {i : ℕ} (h : i < s) : (m3tL0 s z u y).x i = u i :=
  if_pos h

lemma m3tL0_x_add {s z : ℕ} {u y : ℕ → G} (l : ℕ) : (m3tL0 s z u y).x (s + l) = y l := by
  show (if s + l < s then u (s + l) else y (s + l - s)) = y l
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

/-- The completed layer `0` generates `G` and is independent modulo `Φ(G)`: the core images span
`U`, the `y_l` lift a basis of a complement `Z` of `U` in `V`. -/
theorem m3tL0_props [Finite G] {p : ℕ} [Fact p.Prime] (hpg : IsPGroup p G) {s : ℕ} (u : ℕ → G)
    (hind : ∀ k < s, u k ∉ Subgroup.closure (u '' Set.Iio k) ⊔ pPhi p G)
    (Z : Submodule (ZMod p) (Additive (VQ p G)))
    (hZ : Z ⊓ Mult3.coreImg (p := p) (fun j : Fin s => u j.val) = ⊥)
    (hZtop : Z ⊔ Mult3.coreImg (p := p) (fun j : Fin s => u j.val) = ⊤)
    (z : ℕ) (hz : finrank (ZMod p) Z = z) (x : Fin z → Z) (hx : LinearIndependent (ZMod p) x)
    (y : ℕ → G)
    (hy : ∀ l (hl : l < z), Additive.ofMul (piV p G (y l)) = ((x ⟨l, hl⟩ : Z) : Additive (VQ p G))) :
    Subgroup.closure ((m3tL0 s z u y).x '' Set.Iio (m3tL0 s z u y).r) = ⊤ ∧
      ∀ i < (m3tL0 s z u y).r, (m3tL0 s z u y).x i ∉
        Subgroup.closure ((m3tL0 s z u y).x '' Set.Iio i) ⊔ pPhi p G := by
  have : Finite (VQ p G) := Finite.of_surjective _ piV_surjective
  have : Finite (Additive (VQ p G)) := inferInstance
  have : Module.Finite (ZMod p) (Additive (VQ p G)) := inferInstance
  have hpker : ∀ g ∈ pPhi p G, Additive.ofMul (piV p G g) = 0 := by
    intro g hg
    have h : g ∈ (piV p G).ker := by rw [ker_piV]; exact hg
    rw [MonoidHom.mem_ker.mp h]
    rfl
  constructor
  · apply closure_eq_top_of_sup_frattini
    rw [frattini_eq_pPhi hpg, eq_top_iff]
    intro g _
    have hUle : Mult3.coreImg (p := p) (fun j : Fin s => u j.val) ≤ Mult3.imgSub (p := p)
        (Subgroup.closure ((m3tL0 s z u y).x '' Set.Iio (m3tL0 s z u y).r)) := by
      unfold Mult3.coreImg
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine Mult3.mem_imgSub.mpr ⟨u j.val, Subgroup.subset_closure ⟨j.val, ?_, m3tL0_x_lt j.isLt⟩,
        rfl⟩
      show j.val < s + z
      have := j.isLt
      omega
    have hspan : Submodule.span (ZMod p) (Set.range x) = ⊤ :=
      hx.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hz])
    have hZle : Z ≤ Mult3.imgSub (p := p)
        (Subgroup.closure ((m3tL0 s z u y).x '' Set.Iio (m3tL0 s z u y).r)) := by
      intro v hv
      have h1 : Submodule.span (ZMod p) (Set.range x) ≤ (Mult3.imgSub (p := p)
          (Subgroup.closure ((m3tL0 s z u y).x '' Set.Iio (m3tL0 s z u y).r))).comap
            Z.subtype := by
        rw [Submodule.span_le]
        rintro _ ⟨l, rfl⟩
        refine Submodule.mem_comap.mpr (Mult3.mem_imgSub.mpr ⟨y l.val,
          Subgroup.subset_closure ⟨s + l.val, ?_, m3tL0_x_add l.val⟩, hy l.val l.isLt⟩)
        show s + l.val < s + z
        have := l.isLt
        omega
      have h2 : (⟨v, hv⟩ : Z) ∈ Submodule.span (ZMod p) (Set.range x) := by
        rw [hspan]
        exact Submodule.mem_top
      exact h1 h2
    have hv : Additive.ofMul (piV p G g) ∈ Mult3.imgSub (p := p)
        (Subgroup.closure ((m3tL0 s z u y).x '' Set.Iio (m3tL0 s z u y).r)) := by
      have h0 : Additive.ofMul (piV p G g) ∈
          Z ⊔ Mult3.coreImg (p := p) (fun j : Fin s => u j.val) := by
        rw [hZtop]
        exact Submodule.mem_top
      exact (sup_le hZle hUle) h0
    obtain ⟨b, hb, hbg⟩ := Mult3.mem_imgSub.mp hv
    have hpe : piV p G g = piV p G b := (congrArg Additive.toMul hbg).symm
    rw [piV_eq_iff] at hpe
    rw [← inv_mul_cancel_right g b]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hpe) (Subgroup.mem_sup_left hb)
  · intro i hi hmem
    have hi' : i < s + z := hi
    by_cases his : i < s
    · have himg : (m3tL0 s z u y).x '' Set.Iio i = u '' Set.Iio i :=
        Set.image_congr (fun j hj => m3tL0_x_lt (lt_trans (Set.mem_Iio.mp hj) his))
      rw [m3tL0_x_lt his, himg] at hmem
      exact hind i his hmem
    · obtain ⟨l, rfl⟩ : ∃ l, i = s + l := ⟨i - s, by omega⟩
      have hl : l < z := by omega
      rw [m3tL0_x_add] at hmem
      obtain ⟨Wv, hWv⟩ : ∃ Wv : Submodule (ZMod p) (Additive (VQ p G)),
          Wv = Mult3.coreImg (p := p) (fun j : Fin s => u j.val) ⊔
            Submodule.span (ZMod p) ((fun l' : Fin z => ((x l' : Z) : Additive (VQ p G))) ''
              {l' | l'.val < l}) := ⟨_, rfl⟩
      have hle : Subgroup.closure ((m3tL0 s z u y).x '' Set.Iio (s + l)) ⊔ pPhi p G ≤
          Alt2.preV (p := p) Wv := by
        refine sup_le ?_ ?_
        · rw [Subgroup.closure_le]
          rintro _ ⟨j, hj, rfl⟩
          have hj' : j < s + l := hj
          show Additive.ofMul (piV p G ((m3tL0 s z u y).x j)) ∈ Wv
          rw [hWv]
          by_cases hjs : j < s
          · rw [m3tL0_x_lt hjs]
            exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨j, hjs⟩, rfl⟩)
          · obtain ⟨l', rfl⟩ : ∃ l', j = s + l' := ⟨j - s, by omega⟩
            have hl' : l' < z := by omega
            rw [m3tL0_x_add, hy l' hl']
            exact Submodule.mem_sup_right (Submodule.subset_span
              ⟨⟨l', hl'⟩, show l' < l by omega, rfl⟩)
        · intro g hg
          show Additive.ofMul (piV p G g) ∈ Wv
          rw [hpker g hg]
          exact Wv.zero_mem
      have h1 : ((x ⟨l, hl⟩ : Z) : Additive (VQ p G)) ∈ Wv := by
        rw [← hy l hl]
        exact hle hmem
      rw [hWv] at h1
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
      have hbZ : b ∈ Z := by
        refine (Submodule.span_le.mpr ?_) hb
        rintro _ ⟨l', -, rfl⟩
        exact (x l').2
      have haZ : a ∈ Z := by
        rw [eq_sub_of_add_eq hab]
        exact Z.sub_mem (x ⟨l, hl⟩).2 hbZ
      have ha0 : a = 0 := by
        have h0 : a ∈ Z ⊓ Mult3.coreImg (p := p) (fun j : Fin s => u j.val) :=
          Submodule.mem_inf.mpr ⟨haZ, ha⟩
        rw [hZ, Submodule.mem_bot] at h0
        exact h0
      rw [ha0, zero_add] at hab
      have hli : LinearIndependent (ZMod p)
          (fun l' : Fin z => ((x l' : Z) : Additive (VQ p G))) :=
        hx.map' Z.subtype (Submodule.ker_subtype Z)
      apply hli.notMem_span_image (s := {l' : Fin z | l'.val < l}) (x := ⟨l, hl⟩) (by simp)
      have h2 : ((x ⟨l, hl⟩ : Z) : Additive (VQ p G)) ∈ Submodule.span (ZMod p)
          ((fun l' : Fin z => ((x l' : Z) : Additive (VQ p G))) '' {l' | l'.val < l}) :=
        hab ▸ hb
      exact h2

/-- THE FAMILY `S_Z0` of (148) (Section 13.1): for a Sims core `u` of a `p`-group (the strict flag
of BNV 5.2) and a complement `Z` of its image `U` in `V`, every ordered basis `x` of `Z` gives a Sims
generating set with core `u`, layer-0 generators `X_{s+l}` lifting `x_l`, and layer-1 generators
`(sLay p s u (lay0 p s u) 1).x v` independent of `x` (the weight-2 generators only see the core). -/
theorem m3t_family_code [Finite G] {p m : ℕ} [Fact p.Prime] (hp : p.Prime)
    (hG : Nat.card G = p ^ m) {s : ℕ} (hs : 2 ≤ s) (u : ℕ → G)
    (hstrict : StrictChainN (pN p G) u s) (hW : WkN (pN p G) u s = lcs G 1)
    (hind : ∀ k < s, u k ∉ Subgroup.closure (u '' Set.Iio k) ⊔ pPhi p G)
    (Z : Submodule (ZMod p) (Additive (VQ p G)))
    (hZ : Z ⊓ Mult3.coreImg (p := p) (fun j : Fin s => u j.val) = ⊥)
    (hZtop : Z ⊔ Mult3.coreImg (p := p) (fun j : Fin s => u j.val) = ⊤)
    (x : Fin (finrank (ZMod p) Z) → Z) (hx : LinearIndependent (ZMod p) x) :
    ∃ (d : SimsData) (X : Fin d.n → G) (r : ℕ → ℕ), d.s = s ∧ d.n ≤ m ∧ ∑ t, d.a t = m ∧
      r 0 = s + finrank (ZMod p) Z ∧ r 1 = (sLay p s u (lay0 p s u) 1).r ∧ SimsGen p u d X r ∧
      (∀ j < s, simsU d X j = u j) ∧
      (∀ l : Fin (finrank (ZMod p) Z),
        Additive.ofMul (piV p G (simsU d X (s + l.val))) = ((x l : Z) : Additive (VQ p G))) ∧
      (∀ v < (sLay p s u (lay0 p s u) 1).r,
        simsU d X (s + finrank (ZMod p) Z + v) = (sLay p s u (lay0 p s u) 1).x v) := by
  have hpg : IsPGroup p G := IsPGroup.of_card hG
  obtain ⟨y, hy⟩ : ∃ y : ℕ → G, ∀ l (hl : l < finrank (ZMod p) Z),
      Additive.ofMul (piV p G (y l)) = ((x ⟨l, hl⟩ : Z) : Additive (VQ p G)) :=
    ⟨fun l => if h : l < finrank (ZMod p) Z then
        liftV (Additive.toMul ((x ⟨l, h⟩ : Z) : Additive (VQ p G))) else 1, fun l hl => by
      dsimp only
      rw [dif_pos hl, piV_liftV, ofMul_toMul]⟩
  obtain ⟨hgen0, hind0⟩ := m3tL0_props hpg u hind Z hZ hZtop (finrank (ZMod p) Z) rfl x hx y hy
  obtain ⟨d, X, r, hds, hnm, hsum, hr0, hr1, hS, hpos0, hpos1⟩ :=
    m3t_sims_gen_of_L0 hp hG hs u hstrict hW (m3tL0 s (finrank (ZMod p) Z) u y)
      (fun a ha => m3tL0_x_lt ha) (by show s ≤ s + _; omega) hgen0 hind0
  have hcong : sLay p s u (m3tL0 s (finrank (ZMod p) Z) u y) 1 = sLay p s u (lay0 p s u) 1 :=
    m3t_sLay_congr p s u (by omega) (fun a ha => by rw [m3tL0_x_lt ha, lay0_x_lt p s u ha]) 0
  refine ⟨d, X, r, hds, hnm, hsum, hr0, hr1.trans (by rw [hcong]), hS, fun j hj => ?_,
    fun l => ?_, fun v hv => ?_⟩
  · rw [hpos0 j (by show j < s + _; omega), m3tL0_x_lt hj]
  · rw [hpos0 (s + l.val) (by show s + l.val < s + _; have := l.isLt; omega), m3tL0_x_add]
    exact hy l.val l.isLt
  · have h := hpos1 v (by rw [hcong]; exact hv)
    rw [hcong] at h
    exact h

/-- Existence of the data of the family: a Sims core `u` (`s = simsRank G`) and a complement `Z`
of its image in `V`, of dimension `r1 - s` (`dim Z_0 = r1 - s`, Section 13.1). -/
theorem m3t_exists_family_data [Finite G] {p m : ℕ} [Fact p.Prime] (hp : p.Prime)
    (hG : Nat.card G = p ^ m) (hna : lcs G 1 ≠ ⊥) :
    2 ≤ simsRank G ∧ ∃ u : ℕ → G, StrictChainN (pN p G) u (simsRank G) ∧
      WkN (pN p G) u (simsRank G) = lcs G 1 ∧
      (∀ k < simsRank G, u k ∉ Subgroup.closure (u '' Set.Iio k) ⊔ pPhi p G) ∧
      ∃ Z : Submodule (ZMod p) (Additive (VQ p G)),
        Z ⊓ Mult3.coreImg (p := p) (fun j : Fin (simsRank G) => u j.val) = ⊥ ∧
        Z ⊔ Mult3.coreImg (p := p) (fun j : Fin (simsRank G) => u j.val) = ⊤ ∧
        finrank (ZMod p) Z + simsRank G = Group.rank G ∧
        finrank (ZMod p) (Mult3.coreCent (lamLin (p := p) (G := G))
          (Mult3.coreImg (p := p) (fun j : Fin (simsRank G) => u j.val))) + simsRank G ≤
          Group.rank G := by
  have hpg : IsPGroup p G := IsPGroup.of_card hG
  have : Finite (VQ p G) := Finite.of_surjective _ piV_surjective
  have : Finite (Additive (VQ p G)) := inferInstance
  have : Module.Finite (ZMod p) (Additive (VQ p G)) := inferInstance
  obtain ⟨hs2, u, hstrict, hW, hind, hcore⟩ := exists_core hp hG hna
  obtain ⟨Z, hZ⟩ := Submodule.exists_isCompl
    (Mult3.coreImg (p := p) (fun j : Fin (simsRank G) => u j.val))
  have hrange : Set.range (fun j : Fin (simsRank G) => u j.val) = u '' Set.Iio (simsRank G) := by
    ext w
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j.val, j.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  have hcore' : lcs G 1 ≤ ⁅Subgroup.closure (Set.range (fun j : Fin (simsRank G) => u j.val)),
      Subgroup.closure (Set.range (fun j : Fin (simsRank G) => u j.val))⁆ ⊔ lcs G 2 := by
    rw [hrange]
    exact hcore
  obtain ⟨-, hdim⟩ := Mult3.group_coreCent_inf_eq_bot (p := p) hpg
    (fun j : Fin (simsRank G) => u j.val) hcore' rfl
  have h := Submodule.finrank_sup_add_finrank_inf_eq Z
    (Mult3.coreImg (p := p) (fun j : Fin (simsRank G) => u j.val))
  rw [hZ.symm.inf_eq_bot, hZ.symm.sup_eq_top, finrank_bot, finrank_top, hdim] at h
  have hfr : finrank (ZMod p) (Additive (VQ p G)) = Group.rank G :=
    Nat.pow_right_injective hp.two_le
      ((card_eq_pow_finrank_elemQ (p := p) (pPhi p G)).symm.trans (card_V hpg))
  have hkr := Mult3.group_finrank_coreCent_le (p := p) hpg
    (fun j : Fin (simsRank G) => u j.val) hcore' rfl
  refine ⟨hs2, u, hstrict, hW, hind, Z, hZ.symm.inf_eq_bot, hZ.symm.sup_eq_top, ?_, hkr⟩
  omega

end M3tFamily

/-! ### Proposition 13.1 on full codes, the division step, and the class count -/

section M3tFull

variable {p : ℕ}

/-- Proposition 13.1 on full codes: a family of codes of one `p`-group indexed by the ordered bases
`x` of `Z ≤ V` (with possibly different recorded data), with common core `u`, common layer-1
generators `y`, and free layer-0 generators at positions `z0 + l` lifting `x l`, produces at least
`p ^ (z (z - 1) - z dim K)` distinct full codes. -/
theorem m3t_mult_count_full [Fact p.Prime] (hp : p.Prime) {G : Type} [Group G] [Finite G]
    (hG : IsPGroup p G) {m s : ℕ} (u : Fin s → G) (Z : Submodule (ZMod p) (Additive (VQ p G)))
    (z0 : ℕ) (y : ℕ → G)
    (F : {x : Fin (finrank (ZMod p) Z) → Z // LinearIndependent (ZMod p) x} → FullData p m)
    (hF : ∀ x, ∃ (u' : ℕ → G) (d : SimsData) (X : Fin d.n → G) (r : ℕ → ℕ)
      (hS : SimsGen p u' d X r) (hnm : d.n ≤ m) (hs2 : 2 ≤ d.s) (hsum : ∑ t, d.a t = m),
      hS.enc hp m hnm hs2 hsum = F x ∧ 2 < (F x).1.1.val ∧ s ≤ fibR (F x).1 0 ∧
      z0 + finrank (ZMod p) Z ≤ fibR (F x).1 0 ∧ (∀ j : Fin s, simsU d X j.val = u j) ∧
      (∀ l : Fin (finrank (ZMod p) Z),
        Additive.ofMul (piV p G (simsU d X (z0 + l.val))) = ((x.1 l : Z) : Additive (VQ p G))) ∧
      ∀ v < fibR (F x).1 1, simsU d X (fibR (F x).1 0 + v) = y v) :
    Nat.card (ZMod p) ^ (finrank (ZMod p) Z * (finrank (ZMod p) Z - 1)) ≤
      Nat.card (Set.range F) * Nat.card (ZMod p) ^ (finrank (ZMod p) Z *
        finrank (ZMod p) (Mult3.coreCent (lamLin (p := p) (G := G)) (Mult3.coreImg (p := p) u))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite (VQ p G) := Finite.of_surjective _ piV_surjective
  have : Finite (Additive (VQ p G)) := inferInstance
  have : Module.Finite (ZMod p) (Additive (VQ p G)) := inferInstance
  have hpc := Mult3.prop_13_1_count (lamLin (p := p) (G := G)) Mult3.lamLin_alt
    (fun j => Additive.ofMul (piV p G (u j))) Z
  refine hpc.trans (Nat.mul_le_mul_right _ ?_)
  set R := fun x : {x : Fin (finrank (ZMod p) Z) → Z // LinearIndependent (ZMod p) x} =>
    Mult3.coreRow (lamLin (p := p) (G := G)) (fun j => Additive.ofMul (piV p G (u j)))
      (fun l => (x.1 l : Additive (VQ p G))) with hRdef
  have hRF : ∀ x x', F x = F x' → R x = R x' := by
    intro x x' hxx
    obtain ⟨u1, d1, X1, r1', hS1, hnm1, hs21, hsum1, e1, h2a, hsa, hza, hc1, hz1, hw1⟩ := hF x
    obtain ⟨u2, d2, X2, r2', hS2, hnm2, hs22, hsum2, e2, -, -, -, hc2, hz2, hw2⟩ := hF x'
    rw [hxx] at e1 h2a hsa hza hw1
    funext l j
    show lamLin (p := p) (G := G) (Additive.ofMul (piV p G (u j))) (x.1 l : Additive (VQ p G)) =
      lamLin (p := p) (G := G) (Additive.ofMul (piV p G (u j))) (x'.1 l : Additive (VQ p G))
    conv_lhs => rw [← hz1 l, ← hc1 j]
    conv_rhs => rw [← hz2 l, ← hc2 j]
    revert e1 e2 h2a hsa hza hw1 hw2
    generalize F x' = q
    obtain ⟨D, B, C⟩ := q
    intro e1 h2a hsa hza hw1 e2 hw2
    have h2' : 2 < D.1.val := h2a
    have hsa' : s ≤ fibR D 0 := hsa
    have hza' : z0 + finrank (ZMod p) Z ≤ fibR D 0 := hza
    exact m3t_lamLin_eq_of_code hp hG hS1 hS2 hnm1 hs21 hsum1 hnm2 hs22 hsum2
      (D := D) (B₁ := B) (B₂ := B) (C := C) e1 e2 h2'
      (fun v hv => (hw1 v hv).trans (hw2 v hv).symm) (by have := j.isLt; omega)
      (by have := l.isLt; omega)
  let g : Set.range F → Set.range R := fun yy => ⟨R (Classical.choose yy.2), _, rfl⟩
  have hg : Function.Surjective g := by
    rintro ⟨_, x, rfl⟩
    refine ⟨⟨F x, x, rfl⟩, Subtype.ext ?_⟩
    exact hRF _ _ (Classical.choose_spec (⟨x, rfl⟩ : ∃ x', F x' = F x))
  exact Nat.card_le_card_of_surjective g hg

/-- The division step of Corollary 14.1 on full codes, with Proposition 2.4 (`simsCode_rigid`):
if every group of `T` has a set `P ⊆ E` of its full codes with `A ≤ #P · B`, then
`#classes(T) · A ≤ #E · B`. -/
theorem m3t_classes_mul_le_full {m : ℕ} (hp : p.Prime) (T : Set FiniteGrp.{0})
    (E : Set (FullData p m)) (A B : ℕ)
    (hT : ∀ G ∈ T, ∃ P ⊆ E, (∀ y ∈ P, SimsCode hp m G y) ∧ A ≤ P.ncard * B) :
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' T).ncard * A ≤
      E.ncard * B := by
  classical
  rcases T.eq_empty_or_nonempty with hT0 | ⟨G0, -⟩
  · rw [hT0, Set.image_empty, Set.ncard_empty, Nat.zero_mul]
    exact Nat.zero_le _
  have : Nonempty FiniteGrp.{0} := ⟨G0⟩
  set Q := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' T with hQdef
  rcases Q.finite_or_infinite with hQf | hQi
  swap
  · rw [hQi.ncard, Nat.zero_mul]
    exact Nat.zero_le _
  have hsel : ∀ q ∈ Q, ∃ G ∈ T,
      Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) G = q := fun q hq => hq
  choose! Gs hGsT hGsq using hsel
  have hP : ∀ q ∈ Q, ∃ P ⊆ E, (∀ y ∈ P, SimsCode hp m (Gs q) y) ∧ A ≤ P.ncard * B :=
    fun q hq => hT (Gs q) (hGsT q hq)
  choose! Ps hPE hPc hPA using hP
  set S := hQf.toFinset with hS
  set Pf := fun q => (Set.toFinite (Ps q)).toFinset with hPf
  have hdisj : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → Disjoint (Pf q) (Pf q') := by
    intro q hq q' hq' hne
    rw [Finset.disjoint_left]
    intro y hy hy'
    apply hne
    have hq1 := hQf.mem_toFinset.mp hq
    have hq2 := hQf.mem_toFinset.mp hq'
    obtain ⟨e⟩ := simsCode_rigid hp (hPc q hq1 y ((Set.toFinite _).mem_toFinset.mp hy))
      (hPc q' hq2 y ((Set.toFinite _).mem_toFinset.mp hy'))
    rw [← hGsq q hq1, ← hGsq q' hq2]
    exact Quotient.sound ⟨CategoryTheory.InducedCategory.isoMk (MulEquiv.toGrpIso e)⟩
  have hsub : S.biUnion Pf ⊆ (Set.toFinite E).toFinset := by
    intro y hy
    obtain ⟨q, hq, hyq⟩ := Finset.mem_biUnion.mp hy
    exact (Set.toFinite E).mem_toFinset.mpr
      (hPE q (hQf.mem_toFinset.mp hq) ((Set.toFinite _).mem_toFinset.mp hyq))
  calc Q.ncard * A = ∑ _q ∈ S, A := by
        rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card _ hQf]
    _ ≤ ∑ q ∈ S, (Pf q).card * B := Finset.sum_le_sum fun q hq => by
        rw [hPf]
        dsimp only
        rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
        exact hPA q (hQf.mem_toFinset.mp hq)
    _ = (∑ q ∈ S, (Pf q).card) * B := (Finset.sum_mul _ _ _).symm
    _ = (S.biUnion Pf).card * B := by rw [Finset.card_biUnion hdisj]
    _ ≤ (Set.toFinite E).toFinset.card * B := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ = E.ncard * B := by rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite E)]

/-- The full codes with core size `s` whose commutator array lies in a stratum of dimension `k`
(`m3tE`). -/
def m3tEfull {m : ℕ} (hp : p.Prime) (T : Set FiniteGrp.{0}) (s k : ℕ) : Set (FullData p m) :=
  {y | y.1.2.1.val = s ∧ ∃ h2 : 2 < y.1.1.val, y.2 ∈ m3tE hp T y.1 h2 k}

/-- The stratum set of one recorded data `D` (empty unless `D` has three or more layers). -/
def m3tED {m : ℕ} (hp : p.Prime) (T : Set FiniteGrp.{0}) (k : ℕ) (D : RecData m) :
    Set ((Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin (p ^ m)) ×
      (Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin (p ^ m))) :=
  {y | ∃ h2 : 2 < D.1.val, y ∈ m3tE hp T D h2 k}

theorem m3tED_eq {m : ℕ} (hp : p.Prime) (T : Set FiniteGrp.{0}) (k : ℕ) (D : RecData m)
    (h2 : 2 < D.1.val) : m3tED hp T k D = m3tE hp T D h2 k := by
  ext y
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h2, h⟩⟩

theorem m3tED_eq_empty {m : ℕ} (hp : p.Prime) (T : Set FiniteGrp.{0}) (k : ℕ) (D : RecData m)
    (h2 : ¬ 2 < D.1.val) : m3tED hp T k D = ∅ := by
  ext y
  exact ⟨fun ⟨h, _⟩ => absurd h h2, fun h => h.elim⟩

/-- The recorded data with core size `s`. -/
def m3tDs (m s : ℕ) : Finset (RecData m) :=
  Finset.univ.filter (fun D : RecData m => D.2.1.val = s)

theorem mem_m3tDs {m s : ℕ} {D : RecData m} : D ∈ m3tDs m s ↔ D.2.1.val = s := by
  unfold m3tDs
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem m3tEfull_subset {m : ℕ} (hp : p.Prime) (T : Set FiniteGrp.{0}) (s k : ℕ) :
    m3tEfull (m := m) hp T s k ⊆ ⋃ D ∈ m3tDs m s,
      (Sigma.mk D) '' m3tED hp T k D := by
  intro y hy
  obtain ⟨hs, h2, hy2⟩ := hy
  refine Set.mem_iUnion₂.mpr ⟨y.1, mem_m3tDs.mpr hs, y.2, ⟨h2, hy2⟩, rfl⟩

/-- The full stratum set is the disjoint union over the recorded data of core size `s`. -/
theorem m3tEfull_ncard_le {m : ℕ} (hp : p.Prime) (T : Set FiniteGrp.{0}) (s k : ℕ) :
    (m3tEfull (m := m) hp T s k).ncard ≤ ∑ D ∈ m3tDs m s, (m3tED hp T k D).ncard := by
  classical
  have hfin : (⋃ D ∈ m3tDs m s, (Sigma.mk D) '' m3tED hp T k D).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun D _ =>
      Set.Finite.image _ (Set.toFinite (m3tED hp T k D))
  have h1 := Set.ncard_le_ncard (m3tEfull_subset hp T s k) hfin
  have h2 := m3t_ncard_biUnion_le (m3tDs m s)
    (fun D => (Sigma.mk D) '' m3tED hp T k D)
  have h3 : ∀ D : RecData m, ((Sigma.mk D : _ → FullData p m) '' m3tED hp T k D).ncard ≤
      (m3tED hp T k D).ncard :=
    fun D => Set.ncard_image_le (Set.toFinite (m3tED hp T k D))
  exact h1.trans (h2.trans (Finset.sum_le_sum fun D _ => h3 D))

/-- Group level (Proposition 13.1 + (149)-(150) on the family `S_Z0`): for a Sims core `u` of a
group `G ∈ T` (`s = simsRank G`) and a complement `Z` of its image in `V`, the codes of the family
lie in `m3tEfull hp T s k` (core size `s`, `k = dim` core centraliser), and they number at least
`p ^ (z (z - 1) - z k)` (`z = dim Z`). -/
theorem m3t_group_codes {m : ℕ} [Fact p.Prime] (hp : p.Prime) (T : Set FiniteGrp.{0})
    {G : FiniteGrp.{0}} (hGT : G ∈ T) (hG : Nat.card G = p ^ m) {s : ℕ} (hs : 2 ≤ s)
    (hsr : simsRank G = s) (u : ℕ → G) (hstrict : StrictChainN (pN p G) u s)
    (hW : WkN (pN p G) u s = lcs G 1)
    (hind : ∀ k < s, u k ∉ Subgroup.closure (u '' Set.Iio k) ⊔ pPhi p G)
    (Z : Submodule (ZMod p) (Additive (VQ p G)))
    (hZ : Z ⊓ Mult3.coreImg (p := p) (fun j : Fin s => u j.val) = ⊥)
    (hZtop : Z ⊔ Mult3.coreImg (p := p) (fun j : Fin s => u j.val) = ⊤)
    (h3 : ∀ y : FullData p m, SimsCode hp m G y → 2 < y.1.1.val) :
    ∃ P : Set (FullData p m), P ⊆ m3tEfull hp T s (finrank (ZMod p) (Mult3.coreCent
        (lamLin (p := p) (G := G)) (Mult3.coreImg (p := p) (fun j : Fin s => u j.val)))) ∧
      (∀ y ∈ P, SimsCode hp m G y) ∧
      p ^ (finrank (ZMod p) Z * (finrank (ZMod p) Z - 1)) ≤ P.ncard *
        p ^ (finrank (ZMod p) Z * finrank (ZMod p) (Mult3.coreCent (lamLin (p := p) (G := G))
          (Mult3.coreImg (p := p) (fun j : Fin s => u j.val)))) := by
  have hpg : IsPGroup p G := IsPGroup.of_card hG
  choose d X r hds hnm hsum hr0 hr1 hS hc hz hw using
    fun x : {x : Fin (finrank (ZMod p) Z) → Z // LinearIndependent (ZMod p) x} =>
      m3t_family_code hp hG hs u hstrict hW hind Z hZ hZtop x.1 x.2
  have hs2 : ∀ x, 2 ≤ (d x).s := fun x => by rw [hds x]; exact hs
  obtain ⟨F, hF⟩ : ∃ F : {x : Fin (finrank (ZMod p) Z) → Z // LinearIndependent (ZMod p) x} →
      FullData p m, ∀ x, F x = (hS x).enc hp m (hnm x) (hs2 x) (hsum x) := ⟨_, fun x => rfl⟩
  have hcode : ∀ x, SimsCode hp m G (F x) :=
    fun x => ⟨u, d x, X x, r x, hS x, hnm x, hs2 x, hsum x, (hF x).symm⟩
  have he : ∀ x, (hS x).enc hp m (hnm x) (hs2 x) (hsum x) =
      ⟨(F x).1, ((F x).2.1, (F x).2.2)⟩ := fun x => (hF x).symm
  refine ⟨Set.range F, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    have h2 := h3 _ (hcode x)
    obtain ⟨-, c2, -⟩ := (hS x).lf_code hp (hnm x) (hs2 x) (hsum x) (he x)
    have hmem := (hS x).m3t_code_mem_E hp T hGT hpg (hnm x) (hs2 x) (hsum x) (he x) h2
      (hsr.trans ((hds x).symm.trans c2))
    have hcs : (F x).1.2.1.val = s := c2.symm.trans (hds x)
    rw [hds x] at hmem
    exact ⟨hcs, h2, hmem⟩
  · rintro _ ⟨x, rfl⟩
    exact hcode x
  · have hcnt := m3t_mult_count_full hp hpg (fun j : Fin s => u j.val) Z s
      (sLay p s u (lay0 p s u) 1).x F (fun x => by
        have h2 := h3 _ (hcode x)
        obtain ⟨c1, -, c3, -⟩ := (hS x).lf_code hp (hnm x) (hs2 x) (hsum x) (he x)
        have hf0 : fibR (F x).1 0 = s + finrank (ZMod p) Z :=
          (c3 0 (by rw [c1]; omega)).symm.trans (hr0 x)
        have hf1 : fibR (F x).1 1 = (sLay p s u (lay0 p s u) 1).r :=
          (c3 1 (by rw [c1]; omega)).symm.trans (hr1 x)
        refine ⟨u, d x, X x, r x, hS x, hnm x, hs2 x, hsum x, (hF x).symm, h2, ?_, ?_,
          fun j => hc x j.val j.isLt, hz x, fun v hv => ?_⟩
        · rw [hf0]
          omega
        · rw [hf0]
        · rw [hf0]
          rw [hf1] at hv
          exact hw x v hv)
    rw [Nat.card_zmod, Nat.card_coe_set_eq] at hcnt
    exact hcnt

/-- THE MULTIPLICITY CLASS COUNT (Proposition 13.1, (149)-(150) and the division step of
Corollary 14.1): if every group of `T` has order `p ^ m`, Sims rank `s`, codes with at least three
layers, and a Sims core `u` with a complement `Z` of its image of dimension `z` and core centraliser
of dimension `k`, then
`#classes(T) · p ^ (z (z - 1)) ≤ (Σ_{D, D.s = s} #m3tED hp T k D) · p ^ (z k)`. The sum runs only
over recorded data of core size `s` (`m3tDs m s`), so every summand can be bounded by
`m3t_strat_ncard_le` at core size `s`. The multiplicity is `p ^ (z (z - 1) - z k)` rather than
the paper's `p ^ (z ^ 2 - z k)`: at `z = r1 - s` the final exponent carries an extra `+ (r1 - s)`
(at most `m`), which the assembler absorbs in the `O(m)` error term. The range `k ≤ r1 - s` comes
from `m3t_exists_family_data`. -/
theorem m3t_classes_mult {m : ℕ} [Fact p.Prime] (hp : p.Prime) (T : Set FiniteGrp.{0})
    (s z k : ℕ) (hs : 2 ≤ s)
    (hT : ∀ G ∈ T, Nat.card G = p ^ m ∧ simsRank G = s ∧
      (∀ y : FullData p m, SimsCode hp m G y → 2 < y.1.1.val) ∧
      ∃ u : ℕ → G, StrictChainN (pN p G) u s ∧ WkN (pN p G) u s = lcs G 1 ∧
        (∀ k < s, u k ∉ Subgroup.closure (u '' Set.Iio k) ⊔ pPhi p G) ∧
        ∃ Z : Submodule (ZMod p) (Additive (VQ p G)),
          Z ⊓ Mult3.coreImg (p := p) (fun j : Fin s => u j.val) = ⊥ ∧
          Z ⊔ Mult3.coreImg (p := p) (fun j : Fin s => u j.val) = ⊤ ∧
          finrank (ZMod p) Z = z ∧
          finrank (ZMod p) (Mult3.coreCent (lamLin (p := p) (G := G))
            (Mult3.coreImg (p := p) (fun j : Fin s => u j.val))) = k) :
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' T).ncard *
        p ^ (z * (z - 1)) ≤
      (∑ D ∈ m3tDs m s, (m3tED hp T k D).ncard) * p ^ (z * k) := by
  refine (m3t_classes_mul_le_full hp T (m3tEfull hp T s k) _ _ fun G hG => ?_).trans
    (Nat.mul_le_mul_right _ (m3tEfull_ncard_le hp T s k))
  obtain ⟨hcard, hsr, h3, u, hstrict, hW, hind, Z, hZ, hZtop, hzz, hkk⟩ := hT G hG
  obtain ⟨P, hPE, hPc, hPA⟩ := m3t_group_codes hp T hG hcard hs hsr u hstrict hW hind Z hZ hZtop h3
  rw [hzz, hkk] at hPA
  rw [hkk] at hPE
  exact ⟨P, hPE, hPc, hPA⟩

end M3tFull


end OMA.SimsLite
