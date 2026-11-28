import H2Dev.Mult3Final
import H2Dev.Mult3Transport

/-! # MULT3 at class 3, `δ = 0`: closing `H2` through the interface of `Mult3Final` (route A)

Li-Qiao, Section 13.1 ((148)-(150)), Propositions 13.1 and 13.2 (pp.79-81), at `c = 3`, `p = 2`.

The family `m3cFam m k G` is the set of full Sims codes of `G` with core size `simsRank G` whose
commutator array lies in a core-centraliser stratum of dimension `k` (`m3tEfull` over all
groups). `HypMult` holds since the family `S_Z0` of a Sims core `u` built (`core_flag`) from the
core `H` recorded in `mult3Set` has core image equal to that of `H` (`m3c_coreImg_le`), so its
core centraliser has dimension `k`, and `m3t_group_codes` applies (the multiplicity
`2 ^ (z (z - 1))` loses `2 ^ z ≤ 2 ^ m`). `HypSave` holds with the whole set put into a breadth
maximising the term-A summand: `m3t_realizedCBK_ncard_le` per stratum `K`, at most
`2 ^ r1 2 ^ (k (r1 - k))` strata, at most `m + 1` breadths. `m3cA_H2` is the reduction's `H2`. -/

namespace OMA.SimsLite

open scoped commutatorElement

open Module

section M3CloseA

/-- The family: full Sims codes of `G` of core size `simsRank G` in a stratum of dimension `k`. -/
abbrev m3cFam : Mult3Fam := fun m k G x =>
  SimsCode Nat.prime_two m G x ∧ x ∈ m3tEfull Nat.prime_two Set.univ (simsRank G) k

lemma m3c_coreImg_le [Fact (Nat.Prime 2)] {G : Type} [Group G] {a b : ℕ} (v : Fin a → G)
    (w : Fin b → G)
    (h : Subgroup.closure (Set.range v) ≤ Subgroup.closure (Set.range w) ⊔ pPhi 2 G) :
    Mult3.coreImg (p := 2) v ≤ Mult3.coreImg (p := 2) w := by
  have hle : Subgroup.closure (Set.range w) ⊔ pPhi 2 G ≤
      Alt2.preV (p := 2) (Mult3.coreImg (p := 2) w) := by
    refine sup_le ?_ ?_
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
    · intro g hg
      have h1 : piV 2 G g = 1 := by
        rw [← MonoidHom.mem_ker, ker_piV]
        exact hg
      show Additive.ofMul (piV 2 G g) ∈ Mult3.coreImg (p := 2) w
      rw [h1, ofMul_one]
      exact Submodule.zero_mem _
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  exact hle (h (Subgroup.subset_closure ⟨i, rfl⟩))

lemma m3c_sq_le (z : ℕ) : z ^ 2 ≤ z * (z - 1) + z := by
  rcases z with _ | n
  · simp
  · rw [Nat.add_sub_cancel]
    nlinarith

lemma m3c_succ_le_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

/-- MULT input for `m3cFam`. -/
theorem m3c_hypMult : HypMult m3cFam := by
  refine ⟨1, fun m r1 r2 s m2 m3 r3 k G hG => ?_⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hGc := mult3Set_subset hG
  obtain ⟨hcard, h3n, -, hr1, -, hsG, -⟩ := (mem_cnt3Set_iff G).mp hGc
  have hm := cnt3_m_eq hGc
  refine ⟨fun x hx => ⟨hx.1, hx.2.1.trans hsG⟩, ?_⟩
  obtain ⟨-, H, hH, hrk, hK, -⟩ := hG
  have hP : IsPGroup 2 G := IsPGroup.of_card hcard
  obtain ⟨u0, hu0⟩ := Mult3.exists_fin_enum H hrk
  have hcore : lcs G 1 ≤ ⁅Subgroup.closure (Set.range u0), Subgroup.closure (Set.range u0)⁆ ⊔
      lcs G 2 := by
    rw [hu0]
    exact hH.le
  have hcardK := Mult3.card_coreCent_pre hP u0
  rw [hu0, hr1] at hcardK
  have heq : 2 ^ k * Nat.card G = 2 ^ finrank (ZMod 2)
      (Mult3.coreCent (lamLin (p := 2) (G := G)) (Mult3.coreImg (p := 2) u0)) * Nat.card G :=
    hK.symm.trans hcardK
  have hkk := Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_right Nat.card_pos heq)
  have hna : lcs G 1 ≠ ⊥ := fun h =>
    h3n (le_bot_iff.mp ((lcs_antitone (D := G) (by norm_num : 1 ≤ 2)).trans h.le))
  have hs2 : 2 ≤ s := by
    have := (exists_core Nat.prime_two hcard hna).1
    omega
  have hcore0 : lcs G 1 ≤ ⁅Subgroup.closure (extF u0 '' Set.Iio s),
      Subgroup.closure (extF u0 '' Set.Iio s)⁆ ⊔ pN 2 G := by
    rw [← range_extF]
    exact hcore.trans (sup_le_sup_left (lcs_two_le_pN 2) _)
  obtain ⟨u, -, hstrict, hW, hind, hspan, -⟩ := core_flag Nat.prime_two hcard (pN 2 G)
    (pPhi 2 G) (lcs_two_le_pN 2) (pN_le_lcs_one 2) (lcs_succ_le_layK 2 0) (pow_mem_pPhi 2)
    (fun g y hy => commElem_mem_symm (commElem_pPhi_mem 2 hy g)) s (extF u0) hcore0
    (fun t ht v _ => core_min Nat.prime_two hcard (by rw [hsG]; exact ht) v)
  have hrange : Set.range (fun j : Fin s => u j.val) = u '' Set.Iio s := by
    ext w
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j.val, j.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  have e1 : Subgroup.closure (Set.range (fun j : Fin s => u j.val)) ⊔ pPhi 2 G =
      Subgroup.closure (Set.range u0) ⊔ pPhi 2 G := by
    rw [hrange, range_extF]
    exact hspan
  have hU : Mult3.coreImg (p := 2) (fun j : Fin s => u j.val) = Mult3.coreImg (p := 2) u0 :=
    le_antisymm (m3c_coreImg_le _ _ (le_sup_left.trans e1.le))
      (m3c_coreImg_le _ _ (le_sup_left.trans e1.ge))
  have hdim := (Mult3.group_coreCent_inf_eq_bot (p := 2) hP u0 hcore hsG.symm).2
  have : Finite (VQ 2 G) := Finite.of_surjective _ piV_surjective
  have : Module.Finite (ZMod 2) (Additive (VQ 2 G)) := inferInstance
  obtain ⟨Z, hZ⟩ := Submodule.exists_isCompl
    (Mult3.coreImg (p := 2) (fun j : Fin s => u j.val))
  have hfr : finrank (ZMod 2) (Additive (VQ 2 G)) = Group.rank G :=
    Nat.pow_right_injective (le_refl 2)
      ((card_eq_pow_finrank_elemQ (p := 2) (pPhi 2 G)).symm.trans (card_V hP))
  have hZd := Submodule.finrank_sup_add_finrank_inf_eq Z
    (Mult3.coreImg (p := 2) (fun j : Fin s => u j.val))
  rw [hZ.symm.inf_eq_bot, hZ.symm.sup_eq_top, finrank_bot, finrank_top, hU, hdim] at hZd
  have hz : finrank (ZMod 2) Z = r1 - s := by omega
  have h3 : ∀ y : FullData 2 m, SimsCode Nat.prime_two m G y → 2 < y.1.1.val := by
    rintro ⟨D, B, C⟩ hy
    have := (cnt3_code_facts hGc hy).1
    show 2 < D.1.val
    omega
  obtain ⟨P, hPE, hPc, hPA⟩ := m3t_group_codes Nat.prime_two Set.univ (Set.mem_univ G) hcard
    hs2 hsG u hstrict hW hind Z hZ.symm.inf_eq_bot hZ.symm.sup_eq_top h3
  rw [hU, ← hkk] at hPE hPA
  rw [hz] at hPA
  have hPn : P.ncard ≤ {x : FullData 2 m | m3cFam m k G x}.ncard :=
    Set.ncard_le_ncard (fun y hy => ⟨hPc y hy, by rw [hsG]; exact hPE hy⟩) (Set.toFinite _)
  calc 2 ^ ((r1 - s) ^ 2) ≤ 2 ^ ((r1 - s) * (r1 - s - 1) + (r1 - s)) :=
        Nat.pow_le_pow_right (by norm_num) (m3c_sq_le _)
    _ = 2 ^ ((r1 - s) * (r1 - s - 1)) * 2 ^ (r1 - s) := pow_add _ _ _
    _ ≤ P.ncard * 2 ^ ((r1 - s) * k) * 2 ^ (r1 - s) := Nat.mul_le_mul_right _ hPA
    _ ≤ {x : FullData 2 m | m3cFam m k G x}.ncard * 2 ^ ((r1 - s) * k) * 2 ^ m :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hPn) (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ = _ := by rw [one_mul, pow_add, mul_assoc]

/-- SAVE input for `m3cFam`. -/
theorem m3c_hypSave : HypSave m3cFam := by
  refine ⟨2, fun m r1 r2 s m2 m3 r3 k D hL B => ?_⟩
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set X := m3fArr m3cFam m r1 r2 s m2 m3 r3 k D B with hX
  rcases X.eq_empty_or_nonempty with hE | ⟨C0, G0, hG0, -⟩
  · refine ⟨fun _ => ∅, by rw [hE]; exact Set.empty_subset _, fun β _ => ?_⟩
    rw [Set.ncard_empty, Nat.zero_mul]
    exact Nat.zero_le _
  have hm := cnt3_m_eq (mult3Set_subset hG0)
  obtain ⟨-, -, -, -, -, hadm, -⟩ := cnt3_setup hypPW ⟨G0, mult3Set_subset hG0⟩
  obtain ⟨h2, h3, hs, hr1, hr2, hs2, hs3⟩ := hL
  obtain ⟨β0, hβ0, hmax⟩ := Finset.exists_max_image (cnt3Adm s m2 m3)
    (fun β => cnt3Aterm r1 r2 s m2 m3 β) hadm
  have : Finite (Submodule (ZMod 2) (Fin (fibRk D (lfI0 h2)) → ZMod 2)) :=
    m3t_finite_submodule (F := ZMod 2)
  set Gr : Set (Submodule (ZMod 2) (Fin (fibRk D (lfI0 h2)) → ZMod 2)) :=
    {K | finrank (ZMod 2) K = k ∧
      ∀ w ∈ K, (∀ t : Fin (fibRk D (lfI0 h2)), D.2.1.val ≤ t.val → w t = 0) → w = 0} with hGr
  set IK := (Set.toFinite Gr).toFinset with hIK
  have hsub : X ⊆ ⋃ K ∈ IK, m3tRealizedCBK Nat.prime_two Set.univ D h2 B K := by
    intro C hC
    obtain ⟨G, -, -, hE⟩ := hC
    obtain ⟨-, h2', hmem⟩ := hE
    obtain ⟨-, K, hKk, hK, hCK⟩ := hmem
    exact Set.mem_iUnion₂.2 ⟨K, (Set.toFinite _).mem_toFinset.2 ⟨hKk, hK⟩, hCK⟩
  have hb : ∀ K ∈ IK, (m3tRealizedCBK Nat.prime_two Set.univ D h2 B K).ncard *
      2 ^ (s * k * r2) ≤ ∑ β ∈ cnt3Adm s m2 m3, cnt3Aterm r1 r2 s m2 m3 β := by
    intro K hK
    obtain ⟨hKk, hK'⟩ := (Set.toFinite _).mem_toFinset.1 hK
    have hR := m3t_realizedCBK_ncard_le Nat.prime_two Set.univ D h2 h3 B K hK'
    rw [hKk] at hR
    generalize (m3tRealizedCBK Nat.prime_two Set.univ D h2 B K).ncard = n at hR ⊢
    rw [hs2, hs3, hr1, hr2, hs] at hR
    refine hR.trans (le_of_eq ?_)
    rw [Finset.sum_mul]
    rfl
  have hGrc : IK.card ≤ 2 ^ fibRk D (lfI0 h2) * 2 ^ (k * (fibRk D (lfI0 h2) - k)) := by
    have h := Alt2.ncard_grass_le_pivot (F := ZMod 2) (n := fibRk D (lfI0 h2)) k
    rw [Nat.card_zmod] at h
    calc IK.card = Gr.ncard := (Set.ncard_eq_toFinset_card Gr (Set.toFinite Gr)).symm
      _ ≤ _ := Set.ncard_le_ncard (fun K hK => hK.1) (Set.toFinite _)
      _ ≤ _ := h
  have hGrc' : IK.card ≤ 2 ^ r1 * 2 ^ (k * (r1 - k)) := by
    generalize IK.card = c at hGrc ⊢
    rw [hr1] at hGrc
    exact hGrc
  have hA : ∑ β ∈ cnt3Adm s m2 m3, cnt3Aterm r1 r2 s m2 m3 β ≤
      (m + 1) * cnt3Aterm r1 r2 s m2 m3 β0 := by
    refine (Finset.sum_le_card_nsmul _ _ _ hmax).trans ?_
    rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ ((cnt3Adm_card_le s m2 m3).trans ?_)
    omega
  have hXb : X.ncard * 2 ^ (s * k * r2) ≤
      cnt3Aterm r1 r2 s m2 m3 β0 * 2 ^ (k * (r1 - k) + 2 * m) := by
    calc X.ncard * 2 ^ (s * k * r2)
        ≤ (∑ K ∈ IK, (m3tRealizedCBK Nat.prime_two Set.univ D h2 B K).ncard) *
            2 ^ (s * k * r2) :=
          Nat.mul_le_mul_right _ ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
            (m3t_ncard_biUnion_le IK _))
      _ ≤ ∑ _K ∈ IK, ∑ β ∈ cnt3Adm s m2 m3, cnt3Aterm r1 r2 s m2 m3 β := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum hb
      _ ≤ (2 ^ r1 * 2 ^ (k * (r1 - k))) * ((m + 1) * cnt3Aterm r1 r2 s m2 m3 β0) := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul hGrc' hA
      _ ≤ (2 ^ m * 2 ^ (k * (r1 - k))) * (2 ^ m * cnt3Aterm r1 r2 s m2 m3 β0) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (Nat.mul_le_mul_right _ (m3c_succ_le_pow m))
      _ = _ := by rw [pow_add, two_mul, pow_add]; ring
  refine ⟨fun β => if β = β0 then X else ∅, fun C hC => ?_, fun β _ => ?_⟩
  · refine Set.mem_iUnion₂.2 ⟨β0, hβ0, ?_⟩
    show C ∈ (if β0 = β0 then X else ∅)
    rw [if_pos rfl]
    exact hC
  · show (if β = β0 then X else ∅).ncard * _ ≤ _
    split_ifs with hβ
    · subst hβ
      exact hXb
    · rw [Set.ncard_empty, Nat.zero_mul]
      exact Nat.zero_le _

end M3CloseA

section M3CloseAH2

open CategoryTheory

/-- `H2` of the reduction `Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R1.H2.R1.H3.R2.H1.R1`
(MULT3 at class 3, `δ = 0`, `C(s-1, 2) ≤ r2`), verbatim, unconditionally. -/
theorem m3cA_H2 :
  ∃ C : ℝ, ∀ m r1 r2 s s1 m2 m3 r3 : ℕ, ∀ S : Set FiniteGrp.{0},
    S = {G : FiniteGrp.{0} | Nat.card G = 2 ^ m ∧
        (⊤ : Subgroup G).lowerCentralSeries 2 ≠ ⊥ ∧
        (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥ ∧
        Group.rank G = r1 ∧
        Group.rank ((⊤ : Subgroup G).lowerCentralSeries 1 ⧸
          ((⊤ : Subgroup G).lowerCentralSeries 2).subgroupOf
            ((⊤ : Subgroup G).lowerCentralSeries 1)) = r2 ∧
        sInf {k | ∃ H : Subgroup G, (⊤ : Subgroup G).lowerCentralSeries 1 =
          ⁅H, H⁆ ⊔ (⊤ : Subgroup G).lowerCentralSeries 2 ∧ Group.rank H = k} = s ∧
        ((⊤ : Subgroup G).lowerCentralSeries 1).index = 2 ^ s1 ∧
        Nat.card ((⊤ : Subgroup G).lowerCentralSeries 1) = 2 ^ m2 ∧
        Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2) = 2 ^ m3 ∧
        Group.rank ((⊤ : Subgroup G).lowerCentralSeries 2) = r3} →
    s1 = r1 → (s - 1).choose 2 ≤ r2 → S.Nonempty →
    ∃ b2 k : ℕ, m3 ≤ s * b2 ∧ b2 ≤ m2 - m3 ∧ b2 ≤ m3 ∧ k ≤ r1 - s ∧
      Real.logb 2 ((Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' S).ncard : ℝ) ≤
        C * (m : ℝ) * ((Nat.log 2 m : ℝ) + 1) +
        ((r1 * m2 + (r1 - 1) * (s1 - r1) + (r2 * m3 + (r2 - 1) * (m2 - m3 - r2)) +
          (r3 - 1) * (m3 - r3) : ℕ) : ℝ) +
        (((r1.choose 2 : ℝ) - r2) * m2 +
          (b2 : ℝ) * ((s : ℝ) * ((r2 : ℝ) + m3 - b2 + 1) - ((r1 - s).choose 2 : ℝ))) -
        ((r1 - s : ℕ) : ℝ) ^ 2 + (k : ℝ) * (2 * (r1 : ℝ) - s - k - (s : ℝ) * r2) :=
  mult3_redA_H2 m3cFam m3c_hypSave m3c_hypMult

#print axioms m3cA_H2

end M3CloseAH2

end OMA.SimsLite
