import H2Dev.Mult3Transport

/-! # MULT3 at class 3, defect 0: direct assembly of `H2` (route B)

Li-Qiao, Section 13.1 ((148)), Propositions 13.1 and 13.2, Corollary 14.1, at `c = 3`, `p = 2`,
`δ = 0`. The groups of `cnt3Set .. 0 ..` are split by the dimension `k` of the core centraliser
(`m3cBT`, via `m3t_exists_family_data`, `z = r1 - s`); per `k`, `m3t_classes_mult` and
`m3t_strat_ncard_le` (with the layer identifications of `cnt3Codes`) bound the class count;
`m3cB_H2` is the body of `H2` of the reduction `...R1.H3.R2.H1.R1`, verbatim. -/

namespace OMA.SimsLite

open scoped commutatorElement

open Module CategoryTheory

section M3CB

/-- The groups of `cnt3Set` at `δ = 0` with a Sims core whose complement has dimension `z` and
whose core centraliser has dimension `k`. -/
def m3cBT (m r1 r2 s m2 m3 r3 z k : ℕ) : Set FiniteGrp.{0} :=
  {G | G ∈ cnt3Set m r1 r2 s 0 m2 m3 r3 ∧
    ∃ u : ℕ → G, StrictChainN (pN 2 G) u s ∧ WkN (pN 2 G) u s = lcs G 1 ∧
      (∀ i < s, u i ∉ Subgroup.closure (u '' Set.Iio i) ⊔ pPhi 2 G) ∧
      ∃ Z : Submodule (ZMod 2) (Additive (VQ 2 G)),
        Z ⊓ Mult3.coreImg (p := 2) (fun j : Fin s => u j.val) = ⊥ ∧
        Z ⊔ Mult3.coreImg (p := 2) (fun j : Fin s => u j.val) = ⊤ ∧
        finrank (ZMod 2) Z = z ∧
        finrank (ZMod 2) (Mult3.coreCent (lamLin (p := 2) (G := G))
          (Mult3.coreImg (p := 2) (fun j : Fin s => u j.val))) = k}

variable {m r1 r2 s m2 m3 r3 : ℕ}

lemma m3cB_hna {lam : ℕ} {G : FiniteGrp.{0}} (hG : G ∈ cnt3Set m r1 r2 s lam m2 m3 r3) :
    lcs G 1 ≠ ⊥ := by
  intro h
  apply hG.2.1
  rw [eq_bot_iff, ← h]
  exact lcs_antitone (by norm_num)

lemma m3cB_s2 {lam : ℕ} {G : FiniteGrp.{0}} (hG : G ∈ cnt3Set m r1 r2 s lam m2 m3 r3) :
    2 ≤ s := by
  have h := (m3t_exists_family_data Nat.prime_two hG.1 (m3cB_hna hG)).1
  rwa [((mem_cnt3Set_iff G).mp hG).2.2.2.2.2.1] at h

lemma m3cB_cast_zz (z : ℕ) : ((z * (z - 1) : ℕ) : ℝ) = (z : ℝ) ^ 2 - z := by
  rcases z with _ | n
  · simp
  · rw [Nat.add_sub_cancel]
    push_cast
    ring

lemma m3cB_div {x P E : ℝ} {u v : ℕ} (h : x * 2 ^ u ≤ P * (2 : ℝ) ^ E * 2 ^ v) :
    x ≤ P * (2 : ℝ) ^ (E + v - u) := by
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_natCast, Real.rpow_natCast, ← mul_div_assoc, le_div_iff₀ (by positivity),
    ← mul_assoc]
  exact h

/-- Section 13.1 at `δ = 0`: the class count is at most the sum of the `k`-class counts. -/
theorem m3cB_split :
    (cnt3Classes m r1 r2 s 0 m2 m3 r3).ncard ≤ ∑ k ∈ Finset.range (r1 - s + 1),
      (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        m3cBT m r1 r2 s m2 m3 r3 (r1 - s) k).ncard := by
  classical
  have hsub : cnt3Classes m r1 r2 s 0 m2 m3 r3 ⊆ ⋃ k ∈ Finset.range (r1 - s + 1),
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' m3cBT m r1 r2 s m2 m3 r3 (r1 - s) k := by
    rintro _ ⟨G, hG, rfl⟩
    have hmem := (mem_cnt3Set_iff G).mp hG
    have hsG : simsRank G = s := hmem.2.2.2.2.2.1
    have hr1 : Group.rank G = r1 := hmem.2.2.2.1
    obtain ⟨-, u, hstrict, hW, hind, Z, hZ, hZtop, hZr, hkr⟩ :=
      m3t_exists_family_data Nat.prime_two hG.1 (m3cB_hna hG)
    rw [hsG] at hstrict hW hind hZ hZtop hZr hkr
    exact Set.mem_iUnion₂.2 ⟨_, Finset.mem_range.2 (by omega), G,
      ⟨hG, u, hstrict, hW, hind, Z, hZ, hZtop, by omega, rfl⟩, rfl⟩
  have hfin : (⋃ k ∈ Finset.range (r1 - s + 1), Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      m3cBT m r1 r2 s m2 m3 r3 (r1 - s) k).Finite :=
    cnt3Classes_finite.subset (Set.iUnion₂_subset fun k _ => Set.image_mono (fun G hG => hG.1))
  exact (Set.ncard_le_ncard hsub hfin).trans (br_ncard_biUnion_le _ _)

/-- Codes of groups of `cnt3Set` have three layers. -/
lemma m3cB_three {lam : ℕ} {G : FiniteGrp.{0}} (hG : G ∈ cnt3Set m r1 r2 s lam m2 m3 r3)
    (y : FullData 2 m) (hy : SimsCode Nat.prime_two m G y) : 2 < y.1.1.val := by
  obtain ⟨D, B, C⟩ := y
  have h := (cnt3_code_facts hG hy).1
  show 2 < D.1.val
  omega

/-- The per-`k` class count (Propositions 13.1, 13.2 with Theorem 3.1 and Lemma 2.7). -/
theorem m3cB_k_le {z k b2 : ℕ} (hs2 : 2 ≤ s) (hz : z + s = r1) (hk : k + s ≤ r1)
    (hsr : s ≤ r1) (hr2C : r2 ≤ s.choose 2) (h32 : m3 ≤ m2)
    (hmax : ∀ β ∈ cnt3Adm s m2 m3, cnt3A r1 r2 s m2 m3 β ≤ cnt3A r1 r2 s m2 m3 b2) :
    ((Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        m3cBT m r1 r2 s m2 m3 r3 z k).ncard : ℝ) ≤
      (Fintype.card (RecData m) : ℝ) * 2 ^ cnt3PW r1 r2 r3 0 m2 m3 *
        (((min (m2 - m3) m3 : ℕ) : ℝ) + 1) *
        (2 : ℝ) ^ (cnt3A r1 r2 s m2 m3 b2 + ((r1 + z : ℕ) : ℝ) - (z : ℝ) ^ 2 +
          (k : ℝ) * (2 * (r1 : ℝ) - s - k - (s : ℝ) * r2)) := by
  classical
  have hkr : k ≤ r1 := by omega
  have hcl := m3t_classes_mult Nat.prime_two (m3cBT m r1 r2 s m2 m3 r3 z k) s z k hs2
    (fun G hG => ⟨hG.1.1, ((mem_cnt3Set_iff G).mp hG.1).2.2.2.2.2.1, m3cB_three hG.1, hG.2⟩)
  obtain ⟨S, hSdef⟩ : ∃ S : ℕ, S = ∑ β ∈ cnt3Adm s m2 m3, cnt3Aterm r1 r2 s m2 m3 β := ⟨_, rfl⟩
  have hD : ∀ D ∈ m3tDs m s,
      (m3tED Nat.prime_two (m3cBT m r1 r2 s m2 m3 r3 z k) k D).ncard * 2 ^ (s * k * r2) ≤
        2 ^ cnt3PW r1 r2 r3 0 m2 m3 * (2 ^ r1 * 2 ^ (k * (r1 - k))) * S := by
    intro D hD
    rcases (m3tED Nat.prime_two (m3cBT m r1 r2 s m2 m3 r3 z k) k D).eq_empty_or_nonempty
      with he | ⟨y, h2, hyB, -⟩
    · rw [he, Set.ncard_empty, zero_mul]
      exact Nat.zero_le _
    obtain ⟨G, hGT, C, hc⟩ := hyB
    have hDc : D ∈ cnt3Codes m r1 r2 s 0 m2 m3 r3 :=
      mem_cnt3Codes.2 ⟨mem_m3tDs.1 hD, G, hGT.1, (y.1, C), hc⟩
    have h3 : D.1.val = 3 := (cnt3_codes_facts hDc).1
    obtain ⟨hr1, hr2, -, hsD, -, -, hs2', hs3'⟩ := cnt3_codes_lf hDc h2
    have hpw := cnt3_pw_eq hDc
    rw [m3tED_eq _ _ _ _ h2]
    have h := m3t_strat_ncard_le Nat.prime_two (m3cBT m r1 r2 s m2 m3 r3 z k) D h2 h3 k
    rw [hs2', hs3', hr1, hr2, hpw] at h
    simp only [hsD] at h
    refine h.trans (le_of_eq ?_)
    rw [hSdef, Finset.sum_mul]
    rfl
  have hsum : ∑ D ∈ m3tDs m s,
      (m3tED Nat.prime_two (m3cBT m r1 r2 s m2 m3 r3 z k) k D).ncard * 2 ^ (s * k * r2) ≤
        Fintype.card (RecData m) * (2 ^ cnt3PW r1 r2 r3 0 m2 m3 * (2 ^ r1 * 2 ^ (k * (r1 - k))) * S) := by
    refine (Finset.sum_le_sum hD).trans ?_
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
  have hnat : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        m3cBT m r1 r2 s m2 m3 r3 z k).ncard * 2 ^ (z * (z - 1)) * 2 ^ (s * k * r2) ≤
      Fintype.card (RecData m) * (2 ^ cnt3PW r1 r2 r3 0 m2 m3 * (2 ^ r1 * 2 ^ (k * (r1 - k))) * S) *
        2 ^ (z * k) := by
    calc _ ≤ (∑ D ∈ m3tDs m s, (m3tED Nat.prime_two (m3cBT m r1 r2 s m2 m3 r3 z k) k D).ncard) *
          2 ^ (z * k) * 2 ^ (s * k * r2) := Nat.mul_le_mul_right _ hcl
      _ = (∑ D ∈ m3tDs m s, (m3tED Nat.prime_two (m3cBT m r1 r2 s m2 m3 r3 z k) k D).ncard *
          2 ^ (s * k * r2)) * 2 ^ (z * k) := by rw [← Finset.sum_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ hsum
  have hS : (S : ℝ) ≤ (((min (m2 - m3) m3 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (cnt3A r1 r2 s m2 m3 b2) := by
    rw [hSdef, Nat.cast_sum]
    refine cnt3_sum_rpow_le (cnt3Adm_card_le s m2 m3) (fun β => (cnt3Aterm r1 r2 s m2 m3 β : ℝ))
      (fun β => cnt3A r1 r2 s m2 m3 β) b2 (fun β hβ => ?_) hmax
    obtain ⟨hβa, -⟩ := cnt3Adm_mem.mp hβ
    exact le_of_eq (cnt3Aterm_cast hsr hr2C h32 (le_min_iff.mp hβa).1 (le_min_iff.mp hβa).2)
  have h1 : ((Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        m3cBT m r1 r2 s m2 m3 r3 z k).ncard : ℝ) * 2 ^ (z * (z - 1)) * 2 ^ (s * k * r2) ≤
      (Fintype.card (RecData m) : ℝ) * (2 ^ cnt3PW r1 r2 r3 0 m2 m3 *
        (2 ^ r1 * 2 ^ (k * (r1 - k))) * (S : ℝ)) * 2 ^ (z * k) := by
    exact_mod_cast hnat
  have hreal : ((Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        m3cBT m r1 r2 s m2 m3 r3 z k).ncard : ℝ) * 2 ^ (z * (z - 1) + s * k * r2) ≤
      ((Fintype.card (RecData m) : ℝ) * 2 ^ cnt3PW r1 r2 r3 0 m2 m3 *
        (((min (m2 - m3) m3 : ℕ) : ℝ) + 1)) * (2 : ℝ) ^ (cnt3A r1 r2 s m2 m3 b2) *
          2 ^ (r1 + k * (r1 - k) + z * k) := by
    calc _ = ((Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
          m3cBT m r1 r2 s m2 m3 r3 z k).ncard : ℝ) * 2 ^ (z * (z - 1)) * 2 ^ (s * k * r2) := by
          ring
      _ ≤ _ := h1
      _ ≤ (Fintype.card (RecData m) : ℝ) * (2 ^ cnt3PW r1 r2 r3 0 m2 m3 *
          (2 ^ r1 * 2 ^ (k * (r1 - k))) * ((((min (m2 - m3) m3 : ℕ) : ℝ) + 1) *
            (2 : ℝ) ^ (cnt3A r1 r2 s m2 m3 b2))) * 2 ^ (z * k) := by gcongr
      _ = _ := by rw [pow_add, pow_add]; ring
  refine (m3cB_div hreal).trans (le_of_eq ?_)
  have hzr : (z : ℝ) + s = r1 := by exact_mod_cast hz
  have e1 : ((z * (z - 1) + s * k * r2 : ℕ) : ℝ) = (z : ℝ) ^ 2 - z + s * k * r2 := by
    rw [Nat.cast_add, m3cB_cast_zz]
    push_cast
    try ring
  have e2 : ((r1 + k * (r1 - k) + z * k : ℕ) : ℝ) = r1 + k * (r1 - k) + z * k := by
    push_cast [Nat.cast_sub hkr]
    try ring
  rw [e1, e2]
  congr 2
  push_cast
  linear_combination (k : ℝ) * hzr

/-- `H2` of the reduction `...R1.H3.R2.H1.R1` (MULT3 at class 3, `δ = 0`, `C(s-1, 2) ≤ r2`),
verbatim, unconditionally. -/
theorem m3cB_H2 :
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
        ((r1 - s : ℕ) : ℝ) ^ 2 + (k : ℝ) * (2 * (r1 : ℝ) - s - k - (s : ℝ) * r2) := by
  obtain ⟨C0, hC0⟩ := hypData
  refine ⟨C0 + 1 + 3, fun m r1 r2 s s1 m2 m3 r3 S hS hs1 _ hne => ?_⟩
  have hSeq : S = cnt3Set m r1 r2 s 0 m2 m3 r3 := by
    rw [hS, hs1, cnt3Set, Nat.add_zero]
  have hne' : (cnt3Set m r1 r2 s 0 m2 m3 r3).Nonempty := by
    rw [← hSeq]
    exact hne
  obtain ⟨hm, hsr, hr2C, h32, -, hadm, hN⟩ := cnt3_setup hypPW hne'
  have hs2 : 2 ≤ s := m3cB_s2 hne'.some_mem
  obtain ⟨b2, hb2, hmax⟩ :=
    Finset.exists_max_image (cnt3Adm s m2 m3) (fun β => cnt3A r1 r2 s m2 m3 β) hadm
  obtain ⟨hb2a, hb2b⟩ := cnt3Adm_mem.mp hb2
  obtain ⟨k0, hk0, hkmax⟩ := Finset.exists_max_image (Finset.range (r1 - s + 1))
    (fun k : ℕ => (k : ℝ) * (2 * (r1 : ℝ) - s - k - (s : ℝ) * r2)) ⟨0, Finset.mem_range.2 (by omega)⟩
  have hk0' : k0 ≤ r1 - s := by
    rw [Finset.mem_range] at hk0
    omega
  refine ⟨b2, k0, hb2b, (le_min_iff.mp hb2a).1, (le_min_iff.mp hb2a).2, hk0', ?_⟩
  have hmeq := cnt3_m_eq hne'.some_mem
  set P : ℝ := (Fintype.card (RecData m) : ℝ) * 2 ^ cnt3PW r1 r2 r3 0 m2 m3 *
    (((min (m2 - m3) m3 : ℕ) : ℝ) + 1) with hP
  set Ψ : ℕ → ℝ := fun k => cnt3A r1 r2 s m2 m3 b2 + ((r1 + (r1 - s) : ℕ) : ℝ) -
    ((r1 - s : ℕ) : ℝ) ^ 2 + (k : ℝ) * (2 * (r1 : ℝ) - s - k - (s : ℝ) * r2) with hΨ
  have hP0 : 0 ≤ P := by
    rw [hP]
    positivity
  have hbk : ∀ k ∈ Finset.range (r1 - s + 1),
      ((Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        m3cBT m r1 r2 s m2 m3 r3 (r1 - s) k).ncard : ℝ) ≤ P * (2 : ℝ) ^ (Ψ k0) := by
    intro k hk
    have hk' : k ≤ r1 - s := by
      rw [Finset.mem_range] at hk
      omega
    have h := m3cB_k_le (m := m) (r3 := r3) (b2 := b2) hs2 (by omega : r1 - s + s = r1)
      (by omega : k + s ≤ r1) hsr hr2C h32 hmax
    have hk2 : (k : ℝ) * (2 * (r1 : ℝ) - s - k - (s : ℝ) * r2) ≤
        (k0 : ℝ) * (2 * (r1 : ℝ) - s - k0 - (s : ℝ) * r2) := hkmax k hk
    have hmono : (2 : ℝ) ^ (Ψ k) ≤ (2 : ℝ) ^ (Ψ k0) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      simp only [hΨ]
      linarith [hk2]
    calc _ ≤ P * (2 : ℝ) ^ (Ψ k) := by
          rw [hP]
          exact h
      _ ≤ P * (2 : ℝ) ^ (Ψ k0) := mul_le_mul_of_nonneg_left hmono hP0
  have hsum : ((cnt3Classes m r1 r2 s 0 m2 m3 r3).ncard : ℝ) ≤
      ∑ k ∈ Finset.range (r1 - s + 1), ((Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        m3cBT m r1 r2 s m2 m3 r3 (r1 - s) k).ncard : ℝ) := by
    exact_mod_cast (m3cB_split (m := m) (r1 := r1) (r2 := r2) (s := s) (m2 := m2) (m3 := m3)
      (r3 := r3))
  have hsum2 : ((cnt3Classes m r1 r2 s 0 m2 m3 r3).ncard : ℝ) ≤
      ((r1 - s + 1 : ℕ) : ℝ) * (P * (2 : ℝ) ^ (Ψ k0)) := by
    refine hsum.trans ((Finset.sum_le_sum hbk).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hz2 : ((r1 - s + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((Nat.log 2 m : ℝ) + 1) := by
    have h' : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have h'' : r1 - s + 1 ≤ 2 ^ (Nat.log 2 m + 1) := by omega
    have e : (2 : ℝ) ^ ((Nat.log 2 m : ℝ) + 1) = (2 : ℝ) ^ (Nat.log 2 m + 1) := by
      rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
    rw [e]
    exact_mod_cast h''
  have hcount : ((cnt3Classes m r1 r2 s 0 m2 m3 r3).ncard : ℝ) ≤
      (Fintype.card (RecData m) : ℝ) * 2 ^ cnt3PW r1 r2 r3 0 m2 m3 *
        ((((min (m2 - m3) m3 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (Ψ k0 + ((Nat.log 2 m : ℝ) + 1))) := by
    refine hsum2.trans ?_
    calc ((r1 - s + 1 : ℕ) : ℝ) * (P * (2 : ℝ) ^ (Ψ k0))
        ≤ (2 : ℝ) ^ ((Nat.log 2 m : ℝ) + 1) * (P * (2 : ℝ) ^ (Ψ k0)) :=
          mul_le_mul_of_nonneg_right hz2 (mul_nonneg hP0 (Real.rpow_nonneg (by norm_num) _))
      _ = _ := by
          rw [Real.rpow_add (by norm_num) (Ψ k0) ((Nat.log 2 m : ℝ) + 1), hP]
          ring
  have hnm : min (m2 - m3) m3 ≤ m := by omega
  have hfin := cnt3_final hC0 hm hnm hN hcount
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL0 : (0 : ℝ) ≤ (Nat.log 2 m : ℝ) := Nat.cast_nonneg _
  have hrz : ((r1 + (r1 - s) : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    have : r1 + (r1 - s) ≤ 2 * m := by omega
    exact_mod_cast this
  have key : ((r1 + (r1 - s) : ℕ) : ℝ) + ((Nat.log 2 m : ℝ) + 1) ≤
      3 * (m : ℝ) * ((Nat.log 2 m : ℝ) + 1) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m) hL0,
      mul_nonneg (sub_nonneg.mpr hm') (by linarith : (0 : ℝ) ≤ (Nat.log 2 m : ℝ) + 1)]
  simp only [hΨ] at hfin
  have hlog : Real.logb 2 ((cnt3Classes m r1 r2 s 0 m2 m3 r3).ncard : ℝ) ≤
      (C0 + 1 + 3) * (m : ℝ) * ((Nat.log 2 m : ℝ) + 1) + (cnt3PW r1 r2 r3 0 m2 m3 : ℝ) +
        cnt3A r1 r2 s m2 m3 b2 - ((r1 - s : ℕ) : ℝ) ^ 2 +
          (k0 : ℝ) * (2 * (r1 : ℝ) - s - k0 - (s : ℝ) * r2) := by
    linarith [hfin, key]
  have e1 : cnt3Classes m r1 r2 s 0 m2 m3 r3 =
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' S := by
    unfold cnt3Classes
    rw [hSeq]
  rw [e1] at hlog
  rw [hs1, Nat.sub_self]
  unfold cnt3PW cnt3A at hlog
  exact hlog

end M3CB

end OMA.SimsLite

#print axioms OMA.SimsLite.m3cB_H2
