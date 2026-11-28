import H2Dev.Mult3
import H2Dev.CNT3Final

/-! # MULT3 at class 3, defect 0: the statement side and the assembly

Li-Qiao, (87) (p.42), Remark 6.4 (p.43), Section 13.1 ((148), pp.78-79), Propositions 13.1 and
13.2 (pp.79-81), Corollary 14.1 ((153), pp.81-82), at `c = 3`, `p = 2`, `δ = s1 - r1 = 0`.

## Target

`mult3_redA_H2` is the body of `H2` of the reduction
`Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R1.H2.R1.H3.R2.H1.R1` (copied verbatim), proved
from the two transport inputs `HypSave F` and `HypMult F` for a family `F` of codes.
`mult3_z0` is the same statement in the language of `CNT3Stmt` (`cnt3Set` at `lam = 0`,
`cnt3PW`, `cnt3A`).

## The transport inputs (to be delivered by `Mult3Transport`)

A family `F : Mult3Fam` assigns to `m`, `k` and a group `G` a set of full Sims codes of `G`
(the codes of the Sims generating sets adapted to a Sims core `H` with core centraliser of
dimension `k` and to a summand `Z0` of dimension `r1 - s`: the family (148)).

* `HypMult F` (Proposition 13.1 with Proposition 2.4): for every group `G` of
  `mult3Set m r1 r2 s 0 m2 m3 r3 (r1 - s) k`, the codes `x` with `F m k G x` are Sims codes of
  `G` with core size `s`, and there are at least `2 ^ ((r1 - s)^2 - (r1 - s) k - C m)` of them.
* `HypSave F` (Proposition 13.2 with Remark 6.4): for recorded data `D` with the class-3 layer
  identifications `cnt3Layers` and any power word array `B`, the commutator arrays of the codes
  `⟨D, (B, C)⟩` in the `k`-family of groups of `mult3Set .. (r1 - s) k` (the set `m3fArr`) are
  covered by sets `S b2` (`b2` admissible) with
  `|S b2| 2 ^ (s k r2) ≤ cnt3Aterm b2 2 ^ (k (r1 - k) + C m)`: the term-A count of breadth `b2`
  (`lf_realizedCB_ncard_le`) with the `s k r2` saving, times the `2 ^ (k (r1 - k))` choices of
  the core centraliser (Lemma 2.7).

## Proved unconditionally here

* `Mult3.m3f_decomp`, `Mult3.m3f_decomp_core`: at `δ = 0` every group of `cnt3Set` (with every
  Sims core) lies in `mult3Set .. (r1 - s) k` for some `k ≤ r1 - s` (the decomposition of
  Section 13.1 with `dim Z0 = r1 - s`); `Mult3.m3f_k_le` (`k ≤ r1 - s` on `mult3Set`);
  `Mult3.m3f_cnt3Set_eq` (`cnt3Set` at `δ = 0` is the union over `k ≤ r1 - s`);
  `Mult3.m3f_cnt3Classes_le_sum` (the class count is at most the sum of the `k`-class counts);
* the class-to-code bookkeeping: `m3f_classes_mul_le_nat`, `m3f_classes_mul_le` (classes times
  the multiplicity is at most the number of codes, by rigidity; via `Mult3.cor_14_1_div`),
  `m3f_codes_ncard_le` (the codes of the `k`-family, counted over the recorded data and the power
  word arrays, from any per-fibre bound), `m3f_layers`.
* `m3f_classes_k_le`: the per-`k` count from the per-`k` parts of the inputs; `mult3_z0`;
  `mult3_redA_H2`. -/

namespace OMA.SimsLite

open scoped commutatorElement

/-! ### The transport inputs -/

section Mult3FinalDefs

/-- A family of full Sims codes: `F m k G x` says that `x` is a code of `G` in the family
attached to core centraliser dimension `k` (the family (148) of Section 13.1). -/
abbrev Mult3Fam : Type 1 := (m k : ℕ) → FiniteGrp.{0} → FullData 2 m → Prop

/-- The commutator coefficient arrays of the arrays of a code family. -/
abbrev m3fCArr {m : ℕ} (D : RecData m) : Type :=
  Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin (2 ^ m)

/-- The commutator arrays `C` of the codes `⟨D, (B, C)⟩` in the `k`-family of the groups of
`mult3Set m r1 r2 s 0 m2 m3 r3 (r1 - s) k`. -/
def m3fArr (F : Mult3Fam) (m r1 r2 s m2 m3 r3 k : ℕ) (D : RecData m)
    (B : Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin (2 ^ m)) : Set (m3fCArr D) :=
  {C | ∃ G ∈ mult3Set m r1 r2 s 0 m2 m3 r3 (r1 - s) k, F m k G (⟨D, (B, C)⟩ : FullData 2 m)}

/-- MULT input (Proposition 13.1 with Proposition 2.4, at `δ = 0`, `dim Z0 = r1 - s`): the
`k`-family of a group of `mult3Set .. (r1 - s) k` consists of Sims codes of the group with core
size `s`, and has at least `2 ^ ((r1 - s)^2 - (r1 - s) k - C m)` members. -/
def HypMult (F : Mult3Fam) : Prop :=
  ∃ C : ℕ, ∀ m r1 r2 s m2 m3 r3 k : ℕ, ∀ G ∈ mult3Set m r1 r2 s 0 m2 m3 r3 (r1 - s) k,
    (∀ x : FullData 2 m, F m k G x → SimsCode Nat.prime_two m G x ∧ x.1.2.1.val = s) ∧
      2 ^ ((r1 - s) ^ 2) ≤ {x : FullData 2 m | F m k G x}.ncard * 2 ^ ((r1 - s) * k + C * m)

/-- SAVE input (Proposition 13.2 with Remark 6.4): per `k` and per breadth `b2`, the commutator
arrays of the `k`-family over recorded data with the class-3 layer identifications and a fixed
power word array are covered by sets `S b2` with
`|S b2| 2 ^ (s k r2) ≤ cnt3Aterm b2 2 ^ (k (r1 - k) + C m)`. -/
def HypSave (F : Mult3Fam) : Prop :=
  ∃ C : ℕ, ∀ m r1 r2 s m2 m3 r3 k : ℕ, ∀ D : RecData m, cnt3Layers r1 r2 s m2 m3 D →
    ∀ B : Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin (2 ^ m),
      ∃ S : ℕ → Set (m3fCArr D),
        m3fArr F m r1 r2 s m2 m3 r3 k D B ⊆ ⋃ β ∈ cnt3Adm s m2 m3, S β ∧
          ∀ β ∈ cnt3Adm s m2 m3, (S β).ncard * 2 ^ (s * k * r2) ≤
            cnt3Aterm r1 r2 s m2 m3 β * 2 ^ (k * (r1 - k) + C * m)

/-- MULT3 at `δ = 0` in the language of `CNT3Stmt`. -/
def Mult3Z0Stmt : Prop :=
  ∃ C : ℝ, ∀ m r1 r2 s m2 m3 r3 : ℕ, (cnt3Set m r1 r2 s 0 m2 m3 r3).Nonempty →
    ∃ b2 k : ℕ, m3 ≤ s * b2 ∧ b2 ≤ m2 - m3 ∧ b2 ≤ m3 ∧ k ≤ r1 - s ∧
      Real.logb 2 ((cnt3Classes m r1 r2 s 0 m2 m3 r3).ncard : ℝ) ≤
        C * (m : ℝ) * ((Nat.log 2 m : ℝ) + 1) + (cnt3PW r1 r2 r3 0 m2 m3 : ℝ) +
          cnt3A r1 r2 s m2 m3 b2 - ((r1 - s : ℕ) : ℝ) ^ 2 +
            (k : ℝ) * (2 * (r1 : ℝ) - s - k - (s : ℝ) * r2)

end Mult3FinalDefs

/-! ### The decomposition at `δ = 0` (unconditional) -/

namespace Mult3

section M3FDecomp

variable {m r1 r2 s m2 m3 r3 : ℕ}

/-- (150) on `mult3Set`: `k ≤ r1 - s`. -/
theorem m3f_k_le {lam z k : ℕ} {G : FiniteGrp.{0}}
    (hG : G ∈ mult3Set m r1 r2 s lam m2 m3 r3 z k) : k ≤ r1 - s := by
  have := mult3_k_add_s_le hG
  omega

/-- Section 13.1 at `δ = 0` for a given Sims core: the group lies in
`mult3Set .. (r1 - s) k` with `k = dim K ≤ r1 - s`. -/
theorem m3f_decomp_core {G : FiniteGrp.{0}} (hG : G ∈ cnt3Set m r1 r2 s 0 m2 m3 r3)
    (H : Subgroup G) (hH : (⊤ : Subgroup G).lowerCentralSeries 1 =
      ⁅H, H⁆ ⊔ (⊤ : Subgroup G).lowerCentralSeries 2) (hrk : Group.rank H = s) :
    ∃ k : ℕ, k ≤ r1 - s ∧ G ∈ mult3Set m r1 r2 s 0 m2 m3 r3 (r1 - s) k := by
  obtain ⟨z, k, h1, h2, hz⟩ := mult3Set_of_core hG H hH hrk
  have hz' : z = r1 - s := by omega
  rw [hz'] at hz
  exact ⟨k, m3f_k_le hz, hz⟩

/-- Section 13.1 at `δ = 0`: every group of `cnt3Set` lies in `mult3Set .. (r1 - s) k` for some
`k ≤ r1 - s`. -/
theorem m3f_decomp {G : FiniteGrp.{0}} (hG : G ∈ cnt3Set m r1 r2 s 0 m2 m3 r3) :
    ∃ k : ℕ, k ≤ r1 - s ∧ G ∈ mult3Set m r1 r2 s 0 m2 m3 r3 (r1 - s) k := by
  obtain ⟨z, k, h1, h2, hz⟩ := cnt3Set_mem_mult3Set hG
  have hz' : z = r1 - s := by omega
  rw [hz'] at hz
  exact ⟨k, m3f_k_le hz, hz⟩

/-- At `δ = 0`, `cnt3Set` is the union of the `mult3Set .. (r1 - s) k`, `k ≤ r1 - s`. -/
theorem m3f_cnt3Set_eq :
    cnt3Set m r1 r2 s 0 m2 m3 r3 =
      ⋃ k ∈ Finset.range (r1 - s + 1), mult3Set m r1 r2 s 0 m2 m3 r3 (r1 - s) k := by
  ext G
  constructor
  · intro hG
    obtain ⟨k, hk, hGk⟩ := m3f_decomp hG
    exact Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 (by omega), hGk⟩
  · intro hG
    obtain ⟨k, -, hGk⟩ := Set.mem_iUnion₂.1 hG
    exact mult3Set_subset hGk

/-- The class count at `δ = 0` is at most the sum over `k ≤ r1 - s` of the `k`-class counts. -/
theorem m3f_cnt3Classes_le_sum :
    (cnt3Classes m r1 r2 s 0 m2 m3 r3).ncard ≤
      ∑ k ∈ Finset.range (r1 - s + 1), (mult3Classes m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard := by
  have hsub : cnt3Classes m r1 r2 s 0 m2 m3 r3 ⊆
      ⋃ k ∈ Finset.range (r1 - s + 1), mult3Classes m r1 r2 s 0 m2 m3 r3 (r1 - s) k := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨k, hk, hGk⟩ := m3f_decomp hG
    exact Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 (by omega), G, hGk, rfl⟩
  have hfin : (⋃ k ∈ Finset.range (r1 - s + 1),
      mult3Classes m r1 r2 s 0 m2 m3 r3 (r1 - s) k).Finite :=
    cnt3Classes_finite.subset (Set.iUnion₂_subset fun k _ => mult3Classes_subset)
  exact (Set.ncard_le_ncard hsub hfin).trans (br_ncard_biUnion_le _ _)

end M3FDecomp

end Mult3

/-! ### Class-to-code bookkeeping (unconditional) -/

section M3FBook

/-- Classes times multiplicity: if every group of `T` has at least `M` data `d` with `R G d`, and
groups of `T` sharing a datum are isomorphic, then `#classes(T) · M ≤ #{d | ∃ G ∈ T, R G d}`. -/
theorem m3f_classes_mul_le_nat {β : Type*} [Fintype β] (T : Set FiniteGrp.{0})
    (hT : (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' T).Finite)
    (R : FiniteGrp.{0} → β → Prop)
    (hrig : ∀ G ∈ T, ∀ H ∈ T, ∀ d, R G d → R H d → Nonempty (G ≃* H)) (M : ℕ)
    (hM : ∀ G ∈ T, M ≤ {d | R G d}.ncard) :
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' T).ncard * M ≤
      {d | ∃ G ∈ T, R G d}.ncard := by
  classical
  let P : Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) → Finset β := fun q =>
    Finset.univ.filter (fun d => ∃ G ∈ T,
      Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) G = q ∧ R G d)
  have hdisj : ∀ x ∈ hT.toFinset, ∀ y ∈ hT.toFinset, x ≠ y → Disjoint (P x) (P y) := by
    intro x _ y _ hxy
    rw [Finset.disjoint_left]
    intro d hdx hdy
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hdx hdy
    obtain ⟨G, hG, rfl, hGd⟩ := hdx
    obtain ⟨H, hH, rfl, hHd⟩ := hdy
    apply hxy
    obtain ⟨e⟩ := hrig G hG H hH d hGd hHd
    exact Quotient.sound ⟨CategoryTheory.InducedCategory.isoMk (MulEquiv.toGrpIso e)⟩
  have hsub : ∀ q ∈ hT.toFinset, P q ⊆ (Set.toFinite {d | ∃ G ∈ T, R G d}).toFinset := by
    intro q _ d hd
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    obtain ⟨G, hG, -, hGd⟩ := hd
    rw [Set.Finite.mem_toFinset]
    exact ⟨G, hG, hGd⟩
  have hTq : ∀ q ∈ hT.toFinset, M ≤ (P q).card := by
    intro q hq
    rw [Set.Finite.mem_toFinset] at hq
    obtain ⟨G, hG, rfl⟩ := hq
    refine (hM G hG).trans ?_
    calc {d | R G d}.ncard ≤ ((P (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})
          G) : Finset β) : Set β).ncard := by
          refine Set.ncard_le_ncard (fun d hd => ?_) (Finset.finite_toSet _)
          exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, G, hG, rfl, hd⟩)
      _ = _ := Set.ncard_coe_finset _
  have h := Mult3.cor_14_1_div hT.toFinset P hdisj _ hsub M hTq
  rw [Set.ncard_eq_toFinset_card _ hT, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  exact h

/-- `m3f_classes_mul_le_nat` with a real multiplicity bound. -/
theorem m3f_classes_mul_le {β : Type*} [Fintype β] (T : Set FiniteGrp.{0})
    (hT : (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' T).Finite)
    (R : FiniteGrp.{0} → β → Prop)
    (hrig : ∀ G ∈ T, ∀ H ∈ T, ∀ d, R G d → R H d → Nonempty (G ≃* H)) (M : ℝ)
    (hM : ∀ G ∈ T, M ≤ ({d | R G d}.ncard : ℝ)) :
    ((Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' T).ncard : ℝ) * M ≤
      ({d | ∃ G ∈ T, R G d}.ncard : ℝ) := by
  rcases lt_or_ge M 0 with hM0 | hM0
  · have h1 : ((Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' T).ncard : ℝ) *
        M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hM0.le
    exact h1.trans (Nat.cast_nonneg _)
  · have h := m3f_classes_mul_le_nat T hT R hrig ⌈M⌉₊
      (fun G hG => Nat.ceil_le.mpr (hM G hG))
    have h' : ((Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' T).ncard : ℝ) *
        (⌈M⌉₊ : ℝ) ≤ ({d | ∃ G ∈ T, R G d}.ncard : ℝ) := by exact_mod_cast h
    exact (mul_le_mul_of_nonneg_left (Nat.le_ceil M) (Nat.cast_nonneg _)).trans h'

variable {m r1 r2 s lam m2 m3 r3 : ℕ}

/-- Recorded data in `cnt3Codes` have the class-3 layer identifications. -/
theorem m3f_layers {D : RecData m} (hD : D ∈ cnt3Codes m r1 r2 s lam m2 m3 r3) :
    cnt3Layers r1 r2 s m2 m3 D := by
  have h3 : D.1.val = 3 := (cnt3_codes_facts hD).1
  have h2 : 2 < D.1.val := by omega
  obtain ⟨hr1, hr2, -, hs, -, -, hs2, hs3⟩ := cnt3_codes_lf hD h2
  exact ⟨h2, h3, hs, hr1, hr2, hs2, hs3⟩

/-- The index set of the fibrewise count: recorded data of `cnt3Codes` (at `δ = 0`) and the
realised power word arrays over them. -/
noncomputable def m3fIdx (m r1 r2 s m2 m3 r3 : ℕ) :
    Finset (Σ D : RecData m, (Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin (2 ^ m))) :=
  (cnt3Codes m r1 r2 s 0 m2 m3 r3).sigma
    (fun D => (Set.toFinite (realizedB Nat.prime_two (cnt3Set m r1 r2 s 0 m2 m3 r3) D)).toFinset)

/-- The index set has at most `|RecData m| 2 ^ cnt3PW` elements (Theorem 3.1). -/
theorem m3fIdx_card_le :
    (m3fIdx m r1 r2 s m2 m3 r3).card ≤ Fintype.card (RecData m) * 2 ^ cnt3PW r1 r2 r3 0 m2 m3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold m3fIdx
  rw [Finset.card_sigma]
  have hD : ∀ D ∈ cnt3Codes m r1 r2 s 0 m2 m3 r3,
      (Set.toFinite (realizedB Nat.prime_two (cnt3Set m r1 r2 s 0 m2 m3 r3) D)).toFinset.card ≤
        2 ^ cnt3PW r1 r2 r3 0 m2 m3 := by
    intro D hD
    rw [← Set.ncard_eq_toFinset_card, ← cnt3_pw_eq hD]
    exact (ncard_realizedB_le Nat.prime_two _ D).trans
      (liqiao_thm_3_1 D.1.val (fibRk D) (fibAk D) (fibAk_pos D))
  refine (Finset.sum_le_sum hD).trans ?_
  rw [Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)

/-- Every code of the `k`-family is indexed by `m3fIdx` and an array of `m3fArr`. -/
theorem m3f_codes_le_sum (F : Mult3Fam) {k : ℕ}
    (hfam : ∀ G ∈ mult3Set m r1 r2 s 0 m2 m3 r3 (r1 - s) k, ∀ x : FullData 2 m, F m k G x →
      SimsCode Nat.prime_two m G x ∧ x.1.2.1.val = s) :
    {x : FullData 2 m | ∃ G ∈ mult3Set m r1 r2 s 0 m2 m3 r3 (r1 - s) k, F m k G x}.ncard ≤
      ∑ i ∈ m3fIdx m r1 r2 s m2 m3 r3,
        (Set.toFinite (m3fArr F m r1 r2 s m2 m3 r3 k i.1 i.2)).toFinset.card := by
  refine ncard_le_sum_of_rel (β := fun i => m3fCArr i.1) (m3fIdx m r1 r2 s m2 m3 r3)
    (fun i => (Set.toFinite (m3fArr F m r1 r2 s m2 m3 r3 k i.1 i.2)).toFinset)
    (fun i x c => x = (⟨i.1, (i.2, c)⟩ : FullData 2 m)) ?_ ?_
  · intro x hx
    obtain ⟨G, hG, hF⟩ := hx
    obtain ⟨hcode, hs⟩ := hfam G hG x hF
    have hGc := mult3Set_subset hG
    have hmem : (⟨x.1, x.2.1⟩ : Σ D : RecData m, (Fin D.2.2.1.tot → Fin D.2.2.1.tot →
        Fin (2 ^ m))) ∈ m3fIdx m r1 r2 s m2 m3 r3 := by
      unfold m3fIdx
      rw [Finset.mem_sigma]
      exact ⟨mem_cnt3Codes.2 ⟨hs, G, hGc, x.2, hcode⟩,
        (Set.toFinite _).mem_toFinset.2 ⟨G, hGc, x.2.2, hcode⟩⟩
    exact ⟨⟨x.1, x.2.1⟩, hmem, x.2.2, (Set.toFinite _).mem_toFinset.2 ⟨G, hG, hF⟩, rfl⟩
  · intro x1 _ x2 _ i c h1 h2
    exact h1.trans h2.symm

/-- The codes of the `k`-family, counted over the recorded data and the power word arrays: with
a uniform bound `M` on the commutator arrays `m3fArr` over each recorded datum of `cnt3Codes`,
there are at most `|RecData m| 2 ^ cnt3PW M` codes. -/
theorem m3f_codes_ncard_le (F : Mult3Fam) {k : ℕ}
    (hfam : ∀ G ∈ mult3Set m r1 r2 s 0 m2 m3 r3 (r1 - s) k, ∀ x : FullData 2 m, F m k G x →
      SimsCode Nat.prime_two m G x ∧ x.1.2.1.val = s)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ D ∈ cnt3Codes m r1 r2 s 0 m2 m3 r3, ∀ B : Fin D.2.2.1.tot → Fin D.2.2.1.tot →
      Fin (2 ^ m), ((m3fArr F m r1 r2 s m2 m3 r3 k D B).ncard : ℝ) ≤ M) :
    ({x : FullData 2 m | ∃ G ∈ mult3Set m r1 r2 s 0 m2 m3 r3 (r1 - s) k, F m k G x}.ncard : ℝ) ≤
      (Fintype.card (RecData m) : ℝ) * 2 ^ cnt3PW r1 r2 r3 0 m2 m3 * M := by
  have h1 := m3f_codes_le_sum F hfam
  have hle : ∀ i ∈ m3fIdx m r1 r2 s m2 m3 r3,
      ((Set.toFinite (m3fArr F m r1 r2 s m2 m3 r3 k i.1 i.2)).toFinset.card : ℝ) ≤ M := by
    intro i hi
    rw [← Set.ncard_eq_toFinset_card]
    have hi' : i.1 ∈ cnt3Codes m r1 r2 s 0 m2 m3 r3 := by
      unfold m3fIdx at hi
      exact (Finset.mem_sigma.1 hi).1
    exact hM i.1 hi' i.2
  have h2 : (∑ i ∈ m3fIdx m r1 r2 s m2 m3 r3,
      ((Set.toFinite (m3fArr F m r1 r2 s m2 m3 r3 k i.1 i.2)).toFinset.card : ℝ)) ≤
        ((m3fIdx m r1 r2 s m2 m3 r3).card : ℝ) * M := by
    refine (Finset.sum_le_sum hle).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : ((m3fIdx m r1 r2 s m2 m3 r3).card : ℝ) ≤
      (Fintype.card (RecData m) : ℝ) * 2 ^ cnt3PW r1 r2 r3 0 m2 m3 := by
    exact_mod_cast m3fIdx_card_le
  have h1' : ({x : FullData 2 m | ∃ G ∈ mult3Set m r1 r2 s 0 m2 m3 r3 (r1 - s) k,
      F m k G x}.ncard : ℝ) ≤ ∑ i ∈ m3fIdx m r1 r2 s m2 m3 r3,
        ((Set.toFinite (m3fArr F m r1 r2 s m2 m3 r3 k i.1 i.2)).toFinset.card : ℝ) := by
    exact_mod_cast h1
  exact h1'.trans (h2.trans (mul_le_mul_of_nonneg_right h3 hM0))

end M3FBook

/-! ### The assembly from the transport inputs -/

section M3FAssembly

lemma m3f_div_le {x a : ℝ} {u v : ℕ} (h : x * (2 : ℝ) ^ u ≤ (2 : ℝ) ^ a * (2 : ℝ) ^ v) :
    x ≤ (2 : ℝ) ^ (a + (v : ℝ) - (u : ℝ)) := by
  rw [Real.rpow_sub (by norm_num), Real.rpow_add (by norm_num), Real.rpow_natCast,
    Real.rpow_natCast, le_div_iff₀ (by positivity)]
  exact h

lemma m3f_mult_real {n a b : ℕ} (h : 2 ^ a ≤ n * 2 ^ b) :
    (2 : ℝ) ^ ((a : ℝ) - (b : ℝ)) ≤ (n : ℝ) := by
  rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast,
    div_le_iff₀ (by positivity)]
  exact_mod_cast h

variable {m r1 r2 s m2 m3 r3 : ℕ}

/-- The per-`k` count: from the per-`k` parts of `HypSave` and `HypMult`, the `k`-class count is
at most `|RecData m| 2 ^ PW (n + 1) 2 ^ (A b2 + (Cs + Cm) m - (r1 - s)^2 + k (2 r1 - s - k - s r2))`
for the breadth `b2` maximising `A`. -/
theorem m3f_classes_k_le (F : Mult3Fam) {Cs Cm k b2 : ℕ}
    (hS : ∀ D : RecData m, cnt3Layers r1 r2 s m2 m3 D →
      ∀ B : Fin D.2.2.1.tot → Fin D.2.2.1.tot → Fin (2 ^ m),
        ∃ S : ℕ → Set (m3fCArr D),
          m3fArr F m r1 r2 s m2 m3 r3 k D B ⊆ ⋃ β ∈ cnt3Adm s m2 m3, S β ∧
            ∀ β ∈ cnt3Adm s m2 m3, (S β).ncard * 2 ^ (s * k * r2) ≤
              cnt3Aterm r1 r2 s m2 m3 β * 2 ^ (k * (r1 - k) + Cs * m))
    (hM : ∀ G ∈ mult3Set m r1 r2 s 0 m2 m3 r3 (r1 - s) k,
      (∀ x : FullData 2 m, F m k G x → SimsCode Nat.prime_two m G x ∧ x.1.2.1.val = s) ∧
        2 ^ ((r1 - s) ^ 2) ≤ {x : FullData 2 m | F m k G x}.ncard * 2 ^ ((r1 - s) * k + Cm * m))
    (hsr : s ≤ r1) (hr2C : r2 ≤ s.choose 2) (h32 : m3 ≤ m2) (hk : k ≤ r1 - s)
    (hmax : ∀ β ∈ cnt3Adm s m2 m3, cnt3A r1 r2 s m2 m3 β ≤ cnt3A r1 r2 s m2 m3 b2) :
    ((mult3Classes m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard : ℝ) ≤
      (Fintype.card (RecData m) : ℝ) * 2 ^ cnt3PW r1 r2 r3 0 m2 m3 *
        ((((min (m2 - m3) m3 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (cnt3A r1 r2 s m2 m3 b2 +
          ((Cs + Cm : ℕ) : ℝ) * m - ((r1 - s : ℕ) : ℝ) ^ 2 +
            (k : ℝ) * (2 * (r1 : ℝ) - s - k - (s : ℝ) * r2))) := by
  have hkr : k ≤ r1 := by omega
  -- the fibre bound over one recorded datum and power word array
  have hfib : ∀ D ∈ cnt3Codes m r1 r2 s 0 m2 m3 r3, ∀ B : Fin D.2.2.1.tot → Fin D.2.2.1.tot →
      Fin (2 ^ m), ((m3fArr F m r1 r2 s m2 m3 r3 k D B).ncard : ℝ) ≤
        (((min (m2 - m3) m3 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (cnt3A r1 r2 s m2 m3 b2 +
          ((k * (r1 - k) + Cs * m : ℕ) : ℝ) - ((s * k * r2 : ℕ) : ℝ)) := by
    intro D hD B
    obtain ⟨S, hcov, hSb⟩ := hS D (m3f_layers hD) B
    have h1 : (m3fArr F m r1 r2 s m2 m3 r3 k D B).ncard ≤ ∑ β ∈ cnt3Adm s m2 m3, (S β).ncard :=
      (Set.ncard_le_ncard hcov (Set.toFinite _)).trans (br_ncard_biUnion_le _ _)
    have h1' : ((m3fArr F m r1 r2 s m2 m3 r3 k D B).ncard : ℝ) ≤
        ∑ β ∈ cnt3Adm s m2 m3, ((S β).ncard : ℝ) := by exact_mod_cast h1
    refine h1'.trans (cnt3_sum_rpow_le (cnt3Adm_card_le s m2 m3) (fun β => ((S β).ncard : ℝ))
      (fun β => cnt3A r1 r2 s m2 m3 β + ((k * (r1 - k) + Cs * m : ℕ) : ℝ) -
        ((s * k * r2 : ℕ) : ℝ)) b2 (fun β hβ => ?_) (fun β hβ => by
          show cnt3A r1 r2 s m2 m3 β + _ - _ ≤ cnt3A r1 r2 s m2 m3 b2 + _ - _
          linarith [hmax β hβ]))
    obtain ⟨hβa, -⟩ := cnt3Adm_mem.mp hβ
    have eA := cnt3Aterm_cast (β := β) hsr hr2C h32 (le_min_iff.mp hβa).1 (le_min_iff.mp hβa).2
    have h2 : ((S β).ncard : ℝ) * (2 : ℝ) ^ (s * k * r2) ≤
        (cnt3Aterm r1 r2 s m2 m3 β : ℝ) * (2 : ℝ) ^ (k * (r1 - k) + Cs * m) := by
      exact_mod_cast hSb β hβ
    rw [eA] at h2
    exact m3f_div_le h2
  -- the codes of the k-family
  have hX := m3f_codes_ncard_le F (fun G hG => (hM G hG).1) _ (by positivity) hfib
  -- the multiplicity
  have hrig : ∀ G ∈ mult3Set m r1 r2 s 0 m2 m3 r3 (r1 - s) k,
      ∀ H ∈ mult3Set m r1 r2 s 0 m2 m3 r3 (r1 - s) k, ∀ d, F m k G d → F m k H d →
        Nonempty (G ≃* H) := fun G hG H hH d hGd hHd =>
    simsCode_rigid Nat.prime_two ((hM G hG).1 d hGd).1 ((hM H hH).1 d hHd).1
  have hmul := m3f_classes_mul_le (mult3Set m r1 r2 s 0 m2 m3 r3 (r1 - s) k)
    mult3Classes_finite (F m k) hrig
    ((2 : ℝ) ^ ((((r1 - s) ^ 2 : ℕ) : ℝ) - (((r1 - s) * k + Cm * m : ℕ) : ℝ)))
    (fun G hG => m3f_mult_real (hM G hG).2)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((((r1 - s) ^ 2 : ℕ) : ℝ) - (((r1 - s) * k + Cm * m : ℕ) : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hNk : ((mult3Classes m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard : ℝ) ≤
      (Fintype.card (RecData m) : ℝ) * 2 ^ cnt3PW r1 r2 r3 0 m2 m3 *
        ((((min (m2 - m3) m3 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (cnt3A r1 r2 s m2 m3 b2 +
          ((k * (r1 - k) + Cs * m : ℕ) : ℝ) - ((s * k * r2 : ℕ) : ℝ))) /
        (2 : ℝ) ^ ((((r1 - s) ^ 2 : ℕ) : ℝ) - (((r1 - s) * k + Cm * m : ℕ) : ℝ)) := by
    rw [le_div_iff₀ hpos]
    exact hmul.trans hX
  refine hNk.trans (le_of_eq ?_)
  have hE := Mult3.mult3_exponent_eq (r1 : ℝ) r2 s ((r1 : ℝ) - s) k
  have hexp : cnt3A r1 r2 s m2 m3 b2 + ((k * (r1 - k) + Cs * m : ℕ) : ℝ) -
      ((s * k * r2 : ℕ) : ℝ) - ((((r1 - s) ^ 2 : ℕ) : ℝ) - (((r1 - s) * k + Cm * m : ℕ) : ℝ)) =
      cnt3A r1 r2 s m2 m3 b2 + ((Cs + Cm : ℕ) : ℝ) * m - ((r1 - s : ℕ) : ℝ) ^ 2 +
        (k : ℝ) * (2 * (r1 : ℝ) - s - k - (s : ℝ) * r2) := by
    push_cast [Nat.cast_sub hkr, Nat.cast_sub hsr]
    linear_combination hE
  have hsplit : ∀ a b : ℝ, (2 : ℝ) ^ (a - b) = (2 : ℝ) ^ a / (2 : ℝ) ^ b :=
    fun a b => Real.rpow_sub (by norm_num) a b
  rw [← hexp, hsplit (cnt3A r1 r2 s m2 m3 b2 + ((k * (r1 - k) + Cs * m : ℕ) : ℝ) -
    ((s * k * r2 : ℕ) : ℝ))]
  ring

/-- MULT3 at `δ = 0` (`cnt3` form) from the transport inputs. -/
theorem mult3_z0 (F : Mult3Fam) (hS : HypSave F) (hM : HypMult F) : Mult3Z0Stmt := by
  obtain ⟨Cs, hCs⟩ := hS
  obtain ⟨Cm, hCm⟩ := hM
  obtain ⟨C0, hC0⟩ := hypData
  refine ⟨C0 + 1 + (((Cs + Cm : ℕ) : ℝ) + 1), fun m r1 r2 s m2 m3 r3 hne => ?_⟩
  obtain ⟨hm, hsr, hr2C, h32, -, hadm, hN⟩ := cnt3_setup hypPW hne
  obtain ⟨b2, hb2, hmax⟩ :=
    Finset.exists_max_image (cnt3Adm s m2 m3) (fun β => cnt3A r1 r2 s m2 m3 β) hadm
  obtain ⟨hb2a, hb2b⟩ := cnt3Adm_mem.mp hb2
  obtain ⟨k0, hk0, hkmax⟩ := Finset.exists_max_image (Finset.range (r1 - s + 1))
    (fun k : ℕ => (k : ℝ) * (2 * (r1 : ℝ) - s - k - (s : ℝ) * r2)) ⟨0, Finset.mem_range.2 (by omega)⟩
  have hk0' : k0 ≤ r1 - s := by
    rw [Finset.mem_range] at hk0
    omega
  refine ⟨b2, k0, hb2b, (le_min_iff.mp hb2a).1, (le_min_iff.mp hb2a).2, hk0', ?_⟩
  have hmeq := cnt3_m_eq hne.some_mem
  set n := min (m2 - m3) m3 with hn
  set P : ℝ := (Fintype.card (RecData m) : ℝ) * 2 ^ cnt3PW r1 r2 r3 0 m2 m3 * ((n : ℝ) + 1)
    with hP
  set Ψ : ℕ → ℝ := fun k => cnt3A r1 r2 s m2 m3 b2 + ((Cs + Cm : ℕ) : ℝ) * m -
    ((r1 - s : ℕ) : ℝ) ^ 2 + (k : ℝ) * (2 * (r1 : ℝ) - s - k - (s : ℝ) * r2) with hΨ
  have hP0 : 0 ≤ P := by
    rw [hP]
    positivity
  have hbk : ∀ k ∈ Finset.range (r1 - s + 1),
      ((mult3Classes m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard : ℝ) ≤ P * (2 : ℝ) ^ (Ψ k0) := by
    intro k hk
    have hk' : k ≤ r1 - s := by
      rw [Finset.mem_range] at hk
      omega
    have h := m3f_classes_k_le F (hCs m r1 r2 s m2 m3 r3 k) (hCm m r1 r2 s m2 m3 r3 k) hsr hr2C
      h32 hk' (b2 := b2) hmax
    have hk2 : (k : ℝ) * (2 * (r1 : ℝ) - s - k - (s : ℝ) * r2) ≤
        (k0 : ℝ) * (2 * (r1 : ℝ) - s - k0 - (s : ℝ) * r2) := hkmax k hk
    have hmono : (2 : ℝ) ^ (Ψ k) ≤ (2 : ℝ) ^ (Ψ k0) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      simp only [hΨ]
      linarith [hk2]
    calc ((mult3Classes m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard : ℝ) ≤ P * (2 : ℝ) ^ (Ψ k) := by
          rw [hP, mul_assoc _ ((n : ℝ) + 1)]
          exact h
      _ ≤ P * (2 : ℝ) ^ (Ψ k0) := mul_le_mul_of_nonneg_left hmono hP0
  have hsum : ((cnt3Classes m r1 r2 s 0 m2 m3 r3).ncard : ℝ) ≤
      ∑ k ∈ Finset.range (r1 - s + 1), ((mult3Classes m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard : ℝ) := by
    exact_mod_cast (Mult3.m3f_cnt3Classes_le_sum (m := m) (r1 := r1) (r2 := r2) (s := s)
      (m2 := m2) (m3 := m3) (r3 := r3))
  have hsum2 : ((cnt3Classes m r1 r2 s 0 m2 m3 r3).ncard : ℝ) ≤
      ((r1 - s + 1 : ℕ) : ℝ) * (P * (2 : ℝ) ^ (Ψ k0)) := by
    refine hsum.trans ((Finset.sum_le_sum hbk).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- `r1 - s + 1 ≤ 2 ^ (log m + 1)`
  have hz2 : ((r1 - s + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((Nat.log 2 m : ℝ) + 1) := by
    have h' : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have h'' : r1 - s + 1 ≤ 2 ^ (Nat.log 2 m + 1) := by omega
    have e : (2 : ℝ) ^ ((Nat.log 2 m : ℝ) + 1) = (2 : ℝ) ^ (Nat.log 2 m + 1) := by
      rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
    rw [e]
    exact_mod_cast h''
  have hcount : ((cnt3Classes m r1 r2 s 0 m2 m3 r3).ncard : ℝ) ≤
      (Fintype.card (RecData m) : ℝ) * 2 ^ cnt3PW r1 r2 r3 0 m2 m3 *
        (((n : ℝ) + 1) * (2 : ℝ) ^ (Ψ k0 + ((Nat.log 2 m : ℝ) + 1))) := by
    refine hsum2.trans ?_
    calc ((r1 - s + 1 : ℕ) : ℝ) * (P * (2 : ℝ) ^ (Ψ k0))
        ≤ (2 : ℝ) ^ ((Nat.log 2 m : ℝ) + 1) * (P * (2 : ℝ) ^ (Ψ k0)) :=
          mul_le_mul_of_nonneg_right hz2 (mul_nonneg hP0 (Real.rpow_nonneg (by norm_num) _))
      _ = _ := by
          rw [Real.rpow_add (by norm_num) (Ψ k0) ((Nat.log 2 m : ℝ) + 1), hP]
          ring
  have hnm : n ≤ m := by omega
  have hfin := cnt3_final hC0 hm hnm hN hcount
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL0 : (0 : ℝ) ≤ (Nat.log 2 m : ℝ) := Nat.cast_nonneg _
  have hCC : (0 : ℝ) ≤ ((Cs + Cm : ℕ) : ℝ) := Nat.cast_nonneg _
  have key : ((Cs + Cm : ℕ) : ℝ) * m + ((Nat.log 2 m : ℝ) + 1) ≤
      (((Cs + Cm : ℕ) : ℝ) + 1) * m * ((Nat.log 2 m : ℝ) + 1) := by
    nlinarith [mul_nonneg (mul_nonneg hCC (by linarith : (0 : ℝ) ≤ m)) hL0,
      mul_nonneg (sub_nonneg.mpr hm') (by linarith : (0 : ℝ) ≤ (Nat.log 2 m : ℝ) + 1)]
  simp only [hΨ] at hfin
  linarith [hfin, key]

end M3FAssembly

/-! ### The reduction's `H2` -/

section M3FRedA

open CategoryTheory

/-- `H2` of the reduction `...R1.H3.R2.H1.R1` (MULT3 at class 3, `δ = 0`, `C(s-1, 2) ≤ r2`),
verbatim, from the transport inputs `HypSave F` and `HypMult F`. -/
theorem mult3_redA_H2 (F : Mult3Fam) (hSv : HypSave F) (hMt : HypMult F) :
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
  obtain ⟨C, hC⟩ := mult3_z0 F hSv hMt
  refine ⟨C, fun m r1 r2 s s1 m2 m3 r3 S hS hs1 _ hne => ?_⟩
  have hSeq : S = cnt3Set m r1 r2 s 0 m2 m3 r3 := by
    rw [hS, hs1, cnt3Set, Nat.add_zero]
  have hne' : (cnt3Set m r1 r2 s 0 m2 m3 r3).Nonempty := by
    rw [← hSeq]
    exact hne
  obtain ⟨b2, k, h1, h2, h3, h4, hlog⟩ := hC m r1 r2 s m2 m3 r3 hne'
  refine ⟨b2, k, h1, h2, h3, h4, ?_⟩
  have e1 : cnt3Classes m r1 r2 s 0 m2 m3 r3 =
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' S := by
    unfold cnt3Classes
    rw [hSeq]
  rw [e1] at hlog
  rw [hs1, Nat.sub_self]
  unfold cnt3PW cnt3A at hlog
  exact hlog

end M3FRedA

end OMA.SimsLite

#print axioms OMA.SimsLite.mult3_redA_H2
#print axioms OMA.SimsLite.Mult3.m3f_cnt3Classes_le_sum
