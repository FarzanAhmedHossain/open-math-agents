import OMAStatements.S_mo_454325
import Mathlib

/-!
# Proof for mo-454325: with finite admissible coverings, `X_loc` is spatial

Source: https://mathoverflow.net/questions/454325
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

Credit: the argument is the one in the MO answer to question 454325 (Zorn's lemma on the
closed sieves containing `T` and missing `V`, using finiteness of coverings for chains; the
maximal one is the complement of a point; `∩`-closure by intersecting two coverings of `V`).

Proof. Take `V ∈ S \ T`. Zorn (starting from `T`) gives a closed sieve `P ⊇ T`, maximal with
`V ∉ P`: the union of a nonempty chain is a closed sieve since a finite covering inside the
union lies inside one member of the chain. Put `F = adm \ P`. Upward closure and cover-primality
of `F` are the two closure properties of `P`. For `E ∈ adm \ P`, the set `extS P E` of
admissible `W` having an admissible covering whose pieces lie in `P` or inside `E` is a closed
sieve (pullback, transitivity) containing `P` and `E`, so by maximality `V ∈ ext P E`.
Intersecting such coverings of `V` for `E₁` and `E₂` gives a covering of `V` whose pieces lie
in `P` or inside `E₁ ∩ E₂`; so `E₁ ∩ E₂ ∈ P` would force `V ∈ P`.
-/

open OMA.S_mo_454325

namespace OMA.P_mo_454325

/-- A finite set inside the union of a nonempty chain of sets lies in one member. -/
theorem chain_sub {α : Type} (c : Set (Set α)) (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty)
    (C : Set α) (hC : C.Finite) : C ⊆ ⋃₀ c → ∃ P ∈ c, C ⊆ P := by
  induction C, hC using Set.Finite.induction_on with
  | empty =>
    intro _
    obtain ⟨P, hP⟩ := hne
    exact ⟨P, hP, Set.empty_subset _⟩
  | @insert a s ha hs ih =>
    intro hsub
    obtain ⟨P1, hP1, haP1⟩ := Set.mem_sUnion.mp (hsub (Set.mem_insert a s))
    obtain ⟨P2, hP2, hsP2⟩ := ih ((Set.subset_insert a s).trans hsub)
    rcases eq_or_ne P1 P2 with h | h
    · subst h
      exact ⟨P1, hP1, Set.insert_subset haP1 hsP2⟩
    · rcases hc hP1 hP2 h with h' | h'
      · exact ⟨P2, hP2, Set.insert_subset (h' haP1) hsP2⟩
      · exact ⟨P1, hP1, Set.insert_subset haP1 (hsP2.trans h')⟩

variable {X : Type} (G : GTop X)

/-- Admissible `W` with an admissible covering whose pieces lie in `P` or inside `E`. -/
def extS (P : Set (Set X)) (E : Set X) : Set (Set X) :=
  {W | W ∈ G.adm ∧ ∃ C, G.cov W C ∧ ∀ A ∈ C, A ∈ P ∨ A ⊆ E}

theorem mem_extS (P : Set (Set X)) (E W : Set X) :
    W ∈ extS G P E ↔ W ∈ G.adm ∧ ∃ C, G.cov W C ∧ ∀ A ∈ C, A ∈ P ∨ A ⊆ E := Iff.rfl

theorem extS_closed (P : Set (Set X)) (hP : G.IsClosedSieve P) (E : Set X) :
    G.IsClosedSieve (extS G P E) := by
  obtain ⟨_, hPd, _⟩ := hP
  unfold GTop.IsClosedSieve
  refine ⟨fun W hW => ((mem_extS G P E W).mp hW).1, ?_, ?_⟩
  · intro U hU W hW hWU
    obtain ⟨_, C, hUC, hCP⟩ := (mem_extS G P E U).mp hU
    refine (mem_extS G P E W).mpr ⟨hW, (W ∩ ·) '' C, G.cov_pullback U W C hUC hW hWU, ?_⟩
    rintro _ ⟨A, hA, rfl⟩
    rcases hCP A hA with h | h
    · left
      exact hPd A h (W ∩ A) (G.inter_mem W A hW (G.cov_sub U C hUC hA)) Set.inter_subset_right
    · right
      exact Set.inter_subset_right.trans h
  · intro U C hUC hCQ
    have hCQ' : ∀ W ∈ C, ∃ D : Set (Set X), G.cov W D ∧ ∀ A ∈ D, A ∈ P ∨ A ⊆ E :=
      fun W hW => ((mem_extS G P E W).mp (hCQ hW)).2
    choose! D hD using hCQ'
    refine (mem_extS G P E U).mpr
      ⟨G.cov_mem U C hUC, ⋃ W ∈ C, D W, G.cov_trans U C D hUC (fun W hW => (hD W hW).1), ?_⟩
    intro A hA
    obtain ⟨W, hW, hAW⟩ := Set.mem_iUnion₂.mp hA
    exact (hD W hW).2 A hAW

theorem solution_main : type_of% @OMA.S_mo_454325.main := by
  intro X G hfin S T hS hT hST
  obtain ⟨V, hVS, hVT⟩ := Set.not_subset.mp hST
  have hVadm : V ∈ G.adm := by
    obtain ⟨hSa, _, _⟩ := hS
    exact hSa hVS
  have hchain : ∀ c ⊆ {Q : Set (Set X) | G.IsClosedSieve Q ∧ V ∉ Q}, IsChain (· ⊆ ·) c →
      c.Nonempty → ∃ ub ∈ {Q : Set (Set X) | G.IsClosedSieve Q ∧ V ∉ Q}, ∀ s ∈ c, s ⊆ ub := by
    intro c hcY hc hne
    have getQ : ∀ Q ∈ c, Q ⊆ G.adm ∧ (∀ U ∈ Q, ∀ W ∈ G.adm, W ⊆ U → W ∈ Q) ∧
        (∀ U C, G.cov U C → C ⊆ Q → U ∈ Q) ∧ V ∉ Q := by
      intro Q hQ
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hcY hQ
      exact ⟨h1, h2, h3, h4⟩
    have hcs : G.IsClosedSieve (⋃₀ c) := by
      unfold GTop.IsClosedSieve
      refine ⟨?_, ?_, ?_⟩
      · intro U hU
        obtain ⟨Q, hQ, hUQ⟩ := Set.mem_sUnion.mp hU
        exact (getQ Q hQ).1 hUQ
      · intro U hU W hW hWU
        obtain ⟨Q, hQ, hUQ⟩ := Set.mem_sUnion.mp hU
        exact Set.mem_sUnion.mpr ⟨Q, hQ, (getQ Q hQ).2.1 U hUQ W hW hWU⟩
      · intro U C hUC hC
        obtain ⟨Q, hQ, hCQ⟩ := chain_sub c hc hne C (hfin U C hUC) hC
        exact Set.mem_sUnion.mpr ⟨Q, hQ, (getQ Q hQ).2.2.1 U C hUC hCQ⟩
    have hVc : V ∉ ⋃₀ c := by
      intro hV
      obtain ⟨Q, hQ, hVQ⟩ := Set.mem_sUnion.mp hV
      exact (getQ Q hQ).2.2.2 hVQ
    have hmem : ⋃₀ c ∈ {Q : Set (Set X) | G.IsClosedSieve Q ∧ V ∉ Q} := ⟨hcs, hVc⟩
    exact ⟨⋃₀ c, hmem, fun s hs => Set.subset_sUnion_of_mem hs⟩
  have hTY : T ∈ {Q : Set (Set X) | G.IsClosedSieve Q ∧ V ∉ Q} := ⟨hT, hVT⟩
  obtain ⟨P, hTP, hPmax⟩ := zorn_subset_nonempty _ hchain T hTY
  have hPY : G.IsClosedSieve P ∧ V ∉ P := hPmax.1
  obtain ⟨hPcs, hVP⟩ := hPY
  have hPcs' := hPcs
  obtain ⟨hPa, hPd, hPc⟩ := hPcs'
  have key : ∀ E ∈ G.adm, E ∉ P → V ∈ extS G P E := by
    intro E hE hEP
    by_contra hV
    have hY : extS G P E ∈ {Q : Set (Set X) | G.IsClosedSieve Q ∧ V ∉ Q} :=
      ⟨extS_closed G P hPcs E, hV⟩
    have hsub : P ⊆ extS G P E := by
      intro W hW
      refine (mem_extS G P E W).mpr ⟨hPa hW, {W}, G.cov_refl W (hPa hW), ?_⟩
      intro A hA
      rw [Set.mem_singleton_iff.mp hA]
      exact Or.inl hW
    have hback : extS G P E ⊆ P := hPmax.2 hY hsub
    apply hEP
    apply hback
    refine (mem_extS G P E E).mpr ⟨hE, {E}, G.cov_refl E hE, ?_⟩
    intro A hA
    rw [Set.mem_singleton_iff.mp hA]
    exact Or.inr subset_rfl
  have hinter : ∀ E1 ∈ G.adm, E1 ∉ P → ∀ E2 ∈ G.adm, E2 ∉ P → E1 ∩ E2 ∉ P := by
    intro E1 hE1 hE1P E2 hE2 hE2P h12
    obtain ⟨_, C1, hC1, hC1P⟩ := (mem_extS G P E1 V).mp (key E1 hE1 hE1P)
    obtain ⟨_, C2, hC2, hC2P⟩ := (mem_extS G P E2 V).mp (key E2 hE2 hE2P)
    have hcov : G.cov V (⋃ A ∈ C1, (A ∩ ·) '' C2) := by
      refine G.cov_trans V C1 (fun A => (A ∩ ·) '' C2) hC1 ?_
      intro A hA
      have hAV : A ⊆ V := by
        rw [← G.cov_sUnion V C1 hC1]
        exact Set.subset_sUnion_of_mem hA
      exact G.cov_pullback V A C2 hC2 (G.cov_sub V C1 hC1 hA) hAV
    apply hVP
    refine hPc V _ hcov ?_
    intro B hB
    obtain ⟨A, hA, hBA⟩ := Set.mem_iUnion₂.mp hB
    obtain ⟨A2, hA2, rfl⟩ := hBA
    have hmem : A ∩ A2 ∈ G.adm :=
      G.inter_mem A A2 (G.cov_sub V C1 hC1 hA) (G.cov_sub V C2 hC2 hA2)
    rcases hC1P A hA with h1 | h1
    · exact hPd A h1 (A ∩ A2) hmem Set.inter_subset_left
    rcases hC2P A2 hA2 with h2 | h2
    · exact hPd A2 h2 (A ∩ A2) hmem Set.inter_subset_right
    exact hPd (E1 ∩ E2) h12 (A ∩ A2) hmem (Set.inter_subset_inter h1 h2)
  have hpt : G.IsPoint (G.adm \ P) := by
    unfold GTop.IsPoint
    refine ⟨fun W hW => hW.1, ⟨V, hVadm, hVP⟩, ?_, ?_, ?_⟩
    · intro U hU W hW hUW
      exact ⟨hW, fun hWP => hU.2 (hPd W hWP U hU.1 hUW)⟩
    · intro U hU W hW
      exact ⟨G.inter_mem U W hU.1 hW.1, hinter U hU.1 hU.2 W hW.1 hW.2⟩
    · intro U C hU hUC
      by_contra hno
      apply hU.2
      refine hPc U C hUC ?_
      intro W hW
      by_contra hWP
      exact hno ⟨W, hW, G.cov_sub U C hUC hW, hWP⟩
  refine ⟨G.adm \ P, hpt, ⟨V, hVS, hVadm, hVP⟩, ?_⟩
  exact Set.disjoint_left.mpr fun W hWF hWT => hWF.2 (hTP hWT)

end OMA.P_mo_454325

theorem OMA.solution : type_of% @OMA.S_mo_454325.main := OMA.P_mo_454325.solution_main
