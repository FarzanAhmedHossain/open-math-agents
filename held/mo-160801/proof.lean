import OMAStatements.S_mo_160801
import Mathlib

/-!
# mo-160801: disproof of the 'graceful degradation' claim

Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

A deterministic version of the MathOverflow answer to question 160801 (which uses random
bipartite graphs between consecutive parts of a blown-up odd cycle and observes that a constant
fraction of the vertices must be removed). We take the full blow-up of the 5-cycle:
`V = ZMod 5 × Fin m`, with `(i, a) ~ (j, b)` iff `j = i + 1` or `i = j + 1`.

* `n = 5m` and every vertex has degree `≥ m = n/5 ≥ n/500`.
* Odd girth `≥ 5`: along a walk, the first coordinate moves by an integer step sum `s` with
  `|s| ≤ ℓ`, `s ≡ ℓ (mod 2)`; on a closed walk `5 ∣ s`, so an odd `ℓ` forces `s ≠ 0` and `ℓ ≥ 5`.
* If `|R| < m`, every part `i` keeps a survivor `(i, a_i)`; these survivors form a 5-cycle,
  which has no proper 2-colouring.
* The edges of the blow-up split into `m²` edge-disjoint 5-cycles
  `(0,a), (1,b), (2,a), (3,b), (4,a+b)` (indices in `Fin m`, `m ≥ 1`); each needs a deleted
  edge, so at least `m²` edges must be deleted.
* With `ε = 1/100`: `|R| ≤ n/100 < m` and `|F| ≤ n²/100 = m²/4 < m²`, so neither deletion
  works, for every `N`.
-/

open OMA.S_mo_160801 SimpleGraph

namespace OMA.P_mo_160801

/-- The blow-up of the 5-cycle with parts of size `m`. -/
def blowup (m : ℕ) : SimpleGraph (ZMod 5 × Fin m) where
  Adj x y := y.1 = x.1 + 1 ∨ x.1 = y.1 + 1
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := by
    have key : ∀ i : ZMod 5, ¬ (i = i + 1 ∨ i = i + 1) := by decide
    exact ⟨fun x h => key x.1 h⟩

instance (m : ℕ) : DecidableRel (blowup m).Adj := fun x y =>
  inferInstanceAs (Decidable (y.1 = x.1 + 1 ∨ x.1 = y.1 + 1))

/-- Integer step sum along a walk. -/
lemma walk_sum {m : ℕ} {x y : ZMod 5 × Fin m} (w : (blowup m).Walk x y) :
    ∃ s : ℤ, -(w.length : ℤ) ≤ s ∧ s ≤ w.length ∧ Even ((w.length : ℤ) + s) ∧
      y.1 = x.1 + (s : ZMod 5) := by
  induction w with
  | nil => exact ⟨0, by simp, by simp, by simp, by simp⟩
  | @cons a b c h p ih =>
    obtain ⟨s, h1, h2, ⟨r, hr⟩, h4⟩ := ih
    have h' : b.1 = a.1 + 1 ∨ a.1 = b.1 + 1 := h
    rw [Walk.length_cons]
    rcases h' with h' | h'
    · refine ⟨s + 1, by omega, by omega, ⟨r + 1, by push_cast; omega⟩, ?_⟩
      push_cast
      linear_combination h4 + h'
    · refine ⟨s - 1, by omega, by omega, ⟨r, by push_cast; omega⟩, ?_⟩
      push_cast
      linear_combination h4 - h'

lemma oddGirth (m : ℕ) : OddGirthAtLeast (blowup m) 5 := by
  intro v w hodd
  obtain ⟨s, h1, h2, ⟨r, hr⟩, h4⟩ := walk_sum w
  have hs : ((s : ℤ) : ZMod 5) = 0 := by linear_combination -h4
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd s 5).1 hs
  obtain ⟨q, hq⟩ := hodd
  push_cast at ht
  omega

lemma degree_ge (m : ℕ) (v : ZMod 5 × Fin m) : m ≤ (blowup m).degree v := by
  rw [← card_neighborFinset_eq_degree]
  have hsub : (Finset.univ.image (fun b : Fin m => (v.1 + 1, b))) ⊆
      (blowup m).neighborFinset v := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨b, rfl⟩ := hx
    rw [mem_neighborFinset]
    exact Or.inl rfl
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)] at hc
  simpa using hc

lemma card_blowup (m : ℕ) : Fintype.card (ZMod 5 × Fin m) = 5 * m := by
  simp [Fintype.card_prod, ZMod.card]

lemma five_cycle : ∀ b0 b1 b2 b3 b4 : Bool,
    b1 ≠ b0 → b2 ≠ b1 → b3 ≠ b2 → b4 ≠ b3 → b0 ≠ b4 → False := by
  intro b0 b1 b2 b3 b4
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

/-- Deleting fewer than `m` vertices never makes the blow-up bipartite. -/
lemma not_bip (m : ℕ) (R : Finset (ZMod 5 × Fin m)) (hR : R.card < m) :
    ¬ BipartiteOff (blowup m) R := by
  rintro ⟨c, hc⟩
  have surv : ∀ i : ZMod 5, ∃ a : Fin m, (i, a) ∉ R := by
    intro i
    by_contra h
    push_neg at h
    have hsub : (Finset.univ.image (fun a : Fin m => (i, a))) ⊆ R := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨a, rfl⟩ := hx
      exact h a
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)] at hcard
    simp at hcard
    omega
  choose f hf using surv
  have key : ∀ i : ZMod 5, c (i + 1, f (i + 1)) ≠ c (i, f i) := by
    intro i
    exact (hc (i, f i) (i + 1, f (i + 1)) (hf i) (hf (i + 1)) (Or.inl rfl)).symm
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  have k3 := key 3
  have k4 := key 4
  rw [show (0 : ZMod 5) + 1 = 1 from by decide] at k0
  rw [show (1 : ZMod 5) + 1 = 2 from by decide] at k1
  rw [show (2 : ZMod 5) + 1 = 3 from by decide] at k2
  rw [show (3 : ZMod 5) + 1 = 4 from by decide] at k3
  rw [show (4 : ZMod 5) + 1 = 0 from by decide] at k4
  exact five_cycle _ _ _ _ _ k0 k1 k2 k3 k4

/-- The `(a, b)`-th 5-cycle of a decomposition of the edges of the blow-up into `m²`
edge-disjoint 5-cycles: it visits `(0,a), (1,b), (2,a), (3,b), (4,a+b)`. -/
def cyc {m : ℕ} (a b : Fin (m + 1)) (j : ZMod 5) : Fin (m + 1) :=
  if j = 4 then a + b else if j = 1 ∨ j = 3 then b else a

lemma cyc0 {m : ℕ} (a b : Fin (m + 1)) : cyc a b 0 = a := by
  unfold cyc
  rw [if_neg (show ¬ ((0 : ZMod 5) = 4)
    by decide), if_neg (show ¬ ((0 : ZMod 5) = 1 ∨ (0 : ZMod 5) = 3) by decide)]
lemma cyc1 {m : ℕ} (a b : Fin (m + 1)) : cyc a b 1 = b := by
  unfold cyc
  rw [if_neg (show ¬ ((1 : ZMod 5) = 4)
    by decide), if_pos (show (1 : ZMod 5) = 1 ∨ (1 : ZMod 5) = 3 by decide)]
lemma cyc2 {m : ℕ} (a b : Fin (m + 1)) : cyc a b 2 = a := by
  unfold cyc
  rw [if_neg (show ¬ ((2 : ZMod 5) = 4)
    by decide), if_neg (show ¬ ((2 : ZMod 5) = 1 ∨ (2 : ZMod 5) = 3) by decide)]
lemma cyc3 {m : ℕ} (a b : Fin (m + 1)) : cyc a b 3 = b := by
  unfold cyc
  rw [if_neg (show ¬ ((3 : ZMod 5) = 4)
    by decide), if_pos (show (3 : ZMod 5) = 1 ∨ (3 : ZMod 5) = 3 by decide)]
lemma cyc4 {m : ℕ} (a b : Fin (m + 1)) : cyc a b 4 = a + b := by
  unfold cyc
  rw [if_pos (show ((4 : ZMod 5) = 4) by decide)]

lemma zcases (j : ZMod 5) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
  revert j; decide

/-- An edge `(j, cyc j) - (j+1, cyc (j+1))` determines the cycle `(a, b)`. -/
lemma cyc_inj {m : ℕ} (a b a' b' : Fin (m + 1)) (j : ZMod 5)
    (h1 : cyc a b j = cyc a' b' j) (h2 : cyc a b (j + 1) = cyc a' b' (j + 1)) :
    a = a' ∧ b = b' := by
  rcases zcases j with rfl | rfl | rfl | rfl | rfl
  · rw [show (0 : ZMod 5) + 1 = 1 from by decide, cyc1, cyc1] at h2
    rw [cyc0, cyc0] at h1
    exact ⟨h1, h2⟩
  · rw [show (1 : ZMod 5) + 1 = 2 from by decide, cyc2, cyc2] at h2
    rw [cyc1, cyc1] at h1
    exact ⟨h2, h1⟩
  · rw [show (2 : ZMod 5) + 1 = 3 from by decide, cyc3, cyc3] at h2
    rw [cyc2, cyc2] at h1
    exact ⟨h1, h2⟩
  · rw [show (3 : ZMod 5) + 1 = 4 from by decide, cyc4, cyc4] at h2
    rw [cyc3, cyc3] at h1
    subst h1
    exact ⟨add_right_cancel h2, rfl⟩
  · rw [show (4 : ZMod 5) + 1 = 0 from by decide, cyc0, cyc0] at h2
    rw [cyc4, cyc4] at h1
    subst h2
    exact ⟨rfl, add_left_cancel h1⟩

/-- Deleting fewer than `m²` edges never makes the blow-up bipartite. -/
lemma edge_lb (m : ℕ) (F : Finset (Sym2 (ZMod 5 × Fin (m + 1))))
    (h : BipartiteOffEdges (blowup (m + 1)) F) : (m + 1) * (m + 1) ≤ F.card := by
  obtain ⟨c, hc⟩ := h
  have ex : ∀ p : Fin (m + 1) × Fin (m + 1), ∃ j : ZMod 5,
      s((j, cyc p.1 p.2 j), (j + 1, cyc p.1 p.2 (j + 1))) ∈ F := by
    intro p
    by_contra hne
    push_neg at hne
    have key : ∀ j : ZMod 5, c (j + 1, cyc p.1 p.2 (j + 1)) ≠ c (j, cyc p.1 p.2 j) := by
      intro j
      exact (hc (j, cyc p.1 p.2 j) (j + 1, cyc p.1 p.2 (j + 1)) (Or.inl rfl) (hne j)).symm
    have k0 := key 0
    have k1 := key 1
    have k2 := key 2
    have k3 := key 3
    have k4 := key 4
    rw [show (0 : ZMod 5) + 1 = 1 from by decide] at k0
    rw [show (1 : ZMod 5) + 1 = 2 from by decide] at k1
    rw [show (2 : ZMod 5) + 1 = 3 from by decide] at k2
    rw [show (3 : ZMod 5) + 1 = 4 from by decide] at k3
    rw [show (4 : ZMod 5) + 1 = 0 from by decide] at k4
    exact five_cycle _ _ _ _ _ k0 k1 k2 k3 k4
  choose J hJ using ex
  have hinj : Set.InjOn (fun p : Fin (m + 1) × Fin (m + 1) =>
      s((J p, cyc p.1 p.2 (J p)), (J p + 1, cyc p.1 p.2 (J p + 1))))
      (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))) := by
    intro p _ q _ hpq
    rcases Sym2.eq_iff.1 hpq with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have hj : J p = J q := congrArg Prod.fst e1
      have h1 : cyc p.1 p.2 (J p) = cyc q.1 q.2 (J q) := congrArg Prod.snd e1
      have h2 : cyc p.1 p.2 (J p + 1) = cyc q.1 q.2 (J q + 1) := congrArg Prod.snd e2
      rw [hj] at h1 h2
      obtain ⟨ha, hb⟩ := cyc_inj p.1 p.2 q.1 q.2 (J q) h1 h2
      exact Prod.ext ha hb
    · have f1 : J p = J q + 1 := congrArg Prod.fst e1
      have f2 : J p + 1 = J q := congrArg Prod.fst e2
      have hz : ∀ x : ZMod 5, x + 1 + 1 ≠ x := by decide
      rw [f1] at f2
      exact absurd f2 (hz (J q))
  have hc' := Finset.card_le_card_of_injOn _ (by intro p _; exact hJ p) hinj
  simpa [Finset.card_univ, Fintype.card_prod] using hc'

end OMA.P_mo_160801

open OMA.P_mo_160801 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160801.main) := by
  intro h
  obtain ⟨N, hN⟩ := h 5 (by norm_num) (1 / 100) (by norm_num)
  rcases hN (ZMod 5 × Fin (N + 1)) (blowup (N + 1))
    (by rw [card_blowup]; omega) (oddGirth (N + 1))
    (fun v => by have := degree_ge (N + 1) v; rw [card_blowup]; omega) with
    ⟨R, hR, hbip⟩ | ⟨F, hF, hbip⟩
  · rw [card_blowup] at hR
    have hlt : (R.card : ℝ) < ((N + 1 : ℕ) : ℝ) := by
      push_cast at hR ⊢
      have : (0 : ℝ) ≤ N := by positivity
      linarith
    exact not_bip (N + 1) R (by exact_mod_cast hlt) hbip
  · rw [card_blowup] at hF
    have hle := edge_lb N F hbip
    have hle' : ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ≤ (F.card : ℝ) := by
      exact_mod_cast hle
    push_cast at hF hle'
    have : (0 : ℝ) ≤ N := by positivity
    nlinarith
