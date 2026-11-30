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
  which has no proper 2-colouring. So with `ε = 1/10` (`|R| ≤ n/10 = m/2 < m`) the claim fails
  for every `N`.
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

end OMA.P_mo_160801

open OMA.P_mo_160801 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160801.main) := by
  intro h
  obtain ⟨N, hN⟩ := h 5 (by norm_num) (1 / 10) (by norm_num)
  obtain ⟨R, hR, hbip⟩ := hN (ZMod 5 × Fin (N + 1)) (blowup (N + 1))
    (by rw [card_blowup]; omega) (oddGirth (N + 1))
    (fun v => by have := degree_ge (N + 1) v; rw [card_blowup]; omega)
  rw [card_blowup] at hR
  have hlt : (R.card : ℝ) < ((N + 1 : ℕ) : ℝ) := by
    push_cast at hR ⊢
    have : (0 : ℝ) ≤ N := by positivity
    linarith
  exact not_bip (N + 1) R (by exact_mod_cast hlt) hbip
