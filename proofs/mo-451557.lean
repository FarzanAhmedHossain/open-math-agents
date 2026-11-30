import OMAStatements.S_mo_451557

/-!
# mo-451557: Order of growth of the number of modular primes

Source: https://mathoverflow.net/questions/451557/
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain
Credit: the argument is an elementary direct computation (no outside source needed).

The statement as formalized is false. For `n = 2 ^ k` and `p ≥ 5`, the number `p` is never a modular
prime: write `r = n % p`. If `r = 0` then `p` is composite (the only prime divisor of `2 ^ k` is `2`)
and `p = a * b` with `1 < a, b < p` gives `n ≡ a * b`. If `1 ≤ r ≤ p - 2` then
`(p - 1) * (p - r) ≡ r`. If `r = p - 1` then `p` is odd (`n` is even), `p = 2 t + 1` with `t ≥ 2`
and `2 * t = p - 1 ≡ n`. So the count of modular primes of `2 ^ k` is at most `5`, which is not
`≥ lower * sqrt (2 ^ k)` for large `k`.
-/

open Filter

namespace OMA.P_mo_451557

def isMP (n p : ℕ) : Prop :=
  1 < p ∧ ∀ a b : ℕ, 1 < a → a < p → 1 < b → b < p → ¬ Nat.ModEq n (a * b) p

noncomputable def mpCount (n : ℕ) : ℕ := {p : ℕ | isMP n p}.ncard

lemma not_mp_of_ge {k p : ℕ} (hp : 5 ≤ p) : ¬ isMP (2 ^ k) p := by
  rintro ⟨-, h⟩
  obtain ⟨q, r, hrp, hnq⟩ : ∃ q r : ℕ, r < p ∧ 2 ^ k = p * q + r :=
    ⟨2 ^ k / p, 2 ^ k % p, Nat.mod_lt _ (by omega), (Nat.div_add_mod (2 ^ k) p).symm⟩
  have hz : ((2 ^ k : ℕ) : ℤ) = p * q + r := by exact_mod_cast hnq
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · subst h0
    have hdvd : p ∣ 2 ^ k := ⟨q, by omega⟩
    by_cases hpr : p.Prime
    · have h2 : p ∣ 2 := hpr.dvd_of_dvd_pow hdvd
      have := Nat.le_of_dvd (by norm_num) h2
      omega
    · obtain ⟨m, hm, hm2, hmp⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hpr
      obtain ⟨c, hc⟩ := hm
      have hc2 : 2 ≤ c := by
        by_contra hcc
        have : c = 0 ∨ c = 1 := by omega
        rcases this with rfl | rfl <;> simp at hc <;> omega
      have hcp : c < p := by nlinarith
      exact h m c (by omega) hmp (by omega) hcp
        ((Nat.modEq_zero_iff_dvd.2 hdvd).trans (Nat.modEq_zero_iff_dvd.2 ⟨1, by omega⟩).symm)
  · by_cases hr : r = p - 1
    · have hn4 : 4 ≤ 2 ^ k := by
        have : p * q + r ≥ r := by omega
        omega
      have hk : k ≠ 0 := by
        rintro rfl
        simp at hn4
      have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 hk
      rcases Nat.even_or_odd' p with ⟨t, ht | ht⟩
      · exfalso
        have hpq : p * q = 2 * (t * q) := by rw [ht]; ring
        omega
      · have ht2 : 2 ≤ t := by omega
        refine h 2 t (by omega) (by omega) (by omega) (by omega) ?_
        refine Nat.modEq_iff_dvd.2 ⟨-(q : ℤ), ?_⟩
        have hr' : (r : ℤ) = 2 * t := by
          have : r = 2 * t := by omega
          exact_mod_cast this
        push_cast
        rw [hz, hr']
        ring
    · refine h (p - 1) (p - r) (by omega) (by omega) (by omega) (by omega) ?_
      refine Nat.modEq_iff_dvd.2 ⟨(p : ℤ) - r - 1 - q, ?_⟩
      push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : r ≤ p)]
      rw [hz]
      ring

lemma mpCount_le (k : ℕ) : mpCount (2 ^ k) ≤ 5 := by
  unfold mpCount
  have hsub : {p : ℕ | isMP (2 ^ k) p} ⊆ ((Finset.range 5 : Finset ℕ) : Set ℕ) := by
    intro p hp
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hc
    exact not_mp_of_ge (by omega) hp
  calc {p : ℕ | isMP (2 ^ k) p}.ncard
      ≤ ((Finset.range 5 : Finset ℕ) : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = 5 := by
        first
          | rw [Set.ncard_coe_finset]; simp
          | rw [Set.ncard_coe_Finset]; simp

end OMA.P_mo_451557

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_451557.main) := by
  rintro ⟨l, u, hl, hu, h⟩
  have h' : ∀ᶠ n : ℕ in atTop, l * Real.sqrt (n : ℝ) ≤ (OMA.P_mo_451557.mpCount n : ℝ) ∧
      (OMA.P_mo_451557.mpCount n : ℝ) ≤ u * Real.sqrt (n : ℝ) := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 h'
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (6 / l) ^ 2 ≤ (M : ℝ) := ⟨⌈(6 / l) ^ 2⌉₊, Nat.le_ceil _⟩
  have hk : N + M < 2 ^ (N + M) := Nat.lt_two_pow_self
  have hlow := (hN (2 ^ (N + M)) (by omega)).1
  have hc := OMA.P_mo_451557.mpCount_le (N + M)
  have hM2 : (6 / l) ^ 2 ≤ ((2 ^ (N + M) : ℕ) : ℝ) :=
    le_trans hM (by exact_mod_cast (by omega : M ≤ 2 ^ (N + M)))
  have hs : 6 / l ≤ Real.sqrt ((2 ^ (N + M) : ℕ) : ℝ) :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt hM2)
  have h6 : (6 : ℝ) ≤ l * Real.sqrt ((2 ^ (N + M) : ℕ) : ℝ) := by
    calc (6 : ℝ) = l * (6 / l) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hl.le
  have h5 : (OMA.P_mo_451557.mpCount (2 ^ (N + M)) : ℝ) ≤ 5 := by exact_mod_cast hc
  linarith
