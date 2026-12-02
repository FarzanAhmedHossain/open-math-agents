import OMAStatements.S_mo_377343

/-!
# mo-377343: Minesweeper rules for a 0/1 linear equation

Source: https://mathoverflow.net/questions/377343
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain
Credit: the four rules are the asker's; the statement was formalized by @zarnab222-dev.

For `xᵢ ∈ {0, 1}` each term satisfies `min (cᵢ) 0 ≤ cᵢ xᵢ ≤ max (cᵢ) 0`. Summing, `Σ cᵢ xᵢ` lies between
the sum of the negative coefficients and the sum of the positive ones. If it equals one of these
bounds, every term is tight, which forces `xᵢ = 1` on the coefficients of that sign and `xᵢ = 0` on
the others. If `r = 0` and all coefficients have one sign, all terms have that sign and sum to zero,
so each vanishes.
-/

namespace OMA.P_mo_377343

theorem pos_sum_eq {n : ℕ} (c : Fin n → ℚ) :
    ∑ i ∈ Finset.univ.filter (fun i => 0 < c i), c i = ∑ i, max (c i) 0 := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (not_lt.mp h)).symm

theorem neg_sum_eq {n : ℕ} (c : Fin n → ℚ) :
    ∑ i ∈ Finset.univ.filter (fun i => c i < 0), c i = ∑ i, min (c i) 0 := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · exact (min_eq_left h.le).symm
  · exact (min_eq_right (not_lt.mp h)).symm

end OMA.P_mo_377343

open OMA.P_mo_377343 in
theorem OMA.solution : type_of% @OMA.S_mo_377343.main := by
  intro n c x r hx hr
  have key1 : ∀ i, 0 ≤ max (c i) 0 - c i * x i := by
    intro i
    rcases hx i with h | h
    · rw [h, mul_zero, sub_zero]; exact le_max_right _ _
    · rw [h, mul_one, sub_nonneg]; exact le_max_left _ _
  have key2 : ∀ i, 0 ≤ c i * x i - min (c i) 0 := by
    intro i
    rcases hx i with h | h
    · rw [h, mul_zero, zero_sub, neg_nonneg]; exact min_le_right _ _
    · rw [h, mul_one, sub_nonneg]; exact min_le_left _ _
  refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 hc => ?_, fun h4 hc => ?_⟩
  · have hs : ∑ i, (max (c i) 0 - c i * x i) = 0 := by
      rw [Finset.sum_sub_distrib, hr, ← pos_sum_eq, ← h1, sub_self]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => key1 i)).mp hs
    constructor
    · intro i hi
      have := hz i (Finset.mem_univ i)
      rcases hx i with h | h
      · rw [h, mul_zero, sub_zero, max_eq_left hi.le] at this
        exfalso; linarith
      · exact h
    · intro i hi
      have := hz i (Finset.mem_univ i)
      rcases hx i with h | h
      · exact h
      · rw [h, mul_one, max_eq_right hi.le] at this
        exfalso; linarith
  · have hs : ∑ i, (c i * x i - min (c i) 0) = 0 := by
      rw [Finset.sum_sub_distrib, hr, ← neg_sum_eq, ← h2, sub_self]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => key2 i)).mp hs
    constructor
    · intro i hi
      have := hz i (Finset.mem_univ i)
      rcases hx i with h | h
      · rw [h, mul_zero, zero_sub, min_eq_left hi.le] at this
        exfalso; linarith
      · exact h
    · intro i hi
      have := hz i (Finset.mem_univ i)
      rcases hx i with h | h
      · exact h
      · rw [h, mul_one, min_eq_right hi.le] at this
        exfalso; linarith
  · have hn : ∀ i, 0 ≤ c i * x i := by
      intro i
      rcases hx i with h | h
      · rw [h, mul_zero]
      · rw [h, mul_one]; exact hc i
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp (hr.trans h3)
    intro i hi
    have := hz i (Finset.mem_univ i)
    rcases hx i with h | h
    · exact h
    · rw [h, mul_one] at this
      exfalso; linarith
  · have hn : ∀ i, c i * x i ≤ 0 := by
      intro i
      rcases hx i with h | h
      · rw [h, mul_zero]
      · rw [h, mul_one]; exact hc i
    have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hn i)).mp (hr.trans h4)
    intro i hi
    have := hz i (Finset.mem_univ i)
    rcases hx i with h | h
    · exact h
    · rw [h, mul_one] at this
      exfalso; linarith
