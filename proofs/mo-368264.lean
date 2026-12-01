import OMAStatements.S_mo_368264
import Mathlib

/-!
Proof for mo-368264: yes, it can happen.

Credit: the idea is from the comments on the source question by Pace Nielsen
(https://mathoverflow.net/questions/368264): (C1) is only necessary for a primitive element when
`[L : K] = n!`, and a degree 3 Galois (cyclic) extension gives an example; the degenerate example
`f = x (x - 1)` is also his.

Witness: the cyclic cubic `f = X^3 - 3 X + 1` with roots `x_1 = 2 cos (2π/9)`,
`x_2 = x_1^2 - 2`, `x_3 = -x_1 - x_2`, and `P = X_1`. Then `t = x_1` generates `L` (the other
roots are polynomials in `x_1`), `L ≠ ℚ` since `f` has no rational root, but
`t^σ = x_{σ(1)}` agrees for `σ = id` and `σ = (2 3)`.
-/

open Polynomial OMA.S_mo_368264

/-- `2 cos (2π/9)` is a root of `X^3 - 3 X + 1`. -/
private theorem root_real : (2 * Real.cos (2 * Real.pi / 9)) ^ 3 =
    3 * (2 * Real.cos (2 * Real.pi / 9)) - 1 := by
  have h3 := Real.cos_three_mul (2 * Real.pi / 9)
  have h2 := Real.cos_two_mul (Real.pi / 3)
  rw [Real.cos_pi_div_three] at h2
  rw [show 3 * (2 * Real.pi / 9) = 2 * (Real.pi / 3) by ring, h2] at h3
  linear_combination (-2 : ℝ) * h3

/-- `X^3 - 3 X + 1` has no rational root. -/
private theorem no_rat_root (q : ℚ) (hq : q ^ 3 - 3 * q + 1 = 0) : False := by
  have hp : (X ^ 3 - C 3 * X + 1 : ℤ[X]).Monic := by monicity!
  have hr : aeval q (X ^ 3 - C 3 * X + 1 : ℤ[X]) = 0 := by
    rw [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one]
    rw [show algebraMap ℤ ℚ (3 : ℤ) = 3 by simp]
    exact hq
  obtain ⟨m, hm⟩ := isInteger_of_is_root_of_monic hp hr
  rw [← hm] at hq
  have hm' : m ^ 3 - 3 * m + 1 = 0 := by
    have : ((m ^ 3 - 3 * m + 1 : ℤ) : ℚ) = 0 := by push_cast; simpa using hq
    exact_mod_cast this
  have h1 : m ≤ 1 := by nlinarith [sq_nonneg (m - 1), sq_nonneg (m + 1)]
  have h2 : -1 ≤ m := by nlinarith [sq_nonneg (m - 1), sq_nonneg (m + 1)]
  interval_cases m <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_368264.main := by
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a ^ 3 = 3 * a - 1 :=
    ⟨((2 * Real.cos (2 * Real.pi / 9) : ℝ) : ℂ), by exact_mod_cast root_real⟩
  let x : Fin 3 → ℂ := ![a, a ^ 2 - 2, -a - (a ^ 2 - 2)]
  have hab : a ≠ a ^ 2 - 2 := fun h => by
    have : (1 : ℂ) = 0 := by linear_combination (1 / 3 : ℂ) * ha + (a / 3 + 1 / 3) * h
    exact one_ne_zero this
  have hac : a ≠ -a - (a ^ 2 - 2) := fun h => by
    have : (1 : ℂ) = 0 := by
      linear_combination (-a / 3 - 1) * ha + (a ^ 2 / 3 + a / 3 - 1) * h
    exact one_ne_zero this
  have hbc : a ^ 2 - 2 ≠ -a - (a ^ 2 - 2) := fun h => by
    have : (1 : ℂ) = 0 := by
      linear_combination (-2 * a / 3 - 1 / 3) * ha + (a ^ 2 / 3 - 1 / 3) * h
    exact one_ne_zero this
  -- `L = ℚ(a)`
  have hL : IntermediateField.adjoin ℚ {a} = IntermediateField.adjoin ℚ (Set.range x) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
    · rw [IntermediateField.adjoin_le_iff, Set.range_subset_iff]
      have h0 : a ∈ IntermediateField.adjoin ℚ {a} := IntermediateField.mem_adjoin_simple_self ℚ a
      have h2 : (2 : ℂ) ∈ IntermediateField.adjoin ℚ {a} := by
        simpa using (IntermediateField.adjoin ℚ {a}).algebraMap_mem (2 : ℚ)
      have h1 : a ^ 2 - 2 ∈ IntermediateField.adjoin ℚ {a} := sub_mem (pow_mem h0 2) h2
      intro i
      fin_cases i
      · exact h0
      · exact h1
      · exact sub_mem (neg_mem h0) h1
  refine ⟨3, X ^ 3 - 3 * X + 1, x, by norm_num, ?_, ?_, ?_, MvPolynomial.X 0, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact absurd h hab
      | exact absurd h.symm hab
      | exact absurd h hac
      | exact absurd h.symm hac
      | exact absurd h hbc
      | exact absurd h.symm hbc
  · rw [Fin.prod_univ_three]
    have hC : C a ^ 3 = 3 * C a - 1 := by
      have := congrArg C ha
      simpa only [map_sub, map_mul, map_pow, map_one, map_ofNat] using this
    show _ = (X - C a) * (X - C (a ^ 2 - 2)) * (X - C (-a - (a ^ 2 - 2)))
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat, map_sub, map_neg, map_pow,
      map_ofNat]
    linear_combination (X - C a ^ 2 - C a * (1 - X) + 1) * hC
  · intro hbot
    have ha0 : a ∈ IntermediateField.adjoin ℚ (Set.range x) :=
      IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
    rw [hbot, IntermediateField.mem_bot] at ha0
    obtain ⟨q, hq⟩ := ha0
    have h1 : algebraMap ℚ ℂ (q ^ 3 - 3 * q + 1) = algebraMap ℚ ℂ 0 := by
      simp only [map_add, map_sub, map_mul, map_pow, hq, map_one, map_ofNat, map_zero]
      linear_combination ha
    exact no_rat_root q ((algebraMap ℚ ℂ).injective h1)
  · show IntermediateField.adjoin ℚ {MvPolynomial.aeval x (MvPolynomial.X 0)} = _
    rw [MvPolynomial.aeval_X]
    exact hL
  · intro h
    have e : conjValue x (MvPolynomial.X 0) 1 =
        conjValue x (MvPolynomial.X 0) (Equiv.swap 1 2) := by
      simp only [conjValue, MvPolynomial.aeval_X, Function.comp_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      rfl
    exact absurd (h e) (by decide)
