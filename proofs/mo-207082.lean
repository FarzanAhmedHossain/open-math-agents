import OMAStatements.S_mo_207082
import Mathlib

/-!
Proof for mo-207082: for simple symmetric random walk on `ℤ^d` (`d ≥ 1`), the expected exit
time `E τ_N` from the box `[-N, N]^d` is finite and satisfies
`(N + 1)^2 ≤ E τ_N ≤ d (N + 1)^2`; in particular `E τ_N = Θ(N^2)`.

Credit: the answer at https://mathoverflow.net/questions/207082 uses the martingale
`|S_n|^2 - (const) n`, optional stopping, and the bounds `N^2 ≤ |S_τ|^2 ≤ d (N + 1)^2`.
For this walk (one coordinate moves per step) the martingale is `|S_n|^2 - n`, so
`E τ_N = E |S_τ|^2`, which gives the bounds above. Here the martingale argument is run as a
deterministic induction on the survival recursion:

* `S n x = ∑_{k < n} surv k x` (so `S n 0` are the partial sums of `E τ_N`) and
  `F n x = |x|^2 + S n x`. Using `avg_s |x + step s|^2 = |x|^2 + 1`, `F` satisfies
  `F (n+1) x = avg_s F n (x + step s)` in the box and `F (n+1) x = |x|^2` outside it
  (this is `E_x |S_{τ ∧ (n+1)}|^2 = |x|^2 + E_x (τ ∧ (n+1))`).
* On the closed box `[-(N+1), N+1]^d` (neighbours of box points stay in it), induction gives
  `F n x ≤ d (N+1)^2` and `F n x ≥ (N+1)^2 (1 - surv n x)` (a point of the closed box outside
  the box has some `|x_i| = N + 1`).
* At `x = 0`: the partial sums are `≤ d (N+1)^2`, so the series converges and
  `E τ_N ≤ d (N+1)^2`; the terms tend to `0`, so `E τ_N ≥ (N+1)^2`.
-/

open OMA.S_mo_207082 Filter Topology

namespace OMA.P_mo_207082

/-- `|x|^2`. -/
noncomputable def sqn {d : ℕ} (x : Fin d → ℤ) : ℝ := ∑ i, ((x i : ℤ) : ℝ) ^ 2

/-- Partial sums `∑_{k < n} P_x(τ > k) = E_x (τ ∧ n)`. -/
noncomputable def S (d N n : ℕ) (x : Fin d → ℤ) : ℝ :=
  ∑ k ∈ Finset.range n, surv d N k x

/-- `F n x = |x|^2 + E_x (τ ∧ n)`. -/
noncomputable def F (d N n : ℕ) (x : Fin d → ℤ) : ℝ := sqn x + S d N n x

/-- The closed box `[-(N+1), N+1]^d`. -/
abbrev inClosed (d N : ℕ) (x : Fin d → ℤ) : Prop := ∀ i, |x i| ≤ (N : ℤ) + 1

theorem sqn_nonneg {d : ℕ} (x : Fin d → ℤ) : 0 ≤ sqn x :=
  Finset.sum_nonneg fun i _ => sq_nonneg _

theorem sqn_zero {d : ℕ} : sqn (0 : Fin d → ℤ) = 0 := by
  simp [sqn]

theorem sqn_add_single {d : ℕ} (x : Fin d → ℤ) (j : Fin d) (c : ℤ) :
    sqn (x + Pi.single j c) = sqn x + 2 * (x j : ℝ) * (c : ℝ) + (c : ℝ) ^ 2 := by
  unfold sqn
  have h : ∀ i, (((x + Pi.single j c : Fin d → ℤ) i : ℤ) : ℝ) ^ 2 =
      (x i : ℝ) ^ 2 + (if i = j then 2 * (x j : ℝ) * (c : ℝ) + (c : ℝ) ^ 2 else 0) := by
    intro i
    by_cases hij : i = j
    · subst hij
      simp <;> ring
    · simp [hij]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _)]
  ring

theorem sum_sqn_step {d : ℕ} (x : Fin d → ℤ) :
    ∑ s : Fin d × Bool, sqn (x + step s) = 2 * (d : ℝ) * sqn x + 2 * (d : ℝ) := by
  rw [Fintype.sum_prod_type]
  have h : ∀ j : Fin d, ∑ b : Bool, sqn (x + step (j, b)) = 2 * sqn x + 2 := by
    intro j
    have ht : step (j, true) = Pi.single j 1 := by simp [step]
    have hf : step (j, false) = Pi.single j (-1) := by simp [step]
    rw [Fintype.sum_bool, ht, hf, sqn_add_single, sqn_add_single]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem two_d_ne_zero {d : ℕ} (hd : 1 ≤ d) : (2 * d : ℝ) ≠ 0 :=
  mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))

theorem avg_const {d : ℕ} (hd : 1 ≤ d) (c : ℝ) :
    (1 / (2 * d : ℝ)) * ∑ _s : Fin d × Bool, c = c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul]
  push_cast
  rw [← mul_assoc, mul_comm (d : ℝ) 2, one_div_mul_cancel (two_d_ne_zero hd), one_mul]

theorem surv_nonneg (d N : ℕ) : ∀ n x, 0 ≤ surv d N n x := by
  intro n
  induction n with
  | zero =>
    intro x
    simp only [surv]
    split_ifs <;> norm_num
  | succ n ih =>
    intro x
    simp only [surv]
    split_ifs
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => ih _)
    · exact le_refl 0

theorem surv_out {d N : ℕ} {x : Fin d → ℤ} (h : ¬ inBox d N x) (n : ℕ) : surv d N n x = 0 := by
  cases n <;> simp only [surv, if_neg h]

theorem F_succ {d N : ℕ} (hd : 1 ≤ d) (n : ℕ) (x : Fin d → ℤ) :
    F d N (n + 1) x = if inBox d N x then
      (1 / (2 * d : ℝ)) * ∑ s : Fin d × Bool, F d N n (x + step s) else sqn x := by
  by_cases h : inBox d N x
  · rw [if_pos h]
    have e1 : ∑ s : Fin d × Bool, F d N n (x + step s) =
        ∑ s : Fin d × Bool, sqn (x + step s) +
          ∑ k ∈ Finset.range n, ∑ s : Fin d × Bool, surv d N k (x + step s) := by
      simp only [F, S]
      rw [Finset.sum_add_distrib, Finset.sum_comm]
    have e2 : 2 * (d : ℝ) * sqn x + 2 * (d : ℝ) = (2 * (d : ℝ)) * (sqn x + 1) := by ring
    rw [e1, sum_sqn_step, mul_add, Finset.mul_sum, e2, ← mul_assoc,
      one_div_mul_cancel (two_d_ne_zero hd), one_mul]
    simp only [F, S]
    rw [Finset.sum_range_succ']
    simp only [surv, if_pos h]
    ring
  · rw [if_neg h]
    simp only [F, S, surv_out h, Finset.sum_const_zero, add_zero]

theorem neighbour {d N : ℕ} {x : Fin d → ℤ} (h : inBox d N x) (s : Fin d × Bool) :
    inClosed d N (x + step s) := by
  intro i
  have hs : |step s i| ≤ 1 := by
    rcases s with ⟨j, b⟩
    by_cases hij : i = j
    · subst hij
      cases b <;> simp [step]
    · simp [step, hij]
  obtain ⟨h1, h1'⟩ := abs_le.mp (h i)
  obtain ⟨h2, h2'⟩ := abs_le.mp hs
  rw [Pi.add_apply]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem sqn_le {d N : ℕ} {x : Fin d → ℤ} (hx : inClosed d N x) :
    sqn x ≤ (d : ℝ) * ((N : ℝ) + 1) ^ 2 := by
  unfold sqn
  calc ∑ i, ((x i : ℤ) : ℝ) ^ 2 ≤ ∑ _i : Fin d, ((N : ℝ) + 1) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : |((x i : ℤ) : ℝ)| ≤ (N : ℝ) + 1 := by exact_mod_cast hx i
        exact sq_le_sq.mpr (h1.trans (le_abs_self _))
    _ = (d : ℝ) * ((N : ℝ) + 1) ^ 2 := by simp

theorem sqn_ge {d N : ℕ} {x : Fin d → ℤ} (hx : inClosed d N x) (h : ¬ inBox d N x) :
    ((N : ℝ) + 1) ^ 2 ≤ sqn x := by
  simp only [inBox, not_forall, not_le] at h
  obtain ⟨i, hi⟩ := h
  have heq : |x i| = (N : ℤ) + 1 := le_antisymm (hx i) (Int.add_one_le_iff.mpr hi)
  have habs : |((x i : ℤ) : ℝ)| = (N : ℝ) + 1 := by exact_mod_cast heq
  have hsq : ((x i : ℤ) : ℝ) ^ 2 = ((N : ℝ) + 1) ^ 2 := by rw [← sq_abs, habs]
  unfold sqn
  rw [← hsq]
  exact Finset.single_le_sum (f := fun j => ((x j : ℤ) : ℝ) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem F_upper {d N : ℕ} (hd : 1 ≤ d) :
    ∀ n x, inClosed d N x → F d N n x ≤ (d : ℝ) * ((N : ℝ) + 1) ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro x hx
    simp only [F, S, Finset.range_zero, Finset.sum_empty, add_zero]
    exact sqn_le hx
  | succ n ih =>
    intro x hx
    rw [F_succ hd]
    split_ifs with h
    · calc (1 / (2 * d : ℝ)) * ∑ s : Fin d × Bool, F d N n (x + step s)
          ≤ (1 / (2 * d : ℝ)) * ∑ _s : Fin d × Bool, (d : ℝ) * ((N : ℝ) + 1) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum fun s _ => ih _ (neighbour h s)
        _ = (d : ℝ) * ((N : ℝ) + 1) ^ 2 := avg_const hd _
    · exact sqn_le hx

theorem F_lower {d N : ℕ} (hd : 1 ≤ d) :
    ∀ n x, inClosed d N x → ((N : ℝ) + 1) ^ 2 * (1 - surv d N n x) ≤ F d N n x := by
  intro n
  induction n with
  | zero =>
    intro x hx
    simp only [F, S, Finset.range_zero, Finset.sum_empty, add_zero]
    by_cases h : inBox d N x
    · have : surv d N 0 x = 1 := by simp only [surv, if_pos h]
      rw [this, sub_self, mul_zero]
      exact sqn_nonneg x
    · rw [surv_out h, sub_zero, mul_one]
      exact sqn_ge hx h
  | succ n ih =>
    intro x hx
    rw [F_succ hd]
    by_cases h : inBox d N x
    · rw [if_pos h]
      have hs : surv d N (n + 1) x =
          (1 / (2 * d : ℝ)) * ∑ s : Fin d × Bool, surv d N n (x + step s) := by
        simp only [surv, if_pos h]
      rw [hs]
      set c : ℝ := 1 / (2 * d : ℝ) with hc
      set K : ℝ := ((N : ℝ) + 1) ^ 2 with hK
      set A : ℝ := ∑ s : Fin d × Bool, surv d N n (x + step s) with hA
      have hc0 : 0 ≤ c := by rw [hc]; positivity
      have hsum : ∑ _s : Fin d × Bool, K - K * A ≤ ∑ s : Fin d × Bool, F d N n (x + step s) := by
        rw [hA, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun s _ => ?_
        have := ih _ (neighbour h s)
        rw [mul_sub, mul_one] at this
        linarith
      have hcB := mul_le_mul_of_nonneg_left hsum hc0
      have hKc : c * ∑ _s : Fin d × Bool, K = K := avg_const hd K
      have e : c * (∑ _s : Fin d × Bool, K - K * A) = c * ∑ _s : Fin d × Bool, K - c * (K * A) :=
        mul_sub _ _ _
      nlinarith [hcB, hKc, e]
    · rw [if_neg h, surv_out h, sub_zero, mul_one]
      exact sqn_ge hx h

theorem zero_inClosed (d N : ℕ) : inClosed d N (0 : Fin d → ℤ) := by
  intro i
  simp only [Pi.zero_apply, abs_zero]
  positivity

theorem partial_upper {d : ℕ} (hd : 1 ≤ d) (N n : ℕ) :
    ∑ k ∈ Finset.range n, surv d N k 0 ≤ (d : ℝ) * ((N : ℝ) + 1) ^ 2 := by
  have := F_upper hd n 0 (zero_inClosed d N)
  simpa [F, S, sqn_zero] using this

theorem summable_surv {d : ℕ} (hd : 1 ≤ d) (N : ℕ) : Summable (fun n : ℕ => surv d N n 0) :=
  summable_of_sum_range_le (fun n => surv_nonneg d N n 0) (partial_upper hd N)

theorem exit_upper {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    expectedExitTime d N ≤ (d : ℝ) * ((N : ℝ) + 1) ^ 2 :=
  Real.tsum_le_of_sum_range_le (fun n => surv_nonneg d N n 0) (partial_upper hd N)

theorem exit_lower {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    ((N : ℝ) + 1) ^ 2 ≤ expectedExitTime d N := by
  have hsum := summable_surv hd N
  have hlim : Tendsto (fun n : ℕ => ((N : ℝ) + 1) ^ 2 * (1 - surv d N n 0)) atTop
      (𝓝 (((N : ℝ) + 1) ^ 2 * (1 - 0))) :=
    (tendsto_const_nhds.sub hsum.tendsto_atTop_zero).const_mul _
  rw [sub_zero, mul_one] at hlim
  refine le_of_tendsto' hlim fun n => ?_
  show ((N : ℝ) + 1) ^ 2 * (1 - surv d N n 0) ≤ expectedExitTime d N
  have h1 := F_lower hd n 0 (zero_inClosed d N)
  have h2 : ∑ k ∈ Finset.range n, surv d N k 0 ≤ expectedExitTime d N :=
    hsum.sum_le_tsum _ (fun k _ => surv_nonneg d N k 0)
  have h3 : F d N n 0 = ∑ k ∈ Finset.range n, surv d N k 0 := by
    simp [F, S, sqn_zero]
  linarith

theorem solution_main :
    ∀ d : ℕ, 1 ≤ d →
      (∀ N : ℕ, Summable (fun n : ℕ => surv d N n 0)) ∧
        (fun N : ℕ => expectedExitTime d N) =Θ[Filter.atTop] (fun N : ℕ => (N : ℝ) ^ 2) := by
  intro d hd
  refine ⟨summable_surv hd, Asymptotics.IsBigO.antisymm ?_ ?_⟩
  · refine Asymptotics.IsBigO.of_bound (4 * d) (Filter.eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hlo := exit_lower hd N
    have hup := exit_upper hd N
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2),
      abs_of_nonneg (le_trans (by positivity) hlo)]
    have hk : 0 ≤ (d : ℝ) * (((N : ℝ) - 1) * (3 * (N : ℝ) + 1)) :=
      mul_nonneg hd0 (mul_nonneg (by linarith) (by positivity))
    nlinarith [hk]
  · refine Asymptotics.IsBigO.of_bound 1 (Filter.eventually_atTop.2 ⟨0, fun N _ => ?_⟩)
    have hlo := exit_lower hd N
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2),
      abs_of_nonneg (le_trans (by positivity) hlo), one_mul]
    nlinarith [hlo, hN0]

end OMA.P_mo_207082

theorem OMA.solution : type_of% @OMA.S_mo_207082.main := OMA.P_mo_207082.solution_main
