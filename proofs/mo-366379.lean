import OMAStatements.S_mo_366379

/-!
# mo-366379: Young differential equation `Y_t = ∫_0^t Y_s dX_s` has only the zero solution

Source: https://mathoverflow.net/questions/366379
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain
Credit: the question is by @joaonevess. The argument is the standard Young (sewing) estimate,
obtained here by dyadic refinement, combined with the multiplicative weight `exp (-X)` applied
to `|Y|`, as outlined in the notes of the formal statement.

Answer: yes. Let `γ = α + β > 1`.
1. (Additivity) For `0 ≤ s ≤ t ≤ 1` the left-point sums over the dyadic partitions of `[s, t]`
   converge to `Y t - Y s`: concatenate a fine partition of `[0, s]` with the dyadic partition
   of `[s, t]` and use the hypothesis at `s` and at `t`.
2. (Young remainder) Refining a dyadic partition changes the sum by at most
   `C (2 ^ n) (L / 2 ^ (n + 1)) ^ γ`, a geometric series; hence
   `|Y t - Y s - Y s (X t - X s)| ≤ K (t - s) ^ γ`.
3. (Gronwall type step) For `u = X b - X a ≥ -1` we have `(1 + u) exp (-u) ≤ 1`, so
   `g = exp (-X) * |Y|` satisfies `g b ≤ g a + exp M * K (b - a) ^ γ` on fine partitions.
   Summing over `N` equal steps gives `g t ≤ C N ^ (1 - γ)`, which tends to `0`; so `Y t = 0`.
The converse direction is trivial since every left-point sum is zero.
-/

open OMA.S_mo_366379
open Set

namespace OMA.P_mo_366379

/-- The Hölder condition on the unit interval, as a predicate with explicit constant. -/
def Hold (f : ℝ → ℝ) (C a : ℝ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |f t - f s| ≤ C * |t - s| ^ a

/-- Left-point sum over the dyadic partition of `[s, s + L]` with `2 ^ n` pieces. -/
noncomputable def fseq (X Y : ℝ → ℝ) (s L : ℝ) (n : ℕ) : ℝ :=
  youngSum X Y (2 ^ n) (fun i : ℕ => s + (i : ℝ) * (L / 2 ^ n))

theorem div_lt_helper {a b c : ℝ} (hc : 0 < c) : a / c < b ↔ a < b * c := by
  first
    | exact div_lt_iff₀ hc
    | exact div_lt_iff hc

theorem sum_double (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), f j = ∑ i ∈ Finset.range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    rw [h2]
    simp only [Finset.sum_range_succ]
    rw [ih]
    ring

theorem sum_range_add' (f : ℕ → ℝ) (N M : ℕ) :
    ∑ x ∈ Finset.range (N + M), f x =
      ∑ x ∈ Finset.range N, f x + ∑ x ∈ Finset.range M, f (N + x) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have e : N + (M + 1) = N + M + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

theorem youngSum_add (X Y : ℝ → ℝ) (p q P : ℕ → ℝ) (N M : ℕ)
    (h1 : ∀ i < N, P i = p i) (h1' : ∀ i < N, P (i + 1) = p (i + 1))
    (h2 : ∀ j < M, P (N + j) = q j) (h2' : ∀ j < M, P (N + j + 1) = q (j + 1)) :
    youngSum X Y (N + M) P = youngSum X Y N p + youngSum X Y M q := by
  unfold youngSum
  rw [sum_range_add']
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [h1 i hi', h1' i hi']
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [h2 j hj', h2' j hj']

theorem part_mono {n : ℕ} {p : ℕ → ℝ} (hmono : ∀ i < n, p i ≤ p (i + 1)) :
    ∀ i j, i ≤ j → j ≤ n → p i ≤ p j := by
  intro i j hij hjn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  revert hij hjn
  induction k with
  | zero => intro _ _; simp
  | succ k ih =>
    intro _ hjn
    have h1 := ih (by omega) (by omega)
    have h2 := hmono (i + k) (by omega)
    exact le_trans h1 h2

theorem dbl_diff (X Y : ℝ → ℝ) (p p' q : ℕ → ℝ) (m : ℕ)
    (h1 : ∀ i, p' (2 * i) = p i) (h2 : ∀ i, p' (2 * i + 1) = q i)
    (h3 : ∀ i, p' (2 * i + 1 + 1) = p (i + 1)) :
    youngSum X Y (2 * m) p' - youngSum X Y m p =
      ∑ i ∈ Finset.range m, (Y (q i) - Y (p i)) * (X (p (i + 1)) - X (q i)) := by
  unfold youngSum
  rw [sum_double, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  beta_reduce
  rw [h3, h2, h1]
  ring

theorem term_bound (X Y : ℝ → ℝ) (CX CY α β : ℝ) (hCX : 0 ≤ CX) (hCY : 0 ≤ CY)
    (hα : 0 < α) (hβ : 0 < β) (hX : Hold X CX β) (hY : Hold Y CY α)
    (a m b d : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hm : m ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hd : 0 ≤ d) (e1 : m - a = d) (e2 : b - m = d) :
    |(Y m - Y a) * (X b - X m)| ≤ CY * CX * d ^ (α + β) := by
  have h1 := hY a ha m hm
  have h2 := hX m hm b hb
  rw [e1, abs_of_nonneg hd] at h1
  rw [e2, abs_of_nonneg hd] at h2
  rw [abs_mul]
  calc |Y m - Y a| * |X b - X m| ≤ (CY * d ^ α) * (CX * d ^ β) :=
        mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hCY (Real.rpow_nonneg hd _))
    _ = CY * CX * d ^ (α + β) := by
        rw [Real.rpow_add' hd (add_pos hα hβ).ne']
        ring

theorem dbl_bound (X Y : ℝ → ℝ) (CX CY α β : ℝ) (hCX : 0 ≤ CX) (hCY : 0 ≤ CY)
    (hα : 0 < α) (hβ : 0 < β) (hX : Hold X CX β) (hY : Hold Y CY α)
    (s h : ℝ) (m : ℕ) (hs : 0 ≤ s) (hh : 0 ≤ h) (hm : s + (m : ℝ) * h ≤ 1) :
    |youngSum X Y (2 * m) (fun i : ℕ => s + (i : ℝ) * (h / 2)) -
        youngSum X Y m (fun i : ℕ => s + (i : ℝ) * h)| ≤
      (m : ℝ) * (CY * CX * (h / 2) ^ (α + β)) := by
  have e := dbl_diff X Y (fun i : ℕ => s + (i : ℝ) * h) (fun i : ℕ => s + (i : ℝ) * (h / 2))
    (fun i : ℕ => s + (i : ℝ) * h + h / 2) m
    (fun i => by push_cast; ring) (fun i => by push_cast; ring) (fun i => by push_cast; ring)
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => CY * CX * (h / 2) ^ (α + β)) (fun i hi => ?_)).trans ?_
  · have him : i < m := Finset.mem_range.mp hi
    have hi1 : (i : ℝ) + 1 ≤ m := by
      have : i + 1 ≤ m := him
      exact_mod_cast this
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hC : 0 ≤ (i : ℝ) * h := mul_nonneg hi0 hh
    have hB : ((i : ℝ) + 1) * h ≤ (m : ℝ) * h := mul_le_mul_of_nonneg_right hi1 hh
    have hb' : s + ((i + 1 : ℕ) : ℝ) * h = s + ((i : ℝ) + 1) * h := by push_cast; ring
    have ha : s + (i : ℝ) * h ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hmid : s + (i : ℝ) * h + h / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hb : s + ((i + 1 : ℕ) : ℝ) * h ∈ Icc (0 : ℝ) 1 := by
      rw [hb']
      exact ⟨by linarith, by linarith⟩
    exact term_bound X Y CX CY α β hCX hCY hα hβ hX hY (s + (i : ℝ) * h)
      (s + (i : ℝ) * h + h / 2) (s + ((i + 1 : ℕ) : ℝ) * h) (h / 2) ha hmid hb
      (by positivity) (by ring) (by push_cast; ring)
  · simp

theorem sew_step (X Y : ℝ → ℝ) (CX CY α β : ℝ) (hCX : 0 ≤ CX) (hCY : 0 ≤ CY)
    (hα : 0 < α) (hβ : 0 < β) (hX : Hold X CX β) (hY : Hold Y CY α)
    (s L : ℝ) (hs : 0 ≤ s) (hL : 0 ≤ L) (hsL : s + L ≤ 1) (n : ℕ) :
    |fseq X Y s L (n + 1) - fseq X Y s L n| ≤
      (2 : ℝ) ^ n * (CY * CX * (L / 2 ^ (n + 1)) ^ (α + β)) := by
  have hN : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hh : L / 2 ^ (n + 1) = L / 2 ^ n / 2 := by rw [pow_succ, div_div]
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hm : s + ((2 ^ n : ℕ) : ℝ) * (L / 2 ^ n) ≤ 1 := by
    have : ((2 ^ n : ℕ) : ℝ) * (L / 2 ^ n) = L := by
      push_cast
      field_simp
    linarith
  have key := dbl_bound X Y CX CY α β hCX hCY hα hβ hX hY s (L / 2 ^ n) (2 ^ n) hs
    (by positivity) hm
  unfold fseq
  rw [hN, hh]
  push_cast at key
  exact key

theorem geo (γ r L : ℝ) (hL : 0 ≤ L) (hq : (1 / 2 : ℝ) ^ γ = 1 / 2 * r) (n : ℕ) :
    (2 : ℝ) ^ n * (L / 2 ^ (n + 1)) ^ γ = (L / 2) ^ γ * r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : L / 2 ^ (n + 1 + 1) = L / 2 ^ (n + 1) * (1 / 2) := by
      first
        | ring
        | (rw [pow_succ (2 : ℝ) (n + 1)]; field_simp)
    have h1 : (0 : ℝ) ≤ L / 2 ^ (n + 1) := by positivity
    rw [e, Real.mul_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2), hq]
    calc (2 : ℝ) ^ (n + 1) * ((L / 2 ^ (n + 1)) ^ γ * (1 / 2 * r))
        = ((2 : ℝ) ^ n * (L / 2 ^ (n + 1)) ^ γ) * r := by ring
      _ = (L / 2) ^ γ * r ^ n * r := by rw [ih]
      _ = (L / 2) ^ γ * r ^ (n + 1) := by ring

theorem sew_bound (X Y : ℝ → ℝ) (CX CY α β r : ℝ) (hCX : 0 ≤ CX) (hCY : 0 ≤ CY)
    (hα : 0 < α) (hβ : 0 < β) (hX : Hold X CX β) (hY : Hold Y CY α)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hq : (1 / 2 : ℝ) ^ (α + β) = 1 / 2 * r)
    (s L : ℝ) (hs : 0 ≤ s) (hL : 0 ≤ L) (hsL : s + L ≤ 1) (n : ℕ) :
    |fseq X Y s L n - fseq X Y s L 0| * (1 - r) ≤
      CY * CX * (L / 2) ^ (α + β) * (1 - r ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs1 := sew_step X Y CX CY α β hCX hCY hα hβ hX hY s L hs hL hsL n
    have hg := geo (α + β) r L hL hq n
    have h3 : |fseq X Y s L (n + 1) - fseq X Y s L n| ≤ CY * CX * (L / 2) ^ (α + β) * r ^ n := by
      calc |fseq X Y s L (n + 1) - fseq X Y s L n|
          ≤ (2 : ℝ) ^ n * (CY * CX * (L / 2 ^ (n + 1)) ^ (α + β)) := hs1
        _ = CY * CX * ((2 : ℝ) ^ n * (L / 2 ^ (n + 1)) ^ (α + β)) := by ring
        _ = CY * CX * ((L / 2) ^ (α + β) * r ^ n) := by rw [hg]
        _ = CY * CX * (L / 2) ^ (α + β) * r ^ n := by ring
    have h4 : |fseq X Y s L (n + 1) - fseq X Y s L 0| ≤
        CY * CX * (L / 2) ^ (α + β) * r ^ n + |fseq X Y s L n - fseq X Y s L 0| :=
      (abs_sub_le (fseq X Y s L (n + 1)) (fseq X Y s L n) (fseq X Y s L 0)).trans
        (add_le_add h3 le_rfl)
    have h5 := mul_le_mul_of_nonneg_right h4 (sub_nonneg.2 hr1.le)
    rw [pow_succ]
    first
      | linarith
      | nlinarith [h5, ih]

theorem young_limit (X Y : ℝ → ℝ)
    (hI : ∀ t ∈ Icc (0 : ℝ) 1, HasYoungIntegral X Y 0 t (Y t))
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, (t - s) / 2 ^ n < δ →
      |fseq X Y s (t - s) n - (Y t - Y s)| < ε := by
  obtain ⟨δ1, hδ1, H1⟩ := hI t ⟨by linarith, ht⟩ (ε / 2) (by positivity)
  obtain ⟨δ2, hδ2, H2⟩ := hI s ⟨hs, by linarith⟩ (ε / 2) (by positivity)
  have hδ : 0 < min δ1 δ2 := lt_min hδ1 hδ2
  refine ⟨min δ1 δ2, hδ, fun n hn => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (s / min δ1 δ2)
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg hs hδ.le) hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hsN : s / N < min δ1 δ2 := by
    rw [div_lt_helper hNpos]
    have := (div_lt_helper hδ).1 hN
    linarith
  have hc0 : 0 ≤ s / N := div_nonneg hs hNpos.le
  -- the fine partition of `[0, s]`
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℝ, p = fun i => s / N * (i : ℝ) := ⟨_, rfl⟩
  have hpi : ∀ i, p i = s / N * (i : ℝ) := fun i => by simp [hp]
  have hpart : IsPartition 0 s N p := by
    unfold IsPartition
    refine ⟨?_, ?_, ?_⟩
    · rw [hpi]; simp
    · rw [hpi]; field_simp
    · intro i _
      rw [hpi, hpi]
      push_cast
      nlinarith [hc0]
  have hmesh2 : ∀ i < N, p (i + 1) - p i < δ2 := by
    intro i _
    rw [hpi, hpi]
    push_cast
    have := lt_of_lt_of_le hsN (min_le_right _ _)
    linarith
  -- the dyadic partition of `[s, t]`
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = (t - s) / 2 ^ n := ⟨_, rfl⟩
  have hmul : (2 : ℝ) ^ n * h = t - s := by rw [hh]; field_simp
  have hh0 : 0 ≤ h := by rw [hh]; exact div_nonneg (by linarith) (by positivity)
  have hhd : h < min δ1 δ2 := by rw [hh]; exact hn
  -- the concatenated partition
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℝ, P = fun i => if i ≤ N then s / N * (i : ℝ)
      else s + ((i : ℝ) - N) * h := ⟨_, rfl⟩
  have hP1 : ∀ i, i ≤ N → P i = s / N * (i : ℝ) := by
    intro i hi
    simp [hP, hi]
  have hP2 : ∀ i, N ≤ i → P i = s + ((i : ℝ) - N) * h := by
    intro i hi
    by_cases hiN : i ≤ N
    · have hiN' : i = N := le_antisymm hiN hi
      rw [hP1 i hiN, hiN', sub_self, zero_mul, add_zero]
      field_simp
    · simp [hP, hiN]
  have hPpart : IsPartition 0 t (N + 2 ^ n) P := by
    unfold IsPartition
    refine ⟨?_, ?_, ?_⟩
    · rw [hP1 0 (Nat.zero_le N)]; simp
    · rw [hP2 (N + 2 ^ n) (Nat.le_add_right N _)]
      push_cast
      linarith [hmul]
    · intro i hi
      by_cases hiN : i + 1 ≤ N
      · rw [hP1 i (by omega), hP1 (i + 1) hiN]
        push_cast
        nlinarith [hc0]
      · rw [hP2 i (by omega), hP2 (i + 1) (by omega)]
        push_cast
        nlinarith [hh0]
  have hPmesh : ∀ i < N + 2 ^ n, P (i + 1) - P i < min δ1 δ2 := by
    intro i hi
    by_cases hiN : i + 1 ≤ N
    · rw [hP1 i (by omega), hP1 (i + 1) hiN]
      push_cast
      linarith [hsN]
    · rw [hP2 i (by omega), hP2 (i + 1) (by omega)]
      push_cast
      linarith [hhd]
  have hsum : youngSum X Y (N + 2 ^ n) P =
      youngSum X Y N p + youngSum X Y (2 ^ n) (fun j : ℕ => s + (j : ℝ) * h) := by
    apply youngSum_add X Y p (fun j : ℕ => s + (j : ℝ) * h) P N (2 ^ n)
    · intro i hi
      rw [hP1 i hi.le, hpi]
    · intro i hi
      rw [hP1 (i + 1) (by omega), hpi]
    · intro j hj
      rw [hP2 (N + j) (Nat.le_add_right N j)]
      push_cast
      ring
    · intro j hj
      rw [hP2 (N + j + 1) (by omega)]
      push_cast
      ring
  have hf : fseq X Y s (t - s) n = youngSum X Y (2 ^ n) (fun j : ℕ => s + (j : ℝ) * h) := by
    subst hh
    rfl
  have hT := H1 (N + 2 ^ n) P hPpart
    (fun i hi => lt_of_lt_of_le (hPmesh i hi) (min_le_left _ _))
  have hS := H2 N p hpart hmesh2
  rw [hsum] at hT
  rw [hf]
  rw [abs_lt] at hT hS ⊢
  constructor <;> linarith [hT.1, hT.2, hS.1, hS.2]

theorem local_est (X Y : ℝ → ℝ) (CX CY α β : ℝ) (hCX : 0 ≤ CX) (hCY : 0 ≤ CY)
    (hα : 0 < α) (hβ : 0 < β) (hX : Hold X CX β) (hY : Hold Y CY α) (hγ : 1 < α + β)
    (hI : ∀ t ∈ Icc (0 : ℝ) 1, HasYoungIntegral X Y 0 t (Y t)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      |Y t - Y s - Y s * (X t - X s)| ≤ K * (t - s) ^ (α + β) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (1 / 2 : ℝ) ^ (α + β - 1) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := by
    rw [hr]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hq : (1 / 2 : ℝ) ^ (α + β) = 1 / 2 * r := by
    have h := Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2) 1 (α + β - 1)
    rw [Real.rpow_one] at h
    rw [show (1 : ℝ) + (α + β - 1) = α + β by ring] at h
    rw [h, hr]
  have h1r : (1 - r) ≠ 0 := by
    intro h0
    linarith
  refine ⟨CY * CX / (1 - r), div_nonneg (mul_nonneg hCY hCX) (by linarith), ?_⟩
  intro s t hs hst ht
  by_contra hcon
  push_neg at hcon
  have hf0 : fseq X Y s (t - s) 0 = Y s * (X t - X s) := by
    have e : s + (t - s) = t := by ring
    unfold fseq youngSum
    simp [e]
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = |Y t - Y s - Y s * (X t - X s)| -
      CY * CX / (1 - r) * (t - s) ^ (α + β) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; linarith
  obtain ⟨δ, hδ, hlim⟩ := young_limit X Y hI s t hs hst ht ε hεpos
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((t - s) / δ) (by norm_num : (1 : ℝ) < 2)
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hLn : (t - s) / 2 ^ n < δ := by
    rw [div_lt_helper h2n]
    have := (div_lt_helper hδ).1 hn
    linarith
  have h1 := hlim n hLn
  have h2 := sew_bound X Y CX CY α β r hCX hCY hα hβ hX hY hr0.le hr1 hq s (t - s) hs
    (by linarith) (by linarith) n
  have hA0 : 0 ≤ CY * CX * ((t - s) / 2) ^ (α + β) :=
    mul_nonneg (mul_nonneg hCY hCX) (Real.rpow_nonneg (by linarith) _)
  have hA : CY * CX * ((t - s) / 2) ^ (α + β) ≤ CY * CX * (t - s) ^ (α + β) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)) (mul_nonneg hCY hCX)
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0.le n
  have hD1 : |fseq X Y s (t - s) n - fseq X Y s (t - s) 0| * (1 - r) ≤
      CY * CX * (t - s) ^ (α + β) := by
    nlinarith [mul_nonneg hA0 hrn]
  have hK : CY * CX / (1 - r) * (1 - r) = CY * CX := by field_simp
  have hD : |fseq X Y s (t - s) n - fseq X Y s (t - s) 0| ≤
      CY * CX / (1 - r) * (t - s) ^ (α + β) := by
    refine le_of_mul_le_mul_right ?_ (sub_pos.2 hr1)
    calc |fseq X Y s (t - s) n - fseq X Y s (t - s) 0| * (1 - r)
        ≤ CY * CX * (t - s) ^ (α + β) := hD1
      _ = (CY * CX / (1 - r) * (1 - r)) * (t - s) ^ (α + β) := by rw [hK]
      _ = CY * CX / (1 - r) * (t - s) ^ (α + β) * (1 - r) := by ring
  have h3 : |Y t - Y s - Y s * (X t - X s)| ≤
      |Y t - Y s - fseq X Y s (t - s) n| +
        |fseq X Y s (t - s) n - fseq X Y s (t - s) 0| := by
    rw [← hf0]
    exact abs_sub_le (Y t - Y s) (fseq X Y s (t - s) n) (fseq X Y s (t - s) 0)
  rw [abs_sub_comm] at h1
  linarith [hε]

theorem one_step (xa xb ya yb R u : ℝ) (hu : xb = xa + u) (hu1 : -1 ≤ u)
    (hy : yb = ya * (1 + u) + R) :
    Real.exp (-xb) * |yb| ≤ Real.exp (-xa) * |ya| + Real.exp (-xb) * |R| := by
  have h1u : 0 ≤ 1 + u := by linarith
  have habs : |yb| ≤ |ya| * (1 + u) + |R| := by
    rw [hy, abs_le]
    have a1 : -ya * (1 + u) ≤ |ya| * (1 + u) := mul_le_mul_of_nonneg_right (neg_le_abs ya) h1u
    have a2 : ya * (1 + u) ≤ |ya| * (1 + u) := mul_le_mul_of_nonneg_right (le_abs_self ya) h1u
    have a3 := neg_abs_le R
    have a4 := le_abs_self R
    constructor
    · nlinarith [a1, a2, a3, a4]
    · nlinarith [a1, a2, a3, a4]
  have hexp : Real.exp (-xb) = Real.exp (-xa) * Real.exp (-u) := by
    rw [hu, neg_add, Real.exp_add]
  have hk : Real.exp (-u) * (1 + u) ≤ 1 := by
    have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have h2 : Real.exp (-u) * Real.exp u = 1 := by
      rw [← Real.exp_add]
      simp
    calc Real.exp (-u) * (1 + u) ≤ Real.exp (-u) * Real.exp u :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 1 := h2
  have hg : 0 ≤ Real.exp (-xa) * |ya| := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  calc Real.exp (-xb) * |yb| ≤ Real.exp (-xb) * (|ya| * (1 + u) + |R|) :=
        mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le
    _ = (Real.exp (-xa) * |ya|) * (Real.exp (-u) * (1 + u)) + Real.exp (-xb) * |R| := by
        rw [hexp]
        ring
    _ ≤ (Real.exp (-xa) * |ya|) * 1 + Real.exp (-xb) * |R| := by
        have := mul_le_mul_of_nonneg_left hk hg
        linarith
    _ = Real.exp (-xa) * |ya| + Real.exp (-xb) * |R| := by ring

theorem grid_bound (X Y : ℝ → ℝ) (α β CX M K : ℝ) (hγ : 1 < α + β) (hCX : 0 ≤ CX) (hK : 0 ≤ K)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, |X t| ≤ M) (hX : Hold X CX β) (hY0 : Y 0 = 0)
    (hloc : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      |Y t - Y s - Y s * (X t - X s)| ≤ K * (t - s) ^ (α + β))
    (t c : ℝ) (N : ℕ) (hc0 : 0 ≤ c) (hcN : c * N = t) (ht1 : t ≤ 1)
    (hCN : CX * c ^ β ≤ 1) :
    Real.exp (-X t) * |Y t| ≤ N * (Real.exp M * K * c ^ (α + β)) := by
  have hgrid : ∀ k : ℕ, k ≤ N → c * k ∈ Icc (0 : ℝ) 1 := by
    intro k hk
    have hk' : (k : ℝ) ≤ N := Nat.cast_le.mpr hk
    refine ⟨mul_nonneg hc0 (Nat.cast_nonneg k), ?_⟩
    calc c * k ≤ c * N := mul_le_mul_of_nonneg_left hk' hc0
      _ = t := hcN
      _ ≤ 1 := ht1
  have hind : ∀ k : ℕ, k ≤ N →
      Real.exp (-X (c * k)) * |Y (c * k)| ≤ k * (Real.exp M * K * c ^ (α + β)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [hY0]
    | succ k ih =>
      intro hk
      have ih' := ih (Nat.le_of_succ_le hk)
      have ha : c * (k : ℝ) ∈ Icc (0 : ℝ) 1 := hgrid k (Nat.le_of_succ_le hk)
      have e2 : c * ((k + 1 : ℕ) : ℝ) = c * k + c := by push_cast; ring
      have hb : c * (k : ℝ) + c ∈ Icc (0 : ℝ) 1 := by
        have := hgrid (k + 1) hk
        rwa [e2] at this
      have hu : |X (c * k + c) - X (c * k)| ≤ 1 := by
        have h := hX _ ha _ hb
        rw [show c * (k : ℝ) + c - c * k = c by ring, abs_of_nonneg hc0] at h
        exact h.trans hCN
      have hu1 : -1 ≤ X (c * k + c) - X (c * k) := (abs_le.mp hu).1
      have hR := hloc (c * k) (c * k + c) ha.1 (by linarith) hb.2
      rw [show c * (k : ℝ) + c - c * k = c by ring] at hR
      have hstep := one_step (X (c * k)) (X (c * k + c)) (Y (c * k)) (Y (c * k + c))
        (Y (c * k + c) - Y (c * k) - Y (c * k) * (X (c * k + c) - X (c * k)))
        (X (c * k + c) - X (c * k)) (by ring) hu1 (by ring)
      have hexp : Real.exp (-X (c * k + c)) ≤ Real.exp M := by
        apply Real.exp_le_exp.mpr
        have h1 := hM _ hb
        have h2 := neg_le_abs (X (c * k + c))
        linarith
      have hRb : Real.exp (-X (c * k + c)) *
          |Y (c * k + c) - Y (c * k) - Y (c * k) * (X (c * k + c) - X (c * k))| ≤
          Real.exp M * (K * c ^ (α + β)) :=
        mul_le_mul hexp hR (abs_nonneg _) (Real.exp_pos M).le
      rw [e2]
      push_cast
      linarith
  have := hind N le_rfl
  rw [hcN] at this
  exact this

theorem forward (X Y : ℝ → ℝ) (α β CX M K : ℝ) (hβ : 0 < β) (hγ : 1 < α + β)
    (hCX : 0 ≤ CX) (hK : 0 ≤ K)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, |X t| ≤ M) (hX : Hold X CX β) (hY0 : Y 0 = 0)
    (hloc : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      |Y t - Y s - Y s * (X t - X s)| ≤ K * (t - s) ^ (α + β))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Y t = 0 := by
  obtain ⟨ht0, ht1⟩ := ht
  have hrp : ∀ e : ℝ, 0 < e →
      Filter.Tendsto (fun N : ℕ => (t / N) ^ e) Filter.atTop (nhds 0) := by
    intro e he
    have h1 := (tendsto_const_div_atTop_nhds_zero_nat t).rpow_const (Or.inr he.le)
    simpa [Real.zero_rpow he.ne'] using h1
  have hE : Filter.Tendsto (fun N : ℕ => Real.exp M * K * t * (t / N) ^ (α + β - 1))
      Filter.atTop (nhds 0) := by
    have := (hrp (α + β - 1) (by linarith)).const_mul (Real.exp M * K * t)
    simpa using this
  have hs : Filter.Tendsto (fun N : ℕ => CX * (t / N) ^ β) Filter.atTop (nhds 0) := by
    have := (hrp β hβ).const_mul CX
    simpa using this
  have hev : ∀ᶠ N : ℕ in Filter.atTop, CX * (t / N) ^ β < 1 :=
    hs.eventually (gt_mem_nhds one_pos)
  have hle : Real.exp (-X t) * |Y t| ≤ 0 := by
    refine ge_of_tendsto hE ?_
    filter_upwards [hev, Filter.eventually_ge_atTop 1] with N hN hN1
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    have hcN : t / N * N = t := by field_simp
    have hg := grid_bound X Y α β CX M K hγ hCX hK hM hX hY0 hloc t (t / N) N
      (div_nonneg ht0 hNpos.le) hcN ht1 hN.le
    have hcγ : (t / N) ^ (α + β) = (t / N) ^ (α + β - 1) * (t / N) := by
      have h := Real.rpow_add' (div_nonneg ht0 hNpos.le)
        (show α + β - 1 + 1 ≠ 0 by intro h0; linarith)
      rw [Real.rpow_one, show α + β - 1 + 1 = α + β by ring] at h
      exact h
    have hNc : (N : ℝ) * (t / N) = t := by field_simp
    calc Real.exp (-X t) * |Y t| ≤ N * (Real.exp M * K * (t / N) ^ (α + β)) := hg
      _ = Real.exp M * K * t * (t / N) ^ (α + β - 1) := by
        rw [hcγ]
        linear_combination (Real.exp M * K * (t / N) ^ (α + β - 1)) * hNc
  by_contra hne
  have := mul_pos (Real.exp_pos (-X t)) (abs_pos.2 hne)
  linarith

end OMA.P_mo_366379

open OMA.P_mo_366379

theorem OMA.solution : type_of% @OMA.S_mo_366379.main := by
  intro X Y α β hβ0 hβ1 hαβ hMex hXh hYh
  obtain ⟨M, hM⟩ := hMex
  obtain ⟨CX, hCX, hX⟩ := hXh
  obtain ⟨CY, hCY, hY⟩ := hYh
  constructor
  · rintro ⟨hY0, hI⟩ t ht
    have hα : 0 < α := by linarith
    have hγ : 1 < α + β := by linarith
    obtain ⟨K, hK, hloc⟩ := local_est X Y CX CY α β hCX hCY hα hβ0 hX hY hγ hI
    exact forward X Y α β CX M K hβ0 hγ hCX hK hM hX hY0 hloc t ht
  · intro hz
    refine ⟨hz 0 ⟨le_refl _, zero_le_one⟩, fun t ht => ?_⟩
    unfold HasYoungIntegral
    intro ε hε
    refine ⟨1, one_pos, ?_⟩
    intro n p hp _
    obtain ⟨hp0, hpn, hmono⟩ := hp
    have hzero : youngSum X Y n p = 0 := by
      unfold youngSum
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : i < n := Finset.mem_range.mp hi
      have h1 := part_mono hmono 0 i (Nat.zero_le _) hi'.le
      have h2 := part_mono hmono i n hi'.le le_rfl
      have hmem : p i ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
      rw [hz _ hmem, zero_mul]
    rw [hzero, hz t ht]
    simpa using hε
