import OMAStatements.S_mo_159370
import Mathlib

/-!
Disproof. Any lexicographic order on `ℝ^ι` (with `ι` well ordered) is linear, but `≤_O` is
not total: `A n = n` for even `n`, `n²` for odd `n`, and `B n = n²` for even `n`, `n` for
odd `n`, are incomparable. Credit: the MO answer to question 159370 discusses why the order
does not fit the "power of R" guess; this incomparability argument is the standard one.
-/

open Filter Asymptotics OMA.S_mo_159370

private theorem key (P : ℕ → Prop) (hP : ∀ m, ∃ n ≥ m, P n) (f g : ℕ → ℕ)
    (hf : ∀ n, P n → f n = n ^ 2) (hg : ∀ n, P n → g n = n) :
    ¬ (fun n => (f n : ℝ)) =O[atTop] (fun n => (g n : ℝ)) := by
  intro h
  obtain ⟨c, hc⟩ := h.bound
  rw [eventually_atTop] at hc
  obtain ⟨N, hN⟩ := hc
  obtain ⟨n, hn, hPn⟩ := hP (N + ⌈c⌉₊ + 1)
  have h1 : ‖(f n : ℝ)‖ ≤ c * ‖(g n : ℝ)‖ := hN n (by omega)
  rw [hf n hPn, hg n hPn] at h1
  have e1 : ‖((n ^ 2 : ℕ) : ℝ)‖ = (n : ℝ) ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    push_cast
    ring
  have e2 : ‖((n : ℕ) : ℝ)‖ = (n : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [e1, e2] at h1
  have hceil := Nat.le_ceil c
  have hcn : (⌈c⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : ⌈c⌉₊ + 1 ≤ n)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  nlinarith

private theorem tend (f : ℕ → ℕ) (hf : ∀ n, n ≤ f n) : Tendsto f atTop atTop :=
  tendsto_atTop_mono hf tendsto_id

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159370.main) := by
  rintro ⟨ι, _, _, φ, -, hφ⟩
  let fA : ℕ → ℕ := fun n => if Even n then n else n ^ 2
  let fB : ℕ → ℕ := fun n => if Even n then n ^ 2 else n
  have hA : ∀ n, n ≤ fA n := by
    intro n
    show n ≤ if Even n then n else n ^ 2
    split_ifs
    · exact le_rfl
    · exact Nat.le_self_pow two_ne_zero n
  have hB : ∀ n, n ≤ fB n := by
    intro n
    show n ≤ if Even n then n ^ 2 else n
    split_ifs
    · exact Nat.le_self_pow two_ne_zero n
    · exact le_rfl
  let A : Seq := ⟨fA, tend fA hA⟩
  let B : Seq := ⟨fB, tend fB hB⟩
  rcases le_total (φ A) (φ B) with h | h
  · have hle : leO A B := (hφ A B).2 h
    exact key (fun n => ¬ Even n)
      (fun m => ⟨2 * m + 1, by omega, by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one m⟩)
      fA fB (fun n hn => by show (if Even n then n else n ^ 2) = n ^ 2; rw [if_neg hn])
      (fun n hn => by show (if Even n then n ^ 2 else n) = n; rw [if_neg hn]) hle
  · have hle : leO B A := (hφ B A).2 h
    exact key Even (fun m => ⟨2 * m, by omega, even_two_mul m⟩)
      fB fA (fun n hn => by show (if Even n then n ^ 2 else n) = n ^ 2; rw [if_pos hn])
      (fun n hn => by show (if Even n then n else n ^ 2) = n; rw [if_pos hn]) hle
