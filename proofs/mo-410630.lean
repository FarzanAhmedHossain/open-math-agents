import OMAStatements.S_mo_410630
import Mathlib

/-!
# Disproof for mo-410630: A1-A6 force neither uniqueness, nor `1 ∈ G^0`, nor unambiguous scalars

Source: https://mathoverflow.net/questions/410630
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

Two explicit models.

(a) `G = ℚ`, `g 0 = g 1 = (1/2) * ·`, every other grade `0`. A6.2 holds vacuously (`g 0 λ = λ`
forces `λ = 0`), but `1 = 1/2 + 1/2 = 1 + 0` with `1 = g 0 2 ∈ G^0`: the decomposition is not
unique.

(b) `G = ℤ`, `g 1 = id`, every other grade `0`. Uniqueness holds, but `G^0 = {0}`, so `1 ∉ G^0`;
and `λ = 1 ∈ G^1` satisfies the A6.2 identities, so the 'scalars' are ambiguous.

Credit: (b) refutes the claims `1 ∈ G^0` and 'the scalars are unambiguous' of the MathOverflow
self-answer; the comments by F Zaldivar already note that `G^0 ≠ {0}` is not derivable from the
axioms, and that uniqueness has to be assumed.
-/

open OMA.S_mo_410630

namespace OMA.P_mo_410630

/-- Coefficients of model (a). -/
def cq (r : ℕ) : ℚ := if r < 2 then 1 / 2 else 0

/-- Grade projections of model (a). -/
def gq (r : ℕ) : ℚ →+ ℚ := AddMonoidHom.mulLeft (cq r)

theorem gq_apply (r : ℕ) (x : ℚ) : gq r x = cq r * x := rfl

theorem sum_cq : ∀ n : ℕ, ∑ r ∈ Finset.range (n + 2), cq r = 1
  | 0 => by norm_num [Finset.sum_range_succ, cq]
  | n + 1 => by
      have hn : ¬ (n + 2 < 2) := by omega
      rw [show n + 1 + 2 = (n + 2) + 1 by ring, Finset.sum_range_succ, sum_cq n]
      simp [cq, hn]

theorem cq0 : cq 0 = 1 / 2 := by norm_num [cq]

theorem cq1 : cq 1 = 1 / 2 := by norm_num [cq]

theorem a6q : A6 ℚ gq := by
  refine ⟨fun A => ⟨2, fun r hr => ?_⟩, fun A N hN => ?_, fun lam hlam A r => ?_⟩
  · have h : ¬ r < 2 := by omega
    simp [gq_apply, cq, h]
  · by_cases hA : A = 0
    · subst hA
      simp
    · have h2 : 2 ≤ N := by
        by_contra hlt
        have h1 := hN 1 (by omega)
        rw [gq_apply, cq1] at h1
        apply hA
        linarith
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
      simp_rw [gq_apply]
      rw [← Finset.sum_mul, sum_cq, one_mul]
  · rw [gq_apply, cq0] at hlam
    have h0 : lam = 0 := by linarith
    subst h0
    simp

/-- The rival decomposition `1 = 1 + 0` in model (a). -/
def Bq (r : ℕ) : ℚ := if r = 0 then 1 else 0

theorem not_unique_q : ¬ Unique ℚ gq := by
  intro h
  have hB : ∀ r, Bq r ∈ Grade ℚ gq r := by
    intro r
    simp only [Grade, Set.mem_range]
    by_cases hr : r = 0
    · subst hr
      refine ⟨2, ?_⟩
      rw [gq_apply, cq0]
      norm_num [Bq]
    · exact ⟨0, by simp [gq_apply, Bq, hr]⟩
  have hs : (1 : ℚ) = ∑ r ∈ Finset.range 2, Bq r := by
    simp [Finset.sum_range_succ, Bq]
  have h0 := h 1 2 Bq hB hs 0 (by norm_num)
  rw [gq_apply, cq0] at h0
  norm_num [Bq] at h0

/-- Coefficients of model (b). -/
def cz (r : ℕ) : ℤ := if r = 1 then 1 else 0

/-- Grade projections of model (b). -/
def gz (r : ℕ) : ℤ →+ ℤ := AddMonoidHom.mulLeft (cz r)

theorem gz_apply (r : ℕ) (x : ℤ) : gz r x = cz r * x := rfl

theorem cz0 : cz 0 = 0 := by simp [cz]

theorem cz1 : cz 1 = 1 := by simp [cz]

theorem sum_cz : ∀ n : ℕ, ∑ r ∈ Finset.range (n + 2), cz r = 1
  | 0 => by simp [Finset.sum_range_succ, cz]
  | n + 1 => by
      have hn : ¬ (n + 2 = 1) := by omega
      rw [show n + 1 + 2 = (n + 2) + 1 by ring, Finset.sum_range_succ, sum_cz n]
      simp [cz, hn]

theorem a6z : A6 ℤ gz := by
  refine ⟨fun A => ⟨2, fun r hr => ?_⟩, fun A N hN => ?_, fun lam hlam A r => ?_⟩
  · have h : ¬ r = 1 := by omega
    simp [gz_apply, cz, h]
  · by_cases hA : A = 0
    · subst hA
      simp
    · have h2 : 2 ≤ N := by
        by_contra hlt
        have h1 := hN 1 (by omega)
        rw [gz_apply, cz1, one_mul] at h1
        exact hA h1
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
      simp_rw [gz_apply]
      rw [← Finset.sum_mul, sum_cz, one_mul]
  · rw [gz_apply, cz0, zero_mul] at hlam
    subst hlam
    simp

theorem unique_z : Unique ℤ gz := by
  intro A N B hB hsum r hr
  have hBz : ∀ s, s ≠ 1 → B s = 0 := by
    intro s hs
    have h := hB s
    simp only [Grade, Set.mem_range] at h
    obtain ⟨y, hy⟩ := h
    rw [← hy, gz_apply]
    simp [cz, hs]
  by_cases h1 : r = 1
  · subst h1
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr hr)
      (fun s _ hs => hBz s hs)] at hsum
    rw [gz_apply, cz1, one_mul, hsum]
  · rw [hBz r h1, gz_apply]
    simp [cz, h1]

theorem one_not_mem_z : (1 : ℤ) ∉ Grade ℤ gz 0 := by
  intro h
  simp only [Grade, Set.mem_range] at h
  obtain ⟨y, hy⟩ := h
  rw [gz_apply, cz0, zero_mul] at hy
  exact zero_ne_one hy

theorem not_q3_z : ¬ Q3 ℤ gz := by
  intro h
  have hmem : (1 : ℤ) ∈ Grade ℤ gz 1 := by
    simp only [Grade, Set.mem_range]
    exact ⟨1, by rw [gz_apply, cz1, one_mul]⟩
  have := h 1 one_ne_zero 1 hmem (fun A s => ⟨by simp, by simp⟩)
  exact one_ne_zero this

end OMA.P_mo_410630

open OMA.P_mo_410630 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410630.main) := by
  rintro (h | h | h)
  · exact not_unique_q (h ℚ gq a6q)
  · exact one_not_mem_z (h ℤ gz a6z unique_z)
  · exact not_q3_z (h ℤ gz a6z unique_z)
