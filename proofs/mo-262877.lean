import OMAStatements.S_mo_262877
import Mathlib

/-!
Proof. Write `D = T - T*` and `S = (T + T*)/2 = T - D/2`. By hypothesis `D π(a) ∈ K`, and
`π(a) D = -(D π(a*))* ∈ K`. Then
* `[S, π(a)]_ε = [T, π(a)]_ε - ½ D π(a) + ½ ε(a) π(a) D ∈ K`;
* `(S² - 1) π(a) = (T² - 1) π(a) - ½ T (D π(a)) - ½ D k - ½ ε(a) (D π(a)) T + ¼ D (D π(a))`
  where `k = [T, π(a)]_ε ∈ K` (using `T π(a) = k + ε(a) π(a) T`);
* `S - S* = 0`;
* `(T - S) π(a) = ½ D π(a) ∈ K`, which is the remark in the MO answer to question 262877
  (`π(a) T ≡ π(a) T*` modulo compacts, so `T` and `(T + T*)/2` differ by a compact).
-/

open OMA.S_mo_262877

theorem OMA.solution : type_of% @OMA.S_mo_262877.main := by
  intro R _ _ _ _ K hK 𝒜 h𝒜 ε T hT
  unfold IsKasparov at hT ⊢
  have hsm : ∀ (c : ℂ) (x : R), x ∈ K → c • x ∈ K := fun c x hx => by
    rw [Algebra.smul_def]; exact K.mul_mem_left _ _ hx
  obtain ⟨D, hD⟩ : ∃ D : R, D = T - star T := ⟨_, rfl⟩
  have hk : ∀ a ∈ 𝒜, T * a - ε a • (a * T) ∈ K := fun a ha => (hT a ha).1
  have hDa : ∀ a ∈ 𝒜, D * a ∈ K := fun a ha => hD ▸ (hT a ha).2.2
  have haD : ∀ a ∈ 𝒜, a * D ∈ K := by
    intro a ha
    have h1 := hK _ (hDa (star a) (h𝒜 a ha))
    have h2 : star (D * star a) = -(a * D) := by
      rw [hD]; simp only [star_mul, star_star, star_sub, mul_sub, neg_sub]
    rw [h2] at h1
    have h3 := neg_mem h1
    rwa [neg_neg] at h3
  have hh : star (1 / 2 : ℂ) = 1 / 2 := by
    first
      | simp
      | (rw [Complex.star_def]; simp)
      | simp [Complex.ext_iff]
  have hSS : star ((1 / 2 : ℂ) • (T + star T)) = (1 / 2 : ℂ) • (T + star T) := by
    rw [star_smul, star_add, star_star, hh, add_comm]
  have hS : (1 / 2 : ℂ) • (T + star T) = T - (1 / 2 : ℂ) • D := by
    rw [hD]; module
  refine ⟨fun a ha => ⟨?_, ?_, ?_⟩, fun a ha => ?_, fun γ _ hγ2 hγ3 => ?_⟩
  · rw [hS]
    have e : (T - (1 / 2 : ℂ) • D) * a - ε a • (a * (T - (1 / 2 : ℂ) • D)) =
        (T * a - ε a • (a * T)) - (1 / 2 : ℂ) • (D * a) + (ε a * (1 / 2 : ℂ)) • (a * D) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
      module
    rw [e]
    exact add_mem (sub_mem (hk a ha) (hsm _ _ (hDa a ha))) (hsm _ _ (haD a ha))
  · rw [hS]
    have e : ((T - (1 / 2 : ℂ) • D) * (T - (1 / 2 : ℂ) • D) - 1) * a =
        (T * T - 1) * a - (1 / 2 : ℂ) • (T * (D * a))
          - (1 / 2 : ℂ) • (D * (T * a - ε a • (a * T)))
          - ((1 / 2 : ℂ) * ε a) • ((D * a) * T)
          + ((1 / 2 : ℂ) * (1 / 2 : ℂ)) • (D * (D * a)) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul,
        mul_assoc, one_mul]
      module
    rw [e]
    refine add_mem (sub_mem (sub_mem (sub_mem (hT a ha).2.1 ?_) ?_) ?_) ?_
    · exact hsm _ _ (K.mul_mem_left _ _ (hDa a ha))
    · exact hsm _ _ (K.mul_mem_left _ _ (hk a ha))
    · exact hsm _ _ (K.mul_mem_right _ _ (hDa a ha))
    · exact hsm _ _ (K.mul_mem_left _ _ (hDa a ha))
  · rw [hSS, sub_self, zero_mul]
    exact zero_mem _
  · rw [hS]
    have e : (T - (T - (1 / 2 : ℂ) • D)) * a = (1 / 2 : ℂ) • (D * a) := by
      rw [sub_sub_cancel, smul_mul_assoc]
    rw [e]
    exact hsm _ _ (hDa a ha)
  · have hγs : γ * star T * γ = -star T := by
      have h := congrArg star hγ3
      simpa [star_mul, hγ2, mul_assoc] using h
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hγ3, hγs, ← neg_add, smul_neg]
