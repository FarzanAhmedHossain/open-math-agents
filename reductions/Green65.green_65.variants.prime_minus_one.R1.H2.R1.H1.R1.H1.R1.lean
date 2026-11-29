import OMAReductions.R_Green65_green_65_variants_prime_minus_one_R1_H2_R1_H1_R1

-- Reduction Green65.green_65.variants.prime_minus_one.R1.H2.R1.H1.R1.H1.R1 of step
-- Green65.green_65.variants.prime_minus_one.R1.H2.R1.H1.R1.H1 (the good scale of Green,
-- On Sarkozy's theorem for shifted primes, arXiv:2206.08001, Proposition 7.7 and Lemma 7.8).

/-!
The box is Xi_T(1/48): zeros z of L(s, psi), psi primitive of conductor k + 1 <= T, with
Re z >= 47/48 and |Im z| <= T, counted with multiplicity (Green, Definition 4.1).

* H1 (ENUM, zero enumeration): for all large T the box can be listed with multiplicity as
  (q j, chi j, rho j), j < J, in order of decreasing real part. The zero sets are finite (L(s, psi)
  is not identically zero; zeta(1) /= 0 in Mathlib), Re rho < 1 (no zeros on Re s >= 1), the list is
  closed under (k, psi, z) -> (k, conj psi, conj z) (L(s, conj psi) = conj L(conj s, psi), with equal
  orders), and J <= T^4 by the classical count N(T, chi) << T log(qT) over the <= T^2 characters.
* H2 (SCALE) is Green's Proposition 7.7 with sigma0 = 1/48: there is a scale T in [N^c, N^(1/120)]
  such that for the zeros of Xi_T listed with multiplicity in order of decreasing real part, either
  (7.6) holds, or rho 0 is a real zero of a real non-principal (hence conductor >= 3) character of
  conductor <= T^(10^-6) and (7.7) holds.
* H3 (SIEG) is Siegel's theorem on real zeros (used with eps = 1; Green's Lemma 7.8 only needs
  the weaker Page bound sigma_1 >> 1/q_1), in the form of Palomar GoldbachChainMaster.lean:12229
  `siegel_zero_free` (Linmiao Xu, linrock/math-proofs 54f2725, Apache-2.0).
`main` takes the list of H1 at the scale of H2 and gets c/(q0 + 1) <= 1 - Re rho 0 from H3.
-/

namespace OMA.R_Green65_green_65_variants_prime_minus_one_R1_H2_R1_H1_R1_H1_R1

open Real Finset Filter
open scoped ComplexConjugate

-- Enumeration of the zeros of Xi_T (with multiplicity, conjugation-closed, sorted, J <= T^4).
def H1 : Prop := ∀ᶠ T : ℝ in atTop,
  ∃ J : ℕ, ∃ q : ℕ → ℕ, ∃ χ : (j : ℕ) → DirichletCharacter ℂ (q j + 1), ∃ ρ : ℕ → ℂ,
  (∀ G H : (k : ℕ) → DirichletCharacter ℂ (k + 1) → ℂ → ℂ,
    ∑ k ∈ range ⌊T⌋₊, ∑ᶠ ψ ∈ {ψ : DirichletCharacter ℂ (k + 1) | ψ.IsPrimitive},
      ∑ᶠ z ∈ {z | ψ.LFunction z = 0 ∧ 47 / 48 ≤ z.re ∧ |z.im| ≤ T},
        (analyticOrderAt ψ.LFunction z).toNat * G k ψ z * H k ψ z =
      ∑ j ∈ range J, G (q j) (χ j) (ρ j) * H (q j) (χ j) (ρ j)) ∧
  (∀ j < J, (χ j).IsPrimitive ∧ (q j : ℝ) + 1 ≤ T ∧ 47 / 48 ≤ (ρ j).re ∧ (ρ j).re < 1 ∧ |(ρ j).im| ≤ T) ∧
  (∃ p : ℕ → ℕ, ∀ j < J, p j < J ∧ p (p j) = j ∧ q (p j) = q j ∧ ρ (p j) = conj (ρ j) ∧
    ∀ n : ℕ, χ (p j) n = conj (χ j n)) ∧ (J : ℝ) ≤ T ^ 4 ∧
  (∀ j < J, (χ j).LFunction (ρ j) = 0) ∧ (∀ i j, i ≤ j → j < J → (ρ j).re ≤ (ρ i).re)

-- Green, Proposition 7.7 (sigma0 = 1/48), for the zeros of Xi_T listed in decreasing real part.
def H2 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∃ T : ℝ, (N : ℝ) ^ c ≤ T ∧ T ≤ (N : ℝ) ^ (1 / 120 : ℝ) ∧
  ∀ J : ℕ, ∀ q : ℕ → ℕ, ∀ χ : (j : ℕ) → DirichletCharacter ℂ (q j + 1), ∀ ρ : ℕ → ℂ,
  (∀ G H : (k : ℕ) → DirichletCharacter ℂ (k + 1) → ℂ → ℂ,
    ∑ k ∈ range ⌊T⌋₊, ∑ᶠ ψ ∈ {ψ : DirichletCharacter ℂ (k + 1) | ψ.IsPrimitive},
      ∑ᶠ z ∈ {z | ψ.LFunction z = 0 ∧ 47 / 48 ≤ z.re ∧ |z.im| ≤ T},
        (analyticOrderAt ψ.LFunction z).toNat * G k ψ z * H k ψ z =
      ∑ j ∈ range J, G (q j) (χ j) (ρ j) * H (q j) (χ j) (ρ j)) →
  (∀ i j, i ≤ j → j < J → (ρ j).re ≤ (ρ i).re) →
  (let M : ℝ := 7 * 3 ^ 6 * 2 ^ 22993
  let Z : ℕ → ℝ := fun i => ∑ j ∈ Ico i J, (N : ℝ) ^ (-(1 - (ρ j).re) / 16)
  2 * M * Z 0 ≤ 1 ∨ (0 < J ∧ (ρ 0).im = 0 ∧ χ 0 ^ 2 = 1 ∧ χ 0 ≠ 1 ∧ 2 ≤ q 0 ∧
    (q 0 : ℝ) + 1 ≤ T ^ (1 / 10 ^ 6 : ℝ) ∧ (N : ℝ) ^ (-(1 - (ρ 0).re) / 16) + 2 * M * Z 1 ≤ 1))

-- Siegel's theorem on real zeros (Palomar GoldbachChainMaster.lean:12229 `siegel_zero_free`).
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q →
    ∀ χ : DirichletCharacter ℂ q, χ ^ 2 = 1 → χ ≠ 1 →
      ∀ β : ℝ, β < 1 → DirichletCharacter.LFunction χ (β : ℂ) = 0 → β ≤ 1 - c * (q : ℝ) ^ (-ε)

theorem main : H1 → H2 → H3 → OMA.R_Green65_green_65_variants_prime_minus_one_R1_H2_R1_H1_R1.H1 := by
  intro hE hS hSg
  obtain ⟨c₁, hc₁, hev⟩ := hS
  obtain ⟨c₂, hc₂, hsg⟩ := hSg 1 one_pos
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hE
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  have hNc : ∀ᶠ N : ℕ in atTop, T₀ ≤ (N : ℝ) ^ c₁ :=
    ((tendsto_rpow_atTop hc₁).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop T₀
  filter_upwards [hev, hNc, Filter.eventually_ge_atTop 1] with N hN hN0 hN1
  obtain ⟨T, hT1, hT2, hcase⟩ := hN
  obtain ⟨J, q, χ, ρ, henum, hprop, hinv, hJ, hzero, hsort⟩ := hT₀ T (hN0.trans hT1)
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  refine ⟨T, (Real.rpow_le_rpow_of_exponent_le hN1' (min_le_left _ _)).trans hT1, hT2,
    J, q, χ, ρ, henum, hprop, hinv, hJ, ?_⟩
  have h : _ ∨ _ := hcase J q χ ρ henum hsort
  rcases h with h | ⟨hJ0, him, hsq, hne, hq2, hqT, hZ⟩
  · exact Or.inl h
  · have hρ : ρ 0 = (((ρ 0).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
    have hL : DirichletCharacter.LFunction (χ 0) (((ρ 0).re : ℝ) : ℂ) = 0 := by
      rw [← hρ]; exact hzero 0 hJ0
    have hlt : (ρ 0).re < 1 := (hprop 0 hJ0).2.2.2.1
    have h3 : 3 ≤ q 0 + 1 := by omega
    have key := hsg (q 0 + 1) h3 (χ 0) hsq hne (ρ 0).re hlt hL
    rw [Nat.cast_succ, Real.rpow_neg_one] at key
    have hpos : (0 : ℝ) < (q 0 : ℝ) + 1 := by positivity
    have hinvpos : (0 : ℝ) < ((q 0 : ℝ) + 1)⁻¹ := inv_pos.mpr hpos
    have hpage : min c₁ c₂ / ((q 0 : ℝ) + 1) ≤ 1 - (ρ 0).re := by
      calc min c₁ c₂ / ((q 0 : ℝ) + 1) = min c₁ c₂ * ((q 0 : ℝ) + 1)⁻¹ := div_eq_mul_inv _ _
        _ ≤ c₂ * ((q 0 : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_right (min_le_right _ _) hinvpos.le
        _ ≤ 1 - (ρ 0).re := by linarith
    exact Or.inr ⟨hJ0, him, hqT, hpage, hZ⟩

end OMA.R_Green65_green_65_variants_prime_minus_one_R1_H2_R1_H1_R1_H1_R1
