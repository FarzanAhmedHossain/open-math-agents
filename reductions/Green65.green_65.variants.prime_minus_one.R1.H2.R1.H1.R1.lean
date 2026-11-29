import OMAReductions.R_Green65_green_65_variants_prime_minus_one_R1_H2_R1

-- Reduction Green65.green_65.variants.prime_minus_one.R1.H2.R1.H1.R1 of step
-- Green65.green_65.variants.prime_minus_one.R1.H2.R1.H1

/-!
Split of the target (Green, On Sarkozy's theorem for shifted primes, arXiv:2206.08001, Prop 7.7 +
Prop 15.3) into the analytic choice of a good scale and the elementary construction.

* H1 (good scale; Green Prop 7.7 with sigma0 = 1/48, (7.8), Lemma 7.8): for large N there is a scale
  T in [N^c, N^(1/120)] such that the zeros of Xi_T (zeros of L(s,chi), chi primitive of conductor
  q+1 <= T, Re >= 47/48, |Im| <= T, with multiplicity) can be listed as (q j, chi j, rho j), j < J.
  The list is closed under complex conjugation (L(s, conj chi) = conj L(conj s, chi)), J <= T^4
  (crude zero count), and either (7.6) holds (sum_j N^(-sigma_j/16) <= 1/(2M)) or (7.7) holds with
  rho 0 the exceptional real zero, conductor <= T^(10^-6), and sigma_0 >= c/(conductor) (Page).
  M = 7 * 3^6 * 2^22993 is Green's constant (11.3).
* H2 (Green Sections 8-11, 13, 14, 15.3-15.6): for ANY list with these properties, the function
  Psi'(n) = Lambda_sharp(n+1) f(n) w(n), with Lambda_sharp built from the list (Definition 4.4) and a
  suitable trigonometric polynomial f = Lambda_{T^c1}^- H_{T^c1} D_{T^c2} E (l1-norm <= T^(1/40)),
  satisfies (15.10) and (15.11). The paper's argument uses only the listed properties: J << T is
  used only through J T^2 N^(11/12) (with the l1 bound of Lemma 15.4 (4)), for which J <= T^4
  suffices; the case (2) with a non-real or non-simple rho 0 implies case (1) (its conjugate or
  copy sits among j >= 1), so Prop 13.1 applies in both cases. Prop 12.1 is a theorem (step R1.H1).
`main` instantiates H2 with the list of H1, converting the finsum over zeros into the list sum.
-/

namespace OMA.R_Green65_green_65_variants_prime_minus_one_R1_H2_R1_H1_R1

open Real Finset Filter
open scoped FourierTransform ComplexConjugate Nat ArithmeticFunction.Moebius

-- Green, Proposition 7.7 (sigma0 = 1/48), (7.8) in the crude form J <= T^4, and Lemma 7.8, with the
-- zeros of Xi_T listed with multiplicity in a conjugation-closed list.
def H1 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∃ T : ℝ, (N : ℝ) ^ c ≤ T ∧ T ≤ (N : ℝ) ^ (1 / 120 : ℝ) ∧
  ∃ J : ℕ, ∃ q : ℕ → ℕ, ∃ χ : (j : ℕ) → DirichletCharacter ℂ (q j + 1), ∃ ρ : ℕ → ℂ,
  (∀ G H : (k : ℕ) → DirichletCharacter ℂ (k + 1) → ℂ → ℂ,
    ∑ k ∈ range ⌊T⌋₊, ∑ᶠ ψ ∈ {ψ : DirichletCharacter ℂ (k + 1) | ψ.IsPrimitive},
      ∑ᶠ z ∈ {z | ψ.LFunction z = 0 ∧ 47 / 48 ≤ z.re ∧ |z.im| ≤ T},
        (analyticOrderAt ψ.LFunction z).toNat * G k ψ z * H k ψ z =
      ∑ j ∈ range J, G (q j) (χ j) (ρ j) * H (q j) (χ j) (ρ j)) ∧
  (∀ j < J, (χ j).IsPrimitive ∧ (q j : ℝ) + 1 ≤ T ∧ 47 / 48 ≤ (ρ j).re ∧ (ρ j).re < 1 ∧ |(ρ j).im| ≤ T) ∧
  (∃ p : ℕ → ℕ, ∀ j < J, p j < J ∧ p (p j) = j ∧ q (p j) = q j ∧ ρ (p j) = conj (ρ j) ∧
    ∀ n : ℕ, χ (p j) n = conj (χ j n)) ∧ (J : ℝ) ≤ T ^ 4 ∧
  (let M : ℝ := 7 * 3 ^ 6 * 2 ^ 22993
  let Z : ℕ → ℝ := fun i => ∑ j ∈ Ico i J, (N : ℝ) ^ (-(1 - (ρ j).re) / 16)
  2 * M * Z 0 ≤ 1 ∨ (0 < J ∧ (ρ 0).im = 0 ∧ (q 0 : ℝ) + 1 ≤ T ^ (1 / 10 ^ 6 : ℝ) ∧
    c / ((q 0 : ℝ) + 1) ≤ 1 - (ρ 0).re ∧ (N : ℝ) ^ (-(1 - (ρ 0).re) / 16) + 2 * M * Z 1 ≤ 1))

-- Green, Sections 8-11, 13, 14 and Proposition 15.3 for an arbitrary list with the properties of H1.
def H2 : Prop := ∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ D > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ T : ℝ, (N : ℝ) ^ c ≤ T →
  T ≤ (N : ℝ) ^ (1 / 120 : ℝ) → ∀ J : ℕ, ∀ q : ℕ → ℕ, ∀ χ : (j : ℕ) → DirichletCharacter ℂ (q j + 1), ∀ ρ : ℕ → ℂ,
  (∀ j < J, (χ j).IsPrimitive ∧ (q j : ℝ) + 1 ≤ T ∧ 47 / 48 ≤ (ρ j).re ∧ (ρ j).re < 1 ∧ |(ρ j).im| ≤ T) →
  (∃ p : ℕ → ℕ, ∀ j < J, p j < J ∧ p (p j) = j ∧ q (p j) = q j ∧ ρ (p j) = conj (ρ j) ∧
    ∀ n : ℕ, χ (p j) n = conj (χ j n)) → (J : ℝ) ≤ T ^ 4 →
  (let M : ℝ := 7 * 3 ^ 6 * 2 ^ 22993
  let Z : ℕ → ℝ := fun i => ∑ j ∈ Ico i J, (N : ℝ) ^ (-(1 - (ρ j).re) / 16)
  2 * M * Z 0 ≤ 1 ∨ (0 < J ∧ (ρ 0).im = 0 ∧ (q 0 : ℝ) + 1 ≤ T ^ (1 / 10 ^ 6 : ℝ) ∧
    c / ((q 0 : ℝ) + 1) ≤ 1 - (ρ 0).re ∧ (N : ℝ) ^ (-(1 - (ρ 0).re) / 16) + 2 * M * Z 1 ≤ 1)) →
  ∃ s : Finset ℝ, ∃ b : ℝ → ℂ, ∑ α ∈ s, ‖b α‖ ≤ T ^ (1 / 40 : ℝ) ∧ ∀ Λs f w : ℕ → ℝ,
    (∀ m : ℕ, Λs m = ((∑ r ∈ Icc 1 ⌊T⌋₊, (μ r / φ r : ℂ) * ∑ a ∈ range r with a.Coprime r, (𝐞 (a * m / r) : ℂ)) -
      ∑ j ∈ range J, (m : ℂ) ^ (ρ j - 1) * ∑ r ∈ Icc 1 ((q j + 1) * ⌊T⌋₊) with q j + 1 ∣ r,
        ∑ e ∈ range r with e.Coprime r, χ j e * μ (r / (q j + 1)) * conj (χ j (r / (q j + 1) : ℕ)) *
        conj (∑ a ∈ range (q j + 1), χ j a * (𝐞 (a / (q j + 1)) : ℂ)) * 𝐞 (e * m / r) / φ r).re) →
    (∀ n : ℕ, f n = (∑ α ∈ s, b α * (𝐞 (α * n) : ℂ)).re) →
    (∀ n : ℕ, w n = exp (-(2 * n * log N / N)) / √(2 * n * log N / N)) →
    (∀ θ : ℝ, -(D * (N : ℝ) ^ (1 + ε) * T ^ (-(1 / 60000) : ℝ)) ≤
      ∑ n ∈ Icc 1 N, Λs (n + 1) * f n * w n * cos (2 * π * n * θ)) ∧
    (N : ℝ) ^ (1 - ε) * T ^ (-(1 / 500000) : ℝ) ≤ D * ∑ n ∈ Icc 1 N, Λs (n + 1) * f n * w n

theorem main : H1 → H2 → OMA.R_Green65_green_65_variants_prime_minus_one_R1_H2_R1.H1 := by
  intro hGS hCORE _
  obtain ⟨c, hc, hev⟩ := hGS
  refine ⟨c, hc, fun ε hε => ?_⟩
  obtain ⟨D, hD, hevC⟩ := hCORE c hc ε hε
  refine ⟨D, hD, ?_⟩
  filter_upwards [hev, hevC] with N hN hC
  obtain ⟨T, hT1, hT2, J, q, χ, ρ, henum, hprop, hinv, hJ, hcase⟩ := hN
  obtain ⟨s, b, hb, hC'⟩ := hC T hT1 hT2 J q χ ρ hprop hinv hJ hcase
  refine ⟨T, hT1, hT2, s, b, hb, fun Λs f w hΛ hf hw => hC' Λs f w (fun m => (hΛ m).trans ?_) hf hw⟩
  congr 2
  exact henum (fun _ _ z => (m : ℂ) ^ (z - 1)) _

end OMA.R_Green65_green_65_variants_prime_minus_one_R1_H2_R1_H1_R1
