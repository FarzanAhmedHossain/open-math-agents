import OMAReductions.R_Green65_green_65_variants_prime_minus_one_R1_H2_R1

-- Reduction Green65.green_65.variants.prime_minus_one.R1.H2.R1.H2.R1 of step
-- Green65.green_65.variants.prime_minus_one.R1.H2.R1.H2 (Green, Lemma 15.2, arXiv:2206.08001).

/-!
Target: Green's Lemma 15.2 for an arbitrary real trigonometric polynomial f = Re (sum b_a e(a n)):
the cost of replacing Lambda'(n+1) (log p on primes p = n+1) by Lambda_sharp(n+1) in the weighted
cosine sum against w(n) = exp(-n/Y)/sqrt(n/Y), Y = N/(2 log N), for 1 <= T <= N^(1/120).
`Λs` below is the real part of Lambda_sharp = Lambda_{#,T,1/48} (Definitions 4.1-4.4; it is real by
Lemma 4.5), written out exactly as in the parent step.

* H1 (SA) is Green's Proposition 4.6 (second statement, with Lambda'), for sigma0 = 1/48 and
  Q = T <= N^(1/100) (a sub-range of Green's Q <= N^(sigma0)), in the form
  sum_{n <= N} (Lambda'(n) - Lambda_sharp(n)) e(n theta) << N^(1+eps) T^(-1/6).
* H2 (PB) is a crude pointwise bound |Lambda_sharp(m)| << T^6 for all m >= 1, uniformly in T >= 1:
  |Lambda_T(m)| <= T, |m^(rho-1)| <= 1, |F_{chi,T}(m)| <= T |tau(chi)| <= T^2, and the zero count
  |Xi_T| << T^4 (number of zeros of L(s,chi) in the box is << T log(qT), summed over the at most T^2
  characters of conductor <= T, zeta included). Green uses the sharper |Lambda_sharp(n)| <~ J <~ T
  ((6.15) with (7.8), proof of Lemma 15.2).
* H3 (ABEL) is the elementary transfer from the unweighted exponential-sum bound at every scale
  M >= max(N0, T^100) and the pointwise bound to the weighted trigonometric-polynomial bound, by
  expanding f(n) cos(2 pi n theta) into exponentials and Abel summation against the decreasing weight
  w (sum_{n <= N} w(n) <= 2 sqrt(Y N); the range n < T^100 <= N^(5/6) contributes
  << N^(1/20) sqrt(N^(11/6)) = o(N^(1 - 1/1440))). This replaces Green's use of the decomposition
  w = w0 + w1 of Proposition 12.1 (6), which is therefore not needed.
`main` only instantiates H3 with g = Lambda' - Λs, using H1 for the first premise and H2 for the second.
-/

namespace OMA.R_Green65_green_65_variants_prime_minus_one_R1_H2_R1_H2_R1

open Real Finset Filter
open scoped FourierTransform ComplexConjugate Nat ArithmeticFunction.Moebius

-- Green, Proposition 4.6 (with Lambda', sigma0 = 1/48), for T <= N^(1/100).
def H1 : Prop := ∀ ε > (0 : ℝ), ∃ D : ℝ, ∀ᶠ N : ℕ in atTop,
  ∀ T : ℝ, 1 ≤ T → T ≤ (N : ℝ) ^ (1 / 100 : ℝ) → ∀ Λs : ℕ → ℝ,
    (∀ m : ℕ, Λs m = ((∑ q ∈ Icc 1 ⌊T⌋₊, (μ q / φ q : ℂ) * ∑ a ∈ range q with a.Coprime q, (𝐞 (a * m / q) : ℂ)) -
        ∑ q ∈ range ⌊T⌋₊, ∑ᶠ χ ∈ {χ : DirichletCharacter ℂ (q + 1) | χ.IsPrimitive},
          ∑ᶠ ρ ∈ {ρ | χ.LFunction ρ = 0 ∧ 47 / 48 ≤ ρ.re ∧ |ρ.im| ≤ T},
            (analyticOrderAt χ.LFunction ρ).toNat * (m : ℂ) ^ (ρ - 1) *
            ∑ r ∈ Icc 1 ((q + 1) * ⌊T⌋₊) with q + 1 ∣ r, ∑ b ∈ range r with b.Coprime r,
              χ b * μ (r / (q + 1)) * conj (χ (r / (q + 1) : ℕ)) *
              conj (∑ a ∈ range (q + 1), χ a * (𝐞 (a / (q + 1)) : ℂ)) * 𝐞 (b * m / r) / φ r).re) →
    ∀ θ : ℝ, ‖∑ n ∈ Icc 1 N, (((if n.Prime then Real.log n else 0) - Λs n : ℝ) : ℂ) * (𝐞 (n * θ) : ℂ)‖ ≤
      D * (N : ℝ) ^ (1 + ε) * T ^ (-(1 / 6) : ℝ)

-- Crude pointwise bound for Lambda_sharp (trivial bounds and a crude zero count).
def H2 : Prop := ∃ D : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ Λs : ℕ → ℝ,
    (∀ m : ℕ, Λs m = ((∑ q ∈ Icc 1 ⌊T⌋₊, (μ q / φ q : ℂ) * ∑ a ∈ range q with a.Coprime q, (𝐞 (a * m / q) : ℂ)) -
        ∑ q ∈ range ⌊T⌋₊, ∑ᶠ χ ∈ {χ : DirichletCharacter ℂ (q + 1) | χ.IsPrimitive},
          ∑ᶠ ρ ∈ {ρ | χ.LFunction ρ = 0 ∧ 47 / 48 ≤ ρ.re ∧ |ρ.im| ≤ T},
            (analyticOrderAt χ.LFunction ρ).toNat * (m : ℂ) ^ (ρ - 1) *
            ∑ r ∈ Icc 1 ((q + 1) * ⌊T⌋₊) with q + 1 ∣ r, ∑ b ∈ range r with b.Coprime r,
              χ b * μ (r / (q + 1)) * conj (χ (r / (q + 1) : ℕ)) *
              conj (∑ a ∈ range (q + 1), χ a * (𝐞 (a / (q + 1)) : ℂ)) * 𝐞 (b * m / r) / φ r).re) →
    ∀ m : ℕ, 1 ≤ m → |Λs m| ≤ D * T ^ 6

-- Abel summation transfer to the weighted trigonometric-polynomial sum (elementary).
def H3 : Prop := ∀ ε > (0 : ℝ), ∀ C₁ C₂ : ℝ, ∀ N₀ : ℕ, ∃ D : ℝ, ∀ᶠ N : ℕ in atTop,
  ∀ T : ℝ, 1 ≤ T → T ≤ (N : ℝ) ^ (1 / 120 : ℝ) → ∀ g : ℕ → ℝ,
    (∀ M : ℕ, N₀ ≤ M → T ≤ (M : ℝ) ^ (1 / 100 : ℝ) → ∀ θ : ℝ,
      ‖∑ n ∈ Icc 1 M, (g n : ℂ) * (𝐞 (n * θ) : ℂ)‖ ≤ C₁ * (M : ℝ) ^ (1 + ε) * T ^ (-(1 / 6) : ℝ)) →
    (∀ m : ℕ, 1 ≤ m → |g m| ≤ C₂ * T ^ 6 + Real.log m) →
    ∀ s : Finset ℝ, ∀ b : ℝ → ℂ, ∀ f w : ℕ → ℝ,
      (∀ n : ℕ, f n = (∑ α ∈ s, b α * (𝐞 (α * n) : ℂ)).re) →
      (∀ n : ℕ, w n = exp (-(2 * n * log N / N)) / √(2 * n * log N / N)) →
      ∀ θ : ℝ, |∑ n ∈ Icc 1 N, g (n + 1) * f n * w n * cos (2 * π * n * θ)| ≤
        D * (N : ℝ) ^ (1 + ε) * T ^ (-(1 / 12) : ℝ) * ∑ α ∈ s, ‖b α‖

lemma pointwise (D T : ℝ) (Λs : ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m) (h : |Λs m| ≤ D * T ^ 6) :
    |(if m.Prime then Real.log m else 0) - Λs m| ≤ D * T ^ 6 + Real.log m := by
  have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have h1 : |(if m.Prime then Real.log m else 0)| ≤ Real.log m := by
    split_ifs
    · rw [abs_of_nonneg hlog]
    · rw [abs_zero]; exact hlog
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp h
  rw [abs_le]
  constructor <;> linarith

theorem main : H1 → H2 → H3 → OMA.R_Green65_green_65_variants_prime_minus_one_R1_H2_R1.H2 := by
  intro hSA hPB hAB _ ε hε
  obtain ⟨D₁, hD₁⟩ := hSA ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hD₁
  obtain ⟨D₂, hD₂⟩ := hPB
  obtain ⟨D, hD⟩ := hAB ε hε D₁ D₂ N₀
  refine ⟨D, ?_⟩
  filter_upwards [hD] with N hN
  intro T hT1 hT s b Λs f w hΛs hf hw θ
  exact hN T hT1 hT (fun n : ℕ => (if n.Prime then Real.log n else 0) - Λs n)
    (fun M hM hTM θ' => hN₀ M hM T hT1 hTM Λs hΛs θ')
    (fun m hm => pointwise D₂ T Λs m hm (hD₂ T hT1 Λs hΛs m hm)) s b f w hf hw θ

end OMA.R_Green65_green_65_variants_prime_minus_one_R1_H2_R1_H2_R1
