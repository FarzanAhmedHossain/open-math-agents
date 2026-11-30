import Mathlib

/-!
# Population dynamics for fish arriving via a Poisson process with general lifetimes

Source: https://mathoverflow.net/questions/154517
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted from the source):

> Imagine we have a hypothetical population of fish in a pond. The fish cannot reproduce, but
> are introduced by a Poisson process (with some known and fixed rate parameter independent of
> the total number of fish), and survive for a time given by some general distribution `G`.
> Starting from a state where there are `N` fish in the pond, what do we need to know about `G`
> in order to calculate the fish population dynamics over time (the rate of increase or
> decrease over time)? [...]
>
> Is the median lifetime more useful in this regard? Or is the answer always going to be that
> “it depends”?
>
> Edit: I suppose there are two parts to this question [...]: (1) Is there some simple or
> minimal metric that we can measure about `G` (mean, median, etc.) that serves the purpose of
> allowing us to determine fish population dynamics over time? (2) If not, and given perfect
> information about the probability distribution `G` [...], we must necessarily have enough
> information to determine the fish population dynamics, but how do we do this in practice?

Reading choices (for the reviewer):

* The model is the M/G/∞ queue. Lifetimes are i.i.d. with law `G`, a Borel probability
  measure on `ℝ` carried by `[0, ∞)` (`G (Iio 0) = 0`) with finite mean. New fish arrive by a
  Poisson process of rate `rate > 0`. At time `0` the pond holds `N` fish of age `0`, whose
  lifetimes are also drawn from `G`.
* “Population dynamics” is read as the expected population curve `t ↦ P_G(t)`, `t ≥ 0`.
  Mathlib has no Poisson processes, so this curve is not derived from a process. It is taken
  as a definition, using the formula from the MathOverflow answer (Campbell's formula):
  `P_G(t) = N · G((t, ∞)) + rate · E_G[min(Z, t)]`. The first term counts the initial fish
  still alive. The second term, `rate · E[min(Z, t)] = rate · ∫₀ᵗ G((s, ∞)) ds`, is the
  expected number of fish that arrived in `(0, t]` and are still alive.
  An initial fish with lifetime exactly `t` counts as dead at time `t`.
* A median of `G` is any `m` with `G((-∞, m]) ≥ 1/2` and `G([m, ∞)) ≥ 1/2`; the statistic
  “the median” is the set of all medians, so the claim also covers laws whose median is not
  unique.
* Part (1) is answered by `main`'s first conjunct: for every `N` and every rate, two lifetime
  laws can have the same mean and the same medians but different expected population curves.
  So mean and median together do not determine the dynamics.
* Part (2) is answered by `main`'s second conjunct: the curve `P_G` determines `G`, so no
  statistic weaker than the whole law determines the dynamics. Since `P_G` is a function of
  `G` by definition, this says that exactly the full law `G` is what is needed.
* Not formalized: the derivation of `P_G` from a Poisson process, fluctuations of the
  population around its mean, and the residual-lifetime discussion in the answer.
-/

namespace OMA.S_mo_154517

open MeasureTheory

/-- A lifetime law: a probability measure on `ℝ` carried by `[0, ∞)` with finite mean. -/
def IsLifetimeLaw (G : Measure ℝ) : Prop :=
  IsProbabilityMeasure G ∧ G (Set.Iio 0) = 0 ∧ Integrable (fun z : ℝ => z) G

/-- The mean lifetime `E_G[Z]`. -/
noncomputable def mean (G : Measure ℝ) : ℝ := ∫ z, z ∂G

/-- The set of medians of `G`: `m` is a median iff `G((-∞, m]) ≥ 1/2` and `G([m, ∞)) ≥ 1/2`. -/
def medians (G : Measure ℝ) : Set ℝ :=
  {m | 1 / 2 ≤ G.real (Set.Iic m) ∧ 1 / 2 ≤ G.real (Set.Ici m)}

/-- The expected fish population at time `t ≥ 0` (the M/G/∞ formula from the answer):
`N` initial fish of age `0` survive past `t` with probability `G((t, ∞))`, and fish arriving at
Poisson rate `rate` contribute `rate · E_G[min(Z, t)]`. -/
noncomputable def expectedPop (N : ℕ) (rate : ℝ) (G : Measure ℝ) (t : ℝ) : ℝ :=
  (N : ℝ) * G.real (Set.Ioi t) + rate * ∫ z, min z t ∂G

/-- (1) For every initial stock `N` and arrival rate `rate > 0` there are two lifetime laws with
the same mean and the same set of medians whose expected population curves differ at some time
`t ≥ 0`. (2) The expected population curve on `[0, ∞)` determines the lifetime law. -/
theorem main :
    (∀ (N : ℕ) (rate : ℝ), 0 < rate →
      ∃ G₁ G₂ : Measure ℝ, IsLifetimeLaw G₁ ∧ IsLifetimeLaw G₂ ∧
        mean G₁ = mean G₂ ∧ medians G₁ = medians G₂ ∧
        ∃ t : ℝ, 0 ≤ t ∧ expectedPop N rate G₁ t ≠ expectedPop N rate G₂ t) ∧
    (∀ (N : ℕ) (rate : ℝ), 0 < rate → ∀ G₁ G₂ : Measure ℝ,
      IsLifetimeLaw G₁ → IsLifetimeLaw G₂ →
      (∀ t : ℝ, 0 ≤ t → expectedPop N rate G₁ t = expectedPop N rate G₂ t) → G₁ = G₂) := by
  sorry

end OMA.S_mo_154517
