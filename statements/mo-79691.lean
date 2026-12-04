import Mathlib.Probability.BrownianMotion.Basic

/-!
# Convergence of stopped Brownian motion

Source: https://mathoverflow.net/questions/79691 (Tom Ellis, 1 November 2011).
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted): "Suppose $B$, $B_n$ are Brownian motions, and write $B^s$ for $B$
stopped at the first time equals $k$, say. (Similarly $B^s_n$). I know how to prove the
following: if $B_n \to B$ uniformly on compacts in probability then $B^s_n \to B^s$ uniformly on
compacts in probability. The proof is elementary but fiddly. Can anyone provide me with a
reference I can quote?"

The mathematical claim behind the request for a reference is formalized: if `B_n → B` uniformly
on compacts in probability (ucp), then the processes stopped at their first hitting time of `k`
also converge ucp.

Reading choices:
* `B` and every `B_n` are real Brownian motions on one probability space `(Ω, P)`, in the sense
  of Mathlib's `ProbabilityTheory.IsBrownianReal`: processes indexed by `ℝ≥0` with the
  Brownian finite-dimensional laws and almost surely continuous paths. No joint law of
  `(B, B_n)` is assumed.
* `k` is an arbitrary real level (for `k = 0` both stopped processes are a.s. identically `0`).
* The stopped path is `f^s(t) = f(τ)` if `f` hits `k` at some time `u ≤ t`, where
  `τ = inf {u | f u = k}`, and `f^s(t) = f(t)` otherwise. For continuous paths this is
  `f(min t τ)`.
* ucp convergence of `Y_n` to `X`: for every horizon `T` and every `ε > 0`,
  `P {ω | ∃ t ≤ T, ε ≤ |Y_n t ω - X t ω|} → 0`. The event uses `∃ t ≤ T` in place of a
  supremum, and `P` is applied as an outer measure (Mathlib's `Measure` applies to every set),
  so no measurability side conditions are needed.
-/

namespace OMA.S_mo_79691

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

open Classical in
/-- The path `f` stopped at its first hitting time of the level `k`: if `f` takes the value `k`
at some time `u ≤ t`, the value of `f` at `inf {u | f u = k}`, and otherwise `f t`. -/
noncomputable def stoppedPath (k : ℝ) (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  if ∃ u ≤ t, f u = k then f (sInf {u | f u = k}) else f t

/-- The process `X` stopped at the first time it equals `k`, path by path. -/
noncomputable def stopped {Ω : Type*} (k : ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  stoppedPath k (fun u => X u ω) t

/-- Convergence uniformly on compacts in probability (ucp) of the processes `Y n` to `X`:
for every horizon `T` and every `ε > 0`, the probability that `|Y n t - X t| ≥ ε` for some
`t ≤ T` tends to `0`. -/
def UCPConv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → ℝ≥0 → Ω → ℝ)
    (X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => P {ω | ∃ t ≤ T, ε ≤ |Y n t ω - X t ω|}) atTop (𝓝 0)

/-- If the Brownian motions `B_n` converge to the Brownian motion `B` uniformly on compacts in
probability, then so do the processes stopped at the first hitting time of `k`. -/
theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (Bn : ℕ → ℝ≥0 → Ω → ℝ) (k : ℝ),
    IsBrownianReal B P → (∀ n, IsBrownianReal (Bn n) P) →
    UCPConv P Bn B → UCPConv P (fun n => stopped k (Bn n)) (stopped k B) := by
  sorry

end OMA.S_mo_79691
