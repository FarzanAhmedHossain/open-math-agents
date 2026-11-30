import OMAStatements.S_mo_373260
import Mathlib

/-!
Proof for mo-373260. Following the comments on the question (Billingsley's remark quoted
there, and the asker's follow-up): for separable `X` the space `P(X)` is metrizable
(Lévy–Prokhorov metric, Mathlib's `instMetrizableSpaceProbabilityMeasure`), and in a
(pseudo)metrizable space "every sequence in `A` has a convergent subsequence" is equivalent to
"`closure A` is compact".
-/

open MeasureTheory Filter Topology

/-- In a pseudo-metrizable space, `closure A` is compact iff every sequence in `A` has a
convergent subsequence (with limit anywhere). -/
private theorem key {Y : Type*} [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    (A : Set Y) :
    (∀ x : ℕ → Y, (∀ n, x n ∈ A) →
      ∃ a : Y, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a)) ↔
      IsCompact (closure A) := by
  letI := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Y
  constructor
  · intro h
    refine IsSeqCompact.isCompact ?_
    intro y hy
    have hex : ∀ n : ℕ, ∃ z ∈ A, dist (y n) z < 1 / ((n : ℝ) + 1) := fun n =>
      Metric.mem_closure_iff.1 (hy n) _ Nat.one_div_pos_of_nat
    choose x hxA hxd using hex
    obtain ⟨a, φ, hφ, ha⟩ := h x hxA
    refine ⟨a, ?_, φ, hφ, ?_⟩
    · exact isClosed_closure.mem_of_tendsto ha
        (Eventually.of_forall fun n => subset_closure (hxA _))
    · rw [tendsto_iff_dist_tendsto_zero] at ha ⊢
      have h1 : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      have h2 := ha.add h1
      rw [add_zero] at h2
      refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h2
      have t := dist_triangle (y (φ n)) (x (φ n)) a
      have e := hxd (φ n)
      simp only [Function.comp_apply]
      linarith
  · intro hc x hx
    obtain ⟨a, -, φ, hφ, h⟩ := hc.tendsto_subseq (fun n => subset_closure (hx n))
    exact ⟨a, φ, hφ, h⟩

theorem OMA.solution : type_of% @OMA.S_mo_373260.main := by
  intro X _ _ _ _ M
  exact key M
