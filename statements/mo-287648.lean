import Mathlib

/-!
# Locally finite measures on a Polish space form a Polish space

Source: https://mathoverflow.net/questions/287648 (Tashi Walde, 3 December 2017).
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted): "Let $S$ be a Polish space (maybe one needs to assume local
compactness?). Is the space of locally finite measures on $S$ (e.g. with the topology of
vague convergence) again a Polish space? [...] EDIT: By vague convergence I mean that
$\mu_n\to \mu$ if for all continuous functions $f$ with compact support we have
$\int f\mathrm d\mu_n \to \int f \mathrm d\mu$."

Reading choices:
* `S` is an arbitrary Polish space carrying its Borel σ-algebra; no local compactness is
  assumed (the question asks about Polish `S` and only suggests local compactness as a
  possibly needed extra hypothesis).
* Measures are positive (Mathlib's `Measure`), and locally finite means
  `IsLocallyFiniteMeasure`: every point has a neighbourhood of finite measure.
* The vague topology is the asker's own definition: the coarsest topology making
  `μ ↦ ∫ f dμ` continuous for every continuous compactly supported `f : S → ℝ`
  (the topology whose convergent sequences are exactly the asker's vaguely convergent ones).
* The follow-up about the Borel σ-algebra is conditional on a positive answer and is not
  formalized.
-/

namespace OMA.S_mo_287648

open MeasureTheory

/-- The locally finite (positive) measures on `S`. -/
abbrev LF (S : Type) [TopologicalSpace S] [MeasurableSpace S] : Type :=
  {μ : Measure S // IsLocallyFiniteMeasure μ}

/-- The vague topology on `LF S`: the coarsest topology for which `μ ↦ ∫ f dμ` is continuous
for every continuous real function `f` with compact support. -/
noncomputable def vagueTop (S : Type) [TopologicalSpace S] [MeasurableSpace S] : TopologicalSpace (LF S) :=
  ⨅ f : CompactlySupportedContinuousMap S ℝ,
    TopologicalSpace.induced (fun μ : LF S => ∫ x, f x ∂μ.1) inferInstance

/-- For every Polish space `S` (with its Borel σ-algebra), the space of locally finite
measures on `S` with the vague topology is Polish. -/
theorem main :
    ∀ (S : Type) [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S],
      @PolishSpace (LF S) (vagueTop S) := by
  sorry

end OMA.S_mo_287648
