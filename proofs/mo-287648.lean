import OMAStatements.S_mo_287648
import Mathlib

/-!
Disproof for mo-287648. Following the comments on the question, which observe that in a
Polish space that is not locally compact there may be no nonzero continuous functions with
compact support, in which case the vague topology is indiscrete and not Hausdorff.

Counterexample: `S = ℕ → ℝ`, a Polish space (countable product). Every continuous compactly
supported `f : (ℕ → ℝ) → ℝ` vanishes: if `f x ≠ 0`, the open set `{f ≠ 0}` contains a basic
neighbourhood of `x` constraining only finitely many coordinates, so for a free coordinate `m`
all points `update x m t` lie in the compact set `tsupport f`, whose image under the `m`-th
projection would then be unbounded. Hence every map `μ ↦ ∫ f dμ` is constant, the vague
topology is the indiscrete topology `⊤`, and the two distinct locally finite measures `0` and
`dirac 0` cannot be separated, so the space is not Hausdorff, hence not Polish.
-/

open MeasureTheory Filter Topology

private theorem cc_zero (f : CompactlySupportedContinuousMap (ℕ → ℝ) ℝ) (x : ℕ → ℝ) :
    f x = 0 := by
  by_contra hx
  have hK : IsCompact (tsupport f) := f.hasCompactSupport
  have hU : Function.support f ∈ 𝓝 x := f.continuous.isOpen_support.mem_nhds hx
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨I, hI, t, ht, hsub⟩ := hU
  obtain ⟨m, hm⟩ := hI.infinite_compl.nonempty
  obtain ⟨M, hM⟩ := (hK.image (continuous_apply m)).bddAbove
  have hmem : Function.update x m (M + 1) ∈ tsupport f := by
    apply subset_tsupport
    apply hsub
    refine Set.mem_pi.2 fun i hi => ?_
    have hne : i ≠ m := fun h => hm (h ▸ hi)
    rw [Function.update_of_ne hne]
    exact mem_of_mem_nhds (ht i)
  have h2 : (Function.update x m (M + 1)) m ≤ M := hM ⟨_, hmem, rfl⟩
  simp at h2 <;> linarith

private theorem vague_top : OMA.S_mo_287648.vagueTop (ℕ → ℝ) = ⊤ := by
  unfold OMA.S_mo_287648.vagueTop
  refine iInf_eq_top.2 fun f => ?_
  have hf : (fun μ : OMA.S_mo_287648.LF (ℕ → ℝ) => ∫ x, f x ∂μ.1) = fun _ => 0 := by
    funext μ
    simp [cc_zero f]
  rw [hf]
  exact induced_const

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287648.main) := by
  intro h
  have hP := h (ℕ → ℝ)
  rw [vague_top] at hP
  letI : TopologicalSpace (OMA.S_mo_287648.LF (ℕ → ℝ)) := ⊤
  haveI : PolishSpace (OMA.S_mo_287648.LF (ℕ → ℝ)) := hP
  let μ₀ : OMA.S_mo_287648.LF (ℕ → ℝ) := ⟨0, inferInstance⟩
  let μ₁ : OMA.S_mo_287648.LF (ℕ → ℝ) := ⟨Measure.dirac 0, inferInstance⟩
  have hne : μ₀ ≠ μ₁ := by
    intro he
    have h0 : (0 : Measure (ℕ → ℝ)) = Measure.dirac 0 := congrArg Subtype.val he
    exact (IsProbabilityMeasure.ne_zero (Measure.dirac (0 : ℕ → ℝ))) h0.symm
  obtain ⟨U, V, hU, hV, hμU, hμV, hUV⟩ := t2_separation hne
  rcases (TopologicalSpace.isOpen_top_iff U).1 hU with h1 | h1
  · rw [h1] at hμU
    exact hμU
  · exact hUV.ne_of_mem (by rw [h1]; exact Set.mem_univ _) hμV rfl
