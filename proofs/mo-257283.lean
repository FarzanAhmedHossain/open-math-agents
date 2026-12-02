import OMAStatements.S_mo_257283

/-!
# mo-257283: the output 1-norm on an input 2-ball fills an interval

Source: https://mathoverflow.net/questions/257283
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

`f x = Σᵢ ‖(A x)ᵢ‖` is continuous. The ball `‖x‖ ≤ b` is compact, convex and nonempty, so `f`
attains its maximum on it at some `x₀`, and its image is preconnected (the image of a convex set).
The image consists of nonnegative numbers at most `f x₀` and contains both `f 0 = 0` and `f x₀`,
so it is exactly `[0, f x₀]`.
-/

open OMA.S_mo_257283

namespace OMA.P_mo_257283

theorem cont {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : Continuous (outputNorm A) := by
  unfold outputNorm
  first
  | fun_prop
  | continuity
  | (refine continuous_finset_sum _ fun i _ => ?_
     have hL : Continuous (fun x : EuclideanSpace ℂ (Fin n) => A.mulVec (WithLp.ofLp x)) :=
       ((Matrix.toLin' A).comp
         (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap).continuous_of_finiteDimensional
     exact continuous_norm.comp ((continuous_apply i).comp hL))

end OMA.P_mo_257283

theorem OMA.solution : type_of% @OMA.S_mo_257283.main := by
  intro m n A b hb
  set f := outputNorm A with hf
  have hS : {x : EuclideanSpace ℂ (Fin n) | ‖x‖ ≤ b} = Metric.closedBall 0 b :=
    Set.ext fun x => mem_closedBall_zero_iff.symm
  have hcont : Continuous f := OMA.P_mo_257283.cont A
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) b) :=
    isCompact_closedBall 0 b
  have hne : (Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) b).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hb⟩
  obtain ⟨x₀, hx₀, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  refine ⟨x₀, mem_closedBall_zero_iff.mp hx₀, ?_⟩
  rw [hS]
  have hf0 : f 0 = 0 := by simp [hf, outputNorm]
  have hnn : ∀ x, 0 ≤ f x := fun x => by
    simp only [hf, outputNorm]
    exact Finset.sum_nonneg fun i _ => norm_nonneg _
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hnn x, hmax hx⟩
  · have hpc : IsPreconnected (f '' Metric.closedBall 0 b) :=
      ((convex_closedBall (0 : EuclideanSpace ℂ (Fin n)) b).isPreconnected).image f
        hcont.continuousOn
    have h0 : (0 : ℝ) ∈ f '' Metric.closedBall 0 b := ⟨0, Metric.mem_closedBall_self hb, hf0⟩
    exact hpc.Icc_subset h0 ⟨x₀, hx₀, rfl⟩
