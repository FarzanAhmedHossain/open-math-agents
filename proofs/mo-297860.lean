import OMAStatements.S_mo_297860

/-!
# mo-297860: Irreducible Banach modules and countably incomplete ultrapowers

Source: https://mathoverflow.net/questions/297860
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain
Credit: the reduction to a uniform factorization question is Matthew Daws's, from his answer to the
MathOverflow question; the weighted counterexample below is a standard construction written for this file.

Answer: no, not in general. Let `E = ℓ^∞(ℕ)` (as `ℕ →ᵇ ℝ`) and let `D` be multiplication by the
weight `w k = 1 / (k + 1)`, an injective operator of norm at most `1`. Let `A` be the Banach space
`B(E)` with the twisted product `S ⋆ T = S D T`; it is a Banach algebra since `‖D‖ ≤ 1`, and
`S ↦ S D` is a bounded algebra homomorphism `A → B(E)`. The module is algebraically irreducible:
for `x ≠ 0` we have `D x ≠ 0`, and a rank-one operator sends `D x` to any prescribed `y`.

For any countably incomplete ultrafilter `U` on `ι` there is `n : ι → ℕ` tending to infinity
along `U`. Take `x_i = y_i = e_{n(i)}` (coordinate unit vectors). For a bounded family `‖a_i‖ ≤ C`,
`‖a_i · x_i‖ ≤ C ‖D e_{n(i)}‖ ≤ C / (n(i) + 1)`, which is eventually `≤ 1/2`, so
`‖a_i · x_i - y_i‖ ≥ 1/2` eventually: the ultrapower module is not irreducible.
-/

open Filter BoundedContinuousFunction OMA.S_mo_297860
open scoped Topology

universe u

noncomputable section

namespace OMA.P_mo_297860

abbrev E : Type := ℕ →ᵇ ℝ

/-- The diagonal weight `k ↦ 1 / (k + 1)`. -/
def w : E :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun k : ℕ => 1 / ((k : ℝ) + 1)) 1
    (fun k => by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_one (by positivity)]
      linarith)

theorem w_apply (k : ℕ) : w k = 1 / ((k : ℝ) + 1) := by
  first
  | rfl
  | simp [w]

theorem norm_w_le : ‖w‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).2 fun k => by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [w_apply, Real.norm_eq_abs, abs_of_pos (by positivity), div_le_one (by positivity)]
    linarith

/-- The coordinate vector `e n`. -/
def e (n : ℕ) : E :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun k : ℕ => if k = n then (1 : ℝ) else 0) 1
    (fun k => by split_ifs <;> simp)

theorem e_apply (n k : ℕ) : e n k = if k = n then (1 : ℝ) else 0 := by
  first
  | rfl
  | simp [e]

theorem norm_e_le (n : ℕ) : ‖e n‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).2 fun k => by
    rw [e_apply]; split_ifs <;> simp

theorem one_le_norm_e (n : ℕ) : 1 ≤ ‖e n‖ := by
  have h := (e n).norm_coe_le_norm n
  rw [e_apply, if_pos rfl, norm_one] at h
  exact h

theorem e_ne_zero (n : ℕ) : e n ≠ 0 := by
  intro h
  have := one_le_norm_e n
  rw [h, norm_zero] at this
  linarith

instance : Nontrivial E := ⟨⟨e 0, 0, e_ne_zero 0⟩⟩

/-- The weight operator `D x = w * x`. -/
def D : E →L[ℝ] E := ContinuousLinearMap.mul ℝ E w

theorem D_eq (x : E) : D x = w * x := by
  simp [D]

theorem D_apply (x : E) (k : ℕ) : (D x) k = w k * x k := by
  rw [D_eq]
  first
  | rfl
  | simp

theorem D_le (x : E) : ‖D x‖ ≤ ‖x‖ := by
  rw [D_eq]
  calc ‖w * x‖ ≤ ‖w‖ * ‖x‖ := norm_mul_le _ _
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right norm_w_le (norm_nonneg _)
    _ = ‖x‖ := one_mul _

theorem norm_D_le : ‖D‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact D_le x

theorem norm_D_e (n : ℕ) : ‖D (e n)‖ ≤ 1 / ((n : ℝ) + 1) :=
  (BoundedContinuousFunction.norm_le (by positivity)).2 fun k => by
    rw [D_apply, e_apply, w_apply]
    split_ifs with hk
    · subst hk
      rw [mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    · rw [mul_zero, norm_zero]; positivity

/-- The Banach space `B(E)`, to be given the twisted product `S ⋆ T = S D T`. -/
def W : Type := E →L[ℝ] E

namespace W

def toOp (S : W) : E →L[ℝ] E := S

def ofOp (S : E →L[ℝ] E) : W := S

instance instNACG : NormedAddCommGroup W := inferInstanceAs (NormedAddCommGroup (E →L[ℝ] E))

instance instNonUnitalRing : NonUnitalRing W where
  __ := (inferInstance : AddCommGroup W)
  mul S T := ofOp ((toOp S).comp (D.comp (toOp T)))
  left_distrib a b c := by
    show (toOp a).comp (D.comp (toOp b + toOp c)) =
      (toOp a).comp (D.comp (toOp b)) + (toOp a).comp (D.comp (toOp c))
    rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add]
  right_distrib a b c := by
    show (toOp a + toOp b).comp (D.comp (toOp c)) =
      (toOp a).comp (D.comp (toOp c)) + (toOp b).comp (D.comp (toOp c))
    exact ContinuousLinearMap.add_comp _ _ _
  zero_mul a := by
    show (0 : E →L[ℝ] E).comp (D.comp (toOp a)) = 0
    exact ContinuousLinearMap.zero_comp _
  mul_zero a := by
    show (toOp a).comp (D.comp (0 : E →L[ℝ] E)) = 0
    rw [ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]
  mul_assoc a b c := by
    show ((toOp a).comp (D.comp (toOp b))).comp (D.comp (toOp c)) =
      (toOp a).comp (D.comp ((toOp b).comp (D.comp (toOp c))))
    ext x; rfl

instance instNormedRing : NonUnitalNormedRing W where
  __ := instNACG
  __ := instNonUnitalRing
  norm_mul_le a b := by
    show ‖(toOp a).comp (D.comp (toOp b))‖ ≤ ‖toOp a‖ * ‖toOp b‖
    calc ‖(toOp a).comp (D.comp (toOp b))‖ ≤ ‖toOp a‖ * ‖D.comp (toOp b)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖toOp a‖ * (‖D‖ * ‖toOp b‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖toOp a‖ * (1 * ‖toOp b‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right norm_D_le (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖toOp a‖ * ‖toOp b‖ := by rw [one_mul]

instance instNormedSpace : NormedSpace ℝ W := inferInstanceAs (NormedSpace ℝ (E →L[ℝ] E))

instance instComplete : CompleteSpace W := inferInstanceAs (CompleteSpace (E →L[ℝ] E))

instance instTower : IsScalarTower ℝ W W := ⟨fun c a b => by
  show (c • toOp a).comp (D.comp (toOp b)) = c • (toOp a).comp (D.comp (toOp b))
  ext x; simp⟩

instance instComm : SMulCommClass ℝ W W := ⟨fun c a b => by
  show c • (toOp a).comp (D.comp (toOp b)) = (toOp a).comp (D.comp (c • toOp b))
  ext x; simp⟩

end W

open W

/-- The action `S · x = S (D x)`. -/
def act : W →ₙₐ[ℝ] (E →L[ℝ] E) where
  toFun S := (toOp S).comp D
  map_smul' c S := by
    show (c • toOp S).comp D = c • (toOp S).comp D
    ext x; simp
  map_zero' := by
    show (0 : E →L[ℝ] E).comp D = 0
    exact ContinuousLinearMap.zero_comp _
  map_add' a b := by
    show (toOp a + toOp b).comp D = (toOp a).comp D + (toOp b).comp D
    exact ContinuousLinearMap.add_comp _ _ _
  map_mul' a b := by
    show ((toOp a).comp (D.comp (toOp b))).comp D = ((toOp a).comp D).comp ((toOp b).comp D)
    ext x; rfl

theorem act_apply (a : W) (x : E) : act a x = toOp a (D x) := rfl

theorem act_bound : ∃ C : ℝ, ∀ a : W, ∀ x : E, ‖act a x‖ ≤ C * ‖a‖ * ‖x‖ := by
  refine ⟨1, fun a x => ?_⟩
  rw [act_apply]
  show ‖toOp a (D x)‖ ≤ 1 * ‖toOp a‖ * ‖x‖
  rw [one_mul]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left (D_le x) (norm_nonneg _))

theorem act_irreducible : IrreducibleAction (fun (a : W) (x : E) => act a x) := by
  intro x hx y
  have hDx : D x ≠ 0 := by
    intro h0
    apply hx
    ext k
    have h1 : (D x) k = 0 := by rw [h0]; simp
    rw [D_apply, w_apply] at h1
    have hw : (1 : ℝ) / ((k : ℝ) + 1) ≠ 0 := by positivity
    simpa using (mul_eq_zero.1 h1).resolve_left hw
  obtain ⟨g, -, hg⟩ := exists_dual_vector ℝ (D x) hDx
  have hn : ‖D x‖ ≠ 0 := norm_ne_zero_iff.2 hDx
  refine ⟨ofOp ((‖D x‖⁻¹ • g).smulRight y), ?_⟩
  show ((‖D x‖⁻¹ • g).smulRight y) (D x) = y
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, hg]
  first
  | simp [hn]
  | (rw [smul_eq_mul]; simp [hn])

theorem tendsto_of_ci {ι : Type u} (U : Ultrafilter ι) (hU : CountablyIncomplete U) :
    ∃ n : ι → ℕ, Tendsto n (U : Filter ι) atTop := by
  classical
  obtain ⟨s, hs, hnot⟩ := hU
  have hc : (⋂ k, s k)ᶜ ∈ (U : Filter ι) := (U.mem_or_compl_mem _).resolve_left hnot
  refine ⟨fun i => if h : ∃ k, i ∉ s k then Nat.find h else 0, tendsto_atTop.2 fun N => ?_⟩
  have hfin : (⋂ j : Fin N, s j) ∈ (U : Filter ι) := (Filter.iInter_mem).2 fun j => hs j
  filter_upwards [hfin, hc] with i hi hic
  have h : ∃ k, i ∉ s k := by simpa [Set.mem_iInter] using hic
  simp only [dif_pos h]
  by_contra hlt
  push_neg at hlt
  exact Nat.find_spec h (Set.mem_iInter.1 hi ⟨Nat.find h, hlt⟩)

theorem not_irr {ι : Type u} (U : Ultrafilter ι) (hU : CountablyIncomplete U) :
    ¬ IrreducibleUltrapower U (fun (a : W) (x : E) => act a x) := by
  intro hirr
  obtain ⟨n, hn⟩ := tendsto_of_ci U hU
  have hx_bdd : NormBounded (fun i => e (n i)) := by
    show ∃ C : ℝ, ∀ i, ‖e (n i)‖ ≤ C
    exact ⟨1, fun i => norm_e_le _⟩
  have hx_nt : ¬ Tendsto (fun i => ‖e (n i)‖) (U : Filter ι) (𝓝 0) := by
    intro h
    have hev := h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨i, hi⟩ := hev.exists
    exact absurd (one_le_norm_e (n i)) (not_le.2 hi)
  obtain ⟨a, hab, hlim⟩ := hirr _ hx_bdd hx_nt _ hx_bdd
  obtain ⟨C, hC⟩ := hab
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * C)
  have h1 := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  have h2 := (tendsto_atTop.1 hn) N
  obtain ⟨i, hi1, hi2⟩ := (h1.and h2).exists
  have hi1' : ‖act (a i) (e (n i)) - e (n i)‖ < 1 / 2 := hi1
  have hi2' : N ≤ n i := hi2
  have hCi : ‖toOp (a i)‖ ≤ C := hC i
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hCi
  have hact : ‖act (a i) (e (n i))‖ ≤ 1 / 2 := by
    calc ‖act (a i) (e (n i))‖ = ‖toOp (a i) (D (e (n i)))‖ := rfl
      _ ≤ ‖toOp (a i)‖ * ‖D (e (n i))‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * (1 / ((n i : ℝ) + 1)) := mul_le_mul hCi (norm_D_e _) (norm_nonneg _) hC0
      _ ≤ 1 / 2 := by
        have : (N : ℝ) ≤ n i := by exact_mod_cast hi2'
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith
  have h3 := norm_sub_norm_le (e (n i)) (act (a i) (e (n i)))
  have h4 : ‖e (n i) - act (a i) (e (n i))‖ = ‖act (a i) (e (n i)) - e (n i)‖ := norm_sub_rev _ _
  have h5 := one_le_norm_e (n i)
  linarith

end OMA.P_mo_297860

end

open OMA.P_mo_297860 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297860.main) := by
  intro h
  obtain ⟨ι, U, hU, hirr⟩ := h ℝ W E act act_bound act_irreducible
  exact not_irr U hU hirr
