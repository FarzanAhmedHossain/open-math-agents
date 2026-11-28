import H2Dev.SXDefs

/-!
# SXParam: the parameter space (Su–Xia §2.2, `|P_{p,d,s}| = p^{s D_d}`)

Package `P-param`. Blueprint §6 (SX-P1 … SX-P4). Upper bound via the injective map
`y ↦ (β(e_i,e_j))_{i<j}, (π e_i)_i` (polarization determines `π` from basis values).
-/

namespace SuXia

variable {p : ℕ} [hp : Fact p.Prime]

lemma param_pi_zero {d s : ℕ} (y : Param p d s) : y.π 0 = 0 := by
  have h := y.polar 0 0
  simp only [add_zero, map_zero, LinearMap.zero_apply, smul_zero] at h
  exact (left_eq_add.mp h)

lemma param_beta_swap {d s : ℕ} (y : Param p d s) (v w : Vsp p d) : y.β v w = - y.β w v := by
  have h := y.alt (v + w)
  simp only [map_add, LinearMap.add_apply, y.alt, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)

/-- SX-P1. -/
theorem param_injective_basis {d s : ℕ} :
    Function.Injective (fun y : Param p d s =>
      ((fun i j : Fin d => y.β (Pi.single i 1) (Pi.single j 1)),
       (fun i : Fin d => y.π (Pi.single i 1)))) := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  intro y y' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hb, hpi⟩ := h
  have hβ : y.β = y'.β := by
    refine (Pi.basisFun (ZMod p) (Fin d)).ext fun i => (Pi.basisFun (ZMod p) (Fin d)).ext fun j => ?_
    simp only [Pi.basisFun_apply]
    exact congrFun (congrFun hb i) j
  have key : ∀ v w, y.π v = y'.π v → y.π w = y'.π w → y.π (v + w) = y'.π (v + w) := by
    intro v w h1 h2; rw [y.polar, y'.polar, hβ, h1, h2]
  have hn : ∀ (i : Fin d) (n : ℕ), y.π (n • Pi.single i 1) = y'.π (n • Pi.single i 1) := by
    intro i n
    induction n with
    | zero => simp [param_pi_zero]
    | succ n ih => rw [succ_nsmul]; exact key _ _ ih (congrFun hpi i)
  have hsingle : ∀ (v : Vsp p d) (i : Fin d),
      Pi.single i (v i) = (v i).val • (Pi.single i (1 : ZMod p) : Vsp p d) := by
    intro v i; ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_apply, hj]
  have hπ : y.π = y'.π := by
    funext v
    have hs : ∀ t : Finset (Fin d), y.π (∑ i ∈ t, Pi.single i (v i)) =
        y'.π (∑ i ∈ t, Pi.single i (v i)) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp [param_pi_zero]
      | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        exact key _ _ (by rw [hsingle]; exact hn _ _) ih
    have := hs Finset.univ
    rwa [Finset.univ_sum_single] at this
  exact Param.ext hβ hπ

/-- SX-P2. -/
theorem finite_param (d s : ℕ) : Finite (Param p d s) := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  exact Finite.of_injective _ param_injective_basis

/-- SX-P3 (§2.2, upper half of `|P| = p^{s D_d}`). -/
theorem card_param_le (d s : ℕ) : Nat.card (Param p d s) ≤ p ^ (s * Dd d) := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  let I := {x : Fin d × Fin d // x.1 < x.2}
  let F : Param p d s → (I → Wsp p s) × (Fin d → Wsp p s) := fun y =>
    (fun q => y.β (Pi.single q.1.1 1) (Pi.single q.1.2 1), fun i => y.π (Pi.single i 1))
  have hF : Function.Injective F := by
    intro y y' h
    simp only [F, Prod.mk.injEq] at h
    obtain ⟨hb, hpi⟩ := h
    apply param_injective_basis
    simp only [Prod.mk.injEq]
    refine ⟨?_, hpi⟩
    funext i j
    rcases lt_trichotomy i j with hij | hij | hij
    · exact congrFun hb ⟨(i, j), hij⟩
    · subst hij; rw [y.alt, y'.alt]
    · rw [param_beta_swap y, param_beta_swap y', congrFun hb ⟨(j, i), hij⟩]
  have hI : Nat.card I = d.choose 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_product_filter_lt,
      Fintype.card_fin]
  have hD : Dd d = d.choose 2 + d := by
    unfold Dd
    have h2 := Nat.choose_two_right (d + 1)
    rw [Nat.add_sub_cancel] at h2
    rw [mul_comm, ← h2, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  calc Nat.card (Param p d s) ≤ Nat.card ((I → Wsp p s) × (Fin d → Wsp p s)) :=
        Nat.card_le_card_of_injective F hF
    _ = p ^ (s * Dd d) := by
      have hW : Nat.card (Wsp p s) = p ^ s := by
        rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := Fin s), Fintype.card_fin]
      rw [Nat.card_prod, Nat.card_fun (α := I), Nat.card_fun (α := Fin d), hI, hW,
        Nat.card_eq_fintype_card (α := Fin d), Fintype.card_fin, ← pow_mul, ← pow_mul, ← pow_add,
        hD, mul_add]

/-- SX-P4 (`|Γ| ≥ 1`, finiteness of `Γ`). -/
theorem finite_gam (d s : ℕ) : Finite (Gam p d s) := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  haveI : ∀ n, Finite (Vsp p n ≃ₗ[ZMod p] Vsp p n) := fun n =>
    Finite.of_injective _ (DFunLike.coe_injective (F := Vsp p n ≃ₗ[ZMod p] Vsp p n))
  infer_instance

/-- SX-P5: stabilizers are finite subsets (used for `Nat.card (stab y)` to be meaningful). -/
theorem stab_finite {d s : ℕ} (y : Param p d s) : (stab y).Finite := by
  haveI := finite_gam (p := p) d s
  exact Set.toFinite _

end SuXia
