import H2Dev.SXParam

/-!
# SXAction: the `Γ`-action as a `MulAction`, orbit–stabilizer, `Quotient.out` helper

Package `P-action` (Wave 1). Split off P-count.
-/

namespace SuXia
open CategoryTheory

variable {p : ℕ}

/-- SX-X1. -/
theorem act_one {d s : ℕ} (y : Param p d s) : act (1 : Gam p d s) y = y := by
  exact Param.ext (LinearMap.ext fun v => LinearMap.ext fun w => by simp [act, LinearEquiv.one_eq_refl])
    (funext fun v => by simp [act, LinearEquiv.one_eq_refl])

/-- SX-X2 (`act` is a left action; `Gam` multiplication is composition). -/
theorem act_mul {d s : ℕ} (g h : Gam p d s) (y : Param p d s) :
    act (g * h) y = act g (act h y) := by
  exact Param.ext (LinearMap.ext fun v => LinearMap.ext fun w => by
      simp [act, LinearEquiv.mul_eq_trans])
    (funext fun v => by simp [act, LinearEquiv.mul_eq_trans])

instance instMulActionGam (d s : ℕ) : MulAction (Gam p d s) (Param p d s) where
  smul := act
  one_smul := act_one
  mul_smul := act_mul

/-- SX-X3. -/
theorem smul_eq_act {d s : ℕ} (g : Gam p d s) (y : Param p d s) : g • y = act g y := rfl

/-- SX-X4. -/
theorem stab_eq_stabilizer {d s : ℕ} (y : Param p d s) :
    stab y = (MulAction.stabilizer (Gam p d s) y : Set (Gam p d s)) := by
  rfl

/-- SX-X5 (orbit–stabilizer, `p` prime so `Γ` is finite). -/
theorem card_orbit_mul_card_stab [Fact p.Prime] {d s : ℕ} (y : Param p d s) :
    Nat.card (MulAction.orbit (Gam p d s) y) * Nat.card (stab y) = Nat.card (Gam p d s) := by
  rw [stab_eq_stabilizer, mul_comm]
  change Nat.card (MulAction.stabilizer (Gam p d s) y) * _ = _
  rw [Set.Nat.card_coe_set_eq, ← MulAction.index_stabilizer, Subgroup.card_mul_index]

/-- SX-X6: `sameOrbit` is membership in `MulAction.orbit`. -/
theorem sameOrbit_iff_mem_orbit {d s : ℕ} (y y' : Param p d s) :
    SameOrbit y y' ↔ y' ∈ MulAction.orbit (Gam p d s) y := by
  rw [MulAction.mem_orbit_iff]; rfl

/-- SX-X7: `Quotient.out` of the class of `G` is isomorphic to `G`. -/
theorem exists_mulEquiv_out (G : FiniteGrp.{0}) :
    Nonempty ((Quotient.out (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G) : FiniteGrp.{0}) ≃* G) := by
  obtain ⟨i⟩ : Nonempty (Quotient.out (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G) ≅ G) :=
    Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) G
  exact ⟨((inducedFunctor FiniteGrp.toGrp).mapIso i).groupIsoToMulEquiv⟩

end SuXia
