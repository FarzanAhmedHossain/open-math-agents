import H2Dev.SXDefs

/-!
# SXParam: the parameter space (Su–Xia §2.2, `|P_{p,d,s}| = p^{s D_d}`)

Package `P-param`. Blueprint §6 (SX-P1 … SX-P4). Upper bound via the injective map
`y ↦ (β(e_i,e_j))_{i<j}, (π e_i)_i` (polarization determines `π` from basis values).
-/

namespace SuXia

variable {p : ℕ} [hp : Fact p.Prime]

/-- SX-P1. -/
theorem param_injective_basis {d s : ℕ} :
    Function.Injective (fun y : Param p d s =>
      ((fun i j : Fin d => y.β (Pi.single i 1) (Pi.single j 1)),
       (fun i : Fin d => y.π (Pi.single i 1)))) := by
  sorry

/-- SX-P2. -/
theorem finite_param (d s : ℕ) : Finite (Param p d s) := by
  sorry

/-- SX-P3 (§2.2, upper half of `|P| = p^{s D_d}`). -/
theorem card_param_le (d s : ℕ) : Nat.card (Param p d s) ≤ p ^ (s * Dd d) := by
  sorry

/-- SX-P4 (`|Γ| ≥ 1`, finiteness of `Γ`). -/
theorem finite_gam (d s : ℕ) : Finite (Gam p d s) := by
  sorry

/-- SX-P5: stabilizers are finite subsets (used for `Nat.card (stab y)` to be meaningful). -/
theorem stab_finite {d s : ℕ} (y : Param p d s) : (stab y).Finite := by
  sorry

end SuXia
