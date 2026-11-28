import H2Dev.SXRoot
import H2Dev.SXAutSeq
import H2Dev.SXLift
import H2Dev.SXParam
import H2Dev.SXAction

/-!
# SXCount: Prop 2.4 counting and the orbit–stabilizer Aut-moment identity (Su–Xia (19))

Package `P-count`. Blueprint §8 (SX-C1 … SX-C5).
-/

namespace SuXia
open CategoryTheory

variable (p : ℕ) [hp : Fact p.Prime]

/-- SX-C1: finiteness of root class sets. -/
theorem rootClasses_finite (d s : ℕ) : (rootClasses p d s).Finite := by
  sorry

/-- SX-C2 (Prop 2.4 ⇒ `B_p(d,s) ≤ |P*/Γ| ≤ p^{sD_d}`). -/
theorem B_le (d s : ℕ) : B p d s ≤ p ^ (s * Dd d) := by
  sorry

/-- SX-C3 (Su–Xia (19), upper form):
`|Γ| · Σ_{classes} |Aut|^t ≤ p^{dst} Σ_{y ∈ P*} |Γ_y|^{t+1}`. -/
theorem aut_moment_ds (d s t : ℕ) :
    Nat.card (Gam p d s) *
        Nat.card (Σ x : rootClasses p d s, Fin t → MulAut (Quotient.out x.1 : FiniteGrp.{0}))
      ≤ p ^ (d * s * t) * ∑ᶠ y ∈ {y : Param p d s | Adm y}, Nat.card (stab y) ^ (t + 1) := by
  sorry

/-- SX-C4: roots of order `p^m` split by `(d,s)` with `d + s = m`. -/
theorem rootClassesOrd_eq (m : ℕ) :
    rootClassesOrd p m = ⋃ d ∈ Finset.range (m + 1), rootClasses p d (m - d) := by
  sorry

/-- SX-C5: `R_p(m) ≤ Σ_{d ≤ m} B_p(d, m−d)`. -/
theorem R_le_sum (m : ℕ) : R p m ≤ ∑ d ∈ Finset.range (m + 1), B p d (m - d) := by
  sorry

/-- SX-C6: the Aut moment over roots of order `p^m` splits over `d`. -/
theorem autMoment_ord_le_sum (m t : ℕ) :
    Nat.card (Σ x : rootClassesOrd p m, Fin t → MulAut (Quotient.out x.1 : FiniteGrp.{0}))
      ≤ ∑ d ∈ Finset.range (m + 1),
          Nat.card (Σ x : rootClasses p d (m - d), Fin t → MulAut (Quotient.out x.1 : FiniteGrp.{0})) := by
  sorry

end SuXia
