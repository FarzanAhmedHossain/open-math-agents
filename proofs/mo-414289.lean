import OMAStatements.S_mo_414289
import Mathlib

/-!
Disproof for mo-414289: no, an abstract isomorphism of rational points does not force the
`ℚ`-groups to be isomorphic.

Counterexample: `G` the trivial group (coordinate ring `ℚ`) and `H = μ₃`, the diagonalizable
group `D(ℤ/3)` (coordinate ring the group algebra `ℚ[ℤ/3]`). A `ℚ`-point of `μ₃` is a group
homomorphism `ℤ/3 → ℚˣ`, and `x ^ 3 = 1` forces `x = 1` in `ℚ`, so `μ₃(ℚ)` is trivial, like
`G(ℚ)`. But `ℚ` and `ℚ[ℤ/3]` have dimensions `1` and `3` over `ℚ`, so they are not isomorphic
even as `ℚ`-vector spaces.

Credit: the comments on the source question (https://mathoverflow.net/questions/414289) by
YCor give counterexamples among tori (`GL₁`, an anisotropic `SO₂` and the similarity group of a
binary form, all with `ℚ`-points `≅ ℤ/2 × ℤ^(ω)`); the finite example used here is simpler to
formalize and works for the same reason (the abstract group of `ℚ`-points forgets the group
scheme).
-/

open OMA.S_mo_414289

namespace OMA.P_mo_414289

/-- The coordinate ring of `μ₃ = D(ℤ/3)`. -/
abbrev B3 : Type := MonoidAlgebra ℚ (Multiplicative (ZMod 3))

/-- The identity point of a linear algebraic group: the counit. -/
noncomputable def unitPt (A : Type) [CommRing A] [HopfAlgebra ℚ A] : Pts A :=
  Bialgebra.counitAlgHom ℚ A

theorem cube_eq_one {y : ℚ} (hy : y ^ 3 = 1) : y = 1 := by
  have h : (y - 1) * (y ^ 2 + y + 1) = 0 := by linear_combination hy
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · exfalso
    nlinarith [sq_nonneg (2 * y + 1)]

theorem pts_rat_eq (f g : Pts ℚ) : f = g :=
  RingHom.ext_rat (show ℚ →ₐ[ℚ] ℚ from f) (show ℚ →ₐ[ℚ] ℚ from g)

theorem pts_B3_val (f : Pts B3) (x : Multiplicative (ZMod 3)) :
    (show B3 →ₐ[ℚ] ℚ from f) (MonoidAlgebra.single x 1) = 1 := by
  apply cube_eq_one
  have hx : x ^ 3 = 1 := by revert x; decide
  rw [← map_pow, MonoidAlgebra.single_pow, hx, one_pow, ← MonoidAlgebra.one_def, map_one]

theorem pts_B3_eq (f g : Pts B3) : f = g := by
  show (show B3 →ₐ[ℚ] ℚ from f) = (show B3 →ₐ[ℚ] ℚ from g)
  apply MonoidAlgebra.algHom_ext
  · intro x
    rw [pts_B3_val f x, pts_B3_val g x]
  · exact RingHom.ext_rat _ _

/-- The rational points of the trivial group and of `μ₃` are isomorphic. -/
noncomputable def ptsEquiv : Pts ℚ ≃* Pts B3 where
  toFun _ := unitPt B3
  invFun _ := unitPt ℚ
  left_inv f := pts_rat_eq _ _
  right_inv f := pts_B3_eq _ _
  map_mul' _ _ := pts_B3_eq _ _

theorem finrank_B3 : Module.finrank ℚ B3 = 3 := by
  rw [(MonoidAlgebra.coeffLinearEquiv (S := ℚ) (M := Multiplicative (ZMod 3)) ℚ).finrank_eq]
  simp

end OMA.P_mo_414289

open OMA.P_mo_414289 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414289.main) := by
  intro h
  obtain ⟨e⟩ := h ℚ B3 ⟨ptsEquiv⟩
  have h1 : Module.finrank ℚ ℚ = Module.finrank ℚ B3 :=
    e.toCoalgEquiv.toLinearEquiv.finrank_eq
  have h2 : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have h3 : (1 : ℕ) = 3 := h2.symm.trans (h1.trans finrank_B3)
  omega
