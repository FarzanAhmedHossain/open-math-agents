import OMAStatements.S_mo_237252
import Mathlib

/-!
Disproof. Credit: the MO answer to question 237252 suggests the example
`G = {[[1, t], [0, e^u]] : t, u ∈ ℝ}`. We use the (isomorphic) affine group
`{[[a, t], [0, 1]] : a > 0, t ∈ ℝ}`, embedded block-diagonally into `GL (Fin 4) ℝ`.

* `N` is the kernel of `χ : G → U(2, ℝ)`, `χ(a, t) = [[1, log a], [0, 1]]`; so `N = {a = 1}`
  and `G ⧸ N` embeds into `U(2, ℝ)` through `χ`.
* `N` embeds into `U(2, ℝ)` by `(1, t) ↦ [[1, t], [0, 1]]`.
* `G` is not unipotent over `ℝ`: with `h = (2, 0)` and `g = (1, 1)` we have `h g = g² h` and
  `g ≠ 1`, while for upper unitriangular `A`, `B` over any commutative ring, `A B = B² A`
  forces `B = 1` (induction on the superdiagonal level of `B - 1`).
-/

open OMA.S_mo_237252

namespace OMA.P_mo_237252

/-! ### The key lemma on unitriangular matrices -/

theorem key {R : Type} [CommRing R] {m : ℕ} (A B : Matrix (Fin m) (Fin m) R)
    (hA : IsUpperUnitriangular A) (hB : IsUpperUnitriangular B) (h : A * B = B * B * A) :
    B = 1 := by
  obtain ⟨X, rfl⟩ : ∃ X, B = 1 + X := ⟨B - 1, by abel⟩
  have hX0 : ∀ i j : Fin m, j ≤ i → X i j = 0 := by
    intro i j hji
    have := hB i j hji
    rw [Matrix.add_apply, Matrix.one_apply] at this
    linear_combination this
  have hAlow : ∀ i l : Fin m, l < i → A i l = 0 := by
    intro i l hl
    rw [hA i l hl.le, if_neg hl.ne']
  have hAdiag : ∀ i, A i i = 1 := fun i => by rw [hA i i le_rfl, if_pos rfl]
  have hEq : A * X = X * A + X * A + X * X * A := by
    have e : A * X - (X * A + X * A + X * X * A) = A * (1 + X) - (1 + X) * (1 + X) * A := by
      first
      | noncomm_ring
      | (simp only [mul_add, add_mul, mul_one, one_mul]; abel)
    rw [h, sub_self] at e
    exact sub_eq_zero.mp e
  have hlev : ∀ k : ℕ, ∀ i j : Fin m, j.val < i.val + k → X i j = 0 := by
    intro k
    induction k with
    | zero =>
      intro i j hij
      exact hX0 i j (Fin.le_iff_val_le_val.mpr (by omega))
    | succ k ih =>
      intro i j hij
      by_cases hlt : j.val < i.val + k
      · exact ih i j hlt
      have hj : j.val = i.val + k := by omega
      have e1 : (A * X) i j = X i j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · rw [hAdiag, one_mul]
        · intro l _ hli
          rcases lt_or_gt_of_ne hli with hl | hl
          · rw [hAlow i l hl, zero_mul]
          · have := Fin.lt_iff_val_lt_val.mp hl
            rw [ih l j (by omega), mul_zero]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      have e2 : (X * A) i j = X i j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · rw [hAdiag, mul_one]
        · intro l _ hlj
          rcases lt_or_gt_of_ne hlj with hl | hl
          · have := Fin.lt_iff_val_lt_val.mp hl
            rw [ih i l (by omega), zero_mul]
          · rw [hAlow l j hl, mul_zero]
        · intro hj'
          exact absurd (Finset.mem_univ j) hj'
      have e3 : (X * X * A) i j = 0 := by
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro l _
        by_cases hl : j < l
        · rw [hAlow l j hl, mul_zero]
        · have hlj : l.val ≤ j.val := Fin.le_iff_val_le_val.mp (not_lt.mp hl)
          rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
          intro p _
          by_cases hp : p.val < i.val + k
          · rw [ih i p hp, zero_mul]
          · rw [hX0 p l (Fin.le_iff_val_le_val.mpr (by omega)), mul_zero]
      have := congrFun (congrFun hEq i) j
      rw [Matrix.add_apply, Matrix.add_apply, e1, e2, e3, add_zero] at this
      linear_combination -1 * this
  have hX : X = 0 := by
    ext i j
    rw [Matrix.zero_apply]
    have := j.isLt
    exact hlev m i j (by omega)
  rw [hX, add_zero]

/-! ### Two by two unitriangular matrices -/

def U2 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, t; 0, 1]

theorem U2_mul (t s : ℝ) : U2 t * U2 s = U2 (t + s) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem U2_zero : U2 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U2, Matrix.one_apply]

theorem U2_01 (t : ℝ) : U2 t 0 1 = t := by simp [U2]

def upperGL (t : ℝ) : GL (Fin 2) ℝ :=
  ⟨U2 t, U2 (-t), by rw [U2_mul, add_neg_cancel, U2_zero],
    by rw [U2_mul, neg_add_cancel, U2_zero]⟩

def upperHom : Multiplicative ℝ →* GL (Fin 2) ℝ where
  toFun x := upperGL (Multiplicative.toAdd x)
  map_one' := Units.ext U2_zero
  map_mul' x y := Units.ext (by
    show U2 (Multiplicative.toAdd (x * y)) =
      U2 (Multiplicative.toAdd x) * U2 (Multiplicative.toAdd y)
    rw [U2_mul, toAdd_mul])

theorem upperHom_inj : Function.Injective upperHom := by
  intro x y h
  have := congrArg (fun g : GL (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h
  change U2 (Multiplicative.toAdd x) 0 1 = U2 (Multiplicative.toAdd y) 0 1 at this
  rw [U2_01, U2_01] at this
  exact Multiplicative.toAdd.injective this

theorem upper_unitri (x : Multiplicative ℝ) :
    IsUpperUnitriangular ((upperHom x : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro i j hji
  show U2 (Multiplicative.toAdd x) i j = _
  fin_cases i <;> fin_cases j <;>
    first
    | (simp [U2] at hji ⊢)
    | simp [U2]
    | exact absurd hji (by decide)

/-! ### The affine group inside `GL (Fin 4) ℝ` -/

def M (a t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a, t, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem M_mul (a t b s : ℝ) : M a t * M b s = M (a * b) (a * s + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem M_one : M 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, Matrix.one_apply]

theorem M_00 (a t : ℝ) : M a t 0 0 = a := by simp [M]

theorem M_01 (a t : ℝ) : M a t 0 1 = t := by simp [M]

noncomputable def mkG (a t : ℝ) (ha : a ≠ 0) : GL (Fin 4) ℝ :=
  ⟨M a t, M a⁻¹ (-(a⁻¹ * t)),
    by
      rw [M_mul, ← M_one, mul_inv_cancel₀ ha,
        show a * -(a⁻¹ * t) + t = (1 - a * a⁻¹) * t by ring, mul_inv_cancel₀ ha, sub_self,
        zero_mul],
    by rw [M_mul, ← M_one, inv_mul_cancel₀ ha, add_neg_cancel]⟩

/-- The group `G`: matrices `M a t` with `a > 0`. -/
def G : Subgroup (GL (Fin 4) ℝ) where
  carrier := {g | ∃ a t : ℝ, 0 < a ∧ (g : Matrix (Fin 4) (Fin 4) ℝ) = M a t}
  mul_mem' := by
    rintro x y ⟨a, t, ha, hx⟩ ⟨b, s, hb, hy⟩
    show ∃ c u : ℝ, 0 < c ∧ ((x * y : GL (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ) = M c u
    exact ⟨a * b, a * s + t, mul_pos ha hb, by rw [Units.val_mul, hx, hy, M_mul]⟩
  one_mem' := by
    show ∃ c u : ℝ, 0 < c ∧ ((1 : GL (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ) = M c u
    exact ⟨1, 0, one_pos, by rw [Units.val_one, M_one]⟩
  inv_mem' := by
    rintro x ⟨a, t, ha, hx⟩
    have hxe : x = mkG a t ha.ne' := Units.ext hx
    show ∃ c u : ℝ, 0 < c ∧ ((x⁻¹ : GL (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ) = M c u
    rw [hxe]
    exact ⟨a⁻¹, -(a⁻¹ * t), inv_pos.mpr ha, rfl⟩

def mat (x : G) : Matrix (Fin 4) (Fin 4) ℝ := ((x : GL (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ)

theorem mat_mul (x y : G) : mat (x * y) = mat x * mat y := rfl

theorem mat_one : mat 1 = 1 := rfl

theorem mem (x : G) : ∃ a t : ℝ, 0 < a ∧ mat x = M a t := x.2

theorem mat_inj {x y : G} (h : mat x = mat y) : x = y := Subtype.ext (Units.ext h)

/-- `(a, t) ↦ log a`. -/
noncomputable def logHom : G →* Multiplicative ℝ where
  toFun x := Multiplicative.ofAdd (Real.log (mat x 0 0))
  map_one' := by
    show Multiplicative.ofAdd (Real.log (mat 1 0 0)) = 1
    rw [mat_one, Matrix.one_apply_eq, Real.log_one, ofAdd_zero]
  map_mul' x y := by
    obtain ⟨a, t, ha, hx⟩ := mem x
    obtain ⟨b, s, hb, hy⟩ := mem y
    show Multiplicative.ofAdd (Real.log (mat (x * y) 0 0)) =
      Multiplicative.ofAdd (Real.log (mat x 0 0)) * Multiplicative.ofAdd (Real.log (mat y 0 0))
    rw [mat_mul, hx, hy, M_mul, M_00, M_00, M_00, Real.log_mul ha.ne' hb.ne', ofAdd_add]

theorem logHom_apply (x : G) : logHom x = Multiplicative.ofAdd (Real.log (mat x 0 0)) := rfl

/-- `χ (a, t) = [[1, log a], [0, 1]]`. -/
noncomputable def chi : G →* GL (Fin 2) ℝ := upperHom.comp logHom

theorem ker_a (x : G) (hx : x ∈ chi.ker) {a t : ℝ} (ha : 0 < a) (h : mat x = M a t) :
    a = 1 := by
  rw [MonoidHom.mem_ker] at hx
  have hx' : upperHom (logHom x) = upperHom 1 := by
    rw [map_one]
    exact hx
  have h1 := upperHom_inj hx'
  rw [logHom_apply, h, M_00] at h1
  have h2 : Real.log a = 0 := ofAdd_eq_one.mp h1
  calc a = Real.exp (Real.log a) := (Real.exp_log ha).symm
    _ = 1 := by rw [h2, Real.exp_zero]

/-- On `N = ker χ`: `(1, t) ↦ t`. -/
def tHom : chi.ker →* Multiplicative ℝ where
  toFun y := Multiplicative.ofAdd (mat (y : G) 0 1)
  map_one' := by
    show Multiplicative.ofAdd (mat 1 0 1) = 1
    rw [mat_one, Matrix.one_apply_ne (show (0 : Fin 4) ≠ 1 by decide), ofAdd_zero]
  map_mul' x y := by
    obtain ⟨a, t, ha, hx⟩ := mem (x : G)
    obtain ⟨b, s, hb, hy⟩ := mem (y : G)
    have ha1 : a = 1 := ker_a _ x.2 ha hx
    show Multiplicative.ofAdd (mat ((x : G) * (y : G)) 0 1) =
      Multiplicative.ofAdd (mat (x : G) 0 1) * Multiplicative.ofAdd (mat (y : G) 0 1)
    rw [mat_mul, hx, hy, M_mul, M_01, M_01, M_01, ha1, one_mul, ← ofAdd_add, add_comm]

theorem tHom_inj : Function.Injective tHom := by
  intro x y hxy
  obtain ⟨a, t, ha, hx⟩ := mem (x : G)
  obtain ⟨b, s, hb, hy⟩ := mem (y : G)
  have ha1 := ker_a _ x.2 ha hx
  have hb1 := ker_a _ y.2 hb hy
  have hts : t = s := by
    have := congrArg Multiplicative.toAdd hxy
    change mat (x : G) 0 1 = mat (y : G) 0 1 at this
    rwa [hx, hy, M_01, M_01] at this
  apply Subtype.ext
  apply mat_inj
  rw [hx, hy, ha1, hb1, hts]

theorem unipN : IsUnip ℝ chi.ker :=
  ⟨2, upperHom.comp tHom, upperHom_inj.comp tHom_inj, fun y => upper_unitri (tHom y)⟩

theorem unipQ : IsUnip ℝ (G ⧸ chi.ker) := by
  refine ⟨2, QuotientGroup.kerLift chi, QuotientGroup.kerLift_injective chi, fun q => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  first
  | exact upper_unitri (logHom x)
  | (rw [QuotientGroup.kerLift_mk]; exact upper_unitri _)

/-! ### `G` is not unipotent -/

noncomputable def gG : G := ⟨mkG 1 1 one_ne_zero, 1, 1, one_pos, rfl⟩

noncomputable def hG : G := ⟨mkG 2 0 two_ne_zero, 2, 0, two_pos, rfl⟩

theorem hrel : hG * gG = gG * gG * hG := by
  apply mat_inj
  rw [mat_mul, mat_mul, mat_mul]
  show M 2 0 * M 1 1 = M 1 1 * M 1 1 * M 2 0
  rw [M_mul, M_mul, M_mul]
  norm_num

theorem notUnip : ¬ IsUnip ℝ G := by
  rintro ⟨m, f, hf, hU⟩
  have e := congrArg (fun x => ((f x : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)) hrel
  simp only [map_mul, Units.val_mul] at e
  have hB := key _ _ (hU hG) (hU gG) e
  have hfg : f gG = f 1 := by
    rw [map_one]
    exact Units.ext (hB.trans Units.val_one.symm)
  have h1 := hf hfg
  have h01 : mat gG 0 1 = 1 := M_01 1 1
  rw [h1, mat_one, Matrix.one_apply_ne (show (0 : Fin 4) ≠ 1 by decide)] at h01
  exact zero_ne_one h01

end OMA.P_mo_237252

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237252.main) := by
  intro h
  exact OMA.P_mo_237252.notUnip
    (h ℝ 4 le_rfl OMA.P_mo_237252.G OMA.P_mo_237252.chi.ker
      OMA.P_mo_237252.unipN OMA.P_mo_237252.unipQ)
