import OMAStatements.S_mo_512731
import Mathlib

/-!
Proof for mo-512731: three interior-disjoint unit squares whose centres form a non-obtuse
triangle have centre triangle of area at least `1/2`.

Credit: David R. MacIver (MathOverflow answer to question 512731), who links a machine-checked
Lean 4 + Mathlib proof of exactly this lemma, the reciprocal-force-diagram proof, in the
repository DRMacIver/square-packing-research (files `CenterAreaLemma/Core.lean`,
`CenterAreaLemma/Geometry.lean` and `CenterAreaLemma/Reciprocal/*.lean`; the final wrapper is
`CenterAreaLemma.Reciprocal.center_area_lemma_reciprocal`). The declarations below are that
development, inlined into one file (comments removed, declarations not needed by the final
theorem pruned, one private lemma renamed to avoid a clash) and ported to the current toolchain.
The bridge at the end (namespace `OMA.P_mo_512731`) translates the catalogue statement:
centres `(x, y) : ℝ × ℝ` become points of `EuclideanSpace ℝ (Fin 2)`, the square with angle `t`
has side normals `(cos t, sin t)` and `(-sin t, cos t)`, the interior of a closed square lies in
the open square of the statement (so disjointness transfers), and the dot-product angle
conditions give the squared-distance form of non-obtuseness.

Proof: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain
-/

-- from CenterAreaLemma/Core.lean
noncomputable section
open Set Module
open scoped EuclideanGeometry
namespace CenterAreaLemma
abbrev Point : Type := EuclideanSpace ℝ (Fin 2)

def IsUnitSquare (carrier : Set Point) (center : Point) : Prop :=
  ∃ e f : Point,
    ‖e‖ = (1 : ℝ) ∧ ‖f‖ = (1 : ℝ) ∧ inner ℝ e f = 0 ∧
      carrier = {P : Point | |inner ℝ (P - center) e| ≤ (1 / 2 : ℝ) ∧
        |inner ℝ (P - center) f| ≤ (1 / 2 : ℝ)}

structure UnitSquare where
  carrier : Set Point
  center : Point
  isUnitSquare : IsUnitSquare carrier center

def PairwiseInteriorDisjoint (S_A S_B S_C : UnitSquare) : Prop :=
  Disjoint (interior S_A.carrier) (interior S_B.carrier) ∧
    Disjoint (interior S_A.carrier) (interior S_C.carrier) ∧
      Disjoint (interior S_B.carrier) (interior S_C.carrier)

def NonObtuseTriangle (A B C : Point) : Prop :=
  dist A B ^ 2 + dist A C ^ 2 ≥ dist B C ^ 2 ∧
    dist A B ^ 2 + dist B C ^ 2 ≥ dist A C ^ 2 ∧
      dist A C ^ 2 + dist B C ^ 2 ≥ dist A B ^ 2

def signedDoubleArea (A B C : Point) : ℝ :=
  (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)

def triangleArea (A B C : Point) : ℝ :=
  |signedDoubleArea A B C| / 2

theorem signedDoubleArea_sq_eq_gram (A B C : Point) :
    signedDoubleArea A B C ^ 2 =
      ‖B - A‖ ^ 2 * ‖C - A‖ ^ 2 - inner ℝ (B - A) (C - A) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [signedDoubleArea, real_inner_eq_re_inner, PiLp.inner_apply, Fin.sum_univ_two]
  ring

def heightAboveXAxis (C : Point) : ℝ :=
  C 1

def xCoord (C : Point) : ℝ :=
  C 0

def origin : Point :=
  0

def point (x y : ℝ) : Point :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    (fun i : Fin 2 => if i = (0 : Fin 2) then x else y)

def orthonormalPairVec (e f : Point) (i : Fin 2) : Point :=
  if i = 0 then e else f

theorem orthonormalPairVec_orthonormal
    (e f : Point)
    (he : ‖e‖ = (1 : ℝ)) (hf : ‖f‖ = (1 : ℝ)) (hef : inner ℝ e f = 0) :
    Orthonormal ℝ (orthonormalPairVec e f) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [orthonormalPairVec, he, hf, hef, real_inner_comm, inner_self_eq_norm_sq_to_K]

def orthonormalPairBasis
    (e f : Point)
    (he : ‖e‖ = (1 : ℝ)) (hf : ‖f‖ = (1 : ℝ)) (hef : inner ℝ e f = 0) :
    Basis (Fin 2) ℝ Point :=
  basisOfOrthonormalOfCardEqFinrank
    (orthonormalPairVec_orthonormal e f he hf hef) (by simp)

theorem orthonormalPairBasis_orthonormal
    (e f : Point)
    (he : ‖e‖ = (1 : ℝ)) (hf : ‖f‖ = (1 : ℝ)) (hef : inner ℝ e f = 0) :
    Orthonormal ℝ (orthonormalPairBasis e f he hf hef) := by
  rw [show ((orthonormalPairBasis e f he hf hef : Basis (Fin 2) ℝ Point) : Fin 2 → Point) =
      orthonormalPairVec e f by
    exact coe_basisOfOrthonormalOfCardEqFinrank _ _]
  exact orthonormalPairVec_orthonormal e f he hf hef

def orthonormalPairRepr
    (e f : Point)
    (he : ‖e‖ = (1 : ℝ)) (hf : ‖f‖ = (1 : ℝ)) (hef : inner ℝ e f = 0) :
    Point ≃ₗᵢ[ℝ] Point :=
  ((orthonormalPairBasis e f he hf hef).toOrthonormalBasis
    (orthonormalPairBasis_orthonormal e f he hf hef)).repr

theorem orthonormalPairRepr_coord0
    (e f v : Point)
    (he : ‖e‖ = (1 : ℝ)) (hf : ‖f‖ = (1 : ℝ)) (hef : inner ℝ e f = 0) :
    (orthonormalPairRepr e f he hf hef v) 0 = inner ℝ e v := by
  change ((((orthonormalPairBasis e f he hf hef).toOrthonormalBasis
    (orthonormalPairBasis_orthonormal e f he hf hef)).repr v) 0) = inner ℝ e v
  rw [OrthonormalBasis.repr_apply_apply]
  simp [orthonormalPairBasis, orthonormalPairVec]

theorem orthonormalPairRepr_coord1
    (e f v : Point)
    (he : ‖e‖ = (1 : ℝ)) (hf : ‖f‖ = (1 : ℝ)) (hef : inner ℝ e f = 0) :
    (orthonormalPairRepr e f he hf hef v) 1 = inner ℝ f v := by
  change ((((orthonormalPairBasis e f he hf hef).toOrthonormalBasis
    (orthonormalPairBasis_orthonormal e f he hf hef)).repr v) 1) = inner ℝ f v
  rw [OrthonormalBasis.repr_apply_apply]
  simp [orthonormalPairBasis, orthonormalPairVec]

theorem orthonormalPair_inner_sq_sum
    (e f v : Point)
    (he : ‖e‖ = (1 : ℝ)) (hf : ‖f‖ = (1 : ℝ)) (hef : inner ℝ e f = 0) :
    inner ℝ e v ^ 2 + inner ℝ f v ^ 2 = ‖v‖ ^ 2 := by
  let L : Point ≃ₗᵢ[ℝ] Point := orthonormalPairRepr e f he hf hef
  have hnorm : ‖L v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [L.norm_map]
  rw [EuclideanSpace.real_norm_sq_eq] at hnorm
  simpa [L, orthonormalPairRepr_coord0, orthonormalPairRepr_coord1,
    Fin.sum_univ_two] using hnorm

theorem orthonormalPair_inner_eq_sum
    (e f u v : Point)
    (he : ‖e‖ = (1 : ℝ)) (hf : ‖f‖ = (1 : ℝ)) (hef : inner ℝ e f = 0) :
    inner ℝ u v =
      inner ℝ e u * inner ℝ e v + inner ℝ f u * inner ℝ f v := by
  have hu := orthonormalPair_inner_sq_sum e f u he hf hef
  have hv := orthonormalPair_inner_sq_sum e f v he hf hef
  have huv := orthonormalPair_inner_sq_sum e f (u - v) he hf hef
  have huv' :
      (inner ℝ e u - inner ℝ e v) ^ 2 +
          (inner ℝ f u - inner ℝ f v) ^ 2 = ‖u - v‖ ^ 2 := by
    simpa [inner_sub_right] using huv
  rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two]
  nlinarith

theorem inner_eq_coords (P Q : Point) :
    inner ℝ P Q =
      xCoord P * xCoord Q + heightAboveXAxis P * heightAboveXAxis Q := by
  simp [xCoord, heightAboveXAxis, real_inner_eq_re_inner, PiLp.inner_apply,
    Fin.sum_univ_two]
  ring

end CenterAreaLemma
end

-- from CenterAreaLemma/Geometry.lean
noncomputable section
open Set Module
open scoped EuclideanGeometry
namespace CenterAreaLemma
theorem unit_square_has_side_normal_witness
    (S : UnitSquare) :
    ∃ e f : Point,
      ‖e‖ = (1 : ℝ) ∧ ‖f‖ = (1 : ℝ) ∧ inner ℝ e f = 0 ∧
        S.carrier = {P : Point | |inner ℝ (P - S.center) e| ≤ (1 / 2 : ℝ) ∧
          |inner ℝ (P - S.center) f| ≤ (1 / 2 : ℝ)} := by
  simpa [IsUnitSquare] using S.isUnitSquare

theorem ball_subset_unit_square_interior
    (S : UnitSquare) :
    Metric.ball S.center (1 / 2 : ℝ) ⊆ interior S.carrier := by
  intro P hP
  rcases S.isUnitSquare with ⟨e, f, he_norm, hf_norm, _hef, hcarrier⟩
  let U : Set Point :=
    {Q : Point | |inner ℝ (Q - S.center) e| < (1 / 2 : ℝ) ∧
      |inner ℝ (Q - S.center) f| < (1 / 2 : ℝ)}
  have hU_subset : U ⊆ S.carrier := by
    intro Q hQ
    rw [hcarrier]
    exact ⟨le_of_lt hQ.1, le_of_lt hQ.2⟩
  have hU_open : IsOpen U := by
    have hcont_e : Continuous fun Q : Point => |inner ℝ (Q - S.center) e| :=
      (Continuous.inner (continuous_id.sub continuous_const) continuous_const).abs
    have hcont_f : Continuous fun Q : Point => |inner ℝ (Q - S.center) f| :=
      (Continuous.inner (continuous_id.sub continuous_const) continuous_const).abs
    have hopen_e : IsOpen {Q : Point | |inner ℝ (Q - S.center) e| < (1 / 2 : ℝ)} :=
      isOpen_lt hcont_e continuous_const
    have hopen_f : IsOpen {Q : Point | |inner ℝ (Q - S.center) f| < (1 / 2 : ℝ)} :=
      isOpen_lt hcont_f continuous_const
    simpa [U, setOf_and] using hopen_e.inter hopen_f
  have hP_mem_U : P ∈ U := by
    have hnorm : ‖P - S.center‖ < (1 / 2 : ℝ) := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hP
    have he_bound :
        |inner ℝ (P - S.center) e| ≤ ‖P - S.center‖ * ‖e‖ :=
      abs_real_inner_le_norm (P - S.center) e
    have hf_bound :
        |inner ℝ (P - S.center) f| ≤ ‖P - S.center‖ * ‖f‖ :=
      abs_real_inner_le_norm (P - S.center) f
    dsimp [U]
    constructor
    · nlinarith [he_bound, he_norm]
    · nlinarith [hf_bound, hf_norm]
  exact interior_maximal hU_subset hU_open hP_mem_U

theorem unit_square_mem_interior_of_abs_inner_lt
    (S : UnitSquare) (P e f : Point)
    (_he_norm : ‖e‖ = (1 : ℝ))
    (_hf_norm : ‖f‖ = (1 : ℝ))
    (_hef : inner ℝ e f = 0)
    (hcarrier :
      S.carrier = {Q : Point | |inner ℝ (Q - S.center) e| ≤ (1 / 2 : ℝ) ∧
        |inner ℝ (Q - S.center) f| ≤ (1 / 2 : ℝ)})
    (he_lt : |inner ℝ (P - S.center) e| < (1 / 2 : ℝ))
    (hf_lt : |inner ℝ (P - S.center) f| < (1 / 2 : ℝ)) :
    P ∈ interior S.carrier := by
  let U : Set Point :=
    {Q : Point | |inner ℝ (Q - S.center) e| < (1 / 2 : ℝ) ∧
      |inner ℝ (Q - S.center) f| < (1 / 2 : ℝ)}
  have hU_subset : U ⊆ S.carrier := by
    intro Q hQ
    rw [hcarrier]
    exact ⟨le_of_lt hQ.1, le_of_lt hQ.2⟩
  have hU_open : IsOpen U := by
    have hcont_e : Continuous fun Q : Point => |inner ℝ (Q - S.center) e| :=
      (Continuous.inner (continuous_id.sub continuous_const) continuous_const).abs
    have hcont_f : Continuous fun Q : Point => |inner ℝ (Q - S.center) f| :=
      (Continuous.inner (continuous_id.sub continuous_const) continuous_const).abs
    have hopen_e : IsOpen {Q : Point | |inner ℝ (Q - S.center) e| < (1 / 2 : ℝ)} :=
      isOpen_lt hcont_e continuous_const
    have hopen_f : IsOpen {Q : Point | |inner ℝ (Q - S.center) f| < (1 / 2 : ℝ)} :=
      isOpen_lt hcont_f continuous_const
    simpa [U, setOf_and] using hopen_e.inter hopen_f
  exact interior_maximal hU_subset hU_open ⟨he_lt, hf_lt⟩

theorem disjoint_unit_squares_center_distance_ge_one
    (S T : UnitSquare)
    (hdisj : Disjoint (interior S.carrier) (interior T.carrier)) :
    1 ≤ dist S.center T.center := by
  by_contra hnot
  have hlt : dist S.center T.center < 1 := lt_of_not_ge hnot
  let M : Point := midpoint ℝ S.center T.center
  have hdistS : dist M S.center = (1 / 2 : ℝ) * dist S.center T.center := by
    calc
      dist M S.center = ‖(2 : ℝ)‖⁻¹ * dist S.center T.center := by
        simp [M, dist_midpoint_left]
      _ = (1 / 2 : ℝ) * dist S.center T.center := by
        norm_num
  have hdistT : dist M T.center = (1 / 2 : ℝ) * dist S.center T.center := by
    calc
      dist M T.center = ‖(2 : ℝ)‖⁻¹ * dist S.center T.center := by
        simp [M, dist_midpoint_right]
      _ = (1 / 2 : ℝ) * dist S.center T.center := by
        norm_num
  have hM_ball_S : M ∈ Metric.ball S.center (1 / 2 : ℝ) := by
    rw [Metric.mem_ball]
    rw [hdistS]
    nlinarith
  have hM_ball_T : M ∈ Metric.ball T.center (1 / 2 : ℝ) := by
    rw [Metric.mem_ball]
    rw [hdistT]
    nlinarith
  have hM_S : M ∈ interior S.carrier :=
    ball_subset_unit_square_interior S hM_ball_S
  have hM_T : M ∈ interior T.carrier :=
    ball_subset_unit_square_interior T hM_ball_T
  rw [Set.disjoint_left] at hdisj
  exact hdisj hM_S hM_T

theorem orthonormal_rows_det_sq
    (α β γ δ : ℝ)
    (hrow1 : α ^ 2 + β ^ 2 = 1)
    (hrow2 : γ ^ 2 + δ ^ 2 = 1)
    (horth : α * γ + β * δ = 0) :
    (α * δ - β * γ) ^ 2 = 1 := by
  have hidentity :
      (α * δ - β * γ) ^ 2 + (α * γ + β * δ) ^ 2 =
        (α ^ 2 + β ^ 2) * (γ ^ 2 + δ ^ 2) := by
    ring
  nlinarith

theorem orthonormal_rows_det_eq_or
    (α β γ δ : ℝ)
    (hrow1 : α ^ 2 + β ^ 2 = 1)
    (hrow2 : γ ^ 2 + δ ^ 2 = 1)
    (horth : α * γ + β * δ = 0) :
    α * δ - β * γ = 1 ∨ α * δ - β * γ = -1 := by
  exact sq_eq_one_iff.mp (orthonormal_rows_det_sq α β γ δ hrow1 hrow2 horth)

theorem orthonormal_rows_pos_orientation
    (α β γ δ : ℝ)
    (hrow1 : α ^ 2 + β ^ 2 = 1)
    (horth : α * γ + β * δ = 0)
    (hdet : α * δ - β * γ = 1) :
    γ = -β ∧ δ = α := by
  have hγ :
      (α ^ 2 + β ^ 2) * γ = -β := by
    calc
      (α ^ 2 + β ^ 2) * γ =
          α * (α * γ + β * δ) - β * (α * δ - β * γ) := by ring
      _ = -β := by rw [horth, hdet]; ring
  have hδ :
      (α ^ 2 + β ^ 2) * δ = α := by
    calc
      (α ^ 2 + β ^ 2) * δ =
          β * (α * γ + β * δ) + α * (α * δ - β * γ) := by ring
      _ = α := by rw [horth, hdet]; ring
  rw [hrow1] at hγ hδ
  exact ⟨by simpa using hγ, by simpa using hδ⟩

theorem orthonormal_rows_neg_orientation
    (α β γ δ : ℝ)
    (hrow1 : α ^ 2 + β ^ 2 = 1)
    (horth : α * γ + β * δ = 0)
    (hdet : α * δ - β * γ = -1) :
    γ = β ∧ δ = -α := by
  have hγ :
      (α ^ 2 + β ^ 2) * γ = β := by
    calc
      (α ^ 2 + β ^ 2) * γ =
          α * (α * γ + β * δ) - β * (α * δ - β * γ) := by ring
      _ = β := by rw [horth, hdet]; ring
  have hδ :
      (α ^ 2 + β ^ 2) * δ = -α := by
    calc
      (α ^ 2 + β ^ 2) * δ =
          β * (α * γ + β * δ) + α * (α * δ - β * γ) := by ring
      _ = -α := by rw [horth, hdet]; ring
  rw [hrow1] at hγ hδ
  exact ⟨by simpa using hγ, by simpa using hδ⟩

theorem exists_one_lt_mul_abs_le_of_abs_lt
    (z B : ℝ) (h : |z| < B) :
    ∃ lam : ℝ, 1 < lam ∧ lam * |z| ≤ B := by
  have hBpos : 0 < B := lt_of_le_of_lt (abs_nonneg z) h
  by_cases hz : |z| = 0
  · refine ⟨2, by norm_num, ?_⟩
    rw [hz]
    linarith
  · have hzpos : 0 < |z| := lt_of_le_of_ne (abs_nonneg z) (Ne.symm hz)
    let lam : ℝ := (1 + B / |z|) / 2
    refine ⟨lam, ?_, ?_⟩
    · dsimp [lam]
      have hratio : 1 < B / |z| := by
        rw [one_lt_div hzpos]
        simpa using h
      linarith
    · dsimp [lam]
      have hmul :
          ((1 + B / |z|) / 2) * |z| = (|z| + B) / 2 := by
        field_simp [hz]
      rw [hmul]
      linarith

theorem exists_common_one_lt_mul_abs_le_four
    (z₁ z₂ z₃ z₄ B₁ B₂ B₃ B₄ : ℝ)
    (h₁ : |z₁| < B₁)
    (h₂ : |z₂| < B₂)
    (h₃ : |z₃| < B₃)
    (h₄ : |z₄| < B₄) :
    ∃ lam : ℝ, 1 < lam ∧
      lam * |z₁| ≤ B₁ ∧ lam * |z₂| ≤ B₂ ∧
        lam * |z₃| ≤ B₃ ∧ lam * |z₄| ≤ B₄ := by
  rcases exists_one_lt_mul_abs_le_of_abs_lt z₁ B₁ h₁ with ⟨lam₁, hlam₁, hz₁⟩
  rcases exists_one_lt_mul_abs_le_of_abs_lt z₂ B₂ h₂ with ⟨lam₂, hlam₂, hz₂⟩
  rcases exists_one_lt_mul_abs_le_of_abs_lt z₃ B₃ h₃ with ⟨lam₃, hlam₃, hz₃⟩
  rcases exists_one_lt_mul_abs_le_of_abs_lt z₄ B₄ h₄ with ⟨lam₄, hlam₄, hz₄⟩
  let lam : ℝ := min (min lam₁ lam₂) (min lam₃ lam₄)
  have hlam : 1 < lam := by
    dsimp [lam]
    exact lt_min (lt_min hlam₁ hlam₂) (lt_min hlam₃ hlam₄)
  refine ⟨lam, hlam, ?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_of_left_le (min_le_left _ _))
      (abs_nonneg z₁)).trans hz₁
  · exact (mul_le_mul_of_nonneg_right (min_le_of_left_le (min_le_right _ _))
      (abs_nonneg z₂)).trans hz₂
  · exact (mul_le_mul_of_nonneg_right (min_le_of_right_le (min_le_left _ _))
      (abs_nonneg z₃)).trans hz₃
  · exact (mul_le_mul_of_nonneg_right (min_le_of_right_le (min_le_right _ _))
      (abs_nonneg z₄)).trans hz₄

theorem nonneg_unit_coord_le_one
    (a b : ℝ)
    (_ha0 : 0 ≤ a)
    (_hb0 : 0 ≤ b)
    (hunit : a ^ 2 + b ^ 2 = 1) :
    a ≤ 1 ∧ b ≤ 1 := by
  constructor
  · nlinarith [sq_nonneg b, sq_nonneg (a - 1)]
  · nlinarith [sq_nonneg a, sq_nonneg (b - 1)]

theorem exists_between_three_lowers_uppers
    (L₀ L₁ L₂ U₀ U₁ U₂ : ℝ)
    (h00 : L₀ ≤ U₀) (h01 : L₀ ≤ U₁) (h02 : L₀ ≤ U₂)
    (h10 : L₁ ≤ U₀) (h11 : L₁ ≤ U₁) (h12 : L₁ ≤ U₂)
    (h20 : L₂ ≤ U₀) (h21 : L₂ ≤ U₁) (h22 : L₂ ≤ U₂) :
    ∃ x : ℝ,
      L₀ ≤ x ∧ L₁ ≤ x ∧ L₂ ≤ x ∧
        x ≤ U₀ ∧ x ≤ U₁ ∧ x ≤ U₂ := by
  let x : ℝ := max (max L₀ L₁) L₂
  refine ⟨x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (le_max_left L₀ L₁) (le_max_left (max L₀ L₁) L₂)
  · exact le_trans (le_max_right L₀ L₁) (le_max_left (max L₀ L₁) L₂)
  · exact le_max_right (max L₀ L₁) L₂
  · dsimp [x]
    exact max_le (max_le h00 h10) h20
  · dsimp [x]
    exact max_le (max_le h01 h11) h21
  · dsimp [x]
    exact max_le (max_le h02 h12) h22

theorem exists_between_four_lowers_uppers
    (L₀ L₁ L₂ L₃ U₀ U₁ U₂ U₃ : ℝ)
    (h00 : L₀ ≤ U₀) (h01 : L₀ ≤ U₁) (h02 : L₀ ≤ U₂) (h03 : L₀ ≤ U₃)
    (h10 : L₁ ≤ U₀) (h11 : L₁ ≤ U₁) (h12 : L₁ ≤ U₂) (h13 : L₁ ≤ U₃)
    (h20 : L₂ ≤ U₀) (h21 : L₂ ≤ U₁) (h22 : L₂ ≤ U₂) (h23 : L₂ ≤ U₃)
    (h30 : L₃ ≤ U₀) (h31 : L₃ ≤ U₁) (h32 : L₃ ≤ U₂) (h33 : L₃ ≤ U₃) :
    ∃ x : ℝ,
      L₀ ≤ x ∧ L₁ ≤ x ∧ L₂ ≤ x ∧ L₃ ≤ x ∧
        x ≤ U₀ ∧ x ≤ U₁ ∧ x ≤ U₂ ∧ x ≤ U₃ := by
  let x : ℝ := max (max (max L₀ L₁) L₂) L₃
  refine ⟨x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (le_trans (le_max_left L₀ L₁)
      (le_max_left (max L₀ L₁) L₂)) (le_max_left (max (max L₀ L₁) L₂) L₃)
  · exact le_trans (le_trans (le_max_right L₀ L₁)
      (le_max_left (max L₀ L₁) L₂)) (le_max_left (max (max L₀ L₁) L₂) L₃)
  · exact le_trans (le_max_right (max L₀ L₁) L₂)
      (le_max_left (max (max L₀ L₁) L₂) L₃)
  · exact le_max_right (max (max L₀ L₁) L₂) L₃
  · dsimp [x]
    exact max_le (max_le (max_le h00 h10) h20) h30
  · dsimp [x]
    exact max_le (max_le (max_le h01 h11) h21) h31
  · dsimp [x]
    exact max_le (max_le (max_le h02 h12) h22) h32
  · dsimp [x]
    exact max_le (max_le (max_le h03 h13) h23) h33

set_option maxHeartbeats 1000000 in
lemma closed_rotation_rectangles_intersect_of_sat_nonneg
    (a b X Y : ℝ)
    (ha0 : 0 ≤ a)
    (hb0 : 0 ≤ b)
    (hunit : a ^ 2 + b ^ 2 = 1)
    (hT1 : |a * X + b * Y| ≤ (a + b) / 2 + (1 / 2 : ℝ))
    (hT2 : |-b * X + a * Y| ≤ (b + a) / 2 + (1 / 2 : ℝ))
    (hS1 : |X| ≤ (1 / 2 : ℝ) + (a + b) / 2)
    (hS2 : |Y| ≤ (1 / 2 : ℝ) + (b + a) / 2) :
    ∃ dx dy : ℝ,
      |X + dx| ≤ (1 / 2 : ℝ) ∧ |Y + dy| ≤ (1 / 2 : ℝ) ∧
        |a * dx + b * dy| ≤ (1 / 2 : ℝ) ∧
          |-b * dx + a * dy| ≤ (1 / 2 : ℝ) := by
  by_cases hb_eq : b = 0
  · have ha_sq : a ^ 2 = 1 := by nlinarith
    have ha_eq : a = 1 := by
      rcases sq_eq_one_iff.mp ha_sq with ha | ha
      · exact ha
      · nlinarith
    have hX_le_one : |X| ≤ (1 : ℝ) := by
      have h := hS1
      rw [ha_eq, hb_eq] at h
      norm_num at h ⊢
      exact h
    have hY_le_one : |Y| ≤ (1 : ℝ) := by
      have h := hS2
      rw [ha_eq, hb_eq] at h
      norm_num at h ⊢
      exact h
    refine ⟨-X / 2, -Y / 2, ?_, ?_, ?_, ?_⟩
    · rw [abs_le] at hX_le_one ⊢
      constructor <;> nlinarith
    · rw [abs_le] at hY_le_one ⊢
      constructor <;> nlinarith
    · simpa [ha_eq, hb_eq, abs_neg, abs_div] using
        (div_le_div_of_nonneg_right hX_le_one (by norm_num : (0 : ℝ) ≤ 2))
    · simpa [ha_eq, hb_eq, abs_neg, abs_div] using
        (div_le_div_of_nonneg_right hY_le_one (by norm_num : (0 : ℝ) ≤ 2))
  · by_cases ha_eq_zero : a = 0
    · have hb_sq : b ^ 2 = 1 := by nlinarith
      have hb_eq_one : b = 1 := by
        rcases sq_eq_one_iff.mp hb_sq with hb | hb
        · exact hb
        · nlinarith
      have hX_le_one : |X| ≤ (1 : ℝ) := by
        have h := hS1
        rw [ha_eq_zero, hb_eq_one] at h
        norm_num at h ⊢
        exact h
      have hY_le_one : |Y| ≤ (1 : ℝ) := by
        have h := hS2
        rw [ha_eq_zero, hb_eq_one] at h
        norm_num at h ⊢
        exact h
      refine ⟨-X / 2, -Y / 2, ?_, ?_, ?_, ?_⟩
      · rw [abs_le] at hX_le_one ⊢
        constructor <;> nlinarith
      · rw [abs_le] at hY_le_one ⊢
        constructor <;> nlinarith
      · simpa [ha_eq_zero, hb_eq_one, abs_neg, abs_div] using
          (div_le_div_of_nonneg_right hY_le_one (by norm_num : (0 : ℝ) ≤ 2))
      · simpa [ha_eq_zero, hb_eq_one, abs_neg, abs_div] using
          (div_le_div_of_nonneg_right hX_le_one (by norm_num : (0 : ℝ) ≤ 2))
    · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq_zero)
      have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb_eq)
      rcases abs_le.mp hT1 with ⟨hT1lo, hT1hi⟩
      rcases abs_le.mp hT2 with ⟨hT2lo, hT2hi⟩
      rcases abs_le.mp hS1 with ⟨hS1lo, hS1hi⟩
      rcases abs_le.mp hS2 with ⟨hS2lo, hS2hi⟩
      let L₀ : ℝ := -(1 / 2 : ℝ) - X
      let L₁ : ℝ := (-(1 / 2 : ℝ) - b / 2 + b * Y) / a
      let L₂ : ℝ := (-a / 2 - a * Y - (1 / 2 : ℝ)) / b
      let L₃ : ℝ := -(a + b) / 2
      let U₀ : ℝ := (1 / 2 : ℝ) - X
      let U₁ : ℝ := ((1 / 2 : ℝ) + b / 2 + b * Y) / a
      let U₂ : ℝ := (a / 2 - a * Y + (1 / 2 : ℝ)) / b
      let U₃ : ℝ := (a + b) / 2
      rcases exists_between_four_lowers_uppers L₀ L₁ L₂ L₃ U₀ U₁ U₂ U₃
          (by dsimp [L₀, U₀]; linarith)
          (by
            dsimp [L₀, U₁]
            field_simp [ha_pos.ne']
            nlinarith [hT1lo])
          (by
            dsimp [L₀, U₂]
            field_simp [hb_pos.ne']
            nlinarith [hT2hi])
          (by
            dsimp [L₀, U₃]
            nlinarith [hS1lo])
          (by
            dsimp [L₁, U₀]
            field_simp [ha_pos.ne']
            nlinarith [hT1hi])
          (by
            dsimp [L₁, U₁]
            change (-(1 / 2 : ℝ) - b / 2 + b * Y) * a⁻¹ ≤
              ((1 / 2 : ℝ) + b / 2 + b * Y) * a⁻¹
            exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr ha_pos.le))
          (by
            dsimp [L₁, U₂]
            field_simp [ha_pos.ne', hb_pos.ne']
            nlinarith [hS2lo, hunit])
          (by
            dsimp [L₁, U₃]
            field_simp [ha_pos.ne']
            nlinarith [hS2hi, hunit])
          (by
            dsimp [L₂, U₀]
            field_simp [hb_pos.ne']
            nlinarith [hT2lo])
          (by
            dsimp [L₂, U₁]
            field_simp [ha_pos.ne', hb_pos.ne']
            nlinarith [hS2hi, hunit])
          (by
            dsimp [L₂, U₂]
            change (-a / 2 - a * Y - (1 / 2 : ℝ)) * b⁻¹ ≤
              (a / 2 - a * Y + (1 / 2 : ℝ)) * b⁻¹
            exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hb_pos.le))
          (by
            dsimp [L₂, U₃]
            field_simp [hb_pos.ne']
            nlinarith [hS2lo, hunit])
          (by
            dsimp [L₃, U₀]
            nlinarith [hS1hi])
          (by
            dsimp [L₃, U₁]
            field_simp [ha_pos.ne']
            nlinarith [hS2lo, hunit])
          (by
            dsimp [L₃, U₂]
            field_simp [hb_pos.ne']
            nlinarith [hS2hi, hunit])
          (by
            dsimp [L₃, U₃]
            linarith)
        with ⟨dx, hL₀dx, hL₁dx, hL₂dx, hL₃dx, hdxU₀, hdxU₁, hdxU₂, hdxU₃⟩
      have hL₁dx_mul : (-(1 / 2 : ℝ) - b / 2 + b * Y) ≤ a * dx := by
        have h := mul_le_mul_of_nonneg_left hL₁dx ha_pos.le
        dsimp [L₁] at h
        field_simp [ha_pos.ne'] at h
        linarith
      have hdxU₁_mul : a * dx ≤ (1 / 2 : ℝ) + b / 2 + b * Y := by
        have h := mul_le_mul_of_nonneg_left hdxU₁ ha_pos.le
        dsimp [U₁] at h
        field_simp [ha_pos.ne'] at h
        linarith
      have hL₂dx_mul : (-a / 2 - a * Y - (1 / 2 : ℝ)) ≤ b * dx := by
        have h := mul_le_mul_of_nonneg_left hL₂dx hb_pos.le
        dsimp [L₂] at h
        field_simp [hb_pos.ne'] at h
        linarith
      have hdxU₂_mul : b * dx ≤ a / 2 - a * Y + (1 / 2 : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hdxU₂ hb_pos.le
        dsimp [U₂] at h
        field_simp [hb_pos.ne'] at h
        linarith
      let M₀ : ℝ := -(1 / 2 : ℝ) - Y
      let M₁ : ℝ := (-(1 / 2 : ℝ) - a * dx) / b
      let M₂ : ℝ := (-(1 / 2 : ℝ) + b * dx) / a
      let N₀ : ℝ := (1 / 2 : ℝ) - Y
      let N₁ : ℝ := ((1 / 2 : ℝ) - a * dx) / b
      let N₂ : ℝ := ((1 / 2 : ℝ) + b * dx) / a
      rcases exists_between_three_lowers_uppers M₀ M₁ M₂ N₀ N₁ N₂
          (by dsimp [M₀, N₀]; linarith)
          (by
            dsimp [M₀, N₁]
            field_simp [hb_pos.ne']
            nlinarith [hdxU₁_mul])
          (by
            dsimp [M₀, N₂]
            field_simp [ha_pos.ne']
            nlinarith [hL₂dx_mul])
          (by
            dsimp [M₁, N₀]
            field_simp [hb_pos.ne']
            nlinarith [hL₁dx_mul])
          (by
            dsimp [M₁, N₁]
            change (-(1 / 2 : ℝ) - a * dx) * b⁻¹ ≤
              ((1 / 2 : ℝ) - a * dx) * b⁻¹
            exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hb_pos.le))
          (by
            dsimp [M₁, N₂]
            field_simp [ha_pos.ne', hb_pos.ne']
            have hL₃dx' : -(a + b) / 2 ≤ dx := by simpa [L₃] using hL₃dx
            nlinarith [hL₃dx', hunit])
          (by
            dsimp [M₂, N₀]
            field_simp [ha_pos.ne']
            nlinarith [hdxU₂_mul])
          (by
            dsimp [M₂, N₁]
            field_simp [ha_pos.ne', hb_pos.ne']
            have hdxU₃' : dx ≤ (a + b) / 2 := by simpa [U₃] using hdxU₃
            nlinarith [hdxU₃', hunit])
          (by
            dsimp [M₂, N₂]
            change (-(1 / 2 : ℝ) + b * dx) * a⁻¹ ≤
              ((1 / 2 : ℝ) + b * dx) * a⁻¹
            exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr ha_pos.le))
        with ⟨dy, hM₀dy, hM₁dy, hM₂dy, hdyN₀, hdyN₁, hdyN₂⟩
      refine ⟨dx, dy, ?_, ?_, ?_, ?_⟩
      · rw [abs_le]
        dsimp [L₀, U₀] at hL₀dx hdxU₀
        constructor <;> linarith
      · rw [abs_le]
        dsimp [M₀, N₀] at hM₀dy hdyN₀
        constructor <;> linarith
      · rw [abs_le]
        dsimp [M₁, N₁] at hM₁dy hdyN₁
        constructor
        · have h := mul_le_mul_of_nonneg_left hM₁dy hb_pos.le
          field_simp [hb_pos.ne'] at h
          nlinarith
        · have h := mul_le_mul_of_nonneg_left hdyN₁ hb_pos.le
          field_simp [hb_pos.ne'] at h
          nlinarith
      · rw [abs_le]
        dsimp [M₂, N₂] at hM₂dy hdyN₂
        constructor
        · have h := mul_le_mul_of_nonneg_left hM₂dy ha_pos.le
          field_simp [ha_pos.ne'] at h
          nlinarith
        · have h := mul_le_mul_of_nonneg_left hdyN₂ ha_pos.le
          field_simp [ha_pos.ne'] at h
          nlinarith

theorem square_minkowski_witness_closed_rotation_nonneg_algebra
    (a b X Y : ℝ)
    (ha0 : 0 ≤ a)
    (hb0 : 0 ≤ b)
    (hunit : a ^ 2 + b ^ 2 = 1)
    (hT1 : |a * X + b * Y| ≤ (a + b) / 2 + (1 / 2 : ℝ))
    (hT2 : |-b * X + a * Y| ≤ (b + a) / 2 + (1 / 2 : ℝ))
    (hS1 : |X| ≤ (1 / 2 : ℝ) + (a + b) / 2)
    (hS2 : |Y| ≤ (1 / 2 : ℝ) + (b + a) / 2) :
    ∃ xS yS xT yT : ℝ,
      |xS| ≤ (1 / 2 : ℝ) ∧ |yS| ≤ (1 / 2 : ℝ) ∧
        |xT| ≤ (1 / 2 : ℝ) ∧ |yT| ≤ (1 / 2 : ℝ) ∧
          X = xS - (xT * a + yT * (-b)) ∧
            Y = yS - (xT * b + yT * a) := by
  rcases closed_rotation_rectangles_intersect_of_sat_nonneg a b X Y
      ha0 hb0 hunit hT1 hT2 hS1 hS2 with
    ⟨dx, dy, hSx, hSy, hTx, hTy⟩
  let xS : ℝ := X + dx
  let yS : ℝ := Y + dy
  let xT : ℝ := a * dx + b * dy
  let yT : ℝ := -b * dx + a * dy
  refine ⟨xS, yS, xT, yT, hSx, hSy, hTx, hTy, ?_, ?_⟩
  · dsimp [xS, xT, yT]
    have hdx :
        (a * dx + b * dy) * a + (-b * dx + a * dy) * -b =
          dx * (a ^ 2 + b ^ 2) := by ring
    rw [hdx, hunit]
    ring
  · dsimp [yS, xT, yT]
    have hdy :
        (a * dx + b * dy) * b + (-b * dx + a * dy) * a =
          dy * (a ^ 2 + b ^ 2) := by ring
    rw [hdy, hunit]
    ring

theorem square_minkowski_witness_closed_rotation_algebra
    (a b X Y : ℝ)
    (hunit : a ^ 2 + b ^ 2 = 1)
    (hT1 : |a * X + b * Y| ≤ (|a| + |b|) / 2 + (1 / 2 : ℝ))
    (hT2 : |-b * X + a * Y| ≤ (|b| + |a|) / 2 + (1 / 2 : ℝ))
    (hS1 : |X| ≤ (1 / 2 : ℝ) + (|a| + |b|) / 2)
    (hS2 : |Y| ≤ (1 / 2 : ℝ) + (|b| + |a|) / 2) :
    ∃ xS yS xT yT : ℝ,
      |xS| ≤ (1 / 2 : ℝ) ∧ |yS| ≤ (1 / 2 : ℝ) ∧
        |xT| ≤ (1 / 2 : ℝ) ∧ |yT| ≤ (1 / 2 : ℝ) ∧
          X = xS - (xT * a + yT * (-b)) ∧
            Y = yS - (xT * b + yT * a) := by
  by_cases ha0 : 0 ≤ a
  · by_cases hb0 : 0 ≤ b
    · exact square_minkowski_witness_closed_rotation_nonneg_algebra a b X Y
        ha0 hb0 hunit
        (by simpa [abs_of_nonneg ha0, abs_of_nonneg hb0] using hT1)
        (by simpa [abs_of_nonneg ha0, abs_of_nonneg hb0] using hT2)
        (by simpa [abs_of_nonneg ha0, abs_of_nonneg hb0] using hS1)
        (by simpa [abs_of_nonneg ha0, abs_of_nonneg hb0] using hS2)
    · have hb0' : 0 ≤ -b := by linarith
      have hb_nonpos : b ≤ 0 := le_of_not_ge hb0
      rcases square_minkowski_witness_closed_rotation_nonneg_algebra a (-b) X (-Y)
          ha0 hb0'
          (by simpa using hunit)
          (by
            have hrewrite : a * X + (-b) * (-Y) = a * X + b * Y := by ring
            simpa [hrewrite, abs_of_nonneg ha0, abs_of_nonpos hb_nonpos] using hT1)
          (by
            have hrewrite : -(-b) * X + a * (-Y) = -( -b * X + a * Y) := by ring
            have hflip : |b * X - a * Y| = |-b * X + a * Y| := by
              rw [show b * X - a * Y = -(-b * X + a * Y) by ring, abs_neg]
            have hT2' : |b * X - a * Y| ≤ (a + -b) / 2 + (1 / 2 : ℝ) := by
              rw [hflip]
              simpa [abs_of_nonneg ha0, abs_of_nonpos hb_nonpos,
                add_comm] using hT2
            simpa [hrewrite, abs_neg, abs_of_nonneg ha0, abs_of_nonpos hb_nonpos,
              add_comm, sub_eq_add_neg] using hT2')
          (by simpa [abs_of_nonneg ha0, abs_of_nonpos hb_nonpos] using hS1)
          (by simpa [abs_of_nonneg ha0, abs_of_nonpos hb_nonpos] using hS2) with
        ⟨xS, yS, xT, yT, hxS, hyS, hxT, hyT, hX, hYneg⟩
      refine ⟨xS, -yS, xT, -yT, hxS, ?_, hxT, ?_, ?_, ?_⟩
      · simpa [abs_neg] using hyS
      · simpa [abs_neg] using hyT
      · simpa [sub_eq_add_neg, add_comm, mul_comm, mul_left_comm, mul_assoc] using hX
      · have hY := congrArg Neg.neg hYneg
        simpa [sub_eq_add_neg, add_comm, mul_comm, mul_left_comm, mul_assoc] using hY
  · have ha0' : 0 ≤ -a := by linarith
    have ha_nonpos : a ≤ 0 := le_of_not_ge ha0
    by_cases hb0 : 0 ≤ b
    · rcases square_minkowski_witness_closed_rotation_nonneg_algebra (-a) b (-X) Y
          ha0' hb0
          (by simpa using hunit)
          (by
            have hrewrite : (-a) * (-X) + b * Y = a * X + b * Y := by ring
            simpa [hrewrite, abs_of_nonpos ha_nonpos, abs_of_nonneg hb0] using hT1)
          (by
            have hrewrite : -b * (-X) + (-a) * Y = -( -b * X + a * Y) := by ring
            have hflip : |b * X - a * Y| = |-b * X + a * Y| := by
              rw [show b * X - a * Y = -(-b * X + a * Y) by ring, abs_neg]
            have hT2' : |b * X - a * Y| ≤ (b + -a) / 2 + (1 / 2 : ℝ) := by
              rw [hflip]
              simpa [abs_of_nonpos ha_nonpos, abs_of_nonneg hb0,
                add_comm] using hT2
            simpa [hrewrite, abs_neg, abs_of_nonpos ha_nonpos, abs_of_nonneg hb0,
              add_comm, sub_eq_add_neg] using hT2')
          (by simpa [abs_of_nonpos ha_nonpos, abs_of_nonneg hb0] using hS1)
          (by simpa [abs_of_nonpos ha_nonpos, abs_of_nonneg hb0] using hS2) with
        ⟨xS, yS, xT, yT, hxS, hyS, hxT, hyT, hXneg, hY⟩
      refine ⟨-xS, yS, xT, -yT, ?_, hyS, hxT, ?_, ?_, ?_⟩
      · simpa [abs_neg] using hxS
      · simpa [abs_neg] using hyT
      · have hX := congrArg Neg.neg hXneg
        simpa [sub_eq_add_neg, add_comm, mul_comm, mul_left_comm, mul_assoc] using hX
      · simpa [sub_eq_add_neg, add_comm, mul_comm, mul_left_comm, mul_assoc] using hY
    · have hb0' : 0 ≤ -b := by linarith
      have hb_nonpos : b ≤ 0 := le_of_not_ge hb0
      rcases square_minkowski_witness_closed_rotation_nonneg_algebra (-a) (-b) (-X) (-Y)
          ha0' hb0'
          (by simpa using hunit)
          (by
            have hrewrite : (-a) * (-X) + (-b) * (-Y) = a * X + b * Y := by ring
            simpa [hrewrite, abs_of_nonpos ha_nonpos, abs_of_nonpos hb_nonpos] using hT1)
          (by
            have hrewrite : -(-b) * (-X) + (-a) * (-Y) = -b * X + a * Y := by ring
            simpa [hrewrite, abs_of_nonpos ha_nonpos, abs_of_nonpos hb_nonpos] using hT2)
          (by simpa [abs_of_nonpos ha_nonpos, abs_of_nonpos hb_nonpos] using hS1)
          (by simpa [abs_of_nonpos ha_nonpos, abs_of_nonpos hb_nonpos] using hS2) with
        ⟨xS, yS, xT, yT, hxS, hyS, hxT, hyT, hXneg, hYneg⟩
      refine ⟨-xS, -yS, xT, yT, ?_, ?_, hxT, hyT, ?_, ?_⟩
      · simpa [abs_neg] using hxS
      · simpa [abs_neg] using hyS
      · have hX := congrArg Neg.neg hXneg
        simpa [sub_eq_add_neg, add_comm, mul_comm, mul_left_comm, mul_assoc] using hX
      · have hY := congrArg Neg.neg hYneg
        simpa [sub_eq_add_neg, add_comm, mul_comm, mul_left_comm, mul_assoc] using hY

theorem square_minkowski_witness_closed_algebra
    (α β γ δ X Y : ℝ)
    (hrow1 : α ^ 2 + β ^ 2 = 1)
    (hrow2 : γ ^ 2 + δ ^ 2 = 1)
    (horth : α * γ + β * δ = 0)
    (hT1 : |α * X + β * Y| ≤ (|α| + |β|) / 2 + (1 / 2 : ℝ))
    (hT2 : |γ * X + δ * Y| ≤ (|γ| + |δ|) / 2 + (1 / 2 : ℝ))
    (hS1 : |X| ≤ (1 / 2 : ℝ) + (|α| + |γ|) / 2)
    (hS2 : |Y| ≤ (1 / 2 : ℝ) + (|β| + |δ|) / 2) :
    ∃ xS yS xT yT : ℝ,
      |xS| ≤ (1 / 2 : ℝ) ∧ |yS| ≤ (1 / 2 : ℝ) ∧
        |xT| ≤ (1 / 2 : ℝ) ∧ |yT| ≤ (1 / 2 : ℝ) ∧
          X = xS - (xT * α + yT * γ) ∧
            Y = yS - (xT * β + yT * δ) := by
  rcases orthonormal_rows_det_eq_or α β γ δ hrow1 hrow2 horth with hdet | hdet
  · rcases orthonormal_rows_pos_orientation α β γ δ hrow1 horth hdet with
      ⟨hγ, hδ⟩
    subst γ
    subst δ
    exact square_minkowski_witness_closed_rotation_algebra α β X Y hrow1
      (by simpa using hT1)
      (by simpa [add_comm, mul_comm, mul_left_comm, mul_assoc] using hT2)
      (by simpa [add_comm] using hS1)
      (by simpa [add_comm] using hS2)
  · rcases orthonormal_rows_neg_orientation α β γ δ hrow1 horth hdet with
      ⟨hγ, hδ⟩
    subst γ
    subst δ
    rcases square_minkowski_witness_closed_rotation_algebra α (-β) X (-Y)
        (by simpa using hrow1)
        (by
          have hrewrite : α * X + -β * -Y = α * X + β * Y := by ring
          simpa [hrewrite] using hT1)
        (by
          have hrewrite : -(-β) * X + α * -Y = β * X - α * Y := by ring
          have hT2' : |β * X - α * Y| ≤ (|β| + |α|) / 2 + (1 / 2 : ℝ) := by
            simpa [sub_eq_add_neg, add_comm, mul_comm, mul_left_comm, mul_assoc]
              using hT2
          simpa [hrewrite, sub_eq_add_neg] using hT2')
        (by simpa [abs_neg, add_comm] using hS1)
        (by simpa [abs_neg, add_comm] using hS2) with
      ⟨xS, yS, xT, yT, hxS, hyS, hxT, hyT, hX, hYneg⟩
    refine ⟨xS, -yS, xT, yT, hxS, ?_, hxT, hyT, ?_, ?_⟩
    · simpa [abs_neg] using hyS
    · simpa using hX
    · have hY := congrArg Neg.neg hYneg
      simpa [sub_eq_add_neg, add_comm, mul_comm, mul_left_comm, mul_assoc] using hY

theorem square_minkowski_witness_algebra
    (α β γ δ X Y : ℝ)
    (hrow1 : α ^ 2 + β ^ 2 = 1)
    (hrow2 : γ ^ 2 + δ ^ 2 = 1)
    (horth : α * γ + β * δ = 0)
    (hT1 : |α * X + β * Y| < (|α| + |β|) / 2 + (1 / 2 : ℝ))
    (hT2 : |γ * X + δ * Y| < (|γ| + |δ|) / 2 + (1 / 2 : ℝ))
    (hS1 : |X| < (1 / 2 : ℝ) + (|α| + |γ|) / 2)
    (hS2 : |Y| < (1 / 2 : ℝ) + (|β| + |δ|) / 2) :
    ∃ xS yS xT yT : ℝ,
      |xS| < (1 / 2 : ℝ) ∧ |yS| < (1 / 2 : ℝ) ∧
        |xT| < (1 / 2 : ℝ) ∧ |yT| < (1 / 2 : ℝ) ∧
          X = xS - (xT * α + yT * γ) ∧
            Y = yS - (xT * β + yT * δ) := by
  let B₁ : ℝ := (|α| + |β|) / 2 + (1 / 2 : ℝ)
  let B₂ : ℝ := (|γ| + |δ|) / 2 + (1 / 2 : ℝ)
  let B₃ : ℝ := (1 / 2 : ℝ) + (|α| + |γ|) / 2
  let B₄ : ℝ := (1 / 2 : ℝ) + (|β| + |δ|) / 2
  rcases exists_common_one_lt_mul_abs_le_four
      (α * X + β * Y) (γ * X + δ * Y) X Y
      B₁ B₂ B₃ B₄
      (by simpa [B₁] using hT1)
      (by simpa [B₂] using hT2)
      (by simpa [B₃] using hS1)
      (by simpa [B₄] using hS2) with
    ⟨lam, hlam, hlamT1, hlamT2, hlamS1, hlamS2⟩
  have hlampos : 0 < lam := lt_trans zero_lt_one hlam
  have hT1_closed :
      |α * (lam * X) + β * (lam * Y)| ≤ B₁ := by
    rw [show α * (lam * X) + β * (lam * Y) = lam * (α * X + β * Y) by ring]
    rw [abs_mul, abs_of_pos hlampos]
    exact hlamT1
  have hT2_closed :
      |γ * (lam * X) + δ * (lam * Y)| ≤ B₂ := by
    rw [show γ * (lam * X) + δ * (lam * Y) = lam * (γ * X + δ * Y) by ring]
    rw [abs_mul, abs_of_pos hlampos]
    exact hlamT2
  have hS1_closed : |lam * X| ≤ B₃ := by
    rw [abs_mul, abs_of_pos hlampos]
    exact hlamS1
  have hS2_closed : |lam * Y| ≤ B₄ := by
    rw [abs_mul, abs_of_pos hlampos]
    exact hlamS2
  rcases square_minkowski_witness_closed_algebra α β γ δ (lam * X) (lam * Y)
      hrow1 hrow2 horth
      (by simpa [B₁] using hT1_closed)
      (by simpa [B₂] using hT2_closed)
      (by simpa [B₃] using hS1_closed)
      (by simpa [B₄] using hS2_closed) with
    ⟨xS, yS, xT, yT, hxS, hyS, hxT, hyT, hX, hY⟩
  refine ⟨xS / lam, yS / lam, xT / lam, yT / lam, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hlampos]
    have hhalf_div_lt : (1 / 2 : ℝ) / lam < (1 / 2 : ℝ) := by
      rw [div_lt_iff₀ hlampos]
      nlinarith
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hxS (le_of_lt hlampos)) hhalf_div_lt
  · rw [abs_div, abs_of_pos hlampos]
    have hhalf_div_lt : (1 / 2 : ℝ) / lam < (1 / 2 : ℝ) := by
      rw [div_lt_iff₀ hlampos]
      nlinarith
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hyS (le_of_lt hlampos)) hhalf_div_lt
  · rw [abs_div, abs_of_pos hlampos]
    have hhalf_div_lt : (1 / 2 : ℝ) / lam < (1 / 2 : ℝ) := by
      rw [div_lt_iff₀ hlampos]
      nlinarith
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hxT (le_of_lt hlampos)) hhalf_div_lt
  · rw [abs_div, abs_of_pos hlampos]
    have hhalf_div_lt : (1 / 2 : ℝ) / lam < (1 / 2 : ℝ) := by
      rw [div_lt_iff₀ hlampos]
      nlinarith
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hyT (le_of_lt hlampos)) hhalf_div_lt
  · apply (mul_right_inj' (ne_of_gt hlampos)).mp
    calc
        lam * X = xS - (xT * α + yT * γ) := hX
        _ = lam * (xS / lam - ((xT / lam) * α + (yT / lam) * γ)) := by
          field_simp [hlampos.ne']
  · apply (mul_right_inj' (ne_of_gt hlampos)).mp
    calc
        lam * Y = yS - (xT * β + yT * δ) := hY
        _ = lam * (yS / lam - ((xT / lam) * β + (yT / lam) * δ)) := by
          field_simp [hlampos.ne']

theorem square_minkowski_witness_of_strict_nonseparating_axes
    (eS fS eT fT d : Point)
    (heS_norm : ‖eS‖ = (1 : ℝ))
    (hfS_norm : ‖fS‖ = (1 : ℝ))
    (hefS : inner ℝ eS fS = 0)
    (heT_norm : ‖eT‖ = (1 : ℝ))
    (hfT_norm : ‖fT‖ = (1 : ℝ))
    (hefT : inner ℝ eT fT = 0)
    (hT_eT :
      |inner ℝ d eT| <
        (|inner ℝ eT eS| + |inner ℝ eT fS|) / 2 + (1 / 2 : ℝ))
    (hT_fT :
      |inner ℝ d fT| <
        (|inner ℝ fT eS| + |inner ℝ fT fS|) / 2 + (1 / 2 : ℝ))
    (hS_eS :
      |inner ℝ d eS| <
        (1 / 2 : ℝ) + (|inner ℝ eT eS| + |inner ℝ fT eS|) / 2)
    (hS_fS :
      |inner ℝ d fS| <
        (1 / 2 : ℝ) + (|inner ℝ eT fS| + |inner ℝ fT fS|) / 2) :
    ∃ xS yS xT yT : ℝ,
      |xS| < (1 / 2 : ℝ) ∧ |yS| < (1 / 2 : ℝ) ∧
        |xT| < (1 / 2 : ℝ) ∧ |yT| < (1 / 2 : ℝ) ∧
          d = xS • eS + yS • fS - (xT • eT + yT • fT) := by
  let α : ℝ := inner ℝ eT eS
  let β : ℝ := inner ℝ eT fS
  let γ : ℝ := inner ℝ fT eS
  let δ : ℝ := inner ℝ fT fS
  let X : ℝ := inner ℝ d eS
  let Y : ℝ := inner ℝ d fS
  have hrow1 : α ^ 2 + β ^ 2 = 1 := by
    have hparse := orthonormalPair_inner_sq_sum eS fS eT heS_norm hfS_norm hefS
    simpa [α, β, heT_norm, real_inner_comm] using hparse
  have hrow2 : γ ^ 2 + δ ^ 2 = 1 := by
    have hparse := orthonormalPair_inner_sq_sum eS fS fT heS_norm hfS_norm hefS
    simpa [γ, δ, hfT_norm, real_inner_comm] using hparse
  have horth : α * γ + β * δ = 0 := by
    have hinner := orthonormalPair_inner_eq_sum eS fS eT fT
      heS_norm hfS_norm hefS
    rw [hefT] at hinner
    simpa [α, β, γ, δ, real_inner_comm] using hinner.symm
  have hT1' : |α * X + β * Y| < (|α| + |β|) / 2 + (1 / 2 : ℝ) := by
    have hinner := orthonormalPair_inner_eq_sum eS fS d eT
      heS_norm hfS_norm hefS
    have hrewrite : inner ℝ d eT = α * X + β * Y := by
      rw [hinner]
      simp [α, β, X, Y, real_inner_comm]
      ring
    rwa [← hrewrite]
  have hT2' : |γ * X + δ * Y| < (|γ| + |δ|) / 2 + (1 / 2 : ℝ) := by
    have hinner := orthonormalPair_inner_eq_sum eS fS d fT
      heS_norm hfS_norm hefS
    have hrewrite : inner ℝ d fT = γ * X + δ * Y := by
      rw [hinner]
      simp [γ, δ, X, Y, real_inner_comm]
      ring
    rwa [← hrewrite]
  rcases square_minkowski_witness_algebra α β γ δ X Y
      hrow1 hrow2 horth hT1' hT2'
      (by simpa [α, γ, X] using hS_eS)
      (by simpa [β, δ, Y] using hS_fS) with
    ⟨xS, yS, xT, yT, hxS, hyS, hxT, hyT, hX, hY⟩
  refine ⟨xS, yS, xT, yT, hxS, hyS, hxT, hyT, ?_⟩
  let rhs : Point := xS • eS + yS • fS - (xT • eT + yT • fT)
  have hcoord_e : inner ℝ (d - rhs) eS = 0 := by
    have heT_eS : inner ℝ eT eS = α := rfl
    have hfT_eS : inner ℝ fT eS = γ := rfl
    dsimp [rhs, X] at hX ⊢
    rw [inner_sub_left, inner_sub_left, inner_add_left, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left]
    have heS_self : inner ℝ eS eS = 1 := by
      simp [inner_self_eq_norm_sq_to_K, heS_norm]
    have hfS_eS : inner ℝ fS eS = 0 := by
      simpa [real_inner_comm] using hefS
    rw [heS_self, hfS_eS, heT_eS, hfT_eS]
    simp
    linarith
  have hcoord_f : inner ℝ (d - rhs) fS = 0 := by
    have heT_fS : inner ℝ eT fS = β := rfl
    have hfT_fS : inner ℝ fT fS = δ := rfl
    dsimp [rhs, Y] at hY ⊢
    rw [inner_sub_left, inner_sub_left, inner_add_left, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left]
    have heS_fS : inner ℝ eS fS = 0 := hefS
    have hfS_self : inner ℝ fS fS = 1 := by
      simp [inner_self_eq_norm_sq_to_K, hfS_norm]
    rw [heS_fS, hfS_self, heT_fS, hfT_fS]
    simp
    linarith
  have hnorm_sq := orthonormalPair_inner_sq_sum eS fS (d - rhs)
    heS_norm hfS_norm hefS
  have hnorm_zero : ‖d - rhs‖ = 0 := by
    have hcoord_e' : inner ℝ eS (d - rhs) = 0 := by
      simpa [real_inner_comm] using hcoord_e
    have hcoord_f' : inner ℝ fS (d - rhs) = 0 := by
      simpa [real_inner_comm] using hcoord_f
    have hsq : ‖d - rhs‖ ^ 2 = 0 := by
      rw [hcoord_e', hcoord_f'] at hnorm_sq
      nlinarith
    exact sq_eq_zero_iff.mp hsq
  have hdiff : d - rhs = 0 := by
    simpa using norm_eq_zero.mp hnorm_zero
  dsimp [rhs] at hdiff ⊢
  exact sub_eq_zero.mp hdiff

theorem unit_square_interiors_intersect_of_strict_nonseparating_axes
    (S T : UnitSquare)
    (eS fS eT fT : Point)
    (heS_norm : ‖eS‖ = (1 : ℝ))
    (hfS_norm : ‖fS‖ = (1 : ℝ))
    (hefS : inner ℝ eS fS = 0)
    (hcarrierS :
      S.carrier =
        {P : Point | |inner ℝ (P - S.center) eS| ≤ (1 / 2 : ℝ) ∧
          |inner ℝ (P - S.center) fS| ≤ (1 / 2 : ℝ)})
    (heT_norm : ‖eT‖ = (1 : ℝ))
    (hfT_norm : ‖fT‖ = (1 : ℝ))
    (hefT : inner ℝ eT fT = 0)
    (hcarrierT :
      T.carrier =
        {P : Point | |inner ℝ (P - T.center) eT| ≤ (1 / 2 : ℝ) ∧
          |inner ℝ (P - T.center) fT| ≤ (1 / 2 : ℝ)})
    (hT_eT :
      |inner ℝ (T.center - S.center) eT| <
        (|inner ℝ eT eS| + |inner ℝ eT fS|) / 2 + (1 / 2 : ℝ))
    (hT_fT :
      |inner ℝ (T.center - S.center) fT| <
        (|inner ℝ fT eS| + |inner ℝ fT fS|) / 2 + (1 / 2 : ℝ))
    (hS_eS :
      |inner ℝ (T.center - S.center) eS| <
        (1 / 2 : ℝ) + (|inner ℝ eT eS| + |inner ℝ fT eS|) / 2)
    (hS_fS :
      |inner ℝ (T.center - S.center) fS| <
        (1 / 2 : ℝ) + (|inner ℝ eT fS| + |inner ℝ fT fS|) / 2) :
    ∃ P : Point, P ∈ interior S.carrier ∧ P ∈ interior T.carrier := by
  let d : Point := T.center - S.center
  rcases square_minkowski_witness_of_strict_nonseparating_axes
      eS fS eT fT d
      heS_norm hfS_norm hefS heT_norm hfT_norm hefT
      (by simpa [d] using hT_eT)
      (by simpa [d] using hT_fT)
      (by simpa [d] using hS_eS)
      (by simpa [d] using hS_fS) with
    ⟨xS, yS, xT, yT, hxS, hyS, hxT, hyT, hd⟩
  let P : Point := S.center + xS • eS + yS • fS
  have hP_S_e :
      inner ℝ (P - S.center) eS = xS := by
    have hvec : P - S.center = xS • eS + yS • fS := by
      dsimp [P]
      abel
    have hself : inner ℝ eS eS = 1 := by
      simp [inner_self_eq_norm_sq_to_K, heS_norm]
    have hfse : inner ℝ fS eS = 0 := by
      simpa [real_inner_comm] using hefS
    rw [hvec, inner_add_left, inner_smul_left, inner_smul_left, hself, hfse]
    simp
  have hP_S_f :
      inner ℝ (P - S.center) fS = yS := by
    have hvec : P - S.center = xS • eS + yS • fS := by
      dsimp [P]
      abel
    have hfeS : inner ℝ fS eS = 0 := by
      simpa [real_inner_comm] using hefS
    have hself : inner ℝ fS fS = 1 := by
      simp [inner_self_eq_norm_sq_to_K, hfS_norm]
    rw [hvec, inner_add_left, inner_smul_left, inner_smul_left, hefS, hself]
    simp
  have hP_T_vec :
      P - T.center = xT • eT + yT • fT := by
    have hTcenter : T.center = S.center + d := by
      dsimp [d]
      abel
    dsimp [P]
    rw [hTcenter, hd]
    abel
  have hP_T_e :
      inner ℝ (P - T.center) eT = xT := by
    rw [hP_T_vec]
    have hself : inner ℝ eT eT = 1 := by
      simp [inner_self_eq_norm_sq_to_K, heT_norm]
    have hfTeT : inner ℝ fT eT = 0 := by
      simpa [real_inner_comm] using hefT
    rw [inner_add_left, inner_smul_left, inner_smul_left, hself, hfTeT]
    simp
  have hP_T_f :
      inner ℝ (P - T.center) fT = yT := by
    rw [hP_T_vec]
    have hself : inner ℝ fT fT = 1 := by
      simp [inner_self_eq_norm_sq_to_K, hfT_norm]
    rw [inner_add_left, inner_smul_left, inner_smul_left, hefT, hself]
    simp
  refine ⟨P, ?_, ?_⟩
  · exact unit_square_mem_interior_of_abs_inner_lt S P eS fS
      heS_norm hfS_norm hefS hcarrierS
      (by simpa [hP_S_e] using hxS)
      (by simpa [hP_S_f] using hyS)
  · exact unit_square_mem_interior_of_abs_inner_lt T P eT fT
      heT_norm hfT_norm hefT hcarrierT
      (by simpa [hP_T_e] using hxT)
      (by simpa [hP_T_f] using hyT)

theorem unit_square_disjoint_separating_axis
    (S T : UnitSquare)
    (eS fS eT fT : Point)
    (heS_norm : ‖eS‖ = (1 : ℝ))
    (hfS_norm : ‖fS‖ = (1 : ℝ))
    (hefS : inner ℝ eS fS = 0)
    (hcarrierS :
      S.carrier =
        {P : Point | |inner ℝ (P - S.center) eS| ≤ (1 / 2 : ℝ) ∧
          |inner ℝ (P - S.center) fS| ≤ (1 / 2 : ℝ)})
    (heT_norm : ‖eT‖ = (1 : ℝ))
    (hfT_norm : ‖fT‖ = (1 : ℝ))
    (hefT : inner ℝ eT fT = 0)
    (hcarrierT :
      T.carrier =
        {P : Point | |inner ℝ (P - T.center) eT| ≤ (1 / 2 : ℝ) ∧
          |inner ℝ (P - T.center) fT| ≤ (1 / 2 : ℝ)})
    (hdisj : Disjoint (interior S.carrier) (interior T.carrier)) :
    ((|inner ℝ eT eS| + |inner ℝ eT fS|) / 2 + (1 / 2 : ℝ) ≤
        |inner ℝ (T.center - S.center) eT|) ∨
      ((|inner ℝ fT eS| + |inner ℝ fT fS|) / 2 + (1 / 2 : ℝ) ≤
        |inner ℝ (T.center - S.center) fT|) ∨
      ((1 / 2 : ℝ) + (|inner ℝ eT eS| + |inner ℝ fT eS|) / 2 ≤
        |inner ℝ (T.center - S.center) eS|) ∨
      ((1 / 2 : ℝ) + (|inner ℝ eT fS| + |inner ℝ fT fS|) / 2 ≤
        |inner ℝ (T.center - S.center) fS|) := by
  by_contra hnone
  have hT_eT :
      |inner ℝ (T.center - S.center) eT| <
        (|inner ℝ eT eS| + |inner ℝ eT fS|) / 2 + (1 / 2 : ℝ) := by
    exact lt_of_not_ge (fun hsep => hnone (Or.inl hsep))
  have hT_fT :
      |inner ℝ (T.center - S.center) fT| <
        (|inner ℝ fT eS| + |inner ℝ fT fS|) / 2 + (1 / 2 : ℝ) := by
    exact lt_of_not_ge (fun hsep => hnone (Or.inr (Or.inl hsep)))
  have hS_eS :
      |inner ℝ (T.center - S.center) eS| <
        (1 / 2 : ℝ) + (|inner ℝ eT eS| + |inner ℝ fT eS|) / 2 := by
    exact lt_of_not_ge (fun hsep => hnone (Or.inr (Or.inr (Or.inl hsep))))
  have hS_fS :
      |inner ℝ (T.center - S.center) fS| <
        (1 / 2 : ℝ) + (|inner ℝ eT fS| + |inner ℝ fT fS|) / 2 := by
    exact lt_of_not_ge (fun hsep => hnone (Or.inr (Or.inr (Or.inr hsep))))
  rcases unit_square_interiors_intersect_of_strict_nonseparating_axes
      S T eS fS eT fT heS_norm hfS_norm hefS hcarrierS
      heT_norm hfT_norm hefT hcarrierT hT_eT hT_fT hS_eS hS_fS with
    ⟨P, hPS, hPT⟩
  rw [Set.disjoint_left] at hdisj
  exact hdisj hPS hPT

theorem nonObtuse_swap
    (A B C : Point)
    (h : NonObtuseTriangle A B C) :
    NonObtuseTriangle A C B := by
  rcases h with ⟨hA, hB, hC⟩
  dsimp [NonObtuseTriangle]
  constructor
  · simpa [dist_comm, add_comm] using hA
  constructor
  · simpa [dist_comm, add_comm] using hC
  · simpa [dist_comm, add_comm] using hB

end CenterAreaLemma
end

-- from CenterAreaLemma/Reciprocal/Frames.lean
noncomputable section
open Set Module
open scoped EuclideanGeometry
namespace CenterAreaLemma.Reciprocal
structure Frame where
  e : Point
  f : Point
  e_norm : ‖e‖ = (1 : ℝ)
  f_norm : ‖f‖ = (1 : ℝ)
  orthogonal : inner ℝ e f = 0

def Frame.carrierAt (F : Frame) (P : Point) : Set Point :=
  {Q : Point | |inner ℝ (Q - P) F.e| ≤ (1 / 2 : ℝ) ∧
    |inner ℝ (Q - P) F.f| ≤ (1 / 2 : ℝ)}

def Frame.IsAxis (F : Frame) (n : Point) : Prop :=
  n = F.e ∨ n = -F.e ∨ n = F.f ∨ n = -F.f

theorem Frame.isAxis_e (F : Frame) : F.IsAxis F.e := Or.inl rfl

theorem Frame.isAxis_f (F : Frame) : F.IsAxis F.f :=
  Or.inr (Or.inr (Or.inl rfl))

theorem Frame.IsAxis.neg {F : Frame} {n : Point} (hn : F.IsAxis n) :
    F.IsAxis (-n) := by
  rcases hn with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · simpa using F.isAxis_e
  · exact Or.inr (Or.inr (Or.inr rfl))
  · simpa using F.isAxis_f

theorem Frame.IsAxis.norm_eq_one {F : Frame} {n : Point} (hn : F.IsAxis n) :
    ‖n‖ = (1 : ℝ) := by
  rcases hn with rfl | rfl | rfl | rfl
  · exact F.e_norm
  · simpa using F.e_norm
  · exact F.f_norm
  · simpa using F.f_norm

def Frame.halfWidth (F : Frame) (n : Point) : ℝ :=
  (|inner ℝ n F.e| + |inner ℝ n F.f|) / 2

theorem Frame.halfWidth_neg (F : Frame) (n : Point) :
    F.halfWidth (-n) = F.halfWidth n := by
  simp [Frame.halfWidth]

theorem Frame.halfWidth_axis {F : Frame} {n : Point} (hn : F.IsAxis n) :
    F.halfWidth n = (1 / 2 : ℝ) := by
  rcases hn with rfl | rfl | rfl | rfl <;>
    simp [Frame.halfWidth, F.e_norm, F.f_norm, F.orthogonal, real_inner_comm]

theorem Frame.half_le_halfWidth (F : Frame) (n : Point)
    (hn : ‖n‖ = (1 : ℝ)) :
    (1 / 2 : ℝ) ≤ F.halfWidth n := by
  have hparseval :=
    orthonormalPair_inner_sq_sum F.e F.f n F.e_norm F.f_norm F.orthogonal
  have hsq :
      (inner ℝ n F.e) ^ 2 + (inner ℝ n F.f) ^ 2 = 1 := by
    calc
      (inner ℝ n F.e) ^ 2 + (inner ℝ n F.f) ^ 2 =
          (inner ℝ F.e n) ^ 2 + (inner ℝ F.f n) ^ 2 := by
            rw [real_inner_comm n F.e, real_inner_comm n F.f]
      _ = 1 := by simpa [hn] using hparseval
  let a : ℝ := |inner ℝ n F.e|
  let b : ℝ := |inner ℝ n F.f|
  have hab_sq : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b]
    simpa [sq_abs] using hsq
  have hab_nonneg : 0 ≤ a + b := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hab_sq_ge : (1 : ℝ) ^ 2 ≤ (a + b) ^ 2 := by
    nlinarith [mul_nonneg (abs_nonneg (inner ℝ n F.e))
      (abs_nonneg (inner ℝ n F.f))]
  have hab_ge : 1 ≤ a + b :=
    (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hab_nonneg).1 hab_sq_ge
  dsimp [Frame.halfWidth, a, b] at hab_ge ⊢
  linarith

def frameThreshold (F G : Frame) (n : Point) : ℝ :=
  F.halfWidth n + G.halfWidth n

theorem frameThreshold_neg (F G : Frame) (n : Point) :
    frameThreshold F G (-n) = frameThreshold F G n := by
  simp [frameThreshold, Frame.halfWidth_neg]

theorem one_le_frameThreshold (F G : Frame) (n : Point)
    (hn : ‖n‖ = (1 : ℝ)) :
    1 ≤ frameThreshold F G n := by
  have hF := F.half_le_halfWidth n hn
  have hG := G.half_le_halfWidth n hn
  simp only [frameThreshold]
  linarith

theorem UnitSquare.exists_frame (S : UnitSquare) :
    ∃ F : Frame, S.carrier = F.carrierAt S.center := by
  rcases unit_square_has_side_normal_witness S with
    ⟨e, f, he, hf, hef, hcarrier⟩
  exact ⟨⟨e, f, he, hf, hef⟩, hcarrier⟩

end CenterAreaLemma.Reciprocal
end

-- from CenterAreaLemma/Reciprocal/FixedBranches.lean
noncomputable section
open Set Module
open scoped EuclideanGeometry
namespace CenterAreaLemma.Reciprocal
inductive BranchOwner
  | left
  | right
  deriving DecidableEq

structure OwnedBranch (F G : Frame) where
  owner : BranchOwner
  normal : Point
  normal_norm : ‖normal‖ = (1 : ℝ)
  normal_owner :
    match owner with
    | .left => F.IsAxis normal
    | .right => G.IsAxis normal

def OwnedBranch.Holds {F G : Frame} (b : OwnedBranch F G)
    (P Q : Point) : Prop :=
  frameThreshold F G b.normal ≤ inner ℝ (Q - P) b.normal

theorem OwnedBranch.threshold_ge_one {F G : Frame} (b : OwnedBranch F G) :
    1 ≤ frameThreshold F G b.normal :=
  one_le_frameThreshold F G b.normal b.normal_norm

private theorem exists_ownedBranch_of_axis
    {F G : Frame} {P Q n : Point} (owner : BranchOwner)
    (hnorm : ‖n‖ = (1 : ℝ))
    (howner : match owner with
      | .left => F.IsAxis n
      | .right => G.IsAxis n)
    (hsep : frameThreshold F G n ≤ |inner ℝ (Q - P) n|) :
    ∃ b : OwnedBranch F G, b.Holds P Q := by
  by_cases hproj : 0 ≤ inner ℝ (Q - P) n
  · let b : OwnedBranch F G :=
      { owner := owner
        normal := n
        normal_norm := hnorm
        normal_owner := howner }
    refine ⟨b, ?_⟩
    simpa [OwnedBranch.Holds, b, abs_of_nonneg hproj] using hsep
  · have hproj_nonpos : inner ℝ (Q - P) n ≤ 0 := le_of_not_ge hproj
    let b : OwnedBranch F G :=
      { owner := owner
        normal := -n
        normal_norm := by simpa using hnorm
        normal_owner := by
          cases owner with
          | left => exact Frame.IsAxis.neg howner
          | right => exact Frame.IsAxis.neg howner }
    refine ⟨b, ?_⟩
    rw [OwnedBranch.Holds, frameThreshold_neg]
    simpa [b, inner_neg_right, abs_of_nonpos hproj_nonpos] using hsep

theorem exists_ownedBranch_of_disjoint
    (S T : UnitSquare) (F G : Frame)
    (hframeS : S.carrier = F.carrierAt S.center)
    (hframeT : T.carrier = G.carrierAt T.center)
    (hdisj : Disjoint (interior S.carrier) (interior T.carrier)) :
    ∃ b : OwnedBranch F G, b.Holds S.center T.center := by
  have hsat := unit_square_disjoint_separating_axis
    S T F.e F.f G.e G.f
    F.e_norm F.f_norm F.orthogonal hframeS
    G.e_norm G.f_norm G.orthogonal hframeT hdisj
  rcases hsat with hGe | hGf | hFe | hFf
  · apply exists_ownedBranch_of_axis (F := F) (G := G)
      (P := S.center) (Q := T.center) .right G.e_norm G.isAxis_e
    rw [frameThreshold, Frame.halfWidth_axis G.isAxis_e]
    simpa [Frame.halfWidth] using hGe
  · apply exists_ownedBranch_of_axis (F := F) (G := G)
      (P := S.center) (Q := T.center) .right G.f_norm G.isAxis_f
    rw [frameThreshold, Frame.halfWidth_axis G.isAxis_f]
    simpa [Frame.halfWidth, real_inner_comm] using hGf
  · apply exists_ownedBranch_of_axis (F := F) (G := G)
      (P := S.center) (Q := T.center) .left F.e_norm F.isAxis_e
    rw [frameThreshold, Frame.halfWidth_axis F.isAxis_e]
    simpa [Frame.halfWidth, real_inner_comm] using hFe
  · apply exists_ownedBranch_of_axis (F := F) (G := G)
      (P := S.center) (Q := T.center) .left F.f_norm F.isAxis_f
    rw [frameThreshold, Frame.halfWidth_axis F.isAxis_f]
    simpa [Frame.halfWidth, real_inner_comm] using hFf

end CenterAreaLemma.Reciprocal
end

-- from CenterAreaLemma/Reciprocal/Extremal.lean
noncomputable section
open Set Module
open scoped EuclideanGeometry Topology
namespace CenterAreaLemma.Reciprocal
def FixedBranchConstraints
    (n₁ n₂ n₃ : Point) (H₁ H₂ H₃ : ℝ) (B C : Point) : Prop :=
  H₁ ≤ inner ℝ B n₁ ∧
    H₂ ≤ inner ℝ (C - B) n₂ ∧
      H₃ ≤ inner ℝ (-C) n₃

def FixedBranchCounterexample
    (n₁ n₂ n₃ : Point) (H₁ H₂ H₃ : ℝ) (B C : Point) : Prop :=
  FixedBranchConstraints n₁ n₂ n₃ H₁ H₂ H₃ B C ∧
    NonObtuseTriangle origin B C ∧
      0 < signedDoubleArea origin B C ∧
        signedDoubleArea origin B C < 1

def StrictlyAcuteTriangle (A B C : Point) : Prop :=
  dist A B ^ 2 + dist A C ^ 2 > dist B C ^ 2 ∧
    dist A B ^ 2 + dist B C ^ 2 > dist A C ^ 2 ∧
      dist A C ^ 2 + dist B C ^ 2 > dist A B ^ 2

structure FixedBranchMinimum
    (n₁ n₂ n₃ : Point) (H₁ H₂ H₃ D₀ : ℝ) where
  B : Point
  C : Point
  constraints : FixedBranchConstraints n₁ n₂ n₃ H₁ H₂ H₃ B C
  nonObtuse : NonObtuseTriangle origin B C
  area_pos : 0 < signedDoubleArea origin B C
  area_le_start : signedDoubleArea origin B C ≤ D₀
  area_lt_one : signedDoubleArea origin B C < 1
  side_ge_one :
    1 ≤ dist origin B ∧ 1 ≤ dist B C ∧ 1 ≤ dist origin C
  norm_lt_two : ‖B‖ < 2 ∧ ‖C‖ < 2
  acute : StrictlyAcuteTriangle origin B C
  minimal : ∀ B' C',
    FixedBranchCounterexample n₁ n₂ n₃ H₁ H₂ H₃ B' C' →
      signedDoubleArea origin B C ≤ signedDoubleArea origin B' C'

private theorem pair_sum_le_two_pair_products
    {alpha beta gamma : ℝ}
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma)
    (halpha_beta : 1 ≤ alpha + beta)
    (halpha_gamma : 1 ≤ alpha + gamma) :
    beta + gamma ≤ 2 * (alpha * beta + alpha * gamma + beta * gamma) := by
  by_cases hhalf : (1 / 2 : ℝ) ≤ alpha
  · have hb : 0 ≤ (2 * alpha - 1) * beta :=
      mul_nonneg (by linarith) hbeta
    have hg : 0 ≤ (2 * alpha - 1) * gamma :=
      mul_nonneg (by linarith) hgamma
    have hbg : 0 ≤ beta * gamma := mul_nonneg hbeta hgamma
    nlinarith
  · have hu : 0 ≤ beta - (1 - alpha) := by linarith
    have hv : 0 ≤ gamma - (1 - alpha) := by linarith
    have huv : 0 ≤ (beta - (1 - alpha)) * (gamma - (1 - alpha)) :=
      mul_nonneg hu hv
    have haone : 0 ≤ alpha * (1 - alpha) :=
      mul_nonneg halpha (by linarith)
    nlinarith

private theorem side_sq_le_two_area_sq_scalar
    {x y z areaSq : ℝ}
    (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hx_nonobtuse : x ≤ y + z)
    (hy_nonobtuse : y ≤ x + z)
    (hz_nonobtuse : z ≤ x + y)
    (harea :
      4 * areaSq = 2 * x * y + 2 * x * z + 2 * y * z - x ^ 2 - y ^ 2 - z ^ 2) :
    x ≤ 2 * areaSq := by
  let alpha := (y + z - x) / 2
  let beta := (x + z - y) / 2
  let gamma := (x + y - z) / 2
  have halpha : 0 ≤ alpha := by dsimp [alpha]; linarith
  have hbeta : 0 ≤ beta := by dsimp [beta]; linarith
  have hgamma : 0 ≤ gamma := by dsimp [gamma]; linarith
  have hy_eq : y = alpha + gamma := by dsimp [alpha, gamma]; ring
  have hz_eq : z = alpha + beta := by dsimp [alpha, beta]; ring
  have hx_eq : x = beta + gamma := by dsimp [beta, gamma]; ring
  have harea_eq : areaSq = alpha * beta + alpha * gamma + beta * gamma := by
    dsimp [alpha, beta, gamma]
    nlinarith [harea]
  have hpair := pair_sum_le_two_pair_products halpha hbeta hgamma
    (by linarith [hz_eq, hz]) (by linarith [hy_eq, hy])
  linarith

theorem signedDoubleArea_sq_heron (B C : Point) :
    4 * signedDoubleArea origin B C ^ 2 =
      2 * dist origin B ^ 2 * dist origin C ^ 2 +
        2 * dist origin B ^ 2 * dist B C ^ 2 +
        2 * dist origin C ^ 2 * dist B C ^ 2 -
        (dist origin B ^ 2) ^ 2 - (dist origin C ^ 2) ^ 2 -
          (dist B C ^ 2) ^ 2 := by
  have hgram := signedDoubleArea_sq_eq_gram origin B C
  have hsub := norm_sub_sq_real B C
  simp [origin, dist_eq_norm] at hgram ⊢
  nlinarith [hgram, hsub]

theorem norm_ge_one_of_fixed_halfspace
    {n d : Point} {H : ℝ}
    (hn : ‖n‖ = (1 : ℝ)) (hH : 1 ≤ H) (hhold : H ≤ inner ℝ d n) :
    1 ≤ ‖d‖ := by
  have hinner : inner ℝ d n ≤ ‖d‖ * ‖n‖ := real_inner_le_norm d n
  rw [hn, mul_one] at hinner
  linarith

theorem fixedBranchConstraints_side_ge_one
    {n₁ n₂ n₃ : Point} {H₁ H₂ H₃ : ℝ} {B C : Point}
    (hn₁ : ‖n₁‖ = (1 : ℝ)) (hn₂ : ‖n₂‖ = (1 : ℝ)) (hn₃ : ‖n₃‖ = (1 : ℝ))
    (hH₁ : 1 ≤ H₁) (hH₂ : 1 ≤ H₂) (hH₃ : 1 ≤ H₃)
    (hconstraints : FixedBranchConstraints n₁ n₂ n₃ H₁ H₂ H₃ B C) :
    1 ≤ dist origin B ∧ 1 ≤ dist B C ∧ 1 ≤ dist origin C := by
  rcases hconstraints with ⟨h₁, h₂, h₃⟩
  have hB := norm_ge_one_of_fixed_halfspace hn₁ hH₁ h₁
  have hCB := norm_ge_one_of_fixed_halfspace hn₂ hH₂ h₂
  have hC := norm_ge_one_of_fixed_halfspace hn₃ hH₃ h₃
  constructor
  · simpa [origin, dist_eq_norm] using hB
  constructor
  · simpa [dist_eq_norm, norm_sub_rev] using hCB
  · simpa [origin, dist_eq_norm] using hC

theorem side_sq_le_two_signedDoubleArea_sq
    {B C : Point}
    (hsides : 1 ≤ dist origin B ∧ 1 ≤ dist B C ∧ 1 ≤ dist origin C)
    (hnonobtuse : NonObtuseTriangle origin B C) :
    dist origin B ^ 2 ≤ 2 * signedDoubleArea origin B C ^ 2 ∧
      dist B C ^ 2 ≤ 2 * signedDoubleArea origin B C ^ 2 ∧
        dist origin C ^ 2 ≤ 2 * signedDoubleArea origin B C ^ 2 := by
  rcases hsides with ⟨hB, hBC, hC⟩
  rcases hnonobtuse with ⟨hA, hBangle, hCangle⟩
  have hBsq : 1 ≤ dist origin B ^ 2 := by nlinarith [sq_nonneg (dist origin B - 1)]
  have hBCsq : 1 ≤ dist B C ^ 2 := by nlinarith [sq_nonneg (dist B C - 1)]
  have hCsq : 1 ≤ dist origin C ^ 2 := by nlinarith [sq_nonneg (dist origin C - 1)]
  have hheron := signedDoubleArea_sq_heron B C
  constructor
  · exact side_sq_le_two_area_sq_scalar hCsq hBCsq
      (by linarith [hCangle]) (by linarith [hBangle]) (by linarith [hA]) hheron
  constructor
  · exact side_sq_le_two_area_sq_scalar hBsq hCsq
      (by linarith [hA]) (by linarith [hCangle]) (by linarith [hBangle]) (by
      nlinarith [hheron])
  · exact side_sq_le_two_area_sq_scalar hBsq hBCsq
      (by linarith [hBangle]) (by linarith [hA]) (by linarith [hCangle]) (by
      nlinarith [hheron])

private theorem strict_triangle_slacks_scalar
    {x y z areaSq : ℝ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (harea_lt : areaSq < 1)
    (hx_nonobtuse : x ≤ y + z)
    (hy_nonobtuse : y ≤ x + z)
    (hz_nonobtuse : z ≤ x + y)
    (harea :
      4 * areaSq = 2 * x * y + 2 * x * z + 2 * y * z - x ^ 2 - y ^ 2 - z ^ 2) :
    x < y + z ∧ y < x + z ∧ z < x + y := by
  have hxy_nonneg : 0 ≤ (x - 1) * (y - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hxz_nonneg : 0 ≤ (x - 1) * (z - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hyz_nonneg : 0 ≤ (y - 1) * (z - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hxy : 1 ≤ x * y := by nlinarith
  have hxz : 1 ≤ x * z := by nlinarith
  have hyz : 1 ≤ y * z := by nlinarith
  constructor
  · by_contra h
    have heq : x = y + z := by linarith
    nlinarith [harea, hyz]
  constructor
  · by_contra h
    have heq : y = x + z := by linarith
    nlinarith [harea, hxz]
  · by_contra h
    have heq : z = x + y := by linarith
    nlinarith [harea, hxy]

theorem strictlyAcute_of_nonObtuse_of_sides_ge_one_of_area_lt_one
    {B C : Point}
    (hsides : 1 ≤ dist origin B ∧ 1 ≤ dist B C ∧ 1 ≤ dist origin C)
    (hnonobtuse : NonObtuseTriangle origin B C)
    (harea_nonneg : 0 ≤ signedDoubleArea origin B C)
    (harea_lt : signedDoubleArea origin B C < 1) :
    StrictlyAcuteTriangle origin B C := by
  rcases hsides with ⟨hB, hBC, hC⟩
  rcases hnonobtuse with ⟨hA, hBangle, hCangle⟩
  have hBsq : 1 ≤ dist origin B ^ 2 := by nlinarith [sq_nonneg (dist origin B - 1)]
  have hBCsq : 1 ≤ dist B C ^ 2 := by nlinarith [sq_nonneg (dist B C - 1)]
  have hCsq : 1 ≤ dist origin C ^ 2 := by nlinarith [sq_nonneg (dist origin C - 1)]
  have harea_sq_lt : signedDoubleArea origin B C ^ 2 < 1 := by nlinarith
  have hstrict := strict_triangle_slacks_scalar hBsq hCsq hBCsq harea_sq_lt
    (by linarith [hCangle]) (by linarith [hBangle]) (by linarith [hA])
    (signedDoubleArea_sq_heron B C)
  exact ⟨by linarith [hstrict.2.2], by linarith [hstrict.2.1], by linarith [hstrict.1]⟩

theorem norm_lt_two_of_fixedBranchCounterexample
    {n₁ n₂ n₃ : Point} {H₁ H₂ H₃ : ℝ} {B C : Point}
    (hn₁ : ‖n₁‖ = (1 : ℝ)) (hn₂ : ‖n₂‖ = (1 : ℝ)) (hn₃ : ‖n₃‖ = (1 : ℝ))
    (hH₁ : 1 ≤ H₁) (hH₂ : 1 ≤ H₂) (hH₃ : 1 ≤ H₃)
    (hconstraints : FixedBranchConstraints n₁ n₂ n₃ H₁ H₂ H₃ B C)
    (hnonobtuse : NonObtuseTriangle origin B C)
    (harea_nonneg : 0 ≤ signedDoubleArea origin B C)
    (harea_lt : signedDoubleArea origin B C < 1) :
    ‖B‖ < 2 ∧ ‖C‖ < 2 := by
  have hsides := fixedBranchConstraints_side_ge_one hn₁ hn₂ hn₃
    hH₁ hH₂ hH₃ hconstraints
  have hsq := side_sq_le_two_signedDoubleArea_sq hsides hnonobtuse
  have harea_sq_lt : signedDoubleArea origin B C ^ 2 < 1 := by nlinarith
  have hBsq : ‖B‖ ^ 2 < 2 := by
    simpa [origin, dist_eq_norm] using lt_of_le_of_lt hsq.1 (by nlinarith)
  have hCsq : ‖C‖ ^ 2 < 2 := by
    simpa [origin, dist_eq_norm] using lt_of_le_of_lt hsq.2.2 (by nlinarith)
  constructor <;> nlinarith [norm_nonneg B, norm_nonneg C]

private theorem continuous_signedDoubleArea_pair :
    Continuous (fun p : Point × Point ↦ signedDoubleArea origin p.1 p.2) := by
  simp only [signedDoubleArea, origin]
  fun_prop

private theorem isClosed_fixedBranchConstraints
    (n₁ n₂ n₃ : Point) (H₁ H₂ H₃ : ℝ) :
    IsClosed {p : Point × Point |
      FixedBranchConstraints n₁ n₂ n₃ H₁ H₂ H₃ p.1 p.2} := by
  unfold FixedBranchConstraints
  have hcont₁ : Continuous (fun p : Point × Point ↦ inner ℝ p.1 n₁) :=
    continuous_fst.inner continuous_const
  have hcont₂ : Continuous (fun p : Point × Point ↦ inner ℝ (p.2 - p.1) n₂) :=
    (continuous_snd.sub continuous_fst).inner continuous_const
  have hcont₃ : Continuous (fun p : Point × Point ↦ inner ℝ (-p.2) n₃) :=
    continuous_snd.neg.inner continuous_const
  exact (isClosed_le continuous_const hcont₁).inter
    ((isClosed_le continuous_const hcont₂).inter
      (isClosed_le continuous_const hcont₃))

private theorem isClosed_nonObtuseTriangle_origin :
    IsClosed {p : Point × Point | NonObtuseTriangle origin p.1 p.2} := by
  unfold NonObtuseTriangle
  have hdistB : Continuous (fun p : Point × Point ↦ dist origin p.1) :=
    continuous_const.dist continuous_fst
  have hdistC : Continuous (fun p : Point × Point ↦ dist origin p.2) :=
    continuous_const.dist continuous_snd
  have hdistBC : Continuous (fun p : Point × Point ↦ dist p.1 p.2) :=
    continuous_fst.dist continuous_snd
  exact (isClosed_le (hdistBC.pow 2) ((hdistB.pow 2).add (hdistC.pow 2))).inter
    ((isClosed_le (hdistC.pow 2) ((hdistB.pow 2).add (hdistBC.pow 2))).inter
      (isClosed_le (hdistB.pow 2) ((hdistC.pow 2).add (hdistBC.pow 2))))

def fixedBranchMinimizationSet
    (n₁ n₂ n₃ : Point) (H₁ H₂ H₃ D₀ : ℝ) : Set (Point × Point) :=
  (Metric.closedBall origin 2 ×ˢ Metric.closedBall origin 2) ∩
    {p : Point × Point |
      FixedBranchConstraints n₁ n₂ n₃ H₁ H₂ H₃ p.1 p.2 ∧
        NonObtuseTriangle origin p.1 p.2 ∧
          0 ≤ signedDoubleArea origin p.1 p.2 ∧
            signedDoubleArea origin p.1 p.2 ≤ D₀}

theorem fixedBranchMinimizationSet_isCompact
    (n₁ n₂ n₃ : Point) (H₁ H₂ H₃ D₀ : ℝ) :
    IsCompact (fixedBranchMinimizationSet n₁ n₂ n₃ H₁ H₂ H₃ D₀) := by
  apply ((isCompact_closedBall origin 2).prod (isCompact_closedBall origin 2)).inter_right
  exact (isClosed_fixedBranchConstraints n₁ n₂ n₃ H₁ H₂ H₃).inter
    (isClosed_nonObtuseTriangle_origin.inter
      ((isClosed_le continuous_const continuous_signedDoubleArea_pair).inter
        (isClosed_le continuous_signedDoubleArea_pair continuous_const)))

theorem exists_fixedBranchMinimum
    (n₁ n₂ n₃ : Point) (H₁ H₂ H₃ : ℝ) (B₀ C₀ : Point)
    (hn₁ : ‖n₁‖ = (1 : ℝ)) (hn₂ : ‖n₂‖ = (1 : ℝ)) (hn₃ : ‖n₃‖ = (1 : ℝ))
    (hH₁ : 1 ≤ H₁) (hH₂ : 1 ≤ H₂) (hH₃ : 1 ≤ H₃)
    (hconstraints₀ : FixedBranchConstraints n₁ n₂ n₃ H₁ H₂ H₃ B₀ C₀)
    (hnonobtuse₀ : NonObtuseTriangle origin B₀ C₀)
    (harea₀_pos : 0 < signedDoubleArea origin B₀ C₀)
    (harea₀_lt : signedDoubleArea origin B₀ C₀ < 1) :
    Nonempty (FixedBranchMinimum n₁ n₂ n₃ H₁ H₂ H₃
      (signedDoubleArea origin B₀ C₀)) := by
  let D₀ := signedDoubleArea origin B₀ C₀
  let K := fixedBranchMinimizationSet n₁ n₂ n₃ H₁ H₂ H₃ D₀
  have hnorm₀ := norm_lt_two_of_fixedBranchCounterexample hn₁ hn₂ hn₃
    hH₁ hH₂ hH₃ hconstraints₀ hnonobtuse₀ harea₀_pos.le harea₀_lt
  have hstart_mem : (B₀, C₀) ∈ K := by
    refine ⟨⟨?_, ?_⟩, hconstraints₀, hnonobtuse₀, harea₀_pos.le, le_rfl⟩
    · simpa [Metric.mem_closedBall, origin, dist_eq_norm] using hnorm₀.1.le
    · simpa [Metric.mem_closedBall, origin, dist_eq_norm] using hnorm₀.2.le
  have hKcompact : IsCompact K :=
    fixedBranchMinimizationSet_isCompact n₁ n₂ n₃ H₁ H₂ H₃ D₀
  obtain ⟨p, hpK, hpmin⟩ := hKcompact.exists_isMinOn
    ⟨(B₀, C₀), hstart_mem⟩ continuous_signedDoubleArea_pair.continuousOn
  rcases hpK with ⟨_hpball, hpconstraints, hpnonobtuse, hparea_nonneg, hparea_le⟩
  have hpsides := fixedBranchConstraints_side_ge_one hn₁ hn₂ hn₃
    hH₁ hH₂ hH₃ hpconstraints
  have hparea_lt : signedDoubleArea origin p.1 p.2 < 1 :=
    lt_of_le_of_lt hparea_le harea₀_lt
  have hpsq := side_sq_le_two_signedDoubleArea_sq hpsides hpnonobtuse
  have hparea_pos : 0 < signedDoubleArea origin p.1 p.2 := by
    have hside_sq : 1 ≤ dist origin p.1 ^ 2 := by
      nlinarith [hpsides.1, sq_nonneg (dist origin p.1 - 1)]
    nlinarith [hpsq.1]
  have hpnorm := norm_lt_two_of_fixedBranchCounterexample hn₁ hn₂ hn₃
    hH₁ hH₂ hH₃ hpconstraints hpnonobtuse hparea_nonneg hparea_lt
  have hpacute := strictlyAcute_of_nonObtuse_of_sides_ge_one_of_area_lt_one
    hpsides hpnonobtuse hparea_nonneg hparea_lt
  have hpmin' : ∀ q ∈ K,
      signedDoubleArea origin p.1 p.2 ≤ signedDoubleArea origin q.1 q.2 := by
    simpa [IsMinOn, IsMinFilter] using hpmin
  refine ⟨
    { B := p.1
      C := p.2
      constraints := hpconstraints
      nonObtuse := hpnonobtuse
      area_pos := hparea_pos
      area_le_start := hparea_le
      area_lt_one := hparea_lt
      side_ge_one := hpsides
      norm_lt_two := hpnorm
      acute := hpacute
      minimal := ?_ }⟩
  intro B' C' hcandidate
  rcases hcandidate with ⟨hconstraints', hnonobtuse', harea'_pos, harea'_lt⟩
  by_cases harea'_le : signedDoubleArea origin B' C' ≤ D₀
  · have hnorm' := norm_lt_two_of_fixedBranchCounterexample hn₁ hn₂ hn₃
      hH₁ hH₂ hH₃ hconstraints' hnonobtuse' harea'_pos.le harea'_lt
    apply hpmin' (B', C')
    refine ⟨⟨?_, ?_⟩, hconstraints', hnonobtuse', harea'_pos.le, harea'_le⟩
    · simpa [Metric.mem_closedBall, origin, dist_eq_norm] using hnorm'.1.le
    · simpa [Metric.mem_closedBall, origin, dist_eq_norm] using hnorm'.2.le
  · exact hparea_le.trans (le_of_not_ge harea'_le)

end CenterAreaLemma.Reciprocal
end

-- from CenterAreaLemma/Reciprocal/Farkas.lean
noncomputable section
open scoped RealInnerProductSpace Topology
open Filter Bornology
namespace CenterAreaLemma.Reciprocal
variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def generatorMap (a : Fin 3 → E) : (Fin 3 → ℝ) →ₗ[ℝ] E :=
  { toFun := fun lambda ↦ ∑ i, lambda i • a i
    map_add' := by
      intro lambda mu
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := by
      intro r lambda
      simp [Finset.smul_sum, smul_smul] }

def generatorCone (a : Fin 3 → E) : PointedCone ℝ E :=
  (PointedCone.positive ℝ (Fin 3 → ℝ)).map (generatorMap a)

omit [CompleteSpace E] in
theorem mem_generatorCone_iff {a : Fin 3 → E} {x : E} :
    x ∈ generatorCone a ↔
      ∃ lambda : Fin 3 → ℝ, (∀ i, 0 ≤ lambda i) ∧ ∑ i, lambda i • a i = x := by
  rw [generatorCone, PointedCone.mem_map]
  constructor
  · rintro ⟨lambda, hlambda, hsum⟩
    exact ⟨lambda, fun i ↦ hlambda i, hsum⟩
  · rintro ⟨lambda, hlambda, hsum⟩
    exact ⟨lambda, hlambda, hsum⟩

omit [CompleteSpace E] in
theorem isClosed_generatorCone_of_strictDual
    (a : Fin 3 → E) (w : E) (hw : ∀ i, 0 < ⟪a i, w⟫) :
    IsClosed (generatorCone a : Set E) := by
  let delta : ℝ := min ⟪a 0, w⟫ (min ⟪a 1, w⟫ ⟪a 2, w⟫)
  have hdelta_pos : 0 < delta := by
    dsimp [delta]
    exact lt_min (hw 0) (lt_min (hw 1) (hw 2))
  have hdelta_le : ∀ i, delta ≤ ⟪a i, w⟫ := by
    intro i
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine IsSeqClosed.isClosed ?_
  intro y x hy hyx
  choose lambda hlambda_nonneg hlambda_eq using
    fun n ↦ (mem_generatorCone_iff.mp (hy n))
  have hy_inner : Tendsto (fun n ↦ ⟪y n, w⟫) atTop (𝓝 ⟪x, w⟫) :=
    hyx.inner tendsto_const_nhds
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto _ hy_inner).exists_norm_le
  have hC_nonneg : 0 ≤ C := by
    exact (norm_nonneg ((fun n ↦ ⟪y n, w⟫) 0)).trans
      (hC _ (Set.mem_range_self 0))
  have hlambda_norm : ∀ n, ‖lambda n‖ ≤ C / delta := by
    intro n
    apply (pi_norm_le_iff_of_nonneg (div_nonneg hC_nonneg hdelta_pos.le)).2
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hlambda_nonneg n i)]
    apply (le_div_iff₀' hdelta_pos).2
    calc
      delta * lambda n i
          ≤ ∑ j, delta * lambda n j := by
              exact Finset.single_le_sum
                (fun j _ ↦ mul_nonneg hdelta_pos.le (hlambda_nonneg n j))
                (Finset.mem_univ i)
      _ ≤ ∑ j, lambda n j * ⟪a j, w⟫ := by
            apply Finset.sum_le_sum
            intro j _
            rw [mul_comm delta (lambda n j)]
            exact mul_le_mul_of_nonneg_left (hdelta_le j) (hlambda_nonneg n j)
      _ = ⟪y n, w⟫ := by
            rw [← hlambda_eq n, sum_inner]
            apply Finset.sum_congr rfl
            intro j _
            rw [real_inner_smul_left]
      _ ≤ ‖⟪y n, w⟫‖ := Real.le_norm_self _
      _ ≤ C := hC _ ⟨n, rfl⟩
  have hlambda_bounded : IsBounded (Set.range lambda) := by
    apply isBounded_iff_forall_norm_le.mpr
    exact ⟨C / delta, fun z ⟨n, hn⟩ ↦ hn ▸ hlambda_norm n⟩
  obtain ⟨lambdaLimit, _, phi, hphi_mono, hphi⟩ :=
    tendsto_subseq_of_bounded (x := lambda) hlambda_bounded
      (fun n ↦ Set.mem_range_self n)
  have hlambdaLimit_nonneg : ∀ i, 0 ≤ lambdaLimit i := by
    intro i
    apply isClosed_Ici.mem_of_tendsto
      ((continuous_apply i).continuousAt.tendsto.comp hphi)
    exact Filter.Eventually.of_forall fun n ↦ hlambda_nonneg (phi n) i
  have hmap_limit : Tendsto (fun n ↦ generatorMap a (lambda (phi n))) atTop
      (𝓝 (generatorMap a lambdaLimit)) :=
    (LinearMap.continuous_of_finiteDimensional (generatorMap a)).continuousAt.tendsto.comp hphi
  have hy_subseq : Tendsto (fun n ↦ y (phi n)) atTop (𝓝 x) :=
    hyx.comp hphi_mono.tendsto_atTop
  have hmap_eq : generatorMap a lambdaLimit = x := by
    apply tendsto_nhds_unique hmap_limit
    convert hy_subseq using 1
    ext n
    exact hlambda_eq (phi n)
  apply mem_generatorCone_iff.mpr
  exact ⟨lambdaLimit, hlambdaLimit_nonneg, hmap_eq⟩

theorem exists_nonnegative_generator_coefficients_of_isClosed
    (a : Fin 3 → E) (g : E)
    (hclosed : IsClosed (generatorCone a : Set E))
    (hdual : ∀ v : E, (∀ i, 0 ≤ ⟪a i, v⟫) → 0 ≤ ⟪g, v⟫) :
    ∃ lambda : Fin 3 → ℝ,
      (∀ i, 0 ≤ lambda i) ∧ g = ∑ i, lambda i • a i := by
  let C : ProperCone ℝ E :=
    { toSubmodule := generatorCone a
      isClosed' := hclosed }
  have hg_doubleDual :
      g ∈ ProperCone.innerDual (ProperCone.innerDual (C : Set E) : Set E) := by
    rw [ProperCone.mem_innerDual]
    intro v hv
    rw [real_inner_comm]
    apply hdual v
    intro i
    apply hv
    change a i ∈ C
    change a i ∈ generatorCone a
    apply mem_generatorCone_iff.mpr
    refine ⟨fun j ↦ if j = i then 1 else 0, ?_, ?_⟩
    · intro j
      by_cases hji : j = i <;> simp [hji]
    · simp
  have hgC : g ∈ C := by
    rw [← ProperCone.innerDual_innerDual C]
    exact hg_doubleDual
  obtain ⟨lambda, hlambda, hsum⟩ := mem_generatorCone_iff.mp hgC
  exact ⟨lambda, hlambda, hsum.symm⟩

theorem exists_nonnegative_generator_coefficients
    (a : Fin 3 → E) (g w : E)
    (hw : ∀ i, 0 < ⟪a i, w⟫)
    (hdual : ∀ v : E, (∀ i, 0 ≤ ⟪a i, v⟫) → 0 ≤ ⟪g, v⟫) :
    ∃ lambda : Fin 3 → ℝ,
      (∀ i, 0 ≤ lambda i) ∧ g = ∑ i, lambda i • a i := by
  exact exists_nonnegative_generator_coefficients_of_isClosed a g
    (isClosed_generatorCone_of_strictDual a w hw) hdual

end CenterAreaLemma.Reciprocal
end

-- from CenterAreaLemma/Reciprocal/Forces.lean
noncomputable section
namespace CenterAreaLemma.Reciprocal
def SineSystem
    (lambda₁ lambda₂ lambda₃ H₁ H₂ H₃ s₁ s₂ s₃ : ℝ) : Prop :=
  H₁ = lambda₂ * s₁ + lambda₃ * s₃ ∧
    H₂ = lambda₃ * s₂ + lambda₁ * s₁ ∧
      H₃ = lambda₁ * s₃ + lambda₂ * s₂

theorem multiplier_sum_ge_two_of_s₃_nonpos
    (lambda₁ lambda₂ lambda₃ H₁ H₂ H₃ s₁ s₂ s₃ : ℝ)
    (hlambda₁ : 0 ≤ lambda₁)
    (hlambda₂ : 0 ≤ lambda₂)
    (hlambda₃ : 0 ≤ lambda₃)
    (hH₁ : 1 ≤ H₁)
    (hH₂ : 1 ≤ H₂)
    (hs₁ : s₁ ≤ 1)
    (hs₂ : s₂ ≤ 1)
    (hs₃ : s₃ ≤ 0)
    (hsystem : SineSystem lambda₁ lambda₂ lambda₃ H₁ H₂ H₃ s₁ s₂ s₃) :
    2 ≤ lambda₁ + lambda₂ + lambda₃ := by
  rcases hsystem with ⟨heq₁, heq₂, _heq₃⟩
  have hterm₁ : lambda₂ * s₁ ≤ lambda₂ := by
    nlinarith [mul_nonneg hlambda₂ (sub_nonneg.mpr hs₁)]
  have hterm₃ : lambda₃ * s₃ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlambda₃ hs₃
  have hlambda₂_one : 1 ≤ lambda₂ := by
    rw [heq₁] at hH₁
    linarith
  have hterm₂ : lambda₃ * s₂ ≤ lambda₃ := by
    nlinarith [mul_nonneg hlambda₃ (sub_nonneg.mpr hs₂)]
  have hterm₁' : lambda₁ * s₁ ≤ lambda₁ := by
    nlinarith [mul_nonneg hlambda₁ (sub_nonneg.mpr hs₁)]
  have hremaining : 1 ≤ lambda₁ + lambda₃ := by
    rw [heq₂] at hH₂
    linarith
  linarith

theorem multiplier_sum_ge_two_of_nonpositive_sine
    (lambda₁ lambda₂ lambda₃ H₁ H₂ H₃ s₁ s₂ s₃ : ℝ)
    (hlambda₁ : 0 ≤ lambda₁)
    (hlambda₂ : 0 ≤ lambda₂)
    (hlambda₃ : 0 ≤ lambda₃)
    (hH₁ : 1 ≤ H₁)
    (hH₂ : 1 ≤ H₂)
    (hH₃ : 1 ≤ H₃)
    (hs₁_le : s₁ ≤ 1)
    (hs₂_le : s₂ ≤ 1)
    (hs₃_le : s₃ ≤ 1)
    (hnonpos : s₁ ≤ 0 ∨ s₂ ≤ 0 ∨ s₃ ≤ 0)
    (hsystem : SineSystem lambda₁ lambda₂ lambda₃ H₁ H₂ H₃ s₁ s₂ s₃) :
    2 ≤ lambda₁ + lambda₂ + lambda₃ := by
  rcases hnonpos with hs₁ | hs₂ | hs₃
  · have hrotated :
        SineSystem lambda₂ lambda₃ lambda₁ H₂ H₃ H₁ s₂ s₃ s₁ := by
      rcases hsystem with ⟨h₁, h₂, h₃⟩
      exact ⟨h₂, h₃, h₁⟩
    have h := multiplier_sum_ge_two_of_s₃_nonpos
      lambda₂ lambda₃ lambda₁ H₂ H₃ H₁ s₂ s₃ s₁
      hlambda₂ hlambda₃ hlambda₁ hH₂ hH₃ hs₂_le hs₃_le hs₁ hrotated
    linarith
  · have hrotated :
        SineSystem lambda₃ lambda₁ lambda₂ H₃ H₁ H₂ s₃ s₁ s₂ := by
      rcases hsystem with ⟨h₁, h₂, h₃⟩
      exact ⟨h₃, h₁, h₂⟩
    have h := multiplier_sum_ge_two_of_s₃_nonpos
      lambda₃ lambda₁ lambda₂ H₃ H₁ H₂ s₃ s₁ s₂
      hlambda₃ hlambda₁ hlambda₂ hH₃ hH₁ hs₃_le hs₁_le hs₂ hrotated
    linarith
  · exact multiplier_sum_ge_two_of_s₃_nonpos
      lambda₁ lambda₂ lambda₃ H₁ H₂ H₃ s₁ s₂ s₃
      hlambda₁ hlambda₂ hlambda₃ hH₁ hH₂ hs₁_le hs₂_le hs₃ hsystem

theorem weighted_contact_sum_ge_two
    (lambda₁ lambda₂ lambda₃ H₁ H₂ H₃ : ℝ)
    (hlambda₁ : 0 ≤ lambda₁)
    (hlambda₂ : 0 ≤ lambda₂)
    (hlambda₃ : 0 ≤ lambda₃)
    (hH₁ : 1 ≤ H₁)
    (hH₂ : 1 ≤ H₂)
    (hH₃ : 1 ≤ H₃)
    (hsum : 2 ≤ lambda₁ + lambda₂ + lambda₃) :
    2 ≤ lambda₁ * H₁ + lambda₂ * H₂ + lambda₃ * H₃ := by
  have h₁ : lambda₁ ≤ lambda₁ * H₁ := by nlinarith
  have h₂ : lambda₂ ≤ lambda₂ * H₂ := by nlinarith
  have h₃ : lambda₃ ≤ lambda₃ * H₃ := by nlinarith
  linarith

end CenterAreaLemma.Reciprocal
end

-- from CenterAreaLemma/Reciprocal/ForceGeometry.lean
noncomputable section
open Module
open scoped EuclideanGeometry
namespace CenterAreaLemma.Reciprocal
def planarDet (u v : Point) : ℝ :=
  xCoord u * heightAboveXAxis v - heightAboveXAxis u * xCoord v

def quarterTurn (sigma : ℝ) (v : Point) : Point :=
  point (-sigma * heightAboveXAxis v) (sigma * xCoord v)

@[simp] theorem xCoord_quarterTurn (sigma : ℝ) (v : Point) :
    xCoord (quarterTurn sigma v) = -sigma * heightAboveXAxis v := by
  simp [quarterTurn, xCoord, point]

@[simp] theorem heightAboveXAxis_quarterTurn (sigma : ℝ) (v : Point) :
    heightAboveXAxis (quarterTurn sigma v) = sigma * xCoord v := by
  simp [quarterTurn, heightAboveXAxis, point]

theorem inner_eq_planar_coords (u v : Point) :
    inner ℝ u v =
      xCoord u * xCoord v + heightAboveXAxis u * heightAboveXAxis v := by
  simpa [xCoord, heightAboveXAxis] using inner_eq_coords u v

theorem inner_quarterTurn_left (sigma : ℝ) (u v : Point) :
    inner ℝ (quarterTurn sigma u) v = sigma * planarDet u v := by
  rw [inner_eq_planar_coords]
  simp [planarDet]
  ring

theorem planarDet_quarterTurn_quarterTurn
    (sigma : ℝ) (u v : Point) (hsigma : sigma ^ 2 = 1) :
    planarDet (quarterTurn sigma u) (quarterTurn sigma v) = planarDet u v := by
  simp [planarDet]
  calc
    -(sigma * heightAboveXAxis u * (sigma * xCoord v)) +
          sigma * xCoord u * (sigma * heightAboveXAxis v) =
        sigma ^ 2 * planarDet u v := by
      unfold planarDet
      ring
    _ = planarDet u v := by rw [hsigma, one_mul]

theorem planarDet_smul_left (a : ℝ) (u v : Point) :
    planarDet (a • u) v = a * planarDet u v := by
  simp [planarDet, xCoord, heightAboveXAxis]
  ring

theorem planarDet_smul_right (a : ℝ) (u v : Point) :
    planarDet u (a • v) = a * planarDet u v := by
  simp [planarDet, xCoord, heightAboveXAxis]
  ring

theorem planarDet_sub_left (u v w : Point) :
    planarDet (u - v) w = planarDet u w - planarDet v w := by
  simp [planarDet, xCoord, heightAboveXAxis]
  ring

theorem planarDet_sub_right (u v w : Point) :
    planarDet u (v - w) = planarDet u v - planarDet u w := by
  simp [planarDet, xCoord, heightAboveXAxis]
  ring

theorem planarDet_swap (u v : Point) :
    planarDet v u = -planarDet u v := by
  simp [planarDet]
  ring

@[simp] theorem planarDet_self (u : Point) : planarDet u u = 0 := by
  unfold planarDet
  ring

theorem force_balance_scalar_system_and_euler
    (sigma lambda₁ lambda₂ lambda₃ H₁ H₂ H₃ : ℝ)
    (d₁ d₂ d₃ n₁ n₂ n₃ : Point)
    (hsigma : sigma ^ 2 = 1)
    (hd₁ : d₁ = quarterTurn sigma (lambda₃ • n₃ - lambda₂ • n₂))
    (hd₂ : d₂ = quarterTurn sigma (lambda₁ • n₁ - lambda₃ • n₃))
    (hd₃ : d₃ = quarterTurn sigma (lambda₂ • n₂ - lambda₁ • n₁))
    (hcontact₁ : inner ℝ d₁ n₁ = H₁)
    (hcontact₂ : inner ℝ d₂ n₂ = H₂)
    (hcontact₃ : inner ℝ d₃ n₃ = H₃) :
    let s₁ := sigma * planarDet n₁ n₂
    let s₂ := sigma * planarDet n₂ n₃
    let s₃ := sigma * planarDet n₃ n₁
    SineSystem lambda₁ lambda₂ lambda₃ H₁ H₂ H₃ s₁ s₂ s₃ ∧
      2 * (sigma * planarDet d₁ d₂) =
        lambda₁ * H₁ + lambda₂ * H₂ + lambda₃ * H₃ := by
  dsimp
  have heq₁ :
      H₁ = lambda₂ * (sigma * planarDet n₁ n₂) +
        lambda₃ * (sigma * planarDet n₃ n₁) := by
    rw [← hcontact₁, hd₁, inner_quarterTurn_left, planarDet_sub_left,
      planarDet_smul_left, planarDet_smul_left, planarDet_swap n₂ n₁]
    ring
  have heq₂ :
      H₂ = lambda₃ * (sigma * planarDet n₂ n₃) +
        lambda₁ * (sigma * planarDet n₁ n₂) := by
    rw [← hcontact₂, hd₂, inner_quarterTurn_left, planarDet_sub_left,
      planarDet_smul_left, planarDet_smul_left, planarDet_swap n₃ n₂]
    ring
  have heq₃ :
      H₃ = lambda₁ * (sigma * planarDet n₃ n₁) +
        lambda₂ * (sigma * planarDet n₂ n₃) := by
    rw [← hcontact₃, hd₃, inner_quarterTurn_left, planarDet_sub_left,
      planarDet_smul_left, planarDet_smul_left, planarDet_swap n₁ n₃]
    ring
  refine ⟨⟨heq₁, heq₂, heq₃⟩, ?_⟩
  rw [hd₁, hd₂, planarDet_quarterTurn_quarterTurn sigma _ _ hsigma,
    heq₁, heq₂, heq₃]
  simp [planarDet, xCoord, heightAboveXAxis]
  ring

end CenterAreaLemma.Reciprocal
end

-- from CenterAreaLemma/Reciprocal/Stationarity.lean
noncomputable section
open Module
open scoped EuclideanGeometry
namespace CenterAreaLemma.Reciprocal
abbrev CenterPair := WithLp 2 (Point × Point)

def centerPair (B C : Point) : CenterPair :=
  WithLp.toLp 2 (B, C)

def centerEdge (B C : Point) : Fin 3 → Point
  | 0 => B
  | 1 => C - B
  | 2 => -C

def contactGenerator (n : Fin 3 → Point) : Fin 3 → CenterPair
  | 0 => centerPair (n 0) 0
  | 1 => centerPair (-n 1) (n 1)
  | 2 => centerPair 0 (-n 2)

def areaGradient (sigma : ℝ) (B C : Point) : CenterPair :=
  centerPair (-quarterTurn sigma C) (quarterTurn sigma B)

theorem inner_contactGenerator
    (n : Fin 3 → Point) (i : Fin 3) (v : CenterPair) :
    inner ℝ (contactGenerator n i) v =
      inner ℝ (centerEdge v.ofLp.1 v.ofLp.2 i) (n i) := by
  fin_cases i <;>
    simp [contactGenerator, centerPair, centerEdge, WithLp.prod_inner_apply,
      inner_sub_left, real_inner_comm] <;> abel

theorem inner_contactGenerator_dilation
    (n : Fin 3 → Point) (B C : Point) (i : Fin 3) :
    inner ℝ (contactGenerator n i) (centerPair B C) =
      inner ℝ (centerEdge B C i) (n i) :=
  inner_contactGenerator n i (centerPair B C)

theorem inner_areaGradient
    (sigma : ℝ) (B C : Point) (v : CenterPair) :
    inner ℝ (areaGradient sigma B C) v =
      sigma * (planarDet v.ofLp.1 C + planarDet B v.ofLp.2) := by
  rw [areaGradient, centerPair, WithLp.prod_inner_apply, inner_neg_left,
    inner_quarterTurn_left, inner_quarterTurn_left, planarDet_swap]
  ring

theorem quarterTurn_sub (sigma : ℝ) (u v : Point) :
    quarterTurn sigma (u - v) = quarterTurn sigma u - quarterTurn sigma v := by
  ext i
  fin_cases i <;> simp [quarterTurn, point, xCoord, heightAboveXAxis] <;> ring

theorem quarterTurn_smul (sigma a : ℝ) (v : Point) :
    quarterTurn sigma (a • v) = a • quarterTurn sigma v := by
  ext i
  fin_cases i <;> simp [quarterTurn, point, xCoord, heightAboveXAxis] <;> ring

theorem quarterTurn_neg (sigma : ℝ) (v : Point) :
    quarterTurn sigma (-v) = -quarterTurn sigma v := by
  simpa using quarterTurn_smul sigma (-1) v

theorem quarterTurn_quarterTurn
    (sigma : ℝ) (v : Point) (hsigma : sigma ^ 2 = 1) :
    quarterTurn sigma (quarterTurn sigma v) = -v := by
  have hsigma_mul : sigma * sigma = 1 := by
    simpa [pow_two] using hsigma
  ext i
  fin_cases i <;>
    simp [quarterTurn, point, xCoord, heightAboveXAxis] <;>
    rw [← mul_assoc, hsigma_mul, one_mul]

theorem exists_reciprocal_forces_of_firstOrder
    (sigma : ℝ) (B C : Point) (n : Fin 3 → Point) (H : Fin 3 → ℝ)
    (hsigma : sigma ^ 2 = 1)
    (hH : ∀ i, 0 < H i)
    (hcontact : ∀ i, inner ℝ (centerEdge B C i) (n i) = H i)
    (hfirst : ∀ v : CenterPair,
      (∀ i, 0 ≤ inner ℝ (contactGenerator n i) v) →
        0 ≤ inner ℝ (areaGradient sigma B C) v) :
    ∃ lambda : Fin 3 → ℝ,
      (∀ i, 0 ≤ lambda i) ∧
        B = quarterTurn sigma (lambda 2 • n 2 - lambda 1 • n 1) ∧
        C - B = quarterTurn sigma (lambda 0 • n 0 - lambda 2 • n 2) ∧
        -C = quarterTurn sigma (lambda 1 • n 1 - lambda 0 • n 0) := by
  have hstrict : ∀ i,
      0 < inner ℝ (contactGenerator n i) (centerPair B C) := by
    intro i
    rw [inner_contactGenerator_dilation, hcontact i]
    exact hH i
  obtain ⟨lambda, hlambda, hgradient⟩ :=
    exists_nonnegative_generator_coefficients
      (contactGenerator n) (areaGradient sigma B C) (centerPair B C)
      hstrict hfirst
  have hcomponent₀ :
      -quarterTurn sigma C = lambda 0 • n 0 - lambda 1 • n 1 := by
    have h := congrArg WithLp.fst hgradient
    simpa [areaGradient, centerPair, contactGenerator, Fin.sum_univ_succ, sub_eq_add_neg] using h
  have hcomponent₁ :
      quarterTurn sigma B = lambda 1 • n 1 - lambda 2 • n 2 := by
    have h := congrArg WithLp.snd hgradient
    simpa [areaGradient, centerPair, contactGenerator, Fin.sum_univ_succ, sub_eq_add_neg] using h
  refine ⟨lambda, hlambda, ?_, ?_, ?_⟩
  · rw [show lambda 2 • n 2 - lambda 1 • n 1 =
        -(lambda 1 • n 1 - lambda 2 • n 2) by module]
    rw [← hcomponent₁, quarterTurn_neg,
      quarterTurn_quarterTurn sigma B hsigma, neg_neg]
  · have hsum :
        quarterTurn sigma (C - B) = lambda 2 • n 2 - lambda 0 • n 0 := by
      rw [quarterTurn_sub,
        show quarterTurn sigma C = -(-quarterTurn sigma C) by simp,
        hcomponent₀, hcomponent₁]
      module
    rw [show lambda 0 • n 0 - lambda 2 • n 2 =
        -(lambda 2 • n 2 - lambda 0 • n 0) by module]
    rw [← hsum, quarterTurn_neg,
      quarterTurn_quarterTurn sigma (C - B) hsigma, neg_neg]
  · have hJC :
        quarterTurn sigma C = lambda 1 • n 1 - lambda 0 • n 0 := by
      rw [show quarterTurn sigma C = -(-quarterTurn sigma C) by simp,
        hcomponent₀]
      module
    rw [← hJC, quarterTurn_quarterTurn sigma C hsigma]

end CenterAreaLemma.Reciprocal
end

-- from CenterAreaLemma/Reciprocal/CompleteContact.lean
noncomputable section
open Module
open scoped EuclideanGeometry
namespace CenterAreaLemma.Reciprocal
def ActiveFirstOrder
    (sigma : ℝ) (B C : Point) (n : Fin 3 → Point) (H : Fin 3 → ℝ) : Prop :=
  ∀ v : CenterPair,
    (∀ i, inner ℝ (centerEdge B C i) (n i) = H i →
      0 ≤ inner ℝ (contactGenerator n i) v) →
    0 ≤ inner ℝ (areaGradient sigma B C) v

theorem eq_nonnegative_smul_of_halfspace
    (n g : Point) (hn : ‖n‖ = (1 : ℝ))
    (h : ∀ u : Point, 0 ≤ inner ℝ n u → 0 ≤ inner ℝ g u) :
    ∃ lambda : ℝ, 0 ≤ lambda ∧ g = lambda • n := by
  let lambda : ℝ := inner ℝ g n
  have hnn : inner ℝ n n = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hn]
    norm_num
  have hlambda : 0 ≤ lambda := by
    exact h n (by rw [hnn]; norm_num)
  let u : Point := g - lambda • n
  have hnu : inner ℝ n u = 0 := by
    dsimp [u, lambda]
    rw [inner_sub_right, inner_smul_right, real_inner_comm g n, hnn]
    ring
  have hgu_nonneg : 0 ≤ inner ℝ g u := h u (le_of_eq hnu.symm)
  have hgu_nonpos : inner ℝ g u ≤ 0 := by
    have hneg := h (-u) (by simp [hnu])
    simpa using hneg
  have hgu : inner ℝ g u = 0 := le_antisymm hgu_nonpos hgu_nonneg
  have huu : inner ℝ u u = 0 := by
    calc
      inner ℝ u u = inner ℝ (g - lambda • n) u := rfl
      _ = inner ℝ g u - inner ℝ (lambda • n) u := inner_sub_left _ _ _
      _ = 0 := by simp [hgu, real_inner_smul_left, hnu]
  have hu : u = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    exact huu
  refine ⟨lambda, hlambda, ?_⟩
  dsimp [u] at hu
  exact sub_eq_zero.mp hu

theorem eq_zero_of_unconstrained_firstOrder
    (g : Point) (h : ∀ u : Point, 0 ≤ inner ℝ g u) :
    g = 0 := by
  have hneg := h (-g)
  have hself : inner ℝ g g = 0 := by
    have hnonneg : 0 ≤ inner ℝ g g := real_inner_self_nonneg
    simpa using le_antisymm (by simpa using hneg) hnonneg
  exact inner_self_eq_zero.mp hself

theorem norm_quarterTurn
    (sigma : ℝ) (v : Point) (hsigma : sigma ^ 2 = 1) :
    ‖quarterTurn sigma v‖ = ‖v‖ := by
  have hsq : ‖quarterTurn sigma v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp [quarterTurn, point, xCoord, heightAboveXAxis, Fin.sum_univ_two]
    nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem contradiction_of_one_contact
    (D H lambda : ℝ) (g n r : Point)
    (hn : ‖n‖ = (1 : ℝ))
    (hlambda : 0 ≤ lambda)
    (hg : g = lambda • n)
    (hgr : inner ℝ g r = D)
    (hnr : inner ℝ n r = H)
    (hH : 1 ≤ H)
    (hg_norm : 1 ≤ ‖g‖)
    (hD : D < 1) : False := by
  have hnorm_lambda : ‖g‖ = lambda := by
    rw [hg, norm_smul, Real.norm_eq_abs, hn, mul_one, abs_of_nonneg hlambda]
  have hlambda_one : 1 ≤ lambda := by linarith
  have hDH : D = lambda * H := by
    rw [← hgr, hg, real_inner_smul_left, hnr]
  nlinarith [mul_nonneg hlambda (sub_nonneg.mpr hH)]

theorem complete_contact_of_activeFirstOrder
    (sigma D : ℝ) (B C : Point) (n : Fin 3 → Point) (H : Fin 3 → ℝ)
    (hsigma : sigma ^ 2 = 1)
    (hD_def : D = sigma * planarDet B C)
    (hD_pos : 0 < D)
    (hD_lt : D < 1)
    (hn : ∀ i, ‖n i‖ = (1 : ℝ))
    (hH : ∀ i, 1 ≤ H i)
    (hside : ∀ i, 1 ≤ ‖centerEdge B C i‖)
    (hfirst : ActiveFirstOrder sigma B C n H) :
    ∀ i, inner ℝ (centerEdge B C i) (n i) = H i := by
  have harea_vertex₀ (u : Point) :
      inner ℝ (areaGradient sigma B C) (centerPair (-u) (-u)) =
        inner ℝ (quarterTurn sigma (C - B)) u := by
    rw [inner_areaGradient, inner_quarterTurn_left]
    simp only [centerPair]
    congr 1
    unfold planarDet
    simp [xCoord, heightAboveXAxis]
    ring
  have harea_vertex₁ (u : Point) :
      inner ℝ (areaGradient sigma B C) (centerPair u 0) =
        inner ℝ (-quarterTurn sigma C) u := by
    rw [inner_areaGradient, inner_neg_left, inner_quarterTurn_left]
    simp only [centerPair]
    unfold planarDet
    simp [xCoord, heightAboveXAxis]
    ring
  have harea_vertex₂ (u : Point) :
      inner ℝ (areaGradient sigma B C) (centerPair 0 u) =
        inner ℝ (quarterTurn sigma B) u := by
    rw [inner_areaGradient, inner_quarterTurn_left]
    simp only [centerPair]
    unfold planarDet
    simp [xCoord, heightAboveXAxis]
  have hdet_vertex₀ :
      inner ℝ (quarterTurn sigma (C - B)) (-C) = D := by
    rw [inner_quarterTurn_left, hD_def]
    congr 1
    unfold planarDet
    simp [xCoord, heightAboveXAxis]
    ring
  have hdet_vertex₁ : inner ℝ (-quarterTurn sigma C) B = D := by
    rw [inner_neg_left, inner_quarterTurn_left, hD_def]
    unfold planarDet
    simp [xCoord, heightAboveXAxis]
    ring
  have hdet_vertex₂ :
      inner ℝ (quarterTurn sigma B) (C - B) = D := by
    rw [inner_quarterTurn_left, hD_def]
    congr 1
    unfold planarDet
    simp [xCoord, heightAboveXAxis]
    ring
  by_contra hnot
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  fin_cases i
  · by_cases hactive₂ : inner ℝ (centerEdge B C 2) (n 2) = H 2
    · have hhalf : ∀ u : Point, 0 ≤ inner ℝ (n 2) u →
          0 ≤ inner ℝ (quarterTurn sigma (C - B)) u := by
        intro u hu
        rw [← harea_vertex₀]
        apply hfirst
        intro j hj
        fin_cases j
        · exact False.elim (hi hj)
        · rw [inner_contactGenerator]
          simp [centerPair, centerEdge]
        · rw [inner_contactGenerator]
          simpa [centerPair, centerEdge, real_inner_comm] using hu
      obtain ⟨lambda, hlambda, hg⟩ :=
        eq_nonnegative_smul_of_halfspace (n 2)
          (quarterTurn sigma (C - B)) (hn 2) hhalf
      exact contradiction_of_one_contact D (H 2) lambda
        (quarterTurn sigma (C - B)) (n 2) (-C) (hn 2)
        hlambda hg hdet_vertex₀
        (by simpa [centerEdge, real_inner_comm] using hactive₂) (hH 2)
        (by rw [norm_quarterTurn sigma (C - B) hsigma]; exact hside 1) hD_lt
    · have hall : ∀ u : Point,
          0 ≤ inner ℝ (quarterTurn sigma (C - B)) u := by
        intro u
        rw [← harea_vertex₀]
        apply hfirst
        intro j hj
        fin_cases j
        · exact False.elim (hi hj)
        · rw [inner_contactGenerator]
          simp [centerPair, centerEdge]
        · exact False.elim (hactive₂ hj)
      have hzero := eq_zero_of_unconstrained_firstOrder _ hall
      have hnorm : ‖quarterTurn sigma (C - B)‖ = 0 := by rw [hzero, norm_zero]
      rw [norm_quarterTurn sigma (C - B) hsigma] at hnorm
      have hs : 1 ≤ ‖C - B‖ := by simpa [centerEdge] using hside 1
      linarith
  · by_cases hactive₀ : inner ℝ (centerEdge B C 0) (n 0) = H 0
    · have hhalf : ∀ u : Point, 0 ≤ inner ℝ (n 0) u →
          0 ≤ inner ℝ (-quarterTurn sigma C) u := by
        intro u hu
        rw [← harea_vertex₁]
        apply hfirst
        intro j hj
        fin_cases j
        · rw [inner_contactGenerator]
          simpa [centerPair, centerEdge, real_inner_comm] using hu
        · exact False.elim (hi hj)
        · rw [inner_contactGenerator]
          simp [centerPair, centerEdge]
      obtain ⟨lambda, hlambda, hg⟩ :=
        eq_nonnegative_smul_of_halfspace (n 0) (-quarterTurn sigma C)
          (hn 0) hhalf
      exact contradiction_of_one_contact D (H 0) lambda
        (-quarterTurn sigma C) (n 0) B (hn 0)
        hlambda hg hdet_vertex₁
        (by simpa [centerEdge, real_inner_comm] using hactive₀) (hH 0)
        (by rw [norm_neg, norm_quarterTurn sigma C hsigma];
            simpa [centerEdge] using hside 2) hD_lt
    · have hall : ∀ u : Point, 0 ≤ inner ℝ (-quarterTurn sigma C) u := by
        intro u
        rw [← harea_vertex₁]
        apply hfirst
        intro j hj
        fin_cases j
        · exact False.elim (hactive₀ hj)
        · exact False.elim (hi hj)
        · rw [inner_contactGenerator]
          simp [centerPair, centerEdge]
      have hzero := eq_zero_of_unconstrained_firstOrder _ hall
      have hnorm : ‖-quarterTurn sigma C‖ = 0 := by rw [hzero, norm_zero]
      rw [norm_neg, norm_quarterTurn sigma C hsigma] at hnorm
      have := hside 2
      simp [centerEdge] at this
      linarith
  · by_cases hactive₁ : inner ℝ (centerEdge B C 1) (n 1) = H 1
    · have hhalf : ∀ u : Point, 0 ≤ inner ℝ (n 1) u →
          0 ≤ inner ℝ (quarterTurn sigma B) u := by
        intro u hu
        rw [← harea_vertex₂]
        apply hfirst
        intro j hj
        fin_cases j
        · rw [inner_contactGenerator]
          simp [centerPair, centerEdge]
        · rw [inner_contactGenerator]
          simpa [centerPair, centerEdge, real_inner_comm] using hu
        · exact False.elim (hi hj)
      obtain ⟨lambda, hlambda, hg⟩ :=
        eq_nonnegative_smul_of_halfspace (n 1) (quarterTurn sigma B)
          (hn 1) hhalf
      exact contradiction_of_one_contact D (H 1) lambda
        (quarterTurn sigma B) (n 1) (C - B) (hn 1)
        hlambda hg hdet_vertex₂
        (by simpa [centerEdge, real_inner_comm] using hactive₁) (hH 1)
        (by rw [norm_quarterTurn sigma B hsigma];
            simpa [centerEdge] using hside 0) hD_lt
    · have hall : ∀ u : Point, 0 ≤ inner ℝ (quarterTurn sigma B) u := by
        intro u
        rw [← harea_vertex₂]
        apply hfirst
        intro j hj
        fin_cases j
        · rw [inner_contactGenerator]
          simp [centerPair, centerEdge]
        · exact False.elim (hactive₁ hj)
        · exact False.elim (hi hj)
      have hzero := eq_zero_of_unconstrained_firstOrder _ hall
      have hnorm : ‖quarterTurn sigma B‖ = 0 := by rw [hzero, norm_zero]
      rw [norm_quarterTurn sigma B hsigma] at hnorm
      have hs : 1 ≤ ‖B‖ := by simpa [centerEdge] using hside 0
      linarith

end CenterAreaLemma.Reciprocal
end

-- from CenterAreaLemma/Reciprocal/FirstVariation.lean
noncomputable section
open Set Module Filter
open scoped EuclideanGeometry Topology
namespace CenterAreaLemma.Reciprocal
private theorem inner_centerEdge_ray
    (B C : Point) (v : CenterPair) (n : Fin 3 → Point) (i : Fin 3) (t : ℝ) :
    inner ℝ
        (centerEdge (B + t • v.ofLp.1) (C + t • v.ofLp.2) i) (n i) =
      inner ℝ (centerEdge B C i) (n i) +
        t * inner ℝ (contactGenerator n i) v := by
  rw [inner_contactGenerator]
  fin_cases i <;>
    simp [centerEdge, inner_add_left, inner_sub_left, real_inner_smul_left] <;>
    ring

private theorem signedDoubleArea_ray
    (B C vB vC : Point) (t : ℝ) :
    signedDoubleArea origin (B + t • vB) (C + t • vC) =
      signedDoubleArea origin B C +
        t * inner ℝ (areaGradient 1 B C) (centerPair vB vC) +
          t ^ 2 * planarDet vB vC := by
  rw [inner_areaGradient]
  simp [signedDoubleArea, origin, planarDet, xCoord, heightAboveXAxis, centerPair]
  ring

theorem FixedBranchMinimum.activeFirstOrder
    {n₁ n₂ n₃ : Point} {H₁ H₂ H₃ D₀ : ℝ}
    (m : FixedBranchMinimum n₁ n₂ n₃ H₁ H₂ H₃ D₀) :
    ActiveFirstOrder 1 m.B m.C
      (fun | 0 => n₁ | 1 => n₂ | 2 => n₃)
      (fun | 0 => H₁ | 1 => H₂ | 2 => H₃) := by
  let n : Fin 3 → Point := fun | 0 => n₁ | 1 => n₂ | 2 => n₃
  let H : Fin 3 → ℝ := fun | 0 => H₁ | 1 => H₂ | 2 => H₃
  change ActiveFirstOrder 1 m.B m.C n H
  intro v hdirection
  let B' : ℝ → Point := fun t => m.B + t • v.ofLp.1
  let C' : ℝ → Point := fun t => m.C + t • v.ofLp.2
  have hbase : ∀ i, H i ≤ inner ℝ (centerEdge m.B m.C i) (n i) := by
    rcases m.constraints with ⟨h₁, h₂, h₃⟩
    intro i
    fin_cases i
    · simpa [H, n, centerEdge] using h₁
    · simpa [H, n, centerEdge] using h₂
    · simpa [H, n, centerEdge] using h₃
  have hconstraint_event (i : Fin 3) :
      ∀ᶠ t in 𝓝 0,
        0 < t → H i ≤ inner ℝ (centerEdge (B' t) (C' t) i) (n i) := by
    by_cases hactive : inner ℝ (centerEdge m.B m.C i) (n i) = H i
    · apply Filter.Eventually.of_forall
      intro t ht
      rw [show B' t = m.B + t • v.ofLp.1 by rfl,
        show C' t = m.C + t • v.ofLp.2 by rfl,
        inner_centerEdge_ray, hactive]
      have hmul := mul_nonneg ht.le (hdirection i hactive)
      linarith
    · have hstrict : H i < inner ℝ (centerEdge m.B m.C i) (n i) :=
        lt_of_le_of_ne (hbase i) (Ne.symm hactive)
      have hcontinuous : ContinuousAt
          (fun t : ℝ => inner ℝ (centerEdge (B' t) (C' t) i) (n i)) 0 := by
        have heq :
            (fun t : ℝ => inner ℝ (centerEdge (B' t) (C' t) i) (n i)) =
              fun t => inner ℝ (centerEdge m.B m.C i) (n i) +
                t * inner ℝ (contactGenerator n i) v := by
          funext t
          simpa [B', C'] using inner_centerEdge_ray m.B m.C v n i t
        rw [heq]
        fun_prop
      have hevent : ∀ᶠ t in 𝓝 0,
          H i < inner ℝ (centerEdge (B' t) (C' t) i) (n i) := by
        apply continuous_const.continuousAt.eventually_lt hcontinuous
        simpa [B', C'] using hstrict
      exact hevent.mono fun _ ht _ => ht.le
  have hconstraints : ∀ᶠ t in 𝓝 0,
      0 < t → FixedBranchConstraints n₁ n₂ n₃ H₁ H₂ H₃ (B' t) (C' t) := by
    filter_upwards [hconstraint_event 0, hconstraint_event 1, hconstraint_event 2]
      with t ht₀ ht₁ ht₂
    intro ht
    exact ⟨by simpa [H, n, centerEdge] using ht₀ ht,
      by simpa [H, n, centerEdge] using ht₁ ht,
      by simpa [H, n, centerEdge] using ht₂ ht⟩
  have hacute₁ : ∀ᶠ t in 𝓝 0,
      dist (B' t) (C' t) ^ 2 <
        dist origin (B' t) ^ 2 + dist origin (C' t) ^ 2 := by
    apply (show ContinuousAt (fun t : ℝ => dist (B' t) (C' t) ^ 2) 0 by
      dsimp [B', C']; fun_prop).eventually_lt
        (show ContinuousAt
          (fun t : ℝ => dist origin (B' t) ^ 2 + dist origin (C' t) ^ 2) 0 by
            dsimp [B', C']; fun_prop)
    simpa [B', C'] using m.acute.1
  have hacute₂ : ∀ᶠ t in 𝓝 0,
      dist origin (C' t) ^ 2 <
        dist origin (B' t) ^ 2 + dist (B' t) (C' t) ^ 2 := by
    apply (show ContinuousAt (fun t : ℝ => dist origin (C' t) ^ 2) 0 by
      dsimp [C']; fun_prop).eventually_lt
        (show ContinuousAt
          (fun t : ℝ => dist origin (B' t) ^ 2 + dist (B' t) (C' t) ^ 2) 0 by
            dsimp [B', C']; fun_prop)
    simpa [B', C'] using m.acute.2.1
  have hacute₃ : ∀ᶠ t in 𝓝 0,
      dist origin (B' t) ^ 2 <
        dist origin (C' t) ^ 2 + dist (B' t) (C' t) ^ 2 := by
    apply (show ContinuousAt (fun t : ℝ => dist origin (B' t) ^ 2) 0 by
      dsimp [B']; fun_prop).eventually_lt
        (show ContinuousAt
          (fun t : ℝ => dist origin (C' t) ^ 2 + dist (B' t) (C' t) ^ 2) 0 by
            dsimp [B', C']; fun_prop)
    simpa [B', C'] using m.acute.2.2
  have hacute : ∀ᶠ t in 𝓝 0, StrictlyAcuteTriangle origin (B' t) (C' t) := by
    filter_upwards [hacute₁, hacute₂, hacute₃] with t ht₁ ht₂ ht₃
    exact ⟨ht₁, ht₂, ht₃⟩
  have harea_continuous : ContinuousAt
      (fun t : ℝ => signedDoubleArea origin (B' t) (C' t)) 0 := by
    dsimp [B', C']
    simp only [signedDoubleArea, origin]
    fun_prop
  have harea_pos : ∀ᶠ t in 𝓝 0,
      0 < signedDoubleArea origin (B' t) (C' t) := by
    apply continuous_const.continuousAt.eventually_lt harea_continuous
    simpa [B', C'] using m.area_pos
  have harea_lt_one : ∀ᶠ t in 𝓝 0,
      signedDoubleArea origin (B' t) (C' t) < 1 := by
    apply harea_continuous.eventually_lt continuous_const.continuousAt
    simpa [B', C'] using m.area_lt_one
  by_contra hnot
  have hderivative_neg : inner ℝ (areaGradient 1 m.B m.C) v < 0 :=
    lt_of_not_ge hnot
  let d : ℝ := inner ℝ (areaGradient 1 m.B m.C) v
  let q : ℝ := planarDet v.ofLp.1 v.ofLp.2
  have hfactor : ∀ᶠ t in 𝓝 0, d + t * q < 0 := by
    apply (show ContinuousAt (fun t : ℝ => d + t * q) 0 by fun_prop).eventually_lt
      continuous_const.continuousAt
    simpa [d] using hderivative_neg
  have hall : ∀ᶠ t in 𝓝 0,
      (0 < t →
        FixedBranchConstraints n₁ n₂ n₃ H₁ H₂ H₃ (B' t) (C' t)) ∧
      StrictlyAcuteTriangle origin (B' t) (C' t) ∧
      0 < signedDoubleArea origin (B' t) (C' t) ∧
      signedDoubleArea origin (B' t) (C' t) < 1 ∧
      d + t * q < 0 := by
    filter_upwards [hconstraints, hacute, harea_pos, harea_lt_one, hfactor]
      with t htconstraints htacute htarea_pos htarea_lt htfactor
    exact ⟨htconstraints, htacute, htarea_pos, htarea_lt, htfactor⟩
  obtain ⟨t, ht, htconstraints, htacute, htarea_pos, htarea_lt, htfactor⟩ :=
    hall.exists_gt
  have hnonobtuse : NonObtuseTriangle origin (B' t) (C' t) :=
    ⟨htacute.1.le, htacute.2.1.le, htacute.2.2.le⟩
  have harea_expansion :
      signedDoubleArea origin (B' t) (C' t) =
        signedDoubleArea origin m.B m.C + t * d + t ^ 2 * q := by
    dsimp [B', C', d, q]
    simpa [centerPair] using
      signedDoubleArea_ray m.B m.C v.ofLp.1 v.ofLp.2 t
  have harea_decrease :
      signedDoubleArea origin (B' t) (C' t) <
        signedDoubleArea origin m.B m.C := by
    rw [harea_expansion]
    have hproduct : t * (d + t * q) < 0 := mul_neg_of_pos_of_neg ht htfactor
    nlinarith
  have hminimal := m.minimal (B' t) (C' t)
    ⟨htconstraints ht, hnonobtuse, htarea_pos, htarea_lt⟩
  linarith

theorem FixedBranchMinimum.completeContact
    {n₁ n₂ n₃ : Point} {H₁ H₂ H₃ D₀ : ℝ}
    (m : FixedBranchMinimum n₁ n₂ n₃ H₁ H₂ H₃ D₀)
    (hn₁ : ‖n₁‖ = (1 : ℝ))
    (hn₂ : ‖n₂‖ = (1 : ℝ))
    (hn₃ : ‖n₃‖ = (1 : ℝ))
    (hH₁ : 1 ≤ H₁) (hH₂ : 1 ≤ H₂) (hH₃ : 1 ≤ H₃) :
    inner ℝ m.B n₁ = H₁ ∧
      inner ℝ (m.C - m.B) n₂ = H₂ ∧
        inner ℝ (-m.C) n₃ = H₃ := by
  let n : Fin 3 → Point := fun | 0 => n₁ | 1 => n₂ | 2 => n₃
  let H : Fin 3 → ℝ := fun | 0 => H₁ | 1 => H₂ | 2 => H₃
  let D : ℝ := signedDoubleArea origin m.B m.C
  have hD_def : D = 1 * planarDet m.B m.C := by
    dsimp [D, signedDoubleArea, origin, planarDet, xCoord, heightAboveXAxis]
    ring
  have hn : ∀ i, ‖n i‖ = (1 : ℝ) := by
    intro i
    fin_cases i
    · exact hn₁
    · exact hn₂
    · exact hn₃
  have hH : ∀ i, 1 ≤ H i := by
    intro i
    fin_cases i
    · exact hH₁
    · exact hH₂
    · exact hH₃
  have hside : ∀ i, 1 ≤ ‖centerEdge m.B m.C i‖ := by
    rcases m.side_ge_one with ⟨hB, hBC, hC⟩
    intro i
    fin_cases i
    · simpa [centerEdge, origin, dist_eq_norm] using hB
    · simpa [centerEdge, dist_eq_norm, norm_sub_rev] using hBC
    · simpa [centerEdge, origin, dist_eq_norm] using hC
  have hcontact := complete_contact_of_activeFirstOrder
    1 D m.B m.C n H (by norm_num) hD_def m.area_pos m.area_lt_one
      hn hH hside m.activeFirstOrder
  exact ⟨by simpa [n, H, centerEdge] using hcontact 0,
    by simpa [n, H, centerEdge] using hcontact 1,
    by simpa [n, H, centerEdge] using hcontact 2⟩

end CenterAreaLemma.Reciprocal
end

-- from CenterAreaLemma/Reciprocal/Cyclic.lean
noncomputable section
namespace CenterAreaLemma.Reciprocal
def cyclicFactor (q : ℝ) : ℝ :=
  (1 + q) * max 1 q / (1 + q ^ 2)

def halfAngleSine (q : ℝ) : ℝ :=
  2 * q / (1 + q ^ 2)

private lemma cyclicFactor_mul_of_cot_relation
    {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v)
    (hrel : u * v + v * w + w * u = 1) :
    cyclicFactor u * (u + w) = (1 + u) * max 1 u / (u + v) := by
  have huv : 0 < u + v := by positivity
  have hsq : 0 < 1 + u ^ 2 := by positivity
  have hid : (u + w) * (u + v) = 1 + u ^ 2 := by
    nlinarith [hrel]
  rw [cyclicFactor]
  field_simp [ne_of_gt huv, ne_of_gt hsq]
  nlinarith

private lemma halfAngleSine_mul_of_cot_relation
    {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v)
    (hrel : u * v + v * w + w * u = 1) :
    halfAngleSine u * (u + w) = 2 * u / (u + v) := by
  have huv : 0 < u + v := by positivity
  have hsq : 0 < 1 + u ^ 2 := by positivity
  have hid : (u + w) * (u + v) = 1 + u ^ 2 := by
    nlinarith [hrel]
  rw [halfAngleSine]
  field_simp [ne_of_gt huv, ne_of_gt hsq]
  nlinarith

private lemma halfAngleSine_pair_sum
    {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v)
    (hrel : u * v + v * w + w * u = 1) :
    halfAngleSine u * (u + w) + halfAngleSine v * (v + w) = 2 := by
  have hu_term := halfAngleSine_mul_of_cot_relation hu hv hrel
  have hv_term := halfAngleSine_mul_of_cot_relation
    (u := v) (v := u) (w := w) hv hu (by nlinarith [hrel])
  rw [hu_term, hv_term]
  have huv : 0 < u + v := by positivity
  field_simp [ne_of_gt huv]
  ring

private lemma engel_three
    {a b c x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (a + b + c) ^ 2 / (a * x + b * y + c * z) ≤
      a / x + b / y + c / z := by
  let f : Fin 3 → ℝ := ![a, b, c]
  let g : Fin 3 → ℝ := ![a * x, b * y, c * z]
  have hg : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 < g i := by
    intro i _
    fin_cases i <;> simp [g] <;> positivity
  have h := Finset.sq_sum_div_le_sum_sq_div
    (R := ℝ) (Finset.univ : Finset (Fin 3)) f hg
  have ha_cancel : a ^ 2 / (a * x) = a / x := by
    field_simp [ne_of_gt ha, ne_of_gt hx]
  have hb_cancel : b ^ 2 / (b * y) = b / y := by
    field_simp [ne_of_gt hb, ne_of_gt hy]
  have hc_cancel : c ^ 2 / (c * z) = c / z := by
    field_simp [ne_of_gt hc, ne_of_gt hz]
  simpa [f, g, Fin.sum_univ_three, ha_cancel, hb_cancel, hc_cancel] using h

private lemma cyclic_small_boundary_first
    {u v w : ℝ}
    (hv : 0 < v) (hw : 0 < w)
    (hrel : u * v + v * w + w * u = 1)
    (hu_one : u = 1) :
    4 ≤ (1 + u) / (u + v) + (1 + v) / (v + w) + (1 + w) / (w + u) := by
  subst u
  have h1v : 0 < 1 + v := by positivity
  have hvw : 0 < v + w := by positivity
  have hw1 : 0 < w + 1 := by positivity
  have hrest : 1 - v - w = v * w := by
    nlinarith [hrel]
  have hpoly :
      3 * ((1 + v) * (v + w)) ≤ 2 * (v + w) + (1 + v) ^ 2 := by
    have hid :
        2 * (v + w) + (1 + v) ^ 2 - 3 * ((1 + v) * (v + w)) =
          2 * v * (1 - v - w) := by
      nlinarith [hrel]
    have hnonneg : 0 ≤ 2 * v * (1 - v - w) := by
      rw [hrest]
      positivity
    nlinarith [hid]
  have htwo : 3 ≤ 2 / (1 + v) + (1 + v) / (v + w) := by
    rw [← div_le_div_iff_of_pos_right (mul_pos h1v hvw)]
    field_simp [ne_of_gt h1v, ne_of_gt hvw]
    nlinarith
  have hlast : (1 + w) / (w + 1) = 1 := by
    field_simp [ne_of_gt hw1]
    ring
  rw [hlast]
  nlinarith

private lemma cyclic_small_rational_sum_ge_four
    {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hu_le : u ≤ 1) (hv_le : v ≤ 1) (hw_le : w ≤ 1)
    (hrel : u * v + v * w + w * u = 1) :
    4 ≤ (1 + u) / (u + v) + (1 + v) / (v + w) + (1 + w) / (w + u) := by
  by_cases hu_one : u = 1
  · exact cyclic_small_boundary_first hv hw hrel hu_one
  by_cases hv_one : v = 1
  · have h := cyclic_small_boundary_first hw hu
      (u := v) (v := w) (w := u) (by nlinarith [hrel]) hv_one
    simpa [add_comm, add_left_comm, add_assoc] using h
  by_cases hw_one : w = 1
  · have h := cyclic_small_boundary_first hu hv
      (u := w) (v := u) (w := v) (by nlinarith [hrel]) hw_one
    simpa [add_comm, add_left_comm, add_assoc] using h
  let U : ℝ := 1 - u
  let V : ℝ := 1 - v
  let W : ℝ := 1 - w
  let T : ℝ := U + V + W
  have hU : 0 < U := by
    dsimp [U]
    exact sub_pos.mpr (lt_of_le_of_ne hu_le hu_one)
  have hV : 0 < V := by
    dsimp [V]
    exact sub_pos.mpr (lt_of_le_of_ne hv_le hv_one)
  have hW : 0 < W := by
    dsimp [W]
    exact sub_pos.mpr (lt_of_le_of_ne hw_le hw_one)
  have huv : 0 < u + v := by positivity
  have hvw : 0 < v + w := by positivity
  have hwu : 0 < w + u := by positivity
  have hweighted_pos :
      0 < V * (u + v) + W * (v + w) + U * (w + u) := by
    positivity
  have hUV : U * V + V * W + W * U = 2 * (T - 1) := by
    dsimp [U, V, W, T]
    nlinarith [hrel]
  have hweighted :
      V * (u + v) + W * (v + w) + U * (w + u) = 4 * T - T ^ 2 - 2 := by
    dsimp [U, V, W, T] at hUV ⊢
    nlinarith [hUV]
  have hweighted_le :
      V * (u + v) + W * (v + w) + U * (w + u) ≤ T ^ 2 := by
    rw [hweighted]
    nlinarith [sq_nonneg (T - 1)]
  have hratio :
      1 ≤ T ^ 2 / (V * (u + v) + W * (v + w) + U * (w + u)) := by
    rw [le_div_iff₀ hweighted_pos]
    simpa using hweighted_le
  have hengel :
      T ^ 2 / (V * (u + v) + W * (v + w) + U * (w + u)) ≤
        V / (u + v) + W / (v + w) + U / (w + u) := by
    have h := engel_three hV hW hU huv hvw hwu
    dsimp [T]
    convert h using 1
    all_goals ring
  have hexcess : 1 ≤ V / (u + v) + W / (v + w) + U / (w + u) :=
    le_trans hratio hengel
  have hfirst : (1 + u) / (u + v) = 1 + V / (u + v) := by
    dsimp [V]
    field_simp [ne_of_gt huv]
    ring
  have hsecond : (1 + v) / (v + w) = 1 + W / (v + w) := by
    dsimp [W]
    field_simp [ne_of_gt hvw]
    ring
  have hthird : (1 + w) / (w + u) = 1 + U / (w + u) := by
    dsimp [U]
    field_simp [ne_of_gt hwu]
    ring
  rw [hfirst, hsecond, hthird]
  linarith

private lemma other_lt_one_of_cot_relation_of_gt_one
    {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hu_large : 1 < u)
    (hrel : u * v + v * w + w * u = 1) :
    v < 1 := by
  by_contra hnot
  have hv_ge : 1 ≤ v := le_of_not_gt hnot
  have huv_ge : u ≤ u * v := by
    simpa using mul_le_mul_of_nonneg_left hv_ge (le_of_lt hu)
  have huv_gt : 1 < u * v := lt_of_lt_of_le hu_large huv_ge
  nlinarith [mul_pos hv hw, mul_pos hw hu]

private lemma cyclic_large_rational_sum_ge_four
    {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hu_large : 1 < u)
    (hrel : u * v + v * w + w * u = 1) :
    4 ≤ u * (1 + u) / (u + v) + (1 + v) / (v + w) + (1 + w) / (w + u) := by
  have hv_small : v < 1 :=
    other_lt_one_of_cot_relation_of_gt_one hu hv hw hu_large hrel
  have hw_small : w < 1 :=
    other_lt_one_of_cot_relation_of_gt_one hu hw hv hu_large (by nlinarith [hrel])
  have huv : 0 < u + v := by positivity
  have hvw : 0 < v + w := by positivity
  have hwu : 0 < w + u := by positivity
  have h1v : 0 < 1 + v := by positivity
  have hu_gap : 0 < u - 1 := sub_pos.mpr hu_large
  have hv_gap : 0 < 1 - v := sub_pos.mpr hv_small
  have hu_term :
      u + (1 - v) / (1 + v) ≤ u * (1 + u) / (u + v) := by
    have hdiff :
        u * (1 + u) / (u + v) - (u + (1 - v) / (1 + v)) =
          (1 - v) * v * (u - 1) / ((u + v) * (1 + v)) := by
      field_simp [ne_of_gt huv, ne_of_gt h1v]
      ring
    rw [← sub_nonneg, hdiff]
    positivity
  have hw_term : 1 / u ≤ (1 + w) / (w + u) := by
    have hdiff :
        (1 + w) / (w + u) - 1 / u =
          w * (u - 1) / (u * (w + u)) := by
      field_simp [ne_of_gt hu, ne_of_gt hwu]
      ring
    rw [← sub_nonneg, hdiff]
    positivity
  have hvw_cross : (v + w) * (1 + v) < 1 + v ^ 2 := by
    have hpositive : 0 < (u - 1) * (v + w) := by positivity
    nlinarith [hrel]
  have hv_reciprocal :
      (1 + v) ^ 2 / (1 + v ^ 2) ≤ (1 + v) / (v + w) := by
    have hsq : 0 < 1 + v ^ 2 := by positivity
    rw [div_le_div_iff₀ hsq hvw]
    calc
      (1 + v) ^ 2 * (v + w) = (1 + v) * ((v + w) * (1 + v)) := by ring
      _ ≤ (1 + v) * (1 + v ^ 2) :=
        mul_le_mul_of_nonneg_left (le_of_lt hvw_cross) (le_of_lt h1v)
  have hv_base :
      2 ≤ (1 + v) ^ 2 / (1 + v ^ 2) + (1 - v) / (1 + v) := by
    have hsq : 0 < 1 + v ^ 2 := by positivity
    have hdiff :
        (1 + v) ^ 2 / (1 + v ^ 2) + (1 - v) / (1 + v) - 2 =
          2 * v ^ 2 * (1 - v) / ((1 + v ^ 2) * (1 + v)) := by
      field_simp [ne_of_gt hsq, ne_of_gt h1v]
      ring
    rw [← sub_nonneg, hdiff]
    positivity
  have hv_terms :
      2 ≤ (1 + v) / (v + w) + (1 - v) / (1 + v) := by
    linarith
  have hu_reciprocal : 2 ≤ u + 1 / u := by
    have hdiff : u + 1 / u - 2 = (u - 1) ^ 2 / u := by
      field_simp [ne_of_gt hu]
      ring
    rw [← sub_nonneg, hdiff]
    positivity
  linarith

theorem cyclic_factor_sum_ge_four
    {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hrel : u * v + v * w + w * u = 1) :
    4 ≤ cyclicFactor u * (u + w) + cyclicFactor v * (u + v) +
      cyclicFactor w * (v + w) := by
  have hu_term := cyclicFactor_mul_of_cot_relation hu hv hrel
  have hv_term :
      cyclicFactor v * (u + v) = (1 + v) * max 1 v / (v + w) := by
    simpa only [add_comm] using cyclicFactor_mul_of_cot_relation
      (u := v) (v := w) (w := u) hv hw (by nlinarith [hrel])
  have hw_term :
      cyclicFactor w * (v + w) = (1 + w) * max 1 w / (w + u) := by
    simpa only [add_comm] using cyclicFactor_mul_of_cot_relation
      (u := w) (v := u) (w := v) hw hu (by nlinarith [hrel])
  rw [hu_term, hv_term, hw_term]
  by_cases hu_large : 1 < u
  · have hv_small : v < 1 :=
      other_lt_one_of_cot_relation_of_gt_one hu hv hw hu_large hrel
    have hw_small : w < 1 :=
      other_lt_one_of_cot_relation_of_gt_one hu hw hv hu_large (by nlinarith [hrel])
    have hlarge := cyclic_large_rational_sum_ge_four hu hv hw hu_large hrel
    simpa [max_eq_right (le_of_lt hu_large), max_eq_left (le_of_lt hv_small),
      max_eq_left (le_of_lt hw_small), mul_comm] using hlarge
  · have hu_small : u ≤ 1 := le_of_not_gt hu_large
    by_cases hv_large : 1 < v
    · have hw_small : w < 1 :=
        other_lt_one_of_cot_relation_of_gt_one hv hw hu hv_large (by nlinarith [hrel])
      have hlarge := cyclic_large_rational_sum_ge_four hv hw hu hv_large (by nlinarith [hrel])
      simpa [max_eq_left hu_small, max_eq_right (le_of_lt hv_large),
        max_eq_left (le_of_lt hw_small), mul_comm, add_comm, add_left_comm, add_assoc] using hlarge
    · have hv_small : v ≤ 1 := le_of_not_gt hv_large
      by_cases hw_large : 1 < w
      · have hlarge := cyclic_large_rational_sum_ge_four hw hu hv hw_large (by nlinarith [hrel])
        simpa [max_eq_left hu_small, max_eq_left hv_small,
          max_eq_right (le_of_lt hw_large), mul_comm, add_comm, add_left_comm, add_assoc] using hlarge
      · have hw_small : w ≤ 1 := le_of_not_gt hw_large
        simpa [max_eq_left hu_small, max_eq_left hv_small, max_eq_left hw_small] using
          cyclic_small_rational_sum_ge_four hu hv hw hu_small hv_small hw_small hrel

theorem cyclic_lambda_sum_ge_two
    {u v w l1 l2 l3 : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hrel : u * v + v * w + w * u = 1)
    (hsum :
      2 * (l1 + l2 + l3) =
        cyclicFactor u * (u + w) + cyclicFactor v * (u + v) +
          cyclicFactor w * (v + w)) :
    2 ≤ l1 + l2 + l3 := by
  have hfour := cyclic_factor_sum_ge_four hu hv hw hrel
  nlinarith

theorem cyclic_sum_identity_of_sine_system
    {u v w H1 H2 H3 l1 l2 l3 : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hrel : u * v + v * w + w * u = 1)
    (hH1 : H1 = l2 * halfAngleSine u + l3 * halfAngleSine w)
    (hH2 : H2 = l3 * halfAngleSine v + l1 * halfAngleSine u)
    (hH3 : H3 = l1 * halfAngleSine w + l2 * halfAngleSine v) :
    2 * (l1 + l2 + l3) =
      H1 * (u + w) + H2 * (u + v) + H3 * (v + w) := by
  have hl1 := halfAngleSine_pair_sum
    (u := u) (v := w) (w := v) hu hw (by nlinarith [hrel])
  have hl2 := halfAngleSine_pair_sum
    (u := u) (v := v) (w := w) hu hv hrel
  have hl3 := halfAngleSine_pair_sum
    (u := w) (v := v) (w := u) hw hv (by nlinarith [hrel])
  rw [hH1, hH2, hH3]
  calc
    2 * (l1 + l2 + l3) =
        l1 * (halfAngleSine u * (u + v) + halfAngleSine w * (w + v)) +
        l2 * (halfAngleSine u * (u + w) + halfAngleSine v * (v + w)) +
        l3 * (halfAngleSine w * (w + u) + halfAngleSine v * (v + u)) := by
          rw [hl1, hl2, hl3]
          ring
    _ = (l2 * halfAngleSine u + l3 * halfAngleSine w) * (u + w) +
        (l3 * halfAngleSine v + l1 * halfAngleSine u) * (u + v) +
        (l1 * halfAngleSine w + l2 * halfAngleSine v) * (v + w) := by
          ring

theorem cyclic_lambda_sum_ge_two_of_sine_system
    {u v w l1 l2 l3 : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hrel : u * v + v * w + w * u = 1)
    (hH1 : cyclicFactor u = l2 * halfAngleSine u + l3 * halfAngleSine w)
    (hH2 : cyclicFactor v = l3 * halfAngleSine v + l1 * halfAngleSine u)
    (hH3 : cyclicFactor w = l1 * halfAngleSine w + l2 * halfAngleSine v) :
    2 ≤ l1 + l2 + l3 := by
  apply cyclic_lambda_sum_ge_two hu hv hw hrel
  exact cyclic_sum_identity_of_sine_system hu hv hw hrel hH1 hH2 hH3

end CenterAreaLemma.Reciprocal
end

-- from CenterAreaLemma/Reciprocal/CyclicGeometry.lean
noncomputable section
open Module
open scoped EuclideanGeometry
namespace CenterAreaLemma.Reciprocal
def cyclicHalfAngleCot (sigma : ℝ) (n m : Point) : ℝ :=
  (1 + inner ℝ n m) / (sigma * planarDet n m)

private theorem cyclic_inner_sq_add_planarDet_sq (u v : Point) :
    inner ℝ u v ^ 2 + planarDet u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have hu : ‖u‖ ^ 2 = xCoord u ^ 2 + heightAboveXAxis u ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [xCoord, heightAboveXAxis, Fin.sum_univ_two]
  have hv : ‖v‖ ^ 2 = xCoord v ^ 2 + heightAboveXAxis v ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [xCoord, heightAboveXAxis, Fin.sum_univ_two]
  rw [inner_eq_planar_coords, hu, hv]
  unfold planarDet
  ring

private theorem dot_sq_add_oriented_sine_sq
    {n m : Point} {sigma : ℝ}
    (hn : ‖n‖ = (1 : ℝ)) (hm : ‖m‖ = (1 : ℝ))
    (hsigma : sigma ^ 2 = 1) :
    inner ℝ n m ^ 2 + (sigma * planarDet n m) ^ 2 = 1 := by
  have h := cyclic_inner_sq_add_planarDet_sq n m
  rw [hn, hm] at h
  norm_num at h
  rw [mul_pow, hsigma, one_mul]
  exact h

private theorem inner_comp_of_unit_middle
    (n₁ n₂ n₃ : Point) (hn₂ : ‖n₂‖ = (1 : ℝ)) :
    inner ℝ n₁ n₃ =
      inner ℝ n₁ n₂ * inner ℝ n₂ n₃ -
        planarDet n₁ n₂ * planarDet n₂ n₃ := by
  have hn₂_coord :
      xCoord n₂ ^ 2 + heightAboveXAxis n₂ ^ 2 = 1 := by
    have hnorm : ‖n₂‖ ^ 2 = xCoord n₂ ^ 2 + heightAboveXAxis n₂ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [xCoord, heightAboveXAxis, Fin.sum_univ_two]
    rw [hn₂] at hnorm
    norm_num at hnorm ⊢
    exact hnorm.symm
  rw [inner_eq_planar_coords, inner_eq_planar_coords, inner_eq_planar_coords]
  unfold planarDet
  symm
  calc
    (xCoord n₁ * xCoord n₂ +
          heightAboveXAxis n₁ * heightAboveXAxis n₂) *
          (xCoord n₂ * xCoord n₃ +
            heightAboveXAxis n₂ * heightAboveXAxis n₃) -
          (xCoord n₁ * heightAboveXAxis n₂ -
            heightAboveXAxis n₁ * xCoord n₂) *
          (xCoord n₂ * heightAboveXAxis n₃ -
            heightAboveXAxis n₂ * xCoord n₃) =
        (xCoord n₂ ^ 2 + heightAboveXAxis n₂ ^ 2) *
          (xCoord n₁ * xCoord n₃ +
            heightAboveXAxis n₁ * heightAboveXAxis n₃) := by ring
    _ = xCoord n₁ * xCoord n₃ +
          heightAboveXAxis n₁ * heightAboveXAxis n₃ := by rw [hn₂_coord, one_mul]

private theorem planarDet_comp_of_unit_middle
    (n₁ n₂ n₃ : Point) (hn₂ : ‖n₂‖ = (1 : ℝ)) :
    planarDet n₁ n₃ =
      planarDet n₁ n₂ * inner ℝ n₂ n₃ +
        inner ℝ n₁ n₂ * planarDet n₂ n₃ := by
  have hn₂_coord :
      xCoord n₂ ^ 2 + heightAboveXAxis n₂ ^ 2 = 1 := by
    have hnorm : ‖n₂‖ ^ 2 = xCoord n₂ ^ 2 + heightAboveXAxis n₂ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [xCoord, heightAboveXAxis, Fin.sum_univ_two]
    rw [hn₂] at hnorm
    norm_num at hnorm ⊢
    exact hnorm.symm
  rw [inner_eq_planar_coords, inner_eq_planar_coords]
  unfold planarDet
  symm
  calc
    (xCoord n₁ * heightAboveXAxis n₂ -
          heightAboveXAxis n₁ * xCoord n₂) *
          (xCoord n₂ * xCoord n₃ +
            heightAboveXAxis n₂ * heightAboveXAxis n₃) +
        (xCoord n₁ * xCoord n₂ +
          heightAboveXAxis n₁ * heightAboveXAxis n₂) *
          (xCoord n₂ * heightAboveXAxis n₃ -
            heightAboveXAxis n₂ * xCoord n₃) =
        (xCoord n₂ ^ 2 + heightAboveXAxis n₂ ^ 2) *
          (xCoord n₁ * heightAboveXAxis n₃ -
            heightAboveXAxis n₁ * xCoord n₃) := by ring
    _ = xCoord n₁ * heightAboveXAxis n₃ -
          heightAboveXAxis n₁ * xCoord n₃ := by rw [hn₂_coord, one_mul]

private theorem positive_cot_half_data
    {c s q : ℝ} (hs : 0 < s) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hq_def : q = (1 + c) / s) :
    0 < q ∧
      s = halfAngleSine q ∧
      c = (q ^ 2 - 1) / (1 + q ^ 2) ∧
      (1 + |c| + s) / 2 = cyclicFactor q := by
  have hs_sq_pos : 0 < s ^ 2 := sq_pos_of_pos hs
  have hc_sq_lt : c ^ 2 < (1 : ℝ) ^ 2 := by nlinarith [hcircle]
  have hc_bounds : -1 < c ∧ c < 1 :=
    abs_lt_of_sq_lt_sq' hc_sq_lt (by norm_num)
  have hnum : 0 < 1 + c := by linarith
  have hq : 0 < q := by rw [hq_def]; exact div_pos hnum hs
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have hqden : 0 < 1 + q ^ 2 := by positivity
  have hsin : s = halfAngleSine q := by
    rw [hq_def]
    dsimp [halfAngleSine]
    field_simp [hs_ne]
    nlinarith [hcircle]
  have hcos : c = (q ^ 2 - 1) / (1 + q ^ 2) := by
    rw [hq_def]
    field_simp [hs_ne]
    nlinarith [hcircle]
  refine ⟨hq, hsin, hcos, ?_⟩
  by_cases hq_small : q ≤ 1
  · have hq_sq : q ^ 2 ≤ 1 := by nlinarith
    have hc_nonpos : c ≤ 0 := by
      rw [hcos]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hqden)
    rw [abs_of_nonpos hc_nonpos, cyclicFactor, max_eq_left hq_small, mul_one, hsin, hcos]
    unfold halfAngleSine
    field_simp [ne_of_gt hqden]
    ring
  · have hq_large : 1 ≤ q := le_of_not_ge hq_small
    have hq_sq : 1 ≤ q ^ 2 := by nlinarith
    have hc_nonneg : 0 ≤ c := by
      rw [hcos]
      exact div_nonneg (by linarith) (le_of_lt hqden)
    rw [abs_of_nonneg hc_nonneg, cyclicFactor, max_eq_right hq_large, hsin, hcos]
    unfold halfAngleSine
    field_simp [ne_of_gt hqden]
    ring

private theorem oriented_det_cycle_relation
    (sigma : ℝ) (n₁ n₂ n₃ : Point) (hn₂ : ‖n₂‖ = (1 : ℝ)) :
    sigma * planarDet n₃ n₁ +
        (sigma * planarDet n₁ n₂) * inner ℝ n₂ n₃ +
        (sigma * planarDet n₂ n₃) * inner ℝ n₁ n₂ = 0 := by
  have hcomp := planarDet_comp_of_unit_middle n₁ n₂ n₃ hn₂
  rw [planarDet_swap n₁ n₃, hcomp]
  ring

theorem cyclicHalfAngleCot_data
    {sigma : ℝ} {n m : Point}
    (hn : ‖n‖ = (1 : ℝ)) (hm : ‖m‖ = (1 : ℝ))
    (hsigma : sigma ^ 2 = 1)
    (hs : 0 < sigma * planarDet n m) :
    0 < cyclicHalfAngleCot sigma n m ∧
      sigma * planarDet n m = halfAngleSine (cyclicHalfAngleCot sigma n m) ∧
      inner ℝ n m =
        (cyclicHalfAngleCot sigma n m ^ 2 - 1) /
          (1 + cyclicHalfAngleCot sigma n m ^ 2) ∧
      (1 + |inner ℝ n m| + sigma * planarDet n m) / 2 =
        cyclicFactor (cyclicHalfAngleCot sigma n m) := by
  have hcircle := dot_sq_add_oriented_sine_sq hn hm hsigma
  exact positive_cot_half_data hs hcircle rfl

theorem cyclicHalfAngleCot_pos
    {sigma : ℝ} {n m : Point}
    (hn : ‖n‖ = (1 : ℝ)) (hm : ‖m‖ = (1 : ℝ))
    (hsigma : sigma ^ 2 = 1)
    (hs : 0 < sigma * planarDet n m) :
    0 < cyclicHalfAngleCot sigma n m :=
  (cyclicHalfAngleCot_data hn hm hsigma hs).1

theorem orientedSine_eq_halfAngleSine_cyclicHalfAngleCot
    {sigma : ℝ} {n m : Point}
    (hn : ‖n‖ = (1 : ℝ)) (hm : ‖m‖ = (1 : ℝ))
    (hsigma : sigma ^ 2 = 1)
    (hs : 0 < sigma * planarDet n m) :
    sigma * planarDet n m = halfAngleSine (cyclicHalfAngleCot sigma n m) :=
  (cyclicHalfAngleCot_data hn hm hsigma hs).2.1

theorem cyclicThreshold_eq_cyclicFactor
    {sigma : ℝ} {n m : Point}
    (hn : ‖n‖ = (1 : ℝ)) (hm : ‖m‖ = (1 : ℝ))
    (hsigma : sigma ^ 2 = 1)
    (hs : 0 < sigma * planarDet n m) :
    (1 + |inner ℝ n m| + sigma * planarDet n m) / 2 =
      cyclicFactor (cyclicHalfAngleCot sigma n m) :=
  (cyclicHalfAngleCot_data hn hm hsigma hs).2.2.2

theorem cyclicHalfAngleCot_relation
    {sigma : ℝ} {n₁ n₂ n₃ : Point}
    (hn₁ : ‖n₁‖ = (1 : ℝ))
    (hn₂ : ‖n₂‖ = (1 : ℝ))
    (hn₃ : ‖n₃‖ = (1 : ℝ))
    (hsigma : sigma ^ 2 = 1)
    (hs₁ : 0 < sigma * planarDet n₁ n₂)
    (hs₂ : 0 < sigma * planarDet n₂ n₃)
    (hs₃ : 0 < sigma * planarDet n₃ n₁) :
    cyclicHalfAngleCot sigma n₁ n₂ * cyclicHalfAngleCot sigma n₂ n₃ +
      cyclicHalfAngleCot sigma n₂ n₃ * cyclicHalfAngleCot sigma n₃ n₁ +
      cyclicHalfAngleCot sigma n₃ n₁ * cyclicHalfAngleCot sigma n₁ n₂ = 1 := by
  let x : ℝ := inner ℝ n₁ n₂
  let y : ℝ := inner ℝ n₂ n₃
  let z : ℝ := inner ℝ n₃ n₁
  let a : ℝ := sigma * planarDet n₁ n₂
  let b : ℝ := sigma * planarDet n₂ n₃
  let c : ℝ := sigma * planarDet n₃ n₁
  have ha : 0 < a := hs₁
  have hb : 0 < b := hs₂
  have hc : 0 < c := hs₃
  have hab : a * b = planarDet n₁ n₂ * planarDet n₂ n₃ := by
    dsimp [a, b]
    calc
      (sigma * planarDet n₁ n₂) * (sigma * planarDet n₂ n₃) =
          sigma ^ 2 * (planarDet n₁ n₂ * planarDet n₂ n₃) := by ring
      _ = planarDet n₁ n₂ * planarDet n₂ n₃ := by rw [hsigma, one_mul]
  have hcomp : z = x * y - a * b := by
    calc
      z = inner ℝ n₁ n₃ := by dsimp [z]; rw [real_inner_comm]
      _ = x * y - planarDet n₁ n₂ * planarDet n₂ n₃ := by
        simpa [x, y] using inner_comp_of_unit_middle n₁ n₂ n₃ hn₂
      _ = x * y - a * b := by rw [hab]
  have hcycle₁ : c + a * y + b * x = 0 := by
    simpa [a, b, c, x, y, add_assoc] using
      oriented_det_cycle_relation sigma n₁ n₂ n₃ hn₂
  have hcycle₂ : a + b * z + c * y = 0 := by
    simpa [a, b, c, y, z, add_assoc] using
      oriented_det_cycle_relation sigma n₂ n₃ n₁ hn₃
  have hcycle₃ : b + c * x + a * z = 0 := by
    simpa [a, b, c, x, z, add_assoc] using
      oriented_det_cycle_relation sigma n₃ n₁ n₂ hn₁
  have hlinear :
      a + b + c + (a * y + b * x) + (b * z + c * y) + (c * x + a * z) = 0 := by
    linarith
  have hlast : c * x * y + a * y * z + b * z * x - a * b * c = 0 := by
    calc
      c * x * y + a * y * z + b * z * x - a * b * c =
          c * (x * y - z - a * b) + z * (c + a * y + b * x) := by ring
      _ = 0 := by rw [hcomp, hcycle₁]; ring
  have hnumerator :
      c * (1 + x) * (1 + y) + a * (1 + y) * (1 + z) +
          b * (1 + z) * (1 + x) = a * b * c := by
    have hdecomp :
        c * (1 + x) * (1 + y) + a * (1 + y) * (1 + z) +
              b * (1 + z) * (1 + x) - a * b * c =
            (a + b + c + (a * y + b * x) + (b * z + c * y) +
              (c * x + a * z)) +
              (c * x * y + a * y * z + b * z * x - a * b * c) := by ring
    apply sub_eq_zero.mp
    rw [hdecomp, hlinear, hlast]
    ring
  change ((1 + x) / a) * ((1 + y) / b) +
      ((1 + y) / b) * ((1 + z) / c) +
      ((1 + z) / c) * ((1 + x) / a) = 1
  field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hc]
  nlinarith [hnumerator]

theorem cyclic_normals_data
    {sigma : ℝ} {n₁ n₂ n₃ : Point}
    (hn₁ : ‖n₁‖ = (1 : ℝ))
    (hn₂ : ‖n₂‖ = (1 : ℝ))
    (hn₃ : ‖n₃‖ = (1 : ℝ))
    (hsigma : sigma ^ 2 = 1)
    (hs₁ : 0 < sigma * planarDet n₁ n₂)
    (hs₂ : 0 < sigma * planarDet n₂ n₃)
    (hs₃ : 0 < sigma * planarDet n₃ n₁) :
    let u := cyclicHalfAngleCot sigma n₁ n₂
    let v := cyclicHalfAngleCot sigma n₂ n₃
    let w := cyclicHalfAngleCot sigma n₃ n₁
    (0 < u ∧ 0 < v ∧ 0 < w) ∧
      u * v + v * w + w * u = 1 ∧
      (sigma * planarDet n₁ n₂ = halfAngleSine u ∧
        sigma * planarDet n₂ n₃ = halfAngleSine v ∧
        sigma * planarDet n₃ n₁ = halfAngleSine w) ∧
      ((1 + |inner ℝ n₁ n₂| + sigma * planarDet n₁ n₂) / 2 =
          cyclicFactor u ∧
        (1 + |inner ℝ n₂ n₃| + sigma * planarDet n₂ n₃) / 2 =
          cyclicFactor v ∧
        (1 + |inner ℝ n₃ n₁| + sigma * planarDet n₃ n₁) / 2 =
          cyclicFactor w) := by
  dsimp
  refine ⟨⟨cyclicHalfAngleCot_pos hn₁ hn₂ hsigma hs₁,
      cyclicHalfAngleCot_pos hn₂ hn₃ hsigma hs₂,
      cyclicHalfAngleCot_pos hn₃ hn₁ hsigma hs₃⟩,
    cyclicHalfAngleCot_relation hn₁ hn₂ hn₃ hsigma hs₁ hs₂ hs₃,
    ⟨orientedSine_eq_halfAngleSine_cyclicHalfAngleCot hn₁ hn₂ hsigma hs₁,
      orientedSine_eq_halfAngleSine_cyclicHalfAngleCot hn₂ hn₃ hsigma hs₂,
      orientedSine_eq_halfAngleSine_cyclicHalfAngleCot hn₃ hn₁ hsigma hs₃⟩,
    ⟨cyclicThreshold_eq_cyclicFactor hn₁ hn₂ hsigma hs₁,
      cyclicThreshold_eq_cyclicFactor hn₂ hn₃ hsigma hs₂,
      cyclicThreshold_eq_cyclicFactor hn₃ hn₁ hsigma hs₃⟩⟩

theorem lambda_sum_ge_two_of_cyclic_normal_system
    {sigma l1 l2 l3 H1 H2 H3 : ℝ} {n₁ n₂ n₃ : Point}
    (hn₁ : ‖n₁‖ = (1 : ℝ))
    (hn₂ : ‖n₂‖ = (1 : ℝ))
    (hn₃ : ‖n₃‖ = (1 : ℝ))
    (hsigma : sigma ^ 2 = 1)
    (hs₁ : 0 < sigma * planarDet n₁ n₂)
    (hs₂ : 0 < sigma * planarDet n₂ n₃)
    (hs₃ : 0 < sigma * planarDet n₃ n₁)
    (hsystem : SineSystem l1 l2 l3 H1 H2 H3
      (sigma * planarDet n₁ n₂)
      (sigma * planarDet n₂ n₃)
      (sigma * planarDet n₃ n₁))
    (hH1 : H1 =
      (1 + |inner ℝ n₁ n₂| + sigma * planarDet n₁ n₂) / 2)
    (hH2 : H2 =
      (1 + |inner ℝ n₂ n₃| + sigma * planarDet n₂ n₃) / 2)
    (hH3 : H3 =
      (1 + |inner ℝ n₃ n₁| + sigma * planarDet n₃ n₁) / 2) :
    2 ≤ l1 + l2 + l3 := by
  let u := cyclicHalfAngleCot sigma n₁ n₂
  let v := cyclicHalfAngleCot sigma n₂ n₃
  let w := cyclicHalfAngleCot sigma n₃ n₁
  obtain ⟨⟨hu, hv, hw⟩, hrel, ⟨hsine₁, hsine₂, hsine₃⟩,
      ⟨hfactor₁, hfactor₂, hfactor₃⟩⟩ :=
    cyclic_normals_data hn₁ hn₂ hn₃ hsigma hs₁ hs₂ hs₃
  rcases hsystem with ⟨hsystem₁, hsystem₂, hsystem₃⟩
  apply cyclic_lambda_sum_ge_two_of_sine_system hu hv hw hrel
  · calc
      cyclicFactor u =
          (1 + |inner ℝ n₁ n₂| + sigma * planarDet n₁ n₂) / 2 :=
        hfactor₁.symm
      _ = H1 := hH1.symm
      _ = l2 * (sigma * planarDet n₁ n₂) +
          l3 * (sigma * planarDet n₃ n₁) := hsystem₁
      _ = l2 * halfAngleSine u + l3 * halfAngleSine w := by rw [hsine₁, hsine₃]
  · calc
      cyclicFactor v =
          (1 + |inner ℝ n₂ n₃| + sigma * planarDet n₂ n₃) / 2 :=
        hfactor₂.symm
      _ = H2 := hH2.symm
      _ = l3 * (sigma * planarDet n₂ n₃) +
          l1 * (sigma * planarDet n₁ n₂) := hsystem₂
      _ = l3 * halfAngleSine v + l1 * halfAngleSine u := by rw [hsine₂, hsine₁]
  · calc
      cyclicFactor w =
          (1 + |inner ℝ n₃ n₁| + sigma * planarDet n₃ n₁) / 2 :=
        hfactor₃.symm
      _ = H3 := hH3.symm
      _ = l1 * (sigma * planarDet n₃ n₁) +
          l2 * (sigma * planarDet n₂ n₃) := hsystem₃
      _ = l1 * halfAngleSine w + l2 * halfAngleSine v := by rw [hsine₃, hsine₂]

end CenterAreaLemma.Reciprocal
end

-- from CenterAreaLemma/Reciprocal/Transitive.lean
noncomputable section
namespace CenterAreaLemma.Reciprocal
def halfAngleCos (r : ℝ) : ℝ :=
  (1 - r ^ 2) / (1 + r ^ 2)

def halfAngleSin (r : ℝ) : ℝ :=
  2 * r / (1 + r ^ 2)

def transitiveA (r : ℝ) : ℝ :=
  (1 + halfAngleCos r + halfAngleSin r) / 2

def transitiveAlpha (r : ℝ) : ℝ :=
  r / ((1 + r) * (1 + r ^ 2))

def transitiveBeta (r : ℝ) : ℝ :=
  (1 + r + r ^ 2) / (2 * (1 + r))

def transitiveRemainder (r : ℝ) : ℝ :=
  r * (1 - r) * (3 - 2 * r + 2 * r ^ 2 - r ^ 3) /
    (2 * (1 + r ^ 2) ^ 2)

theorem transitiveAlpha_nonneg (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ transitiveAlpha r := by
  unfold transitiveAlpha
  positivity

theorem transitiveBeta_nonneg (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ transitiveBeta r := by
  unfold transitiveBeta
  positivity

theorem transitiveRemainder_nonneg
    (r : ℝ) (hr_pos : 0 < r) (hr_lt : r < 1) :
    0 ≤ transitiveRemainder r := by
  have hr_nonneg : 0 ≤ r := le_of_lt hr_pos
  have hr_sq_le_one : r ^ 2 ≤ 1 := by nlinarith
  have hr_cube_le_r : r ^ 3 ≤ r := by
    calc
      r ^ 3 = r * r ^ 2 := by ring
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left hr_sq_le_one hr_nonneg
      _ = r := by ring
  have hpoly : 0 ≤ 3 - 2 * r + 2 * r ^ 2 - r ^ 3 := by
    nlinarith [sq_nonneg r]
  unfold transitiveRemainder
  exact div_nonneg
    (mul_nonneg (mul_nonneg hr_nonneg (by linarith)) hpoly)
    (by positivity)

theorem transitive_identity
    (r l1 l2 l3 B C : ℝ)
    (hr : 0 < r)
    (hA : transitiveA r = halfAngleCos r * l2 + l3)
    (hB : B = halfAngleCos r * l1 + halfAngleSin r * l3)
    (hC : C = l1 + halfAngleSin r * l2) :
    transitiveA r * l1 + l2 + l3 - 2 =
      transitiveAlpha r * (C - 1) +
        transitiveBeta r * (B + C - transitiveA r - 1) +
          transitiveRemainder r := by
  subst B
  subst C
  have hr_one_ne : 1 + r ≠ 0 := by positivity
  have hr_sq_ne : 1 + r ^ 2 ≠ 0 := by positivity
  dsimp [transitiveA, halfAngleCos, halfAngleSin, transitiveAlpha,
    transitiveBeta, transitiveRemainder] at hA ⊢
  field_simp [hr_one_ne, hr_sq_ne] at hA ⊢
  nlinarith [hA]

theorem transitive_weighted_sum_ge_two
    (r l1 l2 l3 B C : ℝ)
    (hr_pos : 0 < r)
    (hr_lt : r < 1)
    (hA : transitiveA r = halfAngleCos r * l2 + l3)
    (hB : B = halfAngleCos r * l1 + halfAngleSin r * l3)
    (hC : C = l1 + halfAngleSin r * l2)
    (hC_one : 1 ≤ C)
    (hframe : transitiveA r + 1 ≤ B + C) :
    2 ≤ transitiveA r * l1 + l2 + l3 := by
  have halpha := transitiveAlpha_nonneg r (le_of_lt hr_pos)
  have hbeta := transitiveBeta_nonneg r (le_of_lt hr_pos)
  have hremainder := transitiveRemainder_nonneg r hr_pos hr_lt
  have halpha_term : 0 ≤ transitiveAlpha r * (C - 1) :=
    mul_nonneg halpha (sub_nonneg.mpr hC_one)
  have hbeta_term :
      0 ≤ transitiveBeta r * (B + C - transitiveA r - 1) :=
    mul_nonneg hbeta (by linarith)
  have hid := transitive_identity r l1 l2 l3 B C hr_pos hA hB hC
  linarith

theorem transitive_system_bounds
    (r c s A B C l1 l2 l3 : ℝ)
    (hr_pos : 0 < r)
    (hr_lt : r < 1)
    (hc : c = halfAngleCos r)
    (hs : s = halfAngleSin r)
    (hA_def : A = (1 + c + s) / 2)
    (hA_system : A = c * l2 + l3)
    (hB_system : B = c * l1 + s * l3)
    (hC_system : C = l1 + s * l2)
    (hl : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3)
    (hB_one : 1 ≤ B)
    (hC_one : 1 ≤ C)
    (hframe : A + 1 ≤ B + C) :
    2 ≤ A * l1 + l2 + l3 ∧
      2 ≤ A * l1 + B * l2 + C * l3 := by
  rcases hl with ⟨_, hl2, hl3⟩
  have hA_eq : A = transitiveA r := by
    simp [transitiveA, hA_def, hc, hs]
  have hA_system' :
      transitiveA r = halfAngleCos r * l2 + l3 := by
    simpa [← hA_eq, ← hc] using hA_system
  have hB_system' :
      B = halfAngleCos r * l1 + halfAngleSin r * l3 := by
    simpa [hc, hs] using hB_system
  have hC_system' : C = l1 + halfAngleSin r * l2 := by
    simpa [hs] using hC_system
  have hfirst' := transitive_weighted_sum_ge_two
    r l1 l2 l3 B C hr_pos hr_lt hA_system' hB_system' hC_system' hC_one
      (by simpa [← hA_eq] using hframe)
  have hfirst : 2 ≤ A * l1 + l2 + l3 := by simpa [hA_eq] using hfirst'
  have hB_mul : l2 ≤ B * l2 := by
    simpa using mul_le_mul_of_nonneg_right hB_one hl2
  have hC_mul : l3 ≤ C * l3 := by
    simpa using mul_le_mul_of_nonneg_right hC_one hl3
  exact ⟨hfirst, by linarith⟩

end CenterAreaLemma.Reciprocal
end

-- from CenterAreaLemma/Reciprocal/TransitiveGeometry.lean
noncomputable section
open Module
open scoped EuclideanGeometry
namespace CenterAreaLemma.Reciprocal
theorem inner_sq_add_planarDet_sq (u v : Point) :
    inner ℝ u v ^ 2 + planarDet u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have hu : ‖u‖ ^ 2 = xCoord u ^ 2 + heightAboveXAxis u ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [xCoord, heightAboveXAxis, Fin.sum_univ_two]
  have hv : ‖v‖ ^ 2 = xCoord v ^ 2 + heightAboveXAxis v ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [xCoord, heightAboveXAxis, Fin.sum_univ_two]
  rw [inner_eq_planar_coords, hu, hv]
  unfold planarDet
  ring

@[simp] theorem planarDet_neg_left (u v : Point) :
    planarDet (-u) v = -planarDet u v := by
  simpa using planarDet_smul_left (-1 : ℝ) u v

@[simp] theorem planarDet_neg_right (u v : Point) :
    planarDet u (-v) = -planarDet u v := by
  simpa using planarDet_smul_right (-1 : ℝ) u v

theorem Frame.abs_planarDet_e_eq_abs_inner_f (F : Frame) (n : Point) :
    |planarDet n F.e| = |inner ℝ n F.f| := by
  have hdet := inner_sq_add_planarDet_sq n F.e
  have hparseval :=
    orthonormalPair_inner_sq_sum F.e F.f n F.e_norm F.f_norm F.orthogonal
  have hdet_sq : planarDet n F.e ^ 2 = inner ℝ n F.f ^ 2 := by
    rw [F.e_norm] at hdet
    norm_num at hdet
    rw [real_inner_comm n F.e, real_inner_comm n F.f] at hparseval
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdet_sq with h | h
  · rw [h]
  · rw [h, abs_neg]

theorem Frame.abs_planarDet_f_eq_abs_inner_e (F : Frame) (n : Point) :
    |planarDet n F.f| = |inner ℝ n F.e| := by
  have hdet := inner_sq_add_planarDet_sq n F.f
  have hparseval :=
    orthonormalPair_inner_sq_sum F.e F.f n F.e_norm F.f_norm F.orthogonal
  have hdet_sq : planarDet n F.f ^ 2 = inner ℝ n F.e ^ 2 := by
    rw [F.f_norm] at hdet
    norm_num at hdet
    rw [real_inner_comm n F.e, real_inner_comm n F.f] at hparseval
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdet_sq with h | h
  · rw [h]
  · rw [h, abs_neg]

theorem Frame.halfWidth_eq_axis {F : Frame} {m : Point} (hm : F.IsAxis m)
    (n : Point) :
    F.halfWidth n = (|inner ℝ n m| + |planarDet n m|) / 2 := by
  rcases hm with rfl | rfl | rfl | rfl
  · rw [Frame.halfWidth, F.abs_planarDet_e_eq_abs_inner_f]
  · rw [Frame.halfWidth, inner_neg_right, planarDet_neg_right, abs_neg, abs_neg,
      F.abs_planarDet_e_eq_abs_inner_f]
  · rw [Frame.halfWidth, F.abs_planarDet_f_eq_abs_inner_e, add_comm]
  · rw [Frame.halfWidth, inner_neg_right, planarDet_neg_right, abs_neg, abs_neg,
      F.abs_planarDet_f_eq_abs_inner_e, add_comm]

theorem frameThreshold_eq_of_left_axis
    {F G : Frame} {n m : Point} (hn : F.IsAxis n) (hm : G.IsAxis m) :
    frameThreshold F G n =
      (1 + |inner ℝ n m| + |planarDet n m|) / 2 := by
  rw [frameThreshold, F.halfWidth_axis hn, G.halfWidth_eq_axis hm]
  ring

theorem frameThreshold_eq_of_right_axis
    {F G : Frame} {n m : Point} (hn : G.IsAxis n) (hm : F.IsAxis m) :
    frameThreshold F G n =
      (1 + |inner ℝ n m| + |planarDet n m|) / 2 := by
  rw [frameThreshold, G.halfWidth_axis hn, F.halfWidth_eq_axis hm]
  ring

theorem Frame.axes_parallel_or_orthogonal
    {F : Frame} {n m : Point} (hn : F.IsAxis n) (hm : F.IsAxis m) :
    planarDet n m = 0 ∨ inner ℝ n m = 0 := by
  rcases hn with rfl | rfl | rfl | rfl <;>
    rcases hm with rfl | rfl | rfl | rfl <;>
    simp [F.orthogonal, real_inner_comm]

theorem positive_oriented_det_same_frame_axes
    {F : Frame} {n m : Point} {sigma : ℝ}
    (hn : F.IsAxis n) (hm : F.IsAxis m)
    (hsigma : sigma ^ 2 = 1)
    (hpos : 0 < sigma * planarDet n m) :
    sigma * planarDet n m = 1 ∧ inner ℝ n m = 0 := by
  rcases F.axes_parallel_or_orthogonal hn hm with hparallel | horth
  · rw [hparallel, mul_zero] at hpos
    exact False.elim (lt_irrefl 0 hpos)
  · have hn_norm : ‖n‖ = (1 : ℝ) := hn.norm_eq_one
    have hm_norm : ‖m‖ = (1 : ℝ) := hm.norm_eq_one
    have hlagrange := inner_sq_add_planarDet_sq n m
    have hdet_sq : planarDet n m ^ 2 = 1 := by
      rw [horth, hn_norm, hm_norm] at hlagrange
      nlinarith
    have horiented_sq : (sigma * planarDet n m) ^ 2 = 1 := by
      rw [mul_pow, hsigma, hdet_sq, one_mul]
    have horiented : sigma * planarDet n m = 1 := by
      rcases sq_eq_one_iff.mp horiented_sq with h | h
      · exact h
      · nlinarith
    exact ⟨horiented, horth⟩

theorem oriented_sine_pair_sq_add
    {n₁ n₂ n₃ : Point} {sigma : ℝ}
    (hn₁ : ‖n₁‖ = (1 : ℝ))
    (hn₂ : ‖n₂‖ = (1 : ℝ))
    (hn₃ : ‖n₃‖ = (1 : ℝ))
    (horth : inner ℝ n₃ n₁ = 0)
    (hsigma : sigma ^ 2 = 1) :
    (sigma * planarDet n₁ n₂) ^ 2 +
        (sigma * planarDet n₂ n₃) ^ 2 = 1 := by
  have hdet12 := inner_sq_add_planarDet_sq n₁ n₂
  have hdet23 := inner_sq_add_planarDet_sq n₂ n₃
  have hparseval :=
    orthonormalPair_inner_sq_sum n₃ n₁ n₂ hn₃ hn₁ horth
  rw [real_inner_comm n₃ n₂] at hdet23
  simp only [hn₁, hn₂, hn₃, one_pow, one_mul] at hdet12 hdet23 hparseval
  simp only [mul_pow, hsigma, one_mul]
  nlinarith

theorem transitive_source_geometry
    {source : Frame} {n₁ n₂ n₃ : Point} {sigma : ℝ}
    (hn₁ : source.IsAxis n₁)
    (hn₃ : source.IsAxis n₃)
    (hn₂_norm : ‖n₂‖ = (1 : ℝ))
    (hsigma : sigma ^ 2 = 1)
    (hs₁ : 0 < sigma * planarDet n₁ n₂)
    (hs₂ : 0 < sigma * planarDet n₂ n₃)
    (hs₃ : 0 < sigma * planarDet n₃ n₁) :
    sigma * planarDet n₃ n₁ = 1 ∧
      inner ℝ n₃ n₁ = 0 ∧
      (sigma * planarDet n₁ n₂) ^ 2 +
          (sigma * planarDet n₂ n₃) ^ 2 = 1 ∧
      0 < sigma * planarDet n₁ n₂ ∧
      0 < sigma * planarDet n₂ n₃ := by
  obtain ⟨hs₃_one, horth⟩ :=
    positive_oriented_det_same_frame_axes hn₃ hn₁ hsigma hs₃
  exact ⟨hs₃_one, horth,
    oriented_sine_pair_sq_add hn₁.norm_eq_one hn₂_norm hn₃.norm_eq_one horth hsigma,
    hs₁, hs₂⟩

private theorem abs_eq_oriented_of_sigma_sq_eq_one
    {sigma x : ℝ} (hsigma : sigma ^ 2 = 1) (hpos : 0 < sigma * x) :
    |x| = sigma * x := by
  rcases sq_eq_one_iff.mp hsigma with hsigma_one | hsigma_neg
  · rw [hsigma_one, one_mul] at hpos ⊢
    exact abs_of_pos hpos
  · rw [hsigma_neg, neg_one_mul] at hpos ⊢
    exact abs_of_neg (by linarith)

theorem transitive_source_middle_threshold
    {source middle : Frame} {n₁ n₂ n₃ : Point} {sigma : ℝ}
    (hn₁ : source.IsAxis n₁)
    (hn₂ : middle.IsAxis n₂)
    (hn₃ : source.IsAxis n₃)
    (hsigma : sigma ^ 2 = 1)
    (hs₁ : 0 < sigma * planarDet n₁ n₂)
    (hs₂ : 0 < sigma * planarDet n₂ n₃)
    (hs₃ : 0 < sigma * planarDet n₃ n₁) :
    frameThreshold source middle n₁ =
      (1 + sigma * planarDet n₁ n₂ + sigma * planarDet n₂ n₃) / 2 := by
  obtain ⟨_hs₃_one, horth⟩ :=
    positive_oriented_det_same_frame_axes hn₃ hn₁ hsigma hs₃
  have hdet23 := inner_sq_add_planarDet_sq n₂ n₃
  have hparseval := orthonormalPair_inner_sq_sum
    n₃ n₁ n₂ hn₃.norm_eq_one hn₁.norm_eq_one horth
  rw [real_inner_comm n₃ n₂] at hdet23
  simp only [hn₂.norm_eq_one, hn₃.norm_eq_one,
    one_pow, one_mul] at hdet23 hparseval
  have hinner_sq :
      inner ℝ n₁ n₂ ^ 2 = (sigma * planarDet n₂ n₃) ^ 2 := by
    rw [mul_pow, hsigma, one_mul]
    nlinarith
  have hinner_abs : |inner ℝ n₁ n₂| = sigma * planarDet n₂ n₃ := by
    apply (sq_eq_sq₀ (abs_nonneg _) (le_of_lt hs₂)).mp
    simpa [sq_abs] using hinner_sq
  have hdet_abs : |planarDet n₁ n₂| = sigma * planarDet n₁ n₂ :=
    abs_eq_oriented_of_sigma_sq_eq_one hsigma hs₁
  rw [frameThreshold_eq_of_left_axis hn₁ hn₂, hinner_abs, hdet_abs]
  ring

theorem exists_halfAngle_parameter
    {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (hcircle : c ^ 2 + s ^ 2 = 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      c = halfAngleCos r ∧ s = halfAngleSin r := by
  let r : ℝ := s / (1 + c)
  have hden_pos : 0 < 1 + c := by linarith
  have hr_pos : 0 < r := div_pos hs hden_pos
  have hs_le_one : s ≤ 1 := by
    have hs_nonneg : 0 ≤ s := le_of_lt hs
    have hs_sq_le : s ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg c]
    exact (sq_le_sq₀ hs_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mp hs_sq_le
  have hr_lt : r < 1 := by
    rw [div_lt_one hden_pos]
    linarith
  have hden_ne : 1 + c ≠ 0 := ne_of_gt hden_pos
  have hr_sq_pos : 0 < 1 + r ^ 2 := by positivity
  have hr_sq_ne : 1 + r ^ 2 ≠ 0 := ne_of_gt hr_sq_pos
  have hcos : c = halfAngleCos r := by
    dsimp [halfAngleCos, r]
    field_simp [hden_ne, hr_sq_ne]
    nlinarith [hcircle]
  have hsin : s = halfAngleSin r := by
    dsimp [halfAngleSin, r]
    field_simp [hden_ne, hr_sq_ne]
    nlinarith [hcircle]
  exact ⟨r, hr_pos, hr_lt, hcos, hsin⟩

private theorem recip_nonneg_unit_coord_le_one
    {a b : ℝ} (ha : 0 ≤ a) (hcircle : a ^ 2 + b ^ 2 = 1) :
    a ≤ 1 := by
  have ha_sq : a ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg b]
  exact (sq_le_sq₀ ha (by norm_num : (0 : ℝ) ≤ 1)).mp ha_sq

private theorem one_le_nonneg_unit_coord_sum
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcircle : a ^ 2 + b ^ 2 = 1) :
    1 ≤ a + b := by
  have hsum_nonneg : 0 ≤ a + b := by linarith
  have hsum_sq : (1 : ℝ) ^ 2 ≤ (a + b) ^ 2 := by
    nlinarith [mul_nonneg ha hb]
  exact (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hsum_nonneg).mp hsum_sq

def coordinateFrameWidth (a b : ℝ) : ℝ := |a| + |b|

def relativeFrameWidth (a b c d : ℝ) : ℝ :=
  |a * c + b * d| + |a * d - b * c|

@[simp] theorem coordinateFrameWidth_neg (a b : ℝ) :
    coordinateFrameWidth (-a) (-b) = coordinateFrameWidth a b := by
  simp [coordinateFrameWidth]

@[simp] theorem coordinateFrameWidth_rotateLeft (a b : ℝ) :
    coordinateFrameWidth (-b) a = coordinateFrameWidth a b := by
  simp [coordinateFrameWidth, add_comm]

@[simp] theorem coordinateFrameWidth_rotateRight (a b : ℝ) :
    coordinateFrameWidth b (-a) = coordinateFrameWidth a b := by
  simp [coordinateFrameWidth, add_comm]

@[simp] theorem relativeFrameWidth_neg_left (a b c d : ℝ) :
    relativeFrameWidth (-a) (-b) c d = relativeFrameWidth a b c d := by
  have hdot : (-a) * c + (-b) * d = -(a * c + b * d) := by ring
  have hdet : (-a) * d - (-b) * c = -(a * d - b * c) := by ring
  rw [relativeFrameWidth, relativeFrameWidth, hdot, hdet, abs_neg, abs_neg]

@[simp] theorem relativeFrameWidth_neg_right (a b c d : ℝ) :
    relativeFrameWidth a b (-c) (-d) = relativeFrameWidth a b c d := by
  have hdot : a * (-c) + b * (-d) = -(a * c + b * d) := by ring
  have hdet : a * (-d) - b * (-c) = -(a * d - b * c) := by ring
  rw [relativeFrameWidth, relativeFrameWidth, hdot, hdet, abs_neg, abs_neg]

@[simp] theorem relativeFrameWidth_rotateLeft_left (a b c d : ℝ) :
    relativeFrameWidth (-b) a c d = relativeFrameWidth a b c d := by
  have hdot : (-b) * c + a * d = a * d - b * c := by ring
  have hdet : (-b) * d - a * c = -(a * c + b * d) := by ring
  rw [relativeFrameWidth, relativeFrameWidth, hdot, hdet, abs_neg, add_comm]

@[simp] theorem relativeFrameWidth_rotateRight_left (a b c d : ℝ) :
    relativeFrameWidth b (-a) c d = relativeFrameWidth a b c d := by
  have hdot : b * c + (-a) * d = -(a * d - b * c) := by ring
  have hdet : b * d - (-a) * c = a * c + b * d := by ring
  rw [relativeFrameWidth, relativeFrameWidth, hdot, hdet, abs_neg, add_comm]

@[simp] theorem relativeFrameWidth_rotateLeft_right (a b c d : ℝ) :
    relativeFrameWidth a b (-d) c = relativeFrameWidth a b c d := by
  have hdot : a * (-d) + b * c = -(a * d - b * c) := by ring
  have hdet : a * c - b * (-d) = a * c + b * d := by ring
  rw [relativeFrameWidth, relativeFrameWidth, hdot, hdet, abs_neg, add_comm]

@[simp] theorem relativeFrameWidth_rotateRight_right (a b c d : ℝ) :
    relativeFrameWidth a b d (-c) = relativeFrameWidth a b c d := by
  have hdot : a * d + b * (-c) = a * d - b * c := by ring
  have hdet : a * (-c) - b * d = -(a * c + b * d) := by ring
  rw [relativeFrameWidth, relativeFrameWidth, hdot, hdet, abs_neg, add_comm]

private theorem relative_width_le_left
    {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hba : b ≤ a) (hdc : d ≤ c)
    (hab : a ^ 2 + b ^ 2 = 1)
    (hcd : c ^ 2 + d ^ 2 = 1)
    (hangle : a * d ≤ b * c) :
    a * c + b * d + (b * c - a * d) ≤ a + b := by
  let p : ℝ := a * c + b * d
  let q : ℝ := b * c - a * d
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hpq_circle : p ^ 2 + q ^ 2 = 1 := by
    calc
      p ^ 2 + q ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
        dsimp [p, q]
        ring
      _ = 1 := by rw [hab, hcd, one_mul]
  have hb_sq_le : b ^ 2 ≤ a ^ 2 :=
    (sq_le_sq₀ hb ha).mpr hba
  have hd_sq_le : d ^ 2 ≤ c ^ 2 :=
    (sq_le_sq₀ hd hc).mpr hdc
  have hab_nonneg : 0 ≤ a * b := mul_nonneg ha hb
  have hcd_nonneg : 0 ≤ c * d := mul_nonneg hc hd
  have hnegative : c * d * (b ^ 2 - a ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hcd_nonneg (by linarith)
  have hdiff_le : c ^ 2 - d ^ 2 ≤ 1 := by nlinarith
  have hfirst : a * b * (c ^ 2 - d ^ 2) ≤ a * b :=
    by simpa using mul_le_mul_of_nonneg_left hdiff_le hab_nonneg
  have hpq_le : p * q ≤ a * b := by
    have hid :
        p * q = a * b * (c ^ 2 - d ^ 2) + c * d * (b ^ 2 - a ^ 2) := by
      dsimp [p, q]
      ring
    rw [hid]
    linarith
  have hpq_sum_nonneg : 0 ≤ p + q := by linarith
  have hab_sum_nonneg : 0 ≤ a + b := by linarith
  have hsquares : (p + q) ^ 2 ≤ (a + b) ^ 2 := by
    nlinarith [mul_nonneg ha hb]
  have hsum : p + q ≤ a + b :=
    (sq_le_sq₀ hpq_sum_nonneg hab_sum_nonneg).mp hsquares
  simpa [p, q] using hsum

theorem canonical_frame_excess_difference
    {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hba : b ≤ a) (hdc : d ≤ c)
    (hab : a ^ 2 + b ^ 2 = 1)
    (hcd : c ^ 2 + d ^ 2 = 1) :
    1 + (a * c + b * d + |a * d - b * c|) ≤
      (a + b) + (c + d) := by
  have hab_sum := one_le_nonneg_unit_coord_sum ha hb hab
  have hcd_sum := one_le_nonneg_unit_coord_sum hc hd hcd
  by_cases hangle : a * d ≤ b * c
  · rw [abs_of_nonpos (sub_nonpos.mpr hangle)]
    have hrelative :=
      relative_width_le_left ha hb hc hd hba hdc hab hcd hangle
    linarith
  · have hangle' : b * c ≤ a * d := le_of_not_ge hangle
    rw [abs_of_nonneg (sub_nonneg.mpr hangle')]
    have hrelative :=
      relative_width_le_left hc hd ha hb hdc hba hcd hab (by simpa [mul_comm] using hangle')
    nlinarith

theorem canonical_frame_excess_sum
    {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hba : b ≤ a) (hdc : d ≤ c)
    (hab : a ^ 2 + b ^ 2 = 1)
    (hcd : c ^ 2 + d ^ 2 = 1) :
    1 + (|a * c - b * d| + a * d + b * c) ≤
      (a + b) + (c + d) := by
  have hac_ge : b * d ≤ a * c :=
    mul_le_mul hba hdc hd ha
  rw [abs_of_nonneg (sub_nonneg.mpr hac_ge)]
  have ha_le_one := recip_nonneg_unit_coord_le_one ha hab
  have hc_le_one := recip_nonneg_unit_coord_le_one hc hcd
  have hab_sum := one_le_nonneg_unit_coord_sum ha hb hab
  have hcd_sum := one_le_nonneg_unit_coord_sum hc hd hcd
  have hleft : a + b - 1 ≤ b := by linarith
  have hright : c + d - 1 ≤ d := by linarith
  have hleft_nonneg : 0 ≤ a + b - 1 := by linarith
  have hright_nonneg : 0 ≤ c + d - 1 := by linarith
  have hproduct : (a + b - 1) * (c + d - 1) ≤ b * d :=
    mul_le_mul hleft hright hright_nonneg hb
  nlinarith

theorem relativeFrameWidth_add_one_le
    (a b c d : ℝ)
    (hab : a ^ 2 + b ^ 2 = 1)
    (hcd : c ^ 2 + d ^ 2 = 1) :
    1 + relativeFrameWidth a b c d ≤
      coordinateFrameWidth a b + coordinateFrameWidth c d := by
  wlog ha : 0 ≤ a generalizing a b with H
  · have h := H (-a) (-b) (by nlinarith [hab]) (by linarith)
    simpa using h
  wlog hba : |b| ≤ a generalizing a b with H
  · have hlt : a < |b| := lt_of_not_ge hba
    by_cases hb : 0 ≤ b
    · have h := H b (-a) (by nlinarith [hab]) hb
        (by simpa [abs_neg, abs_of_nonneg ha, abs_of_nonneg hb] using hlt.le)
      simpa using h
    · have hb_nonpos : b ≤ 0 := le_of_not_ge hb
      have h := H (-b) a (by nlinarith [hab]) (by linarith)
        (by simpa [abs_of_nonneg ha, abs_of_nonpos hb_nonpos] using hlt.le)
      simpa using h
  wlog hc : 0 ≤ c generalizing c d with H
  · have h := H (-c) (-d) (by nlinarith [hcd]) (by linarith)
    simpa using h
  wlog hdc : |d| ≤ c generalizing c d with H
  · have hlt : c < |d| := lt_of_not_ge hdc
    by_cases hd : 0 ≤ d
    · have h := H d (-c) (by nlinarith [hcd]) hd
        (by simpa [abs_neg, abs_of_nonneg hc, abs_of_nonneg hd] using hlt.le)
      simpa using h
    · have hd_nonpos : d ≤ 0 := le_of_not_ge hd
      have h := H (-d) c (by nlinarith [hcd]) (by linarith)
        (by simpa [abs_of_nonneg hc, abs_of_nonpos hd_nonpos] using hlt.le)
      simpa using h
  by_cases hb : 0 ≤ b
  · by_cases hd : 0 ≤ d
    · have hdot : 0 ≤ a * c + b * d :=
        add_nonneg (mul_nonneg ha hc) (mul_nonneg hb hd)
      simp only [relativeFrameWidth, coordinateFrameWidth, abs_of_nonneg ha,
        abs_of_nonneg hb, abs_of_nonneg hc, abs_of_nonneg hd,
        abs_of_nonneg hdot]
      exact canonical_frame_excess_difference ha hb hc hd
        (by simpa [abs_of_nonneg hb] using hba)
        (by simpa [abs_of_nonneg hd] using hdc) hab hcd
    · have hd_nonpos : d ≤ 0 := le_of_not_ge hd
      have hD : 0 ≤ -d := by linarith
      have hdot : a * c + b * d = a * c - b * (-d) := by ring
      have hdet : a * d - b * c = -(a * (-d) + b * c) := by ring
      have hsum : 0 ≤ a * (-d) + b * c :=
        add_nonneg (mul_nonneg ha hD) (mul_nonneg hb hc)
      simp only [relativeFrameWidth, coordinateFrameWidth, abs_of_nonneg ha,
        abs_of_nonneg hb, abs_of_nonneg hc, abs_of_nonpos hd_nonpos]
      rw [hdot, hdet, abs_neg, abs_of_nonneg hsum]
      have hcanon := canonical_frame_excess_sum ha hb hc hD
        (by simpa [abs_of_nonneg hb] using hba)
        (by simpa [abs_of_nonpos hd_nonpos] using hdc)
        hab (by nlinarith [hcd])
      linarith
  · have hb_nonpos : b ≤ 0 := le_of_not_ge hb
    have hB : 0 ≤ -b := by linarith
    by_cases hd : 0 ≤ d
    · have hdot : a * c + b * d = a * c - (-b) * d := by ring
      have hdet : a * d - b * c = a * d + (-b) * c := by ring
      have hsum : 0 ≤ a * d + (-b) * c :=
        add_nonneg (mul_nonneg ha hd) (mul_nonneg hB hc)
      simp only [relativeFrameWidth, coordinateFrameWidth, abs_of_nonneg ha,
        abs_of_nonpos hb_nonpos, abs_of_nonneg hc, abs_of_nonneg hd]
      rw [hdot, hdet, abs_of_nonneg hsum]
      have hcanon := canonical_frame_excess_sum ha hB hc hd
        (by simpa [abs_of_nonpos hb_nonpos] using hba)
        (by simpa [abs_of_nonneg hd] using hdc)
        (by nlinarith [hab]) hcd
      linarith
    · have hd_nonpos : d ≤ 0 := le_of_not_ge hd
      have hD : 0 ≤ -d := by linarith
      have hdot : a * c + b * d = a * c + (-b) * (-d) := by ring
      have hdet : a * d - b * c = -(a * (-d) - (-b) * c) := by ring
      have hdot_nonneg : 0 ≤ a * c + (-b) * (-d) :=
        add_nonneg (mul_nonneg ha hc) (mul_nonneg hB hD)
      simp only [relativeFrameWidth, coordinateFrameWidth, abs_of_nonneg ha,
        abs_of_nonpos hb_nonpos, abs_of_nonneg hc, abs_of_nonpos hd_nonpos]
      rw [hdot, hdet, abs_neg, abs_of_nonneg hdot_nonneg]
      exact canonical_frame_excess_difference ha hB hc hD
        (by simpa [abs_of_nonpos hb_nonpos] using hba)
        (by simpa [abs_of_nonpos hd_nonpos] using hdc)
        (by nlinarith [hab]) (by nlinarith [hcd])

theorem inner_eq_relative_coordinates
    (k u v : Point) (hk : ‖k‖ = (1 : ℝ)) :
    inner ℝ u v =
      inner ℝ k u * inner ℝ k v + planarDet k u * planarDet k v := by
  have hk_coords : xCoord k ^ 2 + heightAboveXAxis k ^ 2 = 1 := by
    have hnorm : ‖k‖ ^ 2 = 1 := by rw [hk]; norm_num
    rw [EuclideanSpace.real_norm_sq_eq] at hnorm
    simpa [xCoord, heightAboveXAxis, Fin.sum_univ_two] using hnorm
  rw [inner_eq_planar_coords, inner_eq_planar_coords, inner_eq_planar_coords]
  unfold planarDet
  calc
    xCoord u * xCoord v + heightAboveXAxis u * heightAboveXAxis v =
        (xCoord k ^ 2 + heightAboveXAxis k ^ 2) *
          (xCoord u * xCoord v + heightAboveXAxis u * heightAboveXAxis v) := by
            rw [hk_coords, one_mul]
    _ =
        (xCoord k * xCoord u + heightAboveXAxis k * heightAboveXAxis u) *
            (xCoord k * xCoord v + heightAboveXAxis k * heightAboveXAxis v) +
          (xCoord k * heightAboveXAxis u - heightAboveXAxis k * xCoord u) *
            (xCoord k * heightAboveXAxis v - heightAboveXAxis k * xCoord v) := by ring

theorem planarDet_eq_relative_coordinates
    (k u v : Point) (hk : ‖k‖ = (1 : ℝ)) :
    planarDet u v =
      inner ℝ k u * planarDet k v - planarDet k u * inner ℝ k v := by
  have hk_coords : xCoord k ^ 2 + heightAboveXAxis k ^ 2 = 1 := by
    have hnorm : ‖k‖ ^ 2 = 1 := by rw [hk]; norm_num
    rw [EuclideanSpace.real_norm_sq_eq] at hnorm
    simpa [xCoord, heightAboveXAxis, Fin.sum_univ_two] using hnorm
  rw [inner_eq_planar_coords, inner_eq_planar_coords]
  unfold planarDet
  calc
    xCoord u * heightAboveXAxis v - heightAboveXAxis u * xCoord v =
        (xCoord k ^ 2 + heightAboveXAxis k ^ 2) *
          (xCoord u * heightAboveXAxis v - heightAboveXAxis u * xCoord v) := by
            rw [hk_coords, one_mul]
    _ =
        (xCoord k * xCoord u + heightAboveXAxis k * heightAboveXAxis u) *
            (xCoord k * heightAboveXAxis v - heightAboveXAxis k * xCoord v) -
          (xCoord k * heightAboveXAxis u - heightAboveXAxis k * xCoord u) *
            (xCoord k * xCoord v + heightAboveXAxis k * heightAboveXAxis v) := by ring

theorem frameThreshold_eq_swap_axes
    {F G : Frame} {n m : Point} (hn : F.IsAxis n) (hm : G.IsAxis m) :
    frameThreshold F G n = frameThreshold F G m := by
  rw [frameThreshold_eq_of_left_axis hn hm,
    frameThreshold_eq_of_right_axis hm hn, real_inner_comm m n,
    planarDet_swap m n, abs_neg]

theorem frameThreshold_add_one_le_via
    {F G K : Frame} {nF nG nK : Point}
    (hnF : F.IsAxis nF) (hnG : G.IsAxis nG) (hnK : K.IsAxis nK) :
    frameThreshold F G nF + 1 ≤
      frameThreshold G K nG + frameThreshold K F nK := by
  let a : ℝ := inner ℝ nK nF
  let b : ℝ := planarDet nK nF
  let c : ℝ := inner ℝ nK nG
  let d : ℝ := planarDet nK nG
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b]
    simpa [hnK.norm_eq_one, hnF.norm_eq_one] using
      inner_sq_add_planarDet_sq nK nF
  have hcd : c ^ 2 + d ^ 2 = 1 := by
    dsimp [c, d]
    simpa [hnK.norm_eq_one, hnG.norm_eq_one] using
      inner_sq_add_planarDet_sq nK nG
  have hscalar := relativeFrameWidth_add_one_le a b c d hab hcd
  have hrelative :
      relativeFrameWidth a b c d =
        |inner ℝ nF nG| + |planarDet nF nG| := by
    rw [relativeFrameWidth]
    have hinner := inner_eq_relative_coordinates nK nF nG hnK.norm_eq_one
    have hdet := planarDet_eq_relative_coordinates nK nF nG hnK.norm_eq_one
    simp [a, b, c, d, hinner, hdet]
  have hwidthF :
      coordinateFrameWidth a b =
        |inner ℝ nK nF| + |planarDet nK nF| := by
    rfl
  have hwidthG :
      coordinateFrameWidth c d =
        |inner ℝ nK nG| + |planarDet nK nG| := by
    rfl
  rw [hrelative, hwidthF, hwidthG] at hscalar
  have hA := frameThreshold_eq_of_left_axis hnF hnG
  have hB := frameThreshold_eq_of_left_axis hnG hnK
  have hC := frameThreshold_eq_of_left_axis hnK hnF
  have hinnerGK : |inner ℝ nG nK| = |inner ℝ nK nG| := by
    rw [real_inner_comm nK nG]
  have hdetGK : |planarDet nG nK| = |planarDet nK nG| := by
    rw [planarDet_swap nG nK, abs_neg]
  rw [hinnerGK, hdetGK] at hB
  linarith

end CenterAreaLemma.Reciprocal
end

-- from CenterAreaLemma/Reciprocal/TransitiveConclusion.lean
noncomputable section
open Module
open scoped EuclideanGeometry
namespace CenterAreaLemma.Reciprocal
theorem weighted_sum_ge_two_of_transitive_owner_system
    {source middle sink : Frame} {n0 n1 n2 : Point}
    {sigma l0 l1 l2 A B C : ℝ}
    (hn0 : source.IsAxis n0)
    (hn1 : middle.IsAxis n1)
    (hn2 : source.IsAxis n2)
    (hsigma : sigma ^ 2 = 1)
    (hs0 : 0 < sigma * planarDet n0 n1)
    (hs1 : 0 < sigma * planarDet n1 n2)
    (hs2 : 0 < sigma * planarDet n2 n0)
    (hl0 : 0 ≤ l0)
    (hl1 : 0 ≤ l1)
    (hl2 : 0 ≤ l2)
    (hsystem : SineSystem l0 l1 l2 A B C
      (sigma * planarDet n0 n1)
      (sigma * planarDet n1 n2)
      (sigma * planarDet n2 n0))
    (hA : A = frameThreshold source middle n0)
    (hB : B = frameThreshold middle sink n1)
    (hC : C = frameThreshold sink source n2) :
    2 ≤ A * l0 + B * l1 + C * l2 := by
  obtain ⟨hs2_one, _horth, hcircle, hc_pos, hs_pos⟩ :=
    transitive_source_geometry hn0 hn2 hn1.norm_eq_one
      hsigma hs0 hs1 hs2
  obtain ⟨r, hr_pos, hr_lt, hc, hs⟩ :=
    exists_halfAngle_parameter hc_pos hs_pos hcircle
  have hA_def :
      A = (1 + sigma * planarDet n0 n1 +
        sigma * planarDet n1 n2) / 2 := by
    calc
      A = frameThreshold source middle n0 := hA
      _ = (1 + sigma * planarDet n0 n1 +
          sigma * planarDet n1 n2) / 2 :=
        transitive_source_middle_threshold hn0 hn1 hn2
          hsigma hs0 hs1 hs2
  rcases hsystem with ⟨hA_raw, hB_raw, hC_raw⟩
  have hA_system :
      A = (sigma * planarDet n0 n1) * l1 + l2 := by
    rw [hA_raw, hs2_one]
    ring
  have hB_system :
      B = (sigma * planarDet n0 n1) * l0 +
        (sigma * planarDet n1 n2) * l2 := by
    rw [hB_raw]
    ring
  have hC_system :
      C = l0 + (sigma * planarDet n1 n2) * l1 := by
    rw [hC_raw, hs2_one]
    ring
  have hB_one : 1 ≤ B := by
    rw [hB]
    exact one_le_frameThreshold middle sink n1 hn1.norm_eq_one
  have hC_one : 1 ≤ C := by
    rw [hC]
    exact one_le_frameThreshold sink source n2 hn2.norm_eq_one
  have hframe : A + 1 ≤ B + C := by
    have hframe' := frameThreshold_add_one_le_via
      hn0 hn1 sink.isAxis_e
    have hswap := frameThreshold_eq_swap_axes sink.isAxis_e hn2
    rw [← hA, ← hB, hswap, ← hC] at hframe'
    exact hframe'
  exact (transitive_system_bounds
    r (sigma * planarDet n0 n1) (sigma * planarDet n1 n2)
      A B C l0 l1 l2 hr_pos hr_lt hc hs hA_def
      hA_system hB_system hC_system ⟨hl0, hl1, hl2⟩
      hB_one hC_one hframe).2

end CenterAreaLemma.Reciprocal
end

-- from CenterAreaLemma/Reciprocal/ForceConclusion.lean
noncomputable section
open Module
open scoped EuclideanGeometry
namespace CenterAreaLemma.Reciprocal
theorem oriented_planarDet_le_one
    (sigma : ℝ) (u v : Point)
    (hsigma : sigma ^ 2 = 1)
    (hu : ‖u‖ = (1 : ℝ)) (hv : ‖v‖ = (1 : ℝ)) :
    sigma * planarDet u v ≤ 1 := by
  calc
    sigma * planarDet u v = inner ℝ (quarterTurn sigma u) v := by
      rw [inner_quarterTurn_left]
    _ ≤ ‖quarterTurn sigma u‖ * ‖v‖ := real_inner_le_norm _ _
    _ = 1 := by rw [norm_quarterTurn sigma u hsigma, hu, hv, one_mul]

theorem reciprocal_area_ge_one_of_lambda_sum
    (sigma : ℝ) (B C : Point) (n : Fin 3 → Point) (H lambda : Fin 3 → ℝ)
    (hsigma : sigma ^ 2 = 1)
    (hlambda : ∀ i, 0 ≤ lambda i)
    (hH : ∀ i, 1 ≤ H i)
    (hcontact : ∀ i, inner ℝ (centerEdge B C i) (n i) = H i)
    (hbalance₁ :
      B = quarterTurn sigma (lambda 2 • n 2 - lambda 1 • n 1))
    (hbalance₂ :
      C - B = quarterTurn sigma (lambda 0 • n 0 - lambda 2 • n 2))
    (hbalance₃ :
      -C = quarterTurn sigma (lambda 1 • n 1 - lambda 0 • n 0))
    (hlambda_sum : 2 ≤ lambda 0 + lambda 1 + lambda 2) :
    1 ≤ sigma * planarDet B (C - B) := by
  obtain ⟨_hsystem, heuler⟩ :=
    force_balance_scalar_system_and_euler
      sigma (lambda 0) (lambda 1) (lambda 2)
      (H 0) (H 1) (H 2)
      B (C - B) (-C) (n 0) (n 1) (n 2)
      hsigma hbalance₁ hbalance₂ hbalance₃
      (hcontact 0) (hcontact 1) (hcontact 2)
  have hweighted := weighted_contact_sum_ge_two
    (lambda 0) (lambda 1) (lambda 2) (H 0) (H 1) (H 2)
    (hlambda 0) (hlambda 1) (hlambda 2)
    (hH 0) (hH 1) (hH 2) hlambda_sum
  linarith

theorem reciprocal_area_ge_one_of_nonpositive_sine
    (sigma : ℝ) (B C : Point) (n : Fin 3 → Point) (H lambda : Fin 3 → ℝ)
    (hsigma : sigma ^ 2 = 1)
    (hn : ∀ i, ‖n i‖ = (1 : ℝ))
    (hlambda : ∀ i, 0 ≤ lambda i)
    (hH : ∀ i, 1 ≤ H i)
    (hcontact : ∀ i, inner ℝ (centerEdge B C i) (n i) = H i)
    (hbalance₁ :
      B = quarterTurn sigma (lambda 2 • n 2 - lambda 1 • n 1))
    (hbalance₂ :
      C - B = quarterTurn sigma (lambda 0 • n 0 - lambda 2 • n 2))
    (hbalance₃ :
      -C = quarterTurn sigma (lambda 1 • n 1 - lambda 0 • n 0))
    (hnonpos :
      sigma * planarDet (n 0) (n 1) ≤ 0 ∨
      sigma * planarDet (n 1) (n 2) ≤ 0 ∨
      sigma * planarDet (n 2) (n 0) ≤ 0) :
    1 ≤ sigma * planarDet B (C - B) := by
  obtain ⟨hsystem, _heuler⟩ :=
    force_balance_scalar_system_and_euler
      sigma (lambda 0) (lambda 1) (lambda 2)
      (H 0) (H 1) (H 2)
      B (C - B) (-C) (n 0) (n 1) (n 2)
      hsigma hbalance₁ hbalance₂ hbalance₃
      (hcontact 0) (hcontact 1) (hcontact 2)
  have hsum := multiplier_sum_ge_two_of_nonpositive_sine
    (lambda 0) (lambda 1) (lambda 2)
    (H 0) (H 1) (H 2)
    (sigma * planarDet (n 0) (n 1))
    (sigma * planarDet (n 1) (n 2))
    (sigma * planarDet (n 2) (n 0))
    (hlambda 0) (hlambda 1) (hlambda 2)
    (hH 0) (hH 1) (hH 2)
    (oriented_planarDet_le_one sigma (n 0) (n 1) hsigma (hn 0) (hn 1))
    (oriented_planarDet_le_one sigma (n 1) (n 2) hsigma (hn 1) (hn 2))
    (oriented_planarDet_le_one sigma (n 2) (n 0) hsigma (hn 2) (hn 0))
    hnonpos hsystem
  exact reciprocal_area_ge_one_of_lambda_sum sigma B C n H lambda hsigma
    hlambda hH hcontact hbalance₁ hbalance₂ hbalance₃ hsum

end CenterAreaLemma.Reciprocal
end

-- from CenterAreaLemma/Reciprocal/OwnerConclusion.lean
noncomputable section
open Module
open scoped EuclideanGeometry
namespace CenterAreaLemma.Reciprocal
theorem abs_planarDet_eq_oriented
    {sigma : ℝ} {u v : Point}
    (hsigma : sigma ^ 2 = 1)
    (hpos : 0 < sigma * planarDet u v) :
    |planarDet u v| = sigma * planarDet u v := by
  rcases sq_eq_one_iff.mp hsigma with hsigma_one | hsigma_neg
  · rw [hsigma_one, one_mul] at hpos ⊢
    exact abs_of_pos hpos
  · rw [hsigma_neg, neg_one_mul] at hpos ⊢
    exact abs_of_neg (by linarith)

theorem frameThreshold_swap (F G : Frame) (n : Point) :
    frameThreshold G F n = frameThreshold F G n := by
  simp only [frameThreshold]
  ring

theorem frameThreshold_swap_neg (F G : Frame) (n : Point) :
    frameThreshold G F (-n) = frameThreshold F G n := by
  rw [frameThreshold_neg, frameThreshold_swap]

theorem SineSystem.rotate
    {l0 l1 l2 H0 H1 H2 s0 s1 s2 : ℝ}
    (h : SineSystem l0 l1 l2 H0 H1 H2 s0 s1 s2) :
    SineSystem l1 l2 l0 H1 H2 H0 s1 s2 s0 := by
  rcases h with ⟨h0, h1, h2⟩
  exact ⟨h1, h2, h0⟩

theorem SineSystem.reverse
    {l0 l1 l2 H0 H1 H2 s0 s1 s2 : ℝ}
    (h : SineSystem l0 l1 l2 H0 H1 H2 s0 s1 s2) :
    SineSystem l2 l1 l0 H2 H1 H0 s1 s0 s2 := by
  rcases h with ⟨h0, h1, h2⟩
  exact ⟨by simpa [add_comm] using h2,
    by simpa [add_comm] using h1,
    by simpa [add_comm] using h0⟩

private theorem oriented_planarDet_reverse (sigma : ℝ) (u v : Point) :
    (-sigma) * planarDet (-v) (-u) = sigma * planarDet u v := by
  rw [planarDet_neg_left, planarDet_neg_right, planarDet_swap]
  ring

private theorem weighted_sum_ge_two_of_cyclic_owner_system
    {F0 F1 F2 : Frame} {n0 n1 n2 : Point}
    {sigma l0 l1 l2 H0 H1 H2 : ℝ}
    (hn0 : F0.IsAxis n0)
    (hn1 : F1.IsAxis n1)
    (hn2 : F2.IsAxis n2)
    (hsigma : sigma ^ 2 = 1)
    (hs0 : 0 < sigma * planarDet n0 n1)
    (hs1 : 0 < sigma * planarDet n1 n2)
    (hs2 : 0 < sigma * planarDet n2 n0)
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2)
    (hsystem : SineSystem l0 l1 l2 H0 H1 H2
      (sigma * planarDet n0 n1)
      (sigma * planarDet n1 n2)
      (sigma * planarDet n2 n0))
    (hH0 : H0 = frameThreshold F0 F1 n0)
    (hH1 : H1 = frameThreshold F1 F2 n1)
    (hH2 : H2 = frameThreshold F2 F0 n2) :
    2 ≤ H0 * l0 + H1 * l1 + H2 * l2 := by
  have hthreshold0 :
      H0 = (1 + |inner ℝ n0 n1| + sigma * planarDet n0 n1) / 2 := by
    rw [hH0, frameThreshold_eq_of_left_axis hn0 hn1,
      abs_planarDet_eq_oriented hsigma hs0]
  have hthreshold1 :
      H1 = (1 + |inner ℝ n1 n2| + sigma * planarDet n1 n2) / 2 := by
    rw [hH1, frameThreshold_eq_of_left_axis hn1 hn2,
      abs_planarDet_eq_oriented hsigma hs1]
  have hthreshold2 :
      H2 = (1 + |inner ℝ n2 n0| + sigma * planarDet n2 n0) / 2 := by
    rw [hH2, frameThreshold_eq_of_left_axis hn2 hn0,
      abs_planarDet_eq_oriented hsigma hs2]
  have hlambda_sum := lambda_sum_ge_two_of_cyclic_normal_system
    hn0.norm_eq_one hn1.norm_eq_one hn2.norm_eq_one hsigma
    hs0 hs1 hs2 hsystem hthreshold0 hthreshold1 hthreshold2
  have hweighted := weighted_contact_sum_ge_two
    l0 l1 l2 H0 H1 H2 hl0 hl1 hl2
    (by rw [hH0]; exact one_le_frameThreshold F0 F1 n0 hn0.norm_eq_one)
    (by rw [hH1]; exact one_le_frameThreshold F1 F2 n1 hn1.norm_eq_one)
    (by rw [hH2]; exact one_le_frameThreshold F2 F0 n2 hn2.norm_eq_one)
    hlambda_sum
  nlinarith

theorem weighted_sum_ge_two_of_owned_branches
    (A B C : Frame)
    (b0 : OwnedBranch A B) (b1 : OwnedBranch B C) (b2 : OwnedBranch C A)
    {sigma l0 l1 l2 : ℝ}
    (hsigma : sigma ^ 2 = 1)
    (hs0 : 0 < sigma * planarDet b0.normal b1.normal)
    (hs1 : 0 < sigma * planarDet b1.normal b2.normal)
    (hs2 : 0 < sigma * planarDet b2.normal b0.normal)
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2)
    (hsystem : SineSystem l0 l1 l2
      (frameThreshold A B b0.normal)
      (frameThreshold B C b1.normal)
      (frameThreshold C A b2.normal)
      (sigma * planarDet b0.normal b1.normal)
      (sigma * planarDet b1.normal b2.normal)
      (sigma * planarDet b2.normal b0.normal)) :
    2 ≤ frameThreshold A B b0.normal * l0 +
      frameThreshold B C b1.normal * l1 +
        frameThreshold C A b2.normal * l2 := by
  cases howner0 : b0.owner <;>
    cases howner1 : b1.owner <;>
      cases howner2 : b2.owner
  ·
    have hn0 : A.IsAxis b0.normal := by
      simpa [howner0] using b0.normal_owner
    have hn1 : B.IsAxis b1.normal := by
      simpa [howner1] using b1.normal_owner
    have hn2 : C.IsAxis b2.normal := by
      simpa [howner2] using b2.normal_owner
    exact weighted_sum_ge_two_of_cyclic_owner_system
      hn0 hn1 hn2 hsigma hs0 hs1 hs2 hl0 hl1 hl2 hsystem rfl rfl rfl
  ·
    have hn0 : A.IsAxis b0.normal := by
      simpa [howner0] using b0.normal_owner
    have hn1 : B.IsAxis b1.normal := by
      simpa [howner1] using b1.normal_owner
    have hn2 : A.IsAxis b2.normal := by
      simpa [howner2] using b2.normal_owner
    exact weighted_sum_ge_two_of_transitive_owner_system
      hn0 hn1 hn2 hsigma hs0 hs1 hs2 hl0 hl1 hl2 hsystem rfl rfl rfl
  ·
    have hn0 : A.IsAxis b0.normal := by
      simpa [howner0] using b0.normal_owner
    have hn1 : C.IsAxis b1.normal := by
      simpa [howner1] using b1.normal_owner
    have hn2 : C.IsAxis b2.normal := by
      simpa [howner2] using b2.normal_owner
    have h := weighted_sum_ge_two_of_transitive_owner_system
      hn2 hn0 hn1 hsigma hs2 hs0 hs1 hl2 hl0 hl1
      hsystem.rotate.rotate rfl rfl rfl
    nlinarith
  ·
    have hn0 : A.IsAxis b0.normal := by
      simpa [howner0] using b0.normal_owner
    have hn1 : C.IsAxis b1.normal := by
      simpa [howner1] using b1.normal_owner
    have hn2 : A.IsAxis b2.normal := by
      simpa [howner2] using b2.normal_owner
    have hsigma' : (-sigma) ^ 2 = 1 := by nlinarith
    have hs0' : 0 < (-sigma) * planarDet (-b2.normal) (-b1.normal) := by
      rw [oriented_planarDet_reverse]
      exact hs1
    have hs1' : 0 < (-sigma) * planarDet (-b1.normal) (-b0.normal) := by
      rw [oriented_planarDet_reverse]
      exact hs0
    have hs2' : 0 < (-sigma) * planarDet (-b0.normal) (-b2.normal) := by
      rw [oriented_planarDet_reverse]
      exact hs2
    have hsystem' : SineSystem l2 l1 l0
        (frameThreshold C A b2.normal)
        (frameThreshold B C b1.normal)
        (frameThreshold A B b0.normal)
        ((-sigma) * planarDet (-b2.normal) (-b1.normal))
        ((-sigma) * planarDet (-b1.normal) (-b0.normal))
        ((-sigma) * planarDet (-b0.normal) (-b2.normal)) := by
      simpa only [oriented_planarDet_reverse] using hsystem.reverse
    have h := weighted_sum_ge_two_of_transitive_owner_system
      hn2.neg hn1.neg hn0.neg hsigma' hs0' hs1' hs2'
      hl2 hl1 hl0 hsystem'
      (frameThreshold_swap_neg C A b2.normal).symm
      (frameThreshold_swap_neg B C b1.normal).symm
      (frameThreshold_swap_neg A B b0.normal).symm
    nlinarith
  ·
    have hn0 : B.IsAxis b0.normal := by
      simpa [howner0] using b0.normal_owner
    have hn1 : B.IsAxis b1.normal := by
      simpa [howner1] using b1.normal_owner
    have hn2 : C.IsAxis b2.normal := by
      simpa [howner2] using b2.normal_owner
    have h := weighted_sum_ge_two_of_transitive_owner_system
      hn1 hn2 hn0 hsigma hs1 hs2 hs0 hl1 hl2 hl0
      hsystem.rotate rfl rfl rfl
    nlinarith
  ·
    have hn0 : B.IsAxis b0.normal := by
      simpa [howner0] using b0.normal_owner
    have hn1 : B.IsAxis b1.normal := by
      simpa [howner1] using b1.normal_owner
    have hn2 : A.IsAxis b2.normal := by
      simpa [howner2] using b2.normal_owner
    have hsigma' : (-sigma) ^ 2 = 1 := by nlinarith
    have hs0' : 0 < (-sigma) * planarDet (-b0.normal) (-b2.normal) := by
      rw [oriented_planarDet_reverse]
      exact hs2
    have hs1' : 0 < (-sigma) * planarDet (-b2.normal) (-b1.normal) := by
      rw [oriented_planarDet_reverse]
      exact hs1
    have hs2' : 0 < (-sigma) * planarDet (-b1.normal) (-b0.normal) := by
      rw [oriented_planarDet_reverse]
      exact hs0
    have hsystem' : SineSystem l0 l2 l1
        (frameThreshold A B b0.normal)
        (frameThreshold C A b2.normal)
        (frameThreshold B C b1.normal)
        ((-sigma) * planarDet (-b0.normal) (-b2.normal))
        ((-sigma) * planarDet (-b2.normal) (-b1.normal))
        ((-sigma) * planarDet (-b1.normal) (-b0.normal)) := by
      simpa only [oriented_planarDet_reverse] using hsystem.reverse.rotate.rotate
    have h := weighted_sum_ge_two_of_transitive_owner_system
      hn0.neg hn2.neg hn1.neg hsigma' hs0' hs1' hs2'
      hl0 hl2 hl1 hsystem'
      (frameThreshold_swap_neg A B b0.normal).symm
      (frameThreshold_swap_neg C A b2.normal).symm
      (frameThreshold_swap_neg B C b1.normal).symm
    nlinarith
  ·
    have hn0 : B.IsAxis b0.normal := by
      simpa [howner0] using b0.normal_owner
    have hn1 : C.IsAxis b1.normal := by
      simpa [howner1] using b1.normal_owner
    have hn2 : C.IsAxis b2.normal := by
      simpa [howner2] using b2.normal_owner
    have hsigma' : (-sigma) ^ 2 = 1 := by nlinarith
    have hs0' : 0 < (-sigma) * planarDet (-b1.normal) (-b0.normal) := by
      rw [oriented_planarDet_reverse]
      exact hs0
    have hs1' : 0 < (-sigma) * planarDet (-b0.normal) (-b2.normal) := by
      rw [oriented_planarDet_reverse]
      exact hs2
    have hs2' : 0 < (-sigma) * planarDet (-b2.normal) (-b1.normal) := by
      rw [oriented_planarDet_reverse]
      exact hs1
    have hsystem' : SineSystem l1 l0 l2
        (frameThreshold B C b1.normal)
        (frameThreshold A B b0.normal)
        (frameThreshold C A b2.normal)
        ((-sigma) * planarDet (-b1.normal) (-b0.normal))
        ((-sigma) * planarDet (-b0.normal) (-b2.normal))
        ((-sigma) * planarDet (-b2.normal) (-b1.normal)) := by
      simpa only [oriented_planarDet_reverse] using hsystem.reverse.rotate
    have h := weighted_sum_ge_two_of_transitive_owner_system
      hn1.neg hn0.neg hn2.neg hsigma' hs0' hs1' hs2'
      hl1 hl0 hl2 hsystem'
      (frameThreshold_swap_neg B C b1.normal).symm
      (frameThreshold_swap_neg A B b0.normal).symm
      (frameThreshold_swap_neg C A b2.normal).symm
    nlinarith
  ·
    have hn0 : B.IsAxis b0.normal := by
      simpa [howner0] using b0.normal_owner
    have hn1 : C.IsAxis b1.normal := by
      simpa [howner1] using b1.normal_owner
    have hn2 : A.IsAxis b2.normal := by
      simpa [howner2] using b2.normal_owner
    have hsigma' : (-sigma) ^ 2 = 1 := by nlinarith
    have hs0' : 0 < (-sigma) * planarDet (-b2.normal) (-b1.normal) := by
      rw [oriented_planarDet_reverse]
      exact hs1
    have hs1' : 0 < (-sigma) * planarDet (-b1.normal) (-b0.normal) := by
      rw [oriented_planarDet_reverse]
      exact hs0
    have hs2' : 0 < (-sigma) * planarDet (-b0.normal) (-b2.normal) := by
      rw [oriented_planarDet_reverse]
      exact hs2
    have hsystem' : SineSystem l2 l1 l0
        (frameThreshold C A b2.normal)
        (frameThreshold B C b1.normal)
        (frameThreshold A B b0.normal)
        ((-sigma) * planarDet (-b2.normal) (-b1.normal))
        ((-sigma) * planarDet (-b1.normal) (-b0.normal))
        ((-sigma) * planarDet (-b0.normal) (-b2.normal)) := by
      simpa only [oriented_planarDet_reverse] using hsystem.reverse
    have h := weighted_sum_ge_two_of_cyclic_owner_system
      hn2.neg hn1.neg hn0.neg hsigma' hs0' hs1' hs2'
      hl2 hl1 hl0 hsystem'
      (frameThreshold_swap_neg C A b2.normal).symm
      (frameThreshold_swap_neg B C b1.normal).symm
      (frameThreshold_swap_neg A B b0.normal).symm
    nlinarith

end CenterAreaLemma.Reciprocal
end

-- from CenterAreaLemma/Reciprocal/Normalization.lean
noncomputable section
open Module
open scoped EuclideanGeometry
namespace CenterAreaLemma.Reciprocal
theorem signedDoubleArea_eq_planarDet_sub (A B C : Point) :
    signedDoubleArea A B C = planarDet (B - A) (C - A) := by
  simp [signedDoubleArea, planarDet, xCoord, heightAboveXAxis]

theorem nonObtuseTriangle_translate_first (A B C : Point) :
    NonObtuseTriangle A B C ↔
      NonObtuseTriangle origin (B - A) (C - A) := by
  simp only [NonObtuseTriangle]
  simp [origin, dist_eq_norm]

theorem signedDoubleArea_swap_last (A B C : Point) :
    signedDoubleArea A C B = -signedDoubleArea A B C := by
  rw [signedDoubleArea_eq_planarDet_sub, signedDoubleArea_eq_planarDet_sub,
    planarDet_swap]

end CenterAreaLemma.Reciprocal
end

-- from CenterAreaLemma/Reciprocal/Preparation.lean
noncomputable section
open Set Module
open scoped EuclideanGeometry
namespace CenterAreaLemma.Reciprocal
structure PreparedMinimum where
  F0 : Frame
  F1 : Frame
  F2 : Frame
  b0 : OwnedBranch F0 F1
  b1 : OwnedBranch F1 F2
  b2 : OwnedBranch F2 F0
  D0 : ℝ
  minimum : FixedBranchMinimum
    b0.normal b1.normal b2.normal
    (frameThreshold F0 F1 b0.normal)
    (frameThreshold F1 F2 b1.normal)
    (frameThreshold F2 F0 b2.normal)
    D0

theorem exists_preparedMinimum
    (S0 S1 S2 : UnitSquare)
    (hdisj : PairwiseInteriorDisjoint S0 S1 S2)
    (hnonobtuse : NonObtuseTriangle S0.center S1.center S2.center)
    (harea_pos : 0 < signedDoubleArea S0.center S1.center S2.center)
    (harea_lt : signedDoubleArea S0.center S1.center S2.center < 1) :
    Nonempty PreparedMinimum := by
  obtain ⟨F0, hF0⟩ := UnitSquare.exists_frame S0
  obtain ⟨F1, hF1⟩ := UnitSquare.exists_frame S1
  obtain ⟨F2, hF2⟩ := UnitSquare.exists_frame S2
  obtain ⟨b0, hb0⟩ := exists_ownedBranch_of_disjoint
    S0 S1 F0 F1 hF0 hF1 hdisj.1
  obtain ⟨b1, hb1⟩ := exists_ownedBranch_of_disjoint
    S1 S2 F1 F2 hF1 hF2 hdisj.2.2
  obtain ⟨b2, hb2⟩ := exists_ownedBranch_of_disjoint
    S2 S0 F2 F0 hF2 hF0 hdisj.2.1.symm
  let B0 : Point := S1.center - S0.center
  let C0 : Point := S2.center - S0.center
  have hconstraints : FixedBranchConstraints
      b0.normal b1.normal b2.normal
      (frameThreshold F0 F1 b0.normal)
      (frameThreshold F1 F2 b1.normal)
      (frameThreshold F2 F0 b2.normal) B0 C0 := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [OwnedBranch.Holds, B0] using hb0
    · have hdiff : C0 - B0 = S2.center - S1.center := by
        dsimp [B0, C0]
        module
      simpa [OwnedBranch.Holds, hdiff] using hb1
    · have hneg : -C0 = S0.center - S2.center := by
        dsimp [C0]
        module
      simpa [OwnedBranch.Holds, hneg] using hb2
  have hnonobtuse0 : NonObtuseTriangle origin B0 C0 := by
    exact (nonObtuseTriangle_translate_first
      S0.center S1.center S2.center).mp hnonobtuse
  have harea_eq :
      signedDoubleArea origin B0 C0 =
        signedDoubleArea S0.center S1.center S2.center := by
    rw [signedDoubleArea_eq_planarDet_sub,
      signedDoubleArea_eq_planarDet_sub]
    simp [origin, B0, C0]
  have hminimum := exists_fixedBranchMinimum
    b0.normal b1.normal b2.normal
    (frameThreshold F0 F1 b0.normal)
    (frameThreshold F1 F2 b1.normal)
    (frameThreshold F2 F0 b2.normal)
    B0 C0 b0.normal_norm b1.normal_norm b2.normal_norm
    b0.threshold_ge_one b1.threshold_ge_one b2.threshold_ge_one
    hconstraints hnonobtuse0
    (by rw [harea_eq]; exact harea_pos)
    (by rw [harea_eq]; exact harea_lt)
  exact hminimum.map fun minimum ↦
    { F0 := F0
      F1 := F1
      F2 := F2
      b0 := b0
      b1 := b1
      b2 := b2
      D0 := signedDoubleArea origin B0 C0
      minimum := minimum }

end CenterAreaLemma.Reciprocal
end

-- from CenterAreaLemma/Reciprocal/OrientedProof.lean
noncomputable section
open Set Module
open scoped EuclideanGeometry
namespace CenterAreaLemma.Reciprocal
theorem no_positive_subcritical_configuration
    (S0 S1 S2 : UnitSquare)
    (hdisj : PairwiseInteriorDisjoint S0 S1 S2)
    (hnonobtuse : NonObtuseTriangle S0.center S1.center S2.center)
    (harea_pos : 0 < signedDoubleArea S0.center S1.center S2.center)
    (harea_lt : signedDoubleArea S0.center S1.center S2.center < 1) :
    False := by
  obtain ⟨p⟩ := exists_preparedMinimum
    S0 S1 S2 hdisj hnonobtuse harea_pos harea_lt
  let n : Fin 3 → Point := fun
    | 0 => p.b0.normal
    | 1 => p.b1.normal
    | 2 => p.b2.normal
  let H : Fin 3 → ℝ := fun
    | 0 => frameThreshold p.F0 p.F1 p.b0.normal
    | 1 => frameThreshold p.F1 p.F2 p.b1.normal
    | 2 => frameThreshold p.F2 p.F0 p.b2.normal
  let m := p.minimum
  have hn : ∀ i, ‖n i‖ = (1 : ℝ) := by
    intro i
    fin_cases i
    · exact p.b0.normal_norm
    · exact p.b1.normal_norm
    · exact p.b2.normal_norm
  have hH : ∀ i, 1 ≤ H i := by
    intro i
    fin_cases i
    · exact p.b0.threshold_ge_one
    · exact p.b1.threshold_ge_one
    · exact p.b2.threshold_ge_one
  have hcontact_raw := m.completeContact
    p.b0.normal_norm p.b1.normal_norm p.b2.normal_norm
    p.b0.threshold_ge_one p.b1.threshold_ge_one p.b2.threshold_ge_one
  have hcontact : ∀ i, inner ℝ (centerEdge m.B m.C i) (n i) = H i := by
    intro i
    fin_cases i
    · simpa [n, H, centerEdge] using hcontact_raw.1
    · simpa [n, H, centerEdge] using hcontact_raw.2.1
    · simpa [n, H, centerEdge] using hcontact_raw.2.2
  have hactive : ActiveFirstOrder 1 m.B m.C n H := by
    simpa [n, H] using m.activeFirstOrder
  have hfirst : ∀ v : CenterPair,
      (∀ i, 0 ≤ inner ℝ (contactGenerator n i) v) →
        0 ≤ inner ℝ (areaGradient 1 m.B m.C) v := by
    intro v hv
    apply hactive v
    intro i _hi
    exact hv i
  have hHpos : ∀ i, 0 < H i := fun i => lt_of_lt_of_le (by norm_num) (hH i)
  obtain ⟨lambda, hlambda, hbalance0, hbalance1, hbalance2⟩ :=
    exists_reciprocal_forces_of_firstOrder
      1 m.B m.C n H (by norm_num) hHpos hcontact hfirst
  obtain ⟨hsystem, heuler⟩ :=
    force_balance_scalar_system_and_euler
      1 (lambda 0) (lambda 1) (lambda 2)
      (H 0) (H 1) (H 2)
      m.B (m.C - m.B) (-m.C) (n 0) (n 1) (n 2)
      (by norm_num) hbalance0 hbalance1 hbalance2
      (hcontact 0) (hcontact 1) (hcontact 2)
  have harea_edge :
      signedDoubleArea origin m.B m.C = planarDet m.B (m.C - m.B) := by
    calc
      signedDoubleArea origin m.B m.C =
          planarDet (m.B - origin) (m.C - origin) :=
        signedDoubleArea_eq_planarDet_sub origin m.B m.C
      _ = planarDet m.B m.C := by simp [origin]
      _ = planarDet m.B (m.C - m.B) := by
        rw [planarDet_sub_right, planarDet_self, sub_zero]
  have finish_nonpositive
      (hsign :
        1 * planarDet (n 0) (n 1) ≤ 0 ∨
        1 * planarDet (n 1) (n 2) ≤ 0 ∨
        1 * planarDet (n 2) (n 0) ≤ 0) : False := by
    have hge := reciprocal_area_ge_one_of_nonpositive_sine
      1 m.B m.C n H lambda (by norm_num) hn hlambda hH hcontact
      hbalance0 hbalance1 hbalance2 hsign
    rw [← harea_edge] at hge
    linarith [m.area_lt_one]
  by_cases hs0 : 0 < planarDet (n 0) (n 1)
  · by_cases hs1 : 0 < planarDet (n 1) (n 2)
    · by_cases hs2 : 0 < planarDet (n 2) (n 0)
      · have hsystem' : SineSystem (lambda 0) (lambda 1) (lambda 2)
            (frameThreshold p.F0 p.F1 p.b0.normal)
            (frameThreshold p.F1 p.F2 p.b1.normal)
            (frameThreshold p.F2 p.F0 p.b2.normal)
            (1 * planarDet p.b0.normal p.b1.normal)
            (1 * planarDet p.b1.normal p.b2.normal)
            (1 * planarDet p.b2.normal p.b0.normal) := by
          simpa [n, H] using hsystem
        have hweighted := weighted_sum_ge_two_of_owned_branches
          p.F0 p.F1 p.F2 p.b0 p.b1 p.b2
          (sigma := 1) (l0 := lambda 0) (l1 := lambda 1) (l2 := lambda 2)
          (by norm_num) (by simpa [n] using hs0) (by simpa [n] using hs1)
          (by simpa [n] using hs2) (hlambda 0) (hlambda 1) (hlambda 2)
          hsystem'
        have hge : 1 ≤ planarDet m.B (m.C - m.B) := by
          dsimp [H] at heuler
          nlinarith
        rw [← harea_edge] at hge
        linarith [m.area_lt_one]
      · apply finish_nonpositive
        exact Or.inr (Or.inr (by simpa using le_of_not_gt hs2))
    · apply finish_nonpositive
      exact Or.inr (Or.inl (by simpa using le_of_not_gt hs1))
  · apply finish_nonpositive
    exact Or.inl (by simpa using le_of_not_gt hs0)

end CenterAreaLemma.Reciprocal
end

-- from CenterAreaLemma/Reciprocal/SignReduction.lean
noncomputable section
open Set Module
open scoped EuclideanGeometry
namespace CenterAreaLemma.Reciprocal
theorem signedDoubleArea_ne_zero_of_pairwise_disjoint_nonObtuse
    (S_A S_B S_C : UnitSquare)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle S_A.center S_B.center S_C.center) :
    signedDoubleArea S_A.center S_B.center S_C.center ≠ 0 := by
  have hAB : 1 ≤ dist S_A.center S_B.center :=
    disjoint_unit_squares_center_distance_ge_one S_A S_B hdisj.1
  have hAC : 1 ≤ dist S_A.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_A S_C hdisj.2.1
  have hBC : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  let B : Point := S_B.center - S_A.center
  let C : Point := S_C.center - S_A.center
  have hB : 1 ≤ dist origin B := by
    simpa [B, origin, dist_eq_norm, norm_sub_rev] using hAB
  have hC : 1 ≤ dist origin C := by
    simpa [C, origin, dist_eq_norm, norm_sub_rev] using hAC
  have hBC' : 1 ≤ dist B C := by
    rw [show dist B C = dist S_B.center S_C.center by
      exact dist_sub_right S_B.center S_C.center S_A.center]
    exact hBC
  have hnonobtuse' : NonObtuseTriangle origin B C :=
    (nonObtuseTriangle_translate_first S_A.center S_B.center S_C.center).mp hnonobtuse
  have hside_bound :=
    (side_sq_le_two_signedDoubleArea_sq ⟨hB, hBC', hC⟩ hnonobtuse').1
  have harea :
      signedDoubleArea origin B C =
        signedDoubleArea S_A.center S_B.center S_C.center := by
    simp [B, C, signedDoubleArea_eq_planarDet_sub, origin]
  intro hzero
  rw [harea, hzero] at hside_bound
  norm_num only [zero_pow, mul_zero] at hside_bound
  nlinarith [sq_nonneg (dist origin B - 1)]

theorem triangleArea_ge_half_of_positive_subcritical_impossible
    (himpossible : ∀ S_A S_B S_C : UnitSquare,
      PairwiseInteriorDisjoint S_A S_B S_C →
      NonObtuseTriangle S_A.center S_B.center S_C.center →
      0 < signedDoubleArea S_A.center S_B.center S_C.center →
      signedDoubleArea S_A.center S_B.center S_C.center < 1 → False)
    (S_A S_B S_C : UnitSquare)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle S_A.center S_B.center S_C.center) :
    triangleArea S_A.center S_B.center S_C.center ≥ (1 / 2 : ℝ) := by
  let D : ℝ := signedDoubleArea S_A.center S_B.center S_C.center
  have hD_ne : D ≠ 0 :=
    signedDoubleArea_ne_zero_of_pairwise_disjoint_nonObtuse
      S_A S_B S_C hdisj hnonobtuse
  by_contra hnot
  have harea_lt :
      triangleArea S_A.center S_B.center S_C.center < (1 / 2 : ℝ) :=
    lt_of_not_ge hnot
  have habs_lt : |D| < 1 := by
    dsimp [triangleArea, D] at harea_lt ⊢
    linarith
  by_cases hD_pos : 0 < D
  · apply himpossible S_A S_B S_C hdisj hnonobtuse hD_pos
    exact lt_of_le_of_lt (le_abs_self D) habs_lt
  · have hD_neg : D < 0 := lt_of_le_of_ne (le_of_not_gt hD_pos) hD_ne
    have hdisj_swapped : PairwiseInteriorDisjoint S_A S_C S_B :=
      ⟨hdisj.2.1, hdisj.1, hdisj.2.2.symm⟩
    have hnonobtuse_swapped :
        NonObtuseTriangle S_A.center S_C.center S_B.center :=
      nonObtuse_swap S_A.center S_B.center S_C.center hnonobtuse
    have hswapped_pos :
        0 < signedDoubleArea S_A.center S_C.center S_B.center := by
      rw [signedDoubleArea_swap_last]
      simpa [D] using neg_pos.mpr hD_neg
    have hswapped_lt :
        signedDoubleArea S_A.center S_C.center S_B.center < 1 := by
      rw [signedDoubleArea_swap_last]
      rw [abs_of_neg hD_neg] at habs_lt
      simpa [D] using habs_lt
    exact himpossible S_A S_C S_B hdisj_swapped hnonobtuse_swapped
      hswapped_pos hswapped_lt

end CenterAreaLemma.Reciprocal
end

-- from CenterAreaLemma/Reciprocal/Proof.lean
noncomputable section
open Set Module
open scoped EuclideanGeometry
namespace CenterAreaLemma.Reciprocal
theorem center_area_lemma_reciprocal_centers
    (S_A S_B S_C : UnitSquare)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle S_A.center S_B.center S_C.center) :
    triangleArea S_A.center S_B.center S_C.center ≥ (1 / 2 : ℝ) := by
  apply triangleArea_ge_half_of_positive_subcritical_impossible
    no_positive_subcritical_configuration S_A S_B S_C hdisj hnonobtuse

theorem center_area_lemma_reciprocal
    (S_A S_B S_C : UnitSquare)
    (A B C : Point)
    (hA : S_A.center = A)
    (hB : S_B.center = B)
    (hC : S_C.center = C)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle A B C) :
    triangleArea A B C ≥ (1 / 2 : ℝ) := by
  have hnonobtuse' :
      NonObtuseTriangle S_A.center S_B.center S_C.center := by
    simpa [hA, hB, hC] using hnonobtuse
  have hmain := center_area_lemma_reciprocal_centers
    S_A S_B S_C hdisj hnonobtuse'
  simpa [hA, hB, hC] using hmain

end CenterAreaLemma.Reciprocal
end


namespace OMA.P_mo_512731

open CenterAreaLemma

theorem pt0 (x y : ℝ) : point x y 0 = x := by simp [point]

theorem pt1 (x y : ℝ) : point x y 1 = y := by simp [point]

theorem sub_app (X Y : Point) (i : Fin 2) : (X - Y) i = X i - Y i := by simp

theorem inner_pt (X : Point) (a b u v : ℝ) :
    inner ℝ (X - point a b) (point u v) = (X 0 - a) * u + (X 1 - b) * v := by
  rw [inner_eq_coords]
  simp only [xCoord, heightAboveXAxis, sub_app, pt0, pt1]

theorem norm_pt (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : ‖point a b‖ = 1 := by
  have h1 : ‖point a b‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_coords]
    simp only [xCoord, heightAboveXAxis, pt0, pt1]
    linear_combination h
  have h2 := norm_nonneg (point a b)
  nlinarith

theorem dist_sq_pt (a b c d : ℝ) :
    dist (point a b) (point c d) ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_eq_coords]
  simp only [xCoord, heightAboveXAxis, sub_app, pt0, pt1]
  ring

theorem strict_of_interior {S : Set Point} {c u : Point} (hu : ‖u‖ = 1)
    (hS : ∀ Y ∈ S, |inner ℝ (Y - c) u| ≤ 1 / 2) {X : Point} (hX : X ∈ interior S) :
    |inner ℝ (X - c) u| < 1 / 2 := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hX
  obtain ⟨ε, hε, hball⟩ := hX
  have hδ : ∀ s : ℝ, |s| < ε → |inner ℝ (X - c) u + s| ≤ 1 / 2 := by
    intro s hs
    have hmem : X + s • u ∈ Metric.ball X ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
        Real.norm_eq_abs]
      exact hs
    have hle := hS _ (hball hmem)
    have heq : inner ℝ (X + s • u - c) u = inner ℝ (X - c) u + s := by
      rw [show X + s • u - c = (X - c) + s • u by abel, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu]
      ring
    rwa [heq] at hle
  have h1 := hδ (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)
  have h2 := hδ (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  rw [abs_le] at h1 h2
  rw [abs_lt]
  constructor <;> linarith

/-- The open square of the statement. -/
def Iset (c : ℝ × ℝ) (t : ℝ) : Set (ℝ × ℝ) :=
  {p | |(p.1 - c.1) * Real.cos t + (p.2 - c.2) * Real.sin t| < 1 / 2 ∧
    |(p.2 - c.2) * Real.cos t - (p.1 - c.1) * Real.sin t| < 1 / 2}

theorem isUnitSquare_of (c : ℝ × ℝ) (t : ℝ) :
    IsUnitSquare
      {X : Point | |inner ℝ (X - point c.1 c.2) (point (Real.cos t) (Real.sin t))| ≤ 1 / 2 ∧
        |inner ℝ (X - point c.1 c.2) (point (-Real.sin t) (Real.cos t))| ≤ 1 / 2}
      (point c.1 c.2) := by
  refine ⟨point (Real.cos t) (Real.sin t), point (-Real.sin t) (Real.cos t), ?_, ?_, ?_, rfl⟩
  · exact norm_pt _ _ (by rw [add_comm]; exact Real.sin_sq_add_cos_sq t)
  · exact norm_pt _ _ (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq t)
  · rw [inner_eq_coords]
    simp only [xCoord, heightAboveXAxis, pt0, pt1]
    ring

/-- The closed square with centre `c` and angle `t`. -/
noncomputable def sq (c : ℝ × ℝ) (t : ℝ) : UnitSquare where
  carrier :=
    {X : Point | |inner ℝ (X - point c.1 c.2) (point (Real.cos t) (Real.sin t))| ≤ 1 / 2 ∧
      |inner ℝ (X - point c.1 c.2) (point (-Real.sin t) (Real.cos t))| ≤ 1 / 2}
  center := point c.1 c.2
  isUnitSquare := isUnitSquare_of c t

theorem mem_Iset_of_interior (c : ℝ × ℝ) (t : ℝ) (X : Point)
    (hX : X ∈ interior (sq c t).carrier) : ((X 0, X 1) : ℝ × ℝ) ∈ Iset c t := by
  have a1 := strict_of_interior (S := (sq c t).carrier) (c := point c.1 c.2)
    (u := point (Real.cos t) (Real.sin t))
    (norm_pt _ _ (by rw [add_comm]; exact Real.sin_sq_add_cos_sq t)) (fun Y hY => hY.1) hX
  have a2 := strict_of_interior (S := (sq c t).carrier) (c := point c.1 c.2)
    (u := point (-Real.sin t) (Real.cos t))
    (norm_pt _ _ (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq t)) (fun Y hY => hY.2) hX
  rw [inner_pt] at a1 a2
  refine ⟨a1, ?_⟩
  have e : (X 1 - c.2) * Real.cos t - (X 0 - c.1) * Real.sin t =
      (X 0 - c.1) * -Real.sin t + (X 1 - c.2) * Real.cos t := by ring
  show |(X 1 - c.2) * Real.cos t - (X 0 - c.1) * Real.sin t| < 1 / 2
  rw [e]
  exact a2

theorem disj_transfer (c d : ℝ × ℝ) (s t : ℝ) (h : Disjoint (Iset c s) (Iset d t)) :
    Disjoint (interior (sq c s).carrier) (interior (sq d t).carrier) := by
  rw [Set.disjoint_left]
  intro X h1 h2
  exact Set.disjoint_left.mp h (mem_Iset_of_interior c s X h1) (mem_Iset_of_interior d t X h2)

end OMA.P_mo_512731

open CenterAreaLemma OMA.P_mo_512731 in
theorem OMA.solution : type_of% @OMA.S_mo_512731.main := by
  intro A B C α β γ hdisj h1 h2 h3
  dsimp only at hdisj
  obtain ⟨dAB, dAC, dBC⟩ := hdisj
  have hd : PairwiseInteriorDisjoint (sq A α) (sq B β) (sq C γ) :=
    ⟨disj_transfer A B α β dAB, disj_transfer A C α γ dAC, disj_transfer B C β γ dBC⟩
  have hn : NonObtuseTriangle (point A.1 A.2) (point B.1 B.2) (point C.1 C.2) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [dist_sq_pt, dist_sq_pt, dist_sq_pt]
      nlinarith [h1]
    · rw [dist_sq_pt, dist_sq_pt, dist_sq_pt]
      nlinarith [h2]
    · rw [dist_sq_pt, dist_sq_pt, dist_sq_pt]
      nlinarith [h3]
  have hmain := CenterAreaLemma.Reciprocal.center_area_lemma_reciprocal
    (sq A α) (sq B β) (sq C γ) (point A.1 A.2) (point B.1 B.2) (point C.1 C.2)
    rfl rfl rfl hd hn
  unfold triangleArea signedDoubleArea at hmain
  simp only [pt0, pt1] at hmain
  exact hmain
