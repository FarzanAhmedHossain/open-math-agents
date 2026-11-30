import OMAStatements.S_mo_218598
import Mathlib

/-!
Proof for mo-218598: the largest number of symmetric points on the round `m`-sphere is `m + 2`.

Credit: the answer (`n = m + 2`, the vertices of a regular simplex) is the guess in Willie Wong's
comment on the source question (https://mathoverflow.net/questions/218598). The argument below is
elementary and written for this file.

* Upper bound. If `n ≥ 2` points are symmetric, any ordered pair of distinct indices can be sent
  to any other by a permutation, so all mutual distances are equal to some `c > 0`. The vectors
  `v_i = p_{i+1} - p_0` then have Gram matrix `c²/2 · (1 + δ_ij)`, which forces them to be linearly
  independent in `ℝ^{m+1}`; hence `n - 1 ≤ m + 1`.
* Lower bound. In `ℝ^{m+2}` let `u = (1, …, 1)` and `w_i = e_i - u / (m+2)`, which lie in the
  hyperplane `W = uᗮ` of dimension `m + 1`. Coordinate permutations are linear isometries
  fixing `u`, so they preserve `W` and permute the unit vectors `w_i / ‖w_i‖`. Transporting `W` to
  `ℝ^{m+1}` by a linear isometry and restricting to the unit sphere gives `m + 2` symmetric points.
-/

open OMA.S_mo_218598 Module

namespace OMA.P_mo_218598

/-! ## Upper bound -/

/-- The symmetric group is 2-transitive on ordered pairs of distinct indices. -/
theorem exists_perm {N : ℕ} {a b c d : Fin N} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ σ : Equiv.Perm (Fin N), σ a = c ∧ σ b = d := by
  refine ⟨Equiv.swap (Equiv.swap a c b) d * Equiv.swap a c, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      apply hab
      apply (Equiv.swap a c).injective
      rw [Equiv.swap_apply_left]
      exact h
    · exact hcd
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- Equidistant points `x_0, …, x_k` (common distance `c ≠ 0`) give linearly independent
differences `x_{i+1} - x_0`. -/
theorem linearIndependent_of_equidistant {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (x : Fin (k + 1) → E) (c : ℝ) (hc : c ≠ 0)
    (hd : ∀ a b, a ≠ b → ‖x a - x b‖ = c) :
    LinearIndependent ℝ (fun i : Fin k => x i.succ - x 0) := by
  have hinner : ∀ i j : Fin k, inner ℝ (x i.succ - x 0) (x j.succ - x 0) =
      c ^ 2 / 2 * (1 + if i = j then 1 else 0) := by
    intro i j
    have h3 := norm_sub_sq_real (x i.succ - x 0) (x j.succ - x 0)
    rw [show x i.succ - x 0 - (x j.succ - x 0) = x i.succ - x j.succ by abel,
      hd i.succ 0 (Fin.succ_ne_zero i), hd j.succ 0 (Fin.succ_ne_zero j)] at h3
    split_ifs with hij
    · subst hij
      rw [sub_self, norm_zero] at h3
      linear_combination h3 / 2
    · rw [hd _ _ (fun h => hij (Fin.succ_injective _ h))] at h3
      linear_combination h3 / 2
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hc2 : c ^ 2 / 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hc) two_ne_zero
  have key : ∀ j, g j = -∑ i, g i := by
    intro j
    have h : inner ℝ (∑ i, g i • (x i.succ - x 0)) (x j.succ - x 0) = 0 := by
      rw [hg, inner_zero_left]
    rw [sum_inner] at h
    simp only [real_inner_smul_left, hinner] at h
    have e : ∀ i, g i * (c ^ 2 / 2 * (1 + if i = j then 1 else 0)) =
        c ^ 2 / 2 * g i + (if i = j then c ^ 2 / 2 * g j else 0) := by
      intro i
      split_ifs with hij
      · subst hij
        ring
      · ring
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq', if_pos (Finset.mem_univ j)] at h
    have h' : c ^ 2 / 2 * (∑ i, g i + g j) = 0 := by
      rw [mul_add]
      exact h
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact absurd h0 hc2
    · linarith
  have hS : ∑ i, g i = 0 := by
    have h1 : ∑ i, g i = ∑ _i : Fin k, (-∑ i, g i) := Finset.sum_congr rfl (fun i _ => key i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : (∑ i, g i) * ((k : ℝ) + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h0 | h0
    · exact h0
    · exfalso
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
  intro i
  rw [key i, hS, neg_zero]

/-- A symmetric tuple on `S^m` has at most `m + 2` points. -/
theorem upper {m n : ℕ} (p : Fin n → Sphere m) (hp : IsSymmetricTuple p) : n ≤ m + 2 := by
  obtain ⟨hinj, hsym⟩ := hp
  rcases Nat.lt_or_ge n 2 with hn | hn
  · omega
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h01 : (0 : Fin (k + 1)) ≠ ⟨1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hd : ∀ a b : Fin (k + 1), a ≠ b →
      ‖(p a : EuclideanSpace ℝ (Fin (m + 1))) - p b‖ = dist (p 0) (p ⟨1, by omega⟩) := by
    intro a b hab
    obtain ⟨σ, h1, h2⟩ := exists_perm h01 hab
    obtain ⟨f, hf⟩ := hsym σ
    rw [← dist_eq_norm, ← Subtype.dist_eq, ← h1, ← h2, ← hf, ← hf, f.dist_eq]
  have hc : dist (p 0) (p ⟨1, by omega⟩) ≠ 0 := dist_ne_zero.mpr (fun h => h01 (hinj h))
  have hli := linearIndependent_of_equidistant
    (fun i => (p i : EuclideanSpace ℝ (Fin (m + 1)))) _ hc hd
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at this
  omega

/-! ## Lower bound: the regular simplex -/

/-- The standard basis vector `e_i` of `ℝ^{m+2}`. -/
noncomputable def e (m : ℕ) (i : Fin (m + 2)) : EuclideanSpace ℝ (Fin (m + 2)) :=
  EuclideanSpace.single i 1

/-- The all-ones vector of `ℝ^{m+2}`. -/
noncomputable def u (m : ℕ) : EuclideanSpace ℝ (Fin (m + 2)) := ∑ i, e m i

/-- The hyperplane `uᗮ` (coordinate sum zero). -/
noncomputable abbrev W (m : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 2))) :=
  (Submodule.span ℝ {u m})ᗮ

/-- The coordinate permutation by `σ`, a linear isometry of `ℝ^{m+2}`. -/
noncomputable def P (m : ℕ) (σ : Equiv.Perm (Fin (m + 2))) :
    EuclideanSpace ℝ (Fin (m + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 2)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ

/-- The simplex vertex `w_i = e_i - u / (m+2)`. -/
noncomputable def w (m : ℕ) (i : Fin (m + 2)) : EuclideanSpace ℝ (Fin (m + 2)) :=
  e m i - (1 / ((m : ℝ) + 2)) • u m

theorem inner_e (m : ℕ) (i j : Fin (m + 2)) :
    inner ℝ (e m i) (e m j) = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single i j

theorem inner_e_u (m : ℕ) (i : Fin (m + 2)) : inner ℝ (e m i) (u m) = 1 := by
  rw [u, inner_sum]
  simp [inner_e]

theorem inner_u_e (m : ℕ) (i : Fin (m + 2)) : inner ℝ (u m) (e m i) = 1 := by
  rw [real_inner_comm]
  exact inner_e_u m i

theorem inner_u_u (m : ℕ) : inner ℝ (u m) (u m) = (m : ℝ) + 2 := by
  have h : inner ℝ (u m) (u m) = ∑ i, inner ℝ (u m) (e m i) := by
    show inner ℝ (u m) (∑ i, e m i) = _
    exact inner_sum _ _ _
  rw [h, Finset.sum_congr rfl (fun i _ => inner_u_e m i)]
  simp
  try ring

theorem u_ne_zero (m : ℕ) : u m ≠ 0 := by
  intro h
  have h1 := inner_u_u m
  rw [h, inner_zero_left] at h1
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem c_pos (m : ℕ) : 0 < 1 / ((m : ℝ) + 2) := by positivity

theorem c_lt_one (m : ℕ) : 1 / ((m : ℝ) + 2) < 1 := by
  rw [div_lt_one (by positivity)]
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem P_e (m : ℕ) (σ : Equiv.Perm (Fin (m + 2))) (i : Fin (m + 2)) :
    P m σ (e m i) = e m (σ i) :=
  EuclideanSpace.piLpCongrLeft_single σ i 1

theorem P_u (m : ℕ) (σ : Equiv.Perm (Fin (m + 2))) : P m σ (u m) = u m := by
  rw [u, map_sum]
  simp only [P_e]
  exact Equiv.sum_comp σ (e m)

theorem P_mem (m : ℕ) (σ : Equiv.Perm (Fin (m + 2))) {x : EuclideanSpace ℝ (Fin (m + 2))}
    (hx : x ∈ W m) : P m σ x ∈ W m := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hx ⊢
  rw [← P_u m σ, LinearIsometryEquiv.inner_map_map]
  exact hx

theorem P_w (m : ℕ) (σ : Equiv.Perm (Fin (m + 2))) (i : Fin (m + 2)) :
    P m σ (w m i) = w m (σ i) := by
  simp only [w, map_sub, map_smul, P_e, P_u]

theorem w_mem (m : ℕ) (i : Fin (m + 2)) : w m i ∈ W m := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, w, inner_sub_right,
    real_inner_smul_right, inner_u_e, inner_u_u, one_div_mul_cancel (by positivity), sub_self]

theorem inner_e_w (m : ℕ) (i j : Fin (m + 2)) :
    inner ℝ (e m i) (w m j) = (if i = j then 1 else 0) - 1 / ((m : ℝ) + 2) := by
  rw [w, inner_sub_right, real_inner_smul_right, inner_e, inner_e_u, mul_one]

theorem w_ne_zero (m : ℕ) (i : Fin (m + 2)) : w m i ≠ 0 := by
  intro h
  have h1 := inner_e_w m i i
  rw [h, inner_zero_right, if_pos rfl] at h1
  have := c_lt_one m
  linarith

theorem w_norm_pos (m : ℕ) (i : Fin (m + 2)) : 0 < ‖w m i‖ :=
  norm_pos_iff.mpr (w_ne_zero m i)

theorem w_norm_perm (m : ℕ) (σ : Equiv.Perm (Fin (m + 2))) (i : Fin (m + 2)) :
    ‖w m (σ i)‖ = ‖w m i‖ := by
  rw [← P_w, LinearIsometryEquiv.norm_map]

/-- The unit simplex vertex `w_i / ‖w_i‖`, as an element of `W`. -/
noncomputable def qW (m : ℕ) (i : Fin (m + 2)) : W m :=
  ⟨‖w m i‖⁻¹ • w m i, (W m).smul_mem _ (w_mem m i)⟩

theorem qW_norm (m : ℕ) (i : Fin (m + 2)) : ‖qW m i‖ = 1 := by
  show ‖‖w m i‖⁻¹ • w m i‖ = 1
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (w_norm_pos m i).ne']

/-- The coordinate permutation restricted to `W`. -/
noncomputable def PW (m : ℕ) (σ : Equiv.Perm (Fin (m + 2))) : W m →ₗᵢ[ℝ] W m where
  toLinearMap := (P m σ).toLinearMap.restrict (fun x hx => P_mem m σ hx)
  norm_map' x := by
    change ‖(P m σ) (x : EuclideanSpace ℝ (Fin (m + 2)))‖ =
      ‖(x : EuclideanSpace ℝ (Fin (m + 2)))‖
    exact (P m σ).norm_map _

theorem PW_qW (m : ℕ) (σ : Equiv.Perm (Fin (m + 2))) (i : Fin (m + 2)) :
    PW m σ (qW m i) = qW m (σ i) := by
  apply Subtype.ext
  show P m σ (‖w m i‖⁻¹ • w m i) = ‖w m (σ i)‖⁻¹ • w m (σ i)
  rw [map_smul, P_w, w_norm_perm]

/-- A linear isometry from `W` onto `ℝ^{m+1}`. -/
noncomputable def φ (m : ℕ) : W m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = (m + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  (OrthonormalBasis.fromOrthogonalSpanSingleton (m + 1) (u_ne_zero m)).repr

/-- The permutation `σ` transported to a linear isometry of `ℝ^{m+1}`. -/
noncomputable def Lsig (m : ℕ) (σ : Equiv.Perm (Fin (m + 2))) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  ((φ m).toLinearIsometry.comp ((PW m σ).comp (φ m).symm.toLinearIsometry)).toLinearIsometryEquiv
    rfl

theorem Lsig_apply (m : ℕ) (σ : Equiv.Perm (Fin (m + 2))) (x : W m) :
    Lsig m σ (φ m x) = φ m (PW m σ x) := by
  rw [Lsig, LinearIsometry.toLinearIsometryEquiv_apply]
  show φ m (PW m σ ((φ m).symm (φ m x))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- A linear isometry of `ℝ^{m+1}` restricted to the unit sphere. -/
noncomputable def sphereIso {m : ℕ}
    (L : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :
    Sphere m ≃ᵢ Sphere m where
  toFun x := ⟨L x, by
    rw [mem_sphere_zero_iff_norm, L.norm_map]
    exact mem_sphere_zero_iff_norm.mp x.2⟩
  invFun x := ⟨L.symm x, by
    rw [mem_sphere_zero_iff_norm, L.symm.norm_map]
    exact mem_sphere_zero_iff_norm.mp x.2⟩
  left_inv x := Subtype.ext (L.symm_apply_apply x)
  right_inv x := Subtype.ext (L.apply_symm_apply x)
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    rw [Subtype.dist_eq, Subtype.dist_eq]
    exact L.isometry.dist_eq x y

/-- The `m + 2` vertices of the regular simplex on `S^m`. -/
noncomputable def q (m : ℕ) (i : Fin (m + 2)) : Sphere m :=
  ⟨φ m (qW m i), by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact qW_norm m i⟩

theorem q_symm (m : ℕ) : IsSymmetricTuple (q m) := by
  refine ⟨?_, fun σ => ⟨sphereIso (Lsig m σ), fun i => ?_⟩⟩
  · intro i j hij
    by_contra hne
    have h0 : φ m (qW m i) = φ m (qW m j) := congrArg Subtype.val hij
    have h1 : qW m i = qW m j := (φ m).injective h0
    have h2 : (‖w m i‖⁻¹ • w m i : EuclideanSpace ℝ (Fin (m + 2))) = ‖w m j‖⁻¹ • w m j :=
      congrArg Subtype.val h1
    have h3 : inner ℝ (e m i) (‖w m i‖⁻¹ • w m i) = inner ℝ (e m i) (‖w m j‖⁻¹ • w m j) := by
      rw [h2]
    rw [real_inner_smul_right, real_inner_smul_right, inner_e_w, inner_e_w, if_pos rfl,
      if_neg hne, zero_sub, mul_neg] at h3
    have hi := inv_pos.mpr (w_norm_pos m i)
    have hj := inv_pos.mpr (w_norm_pos m j)
    linarith [mul_pos hi (sub_pos.mpr (c_lt_one m)), mul_pos hj (c_pos m)]
  · apply Subtype.ext
    show Lsig m σ (φ m (qW m i)) = φ m (qW m (σ i))
    rw [Lsig_apply, PW_qW]

end OMA.P_mo_218598

theorem OMA.solution : type_of% @OMA.S_mo_218598.main := by
  intro m
  refine ⟨⟨OMA.P_mo_218598.q m, OMA.P_mo_218598.q_symm m⟩, ?_⟩
  rintro n ⟨p, hp⟩
  exact OMA.P_mo_218598.upper p hp
