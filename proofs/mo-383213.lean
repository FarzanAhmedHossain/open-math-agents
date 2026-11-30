import OMAStatements.S_mo_383213
import Mathlib

/-!
# Proof for mo-383213: normalizers of finite subgroups of arithmetic groups are arithmetic

Source: https://mathoverflow.net/questions/383213
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

Credit: the argument follows YCor's comment on the question (and the asker's follow-up that the
answer is yes with Serre's definition). Embed `N(H)` by `ι` restricted to it, inside
`G' = G ⊓ normalizer (ι H)`. `G'` is cut out by polynomials over `ℚ`: those of `G`, plus, for each
`h ∈ ι H`, the product over `h' ∈ ι H` of the sum of the squares of the entries of `X h - h' X`,
and likewise for `h X - X h'`. Over `ℚ` a sum of squares vanishes only when every term does.
Since `ι` is injective, `ι (N(H)) = ι Γ ⊓ normalizer (ι H)`, and commensurability with
`G' ∩ GL_n(ℤ)` follows by intersecting both sides with `normalizer (ι H)`.
-/

open OMA.S_mo_383213 MvPolynomial

namespace OMA.P_mo_383213

variable {n : ℕ}

/-- The matrix of the `n²` variables. -/
noncomputable def Xm (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℚ) :=
  fun i j => X (i, j)

/-- A rational matrix as a matrix of constant polynomials. -/
noncomputable def cm (a : Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℚ) :=
  a.map (C : ℚ →+* MvPolynomial (Fin n × Fin n) ℚ)

/-- The point of `ℚ^(n × n)` given by the entries of a matrix. -/
def pt (g : Matrix (Fin n) (Fin n) ℚ) : Fin n × Fin n → ℚ := fun ij => g ij.1 ij.2

/-- The sum of the squares of the entries of a matrix of polynomials. -/
noncomputable def sumSq (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℚ)) :
    MvPolynomial (Fin n × Fin n) ℚ :=
  ∑ i, ∑ j, M i j ^ 2

theorem eval_sumSq (g : Matrix (Fin n) (Fin n) ℚ)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℚ)) :
    eval (pt g) (sumSq M) = 0 ↔ M.map (eval (pt g)) = 0 := by
  simp only [sumSq, map_sum, map_pow]
  constructor
  · intro h
    ext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)).1 h i (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).1 h1 j
      (Finset.mem_univ _)
    simpa using h2
  · intro h
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have := congrFun (congrFun h i) j
    simp only [Matrix.map_apply, Matrix.zero_apply] at this
    simp [this]

theorem eval_prod_iff (g : Matrix (Fin n) (Fin n) ℚ) (Kf : Finset (Matrix.GeneralLinearGroup (Fin n) ℚ))
    (F : Matrix.GeneralLinearGroup (Fin n) ℚ →
      Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℚ)) :
    eval (pt g) (∏ h' ∈ Kf, sumSq (F h')) = 0 ↔ ∃ h' ∈ Kf, (F h').map (eval (pt g)) = 0 := by
  rw [map_prod, Finset.prod_eq_zero_iff]
  simp_rw [eval_sumSq]

theorem map_eval_e1 (g a b : Matrix (Fin n) (Fin n) ℚ) :
    (Xm n * cm a - cm b * Xm n).map (eval (pt g)) = g * a - b * g := by
  ext i j
  simp [Matrix.mul_apply, Xm, cm, pt]

theorem map_eval_e2 (g a b : Matrix (Fin n) (Fin n) ℚ) :
    (cm a * Xm n - Xm n * cm b).map (eval (pt g)) = a * g - g * b := by
  ext i j
  simp [Matrix.mul_apply, Xm, cm, pt]

theorem key1 (g : Matrix.GeneralLinearGroup (Fin n) ℚ)
    (K : Set (Matrix.GeneralLinearGroup (Fin n) ℚ)) (hK : K.Finite)
    (h : Matrix.GeneralLinearGroup (Fin n) ℚ) :
    eval (pt (g : Matrix (Fin n) (Fin n) ℚ))
        (∏ h' ∈ hK.toFinset, sumSq (Xm n * cm (h : Matrix (Fin n) (Fin n) ℚ) -
          cm (h' : Matrix (Fin n) (Fin n) ℚ) * Xm n)) = 0 ↔
      ∃ h' ∈ K, g * h = h' * g := by
  rw [eval_prod_iff]
  apply exists_congr
  intro h'
  rw [Set.Finite.mem_toFinset, map_eval_e1, sub_eq_zero, Units.ext_iff, Units.val_mul,
    Units.val_mul]

theorem key2 (g : Matrix.GeneralLinearGroup (Fin n) ℚ)
    (K : Set (Matrix.GeneralLinearGroup (Fin n) ℚ)) (hK : K.Finite)
    (h : Matrix.GeneralLinearGroup (Fin n) ℚ) :
    eval (pt (g : Matrix (Fin n) (Fin n) ℚ))
        (∏ h' ∈ hK.toFinset, sumSq (cm (h : Matrix (Fin n) (Fin n) ℚ) * Xm n -
          Xm n * cm (h' : Matrix (Fin n) (Fin n) ℚ))) = 0 ↔
      ∃ h' ∈ K, h * g = g * h' := by
  rw [eval_prod_iff]
  apply exists_congr
  intro h'
  rw [Set.Finite.mem_toFinset, map_eval_e2, sub_eq_zero, Units.ext_iff, Units.val_mul,
    Units.val_mul]

/-- Membership in the normalizer of a subgroup, in the form used for the polynomial equations. -/
theorem mem_norm_iff {M : Type*} [Group M] (K : Subgroup M) (g : M) :
    g ∈ Subgroup.normalizer (K : Set M) ↔
      (∀ h ∈ K, ∃ h' ∈ K, g * h = h' * g) ∧ (∀ h ∈ K, ∃ h' ∈ K, h * g = g * h') := by
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro hg
    refine ⟨fun h hh => ⟨g * h * g⁻¹, (hg h).1 hh, by group⟩,
      fun h hh => ⟨g⁻¹ * h * g, ?_, by group⟩⟩
    rw [hg]
    have e : g * (g⁻¹ * h * g) * g⁻¹ = h := by group
    rw [e]
    exact hh
  · rintro ⟨h1, h2⟩ h
    constructor
    · intro hh
      obtain ⟨h', hh', e⟩ := h1 h hh
      have e' : g * h * g⁻¹ = h' := by rw [e]; group
      rw [e']
      exact hh'
    · intro hh
      obtain ⟨h', hh', e⟩ := h2 _ hh
      have e' : g * h = g * h' := by rw [← e]; group
      rw [mul_left_cancel e']
      exact hh'

end OMA.P_mo_383213

open OMA.P_mo_383213

theorem OMA.solution : type_of% @OMA.S_mo_383213.main := by
  intro Γ _ hΓ H hH
  obtain ⟨n, G, ⟨S, hS⟩, ι, hinj, hle, hcomm⟩ := hΓ
  have hK : ((H.map ι : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ)) :
      Set (Matrix.GeneralLinearGroup (Fin n) ℚ)).Finite := by
    haveI : Finite ((H : Set Γ)) := hH
    rw [Subgroup.coe_map]
    exact (Set.toFinite (H : Set Γ)).image ι
  have hrange : (ι.comp (Subgroup.normalizer (H : Set Γ)).subtype).range =
      ι.range ⊓ Subgroup.normalizer ((H.map ι : Subgroup _) : Set _) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    apply le_antisymm
    · exact le_inf (Subgroup.map_le_range ι _) (Subgroup.le_normalizer_map ι)
    · rintro x ⟨hx1, hx2⟩
      obtain ⟨γ, rfl⟩ := MonoidHom.mem_range.mp hx1
      refine Subgroup.mem_map.mpr ⟨γ, ?_, rfl⟩
      have h1 : γ ∈ (Subgroup.normalizer ((H.map ι : Subgroup _) : Set _)).comap ι :=
        Subgroup.mem_comap.mpr hx2
      rw [Subgroup.comap_normalizer_eq_of_le_range (Subgroup.map_le_range ι H),
        Subgroup.comap_map_eq_self_of_injective hinj] at h1
      exact h1
  refine ⟨n, G ⊓ Subgroup.normalizer ((H.map ι : Subgroup _) : Set _), ?_,
    ι.comp (Subgroup.normalizer (H : Set Γ)).subtype, ?_, ?_, ?_⟩
  · classical
    refine ⟨S ∪ ((fun h : Matrix.GeneralLinearGroup (Fin n) ℚ => ∏ h' ∈ hK.toFinset,
        sumSq (Xm n * cm (h : Matrix (Fin n) (Fin n) ℚ) -
          cm (h' : Matrix (Fin n) (Fin n) ℚ) * Xm n)) ''
          ((H.map ι : Subgroup _) : Set (Matrix.GeneralLinearGroup (Fin n) ℚ))) ∪
      ((fun h : Matrix.GeneralLinearGroup (Fin n) ℚ => ∏ h' ∈ hK.toFinset,
        sumSq (cm (h : Matrix (Fin n) (Fin n) ℚ) * Xm n -
          Xm n * cm (h' : Matrix (Fin n) (Fin n) ℚ))) ''
          ((H.map ι : Subgroup _) : Set (Matrix.GeneralLinearGroup (Fin n) ℚ))), fun g => ?_⟩
    rw [Subgroup.mem_inf, hS g, mem_norm_iff]
    constructor
    · rintro ⟨hG, h1, h2⟩ p hp
      rcases hp with (hp | ⟨h, hh, rfl⟩) | ⟨h, hh, rfl⟩
      · exact hG p hp
      · exact (key1 g _ hK h).2 (h1 h hh)
      · exact (key2 g _ hK h).2 (h2 h hh)
    · intro hp
      refine ⟨fun p hp' => hp p (Or.inl (Or.inl hp')), fun h hh => (key1 g _ hK h).1
        (hp _ (Or.inl (Or.inr ⟨h, hh, rfl⟩))), fun h hh => (key2 g _ hK h).1
        (hp _ (Or.inr ⟨h, hh, rfl⟩))⟩
  · exact hinj.comp (Subgroup.subtype_injective _)
  · rw [hrange]
    exact inf_le_inf_right _ hle
  · rw [hrange, inf_right_comm G]
    unfold Subgroup.Commensurable at hcomm ⊢
    exact ⟨Subgroup.relIndex_inter_ne_zero hcomm.1 _, Subgroup.relIndex_inter_ne_zero hcomm.2 _⟩
