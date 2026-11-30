import OMAStatements.S_mo_212657
import Mathlib

/-!
Proof (answer to Q1: yes, the solution is unique). The only MO answer points to a preprint of
V. Vengerovsky; the argument used here is the standard fact that the resistance matrix
determines the Laplacian (Bapat, Graphs and Matrices, ch. 10, cited by the asker).

* If `n1 = 0` or `n2 = 0`, `S` has no entries.
* Otherwise `M = L + J/n` is invertible: if `M v = 0`, summing coordinates gives `∑ v = 0`
  (columns of `L` sum to zero), so `L v = 0`, and `0 = vᵀ L v = ∑ S_ij (v_i - v_j)²` forces
  `v` constant, hence `v = 0`.
* `M 1 = 1`, so `M⁻¹` has unit row sums and `X = M⁻¹ - J/n` has zero row sums.
* With `Y = X - X'`, equal resistances give `Y_uu + Y_vv - 2 Y_uv = 0`; summing over `v`
  and then over `u` gives `tr Y = 0`, then `Y_uu = 0`, then `Y = 0`.
* Hence `M⁻¹ = M'⁻¹`, `M = M'`, `lap S = lap S'`, and the off-diagonal block gives `S = S'`.
-/

open Matrix OMA.S_mo_212657

namespace OMA.P_mo_212657

variable {n1 n2 : ℕ}

theorem dsum (f : Fin n1 → Fin n2 → ℝ) (g : Fin n2 → Fin n1 → ℝ) :
    ∑ i, ∑ j, f i j + ∑ j, ∑ i, g j i = ∑ i, ∑ j, (f i j + g j i) := by
  first
  | (rw [Finset.sum_comm (f := g)]; simp only [Finset.sum_add_distrib])
  | (rw [Finset.sum_comm (f := g), ← Finset.sum_add_distrib]
     exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib.symm)

theorem lap_mulVec_inl (S : Matrix (Fin n1) (Fin n2) ℝ) (v : Fin n1 ⊕ Fin n2 → ℝ)
    (i : Fin n1) :
    (lap S *ᵥ v) (Sum.inl i) = ∑ j, S i j * (v (Sum.inl i) - v (Sum.inr j)) := by
  have e1 : (lap S *ᵥ v) (Sum.inl i)
      = (∑ j, S i j) * v (Sum.inl i) - ∑ j, S i j * v (Sum.inr j) := by
    first
    | (simp only [lap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply,
        Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, neg_mul, Finset.sum_neg_distrib]; ring)
    | (simp [lap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.diagonal_apply,
        ite_mul]; ring)
    | (simp [lap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.diagonal_apply,
        ite_mul]; done)
    | (simp [lap, Matrix.fromBlocks_mulVec, Matrix.mulVec_diagonal, Matrix.neg_mulVec,
        Matrix.mulVec, dotProduct]; ring)
  rw [e1, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem lap_mulVec_inr (S : Matrix (Fin n1) (Fin n2) ℝ) (v : Fin n1 ⊕ Fin n2 → ℝ)
    (j : Fin n2) :
    (lap S *ᵥ v) (Sum.inr j) = ∑ i, S i j * (v (Sum.inr j) - v (Sum.inl i)) := by
  have e1 : (lap S *ᵥ v) (Sum.inr j)
      = (∑ i, S i j) * v (Sum.inr j) - ∑ i, S i j * v (Sum.inl i) := by
    first
    | (simp only [lap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
        Matrix.transpose_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, neg_mul, Finset.sum_neg_distrib]; ring)
    | (simp [lap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.diagonal_apply,
        ite_mul]; ring)
    | (simp [lap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.diagonal_apply,
        ite_mul]; done)
    | (simp [lap, Matrix.fromBlocks_mulVec, Matrix.mulVec_diagonal, Matrix.neg_mulVec,
        Matrix.mulVec, dotProduct]; ring)
  rw [e1, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem cJ_mulVec (c : ℝ) (v : Fin n1 ⊕ Fin n2 → ℝ) (u : Fin n1 ⊕ Fin n2) :
    ((c • J n1 n2) *ᵥ v) u = c * ∑ w, v w := by
  rw [Finset.mul_sum]
  first
  | (simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, OMA.S_mo_212657.J, Matrix.of_apply, smul_eq_mul,
      mul_one]; done)
  | (simp [Matrix.mulVec, dotProduct, OMA.S_mo_212657.J]; done)
  | (simp [Matrix.mulVec, dotProduct, OMA.S_mo_212657.J, Finset.mul_sum])

theorem sum_const_c (c : ℝ) : ∑ _w : Fin n1 ⊕ Fin n2, c = ((n1 : ℝ) + n2) * c := by
  first
  | (rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add])
  | (simp [Finset.sum_const, Finset.card_univ, Fintype.card_sum, nsmul_eq_mul])

theorem hNpos (h1 : 0 < n1) : (0 : ℝ) < (n1 : ℝ) + n2 := by
  have a : (0 : ℝ) < n1 := Nat.cast_pos.mpr h1
  have b : (0 : ℝ) ≤ n2 := Nat.cast_nonneg n2
  linarith

theorem sum_lap (S : Matrix (Fin n1) (Fin n2) ℝ) (v : Fin n1 ⊕ Fin n2 → ℝ) :
    ∑ u, (lap S *ᵥ v) u = 0 := by
  rw [Fintype.sum_sum_type]
  simp only [lap_mulVec_inl, lap_mulVec_inr]
  rw [dsum]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by ring

theorem quad (S : Matrix (Fin n1) (Fin n2) ℝ) (v : Fin n1 ⊕ Fin n2 → ℝ) :
    ∑ u, v u * (lap S *ᵥ v) u = ∑ i, ∑ j, S i j * (v (Sum.inl i) - v (Sum.inr j)) ^ 2 := by
  rw [Fintype.sum_sum_type]
  simp only [lap_mulVec_inl, lap_mulVec_inr, Finset.mul_sum]
  rw [dsum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem lap_ones (S : Matrix (Fin n1) (Fin n2) ℝ) (u : Fin n1 ⊕ Fin n2) :
    (lap S *ᵥ fun _ => (1 : ℝ)) u = 0 := by
  rcases u with i | j
  · rw [lap_mulVec_inl]; simp
  · rw [lap_mulVec_inr]; simp

theorem det_ne (S : Matrix (Fin n1) (Fin n2) ℝ) (hS : ∀ i j, 0 < S i j) (h1 : 0 < n1)
    (h2 : 0 < n2) : (lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2).det ≠ 0 := by
  have hN : (n1 : ℝ) + n2 ≠ 0 := (hNpos h1).ne'
  let i0 : Fin n1 := ⟨0, h1⟩
  let j0 : Fin n2 := ⟨0, h2⟩
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hv0
  have hu : ∀ u, (lap S *ᵥ v) u + (1 / (n1 + n2 : ℝ)) * ∑ w, v w = 0 := by
    intro u
    have := congrFun hv u
    rw [Matrix.add_mulVec, Pi.add_apply, cJ_mulVec] at this
    exact this
  have hs : ∑ w, v w = 0 := by
    have h0 : ∑ u, ((lap S *ᵥ v) u + (1 / (n1 + n2 : ℝ)) * ∑ w, v w) = 0 :=
      Finset.sum_eq_zero fun u _ => hu u
    rw [Finset.sum_add_distrib, sum_lap, sum_const_c, zero_add, ← mul_assoc,
      mul_one_div_cancel hN, one_mul] at h0
    exact h0
  have hLv : ∀ u, (lap S *ᵥ v) u = 0 := fun u => by
    have := hu u
    rw [hs, mul_zero, add_zero] at this
    exact this
  have hq : ∑ i, ∑ j, S i j * (v (Sum.inl i) - v (Sum.inr j)) ^ 2 = 0 := by
    rw [← quad S v]
    exact Finset.sum_eq_zero fun u _ => by rw [hLv u, mul_zero]
  have hterm : ∀ i j, v (Sum.inl i) = v (Sum.inr j) := by
    intro i j
    have e1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hS i j).le (sq_nonneg (v (Sum.inl i) - v (Sum.inr j))))).mp hq i
      (Finset.mem_univ _)
    have e2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (hS i j).le (sq_nonneg (v (Sum.inl i) - v (Sum.inr j))))).mp e1 j
      (Finset.mem_univ _)
    have e3 : (v (Sum.inl i) - v (Sum.inr j)) ^ 2 = 0 :=
      (mul_eq_zero.mp e2).resolve_left (hS i j).ne'
    have e4 : v (Sum.inl i) - v (Sum.inr j) = 0 := by
      first
      | exact (pow_eq_zero_iff two_ne_zero).mp e3
      | exact pow_eq_zero e3
      | nlinarith [sq_nonneg (v (Sum.inl i) - v (Sum.inr j))]
    linarith
  have hconst : ∀ u, v u = v (Sum.inl i0) := by
    intro u
    rcases u with i | j
    · rw [hterm i j0, ← hterm i0 j0]
    · rw [← hterm i0 j]
  have ht : v (Sum.inl i0) = 0 := by
    have e : ∑ w, v w = ∑ _w : Fin n1 ⊕ Fin n2, v (Sum.inl i0) :=
      Finset.sum_congr rfl fun w _ => hconst w
    have h := hs
    rw [e, sum_const_c] at h
    exact (mul_eq_zero.mp h).resolve_left hN
  funext u
  simp only [Pi.zero_apply]
  rw [hconst u, ht]

theorem M_ones (S : Matrix (Fin n1) (Fin n2) ℝ) (hN : (n1 : ℝ) + n2 ≠ 0) :
    (lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2) *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
  funext u
  rw [Matrix.add_mulVec, Pi.add_apply, cJ_mulVec, lap_ones, sum_const_c, zero_add, mul_one,
    one_div_mul_cancel hN]

theorem rowK (S : Matrix (Fin n1) (Fin n2) ℝ) (hS : ∀ i j, 0 < S i j) (h1 : 0 < n1)
    (h2 : 0 < n2) (u : Fin n1 ⊕ Fin n2) :
    ∑ w, (lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2)⁻¹ u w = 1 := by
  have hN : (n1 : ℝ) + n2 ≠ 0 := (hNpos h1).ne'
  have hu : IsUnit (lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2).det :=
    isUnit_iff_ne_zero.mpr (det_ne S hS h1 h2)
  have e : (lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2)⁻¹ * (lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2)
      = 1 := by
    first
    | exact Matrix.nonsing_inv_mul _ hu
    | exact Matrix.nonsing_inv_mul hu
  have hk : (lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2)⁻¹ *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
    calc (lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2)⁻¹ *ᵥ (fun _ => (1 : ℝ))
        = (lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2)⁻¹ *ᵥ
            ((lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2) *ᵥ (fun _ => (1 : ℝ))) := by
          rw [M_ones S hN]
      _ = ((lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2)⁻¹ * (lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2))
            *ᵥ (fun _ => (1 : ℝ)) := by
          rw [Matrix.mulVec_mulVec]
      _ = fun _ => 1 := by
          rw [e, Matrix.one_mulVec]
  have := congrFun hk u
  first
  | (simp only [Matrix.mulVec, dotProduct, mul_one] at this; exact this)
  | simpa [Matrix.mulVec, dotProduct] using this

theorem rowX (S : Matrix (Fin n1) (Fin n2) ℝ) (hS : ∀ i j, 0 < S i j) (h1 : 0 < n1)
    (h2 : 0 < n2) (u : Fin n1 ⊕ Fin n2) : ∑ w, Ldag S u w = 0 := by
  have hN : (n1 : ℝ) + n2 ≠ 0 := (hNpos h1).ne'
  have e : ∀ w, Ldag S u w
      = (lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2)⁻¹ u w - 1 / (n1 + n2 : ℝ) := by
    intro w
    first
    | (simp only [Ldag, Matrix.sub_apply, Matrix.smul_apply, OMA.S_mo_212657.J, Matrix.of_apply, smul_eq_mul,
        mul_one]; done)
    | (simp [Ldag, OMA.S_mo_212657.J]; done)
  have e2 : ∑ w, Ldag S u w
      = ∑ w, ((lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2)⁻¹ u w - 1 / (n1 + n2 : ℝ)) :=
    Finset.sum_congr rfl fun w _ => e w
  rw [e2, Finset.sum_sub_distrib, rowK S hS h1 h2 u, sum_const_c, mul_one_div_cancel hN,
    sub_self]

theorem key {ι : Type*} [Fintype ι] (Y : Matrix ι ι ℝ) (hrow : ∀ u, ∑ v, Y u v = 0)
    (h : ∀ u v, Y u u + Y v v - 2 * Y u v = 0) (hcard : (Fintype.card ι : ℝ) ≠ 0) :
    Y = 0 := by
  have h1 : ∀ u, (Fintype.card ι : ℝ) * Y u u + ∑ v, Y v v = 0 := by
    intro u
    have hsum : ∑ v, (Y u u + Y v v - 2 * Y u v) = 0 := Finset.sum_eq_zero fun v _ => h u v
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hrow u,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    linarith
  have htr : ∑ v, Y v v = 0 := by
    have hsum : ∑ u, ((Fintype.card ι : ℝ) * Y u u + ∑ v, Y v v) = 0 :=
      Finset.sum_eq_zero fun u _ => h1 u
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hsum
    have h3 : (Fintype.card ι : ℝ) * ∑ v, Y v v = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left hcard
  have hd : ∀ u, Y u u = 0 := fun u => by
    have h4 := h1 u
    rw [htr, add_zero] at h4
    exact (mul_eq_zero.mp h4).resolve_left hcard
  ext u v
  have h5 := h u v
  rw [hd u, hd v] at h5
  simp only [Matrix.zero_apply]
  linarith

theorem uniq (S S' : Matrix (Fin n1) (Fin n2) ℝ) (hS : ∀ i j, 0 < S i j)
    (hS' : ∀ i j, 0 < S' i j) (h1 : 0 < n1) (h2 : 0 < n2)
    (hr : ∀ u v, resist S u v = resist S' u v) : S = S' := by
  have hN : (n1 : ℝ) + n2 ≠ 0 := (hNpos h1).ne'
  have hY : Ldag S - Ldag S' = 0 := by
    refine key _ ?_ ?_ ?_
    · intro u
      simp only [Matrix.sub_apply]
      rw [Finset.sum_sub_distrib, rowX S hS h1 h2 u, rowX S' hS' h1 h2 u, sub_self]
    · intro u v
      have h3 := hr u v
      unfold resist at h3
      simp only [Matrix.sub_apply]
      linarith
    · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.cast_add]
      exact hN
  have hL : Ldag S = Ldag S' := sub_eq_zero.mp hY
  have hK : (lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2)⁻¹
      = (lap S' + (1 / (n1 + n2 : ℝ)) • J n1 n2)⁻¹ := by
    unfold Ldag at hL
    exact sub_left_inj.mp hL
  have hu : IsUnit (lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2).det :=
    isUnit_iff_ne_zero.mpr (det_ne S hS h1 h2)
  have hu' : IsUnit (lap S' + (1 / (n1 + n2 : ℝ)) • J n1 n2).det :=
    isUnit_iff_ne_zero.mpr (det_ne S' hS' h1 h2)
  have e1 : (lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2)⁻¹⁻¹ = lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2 := by
    first
    | exact Matrix.nonsing_inv_nonsing_inv _ hu
    | exact Matrix.nonsing_inv_nonsing_inv hu
  have e2 : (lap S' + (1 / (n1 + n2 : ℝ)) • J n1 n2)⁻¹⁻¹
      = lap S' + (1 / (n1 + n2 : ℝ)) • J n1 n2 := by
    first
    | exact Matrix.nonsing_inv_nonsing_inv _ hu'
    | exact Matrix.nonsing_inv_nonsing_inv hu'
  have hM : lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2 = lap S' + (1 / (n1 + n2 : ℝ)) • J n1 n2 := by
    calc lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2 = (lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2)⁻¹⁻¹ :=
          e1.symm
      _ = (lap S' + (1 / (n1 + n2 : ℝ)) • J n1 n2)⁻¹⁻¹ := by rw [hK]
      _ = lap S' + (1 / (n1 + n2 : ℝ)) • J n1 n2 := e2
  have hlap : lap S = lap S' := add_right_cancel hM
  ext i j
  have h6 := congrArg (fun A : Matrix (Fin n1 ⊕ Fin n2) (Fin n1 ⊕ Fin n2) ℝ =>
    A (Sum.inl i) (Sum.inr j)) hlap
  simpa [lap] using h6

end OMA.P_mo_212657

theorem OMA.solution : type_of% @OMA.S_mo_212657.main := by
  intro n1 n2 S S' hS hS' hr
  rcases Nat.eq_zero_or_pos n1 with h1 | h1
  · subst h1
    ext i j
    exact i.elim0
  rcases Nat.eq_zero_or_pos n2 with h2 | h2
  · subst h2
    ext i j
    exact j.elim0
  exact OMA.P_mo_212657.uniq S S' hS hS' h1 h2 hr
