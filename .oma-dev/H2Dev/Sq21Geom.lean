import FormalConjectures.Wikipedia.SquarePacking

/-! # Sq21Geom: packings of unit circles in a square as centre configurations

`Sq21.packing_iff`: a packing of `n` copies of `SquarePacking.UnitCircle` (the open unit disc)
in `SquarePacking.Square x` (the open square `(0,x)^2`) exists iff there are `n` centres in the
closed square `[1, x-1]^2` with pairwise distances at least `2`.
-/

namespace Sq21

open Metric

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- Squared Euclidean distance in coordinates. -/
lemma dist_sq_coord (p q : E2) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

lemma unitCircle_eq : SquarePacking.UnitCircle = ball (0 : E2) 1 := by
  ext p
  have h := dist_sq_coord p 0
  simp only [PiLp.zero_apply, sub_zero] at h
  change p 0 ^ 2 + p 1 ^ 2 < ((1 : NNReal) : ℝ) ^ 2 ↔ dist p 0 < 1
  rw [NNReal.coe_one, one_pow, ← h]
  have := dist_nonneg (x := p) (y := 0)
  constructor
  · intro hp; nlinarith
  · intro hp; nlinarith

lemma image_ball_one (f : E2 ≃ᵢ E2) : f '' ball (0 : E2) 1 = ball (f 0) 1 :=
  f.image_ball 0 1

lemma image_unitCircle (f : E2 ≃ᵢ E2) : f '' SquarePacking.UnitCircle = ball (f 0) 1 := by
  rw [unitCircle_eq, image_ball_one]

lemma disjoint_ball_one_iff (a b : E2) : Disjoint (ball a 1) (ball b 1) ↔ 2 ≤ dist a b := by
  rw [disjoint_ball_ball_iff one_pos one_pos]
  norm_num

/-- A tiny point constructor with evaluation lemmas. -/
noncomputable def pt (a b : ℝ) : E2 := !₂[a, b]

@[simp] lemma pt_zero (a b : ℝ) : pt a b 0 = a := by simp [pt]
@[simp] lemma pt_one (a b : ℝ) : pt a b 1 = b := by simp [pt]

lemma mem_ball_one_of_sq {p c : E2} (h : dist p c ^ 2 < 1) : p ∈ ball c 1 := by
  rw [mem_ball]
  have := dist_nonneg (x := p) (y := c)
  nlinarith

lemma coord_lt_of_mem_ball {p c : E2} (h : p ∈ ball c 1) :
    c 0 - 1 < p 0 ∧ p 0 < c 0 + 1 ∧ c 1 - 1 < p 1 ∧ p 1 < c 1 + 1 := by
  rw [mem_ball] at h
  have h2 := dist_sq_coord p c
  have hd := dist_nonneg (x := p) (y := c)
  have hs : (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 < 1 := by rw [← h2]; nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (p 0 - c 0), sq_nonneg (p 1 - c 1)]

lemma ball_subset_square_iff (c : E2) (x : ℝ) :
    ball c 1 ⊆ SquarePacking.Square x ↔
      (1 ≤ c 0 ∧ c 0 ≤ x - 1 ∧ 1 ≤ c 1 ∧ c 1 ≤ x - 1) := by
  constructor
  · intro h
    have hc : c ∈ SquarePacking.Square x := h (mem_ball_self one_pos)
    obtain ⟨h0, h1, h2, h3⟩ := hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have hq : pt 0 (c 1) ∈ ball c 1 := by
        apply mem_ball_one_of_sq; rw [dist_sq_coord]; simp only [pt_zero, pt_one]; nlinarith
      have := (h hq).1
      simp at this
    · by_contra hlt
      push Not at hlt
      have hq : pt x (c 1) ∈ ball c 1 := by
        apply mem_ball_one_of_sq; rw [dist_sq_coord]; simp only [pt_zero, pt_one]; nlinarith
      have := (h hq).2.1
      simp at this
    · by_contra hlt
      push Not at hlt
      have hq : pt (c 0) 0 ∈ ball c 1 := by
        apply mem_ball_one_of_sq; rw [dist_sq_coord]; simp only [pt_zero, pt_one]; nlinarith
      have := (h hq).2.2.1
      simp at this
    · by_contra hlt
      push Not at hlt
      have hq : pt (c 0) x ∈ ball c 1 := by
        apply mem_ball_one_of_sq; rw [dist_sq_coord]; simp only [pt_zero, pt_one]; nlinarith
      have := (h hq).2.2.2
      simp at this
  · rintro ⟨h0, h1, h2, h3⟩ p hp
    obtain ⟨a, b, d, e⟩ := coord_lt_of_mem_ball hp
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Packings of unit circles in an open square are exactly centre configurations in
`[1, x-1]^2` with pairwise distance at least `2`. -/
theorem packing_iff_n (n : ℕ) (x : ℝ) :
    Nonempty (SquarePacking.Packing n SquarePacking.UnitCircle (SquarePacking.Square x)) ↔
      ∃ c : Fin n → EuclideanSpace ℝ (Fin 2),
        (∀ i, 1 ≤ c i 0 ∧ c i 0 ≤ x - 1 ∧ 1 ≤ c i 1 ∧ c i 1 ≤ x - 1) ∧
          ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j) := by
  constructor
  · rintro ⟨P⟩
    refine ⟨fun i => P.embeddings i 0, fun i => ?_, fun i j hij => ?_⟩
    · have := P.inside i
      rw [image_unitCircle] at this
      exact (ball_subset_square_iff _ x).1 this
    · have := P.disjoint hij
      dsimp only at this
      rw [image_unitCircle, image_unitCircle] at this
      exact (disjoint_ball_one_iff _ _).1 this
  · rintro ⟨c, hb, hd⟩
    refine ⟨{ embeddings := fun i => IsometryEquiv.addRight (c i),
              disjoint := ?_, inside := ?_ }⟩
    · intro i j hij
      show Disjoint (IsometryEquiv.addRight (c i) '' SquarePacking.UnitCircle)
        (IsometryEquiv.addRight (c j) '' SquarePacking.UnitCircle)
      rw [image_unitCircle, image_unitCircle, IsometryEquiv.addRight_apply,
        IsometryEquiv.addRight_apply, zero_add, zero_add]
      exact (disjoint_ball_one_iff _ _).2 (hd i j hij)
    · intro i
      show IsometryEquiv.addRight (c i) '' SquarePacking.UnitCircle ⊆ SquarePacking.Square x
      rw [image_unitCircle, IsometryEquiv.addRight_apply, zero_add]
      exact (ball_subset_square_iff _ x).2 (hb i)

/-- Deliverable (2), the instance `n = 21`. -/
theorem packing_iff (x : ℝ) :
    Nonempty (SquarePacking.Packing 21 SquarePacking.UnitCircle (SquarePacking.Square x)) ↔
      ∃ c : Fin 21 → EuclideanSpace ℝ (Fin 2),
        (∀ i, 1 ≤ c i 0 ∧ c i 0 ≤ x - 1 ∧ 1 ≤ c i 1 ∧ c i 1 ≤ x - 1) ∧
          ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j) :=
  packing_iff_n 21 x

end Sq21

#print axioms Sq21.packing_iff_n
