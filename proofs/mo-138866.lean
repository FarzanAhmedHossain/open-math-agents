import OMAStatements.S_mo_138866
import Mathlib

/-!
Disproof for mo-138866: three parts do not always suffice.

Credit: the answer by the MathOverflow user who discusses minimum distance graphs at
https://mathoverflow.net/questions/138866 (citing P. Brass, W. Moser, J. Pach, *Research problems
in discrete geometry*, Section 5.9) observes that the first bullet asks for the maximum chromatic
number of the minimum distance graph of a finite plane set, that this is at most `4`, and that
there are finite sets whose minimum distance graph is not `3`-colourable. The explicit 19-point
set below was constructed for this file.

Construction (unit minimum distance). A *rhombus* is a pair of unit equilateral triangles sharing
an edge; its two far tips are at distance `√3` and must get the same colour in any proper
3-colouring. Arm 1 starts at `A = 0` and has sides `√3 e^{-60°}`, `√3`, `√3 e^{60°}`, ending at
`Q3 = (2√3, 0)`. Arm 2 is arm 1 reflected in the `x`-axis and rotated by `θ` with
`cos θ = 23/24`, `sin θ = √47/24`, ending at `R3`, and `|Q3 R3| = 4√3 sin(θ/2) = 1`. Every one of
the six sides carries the two middle vertices of its rhombus: 19 points in all. All pairwise
squared distances are `≥ 1` (they are `1` or at least `1.53`), so `m(S) = 1`, and every pair at
distance `1` must be coloured differently. The six rhombi force `c A = c Q3` and `c A = c R3`,
contradicting `|Q3 R3| = 1`.

Coordinates are written over the generic symbols `s, t` with `s ^ 2 = 3`, `t ^ 2 = 47` and
rational bounds; they are instantiated at `s = √3`, `t = √47`.
-/

open OMA.S_mo_138866

namespace OMA.P_mo_138866

/-- The hypotheses on the symbols `s` (for `√3`) and `t` (for `√47`). -/
def Good (s t : ℝ) : Prop :=
  s ^ 2 = 3 ∧ t ^ 2 = 47 ∧ (17320508 / 10000000 : ℝ) ≤ s ∧ s ≤ 17320509 / 10000000 ∧
    (68556546 / 10000000 : ℝ) ≤ t ∧ t ≤ 68556547 / 10000000 ∧
    (118743420 / 10000000 : ℝ) ≤ s * t ∧ s * t ≤ 118743421 / 10000000

theorem d2_comm (p q : ℝ × ℝ) : d2 p q = d2 q p := by
  unfold d2; ring

theorem d2_self (p : ℝ × ℝ) : d2 p p = 0 := by
  unfold d2; ring

/-- Point number 0 of the configuration. -/
def P0 (s t : ℝ) : ℝ × ℝ := ((0 : ℝ), (0 : ℝ))

/-- Point number 1 of the configuration. -/
def P1 (s t : ℝ) : ℝ × ℝ := ((((1 : ℝ) / 2) * s), (((-3 : ℝ) / 2)))

/-- Point number 2 of the configuration. -/
def P2 (s t : ℝ) : ℝ × ℝ := ((((3 : ℝ) / 2) * s), (((-3 : ℝ) / 2)))

/-- Point number 3 of the configuration. -/
def P3 (s t : ℝ) : ℝ × ℝ := (((2 : ℝ) * s), (0 : ℝ))

/-- Point number 4 of the configuration. -/
def P4 (s t : ℝ) : ℝ × ℝ := ((((23 : ℝ) / 48) * s + ((-1 : ℝ) / 16) * t), (((1 : ℝ) / 48) * s * t + ((23 : ℝ) / 16)))

/-- Point number 5 of the configuration. -/
def P5 (s t : ℝ) : ℝ × ℝ := ((((23 : ℝ) / 16) * s + ((-1 : ℝ) / 16) * t), (((1 : ℝ) / 16) * s * t + ((23 : ℝ) / 16)))

/-- Point number 6 of the configuration. -/
def P6 (s t : ℝ) : ℝ × ℝ := ((((23 : ℝ) / 12) * s), (((1 : ℝ) / 12) * s * t))

/-- Point number 7 of the configuration. -/
def P7 (s t : ℝ) : ℝ × ℝ := ((((1 : ℝ) / 2) * s), (((-1 : ℝ) / 2)))

/-- Point number 8 of the configuration. -/
def P8 (s t : ℝ) : ℝ × ℝ := ((0 : ℝ), ((-1 : ℝ)))

/-- Point number 9 of the configuration. -/
def P9 (s t : ℝ) : ℝ × ℝ := (((1 : ℝ) * s), ((-1 : ℝ)))

/-- Point number 10 of the configuration. -/
def P10 (s t : ℝ) : ℝ × ℝ := (((1 : ℝ) * s), ((-2 : ℝ)))

/-- Point number 11 of the configuration. -/
def P11 (s t : ℝ) : ℝ × ℝ := ((((3 : ℝ) / 2) * s), (((-1 : ℝ) / 2)))

/-- Point number 12 of the configuration. -/
def P12 (s t : ℝ) : ℝ × ℝ := (((2 : ℝ) * s), ((-1 : ℝ)))

/-- Point number 13 of the configuration. -/
def P13 (s t : ℝ) : ℝ × ℝ := ((((23 : ℝ) / 48) * s + ((-1 : ℝ) / 48) * t), (((1 : ℝ) / 48) * s * t + ((23 : ℝ) / 48)))

/-- Point number 14 of the configuration. -/
def P14 (s t : ℝ) : ℝ × ℝ := ((((-1 : ℝ) / 24) * t), (((23 : ℝ) / 24)))

/-- Point number 15 of the configuration. -/
def P15 (s t : ℝ) : ℝ × ℝ := ((((23 : ℝ) / 24) * s + ((-1 : ℝ) / 24) * t), (((1 : ℝ) / 24) * s * t + ((23 : ℝ) / 24)))

/-- Point number 16 of the configuration. -/
def P16 (s t : ℝ) : ℝ × ℝ := ((((23 : ℝ) / 24) * s + ((-1 : ℝ) / 12) * t), (((1 : ℝ) / 24) * s * t + ((23 : ℝ) / 12)))

/-- Point number 17 of the configuration. -/
def P17 (s t : ℝ) : ℝ × ℝ := ((((23 : ℝ) / 16) * s + ((-1 : ℝ) / 48) * t), (((1 : ℝ) / 16) * s * t + ((23 : ℝ) / 48)))

/-- Point number 18 of the configuration. -/
def P18 (s t : ℝ) : ℝ × ℝ := ((((23 : ℝ) / 12) * s + ((-1 : ℝ) / 24) * t), (((1 : ℝ) / 12) * s * t + ((23 : ℝ) / 24)))

/-- The 19 points as a family. -/
def pt (s t : ℝ) : Fin 19 → ℝ × ℝ :=
  ![P0 s t, P1 s t, P2 s t, P3 s t, P4 s t, P5 s t, P6 s t, P7 s t, P8 s t, P9 s t, P10 s t, P11 s t, P12 s t, P13 s t, P14 s t, P15 s t, P16 s t, P17 s t, P18 s t]

theorem L_0_1 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P0 s t) (P1 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P0 s t) (P1 s t) = ((3 : ℝ)) := by
    simp only [d2, P0, P1]
    linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_0_2 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P0 s t) (P2 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P0 s t) (P2 s t) = ((9 : ℝ)) := by
    simp only [d2, P0, P2]
    linear_combination (((9 : ℝ) / 4)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_0_3 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P0 s t) (P3 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P0 s t) (P3 s t) = ((12 : ℝ)) := by
    simp only [d2, P0, P3]
    linear_combination ((4 : ℝ)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_0_4 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P0 s t) (P4 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P0 s t) (P4 s t) = ((3 : ℝ)) := by
    simp only [d2, P0, P4]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 192)) * ht
  rw [e]
  linarith

theorem L_0_5 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P0 s t) (P5 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P0 s t) (P5 s t) = ((9 : ℝ)) := by
    simp only [d2, P0, P5]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((529 : ℝ) / 256)) * hs + (((1 : ℝ) / 64)) * ht
  rw [e]
  linarith

theorem L_0_6 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P0 s t) (P6 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P0 s t) (P6 s t) = ((12 : ℝ)) := by
    simp only [d2, P0, P6]
    linear_combination (((1 : ℝ) / 144) * t ^ 2 + ((529 : ℝ) / 144)) * hs + (((1 : ℝ) / 48)) * ht
  rw [e]
  linarith

theorem L_0_7 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P0 s t) (P7 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P0 s t) (P7 s t) = ((1 : ℝ)) := by
    simp only [d2, P0, P7]
    linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_0_8 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P0 s t) (P8 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P0 s t) (P8 s t) = ((1 : ℝ)) := by
    simp only [d2, P0, P8]
    linear_combination (0 : ℝ) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_0_9 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P0 s t) (P9 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P0 s t) (P9 s t) = ((4 : ℝ)) := by
    simp only [d2, P0, P9]
    linear_combination ((1 : ℝ)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_0_10 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P0 s t) (P10 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P0 s t) (P10 s t) = ((7 : ℝ)) := by
    simp only [d2, P0, P10]
    linear_combination ((1 : ℝ)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_0_11 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P0 s t) (P11 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P0 s t) (P11 s t) = ((7 : ℝ)) := by
    simp only [d2, P0, P11]
    linear_combination (((9 : ℝ) / 4)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_0_12 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P0 s t) (P12 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P0 s t) (P12 s t) = ((13 : ℝ)) := by
    simp only [d2, P0, P12]
    linear_combination ((4 : ℝ)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_0_13 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P0 s t) (P13 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P0 s t) (P13 s t) = ((1 : ℝ)) := by
    simp only [d2, P0, P13]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_0_14 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P0 s t) (P14 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P0 s t) (P14 s t) = ((1 : ℝ)) := by
    simp only [d2, P0, P14]
    linear_combination (0 : ℝ) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_0_15 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P0 s t) (P15 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P0 s t) (P15 s t) = ((4 : ℝ)) := by
    simp only [d2, P0, P15]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((529 : ℝ) / 576)) * hs + (((1 : ℝ) / 144)) * ht
  rw [e]
  linarith

theorem L_0_16 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P0 s t) (P16 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P0 s t) (P16 s t) = ((7 : ℝ)) := by
    simp only [d2, P0, P16]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((529 : ℝ) / 576)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_0_17 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P0 s t) (P17 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P0 s t) (P17 s t) = ((7 : ℝ)) := by
    simp only [d2, P0, P17]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((529 : ℝ) / 256)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_0_18 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P0 s t) (P18 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P0 s t) (P18 s t) = ((13 : ℝ)) := by
    simp only [d2, P0, P18]
    linear_combination (((1 : ℝ) / 144) * t ^ 2 + ((529 : ℝ) / 144)) * hs + (((13 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_1_2 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P1 s t) (P2 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P1 s t) (P2 s t) = ((3 : ℝ)) := by
    simp only [d2, P1, P2]
    linear_combination ((1 : ℝ)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_1_3 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P1 s t) (P3 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P1 s t) (P3 s t) = ((9 : ℝ)) := by
    simp only [d2, P1, P3]
    linear_combination (((9 : ℝ) / 4)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_1_4 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P1 s t) (P4 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P1 s t) (P4 s t) = (((1 : ℝ) / 8) * s * t + ((71 : ℝ) / 8)) := by
    simp only [d2, P1, P4]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((1 : ℝ) / 2304)) * hs + (((1 : ℝ) / 192)) * ht
  rw [e]
  linarith

theorem L_1_5 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P1 s t) (P5 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P1 s t) (P5 s t) = (((1 : ℝ) / 4) * s * t + (12 : ℝ)) := by
    simp only [d2, P1, P5]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((225 : ℝ) / 256)) * hs + (((1 : ℝ) / 64)) * ht
  rw [e]
  linarith

theorem L_1_6 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P1 s t) (P6 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P1 s t) (P6 s t) = (((1 : ℝ) / 4) * s * t + ((37 : ℝ) / 4)) := by
    simp only [d2, P1, P6]
    linear_combination (((1 : ℝ) / 144) * t ^ 2 + ((289 : ℝ) / 144)) * hs + (((1 : ℝ) / 48)) * ht
  rw [e]
  linarith

theorem L_1_7 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P1 s t) (P7 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P1 s t) (P7 s t) = ((1 : ℝ)) := by
    simp only [d2, P1, P7]
    linear_combination (0 : ℝ) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_1_8 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P1 s t) (P8 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P1 s t) (P8 s t) = ((1 : ℝ)) := by
    simp only [d2, P1, P8]
    linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_1_9 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P1 s t) (P9 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P1 s t) (P9 s t) = ((1 : ℝ)) := by
    simp only [d2, P1, P9]
    linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_1_10 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P1 s t) (P10 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P1 s t) (P10 s t) = ((1 : ℝ)) := by
    simp only [d2, P1, P10]
    linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_1_11 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P1 s t) (P11 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P1 s t) (P11 s t) = ((4 : ℝ)) := by
    simp only [d2, P1, P11]
    linear_combination ((1 : ℝ)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_1_12 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P1 s t) (P12 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P1 s t) (P12 s t) = ((7 : ℝ)) := by
    simp only [d2, P1, P12]
    linear_combination (((9 : ℝ) / 4)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_1_13 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P1 s t) (P13 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P1 s t) (P13 s t) = (((1 : ℝ) / 12) * s * t + (4 : ℝ)) := by
    simp only [d2, P1, P13]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((1 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_1_14 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P1 s t) (P14 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P1 s t) (P14 s t) = (((1 : ℝ) / 24) * s * t + ((55 : ℝ) / 8)) := by
    simp only [d2, P1, P14]
    linear_combination (((1 : ℝ) / 4)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_1_15 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P1 s t) (P15 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P1 s t) (P15 s t) = (((1 : ℝ) / 6) * s * t + (7 : ℝ)) := by
    simp only [d2, P1, P15]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((121 : ℝ) / 576)) * hs + (((1 : ℝ) / 144)) * ht
  rw [e]
  linarith

theorem L_1_16 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P1 s t) (P16 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P1 s t) (P16 s t) = (((5 : ℝ) / 24) * s * t + ((103 : ℝ) / 8)) := by
    simp only [d2, P1, P16]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((121 : ℝ) / 576)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_1_17 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P1 s t) (P17 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P1 s t) (P17 s t) = (((5 : ℝ) / 24) * s * t + ((57 : ℝ) / 8)) := by
    simp only [d2, P1, P17]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((225 : ℝ) / 256)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_1_18 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P1 s t) (P18 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P1 s t) (P18 s t) = (((7 : ℝ) / 24) * s * t + ((105 : ℝ) / 8)) := by
    simp only [d2, P1, P18]
    linear_combination (((1 : ℝ) / 144) * t ^ 2 + ((289 : ℝ) / 144)) * hs + (((13 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_2_3 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P2 s t) (P3 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P2 s t) (P3 s t) = ((3 : ℝ)) := by
    simp only [d2, P2, P3]
    linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_2_4 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P2 s t) (P4 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P2 s t) (P4 s t) = (((1 : ℝ) / 4) * s * t + (12 : ℝ)) := by
    simp only [d2, P2, P4]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((2401 : ℝ) / 2304)) * hs + (((1 : ℝ) / 192)) * ht
  rw [e]
  linarith

theorem L_2_5 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P2 s t) (P5 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P2 s t) (P5 s t) = (((3 : ℝ) / 8) * s * t + ((75 : ℝ) / 8)) := by
    simp only [d2, P2, P5]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((1 : ℝ) / 256)) * hs + (((1 : ℝ) / 64)) * ht
  rw [e]
  linarith

theorem L_2_6 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P2 s t) (P6 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P2 s t) (P6 s t) = (((1 : ℝ) / 4) * s * t + ((15 : ℝ) / 4)) := by
    simp only [d2, P2, P6]
    linear_combination (((1 : ℝ) / 144) * t ^ 2 + ((25 : ℝ) / 144)) * hs + (((1 : ℝ) / 48)) * ht
  rw [e]
  linarith

theorem L_2_7 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P2 s t) (P7 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P2 s t) (P7 s t) = ((4 : ℝ)) := by
    simp only [d2, P2, P7]
    linear_combination ((1 : ℝ)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_2_8 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P2 s t) (P8 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P2 s t) (P8 s t) = ((7 : ℝ)) := by
    simp only [d2, P2, P8]
    linear_combination (((9 : ℝ) / 4)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_2_9 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P2 s t) (P9 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P2 s t) (P9 s t) = ((1 : ℝ)) := by
    simp only [d2, P2, P9]
    linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_2_10 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P2 s t) (P10 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P2 s t) (P10 s t) = ((1 : ℝ)) := by
    simp only [d2, P2, P10]
    linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_2_11 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P2 s t) (P11 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P2 s t) (P11 s t) = ((1 : ℝ)) := by
    simp only [d2, P2, P11]
    linear_combination (0 : ℝ) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_2_12 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P2 s t) (P12 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P2 s t) (P12 s t) = ((1 : ℝ)) := by
    simp only [d2, P2, P12]
    linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_2_13 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P2 s t) (P13 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P2 s t) (P13 s t) = (((1 : ℝ) / 8) * s * t + ((57 : ℝ) / 8)) := by
    simp only [d2, P2, P13]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((2401 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_2_14 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P2 s t) (P14 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P2 s t) (P14 s t) = (((1 : ℝ) / 8) * s * t + ((103 : ℝ) / 8)) := by
    simp only [d2, P2, P14]
    linear_combination (((9 : ℝ) / 4)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_2_15 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P2 s t) (P15 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P2 s t) (P15 s t) = (((1 : ℝ) / 4) * s * t + ((29 : ℝ) / 4)) := by
    simp only [d2, P2, P15]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((169 : ℝ) / 576)) * hs + (((1 : ℝ) / 144)) * ht
  rw [e]
  linarith

theorem L_2_16 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P2 s t) (P16 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P2 s t) (P16 s t) = (((3 : ℝ) / 8) * s * t + ((105 : ℝ) / 8)) := by
    simp only [d2, P2, P16]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((169 : ℝ) / 576)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_2_17 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P2 s t) (P17 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P2 s t) (P17 s t) = (((1 : ℝ) / 4) * s * t + ((9 : ℝ) / 2)) := by
    simp only [d2, P2, P17]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((1 : ℝ) / 256)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_2_18 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P2 s t) (P18 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P2 s t) (P18 s t) = (((3 : ℝ) / 8) * s * t + ((61 : ℝ) / 8)) := by
    simp only [d2, P2, P18]
    linear_combination (((1 : ℝ) / 144) * t ^ 2 + ((25 : ℝ) / 144)) * hs + (((13 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_3_4 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P3 s t) (P4 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P3 s t) (P4 s t) = (((1 : ℝ) / 4) * s * t + ((37 : ℝ) / 4)) := by
    simp only [d2, P3, P4]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((5329 : ℝ) / 2304)) * hs + (((1 : ℝ) / 192)) * ht
  rw [e]
  linarith

theorem L_3_5 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P3 s t) (P5 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P3 s t) (P5 s t) = (((1 : ℝ) / 4) * s * t + ((15 : ℝ) / 4)) := by
    simp only [d2, P3, P5]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((81 : ℝ) / 256)) * hs + (((1 : ℝ) / 64)) * ht
  rw [e]
  linarith

theorem L_3_6 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P3 s t) (P6 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P3 s t) (P6 s t) = ((1 : ℝ)) := by
    simp only [d2, P3, P6]
    linear_combination (((1 : ℝ) / 144) * t ^ 2 + ((1 : ℝ) / 144)) * hs + (((1 : ℝ) / 48)) * ht
  rw [e]
  linarith

theorem L_3_7 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P3 s t) (P7 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P3 s t) (P7 s t) = ((7 : ℝ)) := by
    simp only [d2, P3, P7]
    linear_combination (((9 : ℝ) / 4)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_3_8 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P3 s t) (P8 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P3 s t) (P8 s t) = ((13 : ℝ)) := by
    simp only [d2, P3, P8]
    linear_combination ((4 : ℝ)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_3_9 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P3 s t) (P9 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P3 s t) (P9 s t) = ((4 : ℝ)) := by
    simp only [d2, P3, P9]
    linear_combination ((1 : ℝ)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_3_10 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P3 s t) (P10 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P3 s t) (P10 s t) = ((7 : ℝ)) := by
    simp only [d2, P3, P10]
    linear_combination ((1 : ℝ)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_3_11 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P3 s t) (P11 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P3 s t) (P11 s t) = ((1 : ℝ)) := by
    simp only [d2, P3, P11]
    linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_3_12 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P3 s t) (P12 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P3 s t) (P12 s t) = ((1 : ℝ)) := by
    simp only [d2, P3, P12]
    linear_combination (0 : ℝ) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_3_13 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P3 s t) (P13 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P3 s t) (P13 s t) = (((1 : ℝ) / 12) * s * t + ((29 : ℝ) / 4)) := by
    simp only [d2, P3, P13]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((5329 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_3_14 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P3 s t) (P14 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P3 s t) (P14 s t) = (((1 : ℝ) / 6) * s * t + (13 : ℝ)) := by
    simp only [d2, P3, P14]
    linear_combination ((4 : ℝ)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_3_15 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P3 s t) (P15 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P3 s t) (P15 s t) = (((1 : ℝ) / 6) * s * t + ((9 : ℝ) / 2)) := by
    simp only [d2, P3, P15]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((625 : ℝ) / 576)) * hs + (((1 : ℝ) / 144)) * ht
  rw [e]
  linarith

theorem L_3_16 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P3 s t) (P16 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P3 s t) (P16 s t) = (((1 : ℝ) / 3) * s * t + ((15 : ℝ) / 2)) := by
    simp only [d2, P3, P16]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((625 : ℝ) / 576)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_3_17 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P3 s t) (P17 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P3 s t) (P17 s t) = (((1 : ℝ) / 12) * s * t + ((7 : ℝ) / 4)) := by
    simp only [d2, P3, P17]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((81 : ℝ) / 256)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_3_18 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P3 s t) (P18 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P3 s t) (P18 s t) = (((1 : ℝ) / 6) * s * t + (2 : ℝ)) := by
    simp only [d2, P3, P18]
    linear_combination (((1 : ℝ) / 144) * t ^ 2 + ((1 : ℝ) / 144)) * hs + (((13 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_4_5 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P4 s t) (P5 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P4 s t) (P5 s t) = ((3 : ℝ)) := by
    simp only [d2, P4, P5]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((529 : ℝ) / 576)) * hs + (((1 : ℝ) / 192)) * ht
  rw [e]
  linarith

theorem L_4_6 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P4 s t) (P6 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P4 s t) (P6 s t) = ((9 : ℝ)) := by
    simp only [d2, P4, P6]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((529 : ℝ) / 256)) * hs + (((1 : ℝ) / 64)) * ht
  rw [e]
  linarith

theorem L_4_7 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P4 s t) (P7 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P4 s t) (P7 s t) = (((1 : ℝ) / 12) * s * t + (4 : ℝ)) := by
    simp only [d2, P4, P7]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((1 : ℝ) / 2304)) * hs + (((1 : ℝ) / 192)) * ht
  rw [e]
  linarith

theorem L_4_8 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P4 s t) (P8 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P4 s t) (P8 s t) = (((1 : ℝ) / 24) * s * t + ((55 : ℝ) / 8)) := by
    simp only [d2, P4, P8]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 192)) * ht
  rw [e]
  linarith

theorem L_4_9 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P4 s t) (P9 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P4 s t) (P9 s t) = (((1 : ℝ) / 6) * s * t + (7 : ℝ)) := by
    simp only [d2, P4, P9]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((625 : ℝ) / 2304)) * hs + (((1 : ℝ) / 192)) * ht
  rw [e]
  linarith

theorem L_4_10 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P4 s t) (P10 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P4 s t) (P10 s t) = (((5 : ℝ) / 24) * s * t + ((103 : ℝ) / 8)) := by
    simp only [d2, P4, P10]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((625 : ℝ) / 2304)) * hs + (((1 : ℝ) / 192)) * ht
  rw [e]
  linarith

theorem L_4_11 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P4 s t) (P11 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P4 s t) (P11 s t) = (((5 : ℝ) / 24) * s * t + ((57 : ℝ) / 8)) := by
    simp only [d2, P4, P11]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((2401 : ℝ) / 2304)) * hs + (((1 : ℝ) / 192)) * ht
  rw [e]
  linarith

theorem L_4_12 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P4 s t) (P12 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P4 s t) (P12 s t) = (((7 : ℝ) / 24) * s * t + ((105 : ℝ) / 8)) := by
    simp only [d2, P4, P12]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((5329 : ℝ) / 2304)) * hs + (((1 : ℝ) / 192)) * ht
  rw [e]
  linarith

theorem L_4_13 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P4 s t) (P13 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P4 s t) (P13 s t) = ((1 : ℝ)) := by
    simp only [d2, P4, P13]
    linear_combination (0 : ℝ) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_4_14 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P4 s t) (P14 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P4 s t) (P14 s t) = ((1 : ℝ)) := by
    simp only [d2, P4, P14]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_4_15 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P4 s t) (P15 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P4 s t) (P15 s t) = ((1 : ℝ)) := by
    simp only [d2, P4, P15]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_4_16 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P4 s t) (P16 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P4 s t) (P16 s t) = ((1 : ℝ)) := by
    simp only [d2, P4, P16]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_4_17 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P4 s t) (P17 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P4 s t) (P17 s t) = ((4 : ℝ)) := by
    simp only [d2, P4, P17]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((529 : ℝ) / 576)) * hs + (((1 : ℝ) / 144)) * ht
  rw [e]
  linarith

theorem L_4_18 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P4 s t) (P18 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P4 s t) (P18 s t) = ((7 : ℝ)) := by
    simp only [d2, P4, P18]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((529 : ℝ) / 256)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_5_6 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P5 s t) (P6 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P5 s t) (P6 s t) = ((3 : ℝ)) := by
    simp only [d2, P5, P6]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 192)) * ht
  rw [e]
  linarith

theorem L_5_7 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P5 s t) (P7 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P5 s t) (P7 s t) = (((1 : ℝ) / 8) * s * t + ((57 : ℝ) / 8)) := by
    simp only [d2, P5, P7]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((225 : ℝ) / 256)) * hs + (((1 : ℝ) / 64)) * ht
  rw [e]
  linarith

theorem L_5_8 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P5 s t) (P8 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P5 s t) (P8 s t) = (((1 : ℝ) / 8) * s * t + ((103 : ℝ) / 8)) := by
    simp only [d2, P5, P8]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((529 : ℝ) / 256)) * hs + (((1 : ℝ) / 64)) * ht
  rw [e]
  linarith

theorem L_5_9 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P5 s t) (P9 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P5 s t) (P9 s t) = (((1 : ℝ) / 4) * s * t + ((29 : ℝ) / 4)) := by
    simp only [d2, P5, P9]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((49 : ℝ) / 256)) * hs + (((1 : ℝ) / 64)) * ht
  rw [e]
  linarith

theorem L_5_10 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P5 s t) (P10 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P5 s t) (P10 s t) = (((3 : ℝ) / 8) * s * t + ((105 : ℝ) / 8)) := by
    simp only [d2, P5, P10]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((49 : ℝ) / 256)) * hs + (((1 : ℝ) / 64)) * ht
  rw [e]
  linarith

theorem L_5_11 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P5 s t) (P11 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P5 s t) (P11 s t) = (((1 : ℝ) / 4) * s * t + ((9 : ℝ) / 2)) := by
    simp only [d2, P5, P11]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((1 : ℝ) / 256)) * hs + (((1 : ℝ) / 64)) * ht
  rw [e]
  linarith

theorem L_5_12 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P5 s t) (P12 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P5 s t) (P12 s t) = (((3 : ℝ) / 8) * s * t + ((61 : ℝ) / 8)) := by
    simp only [d2, P5, P12]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((81 : ℝ) / 256)) * hs + (((1 : ℝ) / 64)) * ht
  rw [e]
  linarith

theorem L_5_13 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P5 s t) (P13 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P5 s t) (P13 s t) = ((4 : ℝ)) := by
    simp only [d2, P5, P13]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((529 : ℝ) / 576)) * hs + (((1 : ℝ) / 144)) * ht
  rw [e]
  linarith

theorem L_5_14 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P5 s t) (P14 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P5 s t) (P14 s t) = ((7 : ℝ)) := by
    simp only [d2, P5, P14]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((529 : ℝ) / 256)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_5_15 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P5 s t) (P15 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P5 s t) (P15 s t) = ((1 : ℝ)) := by
    simp only [d2, P5, P15]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_5_16 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P5 s t) (P16 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P5 s t) (P16 s t) = ((1 : ℝ)) := by
    simp only [d2, P5, P16]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_5_17 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P5 s t) (P17 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P5 s t) (P17 s t) = ((1 : ℝ)) := by
    simp only [d2, P5, P17]
    linear_combination (0 : ℝ) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_5_18 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P5 s t) (P18 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P5 s t) (P18 s t) = ((1 : ℝ)) := by
    simp only [d2, P5, P18]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_6_7 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P6 s t) (P7 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P6 s t) (P7 s t) = (((1 : ℝ) / 12) * s * t + ((29 : ℝ) / 4)) := by
    simp only [d2, P6, P7]
    linear_combination (((1 : ℝ) / 144) * t ^ 2 + ((289 : ℝ) / 144)) * hs + (((1 : ℝ) / 48)) * ht
  rw [e]
  linarith

theorem L_6_8 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P6 s t) (P8 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P6 s t) (P8 s t) = (((1 : ℝ) / 6) * s * t + (13 : ℝ)) := by
    simp only [d2, P6, P8]
    linear_combination (((1 : ℝ) / 144) * t ^ 2 + ((529 : ℝ) / 144)) * hs + (((1 : ℝ) / 48)) * ht
  rw [e]
  linarith

theorem L_6_9 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P6 s t) (P9 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P6 s t) (P9 s t) = (((1 : ℝ) / 6) * s * t + ((9 : ℝ) / 2)) := by
    simp only [d2, P6, P9]
    linear_combination (((1 : ℝ) / 144) * t ^ 2 + ((121 : ℝ) / 144)) * hs + (((1 : ℝ) / 48)) * ht
  rw [e]
  linarith

theorem L_6_10 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P6 s t) (P10 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P6 s t) (P10 s t) = (((1 : ℝ) / 3) * s * t + ((15 : ℝ) / 2)) := by
    simp only [d2, P6, P10]
    linear_combination (((1 : ℝ) / 144) * t ^ 2 + ((121 : ℝ) / 144)) * hs + (((1 : ℝ) / 48)) * ht
  rw [e]
  linarith

theorem L_6_11 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P6 s t) (P11 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P6 s t) (P11 s t) = (((1 : ℝ) / 12) * s * t + ((7 : ℝ) / 4)) := by
    simp only [d2, P6, P11]
    linear_combination (((1 : ℝ) / 144) * t ^ 2 + ((25 : ℝ) / 144)) * hs + (((1 : ℝ) / 48)) * ht
  rw [e]
  linarith

theorem L_6_12 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P6 s t) (P12 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P6 s t) (P12 s t) = (((1 : ℝ) / 6) * s * t + (2 : ℝ)) := by
    simp only [d2, P6, P12]
    linear_combination (((1 : ℝ) / 144) * t ^ 2 + ((1 : ℝ) / 144)) * hs + (((1 : ℝ) / 48)) * ht
  rw [e]
  linarith

theorem L_6_13 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P6 s t) (P13 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P6 s t) (P13 s t) = ((7 : ℝ)) := by
    simp only [d2, P6, P13]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((529 : ℝ) / 256)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_6_14 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P6 s t) (P14 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P6 s t) (P14 s t) = ((13 : ℝ)) := by
    simp only [d2, P6, P14]
    linear_combination (((1 : ℝ) / 144) * t ^ 2 + ((529 : ℝ) / 144)) * hs + (((13 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_6_15 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P6 s t) (P15 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P6 s t) (P15 s t) = ((4 : ℝ)) := by
    simp only [d2, P6, P15]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((529 : ℝ) / 576)) * hs + (((1 : ℝ) / 144)) * ht
  rw [e]
  linarith

theorem L_6_16 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P6 s t) (P16 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P6 s t) (P16 s t) = ((7 : ℝ)) := by
    simp only [d2, P6, P16]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((529 : ℝ) / 576)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_6_17 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P6 s t) (P17 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P6 s t) (P17 s t) = ((1 : ℝ)) := by
    simp only [d2, P6, P17]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_6_18 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P6 s t) (P18 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P6 s t) (P18 s t) = ((1 : ℝ)) := by
    simp only [d2, P6, P18]
    linear_combination (0 : ℝ) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_7_8 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P7 s t) (P8 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P7 s t) (P8 s t) = ((1 : ℝ)) := by
    simp only [d2, P7, P8]
    linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_7_9 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P7 s t) (P9 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P7 s t) (P9 s t) = ((1 : ℝ)) := by
    simp only [d2, P7, P9]
    linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_7_10 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P7 s t) (P10 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P7 s t) (P10 s t) = ((3 : ℝ)) := by
    simp only [d2, P7, P10]
    linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_7_11 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P7 s t) (P11 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P7 s t) (P11 s t) = ((3 : ℝ)) := by
    simp only [d2, P7, P11]
    linear_combination ((1 : ℝ)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_7_12 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P7 s t) (P12 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P7 s t) (P12 s t) = ((7 : ℝ)) := by
    simp only [d2, P7, P12]
    linear_combination (((9 : ℝ) / 4)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_7_13 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P7 s t) (P13 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P7 s t) (P13 s t) = (((1 : ℝ) / 24) * s * t + ((25 : ℝ) / 24)) := by
    simp only [d2, P7, P13]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((1 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_7_14 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P7 s t) (P14 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P7 s t) (P14 s t) = (((1 : ℝ) / 24) * s * t + ((71 : ℝ) / 24)) := by
    simp only [d2, P7, P14]
    linear_combination (((1 : ℝ) / 4)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_7_15 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P7 s t) (P15 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P7 s t) (P15 s t) = (((1 : ℝ) / 12) * s * t + ((37 : ℝ) / 12)) := by
    simp only [d2, P7, P15]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((121 : ℝ) / 576)) * hs + (((1 : ℝ) / 144)) * ht
  rw [e]
  linarith

theorem L_7_16 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P7 s t) (P16 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P7 s t) (P16 s t) = (((1 : ℝ) / 8) * s * t + ((169 : ℝ) / 24)) := by
    simp only [d2, P7, P16]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((121 : ℝ) / 576)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_7_17 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P7 s t) (P17 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P7 s t) (P17 s t) = (((1 : ℝ) / 12) * s * t + ((25 : ℝ) / 6)) := by
    simp only [d2, P7, P17]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((225 : ℝ) / 256)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_7_18 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P7 s t) (P18 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P7 s t) (P18 s t) = (((1 : ℝ) / 8) * s * t + ((221 : ℝ) / 24)) := by
    simp only [d2, P7, P18]
    linear_combination (((1 : ℝ) / 144) * t ^ 2 + ((289 : ℝ) / 144)) * hs + (((13 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_8_9 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P8 s t) (P9 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P8 s t) (P9 s t) = ((3 : ℝ)) := by
    simp only [d2, P8, P9]
    linear_combination ((1 : ℝ)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_8_10 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P8 s t) (P10 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P8 s t) (P10 s t) = ((4 : ℝ)) := by
    simp only [d2, P8, P10]
    linear_combination ((1 : ℝ)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_8_11 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P8 s t) (P11 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P8 s t) (P11 s t) = ((7 : ℝ)) := by
    simp only [d2, P8, P11]
    linear_combination (((9 : ℝ) / 4)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_8_12 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P8 s t) (P12 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P8 s t) (P12 s t) = ((12 : ℝ)) := by
    simp only [d2, P8, P12]
    linear_combination ((4 : ℝ)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_8_13 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P8 s t) (P13 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P8 s t) (P13 s t) = (((1 : ℝ) / 24) * s * t + ((71 : ℝ) / 24)) := by
    simp only [d2, P8, P13]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_8_14 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P8 s t) (P14 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P8 s t) (P14 s t) = (((47 : ℝ) / 12)) := by
    simp only [d2, P8, P14]
    linear_combination (0 : ℝ) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_8_15 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P8 s t) (P15 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P8 s t) (P15 s t) = (((1 : ℝ) / 12) * s * t + ((83 : ℝ) / 12)) := by
    simp only [d2, P8, P15]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((529 : ℝ) / 576)) * hs + (((1 : ℝ) / 144)) * ht
  rw [e]
  linarith

theorem L_8_16 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P8 s t) (P16 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P8 s t) (P16 s t) = (((1 : ℝ) / 12) * s * t + ((71 : ℝ) / 6)) := by
    simp only [d2, P8, P16]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((529 : ℝ) / 576)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_8_17 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P8 s t) (P17 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P8 s t) (P17 s t) = (((1 : ℝ) / 8) * s * t + ((215 : ℝ) / 24)) := by
    simp only [d2, P8, P17]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((529 : ℝ) / 256)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_8_18 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P8 s t) (P18 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P8 s t) (P18 s t) = (((1 : ℝ) / 6) * s * t + ((191 : ℝ) / 12)) := by
    simp only [d2, P8, P18]
    linear_combination (((1 : ℝ) / 144) * t ^ 2 + ((529 : ℝ) / 144)) * hs + (((13 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_9_10 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P9 s t) (P10 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P9 s t) (P10 s t) = ((1 : ℝ)) := by
    simp only [d2, P9, P10]
    linear_combination (0 : ℝ) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_9_11 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P9 s t) (P11 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P9 s t) (P11 s t) = ((1 : ℝ)) := by
    simp only [d2, P9, P11]
    linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_9_12 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P9 s t) (P12 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P9 s t) (P12 s t) = ((3 : ℝ)) := by
    simp only [d2, P9, P12]
    linear_combination ((1 : ℝ)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_9_13 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P9 s t) (P13 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P9 s t) (P13 s t) = (((1 : ℝ) / 12) * s * t + ((37 : ℝ) / 12)) := by
    simp only [d2, P9, P13]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((625 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_9_14 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P9 s t) (P14 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P9 s t) (P14 s t) = (((1 : ℝ) / 12) * s * t + ((83 : ℝ) / 12)) := by
    simp only [d2, P9, P14]
    linear_combination ((1 : ℝ)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_9_15 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P9 s t) (P15 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P9 s t) (P15 s t) = (((1 : ℝ) / 6) * s * t + ((25 : ℝ) / 6)) := by
    simp only [d2, P9, P15]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((1 : ℝ) / 576)) * hs + (((1 : ℝ) / 144)) * ht
  rw [e]
  linarith

theorem L_9_16 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P9 s t) (P16 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P9 s t) (P16 s t) = (((1 : ℝ) / 4) * s * t + ((109 : ℝ) / 12)) := by
    simp only [d2, P9, P16]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((1 : ℝ) / 576)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_9_17 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P9 s t) (P17 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P9 s t) (P17 s t) = (((1 : ℝ) / 6) * s * t + ((10 : ℝ) / 3)) := by
    simp only [d2, P9, P17]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((49 : ℝ) / 256)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_9_18 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P9 s t) (P18 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P9 s t) (P18 s t) = (((1 : ℝ) / 4) * s * t + ((89 : ℝ) / 12)) := by
    simp only [d2, P9, P18]
    linear_combination (((1 : ℝ) / 144) * t ^ 2 + ((121 : ℝ) / 144)) * hs + (((13 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_10_11 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P10 s t) (P11 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P10 s t) (P11 s t) = ((3 : ℝ)) := by
    simp only [d2, P10, P11]
    linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_10_12 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P10 s t) (P12 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P10 s t) (P12 s t) = ((4 : ℝ)) := by
    simp only [d2, P10, P12]
    linear_combination ((1 : ℝ)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_10_13 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P10 s t) (P13 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P10 s t) (P13 s t) = (((1 : ℝ) / 8) * s * t + ((169 : ℝ) / 24)) := by
    simp only [d2, P10, P13]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((625 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_10_14 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P10 s t) (P14 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P10 s t) (P14 s t) = (((1 : ℝ) / 12) * s * t + ((71 : ℝ) / 6)) := by
    simp only [d2, P10, P14]
    linear_combination ((1 : ℝ)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_10_15 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P10 s t) (P15 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P10 s t) (P15 s t) = (((1 : ℝ) / 4) * s * t + ((109 : ℝ) / 12)) := by
    simp only [d2, P10, P15]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((1 : ℝ) / 576)) * hs + (((1 : ℝ) / 144)) * ht
  rw [e]
  linarith

theorem L_10_16 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P10 s t) (P16 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P10 s t) (P16 s t) = (((1 : ℝ) / 3) * s * t + ((191 : ℝ) / 12)) := by
    simp only [d2, P10, P16]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((1 : ℝ) / 576)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_10_17 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P10 s t) (P17 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P10 s t) (P17 s t) = (((7 : ℝ) / 24) * s * t + ((175 : ℝ) / 24)) := by
    simp only [d2, P10, P17]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((49 : ℝ) / 256)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_10_18 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P10 s t) (P18 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P10 s t) (P18 s t) = (((5 : ℝ) / 12) * s * t + ((37 : ℝ) / 3)) := by
    simp only [d2, P10, P18]
    linear_combination (((1 : ℝ) / 144) * t ^ 2 + ((121 : ℝ) / 144)) * hs + (((13 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_11_12 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P11 s t) (P12 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P11 s t) (P12 s t) = ((1 : ℝ)) := by
    simp only [d2, P11, P12]
    linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht
  rw [e]
  linarith

theorem L_11_13 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P11 s t) (P13 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P11 s t) (P13 s t) = (((1 : ℝ) / 12) * s * t + ((25 : ℝ) / 6)) := by
    simp only [d2, P11, P13]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((2401 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_11_14 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P11 s t) (P14 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P11 s t) (P14 s t) = (((1 : ℝ) / 8) * s * t + ((215 : ℝ) / 24)) := by
    simp only [d2, P11, P14]
    linear_combination (((9 : ℝ) / 4)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_11_15 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P11 s t) (P15 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P11 s t) (P15 s t) = (((1 : ℝ) / 6) * s * t + ((10 : ℝ) / 3)) := by
    simp only [d2, P11, P15]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((169 : ℝ) / 576)) * hs + (((1 : ℝ) / 144)) * ht
  rw [e]
  linarith

theorem L_11_16 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P11 s t) (P16 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P11 s t) (P16 s t) = (((7 : ℝ) / 24) * s * t + ((175 : ℝ) / 24)) := by
    simp only [d2, P11, P16]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((169 : ℝ) / 576)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_11_17 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P11 s t) (P17 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P11 s t) (P17 s t) = (((1 : ℝ) / 8) * s * t + ((37 : ℝ) / 24)) := by
    simp only [d2, P11, P17]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((1 : ℝ) / 256)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_11_18 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P11 s t) (P18 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P11 s t) (P18 s t) = (((5 : ℝ) / 24) * s * t + ((89 : ℝ) / 24)) := by
    simp only [d2, P11, P18]
    linear_combination (((1 : ℝ) / 144) * t ^ 2 + ((25 : ℝ) / 144)) * hs + (((13 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_12_13 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P12 s t) (P13 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P12 s t) (P13 s t) = (((1 : ℝ) / 8) * s * t + ((221 : ℝ) / 24)) := by
    simp only [d2, P12, P13]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((5329 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_12_14 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P12 s t) (P14 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P12 s t) (P14 s t) = (((1 : ℝ) / 6) * s * t + ((191 : ℝ) / 12)) := by
    simp only [d2, P12, P14]
    linear_combination ((4 : ℝ)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_12_15 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P12 s t) (P15 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P12 s t) (P15 s t) = (((1 : ℝ) / 4) * s * t + ((89 : ℝ) / 12)) := by
    simp only [d2, P12, P15]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((625 : ℝ) / 576)) * hs + (((1 : ℝ) / 144)) * ht
  rw [e]
  linarith

theorem L_12_16 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P12 s t) (P16 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P12 s t) (P16 s t) = (((5 : ℝ) / 12) * s * t + ((37 : ℝ) / 3)) := by
    simp only [d2, P12, P16]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((625 : ℝ) / 576)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_12_17 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P12 s t) (P17 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P12 s t) (P17 s t) = (((5 : ℝ) / 24) * s * t + ((89 : ℝ) / 24)) := by
    simp only [d2, P12, P17]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((81 : ℝ) / 256)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_12_18 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P12 s t) (P18 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P12 s t) (P18 s t) = (((1 : ℝ) / 3) * s * t + ((59 : ℝ) / 12)) := by
    simp only [d2, P12, P18]
    linear_combination (((1 : ℝ) / 144) * t ^ 2 + ((1 : ℝ) / 144)) * hs + (((13 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_13_14 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P13 s t) (P14 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P13 s t) (P14 s t) = ((1 : ℝ)) := by
    simp only [d2, P13, P14]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_13_15 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P13 s t) (P15 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P13 s t) (P15 s t) = ((1 : ℝ)) := by
    simp only [d2, P13, P15]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_13_16 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P13 s t) (P16 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P13 s t) (P16 s t) = ((3 : ℝ)) := by
    simp only [d2, P13, P16]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 192)) * ht
  rw [e]
  linarith

theorem L_13_17 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P13 s t) (P17 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P13 s t) (P17 s t) = ((3 : ℝ)) := by
    simp only [d2, P13, P17]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((529 : ℝ) / 576)) * hs + (((1 : ℝ) / 192)) * ht
  rw [e]
  linarith

theorem L_13_18 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P13 s t) (P18 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P13 s t) (P18 s t) = ((7 : ℝ)) := by
    simp only [d2, P13, P18]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((529 : ℝ) / 256)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_14_15 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P14 s t) (P15 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P14 s t) (P15 s t) = ((3 : ℝ)) := by
    simp only [d2, P14, P15]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((529 : ℝ) / 576)) * hs + (((1 : ℝ) / 192)) * ht
  rw [e]
  linarith

theorem L_14_16 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P14 s t) (P16 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P14 s t) (P16 s t) = ((4 : ℝ)) := by
    simp only [d2, P14, P16]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((529 : ℝ) / 576)) * hs + (((1 : ℝ) / 144)) * ht
  rw [e]
  linarith

theorem L_14_17 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P14 s t) (P17 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P14 s t) (P17 s t) = ((7 : ℝ)) := by
    simp only [d2, P14, P17]
    linear_combination (((1 : ℝ) / 256) * t ^ 2 + ((529 : ℝ) / 256)) * hs + (((7 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_14_18 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P14 s t) (P18 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P14 s t) (P18 s t) = ((12 : ℝ)) := by
    simp only [d2, P14, P18]
    linear_combination (((1 : ℝ) / 144) * t ^ 2 + ((529 : ℝ) / 144)) * hs + (((1 : ℝ) / 48)) * ht
  rw [e]
  linarith

theorem L_15_16 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P15 s t) (P16 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P15 s t) (P16 s t) = ((1 : ℝ)) := by
    simp only [d2, P15, P16]
    linear_combination (0 : ℝ) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_15_17 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P15 s t) (P17 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P15 s t) (P17 s t) = ((1 : ℝ)) := by
    simp only [d2, P15, P17]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem L_15_18 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P15 s t) (P18 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P15 s t) (P18 s t) = ((3 : ℝ)) := by
    simp only [d2, P15, P18]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((529 : ℝ) / 576)) * hs + (((1 : ℝ) / 192)) * ht
  rw [e]
  linarith

theorem L_16_17 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P16 s t) (P17 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P16 s t) (P17 s t) = ((3 : ℝ)) := by
    simp only [d2, P16, P17]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 192)) * ht
  rw [e]
  linarith

theorem L_16_18 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P16 s t) (P18 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P16 s t) (P18 s t) = ((4 : ℝ)) := by
    simp only [d2, P16, P18]
    linear_combination (((1 : ℝ) / 576) * t ^ 2 + ((529 : ℝ) / 576)) * hs + (((1 : ℝ) / 144)) * ht
  rw [e]
  linarith

theorem L_17_18 (s t : ℝ) (H : Good s t) : 1 ≤ d2 (P17 s t) (P18 s t) := by
  obtain ⟨hs, ht, h1, h2, h3, h4, h5, h6⟩ := H
  have e : d2 (P17 s t) (P18 s t) = ((1 : ℝ)) := by
    simp only [d2, P17, P18]
    linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht
  rw [e]
  linarith

theorem E_0_7 (s t : ℝ) (H : Good s t) : d2 (pt s t 0) (pt s t 7) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P0 s t) (P7 s t) = 1
  simp only [d2, P0, P7]
  linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht

theorem E_0_8 (s t : ℝ) (H : Good s t) : d2 (pt s t 0) (pt s t 8) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P0 s t) (P8 s t) = 1
  simp only [d2, P0, P8]
  linear_combination (0 : ℝ) * hs + (0 : ℝ) * ht

theorem E_0_13 (s t : ℝ) (H : Good s t) : d2 (pt s t 0) (pt s t 13) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P0 s t) (P13 s t) = 1
  simp only [d2, P0, P13]
  linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht

theorem E_0_14 (s t : ℝ) (H : Good s t) : d2 (pt s t 0) (pt s t 14) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P0 s t) (P14 s t) = 1
  simp only [d2, P0, P14]
  linear_combination (0 : ℝ) * hs + (((1 : ℝ) / 576)) * ht

theorem E_1_7 (s t : ℝ) (H : Good s t) : d2 (pt s t 1) (pt s t 7) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P1 s t) (P7 s t) = 1
  simp only [d2, P1, P7]
  linear_combination (0 : ℝ) * hs + (0 : ℝ) * ht

theorem E_1_8 (s t : ℝ) (H : Good s t) : d2 (pt s t 1) (pt s t 8) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P1 s t) (P8 s t) = 1
  simp only [d2, P1, P8]
  linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht

theorem E_1_9 (s t : ℝ) (H : Good s t) : d2 (pt s t 1) (pt s t 9) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P1 s t) (P9 s t) = 1
  simp only [d2, P1, P9]
  linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht

theorem E_1_10 (s t : ℝ) (H : Good s t) : d2 (pt s t 1) (pt s t 10) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P1 s t) (P10 s t) = 1
  simp only [d2, P1, P10]
  linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht

theorem E_2_9 (s t : ℝ) (H : Good s t) : d2 (pt s t 2) (pt s t 9) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P2 s t) (P9 s t) = 1
  simp only [d2, P2, P9]
  linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht

theorem E_2_10 (s t : ℝ) (H : Good s t) : d2 (pt s t 2) (pt s t 10) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P2 s t) (P10 s t) = 1
  simp only [d2, P2, P10]
  linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht

theorem E_2_11 (s t : ℝ) (H : Good s t) : d2 (pt s t 2) (pt s t 11) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P2 s t) (P11 s t) = 1
  simp only [d2, P2, P11]
  linear_combination (0 : ℝ) * hs + (0 : ℝ) * ht

theorem E_2_12 (s t : ℝ) (H : Good s t) : d2 (pt s t 2) (pt s t 12) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P2 s t) (P12 s t) = 1
  simp only [d2, P2, P12]
  linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht

theorem E_3_6 (s t : ℝ) (H : Good s t) : d2 (pt s t 3) (pt s t 6) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P3 s t) (P6 s t) = 1
  simp only [d2, P3, P6]
  linear_combination (((1 : ℝ) / 144) * t ^ 2 + ((1 : ℝ) / 144)) * hs + (((1 : ℝ) / 48)) * ht

theorem E_3_11 (s t : ℝ) (H : Good s t) : d2 (pt s t 3) (pt s t 11) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P3 s t) (P11 s t) = 1
  simp only [d2, P3, P11]
  linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht

theorem E_3_12 (s t : ℝ) (H : Good s t) : d2 (pt s t 3) (pt s t 12) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P3 s t) (P12 s t) = 1
  simp only [d2, P3, P12]
  linear_combination (0 : ℝ) * hs + (0 : ℝ) * ht

theorem E_4_13 (s t : ℝ) (H : Good s t) : d2 (pt s t 4) (pt s t 13) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P4 s t) (P13 s t) = 1
  simp only [d2, P4, P13]
  linear_combination (0 : ℝ) * hs + (((1 : ℝ) / 576)) * ht

theorem E_4_14 (s t : ℝ) (H : Good s t) : d2 (pt s t 4) (pt s t 14) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P4 s t) (P14 s t) = 1
  simp only [d2, P4, P14]
  linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht

theorem E_4_15 (s t : ℝ) (H : Good s t) : d2 (pt s t 4) (pt s t 15) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P4 s t) (P15 s t) = 1
  simp only [d2, P4, P15]
  linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht

theorem E_4_16 (s t : ℝ) (H : Good s t) : d2 (pt s t 4) (pt s t 16) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P4 s t) (P16 s t) = 1
  simp only [d2, P4, P16]
  linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht

theorem E_5_15 (s t : ℝ) (H : Good s t) : d2 (pt s t 5) (pt s t 15) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P5 s t) (P15 s t) = 1
  simp only [d2, P5, P15]
  linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht

theorem E_5_16 (s t : ℝ) (H : Good s t) : d2 (pt s t 5) (pt s t 16) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P5 s t) (P16 s t) = 1
  simp only [d2, P5, P16]
  linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht

theorem E_5_17 (s t : ℝ) (H : Good s t) : d2 (pt s t 5) (pt s t 17) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P5 s t) (P17 s t) = 1
  simp only [d2, P5, P17]
  linear_combination (0 : ℝ) * hs + (((1 : ℝ) / 576)) * ht

theorem E_5_18 (s t : ℝ) (H : Good s t) : d2 (pt s t 5) (pt s t 18) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P5 s t) (P18 s t) = 1
  simp only [d2, P5, P18]
  linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht

theorem E_6_17 (s t : ℝ) (H : Good s t) : d2 (pt s t 6) (pt s t 17) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P6 s t) (P17 s t) = 1
  simp only [d2, P6, P17]
  linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht

theorem E_6_18 (s t : ℝ) (H : Good s t) : d2 (pt s t 6) (pt s t 18) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P6 s t) (P18 s t) = 1
  simp only [d2, P6, P18]
  linear_combination (0 : ℝ) * hs + (((1 : ℝ) / 576)) * ht

theorem E_7_8 (s t : ℝ) (H : Good s t) : d2 (pt s t 7) (pt s t 8) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P7 s t) (P8 s t) = 1
  simp only [d2, P7, P8]
  linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht

theorem E_7_9 (s t : ℝ) (H : Good s t) : d2 (pt s t 7) (pt s t 9) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P7 s t) (P9 s t) = 1
  simp only [d2, P7, P9]
  linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht

theorem E_9_10 (s t : ℝ) (H : Good s t) : d2 (pt s t 9) (pt s t 10) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P9 s t) (P10 s t) = 1
  simp only [d2, P9, P10]
  linear_combination (0 : ℝ) * hs + (0 : ℝ) * ht

theorem E_9_11 (s t : ℝ) (H : Good s t) : d2 (pt s t 9) (pt s t 11) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P9 s t) (P11 s t) = 1
  simp only [d2, P9, P11]
  linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht

theorem E_11_12 (s t : ℝ) (H : Good s t) : d2 (pt s t 11) (pt s t 12) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P11 s t) (P12 s t) = 1
  simp only [d2, P11, P12]
  linear_combination (((1 : ℝ) / 4)) * hs + (0 : ℝ) * ht

theorem E_13_14 (s t : ℝ) (H : Good s t) : d2 (pt s t 13) (pt s t 14) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P13 s t) (P14 s t) = 1
  simp only [d2, P13, P14]
  linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht

theorem E_13_15 (s t : ℝ) (H : Good s t) : d2 (pt s t 13) (pt s t 15) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P13 s t) (P15 s t) = 1
  simp only [d2, P13, P15]
  linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht

theorem E_15_16 (s t : ℝ) (H : Good s t) : d2 (pt s t 15) (pt s t 16) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P15 s t) (P16 s t) = 1
  simp only [d2, P15, P16]
  linear_combination (0 : ℝ) * hs + (((1 : ℝ) / 576)) * ht

theorem E_15_17 (s t : ℝ) (H : Good s t) : d2 (pt s t 15) (pt s t 17) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P15 s t) (P17 s t) = 1
  simp only [d2, P15, P17]
  linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht

theorem E_17_18 (s t : ℝ) (H : Good s t) : d2 (pt s t 17) (pt s t 18) = 1 := by
  obtain ⟨hs, ht, -⟩ := H
  show d2 (P17 s t) (P18 s t) = 1
  simp only [d2, P17, P18]
  linear_combination (((1 : ℝ) / 2304) * t ^ 2 + ((529 : ℝ) / 2304)) * hs + (((1 : ℝ) / 576)) * ht

theorem allpairs (s t : ℝ) (H : Good s t) :
    ∀ i j : Fin 19, i ≠ j → 1 ≤ d2 (pt s t i) (pt s t j) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact L_0_1 s t H
  · exact L_0_2 s t H
  · exact L_0_3 s t H
  · exact L_0_4 s t H
  · exact L_0_5 s t H
  · exact L_0_6 s t H
  · exact L_0_7 s t H
  · exact L_0_8 s t H
  · exact L_0_9 s t H
  · exact L_0_10 s t H
  · exact L_0_11 s t H
  · exact L_0_12 s t H
  · exact L_0_13 s t H
  · exact L_0_14 s t H
  · exact L_0_15 s t H
  · exact L_0_16 s t H
  · exact L_0_17 s t H
  · exact L_0_18 s t H
  · rw [d2_comm]; exact L_0_1 s t H
  · exact absurd rfl hij
  · exact L_1_2 s t H
  · exact L_1_3 s t H
  · exact L_1_4 s t H
  · exact L_1_5 s t H
  · exact L_1_6 s t H
  · exact L_1_7 s t H
  · exact L_1_8 s t H
  · exact L_1_9 s t H
  · exact L_1_10 s t H
  · exact L_1_11 s t H
  · exact L_1_12 s t H
  · exact L_1_13 s t H
  · exact L_1_14 s t H
  · exact L_1_15 s t H
  · exact L_1_16 s t H
  · exact L_1_17 s t H
  · exact L_1_18 s t H
  · rw [d2_comm]; exact L_0_2 s t H
  · rw [d2_comm]; exact L_1_2 s t H
  · exact absurd rfl hij
  · exact L_2_3 s t H
  · exact L_2_4 s t H
  · exact L_2_5 s t H
  · exact L_2_6 s t H
  · exact L_2_7 s t H
  · exact L_2_8 s t H
  · exact L_2_9 s t H
  · exact L_2_10 s t H
  · exact L_2_11 s t H
  · exact L_2_12 s t H
  · exact L_2_13 s t H
  · exact L_2_14 s t H
  · exact L_2_15 s t H
  · exact L_2_16 s t H
  · exact L_2_17 s t H
  · exact L_2_18 s t H
  · rw [d2_comm]; exact L_0_3 s t H
  · rw [d2_comm]; exact L_1_3 s t H
  · rw [d2_comm]; exact L_2_3 s t H
  · exact absurd rfl hij
  · exact L_3_4 s t H
  · exact L_3_5 s t H
  · exact L_3_6 s t H
  · exact L_3_7 s t H
  · exact L_3_8 s t H
  · exact L_3_9 s t H
  · exact L_3_10 s t H
  · exact L_3_11 s t H
  · exact L_3_12 s t H
  · exact L_3_13 s t H
  · exact L_3_14 s t H
  · exact L_3_15 s t H
  · exact L_3_16 s t H
  · exact L_3_17 s t H
  · exact L_3_18 s t H
  · rw [d2_comm]; exact L_0_4 s t H
  · rw [d2_comm]; exact L_1_4 s t H
  · rw [d2_comm]; exact L_2_4 s t H
  · rw [d2_comm]; exact L_3_4 s t H
  · exact absurd rfl hij
  · exact L_4_5 s t H
  · exact L_4_6 s t H
  · exact L_4_7 s t H
  · exact L_4_8 s t H
  · exact L_4_9 s t H
  · exact L_4_10 s t H
  · exact L_4_11 s t H
  · exact L_4_12 s t H
  · exact L_4_13 s t H
  · exact L_4_14 s t H
  · exact L_4_15 s t H
  · exact L_4_16 s t H
  · exact L_4_17 s t H
  · exact L_4_18 s t H
  · rw [d2_comm]; exact L_0_5 s t H
  · rw [d2_comm]; exact L_1_5 s t H
  · rw [d2_comm]; exact L_2_5 s t H
  · rw [d2_comm]; exact L_3_5 s t H
  · rw [d2_comm]; exact L_4_5 s t H
  · exact absurd rfl hij
  · exact L_5_6 s t H
  · exact L_5_7 s t H
  · exact L_5_8 s t H
  · exact L_5_9 s t H
  · exact L_5_10 s t H
  · exact L_5_11 s t H
  · exact L_5_12 s t H
  · exact L_5_13 s t H
  · exact L_5_14 s t H
  · exact L_5_15 s t H
  · exact L_5_16 s t H
  · exact L_5_17 s t H
  · exact L_5_18 s t H
  · rw [d2_comm]; exact L_0_6 s t H
  · rw [d2_comm]; exact L_1_6 s t H
  · rw [d2_comm]; exact L_2_6 s t H
  · rw [d2_comm]; exact L_3_6 s t H
  · rw [d2_comm]; exact L_4_6 s t H
  · rw [d2_comm]; exact L_5_6 s t H
  · exact absurd rfl hij
  · exact L_6_7 s t H
  · exact L_6_8 s t H
  · exact L_6_9 s t H
  · exact L_6_10 s t H
  · exact L_6_11 s t H
  · exact L_6_12 s t H
  · exact L_6_13 s t H
  · exact L_6_14 s t H
  · exact L_6_15 s t H
  · exact L_6_16 s t H
  · exact L_6_17 s t H
  · exact L_6_18 s t H
  · rw [d2_comm]; exact L_0_7 s t H
  · rw [d2_comm]; exact L_1_7 s t H
  · rw [d2_comm]; exact L_2_7 s t H
  · rw [d2_comm]; exact L_3_7 s t H
  · rw [d2_comm]; exact L_4_7 s t H
  · rw [d2_comm]; exact L_5_7 s t H
  · rw [d2_comm]; exact L_6_7 s t H
  · exact absurd rfl hij
  · exact L_7_8 s t H
  · exact L_7_9 s t H
  · exact L_7_10 s t H
  · exact L_7_11 s t H
  · exact L_7_12 s t H
  · exact L_7_13 s t H
  · exact L_7_14 s t H
  · exact L_7_15 s t H
  · exact L_7_16 s t H
  · exact L_7_17 s t H
  · exact L_7_18 s t H
  · rw [d2_comm]; exact L_0_8 s t H
  · rw [d2_comm]; exact L_1_8 s t H
  · rw [d2_comm]; exact L_2_8 s t H
  · rw [d2_comm]; exact L_3_8 s t H
  · rw [d2_comm]; exact L_4_8 s t H
  · rw [d2_comm]; exact L_5_8 s t H
  · rw [d2_comm]; exact L_6_8 s t H
  · rw [d2_comm]; exact L_7_8 s t H
  · exact absurd rfl hij
  · exact L_8_9 s t H
  · exact L_8_10 s t H
  · exact L_8_11 s t H
  · exact L_8_12 s t H
  · exact L_8_13 s t H
  · exact L_8_14 s t H
  · exact L_8_15 s t H
  · exact L_8_16 s t H
  · exact L_8_17 s t H
  · exact L_8_18 s t H
  · rw [d2_comm]; exact L_0_9 s t H
  · rw [d2_comm]; exact L_1_9 s t H
  · rw [d2_comm]; exact L_2_9 s t H
  · rw [d2_comm]; exact L_3_9 s t H
  · rw [d2_comm]; exact L_4_9 s t H
  · rw [d2_comm]; exact L_5_9 s t H
  · rw [d2_comm]; exact L_6_9 s t H
  · rw [d2_comm]; exact L_7_9 s t H
  · rw [d2_comm]; exact L_8_9 s t H
  · exact absurd rfl hij
  · exact L_9_10 s t H
  · exact L_9_11 s t H
  · exact L_9_12 s t H
  · exact L_9_13 s t H
  · exact L_9_14 s t H
  · exact L_9_15 s t H
  · exact L_9_16 s t H
  · exact L_9_17 s t H
  · exact L_9_18 s t H
  · rw [d2_comm]; exact L_0_10 s t H
  · rw [d2_comm]; exact L_1_10 s t H
  · rw [d2_comm]; exact L_2_10 s t H
  · rw [d2_comm]; exact L_3_10 s t H
  · rw [d2_comm]; exact L_4_10 s t H
  · rw [d2_comm]; exact L_5_10 s t H
  · rw [d2_comm]; exact L_6_10 s t H
  · rw [d2_comm]; exact L_7_10 s t H
  · rw [d2_comm]; exact L_8_10 s t H
  · rw [d2_comm]; exact L_9_10 s t H
  · exact absurd rfl hij
  · exact L_10_11 s t H
  · exact L_10_12 s t H
  · exact L_10_13 s t H
  · exact L_10_14 s t H
  · exact L_10_15 s t H
  · exact L_10_16 s t H
  · exact L_10_17 s t H
  · exact L_10_18 s t H
  · rw [d2_comm]; exact L_0_11 s t H
  · rw [d2_comm]; exact L_1_11 s t H
  · rw [d2_comm]; exact L_2_11 s t H
  · rw [d2_comm]; exact L_3_11 s t H
  · rw [d2_comm]; exact L_4_11 s t H
  · rw [d2_comm]; exact L_5_11 s t H
  · rw [d2_comm]; exact L_6_11 s t H
  · rw [d2_comm]; exact L_7_11 s t H
  · rw [d2_comm]; exact L_8_11 s t H
  · rw [d2_comm]; exact L_9_11 s t H
  · rw [d2_comm]; exact L_10_11 s t H
  · exact absurd rfl hij
  · exact L_11_12 s t H
  · exact L_11_13 s t H
  · exact L_11_14 s t H
  · exact L_11_15 s t H
  · exact L_11_16 s t H
  · exact L_11_17 s t H
  · exact L_11_18 s t H
  · rw [d2_comm]; exact L_0_12 s t H
  · rw [d2_comm]; exact L_1_12 s t H
  · rw [d2_comm]; exact L_2_12 s t H
  · rw [d2_comm]; exact L_3_12 s t H
  · rw [d2_comm]; exact L_4_12 s t H
  · rw [d2_comm]; exact L_5_12 s t H
  · rw [d2_comm]; exact L_6_12 s t H
  · rw [d2_comm]; exact L_7_12 s t H
  · rw [d2_comm]; exact L_8_12 s t H
  · rw [d2_comm]; exact L_9_12 s t H
  · rw [d2_comm]; exact L_10_12 s t H
  · rw [d2_comm]; exact L_11_12 s t H
  · exact absurd rfl hij
  · exact L_12_13 s t H
  · exact L_12_14 s t H
  · exact L_12_15 s t H
  · exact L_12_16 s t H
  · exact L_12_17 s t H
  · exact L_12_18 s t H
  · rw [d2_comm]; exact L_0_13 s t H
  · rw [d2_comm]; exact L_1_13 s t H
  · rw [d2_comm]; exact L_2_13 s t H
  · rw [d2_comm]; exact L_3_13 s t H
  · rw [d2_comm]; exact L_4_13 s t H
  · rw [d2_comm]; exact L_5_13 s t H
  · rw [d2_comm]; exact L_6_13 s t H
  · rw [d2_comm]; exact L_7_13 s t H
  · rw [d2_comm]; exact L_8_13 s t H
  · rw [d2_comm]; exact L_9_13 s t H
  · rw [d2_comm]; exact L_10_13 s t H
  · rw [d2_comm]; exact L_11_13 s t H
  · rw [d2_comm]; exact L_12_13 s t H
  · exact absurd rfl hij
  · exact L_13_14 s t H
  · exact L_13_15 s t H
  · exact L_13_16 s t H
  · exact L_13_17 s t H
  · exact L_13_18 s t H
  · rw [d2_comm]; exact L_0_14 s t H
  · rw [d2_comm]; exact L_1_14 s t H
  · rw [d2_comm]; exact L_2_14 s t H
  · rw [d2_comm]; exact L_3_14 s t H
  · rw [d2_comm]; exact L_4_14 s t H
  · rw [d2_comm]; exact L_5_14 s t H
  · rw [d2_comm]; exact L_6_14 s t H
  · rw [d2_comm]; exact L_7_14 s t H
  · rw [d2_comm]; exact L_8_14 s t H
  · rw [d2_comm]; exact L_9_14 s t H
  · rw [d2_comm]; exact L_10_14 s t H
  · rw [d2_comm]; exact L_11_14 s t H
  · rw [d2_comm]; exact L_12_14 s t H
  · rw [d2_comm]; exact L_13_14 s t H
  · exact absurd rfl hij
  · exact L_14_15 s t H
  · exact L_14_16 s t H
  · exact L_14_17 s t H
  · exact L_14_18 s t H
  · rw [d2_comm]; exact L_0_15 s t H
  · rw [d2_comm]; exact L_1_15 s t H
  · rw [d2_comm]; exact L_2_15 s t H
  · rw [d2_comm]; exact L_3_15 s t H
  · rw [d2_comm]; exact L_4_15 s t H
  · rw [d2_comm]; exact L_5_15 s t H
  · rw [d2_comm]; exact L_6_15 s t H
  · rw [d2_comm]; exact L_7_15 s t H
  · rw [d2_comm]; exact L_8_15 s t H
  · rw [d2_comm]; exact L_9_15 s t H
  · rw [d2_comm]; exact L_10_15 s t H
  · rw [d2_comm]; exact L_11_15 s t H
  · rw [d2_comm]; exact L_12_15 s t H
  · rw [d2_comm]; exact L_13_15 s t H
  · rw [d2_comm]; exact L_14_15 s t H
  · exact absurd rfl hij
  · exact L_15_16 s t H
  · exact L_15_17 s t H
  · exact L_15_18 s t H
  · rw [d2_comm]; exact L_0_16 s t H
  · rw [d2_comm]; exact L_1_16 s t H
  · rw [d2_comm]; exact L_2_16 s t H
  · rw [d2_comm]; exact L_3_16 s t H
  · rw [d2_comm]; exact L_4_16 s t H
  · rw [d2_comm]; exact L_5_16 s t H
  · rw [d2_comm]; exact L_6_16 s t H
  · rw [d2_comm]; exact L_7_16 s t H
  · rw [d2_comm]; exact L_8_16 s t H
  · rw [d2_comm]; exact L_9_16 s t H
  · rw [d2_comm]; exact L_10_16 s t H
  · rw [d2_comm]; exact L_11_16 s t H
  · rw [d2_comm]; exact L_12_16 s t H
  · rw [d2_comm]; exact L_13_16 s t H
  · rw [d2_comm]; exact L_14_16 s t H
  · rw [d2_comm]; exact L_15_16 s t H
  · exact absurd rfl hij
  · exact L_16_17 s t H
  · exact L_16_18 s t H
  · rw [d2_comm]; exact L_0_17 s t H
  · rw [d2_comm]; exact L_1_17 s t H
  · rw [d2_comm]; exact L_2_17 s t H
  · rw [d2_comm]; exact L_3_17 s t H
  · rw [d2_comm]; exact L_4_17 s t H
  · rw [d2_comm]; exact L_5_17 s t H
  · rw [d2_comm]; exact L_6_17 s t H
  · rw [d2_comm]; exact L_7_17 s t H
  · rw [d2_comm]; exact L_8_17 s t H
  · rw [d2_comm]; exact L_9_17 s t H
  · rw [d2_comm]; exact L_10_17 s t H
  · rw [d2_comm]; exact L_11_17 s t H
  · rw [d2_comm]; exact L_12_17 s t H
  · rw [d2_comm]; exact L_13_17 s t H
  · rw [d2_comm]; exact L_14_17 s t H
  · rw [d2_comm]; exact L_15_17 s t H
  · rw [d2_comm]; exact L_16_17 s t H
  · exact absurd rfl hij
  · exact L_17_18 s t H
  · rw [d2_comm]; exact L_0_18 s t H
  · rw [d2_comm]; exact L_1_18 s t H
  · rw [d2_comm]; exact L_2_18 s t H
  · rw [d2_comm]; exact L_3_18 s t H
  · rw [d2_comm]; exact L_4_18 s t H
  · rw [d2_comm]; exact L_5_18 s t H
  · rw [d2_comm]; exact L_6_18 s t H
  · rw [d2_comm]; exact L_7_18 s t H
  · rw [d2_comm]; exact L_8_18 s t H
  · rw [d2_comm]; exact L_9_18 s t H
  · rw [d2_comm]; exact L_10_18 s t H
  · rw [d2_comm]; exact L_11_18 s t H
  · rw [d2_comm]; exact L_12_18 s t H
  · rw [d2_comm]; exact L_13_18 s t H
  · rw [d2_comm]; exact L_14_18 s t H
  · rw [d2_comm]; exact L_15_18 s t H
  · rw [d2_comm]; exact L_16_18 s t H
  · rw [d2_comm]; exact L_17_18 s t H
  · exact absurd rfl hij

theorem fin3 : ∀ x y z u : Fin 3, x ≠ y → x ≠ z → y ≠ z → y ≠ u → z ≠ u → x = u := by
  decide

theorem good : Good (Real.sqrt 3) (Real.sqrt 47) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht : Real.sqrt 47 ^ 2 = 47 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have ht0 : 0 ≤ Real.sqrt 47 := Real.sqrt_nonneg 47
  have hst : (Real.sqrt 3 * Real.sqrt 47) ^ 2 = 141 := by rw [mul_pow, hs, ht]; norm_num
  have hst0 : 0 ≤ Real.sqrt 3 * Real.sqrt 47 := mul_nonneg hs0 ht0
  refine ⟨hs, ht, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

end OMA.P_mo_138866

open OMA.P_mo_138866 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_138866.main) := by
  intro h
  obtain ⟨c, hc⟩ := h (Finset.univ.image (pt (Real.sqrt 3) (Real.sqrt 47)))
  have mem : ∀ i, pt (Real.sqrt 3) (Real.sqrt 47) i ∈
      Finset.univ.image (pt (Real.sqrt 3) (Real.sqrt 47)) :=
    fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have edge : ∀ i j : Fin 19,
      d2 (pt (Real.sqrt 3) (Real.sqrt 47) i) (pt (Real.sqrt 3) (Real.sqrt 47) j) = 1 →
      c (pt (Real.sqrt 3) (Real.sqrt 47) i) ≠ c (pt (Real.sqrt 3) (Real.sqrt 47) j) := by
    intro i j he hcol
    have hne : pt (Real.sqrt 3) (Real.sqrt 47) i ≠ pt (Real.sqrt 3) (Real.sqrt 47) j := by
      intro heq
      rw [heq, d2_self] at he
      norm_num at he
    obtain ⟨a, ha, b, hb, hab, hlt⟩ := hc _ (mem i) _ (mem j) hne hcol
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hb
    have hkl : k ≠ l := fun hk => hab (by rw [hk])
    have := allpairs _ _ good k l hkl
    linarith
  have r0 : c (pt (Real.sqrt 3) (Real.sqrt 47) 0) = c (pt (Real.sqrt 3) (Real.sqrt 47) 1) :=
    fin3 _ _ _ _ (edge 0 7 (E_0_7 _ _ good)) (edge 0 8 (E_0_8 _ _ good)) (edge 7 8 (E_7_8 _ _ good)) (fun h => edge 1 7 (E_1_7 _ _ good) h.symm) (fun h => edge 1 8 (E_1_8 _ _ good) h.symm)
  have r1 : c (pt (Real.sqrt 3) (Real.sqrt 47) 1) = c (pt (Real.sqrt 3) (Real.sqrt 47) 2) :=
    fin3 _ _ _ _ (edge 1 9 (E_1_9 _ _ good)) (edge 1 10 (E_1_10 _ _ good)) (edge 9 10 (E_9_10 _ _ good)) (fun h => edge 2 9 (E_2_9 _ _ good) h.symm) (fun h => edge 2 10 (E_2_10 _ _ good) h.symm)
  have r2 : c (pt (Real.sqrt 3) (Real.sqrt 47) 2) = c (pt (Real.sqrt 3) (Real.sqrt 47) 3) :=
    fin3 _ _ _ _ (edge 2 11 (E_2_11 _ _ good)) (edge 2 12 (E_2_12 _ _ good)) (edge 11 12 (E_11_12 _ _ good)) (fun h => edge 3 11 (E_3_11 _ _ good) h.symm) (fun h => edge 3 12 (E_3_12 _ _ good) h.symm)
  have r3 : c (pt (Real.sqrt 3) (Real.sqrt 47) 0) = c (pt (Real.sqrt 3) (Real.sqrt 47) 4) :=
    fin3 _ _ _ _ (edge 0 13 (E_0_13 _ _ good)) (edge 0 14 (E_0_14 _ _ good)) (edge 13 14 (E_13_14 _ _ good)) (fun h => edge 4 13 (E_4_13 _ _ good) h.symm) (fun h => edge 4 14 (E_4_14 _ _ good) h.symm)
  have r4 : c (pt (Real.sqrt 3) (Real.sqrt 47) 4) = c (pt (Real.sqrt 3) (Real.sqrt 47) 5) :=
    fin3 _ _ _ _ (edge 4 15 (E_4_15 _ _ good)) (edge 4 16 (E_4_16 _ _ good)) (edge 15 16 (E_15_16 _ _ good)) (fun h => edge 5 15 (E_5_15 _ _ good) h.symm) (fun h => edge 5 16 (E_5_16 _ _ good) h.symm)
  have r5 : c (pt (Real.sqrt 3) (Real.sqrt 47) 5) = c (pt (Real.sqrt 3) (Real.sqrt 47) 6) :=
    fin3 _ _ _ _ (edge 5 17 (E_5_17 _ _ good)) (edge 5 18 (E_5_18 _ _ good)) (edge 17 18 (E_17_18 _ _ good)) (fun h => edge 6 17 (E_6_17 _ _ good) h.symm) (fun h => edge 6 18 (E_6_18 _ _ good) h.symm)
  exact edge 3 6 (E_3_6 _ _ good) (by rw [← r2, ← r1, ← r0, r3, r4, r5])
