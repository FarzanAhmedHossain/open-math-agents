import Mathlib

/-!
# Splitting a finite plane set into three parts with larger minimum distance

Source: https://mathoverflow.net/questions/138866
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted from the source):

> Consider a 2-dimensional Borsuk's theorem:
>
> > Every bounded set `S` in the plane can be partitioned into three parts with diameter smaller
> > than the diameter of `S`.
>
> I wonder if there are any results on variations of this problem which consider the following
> questions:
>
> * partitioning a **finite** plane set `S` into parts with the minimum of the distances between
>   its different points, larger than the minimum of the distances between different points
>   of `S`;
> * partitioning a **finite** plane set `S` into parts with minimum of the distances between its
>   different points, larger than the minimum of the distances between different points of `S`,
>   and/or with diameter, smaller than the diameter of `S`;
> * maybe other questions, connected with extremal characteristics of **finite** plane sets,
>   other than diameter?

This file formalizes the first bullet, as the analogue of the quoted planar Borsuk theorem:

  every finite plane set `S` can be partitioned into **three** parts, each of which has minimum
  distance (between its different points) strictly larger than the minimum distance `m(S)`
  between different points of `S`.

Reading choices (for the reviewer):

* The number of parts is `3`, as in the quoted planar Borsuk theorem the question is modelled on.
  (That `4` parts always suffice is a separate, positive fact and is not part of `main`.)
* The plane is `ℝ × ℝ` with the Euclidean distance. We work with the squared distance `d2`,
  which is a strictly increasing function of the distance, so all comparisons are unchanged.
* A partition into (at most) three parts is a colouring `c : ℝ × ℝ → Fin 3` (only its values on
  `S` matter; empty parts are allowed). A part with fewer than two points has no pair of different
  points and imposes no condition (vacuously fine).
* "The minimum distance of a part is larger than `m(S)`" is stated without `min`/`inf`: for every
  two different points `x, y` of `S` in the same part there are two different points `a, b` of `S`
  with `d2 a b < d2 x y`. For finite `S` this is equivalent, since `m(S)` is attained by a pair of
  `S`.
-/

namespace OMA.S_mo_138866

/-- Squared Euclidean distance in the plane `ℝ × ℝ`. -/
def d2 (p q : ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Claim (first bullet, three parts): every finite plane set `S` admits a colouring with three
colours such that any two different points of `S` with the same colour are farther apart than
some pair of different points of `S`, i.e. every colour class has minimum distance strictly
larger than the minimum distance of `S`. -/
theorem main :
    ∀ S : Finset (ℝ × ℝ), ∃ c : ℝ × ℝ → Fin 3,
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x = c y →
        ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ d2 a b < d2 x y := by
  sorry

end OMA.S_mo_138866
