import Mathlib

/-!
# Numerically solving for pseudo inverse of non-squared Vandermonde matrix

Source: https://mathoverflow.net/questions/270853 (nimamura, 27 May 2017).
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted): "I have a linear system to solve, set up as: $\bf{Ax}=\bf{b}$ with a
non-squared matrix A, [the $m \times (n+1)$ matrix whose $j$-th row is
$1, A_j, A_j^2, \dots, A_j^n$], where $m$ and $n$ satisfy $m<n$, and $A_{j} = \exp((i-1)a_j)$.
This $a_j$ satisfy $a_j >0$, and $i$ is an imaginary unit. [...] I applied SVD and Tikhonov
regularization to solve this system, but its solution is far from the true value. What method
can I use to solve this? Is there any analytical solution for this system?"

Only the last sentence is a precise mathematical question; the numerical part (which algorithm
behaves well in floating point) is not formalized.

Reading choices:
* The unknowns `x` and the right-hand side `b` are complex vectors (the matrix is complex).
  Rows are indexed by `Fin m`, columns by the exponents `0, 1, ..., n`, i.e. by `Fin (n + 1)`.
* The `a_j` are assumed pairwise distinct. The question does not say so, but without it two
  equal rows make the system inconsistent for most `b`, so no solution formula can exist.
* "Is there any analytical solution" is read as: for every `b` the system has a solution, and
  the full solution set is described, namely (as a comment on the question points out, "you have
  fewer equations than unknown, so $x$ is not uniquely determined") it is a translate of the
  kernel of `A`, whose dimension is exactly `n + 1 - m`. Since `m < n` this dimension is at least
  `2`, so solutions exist but are never unique. No particular formula for a solution is part of
  the statement.
-/

namespace OMA.S_mo_270853

/-- The node `A_j = exp((i - 1) a_j)` attached to a real parameter `a_j`. -/
noncomputable def node (a : ℝ) : ℂ := Complex.exp ((Complex.I - 1) * (a : ℂ))

/-- The `m × (n + 1)` matrix of the question: the entry in row `j` and column `k` is
`A_j ^ k`, for `k = 0, 1, ..., n`. -/
noncomputable def V (m n : ℕ) (a : Fin m → ℝ) : Matrix (Fin m) (Fin (n + 1)) ℂ :=
  fun j k => node (a j) ^ (k : ℕ)

/-- For `m < n` and pairwise distinct `a_j > 0`, the system `A x = b` is solvable for every
right-hand side `b`, and the kernel of `A` (so the set of all solutions, up to translation) has
complex dimension exactly `n + 1 - m`. -/
theorem main :
    ∀ (m n : ℕ) (a : Fin m → ℝ), m < n → (∀ j, 0 < a j) → Function.Injective a →
      (∀ b : Fin m → ℂ, ∃ x : Fin (n + 1) → ℂ, (V m n a).mulVec x = b) ∧
        Module.finrank ℂ (LinearMap.ker (V m n a).mulVecLin) = n + 1 - m := by
  sorry

end OMA.S_mo_270853
