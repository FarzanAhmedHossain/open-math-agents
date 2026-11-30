import Mathlib

/-!
# mo-160801: Does high min degree and high odd girth imply near bipartiteness?

Source: https://mathoverflow.net/questions/160801
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

Question (quoted from MathOverflow):

> Say $G$ has odd girth at least $k$ and min degree $2n/k$. There is a classical result by
> Andrasfai, Erdos, and Sos that says that $G$ is bipartite. (Odd girth is the length of the
> shortest odd cycle in a graph.)
>
> My question is, does this degrade gracefully? For instance, if the min degree is $n/100k$,
> can one remove some number of nodes or edges to get a bipartite graph?
>
> Any pointers would be appreciated.

## Model and reading choices

* Graphs are Mathlib's finite simple graphs `G : SimpleGraph V` on a `Fintype V`, with
  `n = Fintype.card V`.
* 'Odd girth at least `k`' is defined through walks: every closed walk of odd length has length
  at least `k` (`OddGirthAtLeast`). This is equivalent to 'every odd cycle has length `≥ k`',
  since a shortest odd closed walk is an odd cycle.
* 'Min degree `n/100k`' is read as `n ≤ 100 * k * deg v` for every vertex `v`.
* 'Bipartite after removing the vertex set `R`' (`BipartiteOff`) means there is a colouring
  `c : V → Bool` with `c u ≠ c v` for every edge `uv` with `u, v ∉ R`.
* Reading choice (a): we formalize vertex deletion. Deleting the vertices of `R` is at least as
  strong a conclusion as deleting the edges at `R`, and the natural edge version would ask for
  `o(n²)` edges; that version is not formalized here.
* Reading choice (b): 'some number' is read as `o(n)` for fixed `k` (the asker's 'degrade
  gracefully'; the MathOverflow answer discusses exactly whether 'a constant fraction of the
  vertices' must be removed). So `Claim` says: for every `k ≥ 3` and every `ε > 0` there is `N`
  such that every graph with `n ≥ N` vertices, odd girth `≥ k` and min degree `≥ n/(100k)`
  becomes bipartite after deleting at most `ε n` vertices.
* Not formalized: the variant in which `O(n/k)` deletions are allowed.
* `main` asserts `Claim`.
-/

namespace OMA.S_mo_160801

/-- Odd girth at least `k`: every closed walk of odd length has length at least `k`. -/
def OddGirthAtLeast {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ (v : V) (w : G.Walk v v), Odd w.length → k ≤ w.length

/-- `G` becomes bipartite after deleting the vertex set `R`: some 2-colouring is proper on
every edge with both ends outside `R`. -/
def BipartiteOff {V : Type} (G : SimpleGraph V) (R : Finset V) : Prop :=
  ∃ c : V → Bool, ∀ u v : V, u ∉ R → v ∉ R → G.Adj u v → c u ≠ c v

/-- The 'graceful degradation' claim: for fixed `k ≥ 3`, graphs with odd girth `≥ k` and min
degree `≥ n/(100k)` can be made bipartite by deleting `o(n)` vertices. -/
def Claim : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ eps : ℝ, 0 < eps → ∃ N : ℕ,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → OddGirthAtLeast G k →
      (∀ v : V, Fintype.card V ≤ 100 * k * G.degree v) →
      ∃ R : Finset V, (R.card : ℝ) ≤ eps * (Fintype.card V : ℝ) ∧ BipartiteOff G R

theorem main : Claim := by
  sorry

end OMA.S_mo_160801
