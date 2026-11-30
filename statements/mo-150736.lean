import Mathlib

/-!
# Checking absolute irreducibility of a matrix representation by linear algebra

Source: https://mathoverflow.net/questions/150736
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted from the source):

> Suppose I have an $n$-dimensional representation of a finitely generated group, and I want to
> know whether it is absolutely irreducible. This can, of course, be done if you are willing to
> compute the eigenspaces of the generators, but that involves working over the splitting field
> of the characteristic polynomial [...], but that is not what I would describe as pleasant. Is
> there anything more efficient? (note that I can, of course, diagonalize the generators
> numerically, but I am not sure what this tells me).

The answer given in the comments (Yves Cornulier): "The representation `ρ` of `G` is absolutely
irreducible iff `ρ(G)` linearly generates the algebra of matrices. So an algorithm is to compute
the rank [...] of the subspace spanned by `ρ(B_k)` [...] until it stabilizes [...] Then the
representation is absolutely irreducible iff `R = n^2`."

Reading choices (for the reviewer):

* `K` is an arbitrary field, `L = AlgebraicClosure K`, `G` is an arbitrary group (finite generation
  is what makes the criterion computable, via the stabilizing chain `V_0 = K·1`,
  `V_{i+1} = V_i + Σ_s s V_i` over the generators `s`; it is not needed for the criterion itself,
  so the statement is for every group), and the representation is a group hom
  `ρ : G →* GL_n(K)`, written `G →* (Matrix (Fin n) (Fin n) K)ˣ`.
* "Absolutely irreducible" means irreducible over the algebraic closure: no `L`-subspace `W` of
  `L^n` other than `0` and `L^n` is invariant under all `ρ(g)` (entries mapped into `L`).
  (For `n = 0` this holds vacuously, and so does the criterion; no separate convention is
  imposed.)
* The vague "anything more efficient?" is answered by the computable criterion from the comments:
  `ρ` is absolutely irreducible iff the `K`-linear span of `ρ(G)` inside `M_n(K)` has
  `K`-dimension `n^2`. This is decided by linear algebra over `K` alone, with no field extension.
  Complexity bounds and the stabilization of the chain (`≤ n^2` steps) are not formalized.
-/

namespace OMA.S_mo_150736

universe u v

/-- A matrix over `K` with its entries pushed into the algebraic closure `L` of `K`. -/
noncomputable def toClosure {K : Type u} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) (AlgebraicClosure K) :=
  A.map (algebraMap K (AlgebraicClosure K))

/-- `ρ` is absolutely irreducible: every `L`-subspace of `L^n` (with `L = AlgebraicClosure K`)
invariant under all the matrices `ρ(g)` (entries mapped into `L`) is `0` or all of `L^n`. -/
def IsAbsolutelyIrreducible {K : Type u} [Field K] {G : Type v} [Group G] {n : ℕ}
    (rho : G →* (Matrix (Fin n) (Fin n) K)ˣ) : Prop :=
  ∀ W : Submodule (AlgebraicClosure K) (Fin n → AlgebraicClosure K),
    (∀ g : G, ∀ w ∈ W, (toClosure (rho g : Matrix (Fin n) (Fin n) K)).mulVec w ∈ W) →
      W = ⊥ ∨ W = ⊤

/-- The linear-algebra criterion (Burnside): `ρ : G → GL_n(K)` is absolutely irreducible iff the
`K`-linear span of `ρ(G)` in `M_n(K)` has dimension `n^2`, i.e. `ρ(G)` linearly spans `M_n(K)`. -/
theorem main :
    ∀ (K : Type u) [Field K] (G : Type v) [Group G] (n : ℕ)
      (rho : G →* (Matrix (Fin n) (Fin n) K)ˣ),
      IsAbsolutelyIrreducible rho ↔
        Module.finrank K
          (Submodule.span K (Set.range fun g : G => (rho g : Matrix (Fin n) (Fin n) K))) =
          n ^ 2 := by
  sorry

end OMA.S_mo_150736
