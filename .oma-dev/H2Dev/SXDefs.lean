import Mathlib

/-!
# Su–Xia, "Almost all finite groups are 2-groups of class two" (arXiv:2610.11092): definitions

Section 2 objects, in a Lean-friendly form (blueprint: scratchpad/sx/blueprint.md, §1).

* `IsRoot p G`  : Su–Xia §2, "root" (γ₃^{(p)}(G) = 1), stated via Lemma 2.1 as
  `Φ(G) ≤ Z(G)` and `Φ(G)^p = 1`, plus `G` a `p`-group.
* `Param p d s` : the parameter space `P_{p,d,s}` of §2.2, with the unified polarization rule
  `π(v+w) = π v + π w + C(p,2)·β(v,w)` (linear for odd `p`, quadratic refinement for `p = 2`).
* `Adm`         : the admissible set `P*` (span of `β(V,V) ∪ π(V)` is `W`).
* `act`, `Gam`, `stab`, `SameOrbit` : the `Γ = GL(V) × GL(W)` action of §2.2.
* `Presents G y` : `y` is the parameter `y_G` of `G` for some choice of bases (§2.3).
  Commutator convention: Mathlib's `⁅x,y⁆ = x y x⁻¹ y⁻¹`. With it, in class 2,
  `(xy)^p = x^p y^p ⁅y,x⁆^{C(p,2)}`, so `π(v+w) = πv + πw − C(p,2)β(v,w)`; this agrees with `polar`
  because `C(p,2) ≡ 0 (mod p)` for odd `p` and `−β = β` for `p = 2`.
* `rootClasses p d s`, `B p d s`, `R p m` : `B_p(d,s)` and `R_p(m)` counted as `ncard` of a set of
  `FiniteGrp.{0}` isomorphism classes, matching `Erdos1160.g`.
-/

namespace SuXia

open scoped Classical
open CategoryTheory
open scoped commutatorElement

variable (p : ℕ)

/-- `D_d = d(d+1)/2 = d + C(d,2)` (Su–Xia §2.2). -/
def Dd (d : ℕ) : ℕ := d * (d + 1) / 2

/-- Su–Xia §2: a root (equivalently, by Lemma 2.1, `γ₃^{(p)}(G) = 1`). -/
def IsRoot (G : Type*) [Group G] : Prop :=
  IsPGroup p G ∧ frattini G ≤ Subgroup.center G ∧ ∀ x ∈ frattini G, x ^ p = 1

/-- `V = F_p^d`. -/
abbrev Vsp (d : ℕ) := Fin d → ZMod p
/-- `W = F_p^s`. -/
abbrev Wsp (s : ℕ) := Fin s → ZMod p

/-- Su–Xia §2.2: `P_{p,d,s}` (pairs `(β, π)`). -/
@[ext] structure Param (d s : ℕ) where
  β : Vsp p d →ₗ[ZMod p] Vsp p d →ₗ[ZMod p] Wsp p s
  alt : ∀ v, β v v = 0
  π : Vsp p d → Wsp p s
  polar : ∀ v w, π (v + w) = π v + π w + ((p.choose 2 : ℕ) : ZMod p) • β v w

variable {p}

/-- Su–Xia §2.2: admissible pairs `P*`. -/
def Adm {d s : ℕ} (y : Param p d s) : Prop :=
  Submodule.span (ZMod p) (Set.range (fun vw : Vsp p d × Vsp p d => y.β vw.1 vw.2) ∪
    Set.range y.π) = ⊤

variable (p) in
/-- `Γ_{p,d,s} = GL(V) × GL(W)`. -/
abbrev Gam (d s : ℕ) := (Vsp p d ≃ₗ[ZMod p] Vsp p d) × (Wsp p s ≃ₗ[ZMod p] Wsp p s)

/-- The action `(P,Q)·(β,π) = (Q∘β∘Λ²P⁻¹, Q∘π∘P⁻¹)` (Su–Xia §2.2). -/
def act {d s : ℕ} (g : Gam p d s) (y : Param p d s) : Param p d s where
  β := (y.β.compl₁₂ (g.1.symm : Vsp p d →ₗ[ZMod p] Vsp p d)
          (g.1.symm : Vsp p d →ₗ[ZMod p] Vsp p d)).compr₂ (g.2 : Wsp p s →ₗ[ZMod p] Wsp p s)
  alt v := by simp [y.alt]
  π v := g.2 (y.π (g.1.symm v))
  polar v w := by simp [y.polar]

/-- Stabilizer `Γ_y` as a set. -/
def stab {d s : ℕ} (y : Param p d s) : Set (Gam p d s) := {g | act g y = y}

/-- Same `Γ`-orbit. -/
def SameOrbit {d s : ℕ} (y y' : Param p d s) : Prop := ∃ g : Gam p d s, act g y = y'

variable (p) in
/-- Su–Xia §2.3: `y = (β,π)` is the parameter of `G` w.r.t. some identifications
`φ : G ↠ V` with kernel `Φ(G)` and `ψ : Φ(G) ≃ W`. -/
def Presents (G : Type*) [Group G] {d s : ℕ} (y : Param p d s) : Prop :=
  ∃ (φ : G →* Multiplicative (Vsp p d)) (ψ : frattini G ≃* Multiplicative (Wsp p s)),
    Function.Surjective φ ∧ φ.ker = frattini G ∧
    (∀ x x' : G, ∀ h : ⁅x, x'⁆ ∈ frattini G,
        Multiplicative.toAdd (ψ ⟨_, h⟩) = y.β (Multiplicative.toAdd (φ x)) (Multiplicative.toAdd (φ x'))) ∧
    (∀ x : G, ∀ h : x ^ p ∈ frattini G,
        Multiplicative.toAdd (ψ ⟨_, h⟩) = y.π (Multiplicative.toAdd (φ x)))

variable (p) in
/-- Root isomorphism classes with `|G/Φ| = p^d`, `|Φ| = p^s` (the set `R_p(d,s)` up to iso). -/
def rootClasses (d s : ℕ) : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | IsRoot p G ∧ Nat.card (G ⧸ frattini G) = p ^ d ∧
      Nat.card (frattini G) = p ^ s}

variable (p) in
/-- `B_p(d,s)`. -/
noncomputable def B (d s : ℕ) : ℕ := (rootClasses p d s).ncard

variable (p) in
/-- Root classes of order `p^m` (the set counted by `R_p(m)`). -/
def rootClassesOrd (m : ℕ) : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | IsRoot p G ∧ Nat.card G = p ^ m}

variable (p) in
/-- `R_p(m)`. -/
noncomputable def R (m : ℕ) : ℕ := (rootClassesOrd p m).ncard

/-- `λ(m) = 2m³/27 − 4m²/9`. -/
noncomputable def lam (m : ℝ) : ℝ := 2 * m ^ 3 / 27 - 4 * m ^ 2 / 9

/-- The H1 desk statement (Su–Xia Prop 8.5 upper half + Thm 1.2, k = t). -/
def H1Stmt : Prop :=
  ∀ t : ℕ, ∃ C : ℕ, ∀ b : ℕ,
    Nat.card (Σ x : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = 2 ^ b}),
      (Fin t → MulAut (Quotient.out x.1 : FiniteGrp.{0}))) ^ 27 * 2 ^ (8 * b ^ 2)
      ≤ 2 ^ (2 * b ^ 3 + 6 * t * b ^ 2 + C * (b + 1))

end SuXia
