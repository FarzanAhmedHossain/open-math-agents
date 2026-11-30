import OMAReductions.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1
import Mathlib
-- Step Kaplansky.idempotent_conjecture.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Kaplansky.idempotent_conjecture.R1.H2.R1.H1.R1.
-- Sparse-chain vanishing (the geometric core of the Bass trace argument), stated with Mathlib terms only.
-- Port of OpenAI openai/math (commit 3344da5, Apache-2.0), lean/OAI/RingTheory/BassTrace
-- (closure of OAI.BassTrace.Sparse.GraphGeometry.sparse_vanishing, SparseBounds.lean), adapted to Lean v4.33.1 /
-- Mathlib 0df444a: bundled into one file, OAI-internal names shortened, comments and blank lines removed,
-- plus a bridge from the Mathlib statement to OpenAI's chain complex. Ported by @FarzanAhmedHossain.
-- Written with Claude Code (AI-assisted).
section
namespace OAI
noncomputable section
namespace aE
namespace Chains
open scoped BigOperators
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
 [AddCommGroup N] [Module R N]
abbrev contraction (α : M →ₗ[R] R) : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
 CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) α
lemma Mz (α : M →ₗ[R] R) (x : ExteriorAlgebra R M) :
   contraction α (contraction α x) = 0 :=
 CliffordAlgebra.contractLeft_contractLeft α x
@[simp] lemma Ox (α : M →ₗ[R] R) :
   contraction α (1 : ExteriorAlgebra R M) = 0 :=
 CliffordAlgebra.contractLeft_one _ α
@[simp] lemma Rq (α : M →ₗ[R] R) (v : M) :
   contraction α (ExteriorAlgebra.ι R v) = algebraMap R _ (α v) :=
 CliffordAlgebra.contractLeft_ι _ α v
lemma oB (α : M →ₗ[R] R) (v : M) (x : ExteriorAlgebra R M) :
   contraction α (ExteriorAlgebra.ι R v * x) =
     α v • x - ExteriorAlgebra.ι R v * contraction α x :=
 CliffordAlgebra.contractLeft_ι_mul α v x
lemma N9 (α : M →ₗ[R] R) {v : M} (hv : α v = 1)
   (x : ExteriorAlgebra R M) :
   contraction α (ExteriorAlgebra.ι R v * x) +
     ExteriorAlgebra.ι R v * contraction α x = x := by
 rw [oB, hv, one_smul, sub_add_cancel]
lemma Ow (α : M →ₗ[R] R) (β : N →ₗ[R] R) (f : M →ₗ[R] N)
   (hf : ∀ v, β (f v) = α v) (x : ExteriorAlgebra R M) :
   contraction β (ExteriorAlgebra.map f x) =
     ExteriorAlgebra.map f (contraction α x) := by
 induction x using CliffordAlgebra.left_induction with
 | algebraMap r => simp [contraction, AlgHom.commutes]
 | add x y hx hy => simp only [map_add, hx, hy]
 | ι_mul x v hx =>
   change contraction β (ExteriorAlgebra.map f (ExteriorAlgebra.ι R v * x)) = _
   rw [map_mul, ExteriorAlgebra.map_apply_ι, oB, oB,
     hf, hx, map_sub, map_smul, map_mul, ExteriorAlgebra.map_apply_ι]
lemma kV (α : M →ₗ[R] R) {n : ℕ} (v : Fin (n+1) → M) :
   contraction α (ExteriorAlgebra.ιMulti R (n+1) v) =
     α (v 0) • ExteriorAlgebra.ιMulti R n (fun i => v i.succ) -
       ExteriorAlgebra.ι R (v 0) *
         contraction α (ExteriorAlgebra.ιMulti R n (fun i => v i.succ)) := by
 rw [ExteriorAlgebra.ιMulti_succ_apply, oB]
 rfl
lemma Mv (α : M →ₗ[R] R) (n : ℕ) (v : Fin (n+1) → M) :
   contraction α (ExteriorAlgebra.ιMulti R (n+1) v) =
     ∑ i : Fin (n+1), ((-1 : R)^i.val * α (v i)) •
       ExteriorAlgebra.ιMulti R n (fun j => v (i.succAbove j)) := by
 induction n with
 | zero =>
   rw [kV]
   simp
 | succ n ih =>
   rw [kV, ih]
   conv_rhs => rw [Fin.sum_univ_succ]
   simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
   rw [sub_eq_add_neg]
   congr 1
   rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
   apply Finset.sum_congr rfl
   intro i _
   rw [ExteriorAlgebra.ιMulti_succ_apply]
   simp only [Fin.val_succ, pow_succ, Matrix.vecTail, Function.comp_def, Fin.succ_succAbove_succ,
     Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i), mul_smul_comm,
     mul_neg, mul_one, neg_mul, neg_smul]
lemma wY (α : M →ₗ[R] R) (n : ℕ)
   {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^(n+1) M) :
   contraction α x ∈ ⋀[R]^n M := by
 rw [← ExteriorAlgebra.ιMulti_span_fixedDegree R (n+1)] at hx
 induction hx using Submodule.span_induction with
 | mem x hx =>
   obtain ⟨v, rfl⟩ := hx
   induction n with
   | zero =>
     rw [kV]
     simp only [ExteriorAlgebra.ιMulti_zero_apply, Ox, mul_zero, sub_zero]
     exact Submodule.smul_mem _ _ (by simp [ExteriorAlgebra.exteriorPower])
   | succ n ih =>
     rw [kV]
     apply Submodule.sub_mem
     · exact Submodule.smul_mem _ _ (ExteriorAlgebra.ιMulti_range R (n+1) ⟨_, rfl⟩)
     · have ht := ih (fun i => v i.succ)
       rw [ExteriorAlgebra.exteriorPower, pow_succ' ]
       exact Submodule.mul_mem_mul (LinearMap.mem_range.mpr ⟨v 0, rfl⟩) ht
 | zero => simp
 | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
 | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx
variable (Y : Type*)
abbrev Vectors := Y →₀ ℂ
abbrev Algebra := ExteriorAlgebra ℂ (Vectors Y)
noncomputable def augmentation : Vectors Y →ₗ[ℂ] ℂ :=
 Finsupp.linearCombination ℂ (fun _ : Y => (1 : ℂ))
noncomputable def boundary : Algebra Y →ₗ[ℂ] Algebra Y :=
 contraction (augmentation Y)
@[simp] lemma LG (y : Y) (c : ℂ) :
   augmentation Y (Finsupp.single y c) = c := by
 simp [augmentation]
lemma OC (x : Algebra Y) : boundary Y (boundary Y x) = 0 :=
 Mz _ x
end Chains
namespace Oriented
open scoped BigOperators
variable {Y A : Type*} [AddCommGroup A] [Module ℂ A]
abbrev Degree (Y : Type*) (n : ℕ) := ⋀[ℂ]^n (Y →₀ ℂ)
def wedge (n : ℕ) (v : Fin n → Y) : Degree Y n :=
 exteriorPower.ιMulti ℂ n (fun i => Finsupp.single (v i) 1)
lemma CX (n : ℕ) (v : Fin n → Y) (σ : Equiv.Perm (Fin n)) :
   wedge n (v ∘ σ) = Equiv.Perm.sign σ • wedge n v :=
 by simpa only [wedge, Function.comp_def] using
   (exteriorPower.ιMulti ℂ n).map_perm (fun i => Finsupp.single (v i) 1) σ
lemma g7 (n : ℕ) {v : Fin n → Y}
   (hv : ¬ Function.Injective v) : wedge n v = 0 := by
 apply (exteriorPower.ιMulti ℂ n).map_eq_zero_of_not_injective
 intro h
 exact hv fun i j hij => h (by simpa only using congrArg (fun y => Finsupp.single y (1 : ℂ)) hij)
structure jB (Y : Type*) (n : ℕ) (A : Type*) [AddCommGroup A] where
 toFun : (Fin n → Y) → A
 perm : ∀ v (σ : Equiv.Perm (Fin n)), toFun (v ∘ σ) = Equiv.Perm.sign σ • toFun v
 zero : ∀ v, ¬ Function.Injective v → toFun v = 0
instance {n : ℕ} : CoeFun (jB Y n A) (fun _ => (Fin n → Y) → A) :=
 ⟨jB.toFun⟩
variable [LinearOrder Y]
abbrev basis (n : ℕ) : Module.Basis (Set.powersetCard Y n) ℂ (Degree Y n) :=
 (Finsupp.basisSingleOne : Module.Basis Y ℂ (Y →₀ ℂ)).exteriorPower n
lemma gX (n : ℕ) (s : Set.powersetCard Y n) :
   basis n s = wedge n (Set.powersetCard.ofFinEmbEquiv.symm s) := by
 rw [exteriorPower.basis_apply]
 rfl
lemma AG {n : ℕ} (v : Fin n → Y) (hv : Function.Injective v) :
   ∃ (s : Set.powersetCard Y n) (σ : Equiv.Perm (Fin n)),
     v = (Set.powersetCard.ofFinEmbEquiv.symm s) ∘ σ := by
 classical
 let s : Set.powersetCard Y n :=
   ⟨Finset.univ.image v, by simpa using Finset.card_image_of_injective Finset.univ hv⟩
 let w : Fin n ↪o Y := Set.powersetCard.ofFinEmbEquiv.symm s
 have hs (i : Fin n) : v i ∈ s := by simp [s]
 have hw (i : Fin n) : ∃ j, w j = v i :=
   (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s (v i)).mpr (hs i)
 let f : Fin n → Fin n := fun i => (hw i).choose
 have hf (i : Fin n) : w (f i) = v i := (hw i).choose_spec
 have hfinj : Function.Injective f := by
   intro i j hij
   apply hv
   rw [← hf i, ← hf j, hij]
 let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f
   ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
 refine ⟨s, σ, ?_⟩
 funext i
 exact (hf i).symm
def jB.lift {n : ℕ} (f : jB Y n A) : Degree Y n →ₗ[ℂ] A :=
 (basis n).constr ℂ fun s => f (Set.powersetCard.ofFinEmbEquiv.symm s)
@[simp] lemma jB.Kw {n : ℕ} (f : jB Y n A)
   (v : Fin n → Y) : f.lift (wedge n v) = f v := by
 classical
 by_cases hv : Function.Injective v
 · obtain ⟨s, σ, rfl⟩ := AG v hv
   rw [CX, f.perm, ← gX]
   simp only [Units.smul_def, map_zsmul, jB.lift, Module.Basis.constr_basis]
 · rw [g7 n hv, map_zero, f.zero v hv]
lemma iF {n : ℕ} {f g : Degree Y n →ₗ[ℂ] A}
   (h : ∀ v, f (wedge n v) = g (wedge n v)) : f = g := by
 apply (basis n).ext
 intro s
 rw [gX]
 exact h _
lemma QN (n : ℕ) :
   Submodule.span ℂ (Set.range (wedge (Y := Y) n)) = ⊤ := by
 apply top_unique
 rw [← (basis n).span_eq]
 apply Submodule.span_mono
 rintro _ ⟨s, rfl⟩
 exact ⟨_, (gX n s).symm⟩
end Oriented
namespace ChainHomotopy
open scoped BigOperators
open Oriented
variable {Y : Type*}
def average (n : ℕ) (v : Fin n → Y) : Y →₀ ℂ :=
 (n : ℂ)⁻¹ • ∑ i, Finsupp.single (v i) 1
lemma Qr (n : ℕ) (v : Fin n → Y) (σ : Equiv.Perm (Fin n)) :
   average n (v ∘ σ) = average n v := by
 unfold average
 congr 1
 exact Equiv.sum_comp σ (fun y => Finsupp.single (v y) (1 : ℂ))
def cone (n : ℕ) (v : Y →₀ ℂ) : Degree Y n →ₗ[ℂ] Degree Y (n+1) where
 toFun x := ⟨ExteriorAlgebra.ι ℂ v * x, by
   change _ ∈ (ExteriorAlgebra.ι ℂ).range ^ (n+1)
   rw [pow_succ']
   exact Submodule.mul_mem_mul (LinearMap.mem_range.mpr ⟨v, rfl⟩) x.property⟩
 map_add' a b := by ext; exact mul_add _ _ _
 map_smul' a x := by ext; exact mul_smul_comm _ _ _
@[simp] lemma Kq (n : ℕ) (v : Y →₀ ℂ) (x : Degree Y n) :
   (cone n v x : Chains.Algebra Y) = ExteriorAlgebra.ι ℂ v * x := rfl
def d (n : ℕ) : Degree Y (n+1) →ₗ[ℂ] Degree Y n :=
 ((Chains.boundary Y).comp (Degree Y (n+1)).subtype).codRestrict _ fun x =>
   Chains.wY (Chains.augmentation Y) n x.property
@[simp] lemma Rr (n : ℕ) (x : Degree Y (n+1)) :
   (d n x : Chains.Algebra Y) = Chains.boundary Y x := rfl
lemma Qw (n : ℕ) (x : Degree Y (n+2)) : d n (d (n+1) x) = 0 := by
 ext
 exact Chains.OC _ _
lemma ML (n : ℕ) (v : Y →₀ ℂ) (hv : Chains.augmentation Y v = 1)
   (x : Degree Y n) (hx : Chains.boundary Y x = 0) :
   d n (cone n v x) = x := by
 ext
 change Chains.boundary Y (ExteriorAlgebra.ι ℂ v * (x : Chains.Algebra Y)) = _
 have he : Chains.boundary Y (ExteriorAlgebra.ι ℂ v * (x : Chains.Algebra Y)) +
     ExteriorAlgebra.ι ℂ v * Chains.boundary Y x = (x : Chains.Algebra Y) :=
   Chains.N9 (Chains.augmentation Y) hv (x : Chains.Algebra Y)
 simpa only [hx, mul_zero, add_zero] using he
def Ml {n : ℕ} (r : Degree Y n →ₗ[ℂ] Degree Y n) :
   jB Y n (Degree Y (n+1)) where
 toFun v := cone n (average n v) (r (wedge n v))
 perm v σ := by
   rw [Qr, CX]
   simp only [Units.smul_def, map_zsmul]
 zero v hv := by
   rw [g7 n hv, map_zero, map_zero]
variable [LinearOrder Y]
def coneLift {n : ℕ} (r : Degree Y n →ₗ[ℂ] Degree Y n) :
   Degree Y n →ₗ[ℂ] Degree Y (n+1) := (Ml r).lift
@[simp] lemma O1 {n : ℕ} (r : Degree Y n →ₗ[ℂ] Degree Y n)
   (v : Fin n → Y) :
   coneLift r (wedge n v) = cone n (average n v) (r (wedge n v)) :=
 (Ml r).Kw v
omit [LinearOrder Y] in
lemma uj (n : ℕ) (v : Fin (n+1) → Y) :
   d n (wedge (n+1) v) =
     ∑ i : Fin (n+1), (-1 : ℂ)^i.val • wedge n (fun j => v (i.succAbove j)) := by
 apply Subtype.ext
 change Chains.boundary Y (ExteriorAlgebra.ιMulti ℂ (n+1)
     (fun i => Finsupp.single (v i) 1)) = _
 rw [Chains.boundary, Chains.Mv]
 simp only [Chains.LG, mul_one, Submodule.coe_sum,
   Submodule.coe_smul, wedge, exteriorPower.ιMulti_apply_coe]
end ChainHomotopy
end aE
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE
namespace dW
section
open scoped BigOperators
open Oriented ChainHomotopy
variable {V : Type*} [LinearOrder V]
abbrev vertices {n : ℕ} (s : Set.powersetCard V n) : Fin n ↪o V :=
 Set.powersetCard.ofFinEmbEquiv.symm s
lemma kG {n : ℕ} (s : Set.powersetCard V n) (i : Fin n) : vertices s i ∈ s.val :=
 Finset.orderEmbOfFin_mem s.val s.property i
lemma mC {n : ℕ} (s : Set.powersetCard V n) : Set.range (vertices s) = s.val :=
 Finset.range_orderEmbOfFin s.val s.property
def c9 {n : ℕ} (s : Set.powersetCard V (n+1)) (i : Fin (n+1)) :
   Set.powersetCard V n :=
 ⟨s.val.erase (vertices s i), by simp [Finset.card_erase_of_mem (kG s i)]⟩
@[simp] lemma P8 {n : ℕ} (s : Set.powersetCard V (n+1)) (i : Fin (n+1)) :
   (c9 s i).val = s.val.erase (vertices s i) := rfl
lemma Aa {n : ℕ} (s : Set.powersetCard V (n+1)) (i : Fin (n+1)) :
   vertices (c9 s i) = i.succAboveOrderEmb.comp (vertices s) := by
 symm
 apply Finset.orderEmbOfFin_unique' (c9 s i).property
 intro j
 apply Finset.mem_erase.mpr
 exact ⟨fun h => Fin.succAbove_ne i j ((vertices s).injective h),kG s _⟩
lemma Jg (n : ℕ) (s : Set.powersetCard V (n+1)) :
   d n (basis (Y := V) (n+1) s) =
     ∑ i : Fin (n+1), (-1 : ℂ)^i.val • basis n (c9 s i) := by
 rw [gX,uj]
 apply Finset.sum_congr rfl
 intro i _
 rw [gX]
 congr 2
 exact congrArg (fun e : Fin n ↪o V => (e : Fin n → V)) (Aa s i).symm
lemma BU (n : ℕ) (s : Set.powersetCard V (n+1))
   (t : Set.powersetCard V n) :
   (basis n).repr (d n (basis (Y := V) (n+1) s)) t =
     ∑ i : Fin (n+1), if c9 s i = t then (-1 : ℂ)^i.val else 0 := by
 simp only [Jg,map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,
   Module.Basis.repr_self,Finsupp.single_apply,smul_eq_mul]
 apply Finset.sum_congr rfl
 intro i _
 split_ifs <;> simp_all
end
open scoped BigOperators
open Oriented ChainHomotopy
variable {V : Type*} [LinearOrder V] {n : ℕ}
lemma tK (s : Set.powersetCard V (n+1)) (i : Fin (n+1)) :
   insert (vertices s i) (c9 s i).val = s.val :=
 Finset.insert_erase (kG s i)
lemma Qg (s : Set.powersetCard V (n+1)) (i : Fin (n+1)) :
   vertices s i ∉ (c9 s i).val := Finset.notMem_erase _ _
lemma Dx (t : Set.powersetCard V n)
   {a b : Set.powersetCard V (n+1) × Fin (n+1)}
   (ha : c9 a.1 a.2 = t) (hb : c9 b.1 b.2 = t)
   (he : vertices a.1 a.2 = vertices b.1 b.2) : a = b := by
 have hs : a.1 = b.1 := by
   apply Subtype.ext
   rw [← tK a.1 a.2,← tK b.1 b.2,ha,hb,he]
 apply Prod.ext hs
 exact (vertices b.1).injective (by simpa only [hs] using he)
def j9 (F : Finset (Set.powersetCard V (n+1))) (t : Set.powersetCard V n) :
   Finset (Set.powersetCard V (n+1) × Fin (n+1)) :=
 (F ×ˢ Finset.univ).filter fun p => c9 p.1 p.2 = t
def M4 (F : Finset (Set.powersetCard V (n+1))) (t : Set.powersetCard V n) : Finset V :=
 (j9 F t).image fun p => vertices p.1 p.2
lemma Ov (F : Finset (Set.powersetCard V (n+1))) (t : Set.powersetCard V n) (u : V) :
   u ∈ M4 F t ↔ u ∉ t.val ∧ ∃ s ∈ F, s.val = insert u t.val := by
 constructor
 · intro h
   obtain ⟨⟨s,i⟩,hp,rfl⟩ := Finset.mem_image.mp h
   obtain ⟨hp,ht⟩ := Finset.mem_filter.mp hp
   have hs := (Finset.mem_product.mp hp).1
   refine ⟨ht ▸ Qg s i,s,hs,?_⟩
   rw [← tK s i,ht]
 · rintro ⟨hu,s,hs,he⟩
   have hus : u ∈ s.val := he ▸ Finset.mem_insert_self _ _
   obtain ⟨i,rfl⟩ := (show u ∈ Set.range (vertices s) from (mC s).symm ▸ hus)
   apply Finset.mem_image.mpr
   refine ⟨(s,i),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs,Finset.mem_univ _⟩,?_⟩,rfl⟩
   apply Subtype.ext
   simp only [P8,he,Finset.erase_insert hu]
lemma Mw (F : Finset (Set.powersetCard V (n+1))) (t : Set.powersetCard V n)
   {A : Type*} [AddCommMonoid A] (f : V → A) :
   ∑ p ∈ j9 F t, f (vertices p.1 p.2) = ∑ u ∈ M4 F t, f u := by
 symm
 apply Finset.sum_image
 intro a ha b hb he
 exact Dx t (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 he
lemma Ej (F : Finset (Set.powersetCard V (n+1)))
   (w : Set.powersetCard V (n+1) → ℂ) (t : Set.powersetCard V n) :
   (basis n).repr (d n (∑ s ∈ F, w s • basis (n+1) s)) t =
     ∑ p ∈ j9 F t, w p.1 * (-1 : ℂ)^p.2.val := by
 simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,
   BU,Finset.mul_sum]
 rw [j9,Finset.sum_filter,Finset.sum_product]
 apply Finset.sum_congr rfl
 intro s _
 apply Finset.sum_congr rfl
 intro i _
 split_ifs <;> simp
end dW
namespace Sparse.Orientation
section
open scoped BigOperators
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
def kR (n : ℕ) (v : Fin n → (Fin (n+1) → ℝ)) : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ :=
 { toFun := fun x => Matrix.detRowAlternating.curryLeft x v
   map_add' := fun x y => by simp
   map_smul' := fun c x => by simp }
@[simp] lemma wP (n : ℕ) (v : Fin n → (Fin (n+1) → ℝ))
   (x : Fin (n+1) → ℝ) : kR n v x = Matrix.det (Fin.cons x v) := rfl
lemma DN (n : ℕ) (v : Fin n → (Fin (n+1) → ℝ)) (j : Fin n) :
   kR n v (v j) = 0 := by
 rw [wP]
 apply Matrix.det_zero_of_row_eq (i := 0) (j := j.succ) (Fin.succ_ne_zero j).symm
 simp
end
lemma OL {n : ℕ} (v : Fin (n+1) → (Fin (n+1) → ℝ)) (i : Fin (n+1)) :
   Matrix.det (Fin.cons (v i) (fun j => v (i.succAbove j))) =
     (-1 : ℝ)^i.val * Matrix.det v := by
 have h := Matrix.detRowAlternating.neg_one_pow_smul_map_insertNth i (v i) (i.removeNth v)
 rw [Fin.insertNth_removeNth,Function.update_eq_self] at h
 change (-1 : ℤ) ^ i.val • Matrix.det v =
   Matrix.det (Fin.cons (v i) (fun j => v (i.succAbove j))) at h
 simpa only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using h.symm
lemma sP (k : ℕ) (a : ℝ) :
   Real.sign ((-1 : ℝ)^k * a) = (-1 : ℝ)^k * Real.sign a := by
 induction k with
 | zero => simp
 | succ k ih =>
   rw [pow_succ, mul_neg_one,neg_mul,Real.sign_neg,ih,neg_mul]
lemma sW {n : ℕ}
   (v : Fin (n+1) → (Fin (n+1) → ℝ)) (i : Fin (n+1)) :
   (Real.sign (Matrix.det v) : ℂ) * (-1 : ℂ)^i.val =
     (Real.sign (Matrix.det (Fin.cons (v i) (fun j => v (i.succAbove j)))) : ℂ) := by
 rw [OL,sP]
 simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one]
 exact mul_comm _ _
open scoped BigOperators
lemma Qo {n : ℕ} (v : Fin n → (Fin (n+1) → ℝ)) (i : Fin (n+1)) :
   Matrix.det (Fin.cons (Pi.single i 1) v) =
     (-1 : ℝ)^i.val * Matrix.det (fun j k => v j (i.succAbove k)) := by
 calc
   _ = ∑ j : Fin (n+1), (-1 : ℝ)^j.val * (if j = i then 1 else 0) *
       Matrix.det (fun a b => v a (j.succAbove b)) :=
     by
       have h := Matrix.det_succ_row_zero (Fin.cons (Pi.single i 1) v)
       change Matrix.det (Fin.cons (Pi.single i 1) v) =
         ∑ j : Fin (n+1), (-1 : ℝ)^j.val *
           (Pi.single i (1 : ℝ) : Fin (n+1) → ℝ) j *
           Matrix.det (fun a b => v a (j.succAbove b)) at h
       simpa only [Pi.single_apply] using h
   _ = _ := by
     rw [Finset.sum_eq_single i]
     · simp
     · intro j _ hji
       simp [hji]
     · simp
lemma NU {n : ℕ} (v : Fin n → (Fin (n+1) → ℝ)) (i : Fin (n+1)) :
   kR n v (Pi.single i 1) =
     (-1 : ℝ)^i.val * Matrix.det (fun j k => v j (i.succAbove k)) :=
 Qo v i
lemma Iw {n : ℕ} (v : Fin n → (Fin (n+1) → ℝ))
   (i : Fin (n+1)) (hi : ∀ j, v j i = 0) (k : Fin (n+1)) (hki : k ≠ i) :
   kR n v (Pi.single k 1) = 0 := by
 rw [wP]
 apply Matrix.det_eq_zero_of_column_eq_zero i
 intro j
 cases j using Fin.cases with
 | zero => simp [hki.symm]
 | succ j => exact hi j
lemma Bv {n : ℕ} (f : (Fin n → ℝ) →ₗ[ℝ] ℝ)
   (i : Fin n) (hf : ∀ k, k ≠ i → f (Pi.single k 1) = 0) (x : Fin n → ℝ) :
   f x = x i * f (Pi.single i 1) := by
 have hx : x = ∑ k : Fin n, x k • Pi.single k 1 := by
   funext j
   simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
 have hh := congrArg f hx
 rw [map_sum] at hh
 simp only [map_smul,smul_eq_mul] at hh
 rw [hh,Finset.sum_eq_single i]
 · intro k _ hki
   simp [hf k hki]
 · simp
lemma Lk {n : ℕ} (v : Fin n → (Fin (n+1) → ℝ)) (i : Fin (n+1)) :
   (if ∀ k, k ≠ i → kR n v (Pi.single k 1) = 0
      then Real.sign (kR n v (Pi.single i 1)) else 0) =
   (if ∀ j, v j i = 0 then
      (-1 : ℝ)^i.val * Real.sign (Matrix.det (fun j k => v j (i.succAbove k))) else 0) := by
 by_cases hi : ∀ j, v j i = 0
 · rw [ite_eq_left hi,ite_eq_left (fun k hki => Iw v i hi k hki),
     NU,sP]
 · rw [ite_eq_right hi]
   split_ifs with hf
   · have hz : kR n v (Pi.single i 1) = 0 := by
       by_contra hn
       apply hi
       intro j
       have h := Bv (kR n v) i hf (v j)
       rw [DN] at h
       exact (mul_eq_zero.mp h.symm).resolve_right hn
     simp only [hz,Real.sign_zero]
   · rfl
end Sparse.Orientation
namespace Fundamental
open scoped BigOperators
open dW Oriented ChainHomotopy Sparse.Orientation
variable {V : Type*} [LinearOrder V] {n : ℕ}
def chain (F : Finset (Set.powersetCard V (n+1))) (p : V → (Fin (n+1) → ℝ)) :
   Oriented.Degree V (n+1) :=
 ∑ s ∈ F, (Real.sign (Matrix.det (fun i => p (vertices s i))) : ℂ) • basis (n+1) s
lemma wO (F : Finset (Set.powersetCard V (n+1)))
   (p : V → (Fin (n+1) → ℝ)) (t : Set.powersetCard V n) :
   (basis n).repr (d n (chain F p)) t =
     ∑ u ∈ M4 F t, (Real.sign (kR n (fun i => p (vertices t i)) (p u)) : ℂ) := by
 rw [chain,Ej]
 rw [← Mw F t]
 apply Finset.sum_congr rfl
 intro a ha
 have ht := (Finset.mem_filter.mp ha).2
 rw [sW]
 congr 2
 rw [wP]
 congr 1
 funext i
 cases i using Fin.cases with
 | zero => rfl
 | succ i =>
   simp only [Fin.cons_succ]
   have h := congrArg (fun e : Fin n ↪o V => e i) (Aa a.1 a.2)
   rw [ht] at h
   exact congrArg p h.symm
end Fundamental
end aE
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE.Sparse
section
open Set Finset
open scoped Topology
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
lemma tD {s : Finset E} {v : E}
   (hv : v ∈ affineSpan ℝ (s : Set E)) :
   ∃ w : E → ℝ, ∑ x ∈ s, w x = 1 ∧ v = ∑ x ∈ s, w x • x := by
 classical
 have hv' : v ∈ affineSpan ℝ (Set.range (fun x : s => (x : E))) := by simpa using hv
 obtain ⟨w, hw, hvw⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hv'
 let w' : E → ℝ := fun x => if h : x ∈ s then w ⟨x, h⟩ else 0
 have hsum : ∑ x ∈ s, w' x = ∑ x : s, w x := by
   rw [← Finset.sum_attach]
   simp [w']
 refine ⟨w', hsum.trans hw, ?_⟩
 rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at hvw
 rw [← Finset.sum_attach]
 simpa [w'] using hvw
lemma wW {I : Type*} (s : Finset I) (w : I → ℝ)
   {c : ℝ} (hc : 0 < c) :
   ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ i ∈ s, 0 < δ * w i + (1-δ) * c := by
 have he : ∀ᶠ δ : ℝ in 𝓝 0, ∀ i ∈ s, 0 < δ * w i + (1-δ) * c := by
   apply (s.eventually_all).mpr
   intro i _
   have hcont : Continuous (fun δ : ℝ => δ * w i + (1-δ) * c) := by fun_prop
   exact hcont.continuousAt.eventually (eventually_gt_nhds (by simpa using hc))
 have he' := he.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
 have hlt := (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
   (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
 have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
 exact (hpos.and (hlt.and he')).exists
lemma j5 (s : Finset E) {w : E → ℝ}
   (hw : ∀ x ∈ s, 0 ≤ w x) (hsum : ∑ x ∈ s, w x = 1) :
   ∑ x ∈ s, w x • x ∈ convexHull ℝ (s : Set E) :=
 (convex_convexHull ℝ (s : Set E)).sum_mem hw hsum
   (fun _ hx => subset_convexHull ℝ (s : Set E) hx)
end
section
open Set Finset
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
lemma F9 [DecidableEq E] {F : Finset E} (hF : F.Nonempty) {u v : E}
   (huF : u ∉ F) (hvspan : v ∈ affineSpan ℝ ((insert u F : Finset E) : Set E))
   (f : E →ₗ[ℝ] ℝ) (b : ℝ) (hFb : ∀ x ∈ F, f x = b)
   (hu : b < f u) (hv : b < f v) :
   ∃ p, p ∈ convexHull ℝ ((insert u F : Finset E) : Set E) ∧
     p ∈ convexHull ℝ ((insert v F : Finset E) : Set E) ∧ b < f p := by
 classical
 obtain ⟨w, hw, hvw⟩ := tD hvspan
 have hsum : w u + ∑ x ∈ F, w x = 1 := by simpa [Finset.sum_insert huF] using hw
 have hfv : f v = w u * f u + (∑ x ∈ F, w x) * b := by
   rw [hvw, map_sum, Finset.sum_insert huF]
   simp only [map_smul, smul_eq_mul]
   rw [Finset.sum_congr rfl (fun x hx => congrArg (w x * ·) (hFb x hx))]
   rw [Finset.sum_mul]
 have hwu : 0 < w u := by
   have he : f v - b = w u * (f u - b) := by linear_combination hfv + b * hsum
   have hm : 0 < w u * (f u - b) := he ▸ sub_pos.mpr hv
   exact (mul_pos_iff_of_pos_right (sub_pos.mpr hu)).mp hm
 let c : ℝ := (F.card : ℝ)⁻¹
 have hc : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr hF.card_pos)
 have hcsum : ∑ _x ∈ F, c = 1 := by
   simp [c, ne_of_gt (Nat.cast_pos.mpr hF.card_pos : (0 : ℝ) < F.card)]
 let q : E := ∑ x ∈ F, c • x
 have hq : q ∈ convexHull ℝ (F : Set E) :=
   j5 F (fun _ _ => hc.le) hcsum
 have hfq : f q = b := by
   change f (∑ x ∈ F, c • x) = b
   simp only [map_sum, map_smul, smul_eq_mul]
   rw [Finset.sum_congr rfl (fun x hx => congrArg (c * ·) (hFb x hx)),
     ← Finset.sum_mul, hcsum, one_mul]
 obtain ⟨δ, hδ, hδ1, hδw⟩ := wW F w hc
 let r : E → ℝ := fun x => if x = u then 0 else c
 have hrF (x : E) (hx : x ∈ F) : r x = c := by
   simp [r, ne_of_mem_of_not_mem hx huF]
 have hru : r u = 0 := by simp [r]
 have hrsum : ∑ x ∈ insert u F, r x = 1 := by
   rw [Finset.sum_insert huF, hru, zero_add]
   rw [Finset.sum_congr rfl hrF]
   exact hcsum
 have hrq : ∑ x ∈ insert u F, r x • x = q := by
   rw [Finset.sum_insert huF, hru, zero_smul, zero_add]
   exact Finset.sum_congr rfl (fun x hx => by rw [hrF x hx])
 let z : E → ℝ := fun x => δ * w x + (1-δ) * r x
 have hz : ∀ x ∈ insert u F, 0 ≤ z x := by
   intro x hx
   rcases Finset.mem_insert.mp hx with rfl | hx
   · simp only [z, hru, mul_zero, add_zero]
     exact (mul_pos hδ hwu).le
   · simpa only [z, hrF x hx] using (hδw x hx).le
 have hzsum : ∑ x ∈ insert u F, z x = 1 := by
   simp only [z, Finset.sum_add_distrib, ← Finset.mul_sum, hw, hrsum]
   ring
 have hzp : ∑ x ∈ insert u F, z x • x = δ • v + (1-δ) • q := by
   simp only [z, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
   rw [← hvw, hrq]
 refine ⟨δ • v + (1-δ) • q, ?_, ?_, ?_⟩
 · rw [← hzp]
   exact j5 _ hz hzsum
 · apply (convex_convexHull ℝ ((insert v F : Finset E) : Set E))
     (subset_convexHull ℝ _ (Finset.mem_insert_self v F))
     ((convexHull_mono (show (F : Set E) ⊆ ((insert v F : Finset E) : Set E) from
       Finset.subset_insert _ _)) hq) hδ.le (sub_nonneg.mpr hδ1.le)
   ring
 · simp only [map_add, map_smul, smul_eq_mul, hfq]
   nlinarith [mul_pos hδ (sub_pos.mpr hv)]
end
section
open Set Finset
open scoped Classical
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
lemma lB {F : Finset E} (f : E →ₗ[ℝ] ℝ) (b : ℝ)
   (h : ∀ x ∈ F, f x = b) {p : E} (hp : p ∈ convexHull ℝ (F : Set E)) : f p = b := by
 have he : (F : Set E).EqOn f.toAffineMap (AffineMap.const ℝ E b) := h
 exact AffineMap.eqOn_affineSpan he (convexHull_subset_affineSpan _ hp)
lemma Jy (K : Geometry.SimplicialComplex ℝ E)
   {F : Finset E} (hF : F.Nonempty) {u v : E} (huF : u ∉ F) (hvF : v ∉ F)
   (huK : insert u F ∈ K.faces) (hvK : insert v F ∈ K.faces)
   (hspan : v ∈ affineSpan ℝ ((insert u F : Finset E) : Set E))
   (f : E →ₗ[ℝ] ℝ) (b : ℝ) (hFb : ∀ x ∈ F, f x = b)
   (hu : b < f u) (hv : b < f v) : u = v := by
 by_contra huv
 obtain ⟨p, hpu, hpv, hp⟩ := F9 hF huF hspan f b hFb hu hv
 have hinter : ((insert u F : Finset E) : Set E) ∩
     ((insert v F : Finset E) : Set E) = (F : Set E) := by
   ext x
   simp only [Finset.coe_insert, Set.mem_inter_iff, Set.mem_insert_iff]
   aesop
 have hpf := K.inter_subset_convexHull huK hvK ⟨hpu, hpv⟩
 rw [hinter] at hpf
 exact (ne_of_gt hp) (lB f b hFb hpf)
lemma Dw {s t : Finset E}
   (ht : AffineIndependent ℝ ((↑) : t → E))
   (hst : (t : Set E) ⊆ convexHull ℝ (s : Set E)) (hc : t.card = s.card) :
   affineSpan ℝ (t : Set E) = affineSpan ℝ (s : Set E) := by
 have hle : affineSpan ℝ (t : Set E) ≤ affineSpan ℝ (s : Set E) :=
   affineSpan_le.mpr (hst.trans (convexHull_subset_affineSpan _))
 by_contra hne
 have hlt := ht.card_lt_card_of_affineSpan_lt_affineSpan (lt_of_le_of_ne hle hne)
 omega
end
section
open Set Finset
open scoped Topology Classical
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Bw {F T : Finset E}
   (hF : AffineIndependent ℝ ((↑) : F → E)) (hTF : T ⊆ F)
   (w : E → ℝ) (hw : ∀ x ∈ F, 0 < w x) (hws : ∑ x ∈ F, w x = 1)
   (hq : (∑ x ∈ F, w x • x) ∈ convexHull ℝ (T : Set E)) : F ⊆ T := by
 classical
 obtain ⟨a,_,has,hap⟩ := Finset.mem_convexHull'.mp hq
 let a' : E → ℝ := fun x => if x ∈ T then a x else 0
 have hs : ∑ x ∈ F, a' x = 1 := by
   calc
     _ = ∑ x ∈ T, a' x := (Finset.sum_subset hTF (fun x _ hx => by simp [a',hx])).symm
     _ = ∑ x ∈ T, a x := Finset.sum_congr rfl (fun x hx => by simp [a',hx])
     _ = 1 := has
 have hp : ∑ x ∈ F, a' x • x = ∑ x ∈ F, w x • x := by
   calc
     _ = ∑ x ∈ T, a' x • x :=
       (Finset.sum_subset hTF (fun x _ hx => by simp [a',hx])).symm
     _ = ∑ x ∈ T, a x • x := Finset.sum_congr rfl (fun x hx => by simp [a',hx])
     _ = _ := hap
 have he := hF.eq_of_sum_eq_sum_subtype (hs.trans hws.symm) hp
 intro x hx
 by_contra hxt
 have hzero : w x = 0 := by simpa [a',hxt] using (he x hx).symm
 exact (ne_of_gt (hw x hx)) hzero
lemma wD (K : Geometry.SimplicialComplex ℝ E)
   {F T : Finset E} (hF : F ∈ K.faces) (hT : T ∈ K.faces)
   (w : E → ℝ) (hw : ∀ x ∈ F, 0 < w x) (hws : ∑ x ∈ F, w x = 1)
   (hq : (∑ x ∈ F, w x • x) ∈ convexHull ℝ (T : Set E)) : F ⊆ T := by
 classical
 have hqF := j5 F (fun x hx => (hw x hx).le) hws
 have hqI := K.inter_subset_convexHull hF hT ⟨hqF,hq⟩
 have hs := Bw (K.indep hF) Finset.inter_subset_left w hw hws
   (by simpa only [Finset.coe_inter] using hqI)
 exact hs.trans Finset.inter_subset_right
lemma rG (K : Geometry.SimplicialComplex ℝ E)
   (hK : K.faces.Finite) {F : Finset E} (hF : F ∈ K.faces)
   (w : E → ℝ) (hw : ∀ x ∈ F, 0 < w x) (hws : ∑ x ∈ F, w x = 1) :
   ∀ᶠ q in 𝓝 (∑ x ∈ F, w x • x),
     ∀ T ∈ K.faces, q ∈ convexHull ℝ (T : Set E) → F ⊆ T := by
 classical
 apply (hK.eventually_all).mpr
 intro T hT
 by_cases hFT : F ⊆ T
 · exact Filter.Eventually.of_forall (fun _ _ => hFT)
 · have hnot : (∑ x ∈ F, w x • x) ∉ convexHull ℝ (T : Set E) := by
     intro hq
     exact hFT (wD K hF hT w hw hws hq)
   have hc : IsClosed (convexHull ℝ (T : Set E)) := (T.finite_toSet.isCompact_convexHull ℝ).isClosed
   have he : ∀ᶠ q in 𝓝 (∑ x ∈ F, w x • x), q ∉ convexHull ℝ (T : Set E) :=
     hc.isOpen_compl.mem_nhds hnot
   exact he.mono (fun _ hq hh => False.elim (hq hh))
end
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem z9 (K : Geometry.SimplicialComplex ℝ E)
   (hK : K.faces.Finite) (hconv : Convex ℝ K.space)
   {F : Finset E} (hF : F ∈ K.faces)
   (hdim : ∀ T ∈ K.faces, T.card ≤ F.card+1)
   (f : E →ₗ[ℝ] ℝ) (b : ℝ) (hFb : ∀ x ∈ F, f x = b)
   {v : E} (hv : v ∈ K.space) (hfv : b < f v) :
   ∃ u ∉ F, insert u F ∈ K.faces ∧ b < f u := by
 classical
 have hFn := K.nonempty_of_mem_faces hF
 let c : ℝ := (F.card : ℝ)⁻¹
 have hc : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr hFn.card_pos)
 have hcs : ∑ _x ∈ F, c = 1 := by
   simp [c,ne_of_gt (Nat.cast_pos.mpr hFn.card_pos : (0:ℝ) < F.card)]
 let q : E := ∑ x ∈ F, c • x
 have hqF : q ∈ convexHull ℝ (F : Set E) :=
   j5 F (fun _ _ => hc.le) hcs
 have hfq : f q = b := lB f b hFb hqF
 have hev := rG K hK hF (fun _ => c) (fun _ _ => hc) hcs
 have hcont : Continuous (fun δ : ℝ => δ • v + (1-δ) • q) := by fun_prop
 have hlim : Filter.Tendsto (fun δ : ℝ => δ • v + (1-δ) • q) (𝓝 0) (𝓝 q) := by
   simpa using hcont.continuousAt.tendsto (x := 0)
 have he := (hlim.eventually hev).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
 have hlt := (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono
   (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
 have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
 obtain ⟨δ,hδ,hδ1,hδK⟩ := (hpos.and (hlt.and he)).exists
 have hδq : δ • v + (1-δ) • q ∈ K.space :=
   hconv hv (K.convexHull_subset_space hF hqF) hδ.le (sub_nonneg.mpr hδ1.le) (by ring)
 have hfδ : b < f (δ • v + (1-δ) • q) := by
   simp only [map_add,map_smul,smul_eq_mul,hfq]
   nlinarith [mul_pos hδ (sub_pos.mpr hfv)]
 obtain ⟨T,hT,hδT⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hδq
 have hFT := hδK T hT hδT
 have hne : F ≠ T := by
   intro heq
   subst T
   have heq := lB f b hFb hδT
   exact (ne_of_gt hfδ) heq
 have hcT : F.card+1 = T.card := by
   have hltc := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hFT,hne⟩)
   have hh := hdim T hT
   omega
 obtain ⟨u,hu,rfl⟩ := Finset.exists_eq_insert_iff.mpr ⟨hFT,hcT⟩
 refine ⟨u,hu,hT,?_⟩
 by_contra hfu
 have hleft : convexHull ℝ ((insert u F : Finset E) : Set E) ⊆ {x | f x ≤ b} := by
   apply convexHull_min _ (convex_halfSpace_le f.isLinear b)
   intro x hx
   rcases Finset.mem_insert.mp hx with rfl | hx
   · exact le_of_not_gt hfu
   · exact (hFb x hx).le
 exact (not_le_of_gt hfδ) (hleft hδT)
end
section
open Set Finset
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
lemma ju (S : Set E) (f : E →ₗ[ℝ] ℝ) (b : ℝ)
   (hS : ∀ x ∈ S, f x ≤ b) :
   convexHull ℝ S ∩ {x | f x = b} = convexHull ℝ (S ∩ {x | f x = b}) := by
 let T := convexHull ℝ (S ∩ {x | f x = b})
 let C := {x : E | f x ≤ b ∧ (f x = b → x ∈ T)}
 have hSC : S ⊆ C := by
   intro x hx
   exact ⟨hS x hx, fun he => subset_convexHull ℝ _ ⟨hx, he⟩⟩
 have hC : Convex ℝ C := by
   intro x hx y hy u v hu hv huv
   change f (u • x + v • y) ≤ b ∧ (f (u • x + v • y) = b → _)
   simp only [map_add, map_smul, smul_eq_mul]
   have hew : u*b + v*b = b := by rw [← add_mul, huv, one_mul]
   have hux : 0 ≤ u*(b-f x) := mul_nonneg hu (sub_nonneg.mpr hx.1)
   have hvy : 0 ≤ v*(b-f y) := mul_nonneg hv (sub_nonneg.mpr hy.1)
   refine ⟨?_, ?_⟩
   · nlinarith only [hew, hux, hvy]
   · intro he
     by_cases hu0 : u = 0
     · have hv1 : v = 1 := by linarith
       have hyb : f y = b := by simpa [hu0, hv1] using he
       simpa [hu0, hv1] using hy.2 hyb
     by_cases hv0 : v = 0
     · have hu1 : u = 1 := by linarith
       have hxb : f x = b := by simpa [hv0, hu1] using he
       simpa [hv0, hu1] using hx.2 hxb
     have hux0 : u*(b-f x) = 0 := by nlinarith only [he, hew, hux, hvy]
     have hvy0 : v*(b-f y) = 0 := by nlinarith only [he, hew, hux, hvy]
     have hxb : f x = b := (sub_eq_zero.mp ((mul_eq_zero.mp hux0).resolve_left hu0)).symm
     have hyb : f y = b := (sub_eq_zero.mp ((mul_eq_zero.mp hvy0).resolve_left hv0)).symm
     exact (convex_convexHull ℝ _) (hx.2 hxb) (hy.2 hyb) hu hv huv
 apply subset_antisymm
 · intro x hx
   exact (convexHull_min hSC hC hx.1).2 hx.2
 · intro x hx
   refine ⟨convexHull_mono Set.inter_subset_left hx, ?_⟩
   have he : (S ∩ {x | f x = b}).EqOn f.toAffineMap (AffineMap.const ℝ E b) := fun _ hy => hy.2
   exact AffineMap.eqOn_affineSpan he (convexHull_subset_affineSpan _ hx)
end
open Set Finset
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Kz (K : Geometry.SimplicialComplex ℝ E) {S T : Finset E}
   (hspace : K.space ⊆ convexHull ℝ (S : Set E)) (hT : T ∈ K.faces)
   (hc : T.card = S.card) : affineSpan ℝ (T : Set E) = affineSpan ℝ (S : Set E) :=
 Dw (K.indep hT) ((subset_convexHull ℝ _).trans
   ((K.convexHull_subset_space hT).trans hspace)) hc
def n6 (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
   (F : Finset E) : Finset E :=
 (hK.toFinset.biUnion id).filter (fun u => u ∉ F ∧ insert u F ∈ K.faces)
@[simp] lemma nZ (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
   (F : Finset E) (u : E) : u ∈ n6 K hK F ↔ u ∉ F ∧ insert u F ∈ K.faces := by
 simp only [n6,Finset.mem_filter,Finset.mem_biUnion,Set.Finite.mem_toFinset,id_eq]
 exact ⟨fun h => h.2,fun h => ⟨⟨insert u F,h.2,Finset.mem_insert_self _ _⟩,h⟩⟩
lemma Nz (K : Geometry.SimplicialComplex ℝ E) {S : Finset E}
   (hspace : K.space ⊆ convexHull ℝ (S : Set E)) :
   ∀ T ∈ K.faces, T.card ≤ S.card := by
 intro T hT
 exact (K.indep hT).card_le_card_of_subset_affineSpan ((subset_convexHull ℝ _).trans
   ((K.convexHull_subset_space hT).trans (hspace.trans (convexHull_subset_affineSpan _))))
lemma qw (K : Geometry.SimplicialComplex ℝ E)
   (hK : K.faces.Finite) {S F : Finset E}
   (hspace : K.space = convexHull ℝ (S : Set E)) (hF : F ∈ K.faces)
   (hc : F.card+1 = S.card) (f : E →ₗ[ℝ] ℝ) (b : ℝ)
   (hFb : ∀ x ∈ F, f x = b) :
   ((n6 K hK F).filter (fun u => b < f u)).card =
     if ∃ v ∈ S, b < f v then 1 else 0 := by
 let A := (n6 K hK F).filter (fun u => b < f u)
 have hAc : A.card ≤ 1 := by
   apply Finset.card_le_one.mpr
   intro u hu v hv
   obtain ⟨huA,hu⟩ := Finset.mem_filter.mp hu
   obtain ⟨hvA,hv⟩ := Finset.mem_filter.mp hv
   obtain ⟨huF,huK⟩ := (nZ K hK F u).mp huA
   obtain ⟨hvF,hvK⟩ := (nZ K hK F v).mp hvA
   apply Jy K (K.nonempty_of_mem_faces hF) huF hvF huK hvK _ f b hFb hu hv
   rw [Kz K hspace.subset huK (by simp [Finset.card_insert_of_notMem huF,hc])]
   exact convexHull_subset_affineSpan _ (hspace ▸ K.convexHull_subset_space hvK
     (subset_convexHull ℝ _ (Finset.mem_insert_self _ _)))
 have hAn : A.Nonempty ↔ ∃ v ∈ S, b < f v := by
   constructor
   · rintro ⟨u,hu⟩
     obtain ⟨huA,hu⟩ := Finset.mem_filter.mp hu
     have huK := ((nZ K hK F u).mp huA).2
     by_contra hn
     push Not at hn
     have hh : convexHull ℝ (S : Set E) ⊆ {x | f x ≤ b} :=
       convexHull_min hn (convex_halfSpace_le f.isLinear b)
     exact (not_le_of_gt hu) (hh (hspace ▸ K.convexHull_subset_space huK
       (subset_convexHull ℝ _ (Finset.mem_insert_self _ _))))
   · rintro ⟨v,hv,hfv⟩
     obtain ⟨u,hu,huK,hfu⟩ := z9 K hK
       (hspace.symm ▸ convex_convexHull ℝ (S : Set E)) hF
       (fun T hT => hc ▸ Nz K hspace.subset T hT) f b hFb
       (hspace.symm ▸ subset_convexHull ℝ (S : Set E) hv) hfv
     exact ⟨u,Finset.mem_filter.mpr ⟨(nZ K hK F u).mpr ⟨hu,huK⟩,hfu⟩⟩
 change A.card = _
 split_ifs with h
 · have := (hAn.mpr h).card_pos
   omega
 · have := not_congr hAn |>.mpr h
   simp only [Finset.not_nonempty_iff_eq_empty.mp this,Finset.card_empty]
end aE.Sparse
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE
namespace Sparse
open Set Finset
open scoped Classical
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Qk {A : Finset E} (f : E → ℝ) :
   ∑ u ∈ A, Real.sign (f u) =
     ((A.filter (fun u => 0 < f u)).card : ℝ) - ((A.filter (fun u => f u < 0)).card : ℝ) := by
 have he (u : E) : Real.sign (f u) =
     (if 0 < f u then (1 : ℝ) else 0) - (if f u < 0 then 1 else 0) := by
   rcases lt_trichotomy (f u) 0 with h | h | h
   · simp [Real.sign_of_neg h,h,not_lt_of_ge h.le]
   · simp [h]
   · simp [Real.sign_of_pos h,h,not_lt_of_ge h.le]
 simp_rw [he]
 rw [Finset.sum_sub_distrib,Finset.sum_boole,Finset.sum_boole]
lemma Gw (K : Geometry.SimplicialComplex ℝ E)
   (hK : K.faces.Finite) {S F : Finset E}
   (hspace : K.space = convexHull ℝ (S : Set E)) (hF : F ∈ K.faces)
   (hc : F.card+1 = S.card) (f : E →ₗ[ℝ] ℝ) (b : ℝ)
   (hFb : ∀ x ∈ F, f x = b) :
   ∑ u ∈ n6 K hK F, Real.sign (f u-b) =
     (if ∃ v ∈ S, b < f v then (1:ℝ) else 0) -
     (if ∃ v ∈ S, f v < b then (1:ℝ) else 0) := by
 rw [Qk]
 simp only [sub_pos,sub_neg]
 rw [qw K hK hspace hF hc f b hFb]
 have hn := qw K hK hspace hF hc (-f) (-b)
   (fun x hx => by simp [hFb x hx])
 simp only [LinearMap.neg_apply,neg_lt_neg_iff] at hn
 rw [hn]
 split_ifs <;> norm_num
lemma qV {S F : Finset E}
   (hF : AffineIndependent ℝ ((↑) : F → E)) (hc : F.card+1 = S.card)
   (hFS : (F : Set E) ⊆ convexHull ℝ (S : Set E))
   (f : E →ₗ[ℝ] ℝ) (b : ℝ) (hFb : ∀ x ∈ F, f x = b)
   (hSb : ∀ x ∈ S, f x ≤ b) (hne : ∃ x ∈ S, f x ≠ b) :
   ∃! v, v ∈ S ∧ f v ≠ b := by
 let T := S.filter (fun x => f x = b)
 have hFT : (F : Set E) ⊆ convexHull ℝ (T : Set E) := by
   intro x hx
   have hh : x ∈ convexHull ℝ (S : Set E) ∩ {x | f x = b} := ⟨hFS hx,hFb x hx⟩
   rw [ju (S : Set E) f b hSb] at hh
   have heq : (S : Set E) ∩ {x | f x = b} = (T : Set E) := by
     ext y
     simp only [T,Set.mem_inter_iff,Set.mem_ofPred,Finset.mem_coe,Finset.mem_filter]
   rw [heq] at hh
   exact hh
 have hcard := hF.card_le_card_of_subset_affineSpan (hFT.trans (convexHull_subset_affineSpan _))
 have hcount := Finset.card_filter_add_card_filter_not (s := S) (fun x => f x = b)
 have hnot : (S.filter (fun x => f x ≠ b)).Nonempty := by
   obtain ⟨x,hx,hnx⟩ := hne
   exact ⟨x,Finset.mem_filter.mpr ⟨hx,hnx⟩⟩
 have hone : (S.filter (fun x => f x ≠ b)).card = 1 := by
   have := hnot.card_pos
   change T.card + (S.filter (fun x => f x ≠ b)).card = S.card at hcount
   omega
 obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hone
 refine ⟨v,?_,?_⟩
 · have : v ∈ S.filter (fun x => f x ≠ b) := hv ▸ Finset.mem_singleton_self v
   exact Finset.mem_filter.mp this
 · intro w hw
   have : w ∈ S.filter (fun x => f x ≠ b) := Finset.mem_filter.mpr hw
   rw [hv,Finset.mem_singleton] at this
   exact this
end
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma DZ {S F : Finset E}
   (hF : AffineIndependent ℝ ((↑) : F → E)) (hc : F.card+1 = S.card)
   (hFS : (F : Set E) ⊆ convexHull ℝ (S : Set E))
   (f : E →ₗ[ℝ] ℝ) (b : ℝ) (hFb : ∀ x ∈ F, f x = b) :
   ∑ v ∈ S, (if ∀ w ∈ S, w ≠ v → f w = b then Real.sign (f v-b) else 0) =
     (if ∃ v ∈ S, b < f v then (1:ℝ) else 0) -
     (if ∃ v ∈ S, f v < b then (1:ℝ) else 0) := by
 by_cases hp : ∃ v ∈ S, b < f v
 · obtain ⟨p,hpS,hpv⟩ := hp
   by_cases hn : ∃ v ∈ S, f v < b
   · obtain ⟨q,hqS,hqv⟩ := hn
     have hpq : p ≠ q := by intro h; subst q; linarith
     have hz (v : E) (_ : v ∈ S) :
         (if ∀ w ∈ S, w ≠ v → f w = b then Real.sign (f v-b) else 0) = 0 := by
       have hh : ¬ ∀ w ∈ S, w ≠ v → f w = b := by
         intro hh
         by_cases hv : p = v
         · have := hh q hqS (by simpa [← hv] using hpq.symm)
           linarith
         · have := hh p hpS hv
           linarith
       simp only [hh,ite_false]
     rw [Finset.sum_eq_zero hz]
     simp only [show ∃ v ∈ S, b < f v from ⟨p,hpS,hpv⟩,
       show ∃ v ∈ S, f v < b from ⟨q,hqS,hqv⟩,ite_true,sub_self]
   · have hs : ∀ w ∈ S, b ≤ f w := by
       intro w hw
       exact le_of_not_gt (fun hh => hn ⟨w,hw,hh⟩)
     obtain ⟨v,⟨hv,hvn⟩,huniq⟩ := qV hF hc hFS (-f) (-b)
       (fun x hx => by simp [hFb x hx])
       (fun x hx => by simpa only [LinearMap.neg_apply,neg_le_neg_iff] using hs x hx)
       ⟨p,hpS,by intro he; have hh : -f p = -b := he; linarith⟩
     have hvp : b < f v := by
       have hvne : f v ≠ b := by intro he; apply hvn; simp only [LinearMap.neg_apply,he]
       exact lt_of_le_of_ne (hs v hv) hvne.symm
     have hzero (w : E) (hw : w ∈ S) (hwv : w ≠ v) : f w = b := by
       by_contra hh
       exact hwv (huniq w ⟨hw,by intro he; have he : -f w = -b := he; exact hh (by linarith)⟩)
     rw [Finset.sum_eq_single v]
     · rw [ite_eq_left hzero]
       simp only [ite_true,Real.sign_of_pos (sub_pos.mpr hvp),
         show ∃ v ∈ S, b < f v from ⟨p,hpS,hpv⟩,hn,ite_false,sub_zero]
     · intro w hw hwv
       simp only [hzero w hw hwv,sub_self,Real.sign_zero,ite_self]
     · exact fun hh => (hh hv).elim
 · by_cases hn : ∃ v ∈ S, f v < b
   · obtain ⟨q,hqS,hqv⟩ := hn
     have hs : ∀ w ∈ S, f w ≤ b := by
       intro w hw
       exact le_of_not_gt (fun hh => hp ⟨w,hw,hh⟩)
     obtain ⟨v,⟨hv,hvn⟩,huniq⟩ := qV hF hc hFS f b hFb hs
       ⟨q,hqS,ne_of_lt hqv⟩
     have hvn : f v < b := lt_of_le_of_ne (hs v hv) hvn
     have hzero (w : E) (hw : w ∈ S) (hwv : w ≠ v) : f w = b := by
       by_contra hh
       exact hwv (huniq w ⟨hw,hh⟩)
     rw [Finset.sum_eq_single v]
     · rw [ite_eq_left hzero]
       simp only [ite_true,Real.sign_of_neg (sub_neg.mpr hvn),hp,
         show ∃ v ∈ S, f v < b from ⟨q,hqS,hqv⟩,ite_false,zero_sub]
     · intro w hw hwv
       simp only [hzero w hw hwv,sub_self,Real.sign_zero,ite_self]
     · exact fun hh => (hh hv).elim
   · have hs (w : E) (hw : w ∈ S) : f w = b :=
       le_antisymm (le_of_not_gt (fun hh => hp ⟨w,hw,hh⟩))
         (le_of_not_gt (fun hh => hn ⟨w,hw,hh⟩))
     rw [Finset.sum_eq_zero (fun w hw => by
       simp only [hs w hw,sub_self,Real.sign_zero,ite_self])]
     simp only [hp,hn,ite_false,sub_self]
lemma Iq (K : Geometry.SimplicialComplex ℝ E)
   (hK : K.faces.Finite) {S F : Finset E}
   (hspace : K.space = convexHull ℝ (S : Set E)) (hF : F ∈ K.faces)
   (hc : F.card+1 = S.card) (f : E →ₗ[ℝ] ℝ) (b : ℝ)
   (hFb : ∀ x ∈ F, f x = b) :
   ∑ u ∈ n6 K hK F, Real.sign (f u-b) =
     ∑ v ∈ S, (if ∀ w ∈ S, w ≠ v → f w = b then Real.sign (f v-b) else 0) := by
 rw [Gw K hK hspace hF hc f b hFb]
 symm
 exact DZ (K.indep hF) hc
   (fun x hx => hspace ▸ K.convexHull_subset_space hF (subset_convexHull ℝ _ hx)) f b hFb
end Sparse
namespace Fundamental
section
open scoped BigOperators
open dW Oriented ChainHomotopy Sparse.Orientation
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
def faces (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite) (k : ℕ) :
   Finset (Set.powersetCard E k) := by
 classical
 exact hK.toFinset.subtype fun s : Finset E => s ∈ Set.powersetCard E k
omit [LinearOrder E] in
@[simp] lemma jo (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
   (k : ℕ) (s : Set.powersetCard E k) : s ∈ faces K hK k ↔ s.val ∈ K.faces := by
 classical
 simp only [faces,Finset.mem_subtype,Set.Finite.mem_toFinset]
lemma Qt (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
   {n : ℕ} (t : Set.powersetCard E n) :
   M4 (faces K hK (n+1)) t = Sparse.n6 K hK t.val := by
 classical
 ext u
 rw [Ov,Sparse.nZ]
 constructor
 · rintro ⟨hu,s,hs,he⟩
   refine ⟨hu,?_⟩
   convert (jo K hK _ s).mp hs using 1
   ext x
   simp [he]
 · rintro ⟨hu,hs⟩
   refine ⟨hu,⟨insert u t.val,?_⟩,?_,rfl⟩
   · simp [Finset.card_insert_of_notMem hu]
   · apply (jo K hK _ _).mpr
     convert hs using 1
     ext x
     simp
theorem vq (K : Geometry.SimplicialComplex ℝ E)
   (hK : K.faces.Finite) {n : ℕ} {S : Finset E}
   (hspace : K.space = convexHull ℝ (S : Set E)) (hc : S.card = n+1)
   (p : E →ₗ[ℝ] (Fin (n+1) → ℝ)) (t : Set.powersetCard E n) (ht : t.val ∈ K.faces) :
   (basis n).repr (d n (chain (faces K hK (n+1)) p)) t =
     ∑ v ∈ S, (if ∀ w ∈ S, w ≠ v → kR n (fun i => p (vertices t i)) (p w) = 0
       then (Real.sign (kR n (fun i => p (vertices t i)) (p v)) : ℂ) else 0) := by
 rw [wO,Qt]
 let f : E →ₗ[ℝ] ℝ := (kR n (fun i => p (vertices t i))).comp p
 have hf (x : E) (hx : x ∈ t.val) : f x = 0 := by
   obtain ⟨i,rfl⟩ := (show x ∈ Set.range (vertices t) from (mC t).symm ▸ hx)
   exact DN n (fun i => p (vertices t i)) i
 have hh := Sparse.Iq K hK hspace ht (by rw [t.property,hc]) f 0 hf
 have hh := congrArg (fun r : ℝ => (r : ℂ)) hh
 simpa only [Complex.ofReal_sum,Complex.ofReal_sub,Complex.ofReal_zero,sub_zero,
   f,LinearMap.comp_apply,apply_ite,Complex.ofReal_zero] using hh
end
section
variable {V : Type*} [LinearOrder V]
lemma Np {n : ℕ} (F : Finset (Set.powersetCard V (n+1)))
   (p : V → (Fin (n+1) → ℝ)) (t : Set.powersetCard V (n+1)) :
   (basis (n+1)).repr (chain F p) t =
     if t ∈ F then (Real.sign (Matrix.det (fun j => p (vertices t j))) : ℂ) else 0 := by
 simp only [chain,map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,
   Module.Basis.repr_self,Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,
   Finset.sum_ite_eq']
end
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
lemma zS (K : Geometry.SimplicialComplex ℝ E)
   (hK : K.faces.Finite) {n : ℕ} (p : E → (Fin (n+2) → ℝ))
   (t : Set.powersetCard E (n+1)) (ht : t.val ∉ K.faces) :
   (basis (n+1)).repr (d (n+1) (chain (faces K hK (n+2)) p)) t = 0 := by
 classical
 rw [wO]
 have hem : M4 (faces K hK (n+2)) t = ∅ := by
   apply Finset.eq_empty_iff_forall_notMem.mpr
   intro u hu
   obtain ⟨_,s,hs,he⟩ := (Ov _ t u).mp hu
   apply ht
   apply K.down_closed ((jo K hK _ s).mp hs)
   · intro x hx
     rw [he]
     exact Finset.mem_insert_of_mem hx
   · exact Finset.card_pos.mp (by rw [t.property]; omega)
 rw [hem,Finset.sum_empty]
def zY (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
   {n : ℕ} (p : E → (Fin (n+2) → ℝ)) (i : Fin (n+2)) : Degree E (n+1) := by
 classical
 exact chain ((faces K hK (n+1)).filter fun t => ∀ x ∈ t.val, p x i = 0)
   (fun x j => p x (i.succAbove j))
open scoped Classical
lemma JG (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
   {n : ℕ} (p : E → (Fin (n+2) → ℝ)) (i : Fin (n+2)) (t : Set.powersetCard E (n+1)) :
   (basis (n+1)).repr (zY K hK p i) t =
     if t.val ∈ K.faces ∧ ∀ j, p (vertices t j) i = 0 then
       (Real.sign (Matrix.det (fun j k => p (vertices t j) (i.succAbove k))) : ℂ) else 0 := by
 classical
 rw [zY,Np]
 congr 1
 rw [Finset.mem_filter,jo]
 congr 1
 apply propext
 constructor
 · exact fun h j => h _ (kG t j)
 · intro h x hx
   obtain ⟨j,rfl⟩ := (show x ∈ Set.range (vertices t) from (mC t).symm ▸ hx)
   exact h j
end
open scoped BigOperators Classical
open dW Oriented ChainHomotopy Sparse.Orientation
section
variable {V : Type*} [LinearOrder V]
end
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma OI {k : ℕ} (S : Finset E) (v : Fin k ↪ E)
   (hv : Set.range v = S) {A : Type*} [AddCommMonoid A] (f : E → A) :
   (∑ x ∈ S, f x) = ∑ i : Fin k, f (v i) := by
 have he : Finset.univ.image v = S := by
   apply Finset.coe_injective
   simpa only [Finset.coe_image,Finset.coe_univ,Set.image_univ] using hv
 rw [← he,Finset.sum_image v.injective.injOn]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E] in
lemma CJ {k : ℕ} (S : Finset E) (v : Fin k ↪ E)
   (hv : Set.range v = S) (i : Fin k) (P : E → Prop) :
   (∀ x ∈ S, x ≠ v i → P x) ↔ ∀ j, j ≠ i → P (v j) := by
 constructor
 · intro h j hji
   exact h _ (show v j ∈ (S : Set E) from hv ▸ Set.mem_range_self j) (fun he => hji (v.injective he))
 · intro h x hx hxi
   obtain ⟨j,rfl⟩ := (show x ∈ Set.range v from hv.symm ▸ hx)
   exact h j (fun he => hxi (congrArg v he))
theorem KI (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
   {n : ℕ} (S : Finset E) (v : Fin (n+2) ↪ E) (hv : Set.range v = S)
   (hspace : K.space = convexHull ℝ (S : Set E))
   (p : E →ₗ[ℝ] (Fin (n+2) → ℝ))
   (hp : ∀ i, p (v i) = Pi.single i 1) :
   d (n+1) (chain (faces K hK (n+2)) p) =
     ∑ i : Fin (n+2), (-1 : ℂ)^i.val • zY K hK p i := by
 have hcard : S.card = n+2 := by
   have he : Finset.univ.image v = S := by
     apply Finset.coe_injective
     simpa only [Finset.coe_image,Finset.coe_univ,Set.image_univ] using hv
   rw [← he]
   simpa using Finset.card_image_of_injective Finset.univ v.injective
 apply (basis (n+1)).repr.injective
 apply Finsupp.ext
 intro t
 simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,
   JG]
 by_cases ht : t.val ∈ K.faces
 · rw [vq K hK hspace hcard p t ht,OI S v hv]
   simp only [ht,true_and]
   apply Finset.sum_congr rfl
   intro i _
   simp only [CJ S v hv, hp]
   have hh := congrArg (fun r : ℝ => (r : ℂ))
     (Lk (fun j => p (vertices t j)) i)
   simpa only [apply_ite,Complex.ofReal_zero,Complex.ofReal_mul,Complex.ofReal_pow,
     Complex.ofReal_neg,Complex.ofReal_one,mul_ite,mul_zero] using hh
 · rw [zS K hK p t ht]
   simp only [ht,false_and,ite_false,mul_zero,Finset.sum_const_zero]
end
section
variable {V : Type*}
def term (n : ℕ) (p : V → (Fin n → ℝ)) (v : Fin n → V) : Degree V n :=
 (Real.sign (Matrix.det (fun j => p (v j))) : ℂ) • wedge n v
lemma QX (n : ℕ) (p : V → (Fin n → ℝ)) (v : Fin n → V)
   (σ : Equiv.Perm (Fin n)) : term n p (v ∘ σ) = term n p v := by
 unfold term
 have hdet : Matrix.det (fun j => p (v (σ j))) =
     (Equiv.Perm.sign σ : ℝ) * Matrix.det (fun j => p (v j)) := by
   have hh := Matrix.detRowAlternating.map_perm (fun j => p (v j)) σ
   change Matrix.det (fun j => p (v (σ j))) =
     (Equiv.Perm.sign σ) • Matrix.det (fun j => p (v j)) at hh
   simpa only [Units.smul_def,zsmul_eq_mul] using hh
 rw [CX]
 change (Real.sign (Matrix.det (fun j => p (v (σ j)))) : ℂ) •
   ((Equiv.Perm.sign σ) • wedge n v) = _
 rw [hdet]
 rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he
 · simp [he]
 · simp only [he,Int.cast_neg,Int.cast_one,Units.val_neg,Units.val_one,neg_one_mul,
     Real.sign_neg,Complex.ofReal_neg,neg_smul_neg,Units.neg_smul,one_smul]
end
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
lemma Nq {n : ℕ} (v : Fin (n+1) → E)
   (p : E →ₗ[ℝ] (Fin (n+1) → ℝ)) (hp : ∀ j, p (v j) = Pi.single j 1)
   (i : Fin (n+1)) :
   convexHull ℝ (Set.range v) ∩ {x | p x i = 0} =
     convexHull ℝ (Set.range (fun j => v (i.succAbove j))) := by
 have hs : Set.range v ∩ {x | p x i = 0} =
     Set.range (fun j => v (i.succAbove j)) := by
   ext x
   constructor
   · rintro ⟨⟨j,rfl⟩,hj⟩
     have hji : j ≠ i := by
       intro he
       subst j
       change p (v i) i = 0 at hj
       simp only [hp,Pi.single_eq_same,one_ne_zero] at hj
     obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hji
     exact ⟨k,congrArg v hk⟩
   · rintro ⟨j,rfl⟩
     exact ⟨⟨i.succAbove j,rfl⟩,by simp [hp]⟩
 have hh := Sparse.ju (Set.range v)
   (-((LinearMap.proj i).comp p)) 0 (by
     rintro _ ⟨j,rfl⟩
     change -(p (v j) i) ≤ 0
     simp only [hp,Pi.single_apply]
     split_ifs <;> norm_num)
 simp only [LinearMap.neg_apply,LinearMap.comp_apply,LinearMap.proj_apply,neg_eq_zero] at hh
 exact hh.trans (congrArg (convexHull ℝ) hs)
end Fundamental
end aE
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE
namespace ChainHomotopy
open scoped BigOperators
open Oriented
variable {Y Z W : Type*}
def l9 (f : Y → Z) : (Y →₀ ℂ) →ₗ[ℂ] (Z →₀ ℂ) := Finsupp.lmapDomain ℂ ℂ f
def relabel (n : ℕ) (f : Y → Z) : Degree Y n →ₗ[ℂ] Degree Z n :=
 exteriorPower.map n (l9 f)
@[simp] lemma s9 (f : Y → Z) (y : Y) (a : ℂ) :
   l9 f (Finsupp.single y a) = Finsupp.single (f y) a :=
 Finsupp.mapDomain_single
@[simp] lemma jw (n : ℕ) (f : Y → Z) (v : Fin n → Y) :
   relabel n f (wedge n v) = wedge n (f ∘ v) := by
 simp only [relabel, wedge, exteriorPower.map_apply_ιMulti, Function.comp_def,
   s9]
end ChainHomotopy
namespace Fundamental
open scoped BigOperators Classical
open dW Oriented ChainHomotopy Sparse.Orientation
variable {V W : Type*} [LinearOrder V] [LinearOrder W]
lemma OV {n : ℕ} (s : Set.powersetCard V n)
   (p : V → (Fin n → ℝ)) (v : Fin n → V) (hi : Function.Injective v)
   (hv : Set.range v = s.val) :
   term n p v = (Real.sign (Matrix.det (fun j => p (vertices s j))) : ℂ) • basis n s := by
 obtain ⟨t,σ,he⟩ := AG v hi
 have hts : t = s := by
   apply Subtype.ext
   apply Finset.coe_injective
   rw [← mC t,← hv,he]
   exact (σ.surjective.range_comp (vertices t)).symm
 subst t
 rw [he,QX]
 rw [gX]
 rfl
def wc (f : V ↪ W) (n : ℕ) : Set.powersetCard V n ↪ Set.powersetCard W n where
 toFun s := ⟨s.val.map f,by simp⟩
 inj' := by
   intro s t h
   apply Subtype.ext
   exact Finset.map_injective f (congrArg Subtype.val h)
omit [LinearOrder W] in
lemma N7 (f : V ↪ W) {n : ℕ} (s : Set.powersetCard V n) :
   Set.range (f ∘ vertices s) = (wc f n s).val := by
 ext y
 constructor
 · rintro ⟨j,rfl⟩
   exact Finset.mem_map.mpr ⟨vertices s j,kG s j,rfl⟩
 · intro hy
   obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
   obtain ⟨j,rfl⟩ := (show x ∈ Set.range (vertices s) from (mC s).symm ▸ hx)
   exact ⟨j,rfl⟩
lemma Qn {n : ℕ} (F : Finset (Set.powersetCard V (n+1)))
   (p : V → (Fin (n+1) → ℝ)) (q : W → (Fin (n+1) → ℝ))
   (f : V ↪ W) (hpq : ∀ x, q (f x) = p x) :
   relabel (n+1) f (chain F p) = chain (F.map (wc f (n+1))) q := by
 simp only [chain,map_sum,Finset.sum_map]
 apply Finset.sum_congr rfl
 intro s _
 rw [gX,map_smul,jw]
 have hh := OV (wc f (n+1) s) q (f ∘ vertices s)
   (f.injective.comp (vertices s).injective) (N7 f s)
 simpa only [term,Function.comp_apply,hpq] using hh
end Fundamental
namespace Sparse
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
def cQ (B : Geometry.SimplicialComplex ℝ E) (P : Set E) :
   Geometry.SimplicialComplex ℝ E where
 faces := {s | s ∈ B.faces ∧ (s : Set E) ⊆ P}
 isRelLowerSet_faces := by
   intro s hs
   refine ⟨B.nonempty_of_mem_faces hs.1, ?_⟩
   intro t hts ht
   exact ⟨B.down_closed hs.1 hts ht, fun _ hx => hs.2 (hts hx)⟩
 indep hs := B.indep hs.1
 inter_subset_convexHull hs ht := B.inter_subset_convexHull hs.1 ht.1
lemma k5 (B : Geometry.SimplicialComplex ℝ E) (P : Set E)
   (hB : B.faces.Finite) : (cQ B P).faces.Finite :=
 hB.subset (fun _ hs => hs.1)
end Sparse
namespace Fundamental
open scoped BigOperators Classical
open dW Oriented ChainHomotopy Sparse.Orientation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
lemma Io (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
   {n : ℕ} (p : E → (Fin (n+2) → ℝ)) (i : Fin (n+2)) :
   zY K hK p i = chain
     (faces (Sparse.cQ K {x | p x i = 0})
       (Sparse.k5 K _ hK) (n+1)) (fun x j => p x (i.succAbove j)) := by
 unfold zY
 congr 1
 ext s
 simp only [Finset.mem_filter,jo,Sparse.cQ]
 rfl
theorem Aw (K : Geometry.SimplicialComplex ℝ E)
   (hK : K.faces.Finite) {n : ℕ} (S : Finset E) (v : Fin (n+2) ↪ E)
   (hv : Set.range v = S) (hspace : K.space = convexHull ℝ (S : Set E))
   (p : E →ₗ[ℝ] (Fin (n+2) → ℝ)) (hp : ∀ i, p (v i) = Pi.single i 1) :
   d (n+1) (chain (faces K hK (n+2)) p) =
     ∑ i : Fin (n+2), (-1 : ℂ)^i.val • chain
       (faces (Sparse.cQ K {x | p x i = 0})
         (Sparse.k5 K _ hK) (n+1))
       (fun x j => p x (i.succAbove j)) := by
 rw [KI K hK S v hv hspace p hp]
 simp only [Io]
omit [LinearOrder E] in
lemma zC (K : Geometry.SimplicialComplex ℝ E)
   (hK : K.faces.Finite) (x : E) (hspace : K.space = {x}) :
   faces K hK 1 = {⟨{x},by simp⟩} := by
 ext s
 rw [jo,Finset.mem_singleton]
 constructor
 · intro hs
   apply Subtype.ext
   apply Finset.eq_singleton_iff_unique_mem.mpr
   have hsub : (s.val : Set E) ⊆ {x} := hspace ▸ K.subset_space hs
   obtain ⟨y,hy⟩ := K.nonempty_of_mem_faces hs
   have hyx : y=x := hsub hy
   subst y
   exact ⟨hy,fun _ hz => hsub hz⟩
 · rintro rfl
   have hx : x ∈ K.space := hspace.symm ▸ Set.mem_singleton x
   obtain ⟨s,hs,hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
   have hsub : (s : Set E) ⊆ {x} := hspace ▸ K.subset_space hs
   obtain ⟨y,hy⟩ := K.nonempty_of_mem_faces hs
   have hyx : y=x := hsub hy
   subst y
   exact K.down_closed hs (Finset.singleton_subset_iff.mpr hy) (Finset.singleton_nonempty x)
theorem Me (K : Geometry.SimplicialComplex ℝ E)
   (hK : K.faces.Finite) (x : E) (hspace : K.space = {x})
   (p : E → (Fin 1 → ℝ)) (hp : p x 0 = 1) :
   d 0 (chain (faces K hK 1) p) = wedge 0 (Fin.elim0 : Fin 0 → E) := by
 rw [zC K hK x hspace]
 simp only [chain,Finset.sum_singleton,gX,map_smul,uj]
 have hv : ∀ j, vertices (⟨{x},by simp⟩ : Set.powersetCard E 1) j = x := by
   intro j
   exact Finset.mem_singleton.mp (kG (⟨{x},by simp⟩ : Set.powersetCard E 1) j)
 have hd : Matrix.det (show Matrix (Fin 1) (Fin 1) ℝ from fun _ => p x) = 1 := by
   exact (Matrix.det_fin_one _).trans hp
 simp only [hv]
 change (Real.sign (Matrix.det (fun _ : Fin 1 => p x)) : ℂ) •
   (∑ i : Fin 1, (-1 : ℂ)^i.val • wedge 0 (fun _ : Fin 0 => x)) = _
 rw [hd]
 simp only [Real.sign_one,Complex.ofReal_one,one_smul,Fin.sum_univ_one,Fin.val_zero,pow_zero]
 congr 1
 exact Subsingleton.elim _ _
end Fundamental
namespace Oriented
open scoped BigOperators
variable {Y A : Type*} [AddCommGroup A] [Module ℂ A]
instance {n : ℕ} : CoeFun (jB Y n A) (fun _ => (Fin n → Y) → A) :=
 ⟨jB.toFun⟩
variable [LinearOrder Y]
end Oriented
namespace ChainHomotopy
section
open scoped BigOperators
open Oriented
variable {Y : Type*}
variable [LinearOrder Y]
structure Complex (Y : Type*) where
 faces : Set (Finset Y)
 empty_mem : ∅ ∈ faces
 down_closed : ∀ {s t}, s ∈ faces → t ⊆ s → t ∈ faces
def Complex.chains (K : Complex Y) (n : ℕ) : Submodule ℂ (Degree Y n) :=
 Submodule.span ℂ {x | ∃ v : Fin n → Y,
   (Finset.univ.image v) ∈ K.faces ∧ wedge n v = x}
lemma Complex.d_mem (K : Complex Y) (n : ℕ) {x : Degree Y (n+1)}
   (hx : x ∈ K.chains (n+1)) : d n x ∈ K.chains n := by
 induction hx using Submodule.span_induction with
 | mem x hx =>
   obtain ⟨v, hv, rfl⟩ := hx
   rw [uj]
   apply Submodule.sum_mem
   intro i _
   apply Submodule.smul_mem
   apply K.wedge_mem
   apply K.down_closed hv
   intro y hy
   obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
   exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
 | zero => simp
 | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
 | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx
def homotopy (F : ∀ n, Degree Y n →ₗ[ℂ] Degree Y n) :
   ∀ n, Degree Y n →ₗ[ℂ] Degree Y (n+1)
 | 0 => 0
 | n+1 => coneLift (F (n+1) - LinearMap.id - (homotopy F n).comp (d n))
lemma NG (K : Complex Y)
   (F : ∀ n, Degree Y n →ₗ[ℂ] Degree Y n)
   (hF0 : F 0 = LinearMap.id)
   (hF : ∀ n x, x ∈ K.chains (n+1) → d n (F (n+1) x) = F n (d n x))
   (n : ℕ) {x : Degree Y (n+1)} (hx : x ∈ K.chains (n+1)) :
   d (n+1) (homotopy F (n+1) x) = F (n+1) x - x - homotopy F n (d n x) := by
 induction n with
 | zero =>
   apply K.coneLift_fills (by omega) _ ?_ hx
   intro y hy
   simp only [homotopy, LinearMap.zero_comp, LinearMap.sub_apply,
     LinearMap.id_apply, LinearMap.zero_apply, sub_zero]
   change Chains.boundary Y (F 1 y - y : Degree Y 1) = 0
   have he := hF 0 y hy
   rw [hF0] at he
   have hz : d 0 (F 1 y - y) = 0 := by simp only [map_sub, he, LinearMap.id_apply, sub_self]
   exact congrArg Subtype.val hz
 | succ n ih =>
   apply K.coneLift_fills (by omega) _ ?_ hx
   intro y hy
   have he := hF (n+1) y hy
   have hp := ih (K.d_mem (n+1) hy)
   have hz : d (n+1) (F (n+2) y - y - homotopy F (n+1) (d (n+1) y)) = 0 := by
     rw [map_sub, map_sub, he, hp, Qw, map_zero, sub_zero, sub_self]
   exact congrArg Subtype.val hz
end
section
open scoped BigOperators
open Oriented
variable {Y Z W : Type*}
lemma Nw (n : ℕ) (f : Y → Z) (v : Fin n → Y) :
   l9 f (average n v) = average n (f ∘ v) := by
 simp only [average, map_smul, map_sum, s9, Function.comp_apply]
lemma F7 (f : Y → Z) (x : Y →₀ ℂ) :
   Chains.augmentation Z (l9 f x) = Chains.augmentation Y x := by
 induction x using Finsupp.induction_linear with
 | zero => simp
 | add x y hx hy => simp only [map_add, hx, hy]
 | single y c => simp
variable [LinearOrder Y]
lemma NW (n : ℕ) (f : Y → Z) (x : Degree Y n) :
   (relabel n f x : Chains.Algebra Z) =
     ExteriorAlgebra.map (l9 f) (x : Chains.Algebra Y) := by
 have he : (Degree Z n).subtype.comp (relabel n f) =
     (ExteriorAlgebra.map (l9 f)).toLinearMap.comp (Degree Y n).subtype := by
   apply iF
   intro v
   simp only [LinearMap.comp_apply, Submodule.subtype_apply, AlgHom.toLinearMap_apply]
   rw [jw]
   simp only [wedge, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti,
     Function.comp_def, s9]
 exact LinearMap.congr_fun he x
lemma L9 (n : ℕ) (f : Y → Z) (v : Y →₀ ℂ) (x : Degree Y n) :
   relabel (n+1) f (cone n v x) = cone n (l9 f v) (relabel n f x) := by
 apply Subtype.ext
 simp only [NW, Kq, map_mul, ExteriorAlgebra.map_apply_ι]
lemma QY (n : ℕ) (f : Y → Z) (x : Degree Y (n+1)) :
   d n (relabel (n+1) f x) = relabel n f (d n x) := by
 apply Subtype.ext
 simp only [Rr, NW]
 exact Chains.Ow (Chains.augmentation Y) (Chains.augmentation Z)
   (l9 f) (F7 f) x
@[simp] lemma relabel_id (n : ℕ) : relabel n (id : Y → Y) = LinearMap.id := by
 apply iF
 intro v
 simp only [jw, Function.id_comp, LinearMap.id_apply]
lemma Od [LinearOrder Z] {n : ℕ}
   (r : Degree Y n →ₗ[ℂ] Degree Y n) (s : Degree Z n →ₗ[ℂ] Degree Z n)
   (f : Y → Z) (hf : ∀ x, relabel n f (r x) = s (relabel n f x)) (x : Degree Y n) :
   relabel (n+1) f (coneLift r x) = coneLift s (relabel n f x) := by
 have he : (relabel (n+1) f).comp (coneLift r) = (coneLift s).comp (relabel n f) := by
   apply iF
   intro v
   simp only [LinearMap.comp_apply, O1, jw,
     L9, Nw, hf]
 exact LinearMap.congr_fun he x
lemma NY [LinearOrder Z]
   (F : ∀ n, Degree Y n →ₗ[ℂ] Degree Y n)
   (G : ∀ n, Degree Z n →ₗ[ℂ] Degree Z n) (f : Y → Z)
   (hf : ∀ n x, relabel n f (F n x) = G n (relabel n f x))
   (n : ℕ) (x : Degree Y n) :
   relabel (n+1) f (homotopy F n x) = homotopy G n (relabel n f x) := by
 induction n with
 | zero => simp only [homotopy, LinearMap.zero_apply, map_zero]
 | succ n ih =>
   apply Od _ _ f ?_ x
   intro y
   simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
     map_sub, hf, ih, QY]
end
open scoped BigOperators
open Oriented
variable {Y H : Type*} [LinearOrder Y] [Monoid H] [MulAction H Y]
def Complex.IsInvariant (K : Complex Y) : Prop :=
 ∀ h : H, ∀ s ∈ K.faces, s.image (fun y => h • y) ∈ K.faces
lemma Complex.Gv (K : Complex Y) (hK : K.IsInvariant (H := H))
   (n : ℕ) (h : H) {x : Degree Y n} (hx : x ∈ K.chains n) :
   relabel n (fun y => h • y) x ∈ K.chains n := by
 induction hx using Submodule.span_induction with
 | mem x hx =>
   obtain ⟨v, hv, rfl⟩ := hx
   rw [jw]
   apply K.wedge_mem
   simpa only [Finset.image_image] using hK h (Finset.univ.image v) hv
 | zero => simp
 | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
 | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx
def Complex.relations (K : Complex Y) (hK : K.IsInvariant (H := H)) (n : ℕ) :
   Submodule ℂ (K.chains n) :=
 Submodule.span ℂ (Set.range fun p : H × K.chains n =>
   (⟨relabel n (fun y => p.1 • y) p.2, K.Gv hK n p.1 p.2.property⟩ : K.chains n) - p.2)
lemma v7 (K : Complex Y) (hK : K.IsInvariant (H := H))
   (F : ∀ n, Degree Y n →ₗ[ℂ] Degree Y n)
   (hF0 : F 0 = LinearMap.id)
   (hF : ∀ n x, x ∈ K.chains (n+1) → d n (F (n+1) x) = F n (d n x))
   (hFeq : ∀ n (h : H) x,
     relabel n (fun y => h • y) (F n x) = F n (relabel n (fun y => h • y) x))
   (n : ℕ) (ψ : Degree Y (n+1) →ₗ[ℂ] ℂ)
   (hψ : ∀ (h : H) x, ψ (relabel (n+1) (fun y => h • y) x) = ψ x)
   (hψd : ∀ x, ψ (d (n+1) x) = 0)
   (c : K.chains (n+1))
   (hc : (⟨d n c, K.d_mem n c.property⟩ : K.chains n) ∈ K.relations hK n) :
   ψ (F (n+1) c) = ψ c := by
 let u : K.chains n →ₗ[ℂ] ℂ := (ψ.comp (homotopy F n)).comp (K.chains n).subtype
 have hu : ∀ x ∈ K.relations hK n, u x = 0 := by
   intro x hx
   induction hx using Submodule.span_induction with
   | mem x hx =>
     obtain ⟨⟨h, y⟩, rfl⟩ := hx
     change ψ (homotopy F n (relabel n (fun y => h • y) (y : Degree Y n) - (y : Degree Y n))) = 0
     rw [map_sub, map_sub,
       ← NY F F (fun y => h • y) (fun i => hFeq i h), hψ, sub_self]
   | zero => exact map_zero u
   | add x y _ _ hx hy => simp only [map_add, hx, hy, add_zero]
   | smul a x _ hx => simp only [map_smul, hx, smul_zero]
 have hzero : ψ (homotopy F n (d n c)) = 0 :=
   hu ⟨d n c, K.d_mem n c.property⟩ hc
 have he := congrArg ψ (NG K F hF0 hF n c.property)
 rw [hψd, map_sub, map_sub, hzero, sub_zero] at he
 exact sub_eq_zero.mp he.symm
end ChainHomotopy
end aE
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE
namespace ChainHomotopy
open scoped BigOperators
open Oriented
variable {Y H : Type*} [LinearOrder Y]
lemma Ec {n : ℕ} (v : Fin n → Y) (σ : Equiv.Perm (Fin n)) :
   Finset.univ.image (v ∘ σ) = Finset.univ.image v := by
 classical
 ext y
 simp only [Finset.mem_image, Finset.mem_univ, true_and]
 exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩,
   fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi⟩⟩
variable [Group H] [MulAction H Y]
lemma w5 (K : Complex Y) (hK : K.IsInvariant (H := H))
   (F : ∀ n, K.chains n →ₗ[ℂ] Degree Y n)
   (hF0 : ∀ x, F 0 x = x)
   (hF : ∀ n (x : K.chains (n+1)), d n (F (n+1) x) =
     F n ⟨d n x, K.d_mem n x.property⟩)
   (hFeq : ∀ n (h : H) (x : K.chains n),
     relabel n (fun y => h • y) (F n x) =
       F n ⟨relabel n (fun y => h • y) x, K.Gv hK n h x.property⟩)
   (n : ℕ) (ψ : Degree Y (n+1) →ₗ[ℂ] ℂ)
   (hψ : ∀ (h : H) x, ψ (relabel (n+1) (fun y => h • y) x) = ψ x)
   (hψd : ∀ x, ψ (d (n+1) x) = 0)
   (c : K.chains (n+1))
   (hc : (⟨d n c, K.d_mem n c.property⟩ : K.chains n) ∈ K.relations hK n) :
   ψ (F (n+1) c) = ψ c := by
 let G : ∀ n, Degree Y n →ₗ[ℂ] Degree Y n := fun n => (F n).comp (K.projection n)
 have hG0 : G 0 = LinearMap.id := by
   apply LinearMap.ext
   intro x
   change F 0 (K.projection 0 x) = x
   rw [hF0, K.projection_self 0]
   rw [K.chains_zero]
   trivial
 have hGK (n : ℕ) (x : K.chains n) : G n x = F n x := by
   apply congrArg (F n)
   apply Subtype.ext
   exact K.projection_self n x.property
 have hG (n : ℕ) (x : Degree Y (n+1)) (hx : x ∈ K.chains (n+1)) :
     d n (G (n+1) x) = G n (d n x) := by
   rw [hGK (n+1) ⟨x,hx⟩, hGK n ⟨d n x,K.d_mem n hx⟩]
   exact hF n ⟨x,hx⟩
 have hGeq (n : ℕ) (h : H) (x : Degree Y n) :
     relabel n (fun y => h • y) (G n x) = G n (relabel n (fun y => h • y) x) := by
   change relabel n (fun y => h • y) (F n (K.projection n x)) =
     F n (K.projection n (relabel n (fun y => h • y) x))
   rw [hFeq]
   apply congrArg (F n)
   apply Subtype.ext
   exact (K.projection_relabel hK n h x).symm
 have he := v7 K hK G hG0 hG hGeq n ψ hψ hψd c hc
 rw [hGK] at he
 exact he
end ChainHomotopy
namespace dM
open scoped BigOperators
open Oriented ChainHomotopy
variable {V Y : Type*} [LinearOrder V]
def QV {n : ℕ} (b : Finset V → Y →₀ ℂ)
   (F : Degree V n →ₗ[ℂ] Degree Y n) : jB V (n+1) (Degree Y (n+1)) where
 toFun v := cone n (b (Finset.univ.image v)) (F (d n (wedge (n+1) v)))
 perm v σ := by
   rw [Ec, CX]
   simp only [Units.smul_def,map_zsmul]
 zero v hv := by
   rw [g7 _ hv,map_zero,map_zero,map_zero]
def fF (b : Finset V → Y →₀ ℂ) : ∀ n, Degree V n →ₗ[ℂ] Degree Y n
 | 0 => exteriorPower.map 0 (0 : (V →₀ ℂ) →ₗ[ℂ] (Y →₀ ℂ))
 | n+1 => (QV b (fF b n)).lift
@[simp] lemma nC (b : Finset V → Y →₀ ℂ) (n : ℕ) (v : Fin (n+1) → V) :
   fF b (n+1) (wedge (n+1) v) =
     cone n (b (Finset.univ.image v)) (fF b n (d n (wedge (n+1) v))) := by
 rw [fF,jB.Kw]
 rfl
@[simp] lemma nD (b : Finset V → Y →₀ ℂ) (v : Fin 0 → V) :
   fF b 0 (wedge 0 v) = wedge 0 (fun i => Fin.elim0 i) := by
 rw [fF,wedge,exteriorPower.map_apply_ιMulti]
 congr 1
 exact funext fun i => Fin.elim0 i
lemma kJ (b : Finset V → Y →₀ ℂ) (n : ℕ) (v : Fin (n+1) → V) :
   fF b (n+1) (wedge (n+1) v) =
     ∑ i : Fin (n+1), (-1 : ℂ)^i.val •
       cone n (b (Finset.univ.image v))
         (fF b n (wedge n (fun j => v (i.succAbove j)))) := by
 rw [nC,uj,map_sum,map_sum]
 simp only [map_smul]
lemma Kp [LinearOrder Y] (x : Degree Y 0) :
   Chains.boundary Y (x : Chains.Algebra Y) = 0 := by
 have he : (Chains.boundary Y).comp (Degree Y 0).subtype = 0 := by
   apply iF
   intro v
   simp [wedge,exteriorPower.ιMulti_apply_coe,Chains.boundary]
 exact LinearMap.congr_fun he x
lemma PN [LinearOrder Y] (b : Finset V → Y →₀ ℂ)
   (hb : ∀ s : Finset V, s.Nonempty → Chains.augmentation Y (b s) = 1)
   (n : ℕ) (x : Degree V (n+1)) :
   d n (fF b (n+1) x) = fF b n (d n x) := by
 induction n with
 | zero =>
   have he : (d 0).comp (fF b 1) = (fF b 0).comp (d 0) := by
     apply iF
     intro v
     simp only [LinearMap.comp_apply,nC]
     exact ML 0 _ (hb _ (Finset.image_nonempty.mpr Finset.univ_nonempty)) _
       (Kp _)
   exact LinearMap.congr_fun he x
 | succ n ih =>
   have he : (d (n+1)).comp (fF b (n+2)) = (fF b (n+1)).comp (d (n+1)) := by
     apply iF
     intro v
     simp only [LinearMap.comp_apply,nC]
     apply ML
     · exact hb _ (Finset.image_nonempty.mpr Finset.univ_nonempty)
     · have hz : d n (fF b (n+1) (d (n+1) (wedge (n+2) v))) = 0 := by
         rw [ih,Qw,map_zero]
       exact congrArg Subtype.val hz
   exact LinearMap.congr_fun he x
lemma Pk (b c : Finset V → Y →₀ ℂ) (s : Finset V)
   (hbc : ∀ t : Finset V, t ⊆ s → t.Nonempty → b t = c t)
   (n : ℕ) (v : Fin n → V) (hv : ∀ i, v i ∈ s) :
   fF b n (wedge n v) = fF c n (wedge n v) := by
 induction n with
 | zero => simp only [nD]
 | succ n ih =>
   rw [kJ,kJ]
   have him : Finset.univ.image v ⊆ s := by
     intro y hy
     obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
     exact hv i
   rw [hbc _ him (Finset.image_nonempty.mpr Finset.univ_nonempty)]
   apply Finset.sum_congr rfl
   intro i _
   rw [ih (fun j => v (i.succAbove j)) (fun j => hv (i.succAbove j))]
end dM
end aE
end
end OAI
end
section
namespace OAI
namespace aE.Sparse.Cuts
open Set Finset
open scoped Classical
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
noncomputable def dN (s : Finset E) : E :=
 (s.card : ℝ)⁻¹ • ∑ x ∈ s, x
lemma kq {s : Finset E} (hs : s.Nonempty) :
   dN s ∈ convexHull ℝ (s : Set E) := by
 have h := s.centerMass_id_mem_convexHull (R := ℝ) (w := fun _ => 1)
   (fun _ _ => zero_le_one) (by simpa using (Nat.cast_pos.mpr hs.card_pos : (0 : ℝ) < s.card))
 simpa [Finset.centerMass, dN] using h
lemma Nv (f : E →ₗ[ℝ] ℝ) (s : Finset E) :
   f (dN s) = (s.card : ℝ)⁻¹ * ∑ x ∈ s, f x := by
 simp [dN]
lemma D7 (f : E →ₗ[ℝ] ℝ) {s : Finset E} (hs : s.Nonempty)
   {b : ℝ} (hb : ∀ x ∈ s, f x ≤ b) :
   f (dN s) = b ↔ ∀ x ∈ s, f x = b := by
 have hn : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
 rw [Nv]
 constructor
 · intro h
   have he : ∑ x ∈ s, f x = ∑ _x ∈ s, b := by
     simp only [Finset.sum_const, nsmul_eq_mul]
     calc
       _ = (s.card : ℝ) * ((s.card : ℝ)⁻¹ * ∑ x ∈ s, f x) := by
         rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hn), one_mul]
       _ = _ := by rw [h]
   exact (Finset.sum_eq_sum_iff_of_le hb).mp he
 · intro h
   rw [Finset.sum_congr rfl h]
   simp [ne_of_gt hn]
lemma r5 {s : Finset E} (hs : s.Nonempty) :
   dN s = s.centroid ℝ id := by
 rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
   (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs)]
 simp only [Finset.centroidWeights_apply, id_eq]
 exact Finset.smul_sum
def cell {I : Type*} (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) : Set E :=
 {x | ∀ i, a i x ≤ b i}
section BoundedRay
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
end BoundedRay
lemma q9 (f : E →ₗ[ℝ] ℝ) {S : Set E} {b : ℝ}
   (hS : ∀ x ∈ S, f x = b) {x : E} (hx : x ∈ affineSpan ℝ S) : f x = b := by
 refine affineSpan_induction hx hS ?_
 intro t u v w hu hv hw
 simp only [vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub, hu, hv, hw,
   sub_self, smul_zero, zero_add]
lemma ju (S : Set E) (f : E →ₗ[ℝ] ℝ) (b : ℝ)
   (hS : ∀ x ∈ S, f x ≤ b) :
   convexHull ℝ S ∩ {x | f x = b} = convexHull ℝ (S ∩ {x | f x = b}) := by
 let T := convexHull ℝ (S ∩ {x | f x = b})
 let C := {x : E | f x ≤ b ∧ (f x = b → x ∈ T)}
 have hSC : S ⊆ C := by
   intro x hx
   exact ⟨hS x hx, fun he => subset_convexHull ℝ _ ⟨hx, he⟩⟩
 have hC : Convex ℝ C := by
   intro x hx y hy u v hu hv huv
   change f (u • x + v • y) ≤ b ∧ (f (u • x + v • y) = b → _)
   simp only [map_add, map_smul, smul_eq_mul]
   have hew : u*b + v*b = b := by rw [← add_mul, huv, one_mul]
   have hux : 0 ≤ u*(b-f x) := mul_nonneg hu (sub_nonneg.mpr hx.1)
   have hvy : 0 ≤ v*(b-f y) := mul_nonneg hv (sub_nonneg.mpr hy.1)
   refine ⟨?_, ?_⟩
   · nlinarith only [hew, hux, hvy]
   · intro he
     by_cases hu0 : u = 0
     · have hv1 : v = 1 := by linarith
       have hyb : f y = b := by simpa [hu0, hv1] using he
       simpa [hu0, hv1] using hy.2 hyb
     by_cases hv0 : v = 0
     · have hu1 : u = 1 := by linarith
       have hxb : f x = b := by simpa [hv0, hu1] using he
       simpa [hv0, hu1] using hx.2 hxb
     have hux0 : u*(b-f x) = 0 := by nlinarith only [he, hew, hux, hvy]
     have hvy0 : v*(b-f y) = 0 := by nlinarith only [he, hew, hux, hvy]
     have hxb : f x = b := (sub_eq_zero.mp ((mul_eq_zero.mp hux0).resolve_left hu0)).symm
     have hyb : f y = b := (sub_eq_zero.mp ((mul_eq_zero.mp hvy0).resolve_left hv0)).symm
     exact (convex_convexHull ℝ _) (hx.2 hxb) (hy.2 hyb) hu hv huv
 apply subset_antisymm
 · intro x hx
   exact (convexHull_min hSC hC hx.1).2 hx.2
 · intro x hx
   refine ⟨convexHull_mono Set.inter_subset_left hx, ?_⟩
   exact q9 f (fun _ hy => hy.2)
     (convexHull_subset_affineSpan _ hx)
variable [DecidableEq E]
def MQ (B : Geometry.SimplicialComplex ℝ E) (c : E) : Set (Finset E) :=
 {{c}} ∪ B.faces ∪ (fun s => insert c s) '' B.faces
lemma NA (B : Geometry.SimplicialComplex ℝ E) (c : E) (s : Finset E) :
   s ∈ MQ B c ↔ s = {c} ∨ s ∈ B.faces ∨ ∃ t ∈ B.faces, s = insert c t := by
 simp only [MQ, Set.mem_union, Set.mem_singleton_iff, Set.mem_image]
 aesop
omit [DecidableEq E] in
lemma QH {I : Type*} (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) :
   Convex ℝ (cell a b) := by
 intro x hx y hy r s hr hs hrs i
 simp only [map_add, map_smul, smul_eq_mul]
 calc
   r * a i x + s * a i y ≤ r * b i + s * b i :=
     add_le_add (mul_le_mul_of_nonneg_left (hx i) hr)
       (mul_le_mul_of_nonneg_left (hy i) hs)
   _ = b i := by rw [← add_mul, hrs, one_mul]
end aE.Sparse.Cuts
end OAI
end
section
namespace OAI
namespace aE.Sparse.Cuts
open Set Finset
open scoped Classical
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
section Restriction
def cQ (B : Geometry.SimplicialComplex ℝ E) (P : Set E) :
   Geometry.SimplicialComplex ℝ E where
 faces := {s | s ∈ B.faces ∧ (s : Set E) ⊆ P}
 isRelLowerSet_faces := by
   intro s hs
   refine ⟨B.nonempty_of_mem_faces hs.1, ?_⟩
   intro t hts ht
   exact ⟨B.down_closed hs.1 hts ht, fun _ hx => hs.2 (hts hx)⟩
 indep hs := B.indep hs.1
 inter_subset_convexHull hs ht := B.inter_subset_convexHull hs.1 ht.1
lemma k5 (B : Geometry.SimplicialComplex ℝ E) (P : Set E)
   (hB : B.faces.Finite) : (cQ B P).faces.Finite :=
 hB.subset (fun _ hs => hs.1)
end Restriction
section Trace
def jK (B : Geometry.SimplicialComplex ℝ E) (P : Set E) : Prop :=
 ∀ s ∈ B.faces, convexHull ℝ (s : Set E) ∩ P = convexHull ℝ ((s : Set E) ∩ P)
lemma l8 (B : Geometry.SimplicialComplex ℝ E)
   (P : Set E) (h : jK B P) :
   (cQ B P).space = B.space ∩ P := by
 classical
 ext x
 constructor
 · intro hx
   obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
   refine ⟨B.convexHull_subset_space hs.1 hx, ?_⟩
   have he : (s : Set E) ∩ P = s := Set.inter_eq_left.mpr hs.2
   have hx' : x ∈ convexHull ℝ (s : Set E) ∩ P := by
     rw [h s hs.1, he]
     exact hx
   exact hx'.2
 · rintro ⟨hx, hxP⟩
   obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
   let t := s.filter (· ∈ P)
   have ht : (t : Set E) = (s : Set E) ∩ P := by ext; simp [t]
   have hxt : x ∈ convexHull ℝ (t : Set E) := by
     rw [ht, ← h s hs]
     exact ⟨hx, hxP⟩
   have hne : t.Nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxt⟩)
   refine Geometry.SimplicialComplex.mem_space_iff.mpr
     ⟨t, ⟨B.down_closed hs (Finset.filter_subset _ _) hne, ?_⟩, hxt⟩
   intro y hy
   exact (Finset.mem_filter.mp hy).2
end Trace
section GeneralBoundary
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
end GeneralBoundary
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
def eO (Q P : Set V) : Prop :=
 ∃ (f : V →ₗ[ℝ] ℝ) (b : ℝ), (∀ x ∈ P, f x ≤ b) ∧
   Q = P ∩ {x | f x = b}
lemma Lb (P : Set V) : eO P P := by
 refine ⟨0, 0, by simp, ?_⟩
 simp
lemma qQ (s : Set V) (f : V →ₗ[ℝ] ℝ) (b : ℝ)
   (hf : ∀ x ∈ s, f x ≤ b) : ∀ x ∈ convexHull ℝ s, f x ≤ b := by
 intro x hx
 apply convexHull_min (s := s) (t := {y | f y ≤ b}) hf _ hx
 intro y hy z hz u v hu hv huv
 simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at *
 calc
   u * f y + v * f z ≤ u * b + v * b :=
     add_le_add (mul_le_mul_of_nonneg_left hy hu) (mul_le_mul_of_nonneg_left hz hv)
   _ = b := by rw [← add_mul, huv, one_mul]
lemma Ij (s : Finset V) :
   {Q : Set V | Q.Nonempty ∧ eO Q (convexHull ℝ (s : Set V))}.Finite := by
 classical
 apply ((s.powerset.image (fun t : Finset V => convexHull ℝ (t : Set V))).finite_toSet).subset
 intro Q hQ
 obtain ⟨t, ht, rfl⟩ := hQ.2.eq_convexHull_subset
 exact Finset.mem_image_of_mem (fun t : Finset V => convexHull ℝ (t : Set V))
   (Finset.mem_powerset.mpr ht)
structure je (P : Set V) where
 n : ℕ
 a : Fin n → V →ₗ[ℝ] ℝ
 b : Fin n → ℝ
 Pq : P = cell a b
 bounded : Bornology.IsBounded P
 center : V
 Ou : center ∈ P
 O2 : ∀ (f : V →ₗ[ℝ] ℝ) (d : ℝ), (∀ x ∈ P, f x ≤ d) →
   f center = d → ∀ x ∈ P, f x = d
lemma Qv {I J : Type*} (e : I ≃ J) (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) :
   cell (fun j => a (e.symm j)) (fun j => b (e.symm j)) = cell a b := by
 ext x
 constructor
 · intro hx i
   simpa only [Equiv.symm_apply_apply] using hx (e i)
 · intro hx j
   exact hx (e.symm j)
noncomputable def je.Py {I : Type*} [Fintype I]
   (P : Set V) (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) (he : P = cell a b)
   (hb : Bornology.IsBounded P) (c : V) (hc : c ∈ P)
   (hcs : ∀ (f : V →ₗ[ℝ] ℝ) (d : ℝ), (∀ x ∈ P, f x ≤ d) →
     f c = d → ∀ x ∈ P, f x = d) : je P where
 n := Fintype.card I
 a := fun i => a ((Fintype.equivFin I).symm i)
 b := fun i => b ((Fintype.equivFin I).symm i)
 Pq := he.trans (Qv (Fintype.equivFin I) a b).symm
 bounded := hb
 center := c
 Ou := hc
 O2 := hcs
lemma LQ {s : Finset V} (hs : s.Nonempty)
   (f : V →ₗ[ℝ] ℝ) (d : ℝ)
   (hf : ∀ x ∈ convexHull ℝ (s : Set V), f x ≤ d)
   (hc : f (dN s) = d) :
   ∀ x ∈ convexHull ℝ (s : Set V), f x = d := by
 have hv := (D7 f hs (fun x hx =>
   hf x (subset_convexHull ℝ _ hx))).mp hc
 intro x hx
 exact q9 f hv (convexHull_subset_affineSpan (s : Set V) hx)
structure oT (F : Finset (Set V)) : Prop where
 data : ∀ P ∈ F, Nonempty (je P)
 faces : ∀ P ∈ F, ∀ Q, eO Q P → Q.Nonempty → Q ∈ F
 inter : ∀ P ∈ F, ∀ Q ∈ F, eO (P ∩ Q) P
def sw (F : Finset (Set V)) : Set V := {x | ∃ P ∈ F, x ∈ P}
structure f8 (F : Finset (Set V)) where
 complex : Geometry.SimplicialComplex ℝ V
 finite : complex.faces.Finite
 space : complex.space = sw F
 trace : ∀ P ∈ F, jK complex P
 carrier : ∀ s ∈ complex.faces, ∃ P ∈ F, convexHull ℝ (s : Set V) ⊆ P
open scoped Classical
lemma f8.Ot {F : Finset (Set V)}
   (hF : oT F) {P : Set V} (hm : Maximal (· ∈ F) P)
   (B : f8 (F.erase P)) (p : je P) (s : Finset V) :
   s ∈ (B.extend hF hm p).complex.faces ↔
     s ∈ B.complex.faces ∨ s = {p.center} ∨
       ∃ t ∈ B.complex.faces, (t : Set V) ⊆ P ∧ s = insert p.center t := by
 classical
 change s ∈ B.complex.faces ∨ s ∈ MQ (cQ B.complex P) p.center ↔ _
 rw [NA]
 constructor
 · rintro (hs | hs | hs | ⟨t, ht, rfl⟩)
   · exact Or.inl hs
   · exact Or.inr (Or.inl hs)
   · exact Or.inl hs.1
   · exact Or.inr (Or.inr ⟨t, ht.1, ht.2, rfl⟩)
 · rintro (hs | hs | ⟨t, ht, htP, rfl⟩)
   · exact Or.inl hs
   · exact Or.inr (Or.inl hs)
   · exact Or.inr (Or.inr (Or.inr ⟨t, ⟨ht, htP⟩, rfl⟩))
noncomputable def gP (F : Finset (Set V)) (c : Set V → V) : Set (Finset V) :=
 {s | ∃ t : Finset (Set V), t.Nonempty ∧ t ⊆ F ∧
     (t : Set (Set V)).Pairwise (fun P Q => P ⊆ Q ∨ Q ⊆ P) ∧ s = t.image c}
omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
lemma z4 {F : Finset (Set V)} {P : Set V}
   {c : Set V → V} {s : Finset V} (hs : s ∈ gP (F.erase P) c) :
   s ∈ gP F c := by
 classical
 obtain ⟨t, hne, hsub, hchain, he⟩ := hs
 exact ⟨t, hne, hsub.trans (Finset.erase_subset _ _), hchain, he⟩
omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
lemma MY {F : Finset (Set V)} {P : Set V}
   (hm : Maximal (· ∈ F) P) (c : Set V → V)
   (hc : ∀ Q ∈ F, c Q ∈ P ↔ Q ⊆ P) (s : Finset V) :
   s ∈ gP F c ↔ s ∈ gP (F.erase P) c ∨
     s = {c P} ∨ ∃ t ∈ gP (F.erase P) c,
       (t : Set V) ⊆ P ∧ s = insert (c P) t := by
 classical
 constructor
 · rintro ⟨t, hne, hsub, hchain, rfl⟩
   by_cases hP : P ∈ t
   · have hQP (Q : Set V) (hQ : Q ∈ t) : Q ⊆ P := by
       by_cases he : Q = P
       · exact he ▸ Set.Subset.refl _
       · rcases hchain hQ hP he with h | h
         · exact h
         · exact hm.2 (hsub hQ) h
     by_cases hempty : t.erase P = ∅
     · right; left
       have ht : t = {P} := by
         ext Q
         simp only [Finset.mem_singleton]
         constructor
         · intro hQ
           by_contra hn
           have hh : Q ∈ t.erase P := Finset.mem_erase.mpr ⟨hn, hQ⟩
           rw [hempty] at hh
           exact Finset.notMem_empty Q hh
         · rintro rfl; exact hP
       simp [ht]
     · right; right
       refine ⟨(t.erase P).image c, ?_, ?_, ?_⟩
       · exact ⟨t.erase P, Finset.nonempty_iff_ne_empty.mpr hempty,
           fun Q hQ => Finset.mem_erase.mpr
             ⟨(Finset.mem_erase.mp hQ).1, hsub (Finset.mem_of_mem_erase hQ)⟩,
           hchain.mono (Finset.erase_subset _ _), rfl⟩
       · intro x hx
         obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hx
         exact (hc Q (hsub (Finset.mem_of_mem_erase hQ))).mpr
           (hQP Q (Finset.mem_of_mem_erase hQ))
       · rw [← Finset.image_insert, Finset.insert_erase hP]
   · left
     exact ⟨t, hne, fun Q hQ => Finset.mem_erase.mpr
       ⟨fun he => hP (he ▸ hQ), hsub hQ⟩, hchain, rfl⟩
 · rintro (hs | rfl | ⟨s, ⟨t, hne, hsub, hchain, rfl⟩, hcorn, rfl⟩)
   · exact z4 hs
   · exact ⟨{P}, Finset.singleton_nonempty _, by simpa using hm.1,
       by simp, by simp⟩
   · refine ⟨insert P t, Finset.insert_nonempty _ _, ?_, ?_, by simp⟩
     · intro Q hQ
       rcases Finset.mem_insert.mp hQ with rfl | hQ
       · exact hm.1
       · exact Finset.mem_of_mem_erase (hsub hQ)
     · rw [Finset.coe_insert, Set.pairwise_insert]
       refine ⟨hchain, ?_⟩
       intro Q hQ _
       have hQF := Finset.mem_of_mem_erase (hsub hQ)
       have hQP := (hc Q hQF).mp (hcorn (Finset.mem_image_of_mem c hQ))
       exact ⟨Or.inr hQP, Or.inl hQP⟩
theorem vh (F : Finset (Set V))
   (hF : oT F) (c : Set V → V)
   (hcenters : ∀ P ∈ F, ∃ p : je P, p.center = c P) :
   ∃ B : f8 F, B.complex.faces = gP F c := by
 classical
 revert hF hcenters
 refine F.strongInductionOn ?_
 intro F ih hF hcenters
 by_cases hne : F.Nonempty
 · obtain ⟨P, hm⟩ := Finset.exists_maximal hne
   obtain ⟨B, hB⟩ := ih (F.erase P) (Finset.erase_ssubset hm.1)
     (hF.erase_maximal hm) (fun Q hQ => hcenters Q (Finset.mem_of_mem_erase hQ))
   obtain ⟨p, hp⟩ := hcenters P hm.1
   refine ⟨B.extend hF hm p, ?_⟩
   ext s
   rw [f8.Ot, hB, hp]
   exact (MY hm c (fun Q hQ => by
     obtain ⟨q, hq⟩ := hcenters Q hQ
     rw [← hq]
     exact q.center_mem_iff_subset (hF.inter Q hQ P hm.1)) s).symm
 · have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
   subst F
   let B : f8 (∅ : Finset (Set V)) := {
     complex := ⊥
     finite := by simp [Geometry.SimplicialComplex.faces_bot]
     space := by ext x; simp [sw, Geometry.SimplicialComplex.space_bot]
     trace := by simp
     carrier := by simp [Geometry.SimplicialComplex.faces_bot] }
   refine ⟨B, ?_⟩
   ext s
   simp only [B, Geometry.SimplicialComplex.faces_bot, Set.mem_empty_iff_false,
     false_iff]
   rintro ⟨t, ht, htF, _⟩
   have ht0 : t = ∅ := Finset.subset_empty.mp htF
   exact ht.ne_empty ht0
end aE.Sparse.Cuts
end OAI
end
section
namespace OAI
namespace aE.Sparse.Cuts
open Set Finset
open scoped Classical
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
section CellVertices
open Filter
open scoped Topology
variable {I : Type*} [Fintype I]
noncomputable def gT (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) : Finset I :=
 Finset.univ.filter fun i => a i x = b i
lemma kd (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) (i : I) :
   i ∈ gT a b x ↔ a i x = b i := by
 classical
 simp [gT]
lemma oc
   (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) {x y : E}
   (hx : x ∈ cell a b)
   (hactive : gT a b x = gT a b y) :
   ∃ t : ℝ, 0 < t ∧ x + t • (x - y) ∈ cell a b := by
 have hi (i : I) : ∀ᶠ t : ℝ in 𝓝 0, a i (x + t • (x - y)) ≤ b i := by
   by_cases h : a i x = b i
   · have hyi : a i y = b i := by
       rw [← kd, ← hactive, kd]
       exact h
     filter_upwards [] with t
     simp only [map_add, map_smul, map_sub, smul_eq_mul, h, hyi, sub_self,
       mul_zero, add_zero, le_refl]
   · have hlt : a i x < b i := lt_of_le_of_ne (hx i) h
     have hc : Continuous (fun t : ℝ => a i x + t * (a i x - a i y)) := by fun_prop
     have he : ∀ᶠ t : ℝ in 𝓝 0, a i x + t * (a i x - a i y) < b i :=
       hc.continuousAt.eventually (gt_mem_nhds (by simpa using hlt))
     filter_upwards [he] with t ht
     simpa only [map_add, map_smul, map_sub, smul_eq_mul] using ht.le
 have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, a i (x + t • (x - y)) ≤ b i :=
   Filter.eventually_all.mpr hi
 obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hall
 refine ⟨δ / 2, by positivity, hball ?_⟩
 simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
 rw [abs_of_pos (by positivity : 0 < δ / 2)]
 linarith
lemma jG
   (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) :
   Set.InjOn (gT a b) ((cell a b).extremePoints ℝ) := by
 intro x hx y hy hactive
 obtain ⟨t, ht, hz⟩ := oc a b hx.1 hactive
 have hsum : t + 1 ≠ 0 := by positivity
 have hseg : x ∈ openSegment ℝ y (x + t • (x - y)) := by
   apply mem_openSegment_iff_div.mpr
   refine ⟨t, 1, ht, by norm_num, ?_⟩
   simp only [smul_add, smul_sub, smul_smul]
   rw [show 1 / (t + 1) * t = t / (t + 1) by ring]
   calc
     _ = (1 / (t + 1) + t / (t + 1)) • x := by module
     _ = x := by rw [← add_div, add_comm 1 t, div_self hsum, one_smul]
 exact (hx.2 hy.1 hz hseg).symm
lemma Dk
   (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) :
   ((cell a b).extremePoints ℝ).Finite := by
 classical
 exact Set.Finite.of_injOn (t := Set.univ) (Set.mapsTo_univ _ _)
   (jG a b) Set.finite_univ
noncomputable def gN (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) : Finset E :=
 (Dk a b).toFinset
@[simp] lemma n7
   (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) :
   x ∈ gN a b ↔ x ∈ (cell a b).extremePoints ℝ :=
 Set.Finite.mem_toFinset _
variable [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
 [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
lemma Br
   (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
   (hc : IsCompact (cell a b)) :
   cell a b = convexHull ℝ (gN a b : Set E) := by
 have hv : Convex ℝ (cell a b) := by
   intro x hx y hy r s hr hs hrs i
   simp only [map_add, map_smul, smul_eq_mul]
   calc
     r * a i x + s * a i y ≤ r * b i + s * b i :=
       add_le_add (mul_le_mul_of_nonneg_left (hx i) hr)
         (mul_le_mul_of_nonneg_left (hy i) hs)
     _ = b i := by rw [← add_mul, hrs, one_mul]
 have he : (gN a b : Set E) =
     (cell a b).extremePoints ℝ := by
   ext x
   exact n7 a b x
 have h := closure_convexHull_extremePoints hc hv
 rw [← he, ((gN a b).finite_toSet.isClosed_convexHull (𝕜 := ℝ)).closure_eq] at h
 exact h.symm
end CellVertices
section Arrangements
variable {V I J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [FiniteDimensional ℝ V] [Fintype I] [Fintype J]
omit [Fintype I] in
lemma Qc (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) : IsClosed (cell a b) := by
 have he : cell a b = ⋂ i, {x | a i x ≤ b i} := by ext x; simp [cell]
 rw [he]
 exact isClosed_iInter fun i => isClosed_le (a i).continuous_of_finiteDimensional continuous_const
lemma og (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
   (hb : Bornology.IsBounded (cell a b)) :
   cell a b = convexHull ℝ (gN a b : Set V) :=
 Br a b (Metric.isCompact_of_isClosed_isBounded (Qc a b) hb)
noncomputable def je.ofBounded (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
   (hb : Bornology.IsBounded (cell a b)) (hne : (cell a b).Nonempty) :
   je (cell a b) := by
 have he := og a b hb
 have hvn : (gN a b).Nonempty :=
   Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp (he ▸ hne))
 exact je.Py _ a b rfl hb (dN (gN a b))
   (he ▸ kq hvn) (fun f d hf hc x hx =>
     LQ hvn f d (he ▸ hf) hc x (he ▸ hx))
def iJ (a : J → V →ₗ[ℝ] ℝ) (s : J → Bool) (j : J) : V →ₗ[ℝ] ℝ :=
 if s j then a j else -a j
def jC (b : J → ℝ) (s : J → Bool) (j : J) : ℝ :=
 if s j then b j else -b j
def gI (P : Set V) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
   (s : J → Bool) : Set V := P ∩ cell (iJ a s) (jC b s)
lemma oI {P : Set V} (p : je P)
   (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ) (s : J → Bool)
   (hne : (gI P a b s).Nonempty) :
   Nonempty (je (gI P a b s)) ∧
   ∃ v : Finset V, gI P a b s = convexHull ℝ (v : Set V) := by
 let a' : Fin p.n ⊕ J → V →ₗ[ℝ] ℝ := Sum.elim p.a (iJ a s)
 let b' : Fin p.n ⊕ J → ℝ := Sum.elim p.b (jC b s)
 have he : gI P a b s = cell a' b' := by
   ext x
   constructor
   · rintro ⟨hx, hy⟩ i
     cases i with
     | inl i => exact (p.Pq ▸ hx) i
     | inr j => exact hy j
   · intro hx
     exact ⟨p.Pq.symm ▸ (show x ∈ cell p.a p.b from fun i => hx (Sum.inl i)),
       fun j => hx (Sum.inr j)⟩
 have hb : Bornology.IsBounded (cell a' b') :=
   he ▸ p.bounded.subset Set.inter_subset_left
 exact ⟨⟨he ▸ je.ofBounded a' b' hb (he ▸ hne)⟩,
   gN a' b', he.trans (og a' b' hb)⟩
omit [FiniteDimensional ℝ V] in
lemma D9 (P : Set V) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
   (s t : J → Bool) : eO (gI P a b s ∩ gI P a b t)
     (gI P a b s) := by
 classical
 let T : Finset J := Finset.univ.filter fun j => s j ≠ t j
 let f : V →ₗ[ℝ] ℝ := ∑ j ∈ T, iJ a s j
 let d : ℝ := ∑ j ∈ T, jC b s j
 have hle {x : V} (hx : x ∈ gI P a b s) : f x ≤ d := by
   simp only [f, LinearMap.sum_apply]
   exact Finset.sum_le_sum fun j _ => hx.2 j
 have heq {x : V} (hx : x ∈ gI P a b s) :
     f x = d ↔ ∀ j ∈ T, iJ a s j x = jC b s j := by
   simp only [f, d, LinearMap.sum_apply]
   exact Finset.sum_eq_sum_iff_of_le (fun j _ => hx.2 j)
 refine ⟨f, d, fun _ hx => hle hx, ?_⟩
 ext x
 constructor
 · rintro ⟨hxs, hxt⟩
   refine ⟨hxs, (heq hxs).mpr ?_⟩
   intro j hj
   have hst : s j ≠ t j := (Finset.mem_filter.mp hj).2
   have hs := hxs.2 j
   have ht := hxt.2 j
   cases hs' : s j <;> cases ht' : t j <;>
     simp only [hs', ht', iJ, jC, Bool.false_eq_true, ↓reduceIte,
       LinearMap.neg_apply, ne_eq, not_true_eq_false] at hst hs ht ⊢ <;> linarith
 · rintro ⟨hxs, hfx⟩
   refine ⟨hxs, hxs.1, ?_⟩
   intro j
   by_cases hst : s j = t j
   · simpa only [iJ, jC, ← hst] using hxs.2 j
   · have hjeq := (heq hxs).mp hfx j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hst⟩)
     cases hs' : s j <;> cases ht' : t j <;>
       simp only [hs', ht', iJ, jC, Bool.false_eq_true, ↓reduceIte,
         LinearMap.neg_apply, not_true_eq_false] at hst hjeq ⊢ <;> linarith
omit [Fintype J] [FiniteDimensional ℝ V] in
lemma P7 (P : Set V) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ) :
   P = ⋃ s : J → Bool, gI P a b s := by
 classical
 ext x
 constructor
 · intro hx
   apply Set.mem_iUnion.mpr
   refine ⟨fun j => decide (a j x ≤ b j), hx, ?_⟩
   intro j
   by_cases h : a j x ≤ b j
   · simp [iJ, jC, h]
   · simp only [iJ, jC, h, decide_false, Bool.false_eq_true,
       ↓reduceIte, LinearMap.neg_apply]
     linarith
 · intro hx
   obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx
   exact hs.1
end Arrangements
section ArrangementTriangulation
variable {V J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [FiniteDimensional ℝ V] [Fintype J]
omit [FiniteDimensional ℝ V] in
lemma tP {P Q : Set V}
   (hPQ : eO (P ∩ Q) P) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
   (s t : J → Bool) : eO
     (gI P a b s ∩ gI Q a b t) (gI P a b s) := by
 have hQ := hPQ.inter_restrict (show gI P a b s ⊆ P from Set.inter_subset_left)
 have hT := D9 P a b s t
 have hh := hQ.supporting_inter hT
 convert hh using 1
 ext x
 simp only [gI, Set.mem_inter_iff]
 tauto
noncomputable def e9 (A : Finset (Set V))
   (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ) : Finset (Set V) := by
 classical
 exact ((A ×ˢ Finset.univ).image (fun ps : Set V × (J → Bool) => gI ps.1 a b ps.2)).filter
   Set.Nonempty
omit [FiniteDimensional ℝ V] in
lemma eD (A : Finset (Set V)) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
   (Q : Set V) : Q ∈ e9 A a b ↔
     ∃ P ∈ A, ∃ s : J → Bool, Q = gI P a b s ∧ Q.Nonempty := by
 classical
 simp only [e9, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
   Finset.mem_univ, and_true, Prod.exists]
 constructor
 · rintro ⟨⟨P, s, hP, he⟩, hne⟩
   exact ⟨P, hP, s, he.symm, hne⟩
 · rintro ⟨P, hP, s, he, hne⟩
   exact ⟨⟨P, s, hP, he.symm⟩, hne⟩
end ArrangementTriangulation
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [FiniteDimensional ℝ V]
omit [FiniteDimensional ℝ V] in
lemma iG (f : V →ᵃ[ℝ] ℝ) (x : V) : f x = f.linear x + f 0 := by
 exact congrFun f.decomp x
theorem J4 (s : Finset V) (hs : s.Nonempty)
   (hi : AffineIndependent ℝ ((↑) : s → V)) :
   Nonempty (je (convexHull ℝ (s : Set V))) := by
 classical
 obtain ⟨t, hst, htind, httop⟩ :=
   exists_subset_affineIndependent_affineSpan_eq_top hi
 let B : AffineBasis t ℝ V := ⟨Subtype.val, htind, by simpa using httop⟩
 let : Finite t := B.finite
 let : Fintype t := Fintype.ofFinite t
 let v : Finset V := (B.setFinite).toFinset
 have hv : (v : Set V) = t := Set.Finite.coe_toFinset _
 have hBrange : Set.range B = t := Subtype.range_coe
 let a : t → V →ₗ[ℝ] ℝ := fun i => -(B.coord i).linear
 let b : t → ℝ := fun i => B.coord i 0
 have hfull : convexHull ℝ (v : Set V) = cell a b := by
   have he : convexHull ℝ (v : Set V) = convexHull ℝ (Set.range B) :=
     congrArg (convexHull ℝ) (hv.trans hBrange.symm)
   rw [he, B.convexHull_eq_nonneg_coord]
   ext x
   constructor
   · intro hx i
     have hd := iG (B.coord i) x
     have hc := hx i
     change -(B.coord i).linear x ≤ B.coord i 0
     linarith
   · intro hx i
     have hd := iG (B.coord i) x
     have hc : -(B.coord i).linear x ≤ B.coord i 0 := hx i
     linarith
 have hfull_ne : (cell a b).Nonempty := by
   apply hfull ▸ ((convexHull_nonempty_iff).mpr ?_)
   obtain ⟨x, hx⟩ := hs
   exact ⟨x, by rw [hv]; exact hst hx⟩
 have hbounded : Bornology.IsBounded (cell a b) := by
   rw [← hfull]
   exact (v.finite_toSet.isCompact_convexHull ℝ).isBounded
 let p : je (convexHull ℝ (v : Set V)) :=
   hfull ▸ je.ofBounded a b hbounded hfull_ne
 let S : Finset t := Finset.univ.filter fun i => (i : V) ∈ s
 let f : V →ᵃ[ℝ] ℝ := ∑ i ∈ S, B.coord i
 have hf_basis (i : t) : f (B i) = if (i : V) ∈ s then 1 else 0 := by
   have hsum (T : Finset t) : (∑ j ∈ T, B.coord j) (B i) =
       ∑ j ∈ T, B.coord j (B i) := by
     induction T using Finset.induction_on with
     | empty => simp
     | @insert j T hj ih => simp [Finset.sum_insert hj, ih]
   rw [hsum]
   simp only [B.coord_apply]
   simp [S]
 have hle : ∀ x ∈ (v : Set V), f.linear x ≤ 1-f 0 := by
   intro x hx
   have hxt : x ∈ t := hv ▸ hx
   have hh := hf_basis ⟨x, hxt⟩
   have hd := iG f x
   change f x = if x ∈ s then 1 else 0 at hh
   split_ifs at hh <;> linarith
 have he : (v : Set V) ∩ {x | f.linear x = 1-f 0} = (s : Set V) := by
   ext x
   constructor
   · rintro ⟨hx, he⟩
     have hxt : x ∈ t := hv ▸ hx
     have hh := hf_basis ⟨x, hxt⟩
     have hd := iG f x
     change f x = if x ∈ s then 1 else 0 at hh
     by_contra hxs
     change x ∉ s at hxs
     rw [ite_eq_right hxs] at hh
     change f.linear x = 1-f 0 at he
     linarith
   · intro hx
     have hxt := hst hx
     refine ⟨by rw [hv]; exact hxt, ?_⟩
     have hh := hf_basis ⟨x, hxt⟩
     have hd := iG f x
     change f x = if x ∈ s then 1 else 0 at hh
     change x ∈ s at hx
     rw [ite_eq_left hx] at hh
     change f.linear x = 1-f 0
     linarith
 have hface : eO (convexHull ℝ (s : Set V))
     (convexHull ℝ (v : Set V)) := by
   refine ⟨f.linear, 1-f 0, qQ _ _ _ hle, ?_⟩
   rw [ju _ f.linear (1-f 0) hle, he]
 exact ⟨p.supportingFace v rfl hface (convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr hs))⟩
omit [FiniteDimensional ℝ V] in
lemma D6 (s t : Finset V)
   (hi : AffineIndependent ℝ ((↑) : s → V)) :
   ∃ f : V →ᵃ[ℝ] ℝ, ∀ x ∈ s, f x = if x ∈ t then 1 else 0 := by
 classical
 obtain ⟨u, hsu, huind, hutop⟩ := exists_subset_affineIndependent_affineSpan_eq_top hi
 let B : AffineBasis u ℝ V := ⟨Subtype.val, huind, by simpa using hutop⟩
 let T : Finset u := t.preimage Subtype.val Subtype.val_injective.injOn
 refine ⟨∑ i ∈ T, B.coord i, ?_⟩
 intro x hx
 let i : u := ⟨x, hsu hx⟩
 have hsum (R : Finset u) : (∑ j ∈ R, B.coord j) (B i) =
     ∑ j ∈ R, B.coord j (B i) := by
   induction R using Finset.induction_on with
   | empty => simp
   | @insert j R hj ih => simp [Finset.sum_insert hj, ih]
 change (∑ j ∈ T, B.coord j) (B i) = _
 rw [hsum]
 simp [T, B.coord_apply, i]
omit [FiniteDimensional ℝ V] in
lemma E5 (s t : Finset V)
   (hi : AffineIndependent ℝ ((↑) : s → V)) (ht : t ⊆ s) :
   eO (convexHull ℝ (t : Set V)) (convexHull ℝ (s : Set V)) := by
 classical
 obtain ⟨f, hf⟩ := D6 s t hi
 have hle : ∀ x ∈ (s : Set V), f.linear x ≤ 1-f 0 := by
   intro x hx
   have hh := hf x hx
   have hd := iG f x
   split_ifs at hh <;> linarith
 refine ⟨f.linear, 1-f 0, qQ _ _ _ hle, ?_⟩
 rw [ju _ f.linear (1-f 0) hle]
 congr 1
 ext x
 constructor
 · intro hx
   refine ⟨ht hx, ?_⟩
   have hh := hf x (ht hx)
   have hd := iG f x
   change x ∈ t at hx
   rw [ite_eq_left hx] at hh
   change f.linear x = 1-f 0
   linarith
 · rintro ⟨hx, he⟩
   have hh := hf x hx
   have hd := iG f x
   change f.linear x = 1-f 0 at he
   by_contra hxt
   change x ∉ t at hxt
   rw [ite_eq_right hxt] at hh
   linarith
end aE.Sparse.Cuts
end OAI
end
section
namespace OAI
namespace aE.Sparse.Cuts
open Set Finset
open scoped Classical
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
section CanonicalCenters
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [NormedAddCommGroup W] [NormedSpace ℝ W]
noncomputable def jT (P : Set V) : Finset V :=
 if h : (P.extremePoints ℝ).Finite then h.toFinset else ∅
noncomputable def d6 (P : Set V) : V := dN (jT P)
lemma j8 {P : Set V} (hP : (P.extremePoints ℝ).Finite) :
   (jT P : Set V) = P.extremePoints ℝ := by
 simp [jT, hP]
lemma kB (s : Finset V) :
   ((convexHull ℝ (s : Set V)).extremePoints ℝ).Finite :=
 s.finite_toSet.subset extremePoints_convexHull_subset
lemma uO (s : Finset V) :
   convexHull ℝ (s : Set V) =
     convexHull ℝ (jT (convexHull ℝ (s : Set V)) : Set V) := by
 have hfin := kB s
 rw [j8 hfin]
 have hk := closure_convexHull_extremePoints (s.finite_toSet.isCompact_convexHull ℝ)
   (convex_convexHull ℝ (s : Set V))
 rw [(hfin.isClosed_convexHull ℝ).closure_eq] at hk
 exact hk.symm
variable [FiniteDimensional ℝ V]
theorem rJ (F : Finset (Set V))
   (hF : oT F) :
   ∃ B : f8 F, B.complex.faces = gP F d6 := by
 apply vh F hF d6
 intro P hP
 obtain ⟨p⟩ := hF.data P hP
 exact ⟨p.canonical, rfl⟩
end CanonicalCenters
section CanonicalFaceFamilies
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [NormedAddCommGroup W] [NormedSpace ℝ W]
noncomputable def Ac (P : Set V) : Finset (Set V) :=
 if h : {Q : Set V | Q.Nonempty ∧ eO Q P}.Finite then h.toFinset else ∅
noncomputable def fO (A : Finset (Set V)) : Finset (Set V) :=
 A.biUnion Ac
lemma oX {P Q : Set V} (hP : ∃ s : Finset V, P = convexHull ℝ (s : Set V)) :
   Q ∈ Ac P ↔ Q.Nonempty ∧ eO Q P := by
 obtain ⟨s, rfl⟩ := hP
 simp [Ac, Ij s]
lemma vT (A : Finset (Set V))
   (hvertices : ∀ P ∈ A, ∃ s : Finset V, P = convexHull ℝ (s : Set V)) (Q : Set V) :
   Q ∈ fO A ↔ ∃ P ∈ A, Q.Nonempty ∧ eO Q P := by
 simp only [fO, Finset.mem_biUnion]
 constructor
 · rintro ⟨P, hP, hQ⟩
   exact ⟨P, hP, (oX (hvertices P hP)).mp hQ⟩
 · rintro ⟨P, hP, hQ⟩
   exact ⟨P, hP, (oX (hvertices P hP)).mpr hQ⟩
theorem DH (A : Finset (Set V))
   (hdata : ∀ P ∈ A, Nonempty (je P))
   (hvertices : ∀ P ∈ A, ∃ s : Finset V, P = convexHull ℝ (s : Set V))
   (hinter : ∀ P ∈ A, ∀ Q ∈ A, eO (P ∩ Q) P) :
   oT (fO A) := by
 have hmem := vT A hvertices
 refine ⟨?_, ?_, ?_⟩
 · intro Q hQ
   obtain ⟨P, hP, hne, hQP⟩ := (hmem Q).mp hQ
   obtain ⟨p⟩ := hdata P hP
   obtain ⟨s, hs⟩ := hvertices P hP
   exact ⟨p.supportingFace s hs hQP hne⟩
 · intro Q hQ R hRQ hne
   obtain ⟨P, hP, _, hQP⟩ := (hmem Q).mp hQ
   obtain ⟨s, hs⟩ := hvertices P hP
   apply (hmem R).mpr
   refine ⟨P, hP, hne, ?_⟩
   rw [hs] at hQP ⊢
   exact hQP.trans_finite_hull hRQ
 · intro Q hQ R hR
   obtain ⟨P, hP, _, hQP⟩ := (hmem Q).mp hQ
   obtain ⟨S, hS, _, hRS⟩ := (hmem R).mp hR
   obtain ⟨s, hs⟩ := hvertices P hP
   obtain ⟨t, _, ht⟩ := (hs ▸ hQP).eq_convexHull_subset
   exact hQP.inter_of_parent_inter hRS (hinter P hP S hS) ht
variable [FiniteDimensional ℝ V]
theorem qG (A : Finset (Set V))
   (hdata : ∀ P ∈ A, Nonempty (je P))
   (hvertices : ∀ P ∈ A, ∃ s : Finset V, P = convexHull ℝ (s : Set V))
   (hinter : ∀ P ∈ A, ∀ Q ∈ A, eO (P ∩ Q) P) :
   ∃ B : f8 A,
     B.complex.faces = gP (fO A) d6 := by
 have hmem := vT A hvertices
 have hsubset : A ⊆ fO A := by
   intro P hP
   apply (hmem P).mpr
   obtain ⟨p⟩ := hdata P hP
   exact ⟨P, hP, ⟨p.center, p.Ou⟩, Lb P⟩
 obtain ⟨B, hB⟩ := rJ (fO A)
   (DH A hdata hvertices hinter)
 let C : f8 A := {
   complex := B.complex
   finite := B.finite
   space := by
     rw [B.space]
     ext x
     constructor
     · rintro ⟨Q, hQ, hxQ⟩
       obtain ⟨P, hP, _, hQP⟩ := (hmem Q).mp hQ
       exact ⟨P, hP, hQP.subset hxQ⟩
     · rintro ⟨P, hP, hxP⟩
       exact ⟨P, hsubset hP, hxP⟩
   trace := fun P hP => B.trace P (hsubset hP)
   carrier := by
     intro s hs
     obtain ⟨Q, hQ, hsQ⟩ := B.carrier s hs
     obtain ⟨P, hP, _, hQP⟩ := (hmem Q).mp hQ
     exact ⟨P, hP, hsQ.trans hQP.subset⟩ }
 exact ⟨C, hB⟩
end CanonicalFaceFamilies
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
lemma zH (f : E →ᵃ[ℝ] F) (hf : Function.Injective f)
   {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) :
   AffineIndependent ℝ ((↑) : s.map ⟨f, hf⟩ → F) := by
 have h := hs.map' f hf
 have he : f ∘ ((↑) : s → E) =
     ((↑) : s.map ⟨f, hf⟩ → F) ∘ (s.equivMap ⟨f, hf⟩) := rfl
 rw [he, affineIndependent_equiv] at h
 exact h
noncomputable def nU (K : Geometry.SimplicialComplex ℝ E)
   (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) : Geometry.SimplicialComplex ℝ F where
 faces := (fun s : Finset E => s.map ⟨f, hf⟩) '' K.faces
 isRelLowerSet_faces := by
   intro s hs
   obtain ⟨t, ht, rfl⟩ := hs
   refine ⟨(K.nonempty_of_mem_faces ht).map, ?_⟩
   intro u hut hu
   let t' := t.filter (fun x => f x ∈ u)
   have he : t'.map ⟨f, hf⟩ = u := by
     ext y
     simp only [Finset.mem_map, Finset.mem_filter, t']
     constructor
     · rintro ⟨x, ⟨_, hu⟩, rfl⟩; exact hu
     · intro hy
       obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (hut hy)
       exact ⟨x, ⟨hx, hy⟩, rfl⟩
   refine ⟨t', K.down_closed ht (Finset.filter_subset _ _) ?_, he⟩
   exact Finset.map_nonempty.mp (he.symm ▸ hu)
 indep := by
   rintro s ⟨t, ht, rfl⟩
   exact zH f hf (K.indep ht)
 inter_subset_convexHull := by
   rintro s t ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ x hx
   have hconv (a : Finset E) :
       convexHull ℝ (a.map ⟨f, hf⟩ : Set F) = f '' convexHull ℝ (a : Set E) := by
     rw [Finset.coe_map]
     exact (f.image_convexHull (a : Set E)).symm
   rw [hconv, hconv, ← Set.image_inter hf] at hx
   obtain ⟨y, hy, rfl⟩ := hx
   have hh := K.inter_subset_convexHull hu hv hy
   have hab : ((u.map ⟨f, hf⟩ ∩ v.map ⟨f, hf⟩ : Finset F) : Set F) =
       ((u ∩ v).map ⟨f, hf⟩ : Set F) := by rw [Finset.map_inter]
   rw [← Finset.coe_inter, hab, hconv]
   exact ⟨y, by simpa only [Finset.coe_inter] using hh, rfl⟩
lemma Da (K : Geometry.SimplicialComplex ℝ E)
   (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) (hK : K.faces.Finite) :
   (nU K f hf).faces.Finite := hK.image _
lemma k6 (f : E →ᵃ[ℝ] F)
   (hf : Function.Injective f) (P : Set E) :
   f '' P.extremePoints ℝ = (f '' P).extremePoints ℝ := by
 ext y
 constructor
 · rintro ⟨x, hx, rfl⟩
   obtain ⟨hxP, hxe⟩ := mem_extremePoints_iff_left.mp hx
   apply mem_extremePoints_iff_left.mpr
   refine ⟨⟨x, hxP, rfl⟩, ?_⟩
   rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
   rw [← image_openSegment ℝ f a b, hf.mem_set_image] at hab
   exact congrArg f (hxe a ha b hb hab)
 · intro hy
   obtain ⟨hyP, hye⟩ := mem_extremePoints_iff_left.mp hy
   obtain ⟨x, hx, rfl⟩ := hyP
   refine ⟨x, mem_extremePoints_iff_left.mpr ⟨hx, ?_⟩, rfl⟩
   intro a ha b hb hab
   apply hf
   apply hye _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
   rw [← image_openSegment ℝ f a b]
   exact ⟨x, hab, rfl⟩
noncomputable def oH (K : Geometry.SimplicialComplex ℝ F)
   (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) : Geometry.SimplicialComplex ℝ E where
 faces := (fun s : Finset E => s.map ⟨f, hf⟩) ⁻¹' K.faces
 isRelLowerSet_faces := by
   intro s hs
   refine ⟨Finset.map_nonempty.mp (K.nonempty_of_mem_faces hs), ?_⟩
   intro t hts ht
   exact K.down_closed hs (Finset.map_subset_map.mpr hts) ht.map
 indep := by
   intro s hs
   apply AffineIndependent.of_comp f
   have h := (affineIndependent_equiv (s.equivMap ⟨f,hf⟩)).mpr (K.indep hs)
   exact h
 inter_subset_convexHull := by
   intro s t hs ht x hx
   have hconv (a : Finset E) :
       convexHull ℝ (a.map ⟨f, hf⟩ : Set F) = f '' convexHull ℝ (a : Set E) := by
     rw [Finset.coe_map]
     exact (f.image_convexHull (a : Set E)).symm
   have hx' : f x ∈ convexHull ℝ (s.map ⟨f,hf⟩ : Set F) ∩
       convexHull ℝ (t.map ⟨f,hf⟩ : Set F) := by
     rw [hconv, hconv]
     exact ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩
   have hh := K.inter_subset_convexHull hs ht hx'
   rw [← Finset.coe_inter, ← Finset.map_inter, hconv, hf.mem_set_image] at hh
   simpa only [Finset.coe_inter] using hh
lemma zj (K : Geometry.SimplicialComplex ℝ F)
   (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) (hK : K.faces.Finite) :
   (oH K f hf).faces.Finite := by
 exact hK.preimage (Finset.map_injective ⟨f, hf⟩).injOn
lemma yF (K : Geometry.SimplicialComplex ℝ F)
   (f : E →ᵃ[ℝ] F) (hf : Function.Injective f)
   (hK : ∀ s ∈ K.faces, (s : Set F) ⊆ Set.range f) :
   nU (oH K f hf) f hf = K := by
 apply Geometry.SimplicialComplex.ext
 ext s
 constructor
 · rintro ⟨t, ht, rfl⟩
   exact ht
 · intro hs
   let t := s.preimage f hf.injOn
   have ht : t.map ⟨f,hf⟩ = s := by
     ext y
     simp only [Finset.mem_map, t, Finset.mem_preimage]
     constructor
     · rintro ⟨x, hx, rfl⟩; exact hx
     · intro hy
       obtain ⟨x, rfl⟩ := hK s hs hy
       exact ⟨x, hy, rfl⟩
   exact ⟨t, show t.map ⟨f,hf⟩ ∈ K.faces by rwa [ht], ht⟩
end aE.Sparse.Cuts
end OAI
end
section
namespace OAI
namespace aE.Sparse.Cuts
open Set Finset
open scoped Classical
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
section EmbeddingNaturality
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [NormedAddCommGroup W] [NormedSpace ℝ W]
lemma Jw (f : V →ᵃ[ℝ] W) (hf : Function.Injective f)
   {s : Finset V} (hs : s.Nonempty) :
   dN (s.map ⟨f, hf⟩) = f (dN s) := by
 rw [r5 hs, r5 hs.map, Finset.centroid_map]
 simp only [Finset.centroid_def]
 convert (s.map_affineCombination id (s.centroidWeights ℝ)
   (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs) f).symm using 1
 rfl
lemma zA (f : V →ᵃ[ℝ] W) (hf : Function.Injective f)
   (P : Set V) (hP : (P.extremePoints ℝ).Finite) :
   jT (f '' P) = (jT P).map ⟨f, hf⟩ := by
 have himg : ((f '' P).extremePoints ℝ).Finite :=
   (k6 f hf P) ▸ hP.image f
 apply Finset.coe_injective
 rw [j8 himg, Finset.coe_map, j8 hP]
 exact (k6 f hf P).symm
lemma BK (f : V →ᵃ[ℝ] W) (hf : Function.Injective f)
   (P : Set V) (hP : (P.extremePoints ℝ).Finite) (hne : (P.extremePoints ℝ).Nonempty) :
   d6 (f '' P) = f (d6 P) := by
 unfold d6
 rw [zA f hf P hP]
 apply Jw f hf
 apply Finset.coe_nonempty.mp
 rwa [j8 hP]
lemma vI (f : V →ᵃ[ℝ] W) (hf : Function.Injective f)
   {P : Set V} (hP : ∃ s : Finset V, P = convexHull ℝ (s : Set V)) :
   Ac (f '' P) = (Ac P).image (fun Q => f '' Q) := by
 have himg : ∃ s : Finset W, f '' P = convexHull ℝ (s : Set W) := by
   obtain ⟨s, rfl⟩ := hP
   refine ⟨s.map ⟨f, hf⟩, ?_⟩
   rw [Finset.coe_map]
   exact f.image_convexHull (s : Set V)
 ext Q
 rw [oX himg, Finset.mem_image]
 constructor
 · rintro ⟨hne, hface⟩
   have hsub := hface.subset
   have he : f '' (f ⁻¹' Q) = Q := Set.image_preimage_eq_of_subset (hsub.trans (Set.image_subset_range f P))
   refine ⟨f ⁻¹' Q, (oX hP).mpr ⟨?_, ?_⟩, he⟩
   · obtain ⟨y, hy⟩ := hne
     obtain ⟨x, _, rfl⟩ := hsub hy
     exact ⟨x, hy⟩
   · have hh := hface.affine_preimage f
     simpa only [hf.preimage_image] using hh
 · rintro ⟨R, hR, rfl⟩
   obtain ⟨hne, hface⟩ := (oX hP).mp hR
   exact ⟨hne.image _, hface.affine_image_injective f hf⟩
lemma m4 (f : V →ᵃ[ℝ] W) (hf : Function.Injective f)
   (A : Finset (Set V))
   (hvertices : ∀ P ∈ A, ∃ s : Finset V, P = convexHull ℝ (s : Set V)) :
   fO (A.image fun P => f '' P) =
     (fO A).image (fun P => f '' P) := by
 unfold fO
 rw [Finset.biUnion_image, Finset.image_biUnion]
 apply Finset.biUnion_congr rfl
 intro P hP
 exact vI f hf (hvertices P hP)
end EmbeddingNaturality
section CanonicalCuts
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [FiniteDimensional ℝ V] {J : Type*} [Fintype J]
theorem r9 (A : Finset (Set V))
   (hdata : ∀ P ∈ A, Nonempty (je P))
   (hinter : ∀ P ∈ A, ∀ Q ∈ A, eO (P ∩ Q) P)
   (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ) :
   ∃ B : f8 A,
     B.complex.faces = gP (fO (e9 A a b)) d6 ∧
     ∀ P ∈ A, ∀ s : J → Bool, jK B.complex (gI P a b s) := by
 classical
 let C := e9 A a b
 have hCdata : ∀ Q ∈ C, Nonempty (je Q) := by
   intro Q hQ
   obtain ⟨P, hP, s, rfl, hne⟩ := (eD A a b Q).mp hQ
   obtain ⟨p⟩ := hdata P hP
   exact (oI p a b s hne).1
 have hCvertices : ∀ Q ∈ C, ∃ v : Finset V, Q = convexHull ℝ (v : Set V) := by
   intro Q hQ
   obtain ⟨P, hP, s, rfl, hne⟩ := (eD A a b Q).mp hQ
   obtain ⟨p⟩ := hdata P hP
   exact (oI p a b s hne).2
 have hCinter : ∀ Q ∈ C, ∀ R ∈ C, eO (Q ∩ R) Q := by
   intro Q hQ R hR
   obtain ⟨P, hP, s, rfl, _⟩ := (eD A a b Q).mp hQ
   obtain ⟨P', hP', t, rfl, _⟩ := (eD A a b R).mp hR
   exact tP (hinter P hP P' hP') a b s t
 obtain ⟨B, hB⟩ := qG C hCdata hCvertices hCinter
 have hspace : sw C = sw A := by
   ext x
   constructor
   · rintro ⟨Q, hQ, hxQ⟩
     obtain ⟨P, hP, s, rfl, _⟩ := (eD A a b Q).mp hQ
     exact ⟨P, hP, hxQ.1⟩
   · rintro ⟨P, hP, hxP⟩
     obtain ⟨s, hs⟩ := Set.mem_iUnion.mp ((P7 P a b).subset hxP)
     exact ⟨gI P a b s, (eD A a b _).mpr ⟨P, hP, s, rfl, x, hs⟩, hs⟩
 have htrace : ∀ P ∈ A, jK B.complex P := by
   intro P hP
   apply B.respects_of_carrier
   intro Q hQ
   obtain ⟨P', hP', s, rfl, _⟩ := (eD A a b Q).mp hQ
   exact (hinter P' hP' P hP).inter_restrict Set.inter_subset_left
 have hcarrier : ∀ s ∈ B.complex.faces,
     ∃ P ∈ A, convexHull ℝ (s : Set V) ⊆ P := by
   intro s hs
   obtain ⟨Q, hQ, hsQ⟩ := B.carrier s hs
   obtain ⟨P, hP, t, rfl, _⟩ := (eD A a b Q).mp hQ
   exact ⟨P, hP, hsQ.trans Set.inter_subset_left⟩
 refine ⟨⟨B.complex, B.finite, B.space.trans hspace, htrace, hcarrier⟩, hB, ?_⟩
 intro P hP s
 by_cases hne : (gI P a b s).Nonempty
 · exact B.trace _ ((eD A a b _).mpr ⟨P, hP, s, rfl, hne⟩)
 · have he : gI P a b s = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
   intro t ht
   simp [he]
end CanonicalCuts
section GeneralChains
variable {V W : Type*}
lemma Ee (A : Finset (Set V)) (c : Set V → V)
   (d : Set W → W) (f : V → W) (hf : Function.Injective f)
   (hcd : ∀ P ∈ A, d (f '' P) = f (c P)) :
   gP (A.image fun P => f '' P) d =
     (fun s : Finset V => s.map ⟨f, hf⟩) '' gP A c := by
 have hfi : Function.Injective (fun P : Set V => f '' P) := Set.image_injective.mpr hf
 ext s
 constructor
 · rintro ⟨t, hne, ht, hchain, rfl⟩
   let u := t.preimage (fun P : Set V => f '' P) hfi.injOn
   have hu : u ⊆ A := by
     intro P hP
     have htP := ht (Finset.mem_preimage.mp hP)
     obtain ⟨Q, hQ, he⟩ := Finset.mem_image.mp htP
     exact hfi he ▸ hQ
   have hut : u.image (fun P => f '' P) = t := by
     ext Q
     simp only [Finset.mem_image, u, Finset.mem_preimage]
     constructor
     · rintro ⟨P, hP, rfl⟩; exact hP
     · intro hQ
       obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp (ht hQ)
       exact ⟨P, hQ, rfl⟩
   have hune : u.Nonempty := by
     obtain ⟨Q, hQ⟩ := hne
     rw [← hut] at hQ
     obtain ⟨P, hP, _⟩ := Finset.mem_image.mp hQ
     exact ⟨P, hP⟩
   have huchain : (u : Set (Set V)).Pairwise (fun P Q => P ⊆ Q ∨ Q ⊆ P) := by
     intro P hP Q hQ hpq
     have himgne : f '' P ≠ f '' Q := fun h => hpq (hfi h)
     rcases hchain (Finset.mem_preimage.mp hP) (Finset.mem_preimage.mp hQ) himgne with h | h
     · exact Or.inl ((Set.image_subset_image_iff hf).mp h)
     · exact Or.inr ((Set.image_subset_image_iff hf).mp h)
   refine ⟨u.image c, ⟨u, hune, hu, huchain, rfl⟩, ?_⟩
   change (u.image c).map ⟨f, hf⟩ = t.image d
   rw [← hut, Finset.image_image, Finset.map_eq_image, Finset.image_image]
   apply Finset.image_congr
   intro P hP
   exact (hcd P (hu hP)).symm
 · rintro ⟨s, ⟨t, hne, ht, hchain, rfl⟩, rfl⟩
   refine ⟨t.image (fun P => f '' P), hne.image _, Finset.image_subset_image ht, ?_, ?_⟩
   · intro P hP Q hQ hpq
     obtain ⟨P', hP', rfl⟩ := Finset.mem_image.mp hP
     obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hQ
     have hne' : P' ≠ Q' := fun h => hpq (h ▸ rfl)
     rcases hchain hP' hQ' hne' with h | h
     · exact Or.inl (Set.image_mono h)
     · exact Or.inr (Set.image_mono h)
   · change (t.image c).map ⟨f, hf⟩ = (t.image fun P => f '' P).image d
     rw [Finset.map_eq_image, Finset.image_image, Finset.image_image]
     apply Finset.image_congr
     intro P hP
     exact (hcd P (ht hP)).symm
end GeneralChains
section LinearCutNaturality
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [NormedAddCommGroup W] [NormedSpace ℝ W] {J : Type*} [Fintype J]
omit [Fintype J] in
lemma oO (f : V →ₗ[ℝ] W) (P : Set V)
   (a : J → W →ₗ[ℝ] ℝ) (b : J → ℝ) (s : J → Bool) :
   f '' gI P (fun j => (a j).comp f) b s = gI (f '' P) a b s := by
 have hh (x : V) (j : J) :
     iJ (fun j => (a j).comp f) s j x = iJ a s j (f x) := by
   cases h : s j <;> simp [iJ, h]
 ext y
 constructor
 · rintro ⟨x, ⟨hx, hxa⟩, rfl⟩
   exact ⟨⟨x, hx, rfl⟩, fun j => (hh x j) ▸ hxa j⟩
 · rintro ⟨⟨x, hx, rfl⟩, hxa⟩
   exact ⟨x, ⟨hx, fun j => (hh x j).symm ▸ hxa j⟩, rfl⟩
lemma qP (f : V →ₗ[ℝ] W) (A : Finset (Set V))
   (a : J → W →ₗ[ℝ] ℝ) (b : J → ℝ) :
   e9 (A.image fun P => f '' P) a b =
     (e9 A (fun j => (a j).comp f) b).image (fun P => f '' P) := by
 ext Q
 rw [eD, Finset.mem_image]
 constructor
 · rintro ⟨P, hP, s, rfl, hne⟩
   obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hP
   rw [← oO] at hne ⊢
   exact ⟨_, (eD A _ b _).mpr
     ⟨R, hR, s, rfl, Set.image_nonempty.mp hne⟩, rfl⟩
 · rintro ⟨R, hR, rfl⟩
   obtain ⟨P, hP, s, rfl, hne⟩ := (eD A _ b R).mp hR
   refine ⟨f '' P, Finset.mem_image_of_mem _ hP, s, ?_, ?_⟩
   · exact oO f P a b s
   · exact hne.image _
lemma lT (F : Finset (Set V))
   (f : V →ᵃ[ℝ] W) (hf : Function.Injective f)
   (hF : ∀ P ∈ F, ∃ s : Finset V, s.Nonempty ∧ P = convexHull ℝ (s : Set V)) :
   gP (F.image fun P => f '' P) d6 =
     (fun s : Finset V => s.map ⟨f, hf⟩) '' gP F d6 := by
 apply Ee F d6 d6 f hf
 intro P hP
 obtain ⟨s, hs, rfl⟩ := hF P hP
 apply BK f hf _ (kB s)
 have hne : (jT (convexHull ℝ (s : Set V))).Nonempty := by
   apply Finset.coe_nonempty.mp
   apply (convexHull_nonempty_iff (𝕜 := ℝ)).mp
   rw [← uO]
   exact convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr hs)
 have := Finset.coe_nonempty.mpr hne
 rwa [j8 (kB s)] at this
end LinearCutNaturality
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [NormedAddCommGroup W] [NormedSpace ℝ W]
lemma r8 (A : Finset (Set V))
   (hvertices : ∀ P ∈ A, ∃ s : Finset V, P = convexHull ℝ (s : Set V)) :
   ∀ P ∈ fO A, ∃ s : Finset V, s.Nonempty ∧ P = convexHull ℝ (s : Set V) := by
 intro Q hQ
 obtain ⟨P, hP, hne, hface⟩ := (vT A hvertices Q).mp hQ
 obtain ⟨t, rfl⟩ := hvertices P hP
 obtain ⟨s, _, rfl⟩ := hface.eq_convexHull_subset
 exact ⟨s, Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp hne), rfl⟩
variable [FiniteDimensional ℝ V] {J : Type*} [Fintype J]
theorem oF (A : Finset (Set V))
   (hdata : ∀ P ∈ A, Nonempty (je P))
   (hinter : ∀ P ∈ A, ∀ Q ∈ A, eO (P ∩ Q) P)
   (f : V →ₗ[ℝ] W) (hf : Function.Injective f)
   (a : J → W →ₗ[ℝ] ℝ) (b : J → ℝ) :
   ∃ B : f8 (A.image fun P => f '' P),
     B.complex.faces = gP
       (fO (e9 (A.image fun P => f '' P) a b)) d6 ∧
     ∀ P ∈ A, ∀ s : J → Bool,
       jK B.complex (gI (f '' P) a b s) := by
 let a' : J → V →ₗ[ℝ] ℝ := fun j => (a j).comp f
 obtain ⟨B, hB, htr⟩ := r9 A hdata hinter a' b
 have hv : ∀ P ∈ e9 A a' b, ∃ s : Finset V, P = convexHull ℝ (s : Set V) := by
   intro P hP
   obtain ⟨Q, hQ, s, rfl, hne⟩ := (eD A a' b P).mp hP
   obtain ⟨q⟩ := hdata Q hQ
   exact (oI q a' b s hne).2
 refine ⟨B.affineImage f.toAffineMap hf, ?_, ?_⟩
 · change (fun s : Finset V => s.map ⟨f, hf⟩) '' B.complex.faces = _
   rw [hB, qP]
   change (fun s : Finset V => s.map ⟨f.toAffineMap, hf⟩) ''
     gP (fO (e9 A a' b)) d6 =
     gP (fO ((e9 A a' b).image
       fun P => f.toAffineMap '' P)) d6
   rw [m4 f.toAffineMap hf _ hv]
   exact (lT _ f.toAffineMap hf
     (r8 _ hv)).symm
 · intro P hP s
   have hh := (htr P hP s).affine_image f.toAffineMap hf
   change jK (B.affineImage f.toAffineMap hf).complex (f '' gI P a' b s) at hh
   rwa [oO] at hh
end aE.Sparse.Cuts
end OAI
end
section
namespace OAI
namespace aE.Sparse.Cuts
open Set Finset
open scoped Classical
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
section ArbitraryAmbientComplex
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem vQ (K : Geometry.SimplicialComplex ℝ V)
   (hK : K.faces.Finite) :
   ∃ U : Submodule ℝ V, FiniteDimensional ℝ U ∧
     ∀ s ∈ K.faces, (s : Set V) ⊆ Set.range U.subtype := by
 let S : Finset V := hK.toFinset.biUnion id
 let U : Submodule ℝ V := Submodule.span ℝ (S : Set V)
 refine ⟨U, FiniteDimensional.span_of_finite ℝ S.finite_toSet, ?_⟩
 intro s hs x hx
 have hxS : x ∈ S := Finset.mem_biUnion.mpr ⟨s, by simpa using hs, hx⟩
 exact ⟨⟨x, Submodule.subset_span hxS⟩, rfl⟩
end ArbitraryAmbientComplex
section FiniteComplexPatches
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [NormedAddCommGroup W] [NormedSpace ℝ W]
noncomputable def dQ (K : Geometry.SimplicialComplex ℝ V) (hK : K.faces.Finite) :
   Finset (Set V) := hK.toFinset.image fun (s : Finset V) => convexHull ℝ (s : Set V)
lemma gJ (K : Geometry.SimplicialComplex ℝ V) (hK : K.faces.Finite)
   (P : Set V) : P ∈ dQ K hK ↔
     ∃ s ∈ K.faces, P = convexHull ℝ (s : Set V) := by
 simp only [dQ, Finset.mem_image, Set.Finite.mem_toFinset, eq_comm]
lemma BG (K : Geometry.SimplicialComplex ℝ V)
   (hK : K.faces.Finite) (f : V →ᵃ[ℝ] W) (hf : Function.Injective f) :
   dQ (nU K f hf) (Da K f hf hK) =
     (dQ K hK).image (fun P => f '' P) := by
 apply Finset.ext
 intro P
 rw [gJ, Finset.mem_image]
 constructor
 · rintro ⟨s, ⟨t, ht, rfl⟩, rfl⟩
   refine ⟨convexHull ℝ (t : Set V), (gJ K hK _).mpr ⟨t, ht, rfl⟩, ?_⟩
   rw [Finset.coe_map]
   exact f.image_convexHull (t : Set V)
 · rintro ⟨Q, hQ, rfl⟩
   obtain ⟨t, ht, rfl⟩ := (gJ K hK Q).mp hQ
   refine ⟨t.map ⟨f,hf⟩, ⟨t, ht, rfl⟩, ?_⟩
   rw [Finset.coe_map]
   exact f.image_convexHull (t : Set V)
lemma KQ (K : Geometry.SimplicialComplex ℝ V) (hK : K.faces.Finite) :
   sw (dQ K hK) = K.space := by
 ext x
 constructor
 · rintro ⟨P, hP, hx⟩
   obtain ⟨s, hs, rfl⟩ := (gJ K hK P).mp hP
   exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, hs, hx⟩
 · intro hx
   obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
   exact ⟨_, (gJ K hK _).mpr ⟨s, hs, rfl⟩, hx⟩
theorem uZ (K : Geometry.SimplicialComplex ℝ V)
   (hK : K.faces.Finite) {J : Type*} [Fintype J]
   (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ) :
   ∃ B : f8 (dQ K hK),
     B.complex.faces = gP
       (fO (e9 (dQ K hK) a b)) d6 ∧
     ∀ s ∈ K.faces, ∀ e : J → Bool,
       jK B.complex (gI (convexHull ℝ (s : Set V)) a b e) := by
 obtain ⟨U, hdim, hU⟩ := vQ K hK
 let : FiniteDimensional ℝ U := hdim
 let f := U.subtype
 have hf : Function.Injective f := U.subtype_injective
 let L := oH K f.toAffineMap hf
 have hL : L.faces.Finite := zj K f.toAffineMap hf hK
 have hLK : nU L f.toAffineMap hf = K :=
   yF K f.toAffineMap hf hU
 have hA : (dQ L hL).image (fun P => f '' P) = dQ K hK := by
   have hh := BG L hL f.toAffineMap hf
   change (dQ L hL).image (fun P => f.toAffineMap '' P) = _
   simpa only [hLK] using hh.symm
 have hdata : ∀ P ∈ dQ L hL, Nonempty (je P) := by
   intro P hP
   obtain ⟨t, ht, rfl⟩ := (gJ L hL P).mp hP
   exact J4 t (L.nonempty_of_mem_faces ht) (L.indep ht)
 have hinter : ∀ P ∈ dQ L hL, ∀ Q ∈ dQ L hL,
     eO (P ∩ Q) P := by
   intro P hP Q hQ
   obtain ⟨s, hs, rfl⟩ := (gJ L hL P).mp hP
   obtain ⟨t, ht, rfl⟩ := (gJ L hL Q).mp hQ
   rw [L.convexHull_inter_convexHull hs ht, ← Finset.coe_inter]
   exact E5 s (s ∩ t) (L.indep hs) Finset.inter_subset_left
 obtain ⟨B, hB, htr⟩ := oF
   (dQ L hL) hdata hinter f hf a b
 have htr' : ∀ P ∈ (dQ L hL).image (fun P => f '' P), ∀ e : J → Bool,
     jK B.complex (gI P a b e) := by
   intro P hP e
   obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
   exact htr Q hQ e
 have hres : ∃ C : f8 ((dQ L hL).image (fun P => f '' P)),
     C.complex.faces = gP
       (fO (e9 ((dQ L hL).image (fun P => f '' P)) a b)) d6 ∧
     ∀ P ∈ (dQ L hL).image (fun P => f '' P), ∀ e : J → Bool,
       jK C.complex (gI P a b e) := ⟨B, hB, htr'⟩
 rw [hA] at hres
 obtain ⟨C, hC, hCt⟩ := hres
 exact ⟨C, hC, fun s hs e => hCt _ ((gJ K hK _).mpr ⟨s, hs, rfl⟩) e⟩
end FiniteComplexPatches
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
def Gt (K : Geometry.SimplicialComplex ℝ V)
   (A : Finset (Finset V)) (hA : ∀ s ∈ A, s ∈ K.faces) : Geometry.SimplicialComplex ℝ V where
 faces := {s | s.Nonempty ∧ ∃ t ∈ A, s ⊆ t}
 indep := by
   rintro s ⟨hs, t, ht, hst⟩
   exact K.indep (K.down_closed (hA t ht) hst hs)
 isRelLowerSet_faces := by
   rintro s ⟨hs, t, ht, hst⟩
   exact ⟨hs, fun u hus hu => ⟨hu, t, ht, hus.trans hst⟩⟩
 inter_subset_convexHull := by
   rintro s t ⟨hs, u, hu, hsu⟩ ⟨ht, v, hv, htv⟩
   exact K.inter_subset_convexHull (K.down_closed (hA u hu) hsu hs)
     (K.down_closed (hA v hv) htv ht)
lemma Bm (K : Geometry.SimplicialComplex ℝ V)
   (A : Finset (Finset V)) (hA : ∀ s ∈ A, s ∈ K.faces) :
   (Gt K A hA).faces.Finite := by
 classical
 apply (A.biUnion Finset.powerset).finite_toSet.subset
 rintro s ⟨_, t, ht, hst⟩
 exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_powerset.mpr hst⟩
lemma OP (K : Geometry.SimplicialComplex ℝ V)
   (A : Finset (Finset V)) (hA : ∀ s ∈ A, s ∈ K.faces) {s : Finset V} (hs : s ∈ A) :
   s ∈ (Gt K A hA).faces :=
 ⟨K.nonempty_of_mem_faces (hA s hs), s, hs, Finset.Subset.refl s⟩
end aE.Sparse.Cuts
end OAI
end
section
namespace OAI
namespace aE.Sparse.Cuts
open Set Finset
open scoped Classical
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
section LocallyFiniteCuts
variable {V J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma vP (K : Geometry.SimplicialComplex ℝ V)
   (hK : K.faces.Finite) (hc : Convex ℝ K.space) :
   ∃ s : Finset V, K.space = convexHull ℝ (s : Set V) := by
 classical
 let s : Finset V := hK.toFinset.biUnion id
 refine ⟨s, Set.Subset.antisymm ?_ ?_⟩
 · intro x hx
   obtain ⟨t, ht, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
   apply convexHull_mono (t := (s : Set V)) ?_ hx
   intro y hy
   exact Finset.mem_biUnion.mpr ⟨t, by simpa using ht, hy⟩
 · apply convexHull_min ?_ hc
   intro x hx
   obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.mp hx
   exact K.subset_space (by simpa using ht) hx
lemma Gb (K : Geometry.SimplicialComplex ℝ V) (hK : K.faces.Finite)
   (P : Set V) (hc : Convex ℝ P) (hP : P ⊆ K.space) (htr : jK K P) :
   ∃ s : Finset V, P = convexHull ℝ (s : Set V) := by
 have he : (cQ K P).space = P := by
   rw [l8 K P htr]
   exact Set.inter_eq_right.mpr hP
 obtain ⟨s, hs⟩ := vP (cQ K P)
   (k5 K P hK) (he.symm ▸ hc)
 exact ⟨s, he.symm.trans hs⟩
lemma tq (K : Geometry.SimplicialComplex ℝ V)
   (hK : K.faces.Finite) {I : Type*} [Fintype I]
   (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) :
   ∀ P ∈ e9 (dQ K hK) a b,
     ∃ s : Finset V, P = convexHull ℝ (s : Set V) := by
 obtain ⟨B, _, htr⟩ := uZ K hK a b
 intro P hP
 obtain ⟨Q, hQ, e, rfl, _⟩ := (eD _ _ _ _).mp hP
 obtain ⟨t, ht, rfl⟩ := (gJ K hK Q).mp hQ
 apply Gb B.complex B.finite _
   ((convex_convexHull ℝ _).inter (QH _ _)) ?_ (htr t ht e)
 rw [B.space, KQ]
 exact Set.inter_subset_left.trans (K.convexHull_subset_space ht)
lemma OJ {I : Type*} [Fintype I] {A B : Finset (Set V)}
   (hAB : A ⊆ B) (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) :
   e9 A a b ⊆ e9 B a b := by
 intro P hP
 obtain ⟨Q, hQ, e, he, hn⟩ := (eD _ _ _ _).mp hP
 exact (eD _ _ _ _).mpr ⟨Q, hAB hQ, e, he, hn⟩
structure g8 (K : Geometry.SimplicialComplex ℝ V) (J : Type*) where
 form : J → V →ₗ[ℝ] ℝ
 level : J → ℝ
 positive : ∀ j, 0 < level j
 relevant : Finset V → Finset J
 vanish : ∀ s ∈ K.faces, ∀ j, j ∉ relevant s →
   ∀ x ∈ convexHull ℝ (s : Set V), form j x = 0
abbrev Rb (K : Geometry.SimplicialComplex ℝ V) :=
 {A : Finset (Finset V) // ∀ s ∈ A, s ∈ K.faces}
namespace g8
variable {K : Geometry.SimplicialComplex ℝ V} (d : g8 K J)
end g8
end LocallyFiniteCuts
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 {I J : Type*} [Fintype I] [Fintype J]
omit [Fintype I] [Fintype J] in
lemma Fw (P : Set V) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
   (e : I ≃ J) (s : J → Bool) :
   gI P (a ∘ e) (b ∘ e) (s ∘ e) = gI P a b s := by
 ext x
 have h (i : I) :
     iJ (a ∘ e) (s ∘ e) i x ≤ jC (b ∘ e) (s ∘ e) i ↔
     iJ a s (e i) x ≤ jC b s (e i) := Iff.rfl
 change (x ∈ P ∧ ∀ i, iJ (a ∘ e) (s ∘ e) i x ≤
   jC (b ∘ e) (s ∘ e) i) ↔
   (x ∈ P ∧ ∀ j, iJ a s j x ≤ jC b s j)
 simp only [h]
 constructor
 · rintro ⟨hx, hle⟩
   exact ⟨hx, fun j => by simpa using hle (e.symm j)⟩
 · rintro ⟨hx, hle⟩
   exact ⟨hx, fun i => hle (e i)⟩
lemma L6 (A : Finset (Set V)) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
   (e : I ≃ J) : e9 A (a ∘ e) (b ∘ e) = e9 A a b := by
 classical
 apply Finset.ext
 intro Q
 rw [eD, eD]
 constructor
 · rintro ⟨P, hP, s, rfl, hn⟩
   let t : J → Bool := s ∘ e.symm
   have he : t ∘ e = s := by funext i; simp [t]
   rw [← he, Fw] at hn ⊢
   exact ⟨P, hP, t, rfl, hn⟩
 · rintro ⟨P, hP, s, rfl, hn⟩
   refine ⟨P, hP, s ∘ e, ?_, hn⟩
   exact (Fw P a b e s).symm
end aE.Sparse.Cuts
end OAI
end
section
namespace OAI
noncomputable section
namespace aE
namespace Sparse
open Set
open scoped Topology
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
end Sparse
namespace Sparse.Cuts
section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : Type*}
end
section
open Set Finset
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
def kF (K : Geometry.SimplicialComplex ℝ E) (P : Set E) :
   Geometry.SimplicialComplex ℝ E where
 faces := {s | s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ P}
 isRelLowerSet_faces := by
   intro s hs
   refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
   intro t hts ht
   exact ⟨K.down_closed hs.1 hts ht, (convexHull_mono hts).trans hs.2⟩
 indep hs := K.indep hs.1
 inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1
def tM (K : Geometry.SimplicialComplex ℝ E) (P : Set E) : Prop :=
 ∀ x ∈ P, ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set E) ∧
   convexHull ℝ (s : Set E) ⊆ P
lemma O4 (K : Geometry.SimplicialComplex ℝ E) : tM K K.space := by
 intro x hx
 obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
 exact ⟨s, hs, hxs, K.convexHull_subset_space hs⟩
end
section
open Set
end
section
open Set Finset
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
end
section
open Set Finset
section
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [NormedAddCommGroup W] [NormedSpace ℝ W]
lemma u7 (K : Geometry.SimplicialComplex ℝ V)
   (s : Finset V) (hs : s ∈ K.faces) {I : Type*} [Fintype I]
   (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) :
   ∀ P ∈ e9 {convexHull ℝ (s : Set V)} a b,
     ∃ t : Finset V, P = convexHull ℝ (t : Set V) := by
 classical
 let p : Rb K := ⟨{s},by simpa using hs⟩
 let L := Gt K p.val p.property
 have hsub : {convexHull ℝ (s : Set V)} ⊆
     dQ L (Bm K p.val p.property) := by
   intro P hP
   have hP' := Finset.mem_singleton.mp hP
   subst P
   exact (gJ _ _ _).mpr
     ⟨s,OP K p.val p.property (Finset.mem_singleton_self _),rfl⟩
 intro P hP
 exact tq L (Bm K p.val p.property) a b P
   (OJ hsub a b hP)
lemma Dz (K : Geometry.SimplicialComplex ℝ V)
   (s : Finset V) (hs : s ∈ K.faces) (f : V →ₗ[ℝ] W) (hf : Function.Injective f)
   {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J)
   (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
   (a' : J → W →ₗ[ℝ] ℝ) (b' : J → ℝ)
   (ha : ∀ i, (a' (e i)).comp f = a i) (hb : ∀ i, b' (e i) = b i) :
   gP (fO (e9 {convexHull ℝ ((s.map ⟨f,hf⟩) : Set W)} a' b'))
     d6 =
     (fun t : Finset V => t.map ⟨f,hf⟩) ''
       gP (fO (e9 {convexHull ℝ (s : Set V)} a b)) d6 := by
 have hp : e9 {convexHull ℝ ((s.map ⟨f,hf⟩) : Set W)} a' b' =
     (e9 {convexHull ℝ (s : Set V)} a b).image (fun P => f '' P) := by
   rw [← L6 _ a' b' e]
   have hcoe : convexHull ℝ ((s.map ⟨f,hf⟩) : Set W) = f '' convexHull ℝ (s : Set V) := by
     rw [Finset.coe_map]
     exact (f.toAffineMap.image_convexHull _).symm
   rw [hcoe,← Finset.image_singleton,qP]
   congr 1
   · congr 1
     · exact funext ha
     · exact funext hb
 rw [hp]
 have hfinite := u7 K s hs a b
 have hfaces := m4 f.toAffineMap hf _ hfinite
 change fO ((e9 {convexHull ℝ (s : Set V)} a b).image
   (fun P => f '' P)) = (fO (e9 {convexHull ℝ (s : Set V)} a b)).image
   (fun P => f '' P) at hfaces
 rw [hfaces]
 exact lT _ f.toAffineMap hf
   (r8 _ hfinite)
namespace g8
variable {K : Geometry.SimplicialComplex ℝ V} {K' : Geometry.SimplicialComplex ℝ W}
 {I J : Type*} (d : g8 K I) (d' : g8 K' J)
lemma ND (f : V →ₗ[ℝ] W) (hf : Function.Injective f)
   (hk : ∀ s ∈ K.faces, s.map ⟨f,hf⟩ ∈ K'.faces)
   (e : ∀ s, s ∈ K.faces → d.relevant s ≃ d'.relevant (s.map ⟨f,hf⟩))
   (ha : ∀ s hs i, (d'.form (e s hs i)).comp f = d.form i)
   (hb : ∀ s hs i, d'.level (e s hs i) = d.level i)
   {u : Finset V} (hu : u ∈ d.globalComplex.faces) :
   u.map ⟨f,hf⟩ ∈ d'.globalComplex.faces := by
 obtain ⟨s,hs,hus⟩ := d.globalComplex_carrier hu
 have hlocal : u ∈ (cQ d.globalComplex (convexHull ℝ (s : Set V))).faces :=
   ⟨hu,Subset.trans (subset_convexHull ℝ _) hus⟩
 rw [d.globalComplex_restrict_faces s hs] at hlocal
 have hlocal' := Set.mem_image_of_mem (fun t : Finset V => t.map ⟨f,hf⟩) hlocal
 rw [← Dz K s hs f hf (e s hs)
   (fun i : d.relevant s => d.form i) (fun i : d.relevant s => d.level i)
   (fun j : d'.relevant (s.map ⟨f,hf⟩) => d'.form j)
   (fun j : d'.relevant (s.map ⟨f,hf⟩) => d'.level j) (ha s hs) (hb s hs),
   ← d'.globalComplex_restrict_faces _ (hk s hs)] at hlocal'
 exact hlocal'.1
end g8
end
open Set Finset
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace g8
variable {J : Type*} {K : Geometry.SimplicialComplex ℝ V} (d : g8 K J)
end g8
end
open Set Finset
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
open scoped Classical
namespace g8
variable {J : Type*} {K : Geometry.SimplicialComplex ℝ V} (d : g8 K J)
end g8
structure eW (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (J : Type*) where
 form : J → V →ₗ[ℝ] ℝ
 level : J → ℝ
 positive : ∀ j, 0 < level j
 relevant : Finset V → Finset J
 vanish : ∀ s j, j ∉ relevant s →
   ∀ x ∈ convexHull ℝ (s : Set V), form j x = 0
namespace eW
variable {J : Type*} (d : eW V J)
end eW
end Sparse.Cuts
end aE
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE.Sparse.Cuts
open Set Finset
section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
structure Subdivision (K : Geometry.SimplicialComplex ℝ V) where
 complex : Geometry.SimplicialComplex ℝ V
 qu : complex.space = K.space
 carrier : ∀ s ∈ complex.faces, ∃ t ∈ K.faces,
   convexHull ℝ (s : Set V) ⊆ convexHull ℝ (t : Set V)
 respects : ∀ s ∈ K.faces, jK complex (convexHull ℝ (s : Set V))
 finite : ∀ s ∈ K.faces,
   (cQ complex (convexHull ℝ (s : Set V))).faces.Finite
lemma DQ (K : Geometry.SimplicialComplex ℝ V)
   {t : Finset V} (ht : t ∈ K.faces) : jK K (convexHull ℝ (t : Set V)) := by
 intro s hs
 have hv : (s : Set V) ∩ convexHull ℝ (t : Set V) = (s : Set V) ∩ t := by
   ext x
   constructor
   · rintro ⟨hx,hxt⟩
     have hxv : x ∈ K.vertices := K.down_closed hs (Finset.singleton_subset_iff.mpr hx)
       (Finset.singleton_nonempty _)
     exact ⟨hx,(K.vertex_mem_convexHull_iff hxv ht).mp hxt⟩
   · rintro ⟨hx,hxt⟩
     exact ⟨hx,subset_convexHull ℝ _ hxt⟩
 rw [hv,K.convexHull_inter_convexHull hs ht]
lemma EY (K : Geometry.SimplicialComplex ℝ V)
   {t : Finset V} (ht : t ∈ K.faces) :
   (cQ K (convexHull ℝ (t : Set V))).faces.Finite := by
 classical
 apply (t.powerset.finite_toSet).subset
 intro s hs
 apply Finset.mem_powerset.mpr
 apply (K.face_subset_face_iff hs.1 ht).mp
 exact convexHull_min hs.2 (convex_convexHull ℝ _)
namespace Subdivision
variable {K : Geometry.SimplicialComplex ℝ V}
def original (K : Geometry.SimplicialComplex ℝ V) : Subdivision K where
 complex := K
 qu := rfl
 carrier := fun s hs => ⟨s,hs,subset_rfl⟩
 respects := fun _ hs => DQ K hs
 finite := fun _ hs => EY K hs
end Subdivision
namespace eW
variable {J : Type*} (d : eW V J)
end eW
structure dV (X : Type*) [TopologicalSpace X]
   (K : Geometry.SimplicialComplex ℝ V) where
 val : X → Subdivision K
 qM : ∀ s ∈ K.faces, IsLocallyConstant
   (fun x => (cQ (val x).complex (convexHull ℝ (s : Set V))).faces)
namespace eW
variable {J X : Type*} [TopologicalSpace X] (d : eW V J)
end eW
end
section
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [TopologicalSpace X] [CompactSpace X]
variable {K : Geometry.SimplicialComplex ℝ V}
namespace dV
end dV
end
section
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [TopologicalSpace X]
variable {K : Geometry.SimplicialComplex ℝ V}
def Pw (L K : Geometry.SimplicialComplex ℝ V) : Prop :=
 ∃ S : Subdivision K, S.complex = L
structure i7 (T : dV X K) where
 val : X → Set V
 marked : ∀ x, tM (T.val x).complex (val x)
 qM : ∀ s ∈ K.faces, IsLocallyConstant (fun x =>
   (cQ (kF (T.val x).complex (val x))
     (convexHull ℝ (s : Set V))).faces)
def Ci (ρ : V → V → ℝ) (P : Set V) (R : ℝ) : Prop :=
 ∀ C : Set V, IsPreconnected C → C ⊆ P →
   ∀ p ∈ C, ∀ q ∈ C, ρ p q ≤ R
def BL (T S : Geometry.SimplicialComplex ℝ V) (P Z : Set V) : Prop :=
 ∀ F ∈ T.faces, convexHull ℝ (F : Set V) ⊆ P →
   ∀ E ∈ S.faces, convexHull ℝ (E : Set V) ⊆ convexHull ℝ (F : Set V) ∩ Z →
     E.card < F.card
structure k3 (ρ : V → V → ℝ) (R : ℝ)
   (T : dV X K) (P : i7 T) where
 next : dV X K
 finer : ∀ x, Pw (next.val x).complex (T.val x).complex
 Rw : ∀ x, tM (next.val x).complex (P.val x)
 zero : i7 next
 subset : ∀ x, zero.val x ⊆ P.val x
 K4 : ∀ x, BL (T.val x).complex (next.val x).complex (P.val x) (zero.val x)
 diameter : ∀ x, Ci ρ (P.val x \ zero.val x) (2*R)
end
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace Subdivision
variable {K : Geometry.SimplicialComplex ℝ V} (S : Subdivision K)
end Subdivision
end aE.Sparse.Cuts
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE.Sparse.Cuts
section
open Set Finset
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
structure f7 (K : Geometry.SimplicialComplex ℝ V) (n : ℕ) where
 T : ℕ → Geometry.SimplicialComplex ℝ V
 Z : ℕ → Set V
 top : T n = K
 zX : Z n = K.space
 marked : ∀ i, i ≤ n → tM (T i) (Z i)
 finer : ∀ i, i < n → Pw (T i) (T (i+1))
 nested : ∀ i, i < n → Z i ⊆ Z (i+1)
 drop : ∀ i, i < n → BL (T (i+1)) (T i) (Z (i+1)) (Z i)
namespace f7
variable {K : Geometry.SimplicialComplex ℝ V} {n : ℕ} (Q : f7 K n)
end f7
end
section
open Set Finset
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K S T : Geometry.SimplicialComplex ℝ V}
end
section
open Set Finset
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Geometry.SimplicialComplex ℝ V}
namespace eW
variable {J : Type*} (d : eW V J)
end eW
end
open Set Finset
open scoped Classical Topology
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [TopologicalSpace X] {K : Geometry.SimplicialComplex ℝ V}
namespace i7
end i7
end aE.Sparse.Cuts
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE.Sparse.Cuts
section
open Set Finset
open scoped Classical Topology
variable {V X I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [TopologicalSpace X] {K : Geometry.SimplicialComplex ℝ V}
def oD (A : I → Set V) (B : I → Set X) (x : X) : Set V :=
 ⋃ i, if x ∈ B i then A i else ∅
def mD (P Z : Set V) (U S : I → Set V) (B : I → Set X) (x : X) : Set V :=
 (Z \ oD U B x) ∪ (P ∩ oD S B x)
namespace i7
end i7
end
open Set Finset
open scoped Topology
variable {V X I J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [TopologicalSpace X]
variable {K : Geometry.SimplicialComplex ℝ V}
namespace eW
variable (d : eW V J)
end eW
end aE.Sparse.Cuts
end
end OAI
end
section
namespace OAI
namespace aE.Sparse
open Finset
structure aD (Y : Type*) where
 coeff : Y →₀ ℝ
 nonneg : ∀ y, 0 ≤ coeff y
 total : coeff.sum (fun _ r => r) = 1
namespace aD
variable {Y : Type*}
theorem z5 {p q : aD Y} (h : p.coeff = q.coeff) : p = q := by
 cases p
 cases q
 cases h
 rfl
noncomputable def expectation (p : aD Y) (f : Y → ℝ) : ℝ :=
 p.coeff.sum fun y r => r * f y
lemma rD (p : aD Y) (c : ℝ) :
   p.expectation (fun _ => c) = c := by
 classical
 unfold expectation Finsupp.sum at *
 rw [← Finset.sum_mul, show (∑ y ∈ p.coeff.support, p.coeff y) = 1 from p.total, one_mul]
lemma OD (p : aD Y) (f g : Y → ℝ) :
   p.expectation (fun y => f y - g y) = p.expectation f - p.expectation g := by
 classical
 simp [expectation, Finsupp.sum, mul_sub, Finset.sum_sub_distrib]
lemma Fv (p : aD Y) (f : Y → ℝ) :
   p.expectation (-f) = - p.expectation f := by
 classical
 simp [expectation, Finsupp.sum]
noncomputable def gap (p q : aD Y) (f : Y → ℝ) : ℝ :=
 p.expectation f - q.expectation f
lemma PW (p q : aD Y) (c : ℝ) : p.gap q (fun _ => c) = 0 := by
 simp [gap, rD]
lemma Qb (p q : aD Y) (f : Y → ℝ) (c : ℝ) :
   p.gap q (fun y => f y - c) = p.gap q f := by
 simp only [gap, OD, rD]
 ring
lemma Rm (p q : aD Y) (f : Y → ℝ) :
   p.gap q (-f) = -p.gap q f := by
 simp only [gap, Fv]
 ring
lemma Qd (p q r : aD Y) (f : Y → ℝ) :
   p.gap r f = p.gap q f + q.gap r f := by
 simp only [gap]
 ring
lemma QZ [PseudoMetricSpace Y] (p q : aD Y)
   (f : Y → ℝ) (hf : LipschitzWith 1 f) (o : Y) :
   |p.gap q f| ≤ p.expectation (fun y => dist y o) +
     q.expectation (fun y => dist y o) := by
 rw [← Qb p q f (f o)]
 unfold gap
 calc
   |p.expectation (fun y => f y - f o) - q.expectation (fun y => f y - f o)|
     ≤ |p.expectation (fun y => f y - f o)| +
       |q.expectation (fun y => f y - f o)| := abs_sub _ _
   _ ≤ p.expectation (fun y => dist y o) + q.expectation (fun y => dist y o) := by
     apply add_le_add
     · apply (p.abs_expectation_le _).trans
       apply p.expectation_mono
       intro y
       simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hf.dist_le_mul y o
     · apply (q.abs_expectation_le _).trans
       apply q.expectation_mono
       intro y
       simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hf.dist_le_mul y o
lemma Db [PseudoMetricSpace Y] (p q : aD Y) :
   {r : ℝ | ∃ f : Y → ℝ, LipschitzWith 1 f ∧ p.gap q f = r}.Nonempty := by
 refine ⟨0, fun _ => 0, (LipschitzWith.const 0).weaken (by norm_num), ?_⟩
 exact PW p q 0
lemma C7 [PseudoMetricSpace Y] (p q : aD Y) :
   BddAbove {r : ℝ | ∃ f : Y → ℝ, LipschitzWith 1 f ∧ p.gap q f = r} := by
 classical
 obtain ⟨o, _⟩ := p.coeff_support_nonempty
 refine ⟨p.expectation (fun y => dist y o) + q.expectation (fun y => dist y o), ?_⟩
 rintro r ⟨f, hf, rfl⟩
 exact (le_abs_self _).trans (QZ p q f hf o)
lemma jv [PseudoMetricSpace Y] (p q : aD Y)
   (f : Y → ℝ) (hf : LipschitzWith 1 f) : p.gap q f ≤ p.transport q :=
 le_csSup (C7 p q) ⟨f, hf, rfl⟩
lemma vX [PseudoMetricSpace Y] (p q : aD Y)
   (f : Y → ℝ) (hf : LipschitzWith 1 f) : |p.gap q f| ≤ p.transport q := by
 apply abs_le.mpr
 constructor
 · have h := jv p q (-f) hf.neg
   rw [Rm] at h
   linarith
 · exact jv p q f hf
lemma Oo [PseudoMetricSpace Y] (p q : aD Y) :
   0 ≤ p.transport q := by
 simpa [PW] using jv p q (fun _ => 0) ((LipschitzWith.const 0).weaken (by norm_num))
lemma qB [PseudoMetricSpace Y] (p q : aD Y) (b : ℝ)
   (h : ∀ f : Y → ℝ, LipschitzWith 1 f → p.gap q f ≤ b) : p.transport q ≤ b := by
 apply csSup_le (Db p q)
 rintro r ⟨f, hf, rfl⟩
 exact h f hf
lemma yQ [PseudoMetricSpace Y] (p : aD Y) : p.transport p = 0 := by
 apply le_antisymm _ (Oo p p)
 apply qB
 intro f _
 simp [gap]
lemma Md [PseudoMetricSpace Y] (p q r : aD Y) :
   p.transport r ≤ p.transport q + q.transport r := by
 apply qB
 intro f hf
 rw [Qd p q r f]
 exact add_le_add (jv p q f hf) (jv q r f hf)
lemma Pv [PseudoMetricSpace Y] (p q : aD Y) :
   p.transport q = q.transport p := by
 suffices ∀ p q : aD Y, p.transport q ≤ q.transport p from
   le_antisymm (this p q) (this q p)
 intro p q
 apply qB
 intro f hf
 have h := jv q p (-f) hf.neg
 simp only [gap, Fv] at *
 linarith
lemma zK [DecidableEq Y] (p : aD Y) (v : Y) :
   p.expectation (fun y => if y = v then (1 : ℝ) else 0) = p.coeff v := by
 classical
 simp only [expectation, Finsupp.sum, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
 split_ifs with h
 · rfl
 · exact (Finsupp.notMem_support_iff.mp h).symm
lemma M8 [MetricSpace Y] (p q : aD Y)
   (hdiscrete : ∀ y z : Y, y ≠ z → 1 ≤ dist y z) (v : Y) :
   |p.coeff v - q.coeff v| ≤ p.transport q := by
 classical
 let f : Y → ℝ := fun y => if y = v then 1 else 0
 have hf : LipschitzWith 1 f := by
   apply LipschitzWith.of_dist_le_mul
   intro y z
   simp only [NNReal.coe_one, one_mul]
   by_cases hy : y = v <;> by_cases hz : z = v
   · simp [f, hy, hz]
   · simpa [f, hy, hz] using hdiscrete y z (fun h => hz (h ▸ hy))
   · simpa [f, hy, hz] using hdiscrete y z (fun h => hy (h.symm ▸ hz))
   · simp [f, hy, hz]
 simpa only [gap, f, zK] using vX p q f hf
lemma IQ [MetricSpace Y] (p q : aD Y)
   (hdiscrete : ∀ y z : Y, y ≠ z → 1 ≤ dist y z) : p.transport q = 0 ↔ p = q := by
 constructor
 · intro h
   apply z5
   ext v
   have hv := M8 p q hdiscrete v
   rw [h] at hv
   exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hv (abs_nonneg _)))
 · rintro rfl
   exact yQ _
lemma wN (p : aD Y) (f : Y → ℝ)
   (hf : ∀ y ∈ p.coeff.support, f y = 0) : p.expectation f = 0 := by
 classical
 unfold expectation Finsupp.sum
 exact Finset.sum_eq_zero fun y hy => by
   change p.coeff y * f y = 0
   rw [hf y hy, mul_zero]
lemma wS (p : aD Y) (f : Y → ℝ) :
   ∃ y ∈ p.coeff.support, f y ≤ p.expectation f := by
 classical
 by_contra! h
 have hlt : p.expectation (fun _ => p.expectation f) < p.expectation f := by
   unfold expectation Finsupp.sum
   apply Finset.sum_lt_sum
   · intro y hy
     exact (mul_lt_mul_of_pos_left (h y hy)
       (lt_of_le_of_ne (p.nonneg y) (Ne.symm (Finsupp.mem_support_iff.mp hy)))).le
   · obtain ⟨y, hy⟩ := p.coeff_support_nonempty
     exact ⟨y, hy, mul_lt_mul_of_pos_left (h y hy)
       (lt_of_le_of_ne (p.nonneg y) (Ne.symm (Finsupp.mem_support_iff.mp hy)))⟩
 rw [rD] at hlt
 exact (lt_irrefl _ hlt)
lemma uY [MetricSpace Y] (c p : aD Y) :
   p.expectation (fun y => Metric.infDist y (c.coeff.support : Set Y)) ≤
     c.transport p := by
 have hc : c.expectation (fun y => Metric.infDist y (c.coeff.support : Set Y)) = 0 := by
   apply wN
   intro y hy
   exact Metric.infDist_zero_of_mem hy
 have hp : 0 ≤ p.expectation (fun y => Metric.infDist y (c.coeff.support : Set Y)) :=
   p.expectation_nonneg fun _ => Metric.infDist_nonneg
 have h := vX c p
   (fun y => Metric.infDist y (c.coeff.support : Set Y))
   (Metric.lipschitz_infDist_pt _)
 simpa only [gap, hc, zero_sub, abs_neg, abs_of_nonneg hp] using h
lemma Bl [MetricSpace Y] (c p : aD Y) :
   ∃ a ∈ c.coeff.support, ∃ v ∈ p.coeff.support, dist a v ≤ c.transport p := by
 obtain ⟨v, hv, hvl⟩ := wS p
   (fun y => Metric.infDist y (c.coeff.support : Set Y))
 obtain ⟨a, ha, hva⟩ := c.coeff.support.finite_toSet.isCompact.exists_infDist_eq_dist
   (by simpa using c.coeff_support_nonempty) v
 refine ⟨a, ha, v, hv, ?_⟩
 rw [dist_comm, ← hva]
 exact hvl.trans (uY c p)
noncomputable def rho [PseudoMetricSpace Y] (n : ℕ) (p q : aD Y) : ℝ :=
 p.transport q / Real.sqrt (n : ℝ)
lemma L7 [PseudoMetricSpace Y] (n : ℕ) (p q r : aD Y) :
   rho n p r ≤ rho n p q + rho n q r := by
 unfold rho
 rw [← add_div]
 exact div_le_div_of_nonneg_right (Md p q r) (Real.sqrt_nonneg _)
lemma Kh [PseudoMetricSpace Y] (n : ℕ) (p q : aD Y) :
   rho n p q = rho n q p := by rw [rho, rho, Pv p q]
lemma Mc [PseudoMetricSpace Y] {n : ℕ} (hn : 0 < n) (p q : aD Y) :
   Real.sqrt (n : ℝ) * rho n p q = p.transport q := by
 have hs : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast hn))
 unfold rho
 field_simp
lemma vZ [MetricSpace Y] {n : ℕ} (hn : 0 < n)
   (c p : aD Y) :
   ∃ a ∈ c.coeff.support, ∃ v ∈ p.coeff.support,
     dist a v ≤ Real.sqrt (n : ℝ) * rho n c p := by
 rw [Mc hn]
 exact Bl c p
end aD
end aE.Sparse
end OAI
end
section
namespace OAI
namespace aE.Sparse
open Set Filter
open scoped Topology
variable {E I : Type*} [AddCommGroup E] [Module ℝ E] [Fintype I]
def jY (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) : Set E :=
 {x | ∀ i, a i x ≤ b i}
noncomputable def gT (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) : Finset I :=
 Finset.univ.filter fun i => a i x = b i
lemma kd (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) (i : I) :
   i ∈ gT a b x ↔ a i x = b i := by
 classical
 simp [gT]
lemma oc
   (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) {x y : E}
   (hx : x ∈ jY a b)
   (hactive : gT a b x = gT a b y) :
   ∃ t : ℝ, 0 < t ∧ x + t • (x - y) ∈ jY a b := by
 have hi (i : I) : ∀ᶠ t : ℝ in 𝓝 0, a i (x + t • (x - y)) ≤ b i := by
   by_cases h : a i x = b i
   · have hyi : a i y = b i := by
       rw [← kd, ← hactive, kd]
       exact h
     filter_upwards [] with t
     simp only [map_add, map_smul, map_sub, smul_eq_mul, h, hyi, sub_self,
       mul_zero, add_zero, le_refl]
   · have hlt : a i x < b i := lt_of_le_of_ne (hx i) h
     have hc : Continuous (fun t : ℝ => a i x + t * (a i x - a i y)) := by fun_prop
     have he : ∀ᶠ t : ℝ in 𝓝 0, a i x + t * (a i x - a i y) < b i :=
       hc.continuousAt.eventually (gt_mem_nhds (by simpa using hlt))
     filter_upwards [he] with t ht
     simpa only [map_add, map_smul, map_sub, smul_eq_mul] using ht.le
 have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, a i (x + t • (x - y)) ≤ b i :=
   Filter.eventually_all.mpr hi
 obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hall
 refine ⟨δ / 2, by positivity, hball ?_⟩
 simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
 rw [abs_of_pos (by positivity : 0 < δ / 2)]
 linarith
lemma jG
   (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) :
   Set.InjOn (gT a b) ((jY a b).extremePoints ℝ) := by
 intro x hx y hy hactive
 obtain ⟨t, ht, hz⟩ := oc a b hx.1 hactive
 have hsum : t + 1 ≠ 0 := by positivity
 have hseg : x ∈ openSegment ℝ y (x + t • (x - y)) := by
   apply mem_openSegment_iff_div.mpr
   refine ⟨t, 1, ht, by norm_num, ?_⟩
   simp only [smul_add, smul_sub, smul_smul]
   rw [show 1 / (t + 1) * t = t / (t + 1) by ring]
   calc
     _ = (1 / (t + 1) + t / (t + 1)) • x := by module
     _ = x := by rw [← add_div, add_comm 1 t, div_self hsum, one_smul]
 exact (hx.2 hy.1 hz hseg).symm
lemma oR
   (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) :
   ((jY a b).extremePoints ℝ).Finite := by
 classical
 exact Set.Finite.of_injOn (t := Set.univ) (Set.mapsTo_univ _ _)
   (jG a b) Set.finite_univ
noncomputable def gN (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) : Finset E :=
 (oR a b).toFinset
@[simp] lemma n7
   (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) :
   x ∈ gN a b ↔ x ∈ (jY a b).extremePoints ℝ :=
 Set.Finite.mem_toFinset _
section Compact
variable [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
 [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
lemma DU {s : Set E} (hs : IsCompact s) (hne : s.Nonempty)
   (f : E →L[ℝ] ℝ) :
   ∃ x ∈ s.extremePoints ℝ, ∀ y ∈ s, f y ≤ f x := by
 obtain ⟨x, hx, hxmax⟩ := hs.exists_isMaxOn hne f.continuous.continuousOn
 have hex : IsExposed ℝ s {x ∈ s | ∀ y ∈ s, f y ≤ f x} := fun _ => ⟨f, rfl⟩
 obtain ⟨z, hz⟩ := (hex.isCompact hs).extremePoints_nonempty ⟨x, hx, hxmax⟩
 exact ⟨z, hex.isExtreme.extremePoints_subset_extremePoints hz, hz.1.2⟩
end Compact
section Potential
variable {V : Type*} [Fintype V] [MetricSpace V]
def jc : Set (V → ℝ) :=
 {l | (∑ v, l v) = 0 ∧ ∀ v w, |l v - l w| ≤ dist v w}
noncomputable def lN : (V × V) ⊕ Bool → (V → ℝ) →ₗ[ℝ] ℝ
 | .inl (v,w) => LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) v - LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) w
 | .inr false => ∑ v : V, LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) v
 | .inr true => -∑ v : V, LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) v
def mo : (V × V) ⊕ Bool → ℝ
 | .inl (v,w) => dist v w
 | .inr _ => 0
lemma qI :
   (jc : Set (V → ℝ)) = jY lN mo := by
 classical
 ext l
 constructor
 · rintro ⟨hzero, hdist⟩ (⟨v,w⟩ | b)
   · exact le_trans (le_abs_self _) (hdist v w)
   · cases b <;> simp [lN, mo, hzero]
 · intro h
   have hle : (∑ v, l v) ≤ 0 := by simpa [lN, mo] using h (.inr false)
   have hge : 0 ≤ ∑ v, l v := by simpa [lN, mo] using h (.inr true)
   refine ⟨le_antisymm hle hge, fun v w => abs_le.mpr ⟨?_, ?_⟩⟩
   · have h' : l w - l v ≤ dist v w := by
       simpa [lN, mo, dist_comm] using h (.inl (w,v))
     linarith
   · exact h (.inl (v,w))
lemma Jv : (0 : V → ℝ) ∈ jc := by
 simp [jc, dist_nonneg]
lemma IT : IsClosed (jc : Set (V → ℝ)) := by
 have heq : (jc : Set (V → ℝ)) =
     {l | (∑ v, l v) = 0} ∩ ⋂ v, ⋂ w, {l | |l v - l w| ≤ dist v w} := by
   ext l
   simp [jc]
 rw [heq]
 apply IsClosed.inter
 · exact isClosed_eq (by fun_prop) continuous_const
 · exact isClosed_iInter fun v => isClosed_iInter fun w =>
     isClosed_le (by fun_prop) continuous_const
noncomputable def qL : ℝ := ∑ v : V, ∑ w : V, dist v w
lemma rT (v w : V) : dist v w ≤ qL (V := V) := by
 classical
 apply (Finset.single_le_sum (f := fun w' : V => dist v w') (fun _ _ => dist_nonneg) (Finset.mem_univ w)).trans
 exact Finset.single_le_sum (f := fun v' : V => ∑ w' : V, dist v' w')
   (fun _ _ => Finset.sum_nonneg fun _ _ => dist_nonneg) (Finset.mem_univ v)
lemma oY [Nonempty V] {l : V → ℝ} (hl : l ∈ jc) (v : V) :
   |l v| ≤ qL (V := V) := by
 classical
 have hmin : ∃ w, l w ≤ 0 := by
   by_contra! h
   have hp : 0 < ∑ w, l w := Finset.sum_pos (fun w _ => h w) Finset.univ_nonempty
   rw [hl.1] at hp
   exact lt_irrefl 0 hp
 have hmax : ∃ w, 0 ≤ l w := by
   by_contra! h
   have hp : ∑ w, l w < 0 := Finset.sum_neg (fun w _ => h w) Finset.univ_nonempty
   rw [hl.1] at hp
   exact lt_irrefl 0 hp
 obtain ⟨w, hw⟩ := hmin
 obtain ⟨z, hz⟩ := hmax
 have hvw := (hl.2 v w).trans (rT v w)
 have hvz := (hl.2 v z).trans (rT v z)
 rw [abs_le] at hvw hvz ⊢
 constructor <;> linarith
lemma F6 [Nonempty V] : IsCompact (jc : Set (V → ℝ)) := by
 apply IsCompact.of_isClosed_subset (s := Set.Icc (fun _ : V => -qL (V := V))
   (fun _ : V => qL (V := V))) isCompact_Icc IT
 intro l hl
 constructor <;> intro v
 · exact (abs_le.mp (oY hl v)).1
 · exact (abs_le.mp (oY hl v)).2
noncomputable def cD : Finset (V → ℝ) :=
 gN lN mo
lemma tQ (l : V → ℝ) :
   l ∈ cD ↔ l ∈ (jc : Set (V → ℝ)).extremePoints ℝ := by
 rw [cD, n7, ← qI]
lemma mJ (l : V → ℝ) (hl : l ∈ cD) : l ∈ jc :=
 (tQ l).mp hl |>.1
lemma l7 [Nonempty V] (f : (V → ℝ) →L[ℝ] ℝ) :
   ∃ l ∈ cD, ∀ k ∈ jc, f k ≤ f l := by
 simpa only [tQ] using
   DU F6 ⟨0, Jv⟩ f
noncomputable def lD (l : V → ℝ) (v : V) : ℝ :=
 l v - (∑ w, l w) / Fintype.card V
lemma LI [Nonempty V] {l : V → ℝ} (hl : LipschitzWith 1 l) :
   lD l ∈ jc := by
 classical
 have hc : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
 constructor
 · simp only [lD, Finset.sum_sub_distrib, Finset.sum_const,
     Finset.card_univ, nsmul_eq_mul]
   field_simp
   ring
 · intro v w
   have h := hl.dist_le_mul v w
   simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
   convert h using 1
   unfold lD
   congr 1
   ring
noncomputable def m6 (k : V → ℝ) : (V → ℝ) →L[ℝ] ℝ :=
 ∑ v : V, (k v) • ContinuousLinearMap.proj v
omit [MetricSpace V] in
lemma rO (k l : V → ℝ) :
   m6 k l = ∑ v, k v * l v := by
 classical
 simp [m6]
omit [MetricSpace V] in
lemma Er (k l : V → ℝ) (hk : ∑ v, k v = 0) :
   m6 k (lD l) = m6 k l := by
 classical
 simp only [rO, lD, mul_sub, Finset.sum_sub_distrib,
   ← Finset.sum_mul, hk, zero_mul, sub_zero]
end Potential
variable {Y : Type*} [MetricSpace Y] (S : Finset Y)
lemma l5 {l : S → ℝ} (hl : l ∈ jc) :
   ∃ f : Y → ℝ, LipschitzWith 1 f ∧ ∀ v : S, f v = l v := by
 classical
 let p : Y → ℝ := fun y => if h : y ∈ S then l ⟨y,h⟩ else 0
 have hp : LipschitzOnWith 1 p (S : Set Y) := by
   apply LipschitzOnWith.of_dist_le_mul
   intro v hv w hw
   change v ∈ S at hv
   change w ∈ S at hw
   simpa only [p, dite_eq_left hv, dite_eq_left hw, Real.dist_eq, NNReal.coe_one, one_mul, Subtype.dist_eq]
     using hl.2 ⟨v,hv⟩ ⟨w,hw⟩
 obtain ⟨f, hf, hpf⟩ := hp.extend_real
 refine ⟨f, hf, fun v => ?_⟩
 have h := hpf v.2
 simpa [p, v.2, eq_comm] using h
lemma wM (hne : S.Nonempty) (k : S → ℝ)
   (hk : ∑ v, k v = 0) :
   ∃ l ∈ (cD : Finset (S → ℝ)),
     (∃ f : Y → ℝ, LipschitzWith 1 f ∧ ∀ v : S, f v = l v) ∧
     ∀ f : Y → ℝ, LipschitzWith 1 f →
       (∑ v : S, k v * f v) ≤ ∑ v : S, k v * l v := by
 have : Nonempty S := by
   obtain ⟨v, hv⟩ := hne
   exact ⟨⟨v,hv⟩⟩
 obtain ⟨l, hl, hmax⟩ := l7 (m6 k)
 refine ⟨l, hl, l5 S (mJ l hl), ?_⟩
 intro f hf
 have hsub : LipschitzWith 1 (fun v : S => f v) := by
   apply LipschitzWith.of_dist_le_mul
   intro v w
   simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq] using hf.dist_le_mul v.val w.val
 have hm := hmax (lD (fun v : S => f v)) (LI hsub)
 rw [Er k _ hk] at hm
 simpa only [rO] using hm
end aE.Sparse
end OAI
end
section
namespace OAI
noncomputable section
namespace aE.Sparse
section
variable {Y : Type*}
private def jV : (Y →₀ ℝ) →ₗ[ℝ] lp (fun _ : Y => ℝ) 2 := by
 classical
 exact Finsupp.linearCombination ℝ (fun y => lp.single 2 y 1)
private lemma oG (v : Y →₀ ℝ) (y : Y) :
   jV v y = v y := by
 classical
 simp only [jV,Finsupp.linearCombination_apply, Finsupp.sum,
   lp.coeFn_sum,lp.coeFn_smul,Finset.sum_apply,Pi.smul_apply,lp.single_apply]
 simp [Pi.single_apply,eq_comm]
private lemma Dh :
   Function.Injective (jV (Y := Y)) := by
 intro v w h
 ext y
 simpa only [oG] using congrArg (fun f : lp (fun _ : Y => ℝ) 2 => f y) h
scoped instance realFinsuppNormedAddCommGroup : NormedAddCommGroup (Y →₀ ℝ) :=
 NormedAddCommGroup.induced _ _ jV Dh
scoped instance realFinsuppNormedSpace : NormedSpace ℝ (Y →₀ ℝ) :=
 NormedSpace.induced ℝ _ _ jV
open scoped aE.Sparse
lemma MZ (v : Y →₀ ℝ) (y : Y) : ‖v y‖ ≤ ‖v‖ := by
 change ‖v y‖ ≤ ‖jV v‖
 rw [← oG v y]
 exact lp.norm_apply_le_norm (by norm_num) _ _
def lQ (y : Y) : (Y →₀ ℝ) →L[ℝ] ℝ :=
 (Finsupp.lapply y).mkContinuous 1 (fun v => by simpa using MZ v y)
@[simp] lemma LD (y : Y) (v : Y →₀ ℝ) : lQ y v = v y := rfl
end
open Set Finset MeasureTheory
open scoped aE.Sparse ENNReal Classical
variable {Y Z : Type*} [DecidableEq Y] [DecidableEq Z]
def r6 (e : Y ≃ Z) : (Y →₀ ℝ) ≃ₗᵢ[ℝ] (Z →₀ ℝ) where
 __ := Finsupp.domLCongr (R := ℝ) e
 norm_map' v := by
   change ‖jV (Finsupp.domLCongr (R := ℝ) e v)‖ = ‖jV v‖
   rw [lp.norm_eq_tsum_rpow (by norm_num),lp.norm_eq_tsum_rpow (by norm_num)]
   simp only [oG]
   congr 1
   change (∑' z,‖v (e.symm z)‖ ^ (2 : ℝ)) = ∑' y,‖v y‖ ^ (2 : ℝ)
   exact e.symm.tsum_eq (fun y : Y => ‖v y‖ ^ (2 : ℝ))
end aE.Sparse
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE.Sparse
section
open Finset
open scoped aE.Sparse
variable {Y : Type*} [MetricSpace Y]
namespace aD
end aD
def jQ (S : Finset Y) (c : aD Y) (l : S → ℝ) : ℝ :=
 ∑ y : S, c.coeff y * l y
def kP (S : Finset Y) (c : aD Y) (n : ℕ) (l : S → ℝ) :
   (Y →₀ ℝ) →L[ℝ] ℝ :=
 ∑ y : S, ((jQ S c l - l y) / Real.sqrt n) • lQ (y : Y)
omit [MetricSpace Y] in
lemma tA (S : Finset Y) (c : aD Y) (n : ℕ)
   (l : S → ℝ) (p : Y →₀ ℝ) :
   kP S c n l p = ∑ y : S,
     ((jQ S c l-l y)/Real.sqrt n) * p y := by
 simp only [kP,_root_.sum_apply,smul_apply,
   LD,smul_eq_mul]
omit [MetricSpace Y] in
lemma lO (S : Finset Y) (c p : aD Y)
   (hp : p.coeff.support ⊆ S) (n : ℕ) (l : S → ℝ) :
   kP S c n l p.coeff =
     (∑ y : S, (c.coeff y-p.coeff y)*l y) / Real.sqrt n := by
 rw [tA]
 simp_rw [div_mul_eq_mul_div,← Finset.sum_div,sub_mul]
 rw [Finset.sum_sub_distrib,← Finset.mul_sum,p.total_on_finset S hp,mul_one]
 simp only [jQ,Finset.sum_sub_distrib]
 congr 1
 congr 1
 apply Finset.sum_congr rfl
 intro y _
 exact mul_comm _ _
theorem jt (S : Finset Y) (c p : aD Y)
   (hc : c.coeff.support ⊆ S) (hp : p.coeff.support ⊆ S) (n : ℕ) :
   ∃ l ∈ (cD : Finset (S → ℝ)),
     aD.rho n c p = kP S c n l p.coeff ∧
     ∀ l' ∈ (cD : Finset (S → ℝ)),
       kP S c n l' p.coeff ≤ aD.rho n c p := by
 classical
 have hS : S.Nonempty := c.coeff_support_nonempty.mono hc
 let k : S → ℝ := fun y => c.coeff y-p.coeff y
 have hk : ∑ y, k y = 0 := by
   simp only [k,Finset.sum_sub_distrib,c.total_on_finset S hc,p.total_on_finset S hp,
     sub_self]
 obtain ⟨l,hl,⟨f,hf,hfl⟩,hmax⟩ := wM S hS k hk
 have heq : c.transport p = ∑ y : S, k y*l y := by
   apply le_antisymm
   · apply aD.qB
     intro g hg
     rw [c.gap_on_finset p S hc hp]
     exact hmax g hg
   · have hh := c.jv p f hf
     rw [c.gap_on_finset p S hc hp] at hh
     simpa only [k,hfl] using hh
 refine ⟨l,hl,?_,?_⟩
 · rw [aD.rho,heq,lO S c p hp]
 · intro l' hl'
   obtain ⟨g,hg,hgl⟩ := l5 S (mJ l' hl')
   rw [lO S c p hp,aD.rho]
   apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
   have hh := c.jv p g hg
   rw [c.gap_on_finset p S hc hp] at hh
   simpa only [hgl] using hh
end
open Set Finset
open scoped aE.Sparse
section
variable {Y : Type*}
def jM : (Y →₀ ℝ) →ₗ[ℝ] ℝ :=
 Finsupp.linearCombination ℝ (fun _ : Y => (1 : ℝ))
@[simp] lemma vF (v : Y →₀ ℝ) :
   jM v = v.sum (fun _ r => r) := by
 simp [jM,Finsupp.linearCombination_apply]
@[simp] lemma QS (y : Y) (r : ℝ) :
   jM (Finsupp.single y r) = r := by simp
def cP (s : Finset Y) : Set (Y →₀ ℝ) :=
 {v | (∀ y, 0 ≤ v y) ∧ jM v = 1 ∧ v.support ⊆ s}
lemma Ju (s : Finset Y) : Convex ℝ (cP s) := by
 intro v hv w hw a b ha hb hab
 refine ⟨?_,?_,?_⟩
 · intro y
   change 0 ≤ a * v y + b * w y
   exact add_nonneg (mul_nonneg ha (hv.1 y)) (mul_nonneg hb (hw.1 y))
 · change jM (a • v + b • w) = 1
   rw [map_add,map_smul,map_smul,hv.2.1,hw.2.1]
   simpa using hab
 · intro y hy
   by_contra h
   have hv0 : v y = 0 := Finsupp.notMem_support_iff.mp (fun hy => h (hv.2.2 hy))
   have hw0 : w y = 0 := Finsupp.notMem_support_iff.mp (fun hy => h (hw.2.2 hy))
   exact (Finsupp.mem_support_iff.mp hy) (by simp [Finsupp.add_apply,Finsupp.smul_apply,hv0,hw0])
lemma Dm (s : Finset Y) {y : Y} (hy : y ∈ s) :
   Finsupp.single y (1 : ℝ) ∈ cP s := by
 classical
 refine ⟨?_, by simp, ?_⟩
 · intro z
   simp only [Finsupp.single_apply]
   split_ifs <;> norm_num
 · simpa using Finset.singleton_subset_iff.mpr hy
lemma zP (s : Finset Y) (v : Y →₀ ℝ)
   (hv : v.support ⊆ s) :
   ∑ y ∈ s, v y • Finsupp.single y (1 : ℝ) = v := by
 classical
 ext z
 simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.single_apply]
 by_cases hz : z ∈ s
 · simp [hz,eq_comm]
 · have hvz := Finsupp.notMem_support_iff.mp (fun h => hz (hv h))
   simp [hz,hvz,eq_comm]
lemma oM (s : Finset Y) (v : Y →₀ ℝ)
   (hv : v.support ⊆ s) : ∑ y ∈ s, v y = jM v := by
 rw [vF,Finsupp.sum]
 exact (Finset.sum_subset hv (fun y _ hy => Finsupp.notMem_support_iff.mp hy)).symm
lemma cw (s : Finset Y) :
   convexHull ℝ ((fun y : Y => Finsupp.single y (1 : ℝ)) '' (s : Set Y)) =
     cP s := by
 apply Set.Subset.antisymm
 · apply convexHull_min
   · rintro _ ⟨y,hy,rfl⟩
     exact Dm s hy
   · exact Ju s
 · intro v hv
   rw [← zP s v hv.2.2]
   apply (convex_convexHull ℝ _).sum_mem
   · exact fun y _ => hv.1 y
   · exact (oM s v hv.2.2).trans hv.2.1
   · intro y hy
     exact subset_convexHull ℝ _ ⟨y,hy,rfl⟩
lemma Ck (s : Finset Y) :
   cP s = {v | ∃ p : aD Y, p.coeff = v ∧ p.coeff.support ⊆ s} := by
 ext v
 constructor
 · intro h
   exact ⟨⟨v,h.1,by simpa using h.2.1⟩,rfl,h.2.2⟩
 · rintro ⟨p,rfl,hp⟩
   exact ⟨p.nonneg,by simpa using p.total,hp⟩
lemma p9 (s : Finset Y) :
   IsCompact (cP s) := by
 rw [← cw]
 exact (s.finite_toSet.image _).isCompact_convexHull ℝ
end
section
variable {Y : Type*} [DecidableEq Y]
lemma OO (K : PreAbstractSimplicialComplex Y) :
   (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces =
     (fun s : Finset Y => s.image (fun y => Finsupp.single y (1 : ℝ))) '' K.faces := rfl
lemma jE (K : PreAbstractSimplicialComplex Y) :
   (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space =
     {v | ∃ p : aD Y, p.coeff = v ∧ p.coeff.support ∈ K.faces} := by
 ext v
 rw [Geometry.SimplicialComplex.mem_space_iff]
 constructor
 · rintro ⟨s,hs,hv⟩
   rw [OO] at hs
   obtain ⟨t,ht,rfl⟩ := hs
   rw [Finset.coe_image,cw,Ck] at hv
   obtain ⟨p,hp,hpt⟩ := hv
   exact ⟨p,hp,(K.isRelLowerSet_faces ht).2 hpt p.coeff_support_nonempty⟩
 · rintro ⟨p,rfl,hp⟩
   refine ⟨p.coeff.support.image (fun y => Finsupp.single y (1 : ℝ)),?_,?_⟩
   · exact ⟨p.coeff.support,hp,rfl⟩
   · rw [Finset.coe_image,p.mem_geometric_simplex]
end
variable {Y : Type*} [MetricSpace Y]
def aD.k7 (n : ℕ) (hn : 0 < n)
   (hd : ∀ y z : Y, y ≠ z → 1 ≤ dist y z) : MetricSpace (aD Y) where
 dist := aD.rho n
 dist_self p := by simp [aD.rho,aD.yQ]
 dist_comm := aD.Kh n
 dist_triangle := aD.L7 n
 eq_of_dist_eq_zero := by
   intro p q hpq
   apply (aD.IQ p q hd).mp
   rw [← aD.Mc hn,hpq,mul_zero]
def k9 (S : Finset Y) (v : cP S) : aD Y :=
 ⟨v.val,v.property.1,by simpa using v.property.2.1⟩
lemma o8 (S : Finset Y) (hS : S.Nonempty) :
   (cD : Finset (S → ℝ)).Nonempty := by
 let : Nonempty S := hS.to_subtype
 obtain ⟨l,hl,_⟩ := l7 (V := S) (0 : (S → ℝ) →L[ℝ] ℝ)
 exact ⟨l,hl⟩
lemma Nt (S : Finset Y) (hS : S.Nonempty) (n : ℕ)
   (p q : aD Y) (hp : p.coeff.support ⊆ S) (hq : q.coeff.support ⊆ S) :
   aD.rho n p q =
     (cD : Finset (S → ℝ)).sup' (o8 S hS)
       (fun l => (∑ y : S, (p.coeff y-q.coeff y)*l y)/Real.sqrt n) := by
 obtain ⟨l,hl,heq,hmax⟩ := jt S p q hp hq n
 apply le_antisymm
 · rw [heq,lO S p q hq]
   exact Finset.le_sup' (fun l => (∑ y : S, (p.coeff y-q.coeff y)*l y)/Real.sqrt n) hl
 · apply (Finset.sup'_le_iff _ _).mpr
   intro l' hl'
   rw [← lO S p q hq]
   exact hmax l' hl'
lemma oz (S : Finset Y) (n : ℕ) (hn : 0 < n)
   (hd : ∀ y z : Y, y ≠ z → 1 ≤ dist y z) :
   let := aD.k7 n hn hd
   Continuous (k9 S) := by
 let := aD.k7 n hn hd
 by_cases hS : S.Nonempty
 · rw [continuous_iff_continuous_dist]
   have heq : (fun p : cP S × cP S =>
       dist (k9 S p.1) (k9 S p.2)) =
       fun p => (cD : Finset (S → ℝ)).sup' (o8 S hS)
         (fun l => (∑ y : S, (p.1.val y-p.2.val y)*l y)/Real.sqrt n) := by
     funext p
     exact Nt S hS n _ _ p.1.property.2.2 p.2.property.2.2
   rw [heq]
   apply Continuous.finset_sup'_apply
   intro l _
   apply Continuous.div_const
   apply continuous_finsetSum
   intro y _
   apply Continuous.mul_const
   apply Continuous.sub
   · exact (lQ (y : Y)).continuous.comp (continuous_subtype_val.comp continuous_fst)
   · exact (lQ (y : Y)).continuous.comp (continuous_subtype_val.comp continuous_snd)
 · have : IsEmpty (cP S) := ⟨fun v => hS
       ((k9 S v).coeff_support_nonempty.mono v.property.2.2)⟩
   exact continuous_iff_continuousAt.mpr (fun v => isEmptyElim v)
lemma oA (S : Finset Y) (n : ℕ) (hn : 0 < n)
   (hd : ∀ y z : Y, y ≠ z → 1 ≤ dist y z) :
   let := aD.k7 n hn hd
   IsCompact {p : aD Y | p.coeff.support ⊆ S} := by
 let := aD.k7 n hn hd
 let : CompactSpace (cP S) := isCompact_iff_compactSpace.mp (p9 S)
 have heq : {p : aD Y | p.coeff.support ⊆ S} =
     Set.range (k9 S) := by
   ext p
   constructor
   · intro hp
     exact ⟨⟨p.coeff,p.nonneg,by simpa using p.total,hp⟩,rfl⟩
   · rintro ⟨v,rfl⟩
     exact v.property.2.2
 rw [heq]
 exact isCompact_range (oz S n hn hd)
end aE.Sparse
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE
namespace Sparse.aR
section
open scoped BigOperators
open aD
variable {Y : Type*} (Γ : SimpleGraph Y)
def bC (hΓ : Γ.Connected) : MetricSpace Y where
 dist a b := (Γ.dist a b : ℝ)
 dist_self a := by simp
 dist_comm a b := by rw [Γ.dist_comm]
 dist_triangle a b c := by
   exact_mod_cast (hΓ.preconnected a b).dist_triangle_left c
 eq_of_dist_eq_zero {a b} hab := by
   exact (hΓ.preconnected a b).dist_eq_zero_iff.mp (by exact_mod_cast hab)
lemma gG (hΓ : Γ.Connected) (a b : Y) (hab : a ≠ b) :
   (1 : ℝ) ≤ (Γ.dist a b : ℝ) := by
 have hd : Γ.dist a b ≠ 0 := by
   intro he
   exact hab ((hΓ.preconnected a b).dist_eq_zero_iff.mp he)
 exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
variable [DecidableEq Y] [Γ.LocallyFinite]
def neighborhood : ℕ → Y → Finset Y
 | 0, a => {a}
 | k+1, a => insert a ((Γ.neighborFinset a).biUnion (neighborhood k))
lemma Dd {a b : Y} (p : Γ.Walk a b) (k : ℕ)
   (hp : p.length ≤ k) : b ∈ neighborhood Γ k a := by
 induction k generalizing a b with
 | zero =>
   have he : a=b := p.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hp)
   simp [neighborhood,he]
 | succ k ih =>
   cases p with
   | nil => simp [neighborhood]
   | @cons a w b haw p =>
     apply Finset.mem_insert_of_mem
     apply Finset.mem_biUnion.mpr
     exact ⟨w,(Γ.mem_neighborFinset a w).mpr haw,ih p (by simpa using hp)⟩
lemma m5 (hΓ : Γ.Connected) {a b : Y} {k : ℕ}
   (hab : Γ.dist a b ≤ k) : b ∈ neighborhood Γ k a := by
 obtain ⟨p,_,hp⟩ := hΓ.exists_path_of_dist a b
 exact Dd Γ p k (hp ▸ hab)
omit [DecidableEq Y] [Γ.LocallyFinite] in
lemma rW (σ : Finset Y) {n : ℕ} (hcard : σ.card=n+1)
   (hc : (Γ.induce (σ : Set Y)).Connected) {a b : Y} (ha : a∈σ) (hb : b∈σ) :
   Γ.dist a b ≤ n := by
 obtain ⟨p,hp,_⟩ := hc.exists_path_of_dist ⟨a,ha⟩ ⟨b,hb⟩
 have hl := hp.length_lt
 have hl' : p.length < n+1 := by
   calc p.length < _ := hl
        _ = σ.card := Fintype.card_of_subtype σ (fun _ => Iff.rfl)
        _ = n+1 := hcard
 have hdist := SimpleGraph.dist_le (p.map (SimpleGraph.Embedding.induce (G := Γ) (σ : Set Y)).toHom)
 rw [SimpleGraph.Walk.length_map] at hdist
 exact hdist.trans (Nat.le_of_lt_succ hl')
lemma kL (hΓ : Γ.Connected) {n : ℕ} (hn : 0<n)
   (c p : aD Y) (σ : Finset Y) (hcard : σ.card=n+1)
   (hc : (Γ.induce (σ : Set Y)).Connected) (hp : p.coeff.support ⊆ σ)
   (s : ℝ) (hs : 0 ≤ s)
   (hball : @rho Y (bC Γ hΓ).toPseudoMetricSpace n c p ≤ s) :
   σ ⊆ c.coeff.support.biUnion
     (neighborhood Γ (⌊s * Real.sqrt (n : ℝ)⌋₊+n)) := by
 let : MetricSpace Y := bC Γ hΓ
 obtain ⟨a,ha,v,hv,hav⟩ := vZ hn c p
 have hle : (Γ.dist a v : ℝ) ≤ s * Real.sqrt (n : ℝ) := by
   change (Γ.dist a v : ℝ) ≤ Real.sqrt (n : ℝ) * rho n c p at hav
   calc _ ≤ Real.sqrt (n : ℝ) * rho n c p := hav
        _ ≤ Real.sqrt (n : ℝ) * s := mul_le_mul_of_nonneg_left hball (Real.sqrt_nonneg _)
        _ = _ := mul_comm _ _
 have hnat : Γ.dist a v ≤ ⌊s * Real.sqrt (n : ℝ)⌋₊ :=
   (Nat.le_floor_iff (mul_nonneg hs (Real.sqrt_nonneg _))).mpr hle
 intro w hw
 apply Finset.mem_biUnion.mpr
 refine ⟨a,ha,m5 Γ hΓ ?_⟩
 exact (hΓ.preconnected a v).dist_triangle_left w |>.trans
   (Nat.add_le_add hnat (rW Γ σ hcard hc (hp hv) hw))
theorem lP (hΓ : Γ.Connected) {n : ℕ} (hn : 0<n)
   (tops : Set (Finset Y))
   (htop : ∀ σ∈tops, σ.card=n+1 ∧ (Γ.induce (σ : Set Y)).Connected)
   (c : aD Y) (s : ℝ) (hs : 0 ≤ s) :
   {σ | σ∈tops ∧ ∃ p : aD Y, p.coeff.support ⊆ σ ∧
     @rho Y (bC Γ hΓ).toPseudoMetricSpace n c p ≤ s}.Finite := by
 let W := c.coeff.support.biUnion (neighborhood Γ (⌊s * Real.sqrt (n : ℝ)⌋₊+n))
 apply W.powerset.finite_toSet.subset
 rintro σ ⟨hσ,p,hp,hball⟩
 exact Finset.mem_powerset.mpr
   (kL Γ hΓ hn c p σ (htop σ hσ).1 (htop σ hσ).2 hp s hs hball)
end
open Set Finset
variable {Y : Type*} [DecidableEq Y] (Γ : SimpleGraph Y) [Γ.LocallyFinite]
end Sparse.aR
namespace Sparse
open Set Finset
open scoped aE.Sparse
variable {Y : Type*} [MetricSpace Y]
end Sparse
namespace Sparse.aR
open Set Finset
open scoped aE.Sparse Topology
variable {Y : Type*} [DecidableEq Y] (Γ : SimpleGraph Y) [Γ.LocallyFinite]
lemma vk (hΓ : Γ.Connected) {n : ℕ}
   (tops : Set (Finset Y))
   (htop : ∀ σ ∈ tops, σ.card = n+1 ∧ (Γ.induce (σ : Set Y)).Connected) (v : Y) :
   {σ | σ ∈ tops ∧ v ∈ σ}.Finite := by
 apply (neighborhood Γ n v).powerset.finite_toSet.subset
 intro σ hσ
 apply Finset.mem_powerset.mpr
 intro w hw
 exact m5 Γ hΓ
   (rW Γ σ (htop σ hσ.1).1 (htop σ hσ.1).2 hσ.2 hw)
def jR (tops : Set (Finset Y)) : Set (Y →₀ ℝ) :=
 ⋃ σ ∈ tops, cP σ
def rF (tops : Set (Finset Y)) (v : jR tops) : aD Y where
 coeff := v.val
 nonneg := by
   obtain ⟨σ,_,hσ⟩ := Set.mem_iUnion₂.mp v.property
   exact hσ.1
 total := by
   obtain ⟨σ,_,hσ⟩ := Set.mem_iUnion₂.mp v.property
   simpa using hσ.2.1
omit [DecidableEq Y] in
@[simp] lemma QD (tops : Set (Finset Y)) (v : jR tops) :
   (rF tops v).coeff = v.val := rfl
lemma rH (hΓ : Γ.Connected) {n : ℕ}
   (tops : Set (Finset Y))
   (htop : ∀ σ ∈ tops, σ.card = n+1 ∧ (Γ.induce (σ : Set Y)).Connected) :
   LocallyFinite (fun σ : tops => {v : jR tops | v.val ∈ cP σ.val}) := by
 intro p
 let q := rF tops p
 obtain ⟨y,hy⟩ := q.coeff_support_nonempty
 have hpos : 0 < q.coeff y := lt_of_le_of_ne (q.nonneg y) (Finsupp.mem_support_iff.mp hy).symm
 let U : Set (jR tops) := {v | 0 < v.val y}
 have hU : IsOpen U := isOpen_lt continuous_const
   ((lQ y).continuous.comp continuous_subtype_val)
 refine ⟨U,hU.mem_nhds hpos,?_⟩
 have hfin := vk Γ hΓ tops htop y
 apply (hfin.preimage Subtype.val_injective.injOn).subset
 intro σ hσ
 obtain ⟨v,hv,hvU⟩ := hσ
 refine ⟨σ.property,hv.2.2 ?_⟩
 exact Finsupp.mem_support_iff.mpr (ne_of_gt hvU)
lemma zL (hΓ : Γ.Connected) {n : ℕ} (hn : 0 < n)
   (tops : Set (Finset Y))
   (htop : ∀ σ ∈ tops, σ.card = n+1 ∧ (Γ.induce (σ : Set Y)).Connected) :
   letI := bC Γ hΓ
   letI := aD.k7 n hn (gG Γ hΓ)
   Continuous (rF tops) := by
 let := bC Γ hΓ
 let := aD.k7 n hn (gG Γ hΓ)
 apply (rH Γ hΓ tops htop).continuous
 · ext v
   simp only [Set.mem_iUnion,Set.mem_ofPred_eq,Set.mem_univ,iff_true]
   obtain ⟨σ,hσ,hv⟩ := Set.mem_iUnion₂.mp v.property
   exact ⟨⟨σ,hσ⟩,hv⟩
 · intro σ
   exact (p9 σ.val).isClosed.preimage continuous_subtype_val
 · intro σ
   apply continuousOn_iff_continuous_domRestrict.mpr
   let f : {v : jR tops | v.val ∈ cP σ.val} → cP σ.val :=
     fun v => ⟨v.val.val,v.property⟩
   have hf : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
   exact (oz σ.val n hn (gG Γ hΓ)).comp hf
end Sparse.aR
end aE
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE.Sparse.aD
open Set Finset
variable {Y Z W : Type*}
def push (e : Y ≃ Z) (p : aD Y) : aD Z where
 coeff := Finsupp.equivMapDomain e p.coeff
 nonneg z := p.nonneg (e.symm z)
 total := by
   classical
   change ∑ z ∈ p.coeff.support.map e.toEmbedding, p.coeff (e.symm z) = 1
   rw [Finset.sum_map]
   simpa [Finsupp.sum] using p.total
@[simp] lemma Rk (e : Y ≃ Z) (p : aD Y) (z : Z) :
   (push e p).coeff z = p.coeff (e.symm z) := rfl
lemma Qy (e : Y ≃ Z) (p : aD Y) :
   (push e p).coeff.support = p.coeff.support.map e.toEmbedding := rfl
@[simp] lemma Ru (p : aD Y) : push (Equiv.refl Y) p = p := by
 ext y
 rfl
@[simp] lemma Ro (e : Y ≃ Z) (p : aD Y) :
   push e.symm (push e p) = p := by
 ext y
 simp
lemma Oe (e : Y ≃ Z) (p : aD Y) (f : Z → ℝ) :
   (push e p).expectation f = p.expectation (f ∘ e) := by
 classical
 unfold expectation Finsupp.sum
 rw [Qy,Finset.sum_map]
 simp
lemma Rd (e : Y ≃ Z) (p q : aD Y) (f : Z → ℝ) :
   (push e p).gap (push e q) f = p.gap q (f ∘ e) := by
 simp [gap,Oe]
lemma Cm [PseudoMetricSpace Y] [PseudoMetricSpace Z]
   (e : Y ≃ Z) (he : LipschitzWith 1 e) (p q : aD Y) :
   (push e p).transport (push e q) ≤ p.transport q := by
 apply qB
 intro f hf
 rw [Rd]
 apply jv
 simpa using hf.comp he
lemma Pz [PseudoMetricSpace Y] [PseudoMetricSpace Z]
   (e : Y ≃ Z) (he : Isometry e) (p q : aD Y) :
   (push e p).transport (push e q) = p.transport q := by
 apply le_antisymm (Cm e he.lipschitzWith p q)
 have hei : Isometry e.symm := by
   intro z w
   simpa using (he (e.symm z) (e.symm w)).symm
 simpa using Cm e.symm hei.lipschitzWith (push e p) (push e q)
lemma Ri [PseudoMetricSpace Y] [PseudoMetricSpace Z]
   (e : Y ≃ Z) (he : Isometry e) (n : ℕ) (p q : aD Y) :
   rho n (push e p) (push e q) = rho n p q := by
 simp [rho,Pz e he]
end aE.Sparse.aD
namespace aE.Sparse
open scoped Pointwise
variable {H Y : Type*} [Group H] [MulAction H Y]
scoped instance probabilityMulAction : MulAction H (aD Y) where
 smul h p := p.push (MulAction.toPerm h)
 one_smul p := by
   ext y
   change p.coeff ((1 : H)⁻¹ • y) = p.coeff y
   simp
 mul_smul h k p := by
   ext y
   change p.coeff ((h * k)⁻¹ • y) = p.coeff (k⁻¹ • (h⁻¹ • y))
   simp [mul_smul]
open scoped aE.Sparse
@[simp] lemma QE (h : H) (p : aD Y) (y : Y) :
   (h • p).coeff y = p.coeff (h⁻¹ • y) := rfl
lemma jf (h : H) (p : aD Y) :
   (h • p).coeff.support = p.coeff.support.map (MulAction.toPerm h).toEmbedding := rfl
lemma kM [PseudoMetricSpace Y]
   (hi : ∀ h : H, Isometry (fun y : Y => h • y))
   (h : H) (n : ℕ) (p q : aD Y) :
   aD.rho n (h • p) (h • q) = aD.rho n p q :=
 aD.Ri (MulAction.toPerm h) (hi h) n p q
end aE.Sparse
namespace aE.Sparse.aF
open Set Finset
variable {H Y I : Type*} [Group H] [MulAction H Y]
def push (h : H) : (Y →₀ ℝ) ≃ₗ[ℝ] (Y →₀ ℝ) :=
 Finsupp.domLCongr (MulAction.toPerm h)
@[simp] lemma Dr (h : H) (p : Y →₀ ℝ) (y : Y) :
   push h p y = p (h⁻¹ • y) := by rfl
@[simp] lemma Rj (p : Y →₀ ℝ) : push (1:H) p = p := by ext y; simp
lemma Om (h k : H) (p : Y →₀ ℝ) : push (h*k) p = push h (push k p) := by
 ext y
 simp [mul_smul]
@[simp] lemma oZ (h : H) (p : Y →₀ ℝ) : push h⁻¹ (push h p) = p := by
 rw [← Om,inv_mul_cancel,Rj]
structure Data (I : Type*) (Y : Type*) where
 form : I → (Y →₀ ℝ) →ₗ[ℝ] ℝ
 support : I → Finset Y
 vanish : ∀ i p, (∀ y ∈ support i, p y = 0) → form i p = 0
variable (d : Data I Y)
def form (j : H × I) : (Y →₀ ℝ) →ₗ[ℝ] ℝ :=
 (d.form j.2).comp (push j.1⁻¹).toLinearMap
lemma zD (k h : H) (i : I) (p : Y →₀ ℝ) :
   form d (k*h,i) (push k p) = form d (h,i) p := by
 change d.form i (push (k*h)⁻¹ (push k p)) = d.form i (push h⁻¹ p)
 rw [mul_inv_rev,Om,oZ]
lemma JN {j : H × I} {p : Y →₀ ℝ} (hp : form d j p ≠ 0) :
   ∃ y ∈ d.support j.2, j.1 • y ∈ p.support := by
 by_contra! hh
 apply hp
 apply d.vanish
 intro y hy
 simpa using Finsupp.notMem_support_iff.mp (hh y hy)
variable [IsCancelSMul H Y]
lemma K6 (i : I) (p : Y →₀ ℝ) :
   {h : H | form d (h,i) p ≠ 0}.Finite := by
 apply (Set.Finite.biUnion (d.support i).finite_toSet (fun y _ =>
   Set.Finite.preimage (fun h _ k _ he => IsCancelSMul.right_cancel h k y he)
     p.support.finite_toSet)).subset
 intro h hh
 obtain ⟨y,hy,hyp⟩ := JN d hh
 exact Set.mem_iUnion₂.mpr ⟨y,hy,hyp⟩
variable [Fintype I]
lemma OH (s : Finset (Y →₀ ℝ)) :
   {j : H × I | ∃ p ∈ s, form d j p ≠ 0}.Finite := by
 classical
 have hi : (⋃ i : I, (fun h : H => (h,i)) ''
     (⋃ p ∈ (s : Set (Y →₀ ℝ)), {h : H | form d (h,i) p ≠ 0})).Finite := by
   apply Set.finite_iUnion
   intro i
   exact (Set.Finite.biUnion s.finite_toSet
     (fun p _ => K6 d i p)).image _
 apply hi.subset
 rintro ⟨h,i⟩ ⟨p,hp,hh⟩
 exact Set.mem_iUnion.mpr ⟨i,h,Set.mem_iUnion₂.mpr ⟨p,hp,hh⟩,rfl⟩
def relevant (s : Finset (Y →₀ ℝ)) : Finset (H × I) := (OH d s).toFinset
@[simp] lemma LV (s : Finset (Y →₀ ℝ)) (j : H × I) :
   j ∈ relevant d s ↔ ∃ p ∈ s, form d j p ≠ 0 := by simp [relevant]
lemma Nr (s : Finset (Y →₀ ℝ)) (j : H × I)
   (hj : j ∉ relevant d s) : ∀ p ∈ convexHull ℝ (s : Set (Y →₀ ℝ)), form d j p = 0 := by
 have hs : (s : Set (Y →₀ ℝ)) ⊆ (form d j).ker := by
   intro p hp
   by_contra hh
   exact hj ((LV d s j).mpr ⟨p,hp,hh⟩)
 exact convexHull_min hs (form d j).ker.convex
lemma z8 (k h : H) (i : I) (s : Finset (Y →₀ ℝ)) :
   (k*h,i) ∈ relevant d (s.map (push k).toEmbedding) ↔ (h,i) ∈ relevant d s := by
 simp only [LV]
 constructor
 · rintro ⟨p,hp,hh⟩
   obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
   exact ⟨q,hq,by simpa [zD] using hh⟩
 · rintro ⟨p,hp,hh⟩
   exact ⟨push k p,Finset.mem_map.mpr ⟨p,hp,rfl⟩,by simpa [zD] using hh⟩
def K3 (k : H) (s : Finset (Y →₀ ℝ)) :
   relevant (H := H) d s ≃ relevant (H := H) d (s.map (push k).toEmbedding) where
 toFun j := ⟨(k*j.val.1,j.val.2),(z8 d k j.val.1 j.val.2 s).mpr j.property⟩
 invFun j := ⟨(k⁻¹*j.val.1,j.val.2),by
   have hh := (z8 d k (k⁻¹*j.val.1) j.val.2 s)
   simpa using hh.mp (by simpa only [mul_inv_cancel_left] using j.property)⟩
 left_inv j := by ext <;> simp
 right_inv j := by ext <;> simp
lemma MW (k : H) (s : Finset (Y →₀ ℝ)) (i : relevant (H := H) d s) :
   (form d (K3 d k s i).val).comp (push k).toLinearMap = form d i.val := by
 apply LinearMap.ext
 intro p
 exact zD d k i.val.1 i.val.2 p
end aE.Sparse.aF
namespace aE.Sparse.bY
open Set Finset
open scoped aE.Sparse
variable {H Y C : Type*} [Group H] [MulAction H Y] [MetricSpace Y]
variable (S : C → Finset Y) (c : C → aD Y) (n : ℕ)
abbrev Index := Σ i : C, ↥(cD : Finset (S i → ℝ))
def data : aF.Data (Index S) Y where
 form j := (kP (S j.1) (c j.1) n j.2.val).toLinearMap
 support j := S j.1
 vanish j p hp := by
   rw [ContinuousLinearMap.coe_coe,tA]
   apply Finset.sum_eq_zero
   intro y _
   rw [hp y y.property,mul_zero]
omit [MetricSpace Y] in
lemma KY (h : H) (p : aD Y) :
   aF.push h p.coeff = (h • p).coeff := by
 ext y
 rfl
lemma LW (h : H) (j : Index S) (p : aD Y) :
   aF.form (data S c n) (h,j) p.coeff =
     kP (S j.1) (c j.1) n j.2.val (h⁻¹ • p).coeff := by
 change kP (S j.1) (c j.1) n j.2.val (aF.push h⁻¹ p.coeff) = _
 rw [KY]
lemma Eb (hi : ∀ h : H, Isometry (fun y : Y => h • y))
   (hc : ∀ i, (c i).coeff.support ⊆ S i) (h : H) (i : C)
   (p : aD Y) (hp : (h⁻¹ • p).coeff.support ⊆ S i) :
   ∃ l : ↥(cD : Finset (S i → ℝ)),
     aD.rho n (h • c i) p =
       aF.form (data S c n) (h,⟨i,l⟩) p.coeff ∧
     ∀ l' : ↥(cD : Finset (S i → ℝ)),
       aF.form (data S c n) (h,⟨i,l'⟩) p.coeff ≤
         aD.rho n (h • c i) p := by
 have he : aD.rho n (h • c i) p = aD.rho n (c i) (h⁻¹ • p) := by
   simpa only [smul_inv_smul] using kM hi h n (c i) (h⁻¹ • p)
 obtain ⟨l,hl,heq,hmax⟩ := jt (S i) (c i) (h⁻¹ • p) (hc i) hp n
 refine ⟨⟨l,hl⟩,?_,?_⟩
 · rw [LW,he]
   exact heq
 · intro l'
   rw [LW,he]
   exact hmax _ l'.property
lemma Fk (hi : ∀ h : H, Isometry (fun y : Y => h • y))
   (hc : ∀ i, (c i).coeff.support ⊆ S i) (h : H) (i : C)
   (p : aD Y) (hp : (h⁻¹ • p).coeff.support ⊆ S i) (t : ℝ) :
   t ≤ aD.rho n (h • c i) p ↔
     ∃ l : ↥(cD : Finset (S i → ℝ)),
       t ≤ aF.form (data S c n) (h,⟨i,l⟩) p.coeff := by
 obtain ⟨l,he,hm⟩ := Eb S c n hi hc h i p hp
 exact ⟨fun hh => ⟨l,he ▸ hh⟩,fun ⟨l',hh⟩ => hh.trans (hm l')⟩
lemma FU (hi : ∀ h : H, Isometry (fun y : Y => h • y))
   (hc : ∀ i, (c i).coeff.support ⊆ S i) (h : H) (i : C)
   (p : aD Y) (hp : (h⁻¹ • p).coeff.support ⊆ S i) (t : ℝ) :
   aD.rho n (h • c i) p = t ↔
     (∀ l : ↥(cD : Finset (S i → ℝ)),
       aF.form (data S c n) (h,⟨i,l⟩) p.coeff ≤ t) ∧
     ∃ l : ↥(cD : Finset (S i → ℝ)),
       aF.form (data S c n) (h,⟨i,l⟩) p.coeff = t := by
 obtain ⟨l,he,hm⟩ := Eb S c n hi hc h i p hp
 constructor
 · intro hh
   exact ⟨fun l' => hh ▸ hm l',l,he.symm.trans hh⟩
 · rintro ⟨hle,l',hlt⟩
   exact le_antisymm (he ▸ hle l) (hlt ▸ hm l')
end aE.Sparse.bY
namespace aE.Sparse.aF
open Set Finset
open scoped aE.Sparse
variable {H Y I X : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y] [Fintype I]
variable (d : Data I Y) {t : ℝ} (ht : 0 < t)
def cuts : Cuts.eW (Y →₀ ℝ) (H × I) where
 form := form d
 level := fun _ => t
 positive := fun _ => ht
 relevant := relevant d
 vanish := Nr d
lemma Rh {K L : Geometry.SimplicialComplex ℝ (Y →₀ ℝ)} (k : H)
   (hKL : ∀ s ∈ K.faces, s.map (push k).toEmbedding ∈ L.faces)
   {s : Finset (Y →₀ ℝ)} (hs : s ∈ ((cuts (H := H) d ht).onComplex K).globalComplex.faces) :
   s.map (push k).toEmbedding ∈ ((cuts (H := H) d ht).onComplex L).globalComplex.faces := by
 apply Cuts.g8.ND ((cuts (H := H) d ht).onComplex K)
   ((cuts (H := H) d ht).onComplex L) (push k).toLinearMap (push k).injective hKL
   (fun u _ => K3 d k u) _ _ hs
 · intro u _ j
   exact MW d k u j
 · intros
   rfl
variable [TopologicalSpace X] [MulAction H X]
def Equivariant {K : Geometry.SimplicialComplex ℝ (Y →₀ ℝ)}
   (T : Cuts.dV X K) : Prop :=
 ∀ (k : H) (x : X) s, s ∈ (T.val x).complex.faces →
   s.map (push k).toEmbedding ∈ (T.val (k • x)).complex.faces
lemma qo {K : Geometry.SimplicialComplex ℝ (Y →₀ ℝ)}
   (T : Cuts.dV X K) (hT : Equivariant (H := H) T) :
   Equivariant (H := H) ((cuts (H := H) d ht).refineFamily T) := by
 intro k x s hs
 exact Rh d ht k (hT k x) hs
end aE.Sparse.aF
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE
namespace Sparse
open Set
variable {H V I : Type*} [Group H] [PseudoMetricSpace V] [MulAction H V]
lemma CQ {Q : Set V} (hQ : IsCompact Q) {r : ℝ} (hr : 0 < r) :
   ∃ C : Finset V, (C : Set V) ⊆ Q ∧ ∀ x ∈ Q, ∃ c ∈ C, dist x c < r := by
 classical
 obtain ⟨C,hC,hfin,hcov⟩ := hQ.elim_finite_subcover_image
   (b := Q) (c := fun c => Metric.ball c r) (fun _ _ => Metric.isOpen_ball) (by
     intro x hx
     exact Set.mem_iUnion₂.mpr ⟨x,hx,by simpa using hr⟩)
 refine ⟨hfin.toFinset,by simpa using hC,?_⟩
 intro x hx
 obtain ⟨c,hc,hxc⟩ := Set.mem_iUnion₂.mp (hcov hx)
 exact ⟨c,by simpa using hc,hxc⟩
theorem AY (S : Set V) (P : I → Set V) (F : Finset I)
   (hcompact : ∀ i ∈ F, IsCompact (P i)) (hPS : ∀ i ∈ F, P i ⊆ S)
   (hcover : ∀ x ∈ S, ∃ h : H, ∃ i ∈ F, ∃ y ∈ P i, h • y = x)
   (hisom : ∀ h : H, Isometry (fun x : V => h • x)) {r : ℝ} (hr : 0 < r) :
   ∃ C : Finset V, (C : Set V) ⊆ S ∧
     ∀ x ∈ S, ∃ h : H, ∃ c ∈ C, dist x (h • c) < r := by
 have hQ : IsCompact (⋃ i ∈ F, P i) := F.finite_toSet.isCompact_biUnion hcompact
 obtain ⟨C,hC,hcov⟩ := CQ hQ hr
 refine ⟨C,?_,?_⟩
 · intro c hc
   obtain ⟨i,hi,hci⟩ := Set.mem_iUnion₂.mp (hC hc)
   exact hPS i hi hci
 · intro x hx
   obtain ⟨h,i,hi,y,hy,rfl⟩ := hcover x hx
   obtain ⟨c,hc,hyc⟩ := hcov y (Set.mem_iUnion₂.mpr ⟨i,hi,hy⟩)
   exact ⟨h,c,hc,by simpa only [(hisom h).dist_eq] using hyc⟩
end Sparse
namespace Sparse.aR
open Set Finset
open scoped aE.Sparse Classical
variable {Y : Type*} [DecidableEq Y]
lemma DJ (K : PreAbstractSimplicialComplex Y)
   (v : (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
   ∃ p : aD Y, p.coeff = v.val ∧ p.coeff.support ∈ K.faces := by
 exact (show v.val ∈ {w | ∃ p : aD Y, p.coeff=w ∧ p.coeff.support ∈ K.faces} from
   (jE K) ▸ v.property)
def cE (K : PreAbstractSimplicialComplex Y)
   (v : (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) : aD Y :=
 Classical.choose (DJ K v)
lemma bT (K : PreAbstractSimplicialComplex Y)
   (v : (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
   (cE K v).coeff = v.val :=
 (Classical.choose_spec (DJ K v)).1
lemma cV (K : PreAbstractSimplicialComplex Y)
   (v : (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
   (cE K v).coeff.support ∈ K.faces :=
 (Classical.choose_spec (DJ K v)).2
def M6 (K : PreAbstractSimplicialComplex Y) (W : Finset Y) : Set (Y →₀ ℝ) :=
 {v | v ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space ∧ v.support ⊆ W}
lemma K8 (K : PreAbstractSimplicialComplex Y) (W : Finset Y) :
   Cuts.tM (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) (M6 K W) := by
 intro v hv
 obtain ⟨p,hp,hpK⟩ := (jE K) ▸ hv.1
 subst v
 refine ⟨p.coeff.support.image (fun y => Finsupp.single y (1:ℝ)),
   ⟨p.coeff.support,hpK,rfl⟩,?_,?_⟩
 · rw [Finset.coe_image,p.mem_geometric_simplex]
 · intro w hw
   have hw' := hw
   rw [Finset.coe_image,cw] at hw'
   exact ⟨(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space
     ⟨p.coeff.support,hpK,rfl⟩ hw,hw'.2.2.trans hv.2⟩
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite]
def g5 (c : aD Y) (n : ℕ) (R : ℝ) : Finset Y :=
 c.coeff.support ∪ c.coeff.support.biUnion
   (neighborhood Γ (⌊R * Real.sqrt (n : ℝ)⌋₊+n))
lemma nY (c : aD Y) (n : ℕ) (R : ℝ) :
   c.coeff.support ⊆ g5 Γ c n R := Finset.subset_union_left
lemma vY (hΓ : Γ.Connected) {n : ℕ} (hn : 0 < n)
   (K : PreAbstractSimplicialComplex Y)
   (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
     (Γ.induce (σ : Set Y)).Connected)
   (c p : aD Y) (hp : p.coeff.support ∈ K.faces)
   {R : ℝ} (hR : 0 ≤ R)
   (hball : @aD.rho Y (bC Γ hΓ).toPseudoMetricSpace n c p ≤ R) :
   p.coeff.support ⊆ g5 Γ c n R := by
 obtain ⟨σ,_,hs,hcard,hconn⟩ := hK _ hp
 exact hs.trans ((kL Γ hΓ hn c p σ hcard hconn hs R hR hball).trans
   Finset.subset_union_right)
def qg (K : PreAbstractSimplicialComplex Y) (n : ℕ) : Set (Finset Y) :=
 {s | s ∈ K.faces ∧ s.card=n+1}
lemma qC (K : PreAbstractSimplicialComplex Y) (n : ℕ)
   (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1) :
   (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space =
     jR (qg K n) := by
 ext v
 rw [jE]
 constructor
 · rintro ⟨p,rfl,hp⟩
   obtain ⟨σ,hσ,hs,hcard⟩ := hK _ hp
   exact Set.mem_iUnion₂.mpr ⟨σ,⟨hσ,hcard⟩,p.nonneg,by simpa using p.total,hs⟩
 · intro hv
   obtain ⟨σ,hσ,hv⟩ := Set.mem_iUnion₂.mp hv
   rw [Ck] at hv
   obtain ⟨p,rfl,hp⟩ := hv
   exact ⟨p,rfl,(K.isRelLowerSet_faces hσ.1).2 hp p.coeff_support_nonempty⟩
lemma zW (hΓ : Γ.Connected) {n : ℕ} (hn : 0 < n)
   (K : PreAbstractSimplicialComplex Y)
   (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1)
   (hconn : ∀ σ ∈ qg K n, (Γ.induce (σ : Set Y)).Connected) :
   letI := bC Γ hΓ
   letI := aD.k7 n hn (gG Γ hΓ)
   Continuous (cE K) := by
 let := bC Γ hΓ
 let := aD.k7 n hn (gG Γ hΓ)
 let e : (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space →
     jR (qg K n) := fun v =>
   ⟨v.val,(qC K n hK) ▸ v.property⟩
 have he : Continuous e := continuous_subtype_val.subtype_mk _
 have hc := (zL Γ hΓ hn (qg K n)
   (fun σ hσ => ⟨hσ.2,hconn σ hσ⟩)).comp he
 convert hc using 1
 funext v
 apply aD.z5
 exact bT K v
def aV (hΓ : Γ.Connected) (K : PreAbstractSimplicialComplex Y)
   (n : ℕ) (c : aD Y) (v : Y →₀ ℝ) : ℝ :=
 if hv : v ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space then
   @aD.rho Y (bC Γ hΓ).toPseudoMetricSpace n c (cE K ⟨v,hv⟩)
 else 0
omit [Γ.LocallyFinite] in
lemma d7 (hΓ : Γ.Connected) (K : PreAbstractSimplicialComplex Y)
   (n : ℕ) (c p : aD Y) (hp : p.coeff.support ∈ K.faces) :
   aV Γ hΓ K n c p.coeff =
     @aD.rho Y (bC Γ hΓ).toPseudoMetricSpace n c p := by
 have hv : p.coeff ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := by
   rw [jE]
   exact ⟨p,rfl,hp⟩
 simp only [aV,dite_eq_left hv]
 congr 1
 apply aD.z5
 exact bT K ⟨p.coeff,hv⟩
lemma lA (hΓ : Γ.Connected) {n : ℕ} (hn : 0 < n)
   (K : PreAbstractSimplicialComplex Y)
   (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1)
   (hconn : ∀ σ ∈ qg K n, (Γ.induce (σ : Set Y)).Connected)
   (c : aD Y) :
   ContinuousOn (aV Γ hΓ K n c)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := by
 let := bC Γ hΓ
 let := aD.k7 n hn (gG Γ hΓ)
 apply continuousOn_iff_continuous_domRestrict.mpr
 have hc := (continuous_const (y := c)).dist (zW Γ hΓ hn K hK hconn)
 convert hc using 1
 funext v
 change aV Γ hΓ K n c v.val = _
 simp only [aV,dite_eq_left v.property]
 rfl
end Sparse.aR
namespace Sparse.bY
open Set Finset
open scoped aE.Sparse Classical
variable {H Y C : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [MetricSpace Y]
variable (S : C → Finset Y) (c : C → aD Y) (n : ℕ)
def branches (h : H) (i : C) : Finset (H × Index S) :=
 Finset.univ.image (fun l : ↥(cD : Finset (S i → ℝ)) => (h,⟨i,l⟩))
omit [Group H] [MulAction H Y] [DecidableEq Y] in
lemma oK (h : H) (i : C) (j : H × Index S) :
   j ∈ branches S h i ↔ ∃ l : ↥(cD : Finset (S i → ℝ)), j=(h,⟨i,l⟩) := by
 simp [branches,eq_comm]
omit [DecidableEq Y] [MetricSpace Y] in
lemma pQ (h : H) (p : aD Y) (W : Finset Y) :
   (h⁻¹ • p).coeff.support ⊆ W ↔
     p.coeff.support ⊆ W.map (MulAction.toPerm h).toEmbedding := by
 have hh : p.coeff.support = (h⁻¹ • p).coeff.support.map (MulAction.toPerm h).toEmbedding := by
   rw [← jf,smul_inv_smul]
 rw [hh,Finset.map_subset_map]
def fq (K : PreAbstractSimplicialComplex Y) (h : H) (i : C) : Set (Y →₀ ℝ) :=
 aR.M6 K ((S i).map (MulAction.toPerm h).toEmbedding)
omit [MetricSpace Y] in
lemma n8 (K : PreAbstractSimplicialComplex Y) (h : H) (i : C) :
   Cuts.tM (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
     (fq S K h i) := aR.K8 _ _
omit [MetricSpace Y] in
lemma jX (K : PreAbstractSimplicialComplex Y) (h : H) (i : C)
   (p : aD Y) :
   p.coeff ∈ fq S K h i ↔
     p.coeff ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space ∧
       (h⁻¹ • p).coeff.support ⊆ S i := by
 exact and_congr_right fun _ => (pQ h p (S i)).symm
variable [IsCancelSMul H Y] [Fintype C]
lemma Fy (hi : ∀ h : H, Isometry (fun y : Y => h • y))
   (hc : ∀ i, (c i).coeff.support ⊆ S i)
   (K : PreAbstractSimplicialComplex Y) (h : H) (i : C) (p : aD Y)
   {t : ℝ} (ht : 0<t) :
   p.coeff ∈ ((aF.cuts (H := H) (data S c n) ht).spherePatch
       (fq S K h i) (branches S h i)) ↔
     p.coeff ∈ fq S K h i ∧ aD.rho n (h • c i) p=t := by
 change (p.coeff ∈ fq S K h i ∧
     ∀ j ∈ branches S h i, aF.form (data S c n) j p.coeff ≤ t) ∧
     (∃ j ∈ branches S h i, aF.form (data S c n) j p.coeff=t) ↔ _
 constructor
 · rintro ⟨⟨hp,hle⟩,j,hj,he⟩
   obtain ⟨l,rfl⟩ := (oK S h i j).mp hj
   refine ⟨hp,(FU S c n hi hc h i p ((jX S K h i p).mp hp).2 t).mpr ?_⟩
   exact ⟨fun l' => hle _ ((oK S h i _).mpr ⟨l',rfl⟩),l,he⟩
 · rintro ⟨hp,he⟩
   obtain ⟨hle,l,hl⟩ := (FU S c n hi hc h i p
     ((jX S K h i p).mp hp).2 t).mp he
   refine ⟨⟨hp,?_⟩,(h,⟨i,l⟩),(oK S h i _).mpr ⟨l,rfl⟩,hl⟩
   intro j hj
   obtain ⟨l',rfl⟩ := (oK S h i j).mp hj
   exact hle l'
end Sparse.bY
namespace Sparse.aR
open Set Finset
open scoped aE.Sparse Classical
section
variable {H Y C : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
 [DecidableEq Y] [Fintype C]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable [mY : MetricSpace Y] (hm : mY = bC Γ hΓ)
variable {n : ℕ} (hn : 0<n) (K : PreAbstractSimplicialComplex Y)
variable (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
variable (hi : ∀ h : H, Isometry (fun y : Y => h • y))
include hn hK hact hi hm
omit [IsCancelSMul H Y] [Fintype C] in
lemma xP (c : C → aD Y) (h : H) (i : C)
   (p : aD Y) (hp : p.coeff.support ∈ K.faces)
   {R : ℝ} (hR : 0≤R) (hball : aD.rho n (h • c i) p ≤ R) :
   (h⁻¹ • p).coeff.support ⊆ g5 Γ (c i) n R := by
 subst mY
 let := bC Γ hΓ
 have hp' : (h⁻¹ • p).coeff.support ∈ K.faces := by
   rw [jf]
   exact hact h⁻¹ _ hp
 apply vY Γ hΓ hn K hK _ _ hp' hR
 have he := kM hi h⁻¹ n (h • c i) p
 rw [inv_smul_smul] at he
 rw [he]
 exact hball
lemma wB (c : C → aD Y) (h : H) (i : C)
   {R t : ℝ} (hR : 0≤R) (ht : 0<t) (htR : t≤R) :
   let S := fun i => g5 Γ (c i) n R
   (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space ∩
       {v | aV Γ hΓ K n (h • c i) v=t} =
     (aF.cuts (H := H) (bY.data S c n) ht).spherePatch
       (bY.fq S K h i) (bY.branches S h i) := by
 subst mY
 let := bC Γ hΓ
 let S := fun i => g5 Γ (c i) n R
 ext v
 constructor
 · rintro ⟨hv,he⟩
   change aV Γ hΓ K n (h • c i) v = t at he
   let p := cE K ⟨v,hv⟩
   have hp : p.coeff = v := bT K _
   have hpK := cV K ⟨v,hv⟩
   have he' : aD.rho n (h • c i) p=t := by
     rw [← hp,d7 Γ hΓ K n _ p hpK] at he
     exact he
   rw [← hp]
   apply (bY.Fy S c n hi (fun i => nY Γ (c i) n R) K h i p ht).mpr
   refine ⟨(bY.jX S K h i p).mpr ⟨hp.symm ▸ hv,?_⟩,he'⟩
   exact xP Γ hΓ rfl hn K hK hact hi c h i p hpK hR (he' ▸ htR)
 · intro hv
   have hvK : v ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := hv.1.1.1
   let p := cE K ⟨v,hvK⟩
   have hp : p.coeff=v := bT K _
   rw [← hp] at hv ⊢
   obtain ⟨_,he⟩ := (bY.Fy S c n hi
     (fun i => nY Γ (c i) n R) K h i p ht).mp hv
   refine ⟨hp.symm ▸ hvK,?_⟩
   change aV Γ hΓ K n (h • c i) p.coeff = t
   rw [d7 Γ hΓ K n _ p (cV K ⟨v,hvK⟩)]
   exact he
end
section
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable [mY : MetricSpace Y] (hm : mY = bC Γ hΓ)
variable {n : ℕ} (hn : 0<n) (K : PreAbstractSimplicialComplex Y)
def aW (n : ℕ) (p q : Y →₀ ℝ) : ℝ :=
 if hp : p ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space then
   if hq : q ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space then
     @aD.rho Y (bC Γ hΓ).toPseudoMetricSpace n
       (cE K ⟨p,hp⟩) (cE K ⟨q,hq⟩)
   else 0
 else 0
omit [Γ.LocallyFinite] [MetricSpace Y] in
lemma Ds (n : ℕ) (p q : aD Y)
   (hp : p.coeff.support ∈ K.faces) (hq : q.coeff.support ∈ K.faces) :
   aW Γ hΓ K n p.coeff q.coeff =
     @aD.rho Y (bC Γ hΓ).toPseudoMetricSpace n p q := by
 have hp' : p.coeff ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
   (jE K).symm ▸ ⟨p,rfl,hp⟩
 have hq' : q.coeff ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
   (jE K).symm ▸ ⟨q,rfl,hq⟩
 simp only [aW,dite_eq_left hp',dite_eq_left hq']
 congr 1 <;> apply aD.z5 <;> exact bT K _
omit [Γ.LocallyFinite] [MetricSpace Y] in
lemma lK (n : ℕ) (c : aD Y)
   (p : Y →₀ ℝ) (hp : p ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space)
   (q : Y →₀ ℝ) (hq : q ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
   aW Γ hΓ K n p q ≤ aV Γ hΓ K n c p +
     aV Γ hΓ K n c q := by
 let := bC Γ hΓ
 simp only [aW,aV,dite_eq_left hp,dite_eq_left hq]
 exact (aD.L7 n _ c _).trans_eq (by rw [aD.Kh n _ c])
omit [DecidableEq Y] [Γ.LocallyFinite] in
include hm hn in
lemma Dp
   (hi : ∀ h : H, Isometry (fun y : Y => h • y))
   (F : Finset (Finset Y)) (hF : ∀ s ∈ F, s ∈ K.faces)
   (hrep : ∀ s ∈ K.faces, ∃ h : H, ∃ τ ∈ F, s = τ.map (MulAction.toPerm h).toEmbedding)
   {r : ℝ} (hr : 0<r) :
   ∃ C : Finset (aD Y), (∀ c ∈ C, c.coeff.support ∈ K.faces) ∧
     ∀ p : aD Y, p.coeff.support ∈ K.faces →
       ∃ h : H, ∃ c ∈ C, aD.rho n p (h • c) < r := by
 subst mY
 let := bC Γ hΓ
 let := aD.k7 n hn (gG Γ hΓ)
 let S : Set (aD Y) := {p | p.coeff.support ∈ K.faces}
 let P : Finset Y → Set (aD Y) := fun s => {p | p.coeff.support ⊆ s}
 obtain ⟨C,hC,hcov⟩ := AY (H := H) S P F
   (fun s _ => oA s n hn (gG Γ hΓ))
   (fun s hs p hp => (K.isRelLowerSet_faces (hF s hs)).2 hp p.coeff_support_nonempty)
   (by
     intro p hp
     obtain ⟨h,τ,hτ,he⟩ := hrep p.coeff.support hp
     refine ⟨h,τ,hτ,h⁻¹ • p,?_,smul_inv_smul h p⟩
     change (h⁻¹ • p).coeff.support ⊆ τ
     rw [bY.pQ]
     exact he.subset)
   (fun h => Isometry.of_dist_eq (fun p q => kM hi h n p q)) hr
 exact ⟨C,hC,hcov⟩
end
variable {H Y : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
variable (K : PreAbstractSimplicialComplex Y)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
include hact in
lemma C9 (h : H) (v : Y →₀ ℝ)
   (hv : v ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
   aF.push h v ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := by
 obtain ⟨p,rfl,hp⟩ := (jE K) ▸ hv
 rw [bY.KY,jE]
 refine ⟨h • p,rfl,?_⟩
 rw [jf]
 exact hact h _ hp
include hact in
lemma nI (Γ : SimpleGraph Y) (hΓ : Γ.Connected)
   (hi : ∀ h : H, @Isometry Y Y (bC Γ hΓ).toPseudoEMetricSpace
     (bC Γ hΓ).toPseudoEMetricSpace (fun y => h • y))
   (n : ℕ) (h : H) (c : aD Y) (v : Y →₀ ℝ)
   (hv : v ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
   aV Γ hΓ K n (h • c) (aF.push h v) =
     aV Γ hΓ K n c v := by
 let := bC Γ hΓ
 obtain ⟨p,rfl,hp⟩ := (jE K) ▸ hv
 have hhp : (h • p).coeff.support ∈ K.faces := by
   rw [jf]
   exact hact h _ hp
 rw [bY.KY,d7 Γ hΓ K n _ _ hhp,
   d7 Γ hΓ K n _ _ hp]
 exact kM hi h n c p
end Sparse.aR
namespace Sparse.aF
open scoped aE.Sparse
variable {H Y X : Type*} [Group H] [MulAction H Y] [TopologicalSpace X] [MulAction H X]
def i6 {K : Geometry.SimplicialComplex ℝ (Y →₀ ℝ)}
   {T : Cuts.dV X K} (P : Cuts.i7 T) : Prop :=
 ∀ (k : H) (x : X) v, v ∈ P.val x → push k v ∈ P.val (k • x)
end Sparse.aF
end aE
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE
namespace Sparse.aR
open Set Finset
open scoped aE.Sparse Classical
section
variable {H Y C X : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
 [Countable H] [Countable Y] [DecidableEq Y] [Fintype C]
 [TopologicalSpace X] [CompactSpace X] [MulAction H X]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable [mY : MetricSpace Y] (hm : mY = bC Γ hΓ)
variable {n : ℕ} (hn : 0<n) (K : PreAbstractSimplicialComplex Y)
variable (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
variable (hi : ∀ h : H, Isometry (fun y : Y => h • y))
omit [Group H] [MulAction H Y] [IsCancelSMul H Y] [Countable H] [Fintype C]
   [TopologicalSpace X] [CompactSpace X] [MulAction H X]
   [Γ.LocallyFinite] [MetricSpace Y] in
lemma Dq :
   (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces.Countable := by
 change (Finset.image (fun y => Finsupp.single y (1:ℝ)) '' K.faces).Countable
 exact (Set.to_countable K.faces).image _
include hm hn hK hact hi in
theorem vV
   (T : Cuts.dV X (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (P : Cuts.i7 T) (hT : aF.Equivariant (H := H) T)
   (hP : aF.i6 (H := H) P)
   (c : C → aD Y) {R : ℝ} (hR : 0<R)
   (hcover : ∀ p : aD Y, p.coeff.support ∈ K.faces →
     ∃ h : H, ∃ i : C, aD.rho n p (h • c i) < R/2) :
   ∃ A : Cuts.k3 (aW Γ hΓ K n) R T P,
     aF.Equivariant (H := H) A.next ∧
     aF.i6 (H := H) A.zero := by
 subst mY
 let := bC Γ hΓ
 let S := fun i => g5 Γ (c i) n R
 let d := bY.data S c n
 obtain ⟨t,ht,hgen⟩ := T.exists_generic_level (Dq K)
   (fun j : H × bY.Index S => aF.form d j) (by linarith : R/2<R)
 have ht0 : 0<t := lt_trans (by linarith) ht.1
 let D := aF.cuts (H := H) d ht0
 let A : Cuts.k3 (aW Γ hΓ K n) R T P := by
   refine D.sphereStep T P (aW Γ hΓ K n) R t
     (fun i : H × C => aV Γ hΓ K n (i.1 • c i.2))
     (fun i : H × C => bY.fq S K i.1 i.2)
     (fun i : H × C => bY.branches S i.1 i.2)
     (fun i => bY.n8 S K i.1 i.2)
     (fun i => wB Γ hΓ rfl hn K hK hact hi c i.1 i.2 hR.le ht0 ht.2.le)
     (fun _ => rfl) ?_ ?_ ?_ ?_ ht.2.le
   · intro x F hF j
     obtain ⟨v,hv⟩ := (T.val x).complex.nonempty_of_mem_faces hF
     exact ⟨v,hv,hgen x F hF j v hv⟩
   · intro i
     apply lA Γ hΓ hn K
       (fun s hs => by obtain ⟨σ,hσ,hsσ,hcard,_⟩ := hK s hs; exact ⟨σ,hσ,hsσ,hcard⟩)
     intro σ hσ
     obtain ⟨τ,_,hστ,hτ,hconn⟩ := hK σ hσ.1
     have hσcard : σ.card=n+1 := hσ.2
     have he : σ=τ := Finset.eq_of_subset_of_card_le hστ (by omega)
     rw [he]
     exact hconn
   · intro v hv
     let p := cE K ⟨v,hv⟩
     obtain ⟨h,i,hpi⟩ := hcover p (cV K ⟨v,hv⟩)
     refine ⟨(h,i),?_⟩
     change aV Γ hΓ K n (h • c i) v < t
     have he : p.coeff = v := bT K ⟨v,hv⟩
     rw [← he, d7 Γ hΓ K n _ _ (cV K ⟨v,hv⟩)]
     rw [aD.Kh n (h • c i) p]
     exact hpi.trans ht.1
   · intro i p hp q hq
     exact lK Γ hΓ K n (i.1 • c i.2) p hp q hq
 refine ⟨A,aF.qo d ht0 T hT,?_⟩
 intro k x v hv
 change aF.push k v ∈ P.val (k • x) ∩
   ⋃ i : H × C, D.spherePatch (bY.fq S K i.1 i.2)
     (bY.branches S i.1 i.2)
 have hv' : v ∈ P.val x ∩
   ⋃ i : H × C, D.spherePatch (bY.fq S K i.1 i.2)
     (bY.branches S i.1 i.2) := hv
 obtain ⟨hPv,hv''⟩ := hv'
 obtain ⟨i,hi'⟩ := Set.mem_iUnion.mp hv''
 have hsp (j : H × C) := wB Γ hΓ rfl hn K hK hact hi c
   j.1 j.2 hR.le ht0 ht.2.le
 have hvK := (hsp i).symm ▸ hi'
 refine ⟨hP k x v hPv,Set.mem_iUnion.mpr ⟨(k*i.1,i.2),?_⟩⟩
 rw [← hsp (k*i.1,i.2)]
 refine ⟨C9 K hact k v hvK.1,?_⟩
 change aV Γ hΓ K n ((k*i.1) • c i.2) (aF.push k v) = t
 rw [mul_smul,nI K hact Γ hΓ hi n k (i.1 • c i.2) v hvK.1]
 exact hvK.2
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
 [Countable H] [Countable Y] [DecidableEq Y]
 [TopologicalSpace X] [CompactSpace X] [MulAction H X]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable [mY : MetricSpace Y] (hm : mY = bC Γ hΓ)
variable {n : ℕ} (hn : 0<n) (K : PreAbstractSimplicialComplex Y)
variable (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
variable (hi : ∀ h : H, Isometry (fun y : Y => h • y))
include hm hn hK hact hi in
theorem JH
   (F : Finset (Finset Y)) (hF : ∀ s ∈ F, s ∈ K.faces)
   (hrep : ∀ s ∈ K.faces, ∃ h : H, ∃ τ ∈ F, s = τ.map (MulAction.toPerm h).toEmbedding)
   (T : Cuts.dV X (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (P : Cuts.i7 T) (hT : aF.Equivariant (H := H) T)
   (hP : aF.i6 (H := H) P)
   {R : ℝ} (hR : 0<R) :
   ∃ A : Cuts.k3 (aW Γ hΓ K n) R T P,
     aF.Equivariant (H := H) A.next ∧
     aF.i6 (H := H) A.zero := by
 obtain ⟨C,_,hcov⟩ := Dp Γ hΓ hm hn K hi F hF hrep
   (by linarith : 0 < R/2)
 exact vV Γ hΓ hm hn K hK hact hi T P hT hP
   (fun c : C => c.val) hR (by
     intro p hp
     obtain ⟨h,c,hc,hd⟩ := hcov p hp
     exact ⟨h,⟨c,hc⟩,hd⟩)
end Sparse.aR
namespace Sparse.aF
open Set Finset
variable {H Y X : Type*} [Group H] [MulAction H Y] [TopologicalSpace X] [MulAction H X]
structure cO (K : Geometry.SimplicialComplex ℝ (Y →₀ ℝ)) where
 T : Cuts.dV X K
 P : Cuts.i7 T
 equivariant : Equivariant (H := H) T
 jP : i6 (H := H) P
structure bF (K : Geometry.SimplicialComplex ℝ (Y →₀ ℝ))
   (ρ : (Y →₀ ℝ) → (Y →₀ ℝ) → ℝ) (R : ℝ) (n : ℕ) where
 pair : ℕ → cO (H := H) (X := X) K
 top : ∀ x, ((pair n).T.val x).complex = K
 zX : ∀ x, (pair n).P.val x = K.space
 finer : ∀ i, i < n → ∀ x,
   Cuts.Pw (((pair i).T.val x).complex) (((pair (i+1)).T.val x).complex)
 nested : ∀ i, i < n → ∀ x, (pair i).P.val x ⊆ (pair (i+1)).P.val x
 drop : ∀ i, i < n → ∀ x,
   Cuts.BL (((pair (i+1)).T.val x).complex) (((pair i).T.val x).complex)
     ((pair (i+1)).P.val x) ((pair i).P.val x)
 diameter : ∀ i, i < n → ∀ x,
   Cuts.Ci ρ ((pair (i+1)).P.val x \ (pair i).P.val x) (2*R)
end Sparse.aF
namespace Sparse.aR
open Set Finset
open scoped aE.Sparse Classical
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X]
variable (K : PreAbstractSimplicialComplex Y)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
include hact in
lemma KR (h : H) (s : Finset (Y →₀ ℝ))
   (hs : s ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces) :
   s.map (aF.push h).toEmbedding ∈
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces := by
 obtain ⟨t,ht,rfl⟩ := hs
 refine ⟨t.map (MulAction.toPerm h).toEmbedding,hact h t ht,?_⟩
 simp only [Finset.map_eq_image,Finset.image_image]
 congr 1
 funext y
 exact (Finsupp.domLCongr_single (R := ℝ) (MulAction.toPerm h) y (1 : ℝ)).symm
def MJ
   (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces) :
   aF.cO (H := H) (X := X)
   (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) where
 T := {
   val := fun _ => Cuts.Subdivision.original _
   qM := fun _ _ => IsLocallyConstant.of_constant _ (fun _ _ => rfl) }
 P := {
   val := fun _ => (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space
   marked := fun _ => Cuts.O4 _
   qM := fun _ _ => IsLocallyConstant.of_constant _ (fun _ _ => rfl) }
 equivariant := fun h _ s hs => KR K hact h s hs
 jP := fun h _ v hv => C9 K hact h v hv
variable [IsCancelSMul H Y] [Countable H] [Countable Y] [CompactSpace X]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable [mY : MetricSpace Y] (hm : mY = bC Γ hΓ)
variable {n : ℕ} (hn : 0<n)
variable (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
variable (hi : ∀ h : H, Isometry (fun y : Y => h • y))
end Sparse.aR
end aE
end
end OAI
end
section
namespace OAI
namespace aE.Sparse
open MeasureTheory Set
open scoped ENNReal
def jN (n : ℕ) : Set (Fin n → ℝ) :=
 {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}
def oC (n : ℕ) : Set (Fin n → ℝ) := {x | ∑ i, |x i| ≤ 1}
def zE {n : ℕ} (ε : Fin n → Bool) (x : Fin n → ℝ) : Fin n → ℝ :=
 fun i => if ε i then x i else -x i
def lZ {n : ℕ} (ε : Fin n → Bool) : Set (Fin n → ℝ) :=
 zE ε ⁻¹' jN n
lemma iO (n : ℕ) :
   MeasurableSet (jN n) := by
 change MeasurableSet ({x : Fin n → ℝ | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i ≤ 1})
 apply MeasurableSet.inter
 · simp only [ofPred_forall]
   exact MeasurableSet.iInter fun i =>
     (show MeasurableSet {x : Fin n → ℝ | 0 ≤ x i} from
       measurableSet_le measurable_const (measurable_pi_apply i))
 · exact measurableSet_le (by fun_prop) measurable_const
lemma m7 {n : ℕ} (ε : Fin n → Bool) :
   MeasurePreserving (zE ε) := by
 unfold zE
 apply volume_preserving_pi (f := fun i t => if ε i then t else -t)
 intro i
 cases h : ε i
 · simpa only [h, Bool.false_eq_true, ↓reduceIte] using
     (Measure.measurePreserving_neg (volume : Measure ℝ))
 · simp only [↓reduceIte]
   exact MeasurePreserving.id (volume : Measure ℝ)
lemma Cu {n : ℕ} (ε : Fin n → Bool) :
   MeasurableSet (lZ ε) :=
 (m7 ε).measurable (iO n)
lemma MO {n : ℕ} (ε : Fin n → Bool) :
   volume (lZ ε) = volume (jN n) :=
 (m7 ε).measure_preimage
   (iO n).nullMeasurableSet
lemma pN {n : ℕ} (ε : Fin n → Bool) (x : Fin n → ℝ) :
   x ∈ lZ ε ↔
     (∀ i, if ε i then 0 ≤ x i else x i ≤ 0) ∧ x ∈ oC n := by
 change ((∀ i, 0 ≤ if ε i then x i else -x i) ∧
   ∑ i, (if ε i then x i else -x i) ≤ 1) ↔ _
 have hcond : (∀ i, 0 ≤ if ε i then x i else -x i) ↔
     (∀ i, if ε i then 0 ≤ x i else x i ≤ 0) := by
   apply forall_congr'
   intro i
   cases ε i <;> simp
 rw [hcond]
 constructor
 · rintro ⟨h,hx⟩
   refine ⟨h,?_⟩
   change ∑ i, |x i| ≤ 1
   convert hx using 1
   apply Finset.sum_congr rfl
   intro i _
   have hi := h i
   cases he : ε i <;> simp only [he, ↓reduceIte] at hi ⊢
   · exact abs_of_nonpos hi
   · exact abs_of_nonneg hi
 · rintro ⟨h,hx⟩
   refine ⟨h,?_⟩
   change ∑ i, |x i| ≤ 1 at hx
   convert hx using 1
   apply Finset.sum_congr rfl
   intro i _
   have hi := h i
   cases he : ε i <;> simp only [he, ↓reduceIte] at hi ⊢
   · exact (abs_of_nonpos hi).symm
   · exact (abs_of_nonneg hi).symm
lemma Ny (n : ℕ) :
   (⋃ ε : Fin n → Bool, lZ ε) = oC n := by
 classical
 ext x
 simp only [mem_iUnion,pN]
 constructor
 · rintro ⟨ε,_,hx⟩
   exact hx
 · intro hx
   refine ⟨fun i => decide (0 ≤ x i),?_,hx⟩
   intro i
   by_cases hi : 0 ≤ x i
   · simp [hi]
   · simp [hi, (not_le.mp hi).le]
lemma G8 {n : ℕ} :
   Pairwise (fun ε η : Fin n → Bool =>
     AEDisjoint (volume : Measure (Fin n → ℝ)) (lZ ε) (lZ η)) := by
 intro ε η hne
 obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
 change volume (lZ ε ∩ lZ η) = 0
 apply measure_mono_null (t := {x | x i = 0})
 · intro x hx
   have hε := ((pN ε x).mp hx.1).1 i
   have hη := ((pN η x).mp hx.2).1 i
   cases he : ε i <;> cases hh : η i <;> simp_all <;> linarith
 · exact Measure.pi_hyperplane (fun _ : Fin n => (volume : Measure ℝ)) i 0
lemma Jj (n : ℕ) :
   volume (oC n) = ENNReal.ofReal ((2 : ℝ)^n / n.factorial) := by
 cases n with
 | zero =>
   have he : oC 0 = Set.univ := by ext x; simp [oC]
   rw [he, Measure.volume_pi_eq_dirac (fun i : Fin 0 => Fin.elim0 i)]
   simp
 | succ n =>
   have h := volume_sum_rpow_le (Fin (n+1)) (p := 1) (by norm_num) 1
   norm_num only [div_one, Real.rpow_one, Fintype.card_fin, ENNReal.ofReal_one,
     one_pow,one_mul] at h
   rw [Real.Gamma_two, mul_one, Real.Gamma_nat_eq_factorial] at h
   exact h
theorem AO (n : ℕ) :
   volume (jN n) = ENNReal.ofReal (1 / (n.factorial : ℝ)) := by
 have hsum := measure_iUnion₀ (G8 (n := n))
   (fun ε => (Cu ε).nullMeasurableSet)
 rw [Ny, Jj] at hsum
 simp only [MO,tsum_fintype,Finset.sum_const,Finset.card_univ,
   Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,
   Nat.cast_pow,Nat.cast_ofNat] at hsum
 have hc : (2 : ℝ≥0∞)^n ≠ 0 := by positivity
 have hf : (2 : ℝ≥0∞)^n ≠ ⊤ := by finiteness
 apply (ENNReal.mul_right_inj hc hf).mp
 rw [← hsum]
 conv_rhs => rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num]
 rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
   ← ENNReal.ofReal_mul (by positivity)]
 congr 1
 ring
end aE.Sparse
end OAI
end
section
namespace OAI
namespace aE.Sparse
section
open SimpleGraph
noncomputable def aY {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) : Fin n ≃ Γ.edgeSet := by
 classical
 apply Fintype.equivOfCardEq
 have h := hΓ.card_edgeFinset
 rw [Γ.edgeFinset_card, Fintype.card_fin] at h
 simp only [Fintype.card_fin]
 omega
def dO {n : ℕ} (v : Fin (n+1)) : Fin n → ℤ :=
 fun i => if i.succ=v then 1 else 0
lemma xT (n : ℕ) : dO (0 : Fin (n+1)) = 0 := by
 ext i
 simp [dO]
lemma xW {n : ℕ} (v : Fin n) :
   dO v.succ = Pi.single v 1 := by
 ext i
 simp [dO,Pi.single_apply,eq_comm]
noncomputable def gd {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
 dO ((aY Γ hΓ j).val.out.1) i -
 dO ((aY Γ hΓ j).val.out.2) i
lemma zR {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) {u v : Fin (n+1)} (huv : Γ.Adj u v) :
   dO u - dO v ∈
     Submodule.span ℤ (Set.range (gd Γ hΓ).col) := by
 classical
 let e : Γ.edgeSet := ⟨s(u,v),huv⟩
 let j := (aY Γ hΓ).symm e
 have hj : aY Γ hΓ j = e := (aY Γ hΓ).apply_symm_apply e
 have hc := Submodule.subset_span (R := ℤ) (Set.mem_range_self
   (f := (gd Γ hΓ).col) j)
 have he : s(e.val.out.1,e.val.out.2) = s(u,v) := e.val.out_eq
 rcases Sym2.eq_iff.mp he with h | h
 · have heq : dO u - dO v = (gd Γ hΓ).col j := by
     ext i
     simp [Matrix.col,gd,hj,h.1,h.2]
   rw [heq]
   exact hc
 · have heq : dO u - dO v = -(gd Γ hΓ).col j := by
     ext i
     simp [Matrix.col,gd,hj,h.1,h.2]
   rw [heq]
   exact Submodule.neg_mem _ hc
lemma DK {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) {u v : Fin (n+1)} (p : Γ.Walk u v) :
   dO u - dO v ∈
     Submodule.span ℤ (Set.range (gd Γ hΓ).col) := by
 induction p with
 | nil => simp
 | @cons u v w huv p ih =>
   have h := Submodule.add_mem _ (zR Γ hΓ huv) ih
   convert h using 1
   abel
lemma Mt {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) : Submodule.span ℤ (Set.range (gd Γ hΓ).col) = ⊤ := by
 classical
 apply Submodule.eq_top_iff'.mpr
 intro x
 have hsingle (i : Fin n) : Pi.single i (1 : ℤ) ∈
     Submodule.span ℤ (Set.range (gd Γ hΓ).col) := by
   obtain ⟨p⟩ := hΓ.connected.preconnected i.succ 0
   simpa only [xT,sub_zero,xW] using
     DK Γ hΓ p
 have hx : x = ∑ i, x i • Pi.single i (1 : ℤ) := by
   ext j
   simp [Finset.sum_apply,Pi.single_apply]
 rw [hx]
 exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ (x i) (hsingle i))
theorem D8 {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) : IsUnit (gd Γ hΓ).det := by
 classical
 apply (Matrix.isUnit_iff_isUnit_det _).mp
 apply Matrix.mulVec_surjective_iff_isUnit.mp
 apply (LinearMap.range_eq_top (f := (gd Γ hΓ).mulVecLin)).mp
 rw [Matrix.range_mulVecLin,Mt]
theorem pJ {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) : |((gd Γ hΓ).map (Int.castRingHom ℝ)).det| = 1 := by
 classical
 change |((gd Γ hΓ).map (fun x => (x : ℝ))).det| = 1
 rw [← Int.cast_det]
 rcases Int.isUnit_iff.mp (D8 Γ hΓ) with h | h <;> simp [h]
open MeasureTheory Set
noncomputable def dL {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) : Matrix (Fin n) (Fin n) ℝ :=
 (gd Γ hΓ).map (Int.castRingHom ℝ)
lemma iE {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) : (dL Γ hΓ).det ≠ 0 := by
 intro h
 have hh := pJ Γ hΓ
 change |(dL Γ hΓ).det| = 1 at hh
 rw [h,abs_zero] at hh
 exact zero_ne_one hh
theorem A8 {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) : MeasurePreserving (Matrix.toLin' (dL Γ hΓ)) := by
 refine ⟨(Matrix.toLin' (dL Γ hΓ)).continuous_of_finiteDimensional.measurable,?_⟩
 rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (iE Γ hΓ)]
 have hh := pJ Γ hΓ
 change |(dL Γ hΓ).det| = 1 at hh
 rw [abs_inv,hh,inv_one,ENNReal.ofReal_one,one_smul]
noncomputable def k8 {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) (ℓ : Fin (n+1) → ℝ) : EuclideanSpace ℝ (Fin n) :=
 WithLp.toLp 2 (fun j =>
   (ℓ ((aY Γ hΓ j).val.out.1) - ℓ ((aY Γ hΓ j).val.out.2)) /
     Real.sqrt n)
lemma DX {n : ℕ} (hn : 0 < n)
   (Γ : SimpleGraph (Fin (n+1))) (hΓ : Γ.IsTree) (ℓ : Fin (n+1) → ℝ)
   (hℓ : ∀ u v, Γ.Adj u v → |ℓ u - ℓ v| ≤ 1) :
   ‖k8 Γ hΓ ℓ‖ ≤ 1 := by
 have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
 apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
 rw [EuclideanSpace.real_norm_sq_eq]
 calc
   ∑ i, ((k8 Γ hΓ ℓ).ofLp i)^2 ≤ ∑ _i : Fin n, (1 : ℝ) / n := by
     apply Finset.sum_le_sum
     intro j _
     dsimp [k8]
     rw [div_pow,Real.sq_sqrt hnR.le]
     apply div_le_div_of_nonneg_right _ hnR.le
     have hj := hℓ ((aY Γ hΓ j).val.out.1)
       ((aY Γ hΓ j).val.out.2)
       (by
         change s((aY Γ hΓ j).val.out.1,
           (aY Γ hΓ j).val.out.2) ∈ Γ.edgeSet
         have he : s((aY Γ hΓ j).val.out.1,
           (aY Γ hΓ j).val.out.2) = (aY Γ hΓ j).val :=
             (aY Γ hΓ j).val.out_eq
         rw [he]
         exact (aY Γ hΓ j).property)
     simpa only [sq_abs,one_pow] using
       (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hj
   _ = 1^2 := by simp [ne_of_gt hnR]
lemma DA {n : ℕ} (ℓ : Fin (n+1) → ℝ) (v : Fin (n+1)) :
   (∑ i, (ℓ i.succ - ℓ 0) * (dO v i : ℝ)) = ℓ v - ℓ 0 := by
 induction v using Fin.cases with
 | zero => simp [xT]
 | succ v => simp [xW,Pi.single_apply]
lemma Lq {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) (ℓ : Fin (n+1) → ℝ) (x : Fin n → ℝ) :
   (∑ i, (ℓ i.succ - ℓ 0) * ((Matrix.toLin' (dL Γ hΓ)) x) i) /
     Real.sqrt n =
   ∑ j, (k8 Γ hΓ ℓ).ofLp j * x j := by
 simp only [Matrix.toLin'_apply,Matrix.mulVec, dotProduct, Finset.mul_sum]
 rw [Finset.sum_comm]
 simp only [dL,Matrix.map_apply,gd,map_sub]
 have hcol (j : Fin n) :
     (∑ i, (ℓ i.succ - ℓ 0) *
       (((dO ((aY Γ hΓ j).val.out.1) i : ℝ) -
         (dO ((aY Γ hΓ j).val.out.2) i : ℝ)) * x j)) =
     (ℓ ((aY Γ hΓ j).val.out.1) -
       ℓ ((aY Γ hΓ j).val.out.2)) * x j := by
   simp only [← mul_assoc,← Finset.sum_mul,mul_sub,Finset.sum_sub_distrib,
     DA]
   ring
 change (∑ j, ∑ i, (ℓ i.succ - ℓ 0) *
   (((dO ((aY Γ hΓ j).val.out.1) i : ℝ) -
     (dO ((aY Γ hΓ j).val.out.2) i : ℝ)) * x j)) /
       Real.sqrt n = _
 simp_rw [hcol]
 rw [Finset.sum_div]
 apply Finset.sum_congr rfl
 intro j _
 dsimp [k8]
 ring
noncomputable def s6 {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) : Set (Fin n → ℝ) :=
 (Matrix.toLin' (dL Γ hΓ)) ⁻¹' jN n
lemma E4 {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) : volume (s6 Γ hΓ) =
     ENNReal.ofReal (1 / (n.factorial : ℝ)) := by
 rw [s6, (A8 Γ hΓ).measure_preimage
   (iO n).nullMeasurableSet,
   AO]
end
open MeasureTheory Set Finset
open scoped ENNReal
noncomputable section
def iz {n : ℕ} (x : Fin n → ℝ) : Fin (n+1) → ℝ :=
 Fin.cases (1-∑ i, x i) x
@[simp] lemma Iz {n : ℕ} (x : Fin n → ℝ) :
   iz x 0 = 1-∑ i, x i := rfl
@[simp] lemma Jx {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
   iz x i.succ = x i := rfl
lemma lX {n : ℕ} (x : Fin n → ℝ) :
   ∑ i, iz x i = 1 := by
 rw [Fin.sum_univ_succ]
 simp
lemma Bz (n : ℕ) :
   Function.Injective (@iz n) := by
 intro x y h
 funext i
 exact congrFun h i.succ
lemma Gz (n : ℕ) :
   Set.range (@iz n) = {p | ∑ i, p i = 1} := by
 ext p
 constructor
 · rintro ⟨x,rfl⟩
   exact lX x
 · intro hp
   refine ⟨fun i => p i.succ,?_⟩
   funext v
   induction v using Fin.cases with
   | zero =>
     change 1 - ∑ i : Fin n, p i.succ = p 0
     change ∑ i, p i = 1 at hp
     rw [Fin.sum_univ_succ] at hp
     linarith
   | succ v => rfl
lemma z7 (n : ℕ) : Continuous (@iz n) := by
 apply continuous_pi
 intro i
 induction i using Fin.cases with
 | zero => exact continuous_const.sub (continuous_finsetSum _ fun _ _ => continuous_apply _)
 | succ i => exact continuous_apply i
def dH {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (x : EuclideanSpace ℝ (Fin n)) : Fin (n+1) → ℝ :=
 iz (Matrix.toLin' (dL T hT) x.ofLp)
lemma xQ {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree) :
   Function.Injective (dH T hT) := by
 intro x y h
 apply WithLp.ofLp_injective
 have he := Bz n h
 apply Matrix.mulVec_injective_iff_isUnit.mpr _ he
 exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (iE T hT))
lemma Fo {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree) :
   Set.range (dH T hT) = {p | ∑ i, p i = 1} := by
 have hsurj : Function.Surjective (fun x : EuclideanSpace ℝ (Fin n) =>
     Matrix.toLin' (dL T hT) x.ofLp) := by
   apply Function.Surjective.comp _ (WithLp.ofLp_surjective 2)
   exact Matrix.mulVec_surjective_iff_isUnit.mpr
     ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (iE T hT)))
 rw [← Gz n]
 exact hsurj.range_comp _
lemma oP {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree) :
   Continuous (dH T hT) :=
 (z7 n).comp
   ((Matrix.toLin' (dL T hT)).continuous_of_finiteDimensional.comp (PiLp.continuous_ofLp _ _))
def jS {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (j : ℕ) (Q : Set (Fin (n+1) → ℝ)) : ℝ≥0∞ :=
 μHE[j] ((dH T hT) ⁻¹' Q)
lemma Ql {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (j : ℕ) {Q W : Set (Fin (n+1) → ℝ)} (h : Q ⊆ W) :
   jS T hT j Q ≤ jS T hT j W := measure_mono (Set.preimage_mono h)
def dK (n : ℕ) : Set (Fin (n+1) → ℝ) :=
 {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}
lemma yZ {n : ℕ} (x : Fin n → ℝ) :
   iz x ∈ dK n ↔ x ∈ jN n := by
 simp only [dK,Set.mem_ofPred_eq,lX,and_true]
 constructor
 · intro h
   exact ⟨fun i => h i.succ,by have hh := h 0; dsimp at hh; linarith⟩
 · rintro ⟨hx,hs⟩ i
   induction i using Fin.cases with
   | zero => change 0 ≤ 1-∑ i,x i; linarith
   | succ i => exact hx i
lemma KD {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree) :
   jS T hT n (dK n) = ENNReal.ofReal (1/(n.factorial : ℝ)) := by
 have he : (dH T hT) ⁻¹' dK n =
     WithLp.ofLp ⁻¹' s6 T hT := by
   ext x
   exact yZ _
 rw [jS,he,EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
 rw [(PiLp.volume_preserving_ofLp (Fin n)).measure_preimage]
 · exact E4 T hT
 · exact ((iO n).preimage
     (Matrix.toLin' (dL T hT)).continuous_of_finiteDimensional.measurable).nullMeasurableSet
lemma Ep {E : Type*} [MetricSpace E] [MeasurableSpace E]
   [BorelSpace E] (Q : Set E) : μH[0] Q = Measure.count Q := by
 classical
 have hf (s : Finset E) : μH[0] (s : Set E) = (s.card : ℝ≥0∞) := by
   rw [← sum_measure_singleton]
   simp
 by_cases hQ : Q.Finite
 · rw [← hQ.coe_toFinset,hf,Measure.count_apply_finset]
 · rw [Measure.count_apply_infinite hQ]
   apply top_unique
   apply le_of_tendsto' ENNReal.tendsto_nat_nhds_top
   intro n
   obtain ⟨s,hs,hcard⟩ := Set.Infinite.exists_subset_card_eq hQ n
   calc
     (n : ℝ≥0∞) = μH[0] (s : Set E) := by rw [hf,hcard]
     _ ≤ μH[0] Q := measure_mono hs
lemma Qa {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (Q : Set (Fin (n+1) → ℝ)) (hQ : Q ⊆ {p | ∑ i, p i=1}) :
   jS T hT 0 Q = Measure.count Q := by
 rw [jS,Measure.euclideanHausdorffMeasure_zero,Ep]
 rw [← Measure.count_injective_image (xQ T hT)]
 rw [Set.image_preimage_eq_inter_range,Fo,Set.inter_eq_self_of_subset_left hQ]
def SpanningTree {n : ℕ} (Γ : SimpleGraph (Fin (n+1))) :=
 {T : SimpleGraph (Fin (n+1)) // T ≤ Γ ∧ T.IsTree}
instance {n : ℕ} (Γ : SimpleGraph (Fin (n+1))) : Fintype (SpanningTree Γ) := by
 classical
 unfold SpanningTree
 infer_instance
lemma tW {n : ℕ} {Γ : SimpleGraph (Fin (n+1))} (hΓ : Γ.Connected) :
   Nonempty (SpanningTree Γ) := by
 obtain ⟨T,hT,hTree⟩ := hΓ.exists_isTree_le
 exact ⟨⟨T,hT,hTree⟩⟩
def d5 {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (j : ℕ) (Q : Set (Fin (n+1) → ℝ)) : ℝ≥0∞ :=
 (∑ T : SpanningTree Γ, jS T.val T.property.2 j Q) / Fintype.card (SpanningTree Γ)
lemma Oi {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (j : ℕ) {Q W : Set (Fin (n+1) → ℝ)} (h : Q ⊆ W) :
   d5 Γ j Q ≤ d5 Γ j W := by
 apply ENNReal.div_le_div_right
 exact Finset.sum_le_sum fun T _ => Ql T.val T.property.2 j h
lemma El {n : ℕ} (Γ : SimpleGraph (Fin (n+1))) (hΓ : Γ.Connected) :
   d5 Γ n (dK n) = ENNReal.ofReal (1/(n.factorial : ℝ)) := by
 let := tW hΓ
 simp only [d5,KD,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
 rw [mul_comm]; exact ENNReal.mul_div_cancel_right (by exact_mod_cast Fintype.card_ne_zero) (by finiteness)
lemma Oa {n : ℕ} (Γ : SimpleGraph (Fin (n+1))) (hΓ : Γ.Connected)
   (Q : Set (Fin (n+1) → ℝ)) (hQ : Q ⊆ {p | ∑ i, p i=1}) :
   d5 Γ 0 Q = Measure.count Q := by
 let := tW hΓ
 simp only [d5,Qa _ _ Q hQ,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
 rw [mul_comm]; exact ENNReal.mul_div_cancel_right (by exact_mod_cast Fintype.card_ne_zero) (by finiteness)
end
end aE.Sparse
end OAI
end
section
namespace OAI
noncomputable section
namespace aE.Sparse
open MeasureTheory Set Finset
open scoped ENNReal
section
def wC {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree) :
   (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
 LinearEquiv.ofBijective (Matrix.toLin' (dL T hT))
   ⟨Matrix.mulVec_injective_iff_isUnit.mpr
     ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (iE T hT))),
    Matrix.mulVec_surjective_iff_isUnit.mpr
     ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (iE T hT)))⟩
def Gq (n : ℕ) : (Fin (n+1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
 toFun p := fun i => p i.succ
 map_add' _ _ := rfl
 map_smul' _ _ := rfl
def e4 {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree) :
   (Fin (n+1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
 (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
   ((wC T hT).symm.toLinearMap.comp (Gq n))
@[simp] lemma ko {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (x : EuclideanSpace ℝ (Fin n)) : e4 T hT (dH T hT x) = x := by
 change (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
   ((wC T hT).symm ((wC T hT) x.ofLp)) = x
 simp
lemma lY {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (p : Fin (n+1) → ℝ) (hp : ∑ i,p i=1) : dH T hT (e4 T hT p) = p := by
 obtain ⟨x,rfl⟩ := (show p ∈ Set.range (dH T hT) by rw [Fo]; exact hp)
 rw [ko]
lemma oL {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (Q : Set (Fin (n+1) → ℝ)) (hQ : Q ⊆ {p | ∑ i,p i=1}) :
   dH T hT ⁻¹' Q = e4 T hT '' Q := by
 ext x
 constructor
 · intro hx
   exact ⟨dH T hT x,hx,ko T hT x⟩
 · rintro ⟨p,hp,rfl⟩
   simpa only [Set.mem_preimage,lY T hT p (hQ hp)] using hp
lemma O6 (n : ℕ) : Convex ℝ {p : Fin (n+1) → ℝ | ∑ i,p i=1} := by
 intro x hx y hy a b _ _ hab
 change ∑ i,(a • x + b • y) i = 1
 simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
 change ∑ i,x i=1 at hx
 change ∑ i,y i=1 at hy
 rw [hx,hy]
 simpa using hab
lemma o9 {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (s : Finset (Fin (n+1) → ℝ)) (hs : ∀ p ∈ s, ∑ i,p i=1) :
   dH T hT ⁻¹' convexHull ℝ (s : Set (Fin (n+1) → ℝ)) =
     convexHull ℝ (e4 T hT '' (s : Set (Fin (n+1) → ℝ))) := by
 rw [oL T hT _ (convexHull_min (by exact hs) (O6 n))]
 exact (e4 T hT).toAffineMap.image_convexHull _
end
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
end aE.Sparse
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE
namespace Sparse.Cuts
open Set Finset MeasureTheory
open scoped ENNReal
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [TopologicalSpace X] {K : Geometry.SimplicialComplex ℝ V}
variable {T : dV X K} (P : i7 T)
end Sparse.Cuts
namespace Sparse
section
open Set MeasureTheory
open scoped ENNReal
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
 [MeasurableSpace X] [BorelSpace X]
omit [BorelSpace X] in
lemma IsLocallyConstant.lintegral_lt_top {f : X → ℝ≥0∞} (hf : IsLocallyConstant f)
   (hfin : ∀ x, f x < ∞) (μ : Measure X) [IsFiniteMeasure μ] :
   ∫⁻ x, f x ∂μ < ∞ := by
 classical
 let F := hf.range_finite.toFinset
 have hb (x : X) : f x ≤ ∑ t ∈ F,t :=
   show f x ≤ ∑ t ∈ hf.range_finite.toFinset, (fun t : ℝ≥0∞ => t) t from
     Finset.single_le_sum (f := fun t : ℝ≥0∞ => t) (fun _ _ => bot_le)
       (hf.range_finite.mem_toFinset.mpr (Set.mem_range_self x))
 apply lt_of_le_of_lt (lintegral_mono hb)
 rw [lintegral_const]
 apply ENNReal.mul_lt_top
 · apply ENNReal.sum_lt_top.mpr
   intro t ht
   obtain ⟨x,rfl⟩ := hf.range_finite.mem_toFinset.mp ht
   exact hfin x
 · exact measure_lt_top μ _
end
section
open Set Finset MeasureTheory
open scoped aE.Sparse ENNReal Classical Pointwise
variable {H Y X : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
 [DecidableEq Y] [TopologicalSpace X] [CompactSpace X] [MulAction H X]
 [MeasurableSpace X] [BorelSpace X]
def bD {n : ℕ} (s : Finset Y) (hs : s.card=n+1) : Fin (n+1) ≃ s :=
 (Finset.equivFinOfCardEq hs).symm
def aO (s : Finset Y) : Finset (Y →₀ ℝ) :=
 s.image (fun y => Finsupp.single y (1 : ℝ))
def bU {n : ℕ} (s : Finset Y) (hs : s.card=n+1) :
   (Y →₀ ℝ) →ₗ[ℝ] (Fin (n+1) → ℝ) :=
 LinearMap.pi (fun i => Finsupp.lapply (bD s hs i).val)
lemma jZ {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
   {p : Y →₀ ℝ} (hp : p ∈ convexHull ℝ (aO s : Set (Y →₀ ℝ))) :
   ∑ i, bU s hs p i = 1 := by
 have hprob : p ∈ cP s := by
   simpa only [aO,Finset.coe_image,cw] using hp
 calc
   (∑ i, bU s hs p i) = ∑ y : s,p y :=
     (bD s hs).sum_comp (fun y : s => p y)
   _ = ∑ y ∈ s,p y := Finset.sum_attach s (fun y => p y)
   _ = 1 := (oM s p hprob.2.2).trans hprob.2.1
def gO {n : ℕ} (Γ : SimpleGraph Y) (s : Finset Y) (hs : s.card=n+1) :
   SimpleGraph (Fin (n+1)) := Γ.comap (fun i => (bD s hs i).val)
omit [DecidableEq Y] in
lemma n5 {n : ℕ} (Γ : SimpleGraph Y) (s : Finset Y) (hs : s.card=n+1)
   (hΓ : (Γ.induce (s : Set Y)).Connected) : (gO Γ s hs).Connected := by
 let e : gO Γ s hs ≃g Γ.induce (s : Set Y) := {
   toEquiv := bD s hs
   map_rel_iff' := by intro a b; rfl }
 exact e.connected_iff.mpr hΓ
def aP (K : PreAbstractSimplicialComplex Y) (n : ℕ) :=
 {s : Finset Y // s ∈ K.faces ∧ s.card=n+1}
instance (K : PreAbstractSimplicialComplex Y) (n : ℕ) : DecidableEq (aP K n) :=
 inferInstanceAs (DecidableEq {s : Finset Y // s ∈ K.faces ∧ s.card=n+1})
def bZ (s : Finset Y) : Set (Y →₀ ℝ) :=
 intrinsicInterior ℝ (convexHull ℝ (aO s : Set (Y →₀ ℝ)))
def kO {K : PreAbstractSimplicialComplex Y} {n : ℕ}
   (Γ : SimpleGraph Y)
   (Q : aF.cO (H := H) (X := X) (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (j : ℕ) : X → ℝ≥0∞ :=
 Q.P.localArea (gO Γ σ.val σ.property.2) (bU σ.val σ.property.2)
   (bZ σ.val) j
omit [IsCancelSMul H Y] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma jg {K : PreAbstractSimplicialComplex Y} {n : ℕ}
   (Γ : SimpleGraph Y)
   (Q : aF.cO (H := H) (X := X) (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (j : ℕ) : IsLocallyConstant (kO Γ Q σ j) :=
 Q.P.localArea_locallyConstant _ _ (aO σ.val) ⟨σ.val,σ.property.1,rfl⟩
   _ intrinsicInterior_subset j
omit [IsCancelSMul H Y] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma xG {K : PreAbstractSimplicialComplex Y} {n : ℕ}
   (Γ : SimpleGraph Y)
   (Q : aF.cO (H := H) (X := X) (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (hΓ : (Γ.induce (σ.val : Set Y)).Connected) (j : ℕ) (x : X)
   (hd : ∀ t ∈ (Q.T.val x).complex.faces,
     convexHull ℝ (t : Set (Y →₀ ℝ)) ⊆ Q.P.val x → t.card ≤ j+1) :
   kO Γ Q σ j x < ∞ :=
 Q.P.localArea_lt_top _ (n5 Γ σ.val σ.property.2 hΓ) _
   (aO σ.val) ⟨σ.val,σ.property.1,rfl⟩
   (fun _ hp => jZ σ.val σ.property.2 hp)
   _ intrinsicInterior_subset j x hd
lemma Bq {K : PreAbstractSimplicialComplex Y} {n : ℕ}
   (σ : aP K n) : Finite (MulAction.stabilizer H σ.val) := by
 obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [σ.property.2]; omega : 0<σ.val.card)
 let f : MulAction.stabilizer H σ.val → σ.val := fun h => ⟨h.val • v,by
   have hh := Finset.smul_mem_smul_finset (a := h.val) hv
   rw [h.property] at hh
   exact hh⟩
 apply Finite.of_injective f
 intro h k he
 apply Subtype.ext
 exact IsCancelSMul.right_cancel h.val k.val v (congrArg Subtype.val he)
def gY {K : PreAbstractSimplicialComplex Y} {n : ℕ}
   (Γ : SimpleGraph Y) (μ : Measure X) (reps : Finset (aP K n))
   (Q : aF.cO (H := H) (X := X) (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (j : ℕ) : ℝ≥0∞ :=
 ∑ σ ∈ reps, (Nat.card (MulAction.stabilizer H σ.val) : ℝ≥0∞)⁻¹ *
   ∫⁻ x, kO Γ Q σ j x ∂μ
omit [BorelSpace X] in
lemma tZ {K : PreAbstractSimplicialComplex Y} {n : ℕ}
   (Γ : SimpleGraph Y) (μ : Measure X) [IsFiniteMeasure μ] (reps : Finset (aP K n))
   (hΓ : ∀ σ ∈ reps, (Γ.induce (σ.val : Set Y)).Connected)
   (Q : aF.cO (H := H) (X := X) (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (j : ℕ) (hd : ∀ x t, t ∈ (Q.T.val x).complex.faces →
     convexHull ℝ (t : Set (Y →₀ ℝ)) ⊆ Q.P.val x → t.card ≤ j+1) :
   gY Γ μ reps Q j < ∞ := by
 apply ENNReal.sum_lt_top.mpr
 intro σ hσ
 apply ENNReal.mul_lt_top
 · let := Bq (H := H) σ
   apply ENNReal.inv_lt_top.mpr
   exact_mod_cast (Nat.card_pos : 0 < Nat.card (MulAction.stabilizer H σ.val))
 · exact IsLocallyConstant.lintegral_lt_top (jg Γ Q σ j)
     (fun x => xG Γ Q σ (hΓ σ hσ) j x (hd x)) μ
omit [BorelSpace X] in
lemma tj {K : PreAbstractSimplicialComplex Y} {n : ℕ}
   (Γ : SimpleGraph Y) (μ : Measure X) [IsFiniteMeasure μ] (reps : Finset (aP K n))
   (hΓ : ∀ σ ∈ reps, (Γ.induce (σ.val : Set Y)).Connected)
   {ρ : (Y →₀ ℝ) → (Y →₀ ℝ) → ℝ} {R : ℝ}
   (Q : aF.bF (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) ρ R n)
   (hK : ∀ s ∈ K.faces,s.card ≤ n+1) {j : ℕ} (hj : j ≤ n) :
   gY Γ μ reps (Q.pair j) j < ∞ := by
 apply tZ Γ μ reps hΓ
 intro x t ht htp
 apply (Q.point x).dimension_bound _ hj ht htp
 rintro _ ⟨s,hs,rfl⟩
 exact Finset.card_image_le.trans (hK s hs)
end
lemma KV {A : Type*} [Nonempty A] (f : A → ℝ)
   (hf : ∀ a, 0 ≤ f a) {ε : ℝ} (hε : 0<ε) :
   ∃ a, ∀ b, f a ≤ f b+ε := by
 have hb : BddBelow (Set.range f) := ⟨0,by rintro _ ⟨a,rfl⟩; exact hf a⟩
 obtain ⟨_,⟨a,rfl⟩,ha⟩ := exists_lt_of_csInf_lt (Set.range_nonempty f)
   (lt_add_of_pos_right (sInf (Set.range f)) hε)
 refine ⟨a,fun b => ?_⟩
 exact ha.le.trans (by simpa only [add_comm] using add_le_add_right (csInf_le hb (Set.mem_range_self b)) ε)
end Sparse
end aE
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE
namespace Sparse.aF
open Set Finset
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X]
variable {K : Geometry.SimplicialComplex ℝ (Y →₀ ℝ)}
variable (ρ : (Y →₀ ℝ) → (Y →₀ ℝ) → ℝ) (R : ℝ)
structure kN (Q : cO (H := H) (X := X) K) where
 step : Cuts.k3 ρ R Q.T Q.P
 equivariant : Equivariant (H := H) step.next
 jP : i6 (H := H) step.zero
omit [DecidableEq Y] in
theorem xg {n : ℕ}
   (original : cO (H := H) (X := X) K)
   (htop : ∀ x, (original.T.val x).complex = K)
   (hspace : ∀ x, original.P.val x = K.space)
   (hex : ∀ Q : cO (H := H) (X := X) K, Nonempty (kN ρ R Q))
   (cost : ℕ → cO (H := H) (X := X) K → ℝ)
   (hc : ∀ i Q, 0 ≤ cost i Q) {ε : ℝ} (hε : 0<ε) :
   ∃ Q : bF (H := H) (X := X) K ρ R n,
     Q.NearMinimal ρ R cost ε := by
 let Pair := cO (H := H) (X := X) K
 have hm (i : ℕ) (Q : Pair) : ∃ A : kN ρ R Q,
     ∀ B : kN ρ R Q, cost i A.result ≤ cost i B.result+ε := by
   let := hex Q
   exact KV (fun A : kN ρ R Q => cost i A.result)
     (fun A => hc i A.result) hε
 let step (i : ℕ) (Q : Pair) := (hm i Q).choose
 have hstep (i : ℕ) (Q : Pair) := (hm i Q).choose_spec
 let seq : ℕ → Pair := Nat.rec original (fun k Q => (step (n-(k+1)) Q).result)
 have hseq (k : ℕ) : seq (k+1) = (step (n-(k+1)) (seq k)).result := rfl
 let Q : bF (H := H) (X := X) K ρ R n := {
   pair := fun i => seq (n-i)
   top := by intro x; rw [Nat.sub_self]; exact htop x
   zX := by intro x; rw [Nat.sub_self]; exact hspace x
   finer := by
     intro i hi x
     rw [show n-i=(n-(i+1))+1 by omega,hseq]
     exact (step _ _).step.finer x
   nested := by
     intro i hi x
     rw [show n-i=(n-(i+1))+1 by omega,hseq]
     exact (step _ _).step.subset x
   drop := by
     intro i hi x
     rw [show n-i=(n-(i+1))+1 by omega,hseq]
     exact (step _ _).step.K4 x
   diameter := by
     intro i hi x
     rw [show n-i=(n-(i+1))+1 by omega,hseq]
     exact (step _ _).step.diameter x }
 refine ⟨Q,?_⟩
 intro i hi A
 change cost i (seq (n-i)) ≤ cost i A.result + ε
 rw [show n-i=(n-(i+1))+1 by omega,hseq,show n-(n-(i+1)+1)=i by omega]
 exact hstep i (seq (n-(i+1))) A
end Sparse.aF
namespace Sparse.aR
open Set Finset MeasureTheory
open scoped aE.Sparse Classical
variable {H Y X : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
 [Countable H] [Countable Y] [DecidableEq Y]
 [TopologicalSpace X] [CompactSpace X] [MulAction H X]
 [MeasurableSpace X]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable [mY : MetricSpace Y] (hm : mY = bC Γ hΓ)
variable {n : ℕ} (hn : 0<n) (K : PreAbstractSimplicialComplex Y)
variable (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
variable (hi : ∀ h : H, Isometry (fun y : Y => h • y))
include hm hn hK hact hi in
theorem w7
   (F : Finset (Finset Y)) (hF : ∀ s ∈ F, s ∈ K.faces)
   (hrep : ∀ s ∈ K.faces, ∃ h : H, ∃ τ ∈ F, s = τ.map (MulAction.toPerm h).toEmbedding)
   (μ : Measure X) (reps : Finset (aP K n))
   {R ε : ℝ} (hR : 0<R) (hε : 0<ε) :
   ∃ Q : aF.bF (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
     (aW Γ hΓ K n) R n,
     Q.NearMinimal (aW Γ hΓ K n) R
       (fun j P => (gY Γ μ reps P j).toReal) ε := by
 apply aF.xg
   (aW Γ hΓ K n) R (MJ K hact)
   (fun _ => rfl) (fun _ => rfl)
 · intro Q
   obtain ⟨A,hA,hP⟩ := JH Γ hΓ hm hn K hK hact hi F hF hrep
     Q.T Q.P Q.equivariant Q.jP hR
   exact ⟨⟨A,hA,hP⟩⟩
 · exact fun _ _ => ENNReal.toReal_nonneg
 · exact hε
end Sparse.aR
namespace Sparse.aF
open Set Finset MeasureTheory
open scoped aE.Sparse Classical ENNReal
variable {H Y X : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
 [DecidableEq Y] [TopologicalSpace X] [CompactSpace X] [MulAction H X] [MeasurableSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable {ρ : (Y →₀ ℝ) → (Y →₀ ℝ) → ℝ} {R : ℝ}
omit [IsCancelSMul H Y] [CompactSpace X] [MeasurableSpace X] in
lemma Ka
   (Q : bF (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) ρ R n)
   (hK : ∀ s ∈ K.faces, s.card ≤ n+1) {j : ℕ} (hj : j<n)
   (A : kN ρ R (Q.pair (j+1))) (x : X)
   {t : Finset (Y →₀ ℝ)} (ht : t ∈ (A.result.T.val x).complex.faces)
   (htZ : convexHull ℝ (t : Set (Y →₀ ℝ)) ⊆ A.result.P.val x) : t.card ≤ j+1 := by
 obtain ⟨S,hS⟩ := A.step.finer x
 obtain ⟨F,hF,hFP,htF⟩ := S.carrier_marked ((Q.pair (j+1)).P.marked x)
   (hS.symm ▸ ht) (htZ.trans (A.step.subset x))
 have hdrop := A.step.K4 x F hF hFP t ht (Set.subset_inter htF htZ)
 have hdim := (Q.point x).dimension_bound
   (fun _ hs => by
     obtain ⟨s,hs,rfl⟩ := hs
     exact Finset.card_image_le.trans (hK s hs)) (by omega : j+1 ≤ n) hF hFP
 omega
lemma BZ
   (Γ : SimpleGraph Y) (μ : Measure X) [IsFiniteMeasure μ] (reps : Finset (aP K n))
   (hΓ : ∀ σ ∈ reps, (Γ.induce (σ.val : Set Y)).Connected)
   (Q : bF (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) ρ R n)
   (hK : ∀ s ∈ K.faces, s.card ≤ n+1) {j : ℕ} (hj : j<n)
   (A : kN ρ R (Q.pair (j+1))) :
   gY Γ μ reps A.result j < ∞ := by
 apply tZ Γ μ reps hΓ
 intro x t ht htp
 exact Ka Q hK hj A x ht htp
end Sparse.aF
namespace Sparse.Cuts
open Set Finset
section
variable {V X I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [TopologicalSpace X] {K : Geometry.SimplicialComplex ℝ V}
end
variable {V X I J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [TopologicalSpace X] {K : Geometry.SimplicialComplex ℝ V}
namespace eW
variable (d : eW V J)
end eW
end Sparse.Cuts
namespace Sparse.bY
open Set Finset
open scoped aE.Sparse Classical
variable {H Y C : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
 [DecidableEq Y] [MetricSpace Y] [Fintype C]
variable (S : C → Finset Y) (c : C → aD Y) (n : ℕ)
lemma JL (hi : ∀ h : H, Isometry (fun y : Y => h • y))
   (hc : ∀ i, (c i).coeff.support ⊆ S i)
   (K : PreAbstractSimplicialComplex Y) (h : H) (i : C) (p : aD Y)
   {t : ℝ} (ht : 0<t) :
   p.coeff ∈ ((aF.cuts (H := H) (data S c n) ht).outerPatch
       (fq S K h i) (branches S h i)) ↔
     p.coeff ∈ fq S K h i ∧ t≤aD.rho n (h • c i) p := by
 change (p.coeff ∈ fq S K h i ∧
   ∃ j ∈ branches S h i, t≤aF.form (data S c n) j p.coeff) ↔ _
 constructor
 · rintro ⟨hp,j,hj,hle⟩
   obtain ⟨l,rfl⟩ := (oK S h i j).mp hj
   refine ⟨hp,(Fk S c n hi hc h i p
     ((jX S K h i p).mp hp).2 t).mpr ?_⟩
   exact ⟨l,hle⟩
 · rintro ⟨hp,hle⟩
   obtain ⟨l,hl⟩ := (Fk S c n hi hc h i p
     ((jX S K h i p).mp hp).2 t).mp hle
   exact ⟨hp,(h,⟨i,l⟩),(oK S h i _).mpr ⟨l,rfl⟩,hl⟩
end Sparse.bY
end aE
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE
namespace Sparse.aR
open Set Finset
open scoped aE.Sparse Classical
variable {H Y C : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
 [DecidableEq Y] [Fintype C]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable [mY : MetricSpace Y] (hm : mY = bC Γ hΓ)
variable {n : ℕ} (hn : 0<n) (K : PreAbstractSimplicialComplex Y)
variable (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
variable (hi : ∀ h : H, Isometry (fun y : Y => h • y))
include hm hn hK hact hi
omit [IsCancelSMul H Y] [Fintype C] in
lemma JE (c : C → aD Y) (h : H) (i : C)
   {R t : ℝ} (hR : 0≤R) (htR : t≤R)
   (s : Finset Y) (hs : s∈K.faces)
   (hmeet : (convexHull ℝ ((fun y : Y => Finsupp.single y (1:ℝ)) '' (s : Set Y)) ∩
     {v | aV Γ hΓ K n (h • c i) v<t}).Nonempty) :
   convexHull ℝ ((fun y : Y => Finsupp.single y (1:ℝ)) '' (s : Set Y)) ⊆
     bY.fq (fun i => g5 Γ (c i) n R) K h i := by
 subst mY
 let := bC Γ hΓ
 let S := fun i => g5 Γ (c i) n R
 have hsp : convexHull ℝ ((fun y : Y => Finsupp.single y (1:ℝ)) '' (s : Set Y)) ⊆
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := by
   rw [← Finset.coe_image]
   exact (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space ⟨s,hs,rfl⟩
 obtain ⟨v,hvs,hvt⟩ := hmeet
 let p := cE K ⟨v,hsp hvs⟩
 have hp : p.coeff=v := bT K _
 have hpS : p.coeff.support ⊆ s := by
   have hv := (cw s) ▸ hvs
   exact hp.symm ▸ hv.2.2
 have hpK := cV K ⟨v,hsp hvs⟩
 have hball : aD.rho n (h • c i) p≤R := by
   change aV Γ hΓ K n (h • c i) v<t at hvt
   rw [← hp,d7 Γ hΓ K n _ p hpK] at hvt
   exact hvt.le.trans htR
 let s' := s.map (MulAction.toPerm h⁻¹).toEmbedding
 obtain ⟨σ,hσ,hsσ,hcard,hconn⟩ := hK s' (hact h⁻¹ s hs)
 have hp' : (h⁻¹ • p).coeff.support ⊆ σ := by
   rw [jf]
   exact (Finset.map_subset_map.mpr hpS).trans hsσ
 have hball' : aD.rho n (c i) (h⁻¹ • p)≤R := by
   have he := kM hi h⁻¹ n (h • c i) p
   rw [inv_smul_smul] at he
   exact he.symm ▸ hball
 have hσS : σ ⊆ S i :=
   (kL Γ hΓ hn (c i) (h⁻¹ • p) σ hcard hconn hp' R hR hball').trans
     Finset.subset_union_right
 intro w hw
 let q := cE K ⟨w,hsp hw⟩
 have hq : q.coeff=w := bT K _
 have hqS : q.coeff.support ⊆ s := by
   have hh := (cw s) ▸ hw
   exact hq.symm ▸ hh.2.2
 rw [← hq]
 apply (bY.jX S K h i q).mpr
 refine ⟨hq.symm ▸ hsp hw,?_⟩
 rw [jf]
 exact (Finset.map_subset_map.mpr hqS).trans (hsσ.trans hσS)
lemma Ip (c : C → aD Y) (h : H) (i : C)
   {R t : ℝ} (hR : 0≤R) (ht : 0<t) (htR : t≤R)
   (T : Cuts.Subdivision (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)) :
   let S := fun i => g5 Γ (c i) n R
   let D := aF.cuts (H := H) (bY.data S c n) ht
   Cuts.tM (D.refine T).complex
     ((Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space \
       {v | aV Γ hΓ K n (h • c i) v<t}) := by
 subst mY
 let := bC Γ hΓ
 let S := fun i => g5 Γ (c i) n R
 let D := aF.cuts (H := H) (bY.data S c n) ht
 let P := bY.fq S K h i
 let O := D.outerPatch P (bY.branches S h i)
 apply (D.refine T).marked_complement_of_patch _ P O
 · exact D.outerPatch_marked ((D.refine T).preserves_marked
     (bY.n8 S K h i)) _
 · ext v
   constructor
   · intro hv
     have hvK : v∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := hv.1.1
     let p := cE K ⟨v,hvK⟩
     have hp : p.coeff=v := bT K _
     rw [← hp] at hv ⊢
     have hh := (bY.JL S c n hi
       (fun i => nY Γ (c i) n R) K h i p ht).mp hv
     refine ⟨hh.1,?_⟩
     change ¬aV Γ hΓ K n (h • c i) p.coeff<t
     rw [d7 Γ hΓ K n _ p (cV K ⟨v,hvK⟩)]
     exact not_lt.mpr hh.2
   · rintro ⟨hv,hout⟩
     have hvK : v∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := hv.1
     let p := cE K ⟨v,hvK⟩
     have hp : p.coeff=v := bT K _
     rw [← hp] at hv hout ⊢
     apply (bY.JL S c n hi
       (fun i => nY Γ (c i) n R) K h i p ht).mpr
     refine ⟨hv,?_⟩
     change ¬aV Γ hΓ K n (h • c i) p.coeff<t at hout
     rw [d7 Γ hΓ K n _ p (cV K ⟨v,hvK⟩)] at hout
     exact not_lt.mp hout
 · rintro _ ⟨s,hs,rfl⟩ hmeet
   rw [Finset.coe_image] at hmeet ⊢
   exact JE Γ hΓ rfl hn K hK hact hi c h i hR htR s hs hmeet
end Sparse.aR
namespace Sparse
open Set Finset
variable {H Y C : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y] [Fintype C]
lemma rV (S : C → Finset Y) (s : Finset Y) :
   {j : H × C | ∃ w ∈ S j.2, j.1 • w ∈ s}.Finite := by
 have hi : (⋃ i : C, (fun h : H => (h,i)) ''
     (⋃ w ∈ (S i : Set Y), {h : H | h • w ∈ s})).Finite := by
   apply Set.finite_iUnion
   intro i
   apply Set.Finite.image
   apply Set.Finite.biUnion (S i).finite_toSet
   intro w _
   exact Set.Finite.preimage (fun h _ k _ he => IsCancelSMul.right_cancel h k w he)
     s.finite_toSet
 apply hi.subset
 rintro ⟨h,i⟩ ⟨w,hw,hs⟩
 exact Set.mem_iUnion.mpr ⟨i,h,Set.mem_iUnion₂.mpr ⟨w,hw,hs⟩,rfl⟩
end Sparse
namespace Sparse.aR
open Set Finset
open scoped aE.Sparse Classical
variable {H Y C : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
 [DecidableEq Y] [Fintype C]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable [mY : MetricSpace Y] (hm : mY = bC Γ hΓ)
variable {n : ℕ} (hn : 0<n) (K : PreAbstractSimplicialComplex Y)
variable (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
variable (hi : ∀ h : H, Isometry (fun y : Y => h • y))
include hm hn hK hact hi
lemma Jt (c : C → aD Y) {R : ℝ} (hR : 0≤R)
   (s : Finset (Y →₀ ℝ)) (hs : s∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces) :
   {j : H × C | ({v | aV Γ hΓ K n (j.1 • c j.2) v≤R} ∩
     convexHull ℝ (s : Set (Y →₀ ℝ))).Nonempty}.Finite := by
 subst mY
 let := bC Γ hΓ
 let S := fun i => g5 Γ (c i) n R
 obtain ⟨σ,hσ,rfl⟩ := hs
 apply (rV (H := H) S σ).subset
 rintro ⟨h,i⟩ ⟨v,hv,hvs⟩
 have hvK : v∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
   (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space ⟨σ,hσ,rfl⟩ hvs
 let p := cE K ⟨v,hvK⟩
 have hp : p.coeff=v := bT K _
 have hpK := cV K ⟨v,hvK⟩
 have hpσ : p.coeff.support⊆σ := by
   rw [Finset.coe_image] at hvs
   have hh := (cw σ) ▸ hvs
   exact hp.symm ▸ hh.2.2
 have hball : aD.rho n (h • c i) p≤R := by
   change aV Γ hΓ K n (h • c i) v≤R at hv
   rw [← hp,d7 Γ hΓ K n _ p hpK] at hv
   exact hv
 have hsub := xP Γ hΓ rfl hn K hK hact hi c h i p hpK hR hball
 obtain ⟨y,hy⟩ := p.coeff_support_nonempty
 have hymap := (bY.pQ h p (S i)).mp hsub hy
 obtain ⟨w,hw,he⟩ := Finset.mem_map.mp hymap
 refine ⟨w,hw,?_⟩
 have hey : h • w = y := he
 rw [hey]
 exact hpσ hy
end Sparse.aR
namespace Sparse.Cuts.dV
open Set Finset MeasureTheory
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [TopologicalSpace X] [CompactSpace X]
variable {K : Geometry.SimplicialComplex ℝ V}
end Sparse.Cuts.dV
namespace Sparse.aR
open Set Finset
open scoped aE.Sparse Classical
variable {H Y C X : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
 [Countable H] [Countable Y] [DecidableEq Y] [Fintype C]
 [TopologicalSpace X] [CompactSpace X] [MulAction H X] [ContinuousConstSMul H X]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable [mY : MetricSpace Y] (hm : mY = bC Γ hΓ)
variable {n : ℕ} (hn : 0<n) (K : PreAbstractSimplicialComplex Y)
variable (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
variable (hi : ∀ h : H, Isometry (fun y : Y => h • y))
include hm hn hK hact hi
omit [Countable H] [Countable Y] [CompactSpace X] in
theorem Fd
   (T : Cuts.dV X (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (P : Cuts.i7 T)
   {R t : ℝ} (hR : 0<R) (ht : 0<t) (htR : t≤R)
   (old : Cuts.k3 (aW Γ hΓ K n) R T P)
   (hT : aF.Equivariant (H := H) old.next)
   (hP : aF.i6 (H := H) P)
   (hZ : aF.i6 (H := H) old.zero)
   (c : C → aD Y) (B : C → Set X) (hB : ∀ i, IsClopen (B i))
   (hgeneric : ∀ x F, F ∈ (T.val x).complex.faces →
     ∀ j : H × bY.Index (fun i => g5 Γ (c i) n R),
     ∃ v∈F, aF.form (bY.data (fun i => g5 Γ (c i) n R) c n) j v≠t) :
   ∃ A : Cuts.k3 (aW Γ hΓ K n) R T P,
     aF.Equivariant (H := H) A.next ∧
     aF.i6 (H := H) A.zero ∧
     ∀ x, A.zero.val x = Cuts.mD (P.val x) (old.zero.val x)
       (fun j : H × C => {v | aV Γ hΓ K n (j.1 • c j.2) v<t})
       (fun j : H × C => {v | aV Γ hΓ K n (j.1 • c j.2) v=t})
       (fun j : H × C => (fun x => j.1⁻¹ • x) ⁻¹' B j.2) x := by
 subst mY
 let := bC Γ hΓ
 let S := fun i => g5 Γ (c i) n R
 let d := bY.data S c n
 let D := aF.cuts (H := H) d ht
 let f := fun j : H × C => aV Γ hΓ K n (j.1 • c j.2)
 let patch := fun j : H × C => bY.fq S K j.1 j.2
 let branches := fun j : H × C => bY.branches S j.1 j.2
 let act := fun j : H × C => (fun x => j.1⁻¹ • x) ⁻¹' B j.2
 have hsphere (j : H × C) := wB Γ hΓ rfl hn K hK hact hi c
   j.1 j.2 hR.le ht htR
 have hfin (s) (hs : s∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces) :=
   Jt Γ hΓ rfl hn K hK hact hi c hR.le s hs
 let A : Cuts.k3 (aW Γ hΓ K n) R T P := by
   refine D.replacementStep T P (aW Γ hΓ K n) R t old
     f patch branches act (fun j => (hB j.2).preimage (continuous_const_smul j.1⁻¹))
     (fun j => bY.n8 S K j.1 j.2)
     hsphere (fun x j => Ip Γ hΓ rfl hn K hK hact hi c
       j.1 j.2 hR.le ht htR (old.next.val x)) (fun _ => rfl) hgeneric ?_ ?_ ?_ ?_ htR
   · intro s hs
     apply (hfin s hs).subset
     rintro j ⟨v,hv,hvs⟩
     exact ⟨v,hv.le.trans htR,hvs⟩
   · intro s hs
     apply (hfin s hs).subset
     rintro j ⟨v,hv,hvs⟩
     rw [← hsphere j] at hv
     refine ⟨v,?_,hvs⟩
     change aV Γ hΓ K n (j.1 • c j.2) v ≤ R
     rw [hv.2]
     exact htR
   · intro j
     apply lA Γ hΓ hn K
       (fun s hs => by obtain ⟨σ,hσ,hsσ,hcard,_⟩ := hK s hs; exact ⟨σ,hσ,hsσ,hcard⟩)
     intro σ hσ
     obtain ⟨τ,_,hστ,hτ,hconn⟩ := hK σ hσ.1
     have hσcard : σ.card=n+1 := hσ.2
     have he : σ=τ := Finset.eq_of_subset_of_card_le hστ (by omega)
     rw [he]
     exact hconn
   · intro j p hp q hq
     exact lK Γ hΓ K n (j.1 • c j.2) p hp q hq
 have hPk (x : X) : P.val x ⊆ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := by
   rw [← (T.val x).qu]
   exact (P.marked x).subset_space
 have hval (x : X) : A.zero.val x = Cuts.mD (P.val x) (old.zero.val x)
     (fun j => {v | f j v<t}) (fun j => {v | f j v=t}) act x := by
   change Cuts.mD (P.val x) (old.zero.val x) _
     (fun j => D.spherePatch (patch j) (branches j)) _ _ = _
   unfold Cuts.mD Cuts.oD
   have hh (j : H × C) : D.spherePatch (patch j) (branches j) =
       (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space ∩ {v | f j v=t} :=
     (hsphere j).symm
   simp_rw [hh]
   ext v
   simp only [Set.mem_union,Set.mem_sdiff,Set.mem_inter_iff,Set.mem_iUnion]
   constructor
   · rintro (hv | ⟨hp,j,hj⟩)
     · exact Or.inl hv
     · apply Or.inr
       refine ⟨hp,j,?_⟩
       by_cases hh : x∈act j
       · simp only [hh,ite_true] at hj ⊢
         exact hj.2
       · simpa only [hh,ite_false] using hj
   · rintro (hv | ⟨hp,j,hj⟩)
     · exact Or.inl hv
     · apply Or.inr
       refine ⟨hp,j,?_⟩
       by_cases hh : x∈act j
       · simp only [hh,ite_true] at hj ⊢
         exact ⟨hPk x hp,hj⟩
       · simpa only [hh,ite_false] using hj
 refine ⟨A,aF.qo d ht old.next hT,?_,hval⟩
 intro k x v hv
 rw [hval x] at hv
 rw [hval (k • x)]
 have hfk (j : H × C) (hvK : v∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
     f (k*j.1,j.2) (aF.push k v)=f j v := by
   dsimp only [f]
   rw [mul_smul,nI K hact Γ hΓ hi n k (j.1 • c j.2) v hvK]
 have hactk (j : H × C) : k • x∈act (k*j.1,j.2) ↔ x∈act j := by
   change (k*j.1)⁻¹ • (k • x)∈B j.2 ↔ j.1⁻¹ • x∈B j.2
   rw [mul_inv_rev,mul_smul,inv_smul_smul]
 rcases hv with hv | ⟨hp,hj⟩
 · refine Or.inl ⟨hZ k x v hv.1,?_⟩
   intro hh
   obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hh
   by_cases hjx : k • x∈act j
   · simp only [hjx,ite_true] at hj
     apply hv.2
     apply Set.mem_iUnion.mpr
     refine ⟨(k⁻¹*j.1,j.2),?_⟩
     have ha : x∈act (k⁻¹*j.1,j.2) := by
       change (k⁻¹*j.1)⁻¹ • x∈B j.2
       change j.1⁻¹ • (k • x)∈B j.2 at hjx
       simpa only [mul_inv_rev,inv_inv,mul_smul] using hjx
     simp only [ha,ite_true]
     have he := hfk (k⁻¹*j.1,j.2) (hPk x (old.subset x hv.1))
     simp only [mul_inv_cancel_left] at he
     change f j (aF.push k v)<t at hj
     change f (k⁻¹*j.1,j.2) v<t
     rw [← he]
     exact hj
   · simp only [hjx,ite_false,Set.mem_empty_iff_false] at hj
 · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hj
   refine Or.inr ⟨hP k x v hp,Set.mem_iUnion.mpr ⟨(k*j.1,j.2),?_⟩⟩
   by_cases hjx : x∈act j
   · have hjkx := (hactk j).mpr hjx
     simp only [hjx,ite_true] at hj
     simp only [hjkx,ite_true]
     change f (k*j.1,j.2) (aF.push k v)=t
     rw [hfk j (hPk x hp)]
     exact hj
   · simp only [hjx,ite_false,Set.mem_empty_iff_false] at hj
end Sparse.aR
end aE
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE.Sparse
section
open MeasureTheory Set Finset
open scoped ENNReal
def FH {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (j : ℕ) : Measure (Fin (n+1) → ℝ) :=
 Measure.map (dH T hT) μHE[j]
lemma JK {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (j : ℕ) (Q : Set (Fin (n+1) → ℝ)) :
   FH T hT j Q = jS T hT j Q :=
 ((oP T hT).measurableEmbedding (xQ T hT)).map_apply _ _
def qE {n : ℕ} (Γ : SimpleGraph (Fin (n+1))) (j : ℕ) :
   Measure (Fin (n+1) → ℝ) :=
 (Fintype.card (SpanningTree Γ) : ℝ≥0∞)⁻¹ •
   ∑ T : SpanningTree Γ, FH T.val T.property.2 j
lemma D4 {n : ℕ} (Γ : SimpleGraph (Fin (n+1))) (j : ℕ)
   (Q : Set (Fin (n+1) → ℝ)) : qE Γ j Q = d5 Γ j Q := by
 simp only [qE,Measure.smul_apply,Measure.finsetSum_apply,
   JK,smul_eq_mul,d5,div_eq_mul_inv,mul_comm]
lemma JQ {E : Type*} [MeasurableSpace E] (μ : Measure E)
   (P Z U S : Set E) (hU : MeasurableSet U) :
   μ ((Z \ U) ∪ (P ∩ S)) + μ (Z ∩ U) ≤ μ Z + μ (P ∩ S) := by
 calc
   _ ≤ (μ (Z \ U) + μ (P ∩ S)) + μ (Z ∩ U) :=
     add_le_add_left (measure_union_le _ _) _
   _ = (μ (Z \ U) + μ (Z ∩ U)) + μ (P ∩ S) := by ac_rfl
   _ = _ := by rw [measure_sdiff_add_inter Z hU]
end
section
open Set Finset MeasureTheory
open scoped aE.Sparse ENNReal Classical
section
variable {Y : Type*} [DecidableEq Y]
def c7 {n : ℕ} (s : Finset Y) (hs : s.card=n+1) :
   (Fin (n+1) → ℝ) →ₗ[ℝ] (Y →₀ ℝ) :=
 (Finsupp.lmapDomain ℝ ℝ (fun i => (bD s hs i).val)).comp
   (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin (n+1))).symm.toLinearMap
omit [DecidableEq Y] in
lemma g3 {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
   (p : Fin (n+1) → ℝ) : bU s hs (c7 s hs p) = p := by
 ext i
 change (Finsupp.mapDomain (fun i => (bD s hs i).val)
   ((Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin (n+1))).symm p))
   (bD s hs i).val = p i
 have hi : Function.Injective (fun i => (bD s hs i).val) :=
   Subtype.val_injective.comp (bD s hs).injective
 rw [Finsupp.mapDomain_apply_of_injective hi]
 exact congrFun ((Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin (n+1))).apply_symm_apply p) i
omit [DecidableEq Y] in
lemma kD {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
   (p : Fin (n+1) → ℝ) : (c7 s hs p).support ⊆ s := by
 let f : Fin (n+1) ↪ Y := ⟨fun i => (bD s hs i).val,
   Subtype.val_injective.comp (bD s hs).injective⟩
 change (Finsupp.mapDomain f _).support ⊆ s
 rw [← Finsupp.embDomain_eq_mapDomain, Finsupp.support_embDomain]
 intro y hy
 obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
 exact (bD s hs i).property
lemma jd {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
   {p : Y →₀ ℝ} (hp : p.support ⊆ s) :
   c7 s hs (bU s hs p) = p := by
 let q := c7 s hs (bU s hs p)
 have hq := kD s hs (bU s hs p)
 ext y
 by_cases hy : y∈s
 · obtain ⟨i,hi⟩ := (bD s hs).surjective ⟨y,hy⟩
   have h := congrFun (g3 s hs (bU s hs p)) i
   change q (bD s hs i).val = p (bD s hs i).val at h
   simpa only [hi] using h
 · exact (Finsupp.notMem_support_iff.mp (fun h => hy (hq h))).trans
     (Finsupp.notMem_support_iff.mp (fun h => hy (hp h))).symm
omit [DecidableEq Y] in
lemma sO {n : ℕ} (s : Finset Y) (hs : s.card=n+1) :
   Function.Injective (c7 s hs) :=
 Function.HasLeftInverse.injective ⟨bU s hs,g3 s hs⟩
lemma Jk {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
   (Q : Set (Y →₀ ℝ)) (hQ : ∀ p∈Q,p.support⊆s) :
   c7 s hs ⁻¹' Q = bU s hs '' Q := by
 ext p
 constructor
 · intro hp
   exact ⟨c7 s hs p,hp,g3 s hs p⟩
 · rintro ⟨q,hq,rfl⟩
   change c7 s hs (bU s hs q)∈Q
   rw [jd s hs (hQ q hq)]
   exact hq
def kZ {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (s : Finset Y) (hs : s.card=n+1) (j : ℕ) :
   @Measure (Y →₀ ℝ) (borel (Y →₀ ℝ)) :=
 @Measure.map _ _ _ (borel (Y →₀ ℝ)) (c7 s hs) (qE Γ j)
lemma qd {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (s : Finset Y) (hs : s.card=n+1) (j : ℕ)
   (Q : Set (Y →₀ ℝ)) (hQ : ∀ p∈Q,p.support⊆s) :
   kZ Γ s hs j Q = d5 Γ j (bU s hs '' Q) := by
 let : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
 let : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
 unfold kZ
 have he : MeasurableEmbedding (c7 s hs) :=
   (c7 s hs).continuous_of_finiteDimensional.measurableEmbedding
     (sO s hs)
 rw [he.map_apply, Jk s hs Q hQ,D4]
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X]
lemma fG (s : Finset Y) {p : Y →₀ ℝ}
   (hp : p∈bZ s) : p.support⊆s := by
 have hh := intrinsicInterior_subset hp
 rw [show (aO s : Set (Y →₀ ℝ)) =
   (fun y => Finsupp.single y (1 : ℝ)) '' (s : Set Y) from Finset.coe_image] at hh
 rw [cw s] at hh
 exact hh.2.2
lemma qO {K : PreAbstractSimplicialComplex Y} {n : ℕ}
   (Γ : SimpleGraph Y)
   (Q : aF.cO (H := H) (X := X) (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (j : ℕ) (x : X) :
   kO Γ Q σ j x =
     kZ (gO Γ σ.val σ.property.2) σ.val σ.property.2 j
     (Q.P.val x ∩ bZ σ.val) := by
 symm
 exact qd _ _ _ _ _
   (fun p hp => fG σ.val hp.2)
end
section
open Finset Set MeasureTheory
variable {n : ℕ}
def dG (e : Equiv.Perm (Fin (n+1))) :
   (Fin (n+1) → ℝ) ≃ₗ[ℝ] (Fin (n+1) → ℝ) where
 toFun p := p ∘ e.symm
 invFun p := p ∘ e
 left_inv p := by ext i; simp
 right_inv p := by ext i; simp
 map_add' _ _ := rfl
 map_smul' _ _ := rfl
lemma Fe (e : Equiv.Perm (Fin (n+1))) (p : Fin (n+1) → ℝ) :
   ∑ i, dG e p i = ∑ i,p i := e.symm.sum_comp p
lemma BT (e : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) :
   dG e (Pi.single i 1) = Pi.single (e i) 1 := by
 ext j
 change (Pi.single i 1 : Fin (n+1) → ℝ) (e.symm j) = (Pi.single (e i) 1 : Fin (n+1) → ℝ) j
 simp only [Pi.single_apply]
 by_cases h : e.symm j = i
 · have he : j=e i := by simpa using congrArg e h
   simp [he]
 · have he : j≠e i := fun k => h (by simp [k])
   simp [h,he]
def gQ (u v : Fin (n+1)) : Fin (n+1) → ℝ := Pi.single u 1 - Pi.single v 1
lemma O5 (u v : Fin (n+1)) : ∑ i, gQ u v i = 0 := by
 simp [gQ,Pi.sub_apply,Finset.sum_sub_distrib]
lemma LX (e : Equiv.Perm (Fin (n+1))) (u v : Fin (n+1)) :
   dG e (gQ u v) = gQ (e u) (e v) := by
 simp only [gQ,map_sub,BT]
lemma I7 {p q : Fin (n+1) → ℝ}
   (hs : ∑ i,p i = ∑ i,q i) (he : ∀ i : Fin n,p i.succ=q i.succ) : p=q := by
 ext i
 induction i using Fin.cases with
 | zero =>
   rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at hs
   have hsum := Finset.sum_congr (s₁ := Finset.univ) (by rfl : (Finset.univ : Finset (Fin n))=Finset.univ)
     (fun i _ => he i)
   linarith
 | succ i => exact he i
lemma vW (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (x y : EuclideanSpace ℝ (Fin n)) :
   dH T hT x - dH T hT y =
     ∑ j, (x.ofLp j-y.ofLp j) • gQ
       ((aY T hT j).val.out.1) ((aY T hT j).val.out.2) := by
 apply I7
 · simp only [Pi.sub_apply,Finset.sum_sub_distrib]
   rw [show (∑ i,dH T hT x i)=1 from lX _,
     show (∑ i,dH T hT y i)=1 from lX _]
   simp only [sub_self,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
   rw [Finset.sum_comm]
   simp only [← Finset.mul_sum,O5,mul_zero,Finset.sum_const_zero]
 · intro i
   simp only [dH,iz,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
   change (∑ j, dL T hT i j * x.ofLp j) -
     (∑ j, dL T hT i j * y.ofLp j) = _
   rw [← Finset.sum_sub_distrib]
   apply Finset.sum_congr rfl
   intro j _
   have hc : dL T hT i j = gQ
       ((aY T hT j).val.out.1) ((aY T hT j).val.out.2) i.succ := by
     simp [dL,gd,dO,gQ,Pi.single_apply]
   rw [hc]
   ring
lemma B8 (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree) (j : Fin n) :
   e4 T hT (gQ ((aY T hT j).val.out.1)
     ((aY T hT j).val.out.2)) = WithLp.toLp 2 (Pi.single j 1) := by
 have hh := vW T hT (WithLp.toLp 2 (Pi.single j 1)) 0
 have hh' : dH T hT (WithLp.toLp 2 (Pi.single j 1)) - dH T hT 0 =
     gQ ((aY T hT j).val.out.1) ((aY T hT j).val.out.2) := by
   simpa only [WithLp.ofLp_zero,Pi.zero_apply,sub_zero,Pi.single_apply,
     ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using hh
 rw [← hh',map_sub,ko,ko,sub_zero]
def cZ (T U : SimpleGraph (Fin (n+1))) (hT : T.IsTree) (hU : U.IsTree)
   (e : T ≃g U) : Equiv.Perm (Fin n) :=
 (aY T hT).trans (e.mapEdgeSet.trans (aY U hU).symm)
lemma LJ (T U : SimpleGraph (Fin (n+1))) (hT : T.IsTree) (hU : U.IsTree)
   (e : T ≃g U) (j : Fin n) :
   (e ((aY T hT j).val.out.1) =
     (aY U hU (cZ T U hT hU e j)).val.out.1 ∧
    e ((aY T hT j).val.out.2) =
     (aY U hU (cZ T U hT hU e j)).val.out.2) ∨
   (e ((aY T hT j).val.out.1) =
     (aY U hU (cZ T U hT hU e j)).val.out.2 ∧
    e ((aY T hT j).val.out.2) =
     (aY U hU (cZ T U hT hU e j)).val.out.1) := by
 apply Sym2.eq_iff.mp
 have ho : s((aY U hU (cZ T U hT hU e j)).val.out.1,
     (aY U hU (cZ T U hT hU e j)).val.out.2) =
     (aY U hU (cZ T U hT hU e j)).val :=
   (aY U hU (cZ T U hT hU e j)).val.out_eq
 rw [ho]
 have h : aY U hU (cZ T U hT hU e j) =
     e.mapEdgeSet (aY T hT j) := by simp [cZ]
 rw [h]
 change s(e ((aY T hT j).val.out.1),e ((aY T hT j).val.out.2)) =
   Sym2.map e ((aY T hT j).val)
 have ho' : s((aY T hT j).val.out.1,(aY T hT j).val.out.2) =
     (aY T hT j).val := (aY T hT j).val.out_eq
 exact congrArg (Sym2.map e) ho'
lemma I8 (T U : SimpleGraph (Fin (n+1))) (hT : T.IsTree) (hU : U.IsTree)
   (e : T ≃g U) : ∃ ε : Fin n → ℝ, (∀ j, ε j ^ 2 = 1) ∧ ∀ j,
     dG e.toEquiv (gQ ((aY T hT j).val.out.1)
       ((aY T hT j).val.out.2)) = ε j •
     gQ ((aY U hU (cZ T U hT hU e j)).val.out.1)
       ((aY U hU (cZ T U hT hU e j)).val.out.2) := by
 classical
 have hh : ∀ j : Fin n, ∃ a : ℝ, a^2=1 ∧
     dG e.toEquiv (gQ ((aY T hT j).val.out.1)
       ((aY T hT j).val.out.2)) = a •
     gQ ((aY U hU (cZ T U hT hU e j)).val.out.1)
       ((aY U hU (cZ T U hT hU e j)).val.out.2) := by
   intro j
   rw [LX]
   change ∃ a : ℝ, a^2=1 ∧ gQ (e ((aY T hT j).val.out.1))
       (e ((aY T hT j).val.out.2)) = a •
     gQ ((aY U hU (cZ T U hT hU e j)).val.out.1)
       ((aY U hU (cZ T U hT hU e j)).val.out.2)
   rcases LJ T U hT hU e j with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
   · refine ⟨1,by norm_num,?_⟩
     simpa only [one_smul] using congrArg₂ gQ h₁ h₂
   · refine ⟨-1,by norm_num,?_⟩
     rw [h₁,h₂]
     simp [gQ]
 choose ε hε he using hh
 exact ⟨ε,hε,he⟩
def o7 (π : Equiv.Perm (Fin n)) (ε : Fin n → ℝ) :
   EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
 toFun x := WithLp.toLp 2 (fun j => ε (π.symm j) * x.ofLp (π.symm j))
 map_add' x y := by ext j; simp [mul_add]
 map_smul' a x := by ext j; simp [mul_left_comm]
lemma G7 (π : Equiv.Perm (Fin n)) (ε : Fin n → ℝ)
   (hε : ∀ j, ε j ^ 2 = 1) : Isometry (o7 π ε) := by
 apply AddMonoidHomClass.isometry_of_norm
 intro x
 have hsq : ‖o7 π ε x‖ ^ 2 = ‖x‖ ^ 2 := by
   simp only [EuclideanSpace.real_norm_sq_eq]
   change (∑ j, (ε (π.symm j) * x.ofLp (π.symm j)) ^ 2) = ∑ j,x.ofLp j ^ 2
   simp_rw [mul_pow,hε,one_mul]
   exact π.symm.sum_comp (fun j : Fin n => x.ofLp j ^ 2)
 nlinarith [norm_nonneg (o7 π ε x),norm_nonneg x]
lemma Nj (π : Equiv.Perm (Fin n)) (ε : Fin n → ℝ)
   (x : EuclideanSpace ℝ (Fin n)) : o7 π ε x =
     ∑ j, (x.ofLp j * ε j) • WithLp.toLp 2 (Pi.single (π j) 1) := by
 ext k
 change ε (π.symm k) * x.ofLp (π.symm k) =
   (∑ j, (x.ofLp j * ε j) • (WithLp.toLp 2 (Pi.single (π j) 1) : EuclideanSpace ℝ (Fin n))).ofLp k
 simp only [WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,
   Pi.single_apply]
 rw [Finset.sum_eq_single (π.symm k)]
 · simp [mul_comm]
 · intro j _ hj
   have hne : k ≠ π j := fun he => hj (by simpa using congrArg π.symm he.symm)
   simp [hne]
 · simp
lemma Mr (T U : SimpleGraph (Fin (n+1))) (hT : T.IsTree) (hU : U.IsTree)
   (e : T ≃g U) (ε : Fin n → ℝ)
   (he : ∀ j, dG e.toEquiv
     (gQ ((aY T hT j).val.out.1) ((aY T hT j).val.out.2)) =
     ε j • gQ ((aY U hU (cZ T U hT hU e j)).val.out.1)
       ((aY U hU (cZ T U hT hU e j)).val.out.2))
   (x y : EuclideanSpace ℝ (Fin n)) :
   e4 U hU (dG e.toEquiv (dH T hT x)) -
     e4 U hU (dG e.toEquiv (dH T hT y)) =
       o7 (cZ T U hT hU e) ε (x-y) := by
 rw [← map_sub,← map_sub,vW]
 simp_rw [map_sum,map_smul,he,map_smul,B8,smul_smul]
 rw [Nj]
 rfl
lemma En (T U : SimpleGraph (Fin (n+1))) (hT : T.IsTree) (hU : U.IsTree)
   (e : T ≃g U) : Isometry (fun x =>
     e4 U hU (dG e.toEquiv (dH T hT x))) := by
 obtain ⟨ε,hε,he⟩ := I8 T U hT hU e
 apply Isometry.of_dist_eq
 intro x y
 rw [dist_eq_norm,Mr T U hT hU e ε he,map_sub,← dist_eq_norm]
 exact (G7 _ ε hε).dist_eq x y
lemma N8 (T U : SimpleGraph (Fin (n+1))) (hT : T.IsTree) (hU : U.IsTree)
   (e : T ≃g U) (j : ℕ) (Q : Set (Fin (n+1) → ℝ))
   (hQ : Q ⊆ {p | ∑ i,p i=1}) :
   jS U hU j (dG e.toEquiv '' Q) = jS T hT j Q := by
 have hQ' : dG e.toEquiv '' Q ⊆ {p | ∑ i,p i=1} := by
   rintro _ ⟨p,hp,rfl⟩
   simpa only [Set.mem_ofPred_eq,Fe] using hQ hp
 unfold jS
 rw [oL U hU _ hQ']
 have hset : e4 U hU '' (dG e.toEquiv '' Q) =
     (fun x => e4 U hU (dG e.toEquiv (dH T hT x))) ''
       (dH T hT ⁻¹' Q) := by
   ext z
   constructor
   · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
     refine ⟨e4 T hT p,?_,?_⟩
     · simpa only [Set.mem_preimage,lY T hT p (hQ hp)] using hp
     · change e4 U hU (dG e.toEquiv (dH T hT (e4 T hT p))) = _
       rw [lY T hT p (hQ hp)]
   · rintro ⟨x,hx,rfl⟩
     exact ⟨_,⟨dH T hT x,hx,rfl⟩,rfl⟩
 rw [hset]
 exact (En T U hT hU e).euclideanHausdorffMeasure_image _
end
open MeasureTheory Set Finset
open scoped ENNReal
variable {n : ℕ}
def pO (Γ : SimpleGraph (Fin (n+1))) (e : Equiv.Perm (Fin (n+1))) :
   SpanningTree Γ ≃ SpanningTree (e.simpleGraph Γ) :=
 Equiv.subtypeEquiv e.simpleGraph (fun T => by
   constructor
   · rintro ⟨hle,ht⟩
     exact ⟨fun _ _ h => hle h, ((SimpleGraph.Iso.comap e.symm T).isTree_iff).mpr ht⟩
   · rintro ⟨hle,ht⟩
     refine ⟨?_,((SimpleGraph.Iso.comap e.symm T).isTree_iff).mp ht⟩
     intro v w hvw
     have h := hle (show (e.simpleGraph T).Adj (e v) (e w) by simpa using hvw)
     simpa using h)
lemma LL (Γ : SimpleGraph (Fin (n+1)))
   (e : Equiv.Perm (Fin (n+1))) (j : ℕ) (Q : Set (Fin (n+1) → ℝ))
   (hQ : Q ⊆ {p | ∑ i,p i=1}) :
   d5 (e.simpleGraph Γ) j (dG e '' Q) = d5 Γ j Q := by
 unfold d5
 rw [← Fintype.card_congr (pO Γ e)]
 congr 1
 rw [← (pO Γ e).sum_comp]
 apply Finset.sum_congr rfl
 intro T _
 exact N8 T.val (e.simpleGraph T.val) T.property.2
   (pO Γ e T).property.2 (SimpleGraph.Iso.comap e.symm T.val).symm j Q hQ
end aE.Sparse
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE
namespace Sparse
section
open Set Finset MeasureTheory
open scoped aE.Sparse ENNReal Classical
variable {Y Z : Type*} [DecidableEq Y] [DecidableEq Z]
lemma IU (e : Y ≃ Z) (y : Y) :
   Finsupp.domLCongr (R := ℝ) e (Finsupp.single y (1 : ℝ)) = Finsupp.single (e y) 1 := by
 ext z
 change (Finsupp.single y (1 : ℝ)) (e.symm z) = (Finsupp.single (e y) 1) z
 simp only [Finsupp.single_apply]
 have hh : y=e.symm z ↔ e y=z := ⟨fun h => by rw [h,Equiv.apply_symm_apply],
   fun h => by rw [←h,Equiv.symm_apply_apply]⟩
 simp [hh]
lemma q7 (e : Y ≃ Z) (s : Finset Y) :
   (aO (s.map e.toEmbedding) : Set (Z →₀ ℝ)) =
     Finsupp.domLCongr (R := ℝ) e '' (aO s : Set (Y →₀ ℝ)) := by
 simp only [aO,Finset.coe_image,Finset.coe_map,Set.image_image]
 congr 1
 funext y
 exact (IU e y).symm
lemma Ih (e : Y ≃ Z) (s : Finset Y) :
   bZ (s.map e.toEmbedding) = Finsupp.domLCongr (R := ℝ) e '' bZ s := by
 unfold bZ
 rw [q7]
 have hh : convexHull ℝ (Finsupp.domLCongr (R := ℝ) e '' (aO s : Set (Y →₀ ℝ))) =
     (r6 e).toAffineIsometryEquiv.toAffineIsometry ''
       convexHull ℝ (aO s : Set (Y →₀ ℝ)) :=
   ((Finsupp.domLCongr (R := ℝ) e).toLinearMap.image_convexHull _).symm
 rw [hh]
 exact (r6 e).toAffineIsometryEquiv.toAffineIsometry.intrinsicInterior_image _
def fD {n : ℕ} (e : Y ≃ Z) (s : Finset Y) (hs : s.card=n+1) :
   Equiv.Perm (Fin (n+1)) :=
 ((bD s hs).trans (Finset.equivMap e.toEmbedding s)).trans
   (bD (s.map e.toEmbedding) (by simpa using hs)).symm
omit [DecidableEq Y] [DecidableEq Z] in
lemma nW {n : ℕ} (e : Y ≃ Z) (s : Finset Y) (hs : s.card=n+1)
   (i : Fin (n+1)) :
   (bD (s.map e.toEmbedding) (by simpa using hs)
     (fD e s hs i)).val = e (bD s hs i).val := by
 simp [fD]
omit [DecidableEq Y] [DecidableEq Z] in
lemma Km {n : ℕ} (e : Y ≃ Z) (s : Finset Y) (hs : s.card=n+1)
   (Γ : SimpleGraph Y) (Δ : SimpleGraph Z)
   (he : ∀ u v,Δ.Adj (e u) (e v) ↔ Γ.Adj u v) :
   gO Δ (s.map e.toEmbedding) (by simpa using hs) =
     (fD e s hs).simpleGraph (gO Γ s hs) := by
 ext a b
 obtain ⟨u,rfl⟩ := (fD e s hs).surjective a
 obtain ⟨v,rfl⟩ := (fD e s hs).surjective b
 change Δ.Adj (bD (s.map e.toEmbedding) _ (fD e s hs u)).val
   (bD (s.map e.toEmbedding) _ (fD e s hs v)).val ↔
   Γ.Adj (bD s hs ((fD e s hs).symm (fD e s hs u))).val
     (bD s hs ((fD e s hs).symm (fD e s hs v))).val
 rw [nW,nW,
   Equiv.symm_apply_apply,Equiv.symm_apply_apply]
 exact he _ _
omit [DecidableEq Z] in
lemma Bc {n : ℕ} (e : Y ≃ Z) (s : Finset Y) (hs : s.card=n+1)
   (Γ : SimpleGraph Y) (Δ : SimpleGraph Z)
   (he : ∀ u v,Δ.Adj (e u) (e v) ↔ Γ.Adj u v) (j : ℕ)
   (Q : Set (Y →₀ ℝ)) (hQ : Q⊆convexHull ℝ (aO s : Set (Y →₀ ℝ))) :
   d5 (gO Δ (s.map e.toEmbedding) (by simpa using hs)) j
     (bU (s.map e.toEmbedding) (by simpa using hs) '' (Finsupp.domLCongr (R := ℝ) e '' Q)) =
     d5 (gO Γ s hs) j (bU s hs '' Q) := by
 rw [Km e s hs Γ Δ he,Set.image_image]
 have hi : (fun p => bU (s.map e.toEmbedding) (by simpa using hs)
     (Finsupp.domLCongr (R := ℝ) e p)) =
     (fun p => dG (fD e s hs) (bU s hs p)) :=
   funext (simplexCoordinates_relabel e s hs)
 rw [hi,← Set.image_image]
 apply LL
 rintro _ ⟨p,hp,rfl⟩
 exact jZ s hs (hQ hp)
end
open Finset Set
open scoped Pointwise Classical
variable {H Y : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
variable (K : PreAbstractSimplicialComplex Y) (n : ℕ)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
lemma qA (h : H) (s : Finset Y) :
   h • s=s.map (MulAction.toPerm h).toEmbedding := by
 ext y
 simp only [Finset.mem_smul_finset,Finset.mem_map]
 rfl
abbrev e5 : MulAction H (aP K n) where
 smul h σ := ⟨h • σ.val,by rw [qA]; exact hact h σ.val σ.property.1,
   by simpa only [Finset.card_smul_finset] using σ.property.2⟩
 one_smul σ := Subtype.ext (one_smul H σ.val)
 mul_smul h k σ := Subtype.ext (mul_smul h k σ.val)
lemma qW (σ : aP K n) :
   letI := e5 K n hact
   MulAction.stabilizer H σ=MulAction.stabilizer H σ.val := by
 let := e5 K n hact
 ext h
 change (h • σ=σ) ↔ h • σ.val=σ.val
 exact ⟨fun he => congrArg Subtype.val he,fun he => Subtype.ext he⟩
lemma d9 [IsCancelSMul H Y] (σ : aP K n) :
   letI := e5 K n hact
   Finite (MulAction.stabilizer H σ) := by
 let := e5 K n hact
 rw [qW K n hact]
 obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [σ.property.2]; omega : 0<σ.val.card)
 let f : MulAction.stabilizer H σ.val → σ.val := fun h => ⟨h.val • v,by
   have hh := Finset.smul_mem_smul_finset (a := h.val) hv
   rw [h.property] at hh
   exact hh⟩
 apply Finite.of_injective f
 intro h k he
 exact Subtype.ext (IsCancelSMul.right_cancel h.val k.val v (congrArg Subtype.val he))
end Sparse
namespace Sparse.f5
section
open scoped BigOperators Pointwise ENNReal
variable {H T : Type*} [Group H] [MulAction H T]
def representative (a : T) (b : MulAction.orbit H a) : H := b.property.choose
@[simp] lemma pU (a : T) (b : MulAction.orbit H a) :
   representative a b • a = b.val := b.property.choose_spec
def vN (a : T) : MulAction.orbit H a × MulAction.stabilizer H a ≃ H where
 toFun p := representative a p.1 * p.2.val
 invFun h := (⟨h • a,⟨h,rfl⟩⟩,⟨(representative a ⟨h • a,⟨h,rfl⟩⟩)⁻¹*h,by
   rw [MulAction.mem_stabilizer_iff,mul_smul]
   exact (eq_inv_smul_iff.mpr (pU a ⟨h • a,⟨h,rfl⟩⟩)).symm⟩)
 left_inv p := by
   have he : (representative a p.1 * p.2.val) • a = p.1.val := by
     rw [mul_smul, p.2.property,pU]
   apply Prod.ext
   · exact Subtype.ext he
   · apply Subtype.ext
     dsimp
     have hb : (⟨(representative a p.1 * p.2.val) • a,
         ⟨representative a p.1 * p.2.val,rfl⟩⟩ : MulAction.orbit H a) = p.1 := Subtype.ext he
     rw [hb,inv_mul_cancel_left]
 right_inv h := by simp
@[simp] lemma Cw (a : T)
   (p : MulAction.orbit H a × MulAction.stabilizer H a) :
   vN a p • a = p.1.val := by
 change (representative a p.1 * p.2.val) • a = _
 rw [mul_smul,p.2.property,pU]
lemma F5 (a : T) [Finite (MulAction.stabilizer H a)]
   (f : T → ℝ≥0∞) :
   (∑' h : H, f (h • a)) =
     (Nat.card (MulAction.stabilizer H a) : ℝ≥0∞) *
       ∑' b : MulAction.orbit H a, f b.val := by
 let := Fintype.ofFinite (MulAction.stabilizer H a)
 rw [← (vN (H := H) a).tsum_eq (fun h => f (h • a))]
 simp only [Cw]
 rw [ENNReal.tsum_prod (f := fun (b : MulAction.orbit H a) (_ : MulAction.stabilizer H a) => f b.val)]
 simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
 rw [ENNReal.tsum_mul_left,Nat.card_eq_fintype_card]
lemma KO (a : T) [Finite (MulAction.stabilizer H a)]
   (f : T → ℝ≥0∞) :
   (Nat.card (MulAction.stabilizer H a) : ℝ≥0∞)⁻¹ * (∑' h : H, f (h • a)) =
     ∑' b : MulAction.orbit H a, f b.val := by
 rw [F5,← mul_assoc]
 have hn : Nat.card (MulAction.stabilizer H a) ≠ 0 := Nat.card_pos.ne'
 rw [ENNReal.inv_mul_cancel (by exact_mod_cast hn) (by simp),one_mul]
lemma yI (a : T) [Finite (MulAction.stabilizer H a)]
   (f : T → ℝ≥0∞) :
   (Nat.card (MulAction.stabilizer H a) : ℝ≥0∞)⁻¹ * (∑' h : H, f (h⁻¹ • a)) =
     ∑' b : MulAction.orbit H a, f b.val := by
 have he : (∑' h : H, f (h⁻¹ • a)) = ∑' h : H, f (h • a) :=
   (Equiv.inv H).tsum_eq (fun h => f (h • a))
 rw [he]
 exact KO a f
lemma Jh (f : T → ℝ≥0∞)
   [∀ a : T, Finite (MulAction.stabilizer H a)] :
   (∑' o : MulAction.orbitRel.Quotient H T,
     (Nat.card (MulAction.stabilizer H o.out) : ℝ≥0∞)⁻¹ *
       ∑' h : H, f (h⁻¹ • o.out)) = ∑' a : T, f a := by
 simp only [yI]
 rw [← ENNReal.tsum_sigma]
 exact (MulAction.selfEquivSigmaOrbits H T).symm.tsum_eq f
end
section
open MeasureTheory Set
open scoped ENNReal
variable {H T X : Type*} [Group H] [MulAction H T] [MulAction H X]
 [Countable H] [Countable T] [MeasurableSpace X]
def jD (B : Set X) (f : T → X → ℝ≥0∞) (a : T) (h : H) (x : X) : ℝ≥0∞ :=
 B.indicator (f (h⁻¹ • a)) (h⁻¹ • x)
omit [Countable H] [Countable T] in
lemma C5 (μ : Measure X)
   (hμ : ∀ h : H,MeasurePreserving (fun x : X => h • x) μ μ)
   (B : Set X) (hB : MeasurableSet B) (f : T → X → ℝ≥0∞)
   (hf : ∀ a,Measurable (f a)) (a : T) (h : H) :
   Measurable (jD B f a h) :=
 ((hf (h⁻¹ • a)).indicator hB).comp (hμ h⁻¹).measurable
omit [Countable H] [Countable T] in
lemma E3 (μ : Measure X)
   (hμ : ∀ h : H,MeasurePreserving (fun x : X => h • x) μ μ)
   (B : Set X) (hB : MeasurableSet B) (f : T → X → ℝ≥0∞)
   (hf : ∀ a,Measurable (f a)) (a : T) (h : H) :
   (∫⁻ x,jD B f a h x ∂μ) = ∫⁻ x in B,f (h⁻¹ • a) x ∂μ := by
 unfold jD
 rw [(hμ h⁻¹).lintegral_comp ((hf _).indicator hB), lintegral_indicator hB]
lemma w9 (μ : Measure X)
   (hμ : ∀ h : H,MeasurePreserving (fun x : X => h • x) μ μ)
   (B : Set X) (hB : MeasurableSet B) (f : T → X → ℝ≥0∞)
   (hf : ∀ a,Measurable (f a))
   [∀ a : T, Finite (MulAction.stabilizer H a)] :
   (∑' o : MulAction.orbitRel.Quotient H T,
     (Nat.card (MulAction.stabilizer H o.out) : ℝ≥0∞)⁻¹ *
       ∫⁻ x,∑' h : H,jD B f o.out h x ∂μ) =
     ∫⁻ x in B,∑' a : T,f a x ∂μ := by
 calc
   _ = ∑' o : MulAction.orbitRel.Quotient H T,
     (Nat.card (MulAction.stabilizer H o.out) : ℝ≥0∞)⁻¹ *
       ∑' h : H,∫⁻ x in B,f (h⁻¹ • o.out) x ∂μ := by
         apply tsum_congr
         intro o
         congr 1
         rw [lintegral_tsum (fun h => (C5 μ hμ B hB f hf o.out h).aemeasurable)]
         exact tsum_congr (fun h => E3 μ hμ B hB f hf o.out h)
   _ = ∑' a : T,∫⁻ x in B,f a x ∂μ := Jh (fun a => ∫⁻ x in B,f a x ∂μ)
   _ = _ := (lintegral_tsum (fun a => (hf a).aemeasurable)).symm
end
open Set Finset MeasureTheory
open scoped Pointwise ENNReal Classical
variable {H T : Type*} [Group H] [MulAction H T]
variable [Finite (MulAction.orbitRel.Quotient H T)]
def jW : Finset T :=
 letI := Fintype.ofFinite (MulAction.orbitRel.Quotient H T)
 (Finset.univ : Finset (MulAction.orbitRel.Quotient H T)).image Quotient.out
lemma Qj (f : T → ℝ≥0∞) :
   (∑ a∈jW (H := H) (T := T), f a) =
     ∑' o : MulAction.orbitRel.Quotient H T,f o.out := by
 let := Fintype.ofFinite (MulAction.orbitRel.Quotient H T)
 rw [tsum_fintype]
 exact Finset.sum_image (fun a _ b _ h => Quotient.out_injective h)
end Sparse.f5
end aE
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE.Sparse
section
open MeasureTheory Set Finset
open scoped ENNReal
lemma wI {E A : Type*} [MeasurableSpace E] [Countable A]
   (μ : Measure E) (P Z : Set E) (U S : A → Set E)
   (hU : ∀ a,MeasurableSet (U a))
   (hd : Pairwise (fun a b => Disjoint (U a) (U b))) :
   μ ((Z \ ⋃ a,U a) ∪ (P ∩ ⋃ a,S a)) + ∑' a,μ (Z ∩ U a) ≤
     μ Z + ∑' a,μ (P ∩ S a) := by
 have hc : μ (Z ∩ ⋃ a,U a)=∑' a,μ (Z∩U a) := by
   calc
     μ (Z ∩ ⋃ a,U a) = (μ.restrict Z) (⋃ a,U a) := by
       rw [Measure.restrict_apply (MeasurableSet.iUnion hU),Set.inter_comm]
     _ = ∑' a,(μ.restrict Z) (U a) := measure_iUnion hd hU
     _ = _ := by
       apply tsum_congr
       intro a
       rw [Measure.restrict_apply (hU a),Set.inter_comm]
 rw [← hc]
 apply (JQ μ P Z _ _ (MeasurableSet.iUnion hU)).trans
 apply add_le_add_right
 rw [Set.inter_iUnion]
 exact measure_iUnion_le _
lemma Dj {E : Type*} [MeasurableSpace E] (μ : Measure E)
   (Z : Set E) {f : E → ℝ} (hf : Measurable f) :
   {t : ℝ | μ (Z ∩ {p | f p≤t}) ≠ μ (Z ∩ {p | f p<t})}.Countable := by
 have hh := countable_meas_le_ne_meas_lt (μ.restrict Z) (fun p => (-f p : ℝ))
 have hsub : {t : ℝ | μ (Z ∩ {p | f p≤t}) ≠ μ (Z ∩ {p | f p<t})} ⊆
     Neg.neg ⁻¹' {t : ℝ | (μ.restrict Z) {p | t≤ -f p} ≠
       (μ.restrict Z) {p | t < -f p}} := by
   intro t ht
   change μ (Z ∩ {p | f p≤t}) ≠ μ (Z ∩ {p | f p<t}) at ht
   change (μ.restrict Z) {p | -t≤ -f p} ≠ (μ.restrict Z) {p | -t < -f p}
   simpa only [neg_le_neg_iff,neg_lt_neg_iff,
     Measure.restrict_apply (measurableSet_le hf measurable_const),
     Measure.restrict_apply (measurableSet_lt hf measurable_const),Set.inter_comm] using ht
 exact (hh.preimage neg_injective).mono hsub
lemma zG {I I' M N ε : ℝ≥0∞}
   (hI : I<∞) (hmin : I≤I'+ε) (hgain : I'+M≤I+N) : M≤N+ε := by
 have hh : I+M≤I+(N+ε) := by
   calc
     I+M ≤ (I'+ε)+M := add_le_add_left hmin M
     _ = (I'+M)+ε := by ac_rfl
     _ ≤ (I+N)+ε := add_le_add_left hgain ε
     _ = I+(N+ε) := by ac_rfl
 exact (ENNReal.add_le_add_iff_left hI.ne).mp hh
lemma Cc {X T : Type*} [MeasurableSpace X]
   (μ : Measure X) (reps : Finset T) (w : T → ℝ≥0∞)
   (old new removed inserted : T → X → ℝ≥0∞)
   (hnew : ∀ σ∈reps,Measurable (new σ))
   (hold : ∀ σ∈reps,Measurable (old σ))
   (hgain : ∀ σ∈reps, ∀ x,new σ x+removed σ x≤old σ x+inserted σ x) :
   (∑ σ∈reps,w σ*∫⁻ x,new σ x ∂μ) + (∑ σ∈reps,w σ*∫⁻ x,removed σ x ∂μ) ≤
     (∑ σ∈reps,w σ*∫⁻ x,old σ x ∂μ) + (∑ σ∈reps,w σ*∫⁻ x,inserted σ x ∂μ) := by
 rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro σ hσ
 rw [← mul_add,← mul_add]
 apply mul_le_mul_right
 rw [← lintegral_add_left (hnew σ hσ) _, ← lintegral_add_left (hold σ hσ) _]
 exact lintegral_mono (hgain σ hσ)
lemma Ao {I I' : ℝ≥0∞} {ε : ℝ}
   (hI : I≠∞) (hI' : I'≠∞) (hε : 0≤ε) (hmin : I.toReal≤I'.toReal+ε) :
   I≤I'+ENNReal.ofReal ε := by
 apply (ENNReal.toReal_le_toReal hI (ENNReal.add_ne_top.mpr ⟨hI',ENNReal.ofReal_ne_top⟩)).mp
 rw [ENNReal.toReal_add hI' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε]
 exact hmin
end
open Finset Set MeasureTheory
open scoped Pointwise Classical aE.Sparse ENNReal
section
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)]
local instance : MulAction H (aP K n) := e5 K n hact.out
omit hact in
lemma N4 (Q : aF.cO (H := H) (X := X)
   (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)) (h : H) (x : X) :
   Q.P.val (h • x)=aF.push h '' Q.P.val x := by
 apply Set.Subset.antisymm
 · intro p hp
   refine ⟨aF.push h⁻¹ p,?_,?_⟩
   · simpa only [inv_smul_smul] using Q.jP h⁻¹ (h • x) p hp
   · simpa only [inv_inv] using aF.oZ h⁻¹ p
 · rintro _ ⟨p,hp,rfl⟩
   exact Q.jP h x p hp
def aZ (Γ : SimpleGraph Y)
   (Q : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (j : ℕ) (W : Set (Y →₀ ℝ)) (x : X) : ℝ≥0∞ :=
 d5 (gO Γ σ.val σ.property.2) j
   (bU σ.val σ.property.2 '' (Q.P.val x ∩ (bZ σ.val ∩ W)))
omit hact in
lemma l6 (Γ : SimpleGraph Y)
   (Q : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (j : ℕ) (W : Set (Y →₀ ℝ)) :
   IsLocallyConstant (aZ Γ Q σ j W) :=
 Q.P.localArea_locallyConstant _ _ (aO σ.val) ⟨σ.val,σ.property.1,rfl⟩
   _ (Set.inter_subset_left.trans intrinsicInterior_subset) j
include hact in
lemma zU (Γ : SimpleGraph Y)
   (hΓ : ∀ (h : H) u v,Γ.Adj (h • u) (h • v) ↔ Γ.Adj u v)
   (Q : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (j : ℕ) (W : Set (Y →₀ ℝ)) (h : H) (x : X) :
   aZ Γ Q (h • σ) j (aF.push h '' W) (h • x) =
     aZ Γ Q σ j W x := by
 have hi : bZ (h • σ).val=aF.push h '' bZ σ.val := by
   change bZ (h • σ.val)=_
   rw [qA]
   exact Ih (MulAction.toPerm h) σ.val
 have he : Q.P.val (h • x) ∩ (bZ (h • σ).val ∩ aF.push h '' W) =
     aF.push h '' (Q.P.val x ∩ (bZ σ.val ∩ W)) := by
   rw [N4 Q h x,hi,Set.image_inter (aF.push h).injective,
     Set.image_inter (aF.push h).injective]
 unfold aZ
 rw [he]
 change d5 (gO Γ (h • σ.val) _) j
   (bU (h • σ.val) _ ''
     (aF.push h '' (Q.P.val x ∩ (bZ σ.val ∩ W)))) = _
 simpa only [← qA,aF.push] using Bc (MulAction.toPerm h) σ.val σ.property.2 Γ Γ
   (hΓ h) j _ (fun _ hp => intrinsicInterior_subset hp.2.1)
end
section
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)]
local instance : MulAction H (aP K n) := e5 K n hact.out
omit hact in
lemma e8 (Γ : SimpleGraph Y)
   (Q : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (j : ℕ) (W : Set (Y →₀ ℝ)) (x : X) :
   aZ Γ Q σ j W x =
     kZ (gO Γ σ.val σ.property.2) σ.val σ.property.2 j
       ((Q.P.val x ∩ bZ σ.val) ∩ W) := by
 rw [qd _ _ _ _ _
   (fun p hp => fG σ.val hp.1.2),Set.inter_assoc]
 rfl
omit hact in
lemma Ez (Γ : SimpleGraph Y)
   (Q : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (j : ℕ) (x : X) :
   aZ Γ Q σ j ∅ x=0 := by
 rw [e8]
 simp
def bR (B : Set X) (W : Set (Y →₀ ℝ)) (h : H) (x : X) : Set (Y →₀ ℝ) :=
 if h⁻¹ • x∈B then aF.push h '' W else ∅
include hact in
lemma w8 (Γ : SimpleGraph Y)
   (hΓ : ∀ (h : H) u v,Γ.Adj (h • u) (h • v) ↔ Γ.Adj u v)
   (Q : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (j : ℕ) (B : Set X) (W : Set (Y →₀ ℝ)) (h : H) (x : X) :
   aZ Γ Q σ j (bR B W h x) x =
     f5.jD B (fun σ x => aZ Γ Q σ j W x) σ h x := by
 by_cases hx : h⁻¹ • x∈B
 · simp only [bR,hx,ite_eq_left,f5.jD,Set.indicator_of_mem hx]
   simpa only [smul_inv_smul] using
     zU Γ hΓ Q (h⁻¹ • σ) j W h (h⁻¹ • x)
 · simp only [bR,hx,f5.jD,Set.indicator_of_notMem hx]
   exact Ez Γ Q σ j x
omit hact in
lemma tB [Countable H] (Γ : SimpleGraph Y)
   (P Z Z' : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (j : ℕ) (B : Set X) (U S : Set (Y →₀ ℝ)) (x : X)
   (hU : ∀ h : H, @MeasurableSet _ (borel (Y →₀ ℝ)) (bR B U h x))
   (hd : Pairwise (fun h k : H => Disjoint (bR B U h x) (bR B U k x)))
   (hnew : Z'.P.val x = (Z.P.val x \ ⋃ h : H,bR B U h x) ∪
     (P.P.val x ∩ ⋃ h : H,bR B S h x)) :
   kO Γ Z' σ j x + ∑' h : H,aZ Γ Z σ j (bR B U h x) x ≤
     kO Γ Z σ j x + ∑' h : H,aZ Γ P σ j (bR B S h x) x := by
 let : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
 simp only [qO,e8]
 have he : Z'.P.val x ∩ bZ σ.val =
     ((Z.P.val x ∩ bZ σ.val) \ ⋃ h : H,bR B U h x) ∪
     ((P.P.val x ∩ bZ σ.val) ∩ ⋃ h : H,bR B S h x) := by
   rw [hnew]
   ext p
   simp only [Set.mem_inter_iff,Set.mem_union,Set.mem_sdiff]
   tauto
 rw [he]
 exact wI _ _ _ _ _ hU hd
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [Countable H] [Countable Y] [IsCancelSMul H Y]
 [TopologicalSpace X] [MulAction H X] [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)]
local instance : MulAction H (aP K n) := e5 K n hact.out
local instance : Countable (aP K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : aP K n) : Finite (MulAction.stabilizer H σ) :=
 d9 K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (aP K n))]
lemma nL (Γ : SimpleGraph Y)
   (Q : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (μ : Measure X) (hμ : ∀ h : H,MeasurePreserving (fun x : X => h • x) μ μ)
   (j : ℕ) (B : Set X) (hB : MeasurableSet B) (W : Set (Y →₀ ℝ)) :
   (∑ σ∈f5.jW (H := H) (T := aP K n),
     (Nat.card (MulAction.stabilizer H σ.val) : ℝ≥0∞)⁻¹ *
       ∫⁻ x,∑' h : H,f5.jD B
         (fun σ x => aZ Γ Q σ j W x) σ h x ∂μ) =
     ∫⁻ x in B,∑' σ : aP K n,aZ Γ Q σ j W x ∂μ := by
 have hs (σ : aP K n) : MulAction.stabilizer H σ.val=MulAction.stabilizer H σ :=
   (qW K n hact.out σ).symm
 simp_rw [hs]
 rw [f5.Qj]
 exact f5.w9 μ hμ B hB _
   (fun σ => (l6 Γ Q σ j W).continuous.measurable)
lemma Bd (Γ : SimpleGraph Y)
   (hΓ : ∀ (h : H) u v,Γ.Adj (h • u) (h • v) ↔ Γ.Adj u v)
   (P Z Z' : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (μ : Measure X) (hμ : ∀ h : H,MeasurePreserving (fun x : X => h • x) μ μ)
   (j : ℕ) (B : Set X) (hB : MeasurableSet B) (U S : Set (Y →₀ ℝ))
   (hU : ∀ (x : X) (h : H), @MeasurableSet _ (borel (Y →₀ ℝ)) (bR B U h x))
   (hd : ∀ x, Pairwise (fun h k : H => Disjoint (bR B U h x) (bR B U k x)))
   (hnew : ∀ x,Z'.P.val x = (Z.P.val x \ ⋃ h : H,bR B U h x) ∪
     (P.P.val x ∩ ⋃ h : H,bR B S h x)) :
   gY Γ μ (f5.jW (H := H) (T := aP K n)) Z' j +
       (∫⁻ x in B,∑' σ : aP K n,aZ Γ Z σ j U x ∂μ) ≤
     gY Γ μ (f5.jW (H := H) (T := aP K n)) Z j +
       (∫⁻ x in B,∑' σ : aP K n,aZ Γ P σ j S x ∂μ) := by
 have hg := Cc μ (f5.jW (H := H) (T := aP K n))
   (fun σ => (Nat.card (MulAction.stabilizer H σ.val) : ℝ≥0∞)⁻¹)
   (fun σ x => kO Γ Z σ j x) (fun σ x => kO Γ Z' σ j x)
   (fun σ x => ∑' h : H,f5.jD B
     (fun σ x => aZ Γ Z σ j U x) σ h x)
   (fun σ x => ∑' h : H,f5.jD B
     (fun σ x => aZ Γ P σ j S x) σ h x)
   (fun σ _ => (jg Γ Z' σ j).continuous.measurable)
   (fun σ _ => (jg Γ Z σ j).continuous.measurable)
   (fun σ _ x => by
     simp_rw [← w8 Γ hΓ]
     exact tB Γ P Z Z' σ j B U S x (hU x) (hd x) (hnew x))
 rw [nL Γ Z μ hμ j B hB U,
   nL Γ P μ hμ j B hB S] at hg
 exact hg
end aE.Sparse
end
end OAI
end
section
namespace OAI
namespace aE.Sparse
open MeasureTheory Set
open scoped ENNReal
lemma Ew (f : ℝ → ℝ≥0∞) (hf : Measurable f)
   {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
   (∫⁻ t : ℝ, f t) = ENNReal.ofReal |a| * ∫⁻ s : ℝ, f (a * s + c) := by
 calc
   (∫⁻ t : ℝ, f t) = ∫⁻ t : ℝ, f (t + c) :=
     (lintegral_add_right_eq_self f c).symm
   _ = ENNReal.ofReal |a| * ∫⁻ s : ℝ, f (a * s + c) := by
     conv_lhs => rw [← Real.smul_map_volume_mul_left ha]
     have hh : Measurable (fun x : ℝ => f (x + c)) :=
       hf.comp (measurable_id.add_const c)
     rw [lintegral_smul_measure, lintegral_map hh (measurable_const_mul a)]
     rfl
section Product
variable {F : Type*} [MeasurableSpace F] (ν : Measure F) [SFinite ν]
def wA (Q : Set (ℝ × F)) (a c t : ℝ) : Set F :=
 {z | ((t - c) / a, z) ∈ Q}
lemma q5 {Q : Set (ℝ × F)} (hQ : MeasurableSet Q) (a c : ℝ) :
   Measurable (fun t : ℝ => ν (wA Q a c t)) := by
 exact (measurable_measure_prodMk_left hQ).comp ((measurable_id.sub_const c).div_const a)
lemma Jp {Q : Set (ℝ × F)} (hQ : MeasurableSet Q)
   {a : ℝ} (ha : 0 < a) (c r b : ℝ) :
   (∫⁻ t in Ioo r b, ν (wA Q a c t)) =
     ENNReal.ofReal a * (volume.prod ν)
       (Q ∩ {p | r < a * p.1 + c ∧ a * p.1 + c < b}) := by
 classical
 let g : ℝ → ℝ≥0∞ := (Ioo r b).indicator (fun t => ν (wA Q a c t))
 have hg : Measurable g := (q5 ν hQ a c).indicator measurableSet_Ioo
 have hs : MeasurableSet (Q ∩ {p : ℝ × F | r < a * p.1 + c ∧ a * p.1 + c < b}) := by
   exact hQ.inter ((measurableSet_lt measurable_const
     ((measurable_fst.const_mul a).add_const c)).inter
     (measurableSet_lt ((measurable_fst.const_mul a).add_const c) measurable_const))
 rw [← lintegral_indicator measurableSet_Ioo]
 change (∫⁻ t, g t) = _
 rw [Ew g hg (ne_of_gt ha) c, abs_of_pos ha, Measure.prod_apply hs]
 congr 1
 apply lintegral_congr
 intro s
 have he : (a * s + c - c) / a = s := by field_simp; ring
 by_cases h : r < a * s + c ∧ a * s + c < b
 · have hset : Prod.mk s ⁻¹' (Q ∩ {p : ℝ × F | r < a * p.1 + c ∧ a * p.1 + c < b}) =
       {z | (s,z) ∈ Q} := by ext z; simp [h]
   have hmem : a * s + c ∈ Ioo r b := h
   simp only [g, Set.indicator_of_mem hmem, wA, he, hset]
 · have hset : Prod.mk s ⁻¹' (Q ∩ {p : ℝ × F | r < a * p.1 + c ∧ a * p.1 + c < b}) = ∅ := by
     ext z; simp [h]
   have hmem : a * s + c ∉ Ioo r b := h
   simp only [g, Set.indicator_of_notMem hmem, hset, measure_empty]
end Product
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open scoped InnerProductSpace
noncomputable def Lh (u : E) (hu : ‖u‖ = 1) :
   WithLp 2 (ℝ × (ℝ ∙ u)ᗮ) ≃ₗᵢ[ℝ] E :=
 (LinearIsometryEquiv.withLpProdCongr 2
   (LinearIsometryEquiv.toSpanUnitSingleton u hu)
   (LinearIsometryEquiv.refl ℝ (ℝ ∙ u)ᗮ)).trans
   (ℝ ∙ u).orthogonalDecomposition.symm
lemma wZ (u : E) (hu : ‖u‖ = 1) :
   MeasurePreserving (fun p : ℝ × (ℝ ∙ u)ᗮ => p.1 • u + (p.2 : E))
     (volume.prod volume) volume := by
 have h := (Lh u hu).measurePreserving.comp
   (WithLp.volume_preserving_toLp ℝ (ℝ ∙ u)ᗮ)
 convert! h using 1
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma Cd (u : E) (hu : ‖u‖ = 1) (p : ℝ × (ℝ ∙ u)ᗮ) :
   ⟪u, p.1 • u + (p.2 : E)⟫_ℝ = p.1 := by
 rw [inner_add_right, inner_smul_right,
   Submodule.mem_orthogonal_singleton_iff_inner_right.mp p.2.property,
   real_inner_self_eq_norm_sq, hu]
 ring
noncomputable def nT (Q : Set E) (u : E) (a c t : ℝ) : ℝ≥0∞ :=
 volume {z : (ℝ ∙ u)ᗮ | ((t - c) / a) • u + (z : E) ∈ Q}
lemma Eo {Q : Set E} (hQ : MeasurableSet Q)
   (u : E) (hu : ‖u‖ = 1) {a : ℝ} (ha : 0 < a) (c r b : ℝ) :
   (∫⁻ t in Ioo r b, nT Q u a c t) =
     ENNReal.ofReal a * volume
       (Q ∩ {p | r < a * ⟪u, p⟫_ℝ + c ∧ a * ⟪u, p⟫_ℝ + c < b}) := by
 let φ : ℝ × (ℝ ∙ u)ᗮ → E := fun p => p.1 • u + (p.2 : E)
 have hφ : MeasurePreserving φ (volume.prod volume) volume := wZ u hu
 have hset : MeasurableSet
     (Q ∩ {p | r < a * ⟪u, p⟫_ℝ + c ∧ a * ⟪u, p⟫_ℝ + c < b}) := by
   have hf : Measurable (fun p => a * ⟪u, p⟫_ℝ + c) := by fun_prop
   exact hQ.inter ((measurableSet_lt measurable_const hf).inter
     (measurableSet_lt hf measurable_const))
 have hpre :
     φ ⁻¹' (Q ∩ {p | r < a * ⟪u, p⟫_ℝ + c ∧ a * ⟪u, p⟫_ℝ + c < b}) =
     (φ ⁻¹' Q) ∩ {p | r < a * p.1 + c ∧ a * p.1 + c < b} := by
   ext p
   simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, φ,
     Cd u hu p]
 calc
   _ = ENNReal.ofReal a * (volume.prod volume)
       ((φ ⁻¹' Q) ∩ {p | r < a * p.1 + c ∧ a * p.1 + c < b}) :=
     Jp volume (hφ.measurable hQ) ha c r b
   _ = _ := by rw [← hpre, hφ.measure_preimage hset.nullMeasurableSet]
lemma B9 {Q : Set E} (hQ : MeasurableSet Q)
   (u : E) (hu : ‖u‖ = 1) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (c r b : ℝ) :
   (∫⁻ t in Ioo r b, nT Q u a c t) ≤
     volume (Q ∩ {p | a * ⟪u, p⟫_ℝ + c ≤ b}) := by
 rw [Eo hQ u hu ha]
 calc
   _ ≤ 1 * volume (Q ∩ {p | r < a * ⟪u, p⟫_ℝ + c ∧ a * ⟪u, p⟫_ℝ + c < b}) := by
     gcongr
     simpa using ENNReal.ofReal_le_ofReal ha1
   _ ≤ _ := by
     rw [one_mul]
     exact measure_mono (fun p hp => ⟨hp.1, hp.2.2.le⟩)
end aE.Sparse
end OAI
end
section
namespace OAI
namespace aE.Sparse
section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [MeasurableSpace E] [BorelSpace E] in
lemma Ky (u : E) (hu : ‖u‖ = 1) :
   Module.finrank ℝ (ℝ ∙ u)ᗮ = Module.finrank ℝ E - 1 := by
 have hne : u ≠ 0 := by intro h; simp [h] at hu
 have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
 rw [finrank_span_singleton hne] at h
 omega
lemma pI (Q : Set E) (u : E) (hu : ‖u‖ = 1)
   {a : ℝ} (ha : a ≠ 0) (c t : ℝ) :
   nT Q u a c t =
     μHE[Module.finrank ℝ E - 1] (Q ∩ {p | a * ⟪u,p⟫_ℝ + c = t}) := by
 let φ : (ℝ ∙ u)ᗮ → E := fun z => ((t-c)/a) • u + (z : E)
 have hφ : Isometry φ := (isometry_add_left (((t-c)/a) • u)).comp isometry_subtype_coe
 have himage : φ '' {z | φ z ∈ Q} = Q ∩ {p | a * ⟪u,p⟫_ℝ+c=t} := by
   ext p
   constructor
   · rintro ⟨z,hz,rfl⟩
     refine ⟨hz,?_⟩
     dsimp [φ]
     rw [Cd u hu (((t-c)/a),z)]
     field_simp
     ring
   · rintro ⟨hp,ht⟩
     change a * ⟪u,p⟫_ℝ+c=t at ht
     have hpu : ⟪u,p⟫_ℝ = (t-c)/a := by apply (eq_div_iff ha).mpr; linarith
     have hz : p - ((t-c)/a) • u ∈ (ℝ ∙ u)ᗮ := by
       apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
       rw [inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,hu,hpu]
       ring
     refine ⟨⟨p - ((t-c)/a) • u,hz⟩,?_,?_⟩
     · dsimp [φ]
       simpa only [add_sub_cancel] using hp
     · dsimp [φ]
       abel
 rw [← himage,hφ.euclideanHausdorffMeasure_image]
 rw [← Ky u hu,InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
 rfl
lemma u6 {Q : Set E} (hQ : MeasurableSet Q)
   (u : E) (hu : ‖u‖ = 1) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (c r b : ℝ) :
   (∫⁻ t in Ioo r b, μHE[Module.finrank ℝ E - 1]
     (Q ∩ {p | a * ⟪u,p⟫_ℝ+c=t})) ≤
     μHE[Module.finrank ℝ E] (Q ∩ {p | a * ⟪u,p⟫_ℝ+c ≤ b}) := by
 simp_rw [← pI Q u hu ha.ne',
   InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
 exact B9 hQ u hu ha ha1 c r b
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma wL (Q : Set E) (d : ℕ) (c r b : ℝ) :
   (∫⁻ t in Ioo r b, μHE[d] (Q ∩ { _p : E | c=t})) = 0 := by
 apply lintegral_eq_zero_of_ae_eq_zero
 filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne c)] with t ht
 have he : { _p : E | c=t} = ∅ := by ext p; simp [Ne.symm ht]
 simp only [he,inter_empty,measure_empty,Pi.zero_apply]
lemma rS {Q : Set E} (hQ : MeasurableSet Q)
   (g : E) (hg : ‖g‖ ≤ 1) (c r b : ℝ) :
   (∫⁻ t in Ioo r b, μHE[Module.finrank ℝ E - 1]
     (Q ∩ {p | ⟪g,p⟫_ℝ+c=t})) ≤
     μHE[Module.finrank ℝ E] (Q ∩ {p | ⟪g,p⟫_ℝ+c ≤ b}) := by
 by_cases hzero : g = 0
 · subst g
   simp only [inner_zero_left,zero_add]
   rw [wL]
   exact bot_le
 · let u := (‖g‖⁻¹ : ℝ) • g
   have ha : 0 < ‖g‖ := norm_pos_iff.mpr hzero
   have hu : ‖u‖ = 1 := by simp [u,norm_smul,ha.ne']
   have he (p : E) : ‖g‖ * ⟪u,p⟫_ℝ = ⟪g,p⟫_ℝ := by
     dsimp [u]
     rw [inner_smul_left]
     simp [ha.ne']
   simpa only [he] using u6 hQ u hu ha hg c r b
lemma tO {Q : Set E} (hQ : MeasurableSet Q)
   (g : E) (c : ℝ) : Measurable (fun t : ℝ =>
     μHE[Module.finrank ℝ E - 1] (Q ∩ {p | ⟪g,p⟫_ℝ+c=t})) := by
 by_cases hz : g = 0
 · subst g
   have he : (fun t : ℝ => μHE[Module.finrank ℝ E - 1]
       (Q ∩ {p : E | ⟪(0:E),p⟫_ℝ+c=t})) =
       fun t => if t=c then μHE[Module.finrank ℝ E - 1] Q else 0 := by
     funext t
     by_cases ht : t=c
     · simp [ht]
     · simp [ht,Ne.symm ht]
   rw [he]
   exact Measurable.ite (measurableSet_singleton c) measurable_const measurable_const
 · let u := (‖g‖⁻¹ : ℝ) • g
   have ha : 0 < ‖g‖ := norm_pos_iff.mpr hz
   have hu : ‖u‖ = 1 := by simp [u,norm_smul,ha.ne']
   have he (p : E) : ‖g‖ * ⟪u,p⟫_ℝ = ⟪g,p⟫_ℝ := by
     dsimp [u]
     rw [inner_smul_left]
     simp [ha.ne']
   let φ : ℝ × (ℝ ∙ u)ᗮ → E := fun p => p.1 • u + (p.2 : E)
   have hφ : Continuous φ := by fun_prop
   have hm := q5 (volume : Measure (ℝ ∙ u)ᗮ)
     (hQ.preimage hφ.measurable) ‖g‖ c
   convert hm using 1
   funext t
   change _ = nT Q u ‖g‖ c t
   rw [pI Q u hu ha.ne']
   simp_rw [he]
end
section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F]
 [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
 [MeasurableSpace F] [BorelSpace F] in
lemma pC (e : F →ᵃⁱ[ℝ] E) (g : E) (c : ℝ) :
   ∃ g' : F, ‖g'‖ ≤ ‖g‖ ∧ ∀ x,
     ⟪g,e x⟫_ℝ+c = ⟪g',x⟫_ℝ+(⟪g,e 0⟫_ℝ+c) := by
 let l : F →L[ℝ] ℝ := (innerSL ℝ g).comp e.linearIsometry.toContinuousLinearMap
 let g' := (InnerProductSpace.toDual ℝ F).symm l
 have hg' (x : F) : ⟪g',x⟫_ℝ = ⟪g,e.linearIsometry x⟫_ℝ :=
   InnerProductSpace.toDual_symm_apply
 refine ⟨g',?_,?_⟩
 · calc ‖g'‖ = ‖l‖ := (InnerProductSpace.toDual ℝ F).symm.norm_map l
        _ ≤ ‖g‖ := by
          apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
          intro x
          change ‖⟪g,e.linearIsometry x⟫_ℝ‖ ≤ ‖g‖*‖x‖
          simpa only [e.linearIsometry.norm_map] using norm_inner_le_norm g (e.linearIsometry x)
 · intro x
   have he : e x = e.linearIsometry x + e 0 := by
     have hh := e.map_vadd (0:F) x
     simpa only [vadd_eq_add,add_zero] using hh
   rw [he,inner_add_right,hg']
   ring
omit [FiniteDimensional ℝ E] in
lemma vO {Q : Set F} (hQ : MeasurableSet Q)
   (e : F →ᵃⁱ[ℝ] E) (f : E → ℝ) (g : F) (hg : ‖g‖ ≤ 1) (c : ℝ)
   (hbranch : ∀ x ∈ Q, f (e x) = ⟪g,x⟫_ℝ+c) (r b : ℝ) :
   (∫⁻ t in Ioo r b, μHE[Module.finrank ℝ F - 1]
     ((e '' Q) ∩ {p | f p=t})) ≤
     μHE[Module.finrank ℝ F] ((e '' Q) ∩ {p | f p ≤ b}) := by
 have hslice (t : ℝ) : (e '' Q) ∩ {p | f p=t} =
     e '' (Q ∩ {x | ⟪g,x⟫_ℝ+c=t}) := by
   ext p
   constructor
   · rintro ⟨⟨x,hx,rfl⟩,ht⟩
     exact ⟨x,⟨hx,(hbranch x hx).symm.trans ht⟩,rfl⟩
   · rintro ⟨x,⟨hx,ht⟩,rfl⟩
     exact ⟨⟨x,hx,rfl⟩,(hbranch x hx).trans ht⟩
 have hball : (e '' Q) ∩ {p | f p ≤ b} =
     e '' (Q ∩ {x | ⟪g,x⟫_ℝ+c ≤ b}) := by
   ext p
   constructor
   · rintro ⟨⟨x,hx,rfl⟩,ht⟩
     exact ⟨x,⟨hx,by simpa only [Set.mem_ofPred_eq,← hbranch x hx] using ht⟩,rfl⟩
   · rintro ⟨x,⟨hx,ht⟩,rfl⟩
     exact ⟨⟨x,hx,rfl⟩,by simpa only [Set.mem_ofPred_eq,hbranch x hx] using ht⟩
 simp_rw [hslice,hball,e.isometry.euclideanHausdorffMeasure_image]
 exact rS hQ g hg c r b
omit [FiniteDimensional ℝ E] in
lemma BH {Q : Set F} (hQ : MeasurableSet Q)
   (e : F →ᵃⁱ[ℝ] E) (f : E → ℝ) (g : F) (c : ℝ)
   (hbranch : ∀ x ∈ Q, f (e x) = ⟪g,x⟫_ℝ+c) :
   Measurable (fun t : ℝ => μHE[Module.finrank ℝ F - 1]
     ((e '' Q) ∩ {p | f p=t})) := by
 have hslice (t : ℝ) : (e '' Q) ∩ {p | f p=t} =
     e '' (Q ∩ {x | ⟪g,x⟫_ℝ+c=t}) := by
   ext p
   constructor
   · rintro ⟨⟨x,hx,rfl⟩,ht⟩
     exact ⟨x,⟨hx,(hbranch x hx).symm.trans ht⟩,rfl⟩
   · rintro ⟨x,⟨hx,ht⟩,rfl⟩
     exact ⟨⟨x,hx,rfl⟩,(hbranch x hx).trans ht⟩
 simp_rw [hslice,e.isometry.euclideanHausdorffMeasure_image]
 exact tO hQ g c
end
open MeasureTheory Set Finset
open scoped ENNReal InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [MeasurableSpace E] [BorelSpace E] in
lemma CH (S : Submodule ℝ E) (d : ℕ)
   (hS : Module.finrank ℝ S ≤ d) (hd : d ≤ Module.finrank ℝ E) :
   ∃ W : Submodule ℝ E, S ≤ W ∧ Module.finrank ℝ W = d := by
 induction d, hS using Nat.le_induction with
 | base => exact ⟨S,le_rfl,rfl⟩
 | succ k hk ih =>
   obtain ⟨W,hSW,hW⟩ := ih (by omega)
   obtain ⟨v,hv⟩ := W.exists_of_finrank_lt (by omega)
   have hvW : v ∉ W := by simpa using hv 1 one_ne_zero
   exact ⟨W ⊔ Submodule.span ℝ {v},hSW.trans le_sup_left,by
     rw [Submodule.finrank_sup_span_singleton hvW,hW]⟩
omit [MeasurableSpace E] [BorelSpace E] in
lemma oW (s : Finset E) (hs : s.Nonempty) (d : ℕ)
   (hsd : s.card ≤ d+1) (hd : d ≤ Module.finrank ℝ E) :
   ∃ e : EuclideanSpace ℝ (Fin d) →ᵃⁱ[ℝ] E,
     convexHull ℝ (s : Set E) ⊆ Set.range e := by
 have hc : Fintype.card s = (s.card-1)+1 := by
   rw [Fintype.card_coe]; have := Finset.card_pos.mpr hs; omega
 have hdim := finrank_vectorSpan_range_le ℝ ((↑) : s → E) hc
 rw [Subtype.range_coe_subtype] at hdim
 obtain ⟨W,hW,hWd⟩ := CH (vectorSpan ℝ (s : Set E)) d
   (hdim.trans (by omega)) hd
 obtain ⟨c,hc⟩ := hs
 let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hWd)
 let l : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] E := W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
 let e : EuclideanSpace ℝ (Fin d) →ᵃⁱ[ℝ] E :=
   (AffineIsometryEquiv.vaddConst ℝ c).toAffineIsometry.comp l.toAffineIsometry
 refine ⟨e,?_⟩
 intro p hp
 have hspan : p-c ∈ W := by
   apply hW
   have hsp : vectorSpan ℝ (convexHull ℝ (s : Set E)) = vectorSpan ℝ (s : Set E) := by
     rw [← direction_affineSpan,affineSpan_convexHull,direction_affineSpan]
   rw [← hsp]
   exact vsub_mem_vectorSpan ℝ hp (subset_convexHull ℝ (s : Set E) hc)
 refine ⟨b.repr ⟨p-c,hspan⟩,?_⟩
 change (↑(b.repr.symm (b.repr ⟨p-c,hspan⟩)) : E)+c=p
 rw [b.repr.symm_apply_apply]
 simp
lemma Kk (s : Finset E) (d : ℕ) (hsd : s.card ≤ d+1)
   (hd : d ≤ Module.finrank ℝ E) {Q : Set E} (hQ : MeasurableSet Q)
   (hQs : Q ⊆ convexHull ℝ (s : Set E)) (f : E → ℝ) (g : E) (hg : ‖g‖ ≤ 1)
   (c : ℝ) (hf : ∀ p ∈ Q, f p=⟪g,p⟫_ℝ+c) (r b : ℝ) :
   (∫⁻ t in Ioo r b, μHE[d-1] (Q ∩ {p | f p=t})) ≤
     μHE[d] (Q ∩ {p | f p ≤ b}) := by
 by_cases hs : s.Nonempty
 · obtain ⟨e,he⟩ := oW s hs d hsd hd
   have hQr : Q ⊆ Set.range e := hQs.trans he
   have heQ : e '' (e ⁻¹' Q) = Q := Set.image_preimage_eq_of_subset hQr
   obtain ⟨g',hg',hb⟩ := pC e g c
   have hbranch : ∀ x ∈ e ⁻¹' Q, f (e x)=⟪g',x⟫_ℝ+(⟪g,e 0⟫_ℝ+c) := by
     intro x hx; rw [hf _ hx,hb]
   have hh := vO (e.continuous.measurable hQ)
     e f g' (hg'.trans hg) (⟪g,e 0⟫_ℝ+c) hbranch r b
   simpa only [heQ,finrank_euclideanSpace_fin] using hh
 · have he : s=∅ := Finset.not_nonempty_iff_eq_empty.mp hs
   have hQe : Q=∅ := by apply Set.eq_empty_of_subset_empty; simpa [he] using hQs
   simp [hQe]
lemma nO (s : Finset E) (d : ℕ) (hsd : s.card ≤ d+1)
   (hd : d ≤ Module.finrank ℝ E) {Q : Set E} (hQ : MeasurableSet Q)
   (hQs : Q ⊆ convexHull ℝ (s : Set E)) (f : E → ℝ) (g : E)
   (c : ℝ) (hf : ∀ p ∈ Q, f p=⟪g,p⟫_ℝ+c) :
   Measurable (fun t : ℝ => μHE[d-1] (Q ∩ {p | f p=t})) := by
 by_cases hs : s.Nonempty
 · obtain ⟨e,he⟩ := oW s hs d hsd hd
   have hQr : Q ⊆ Set.range e := hQs.trans he
   have heQ : e '' (e ⁻¹' Q) = Q := Set.image_preimage_eq_of_subset hQr
   obtain ⟨g',_,hb⟩ := pC e g c
   have hbranch : ∀ x ∈ e ⁻¹' Q, f (e x)=⟪g',x⟫_ℝ+(⟪g,e 0⟫_ℝ+c) := by
     intro x hx; rw [hf _ hx,hb]
   have hh := BH (e.continuous.measurable hQ)
     e f g' (⟪g,e 0⟫_ℝ+c) hbranch
   simpa only [heQ,finrank_euclideanSpace_fin] using hh
 · have he : s=∅ := Finset.not_nonempty_iff_eq_empty.mp hs
   have hQe : Q=∅ := by apply Set.eq_empty_of_subset_empty; simpa [he] using hQs
   simp only [hQe,Set.empty_inter,measure_empty]
   exact measurable_const
lemma DB {k : ℕ} (s : Fin k → Finset E) (d : ℕ)
   (hs : ∀ i, (s i).card ≤ d+1) (hd : d ≤ Module.finrank ℝ E)
   (Q : Fin k → Set E) (hQ : ∀ i, MeasurableSet (Q i))
   (hQs : ∀ i, Q i ⊆ convexHull ℝ (s i : Set E)) (f : E → ℝ)
   (g : Fin k → E) (hg : ∀ i, ‖g i‖ ≤ 1) (c : Fin k → ℝ)
   (hf : ∀ i p, p ∈ Q i → f p=⟪g i,p⟫_ℝ+c i) (r b : ℝ) :
   (∫⁻ t in Ioo r b, μHE[d-1] ((⋃ i, Q i) ∩ {p | f p=t})) ≤
     μHE[d] ((⋃ i, Q i) ∩ {p | f p ≤ b}) := by
 let W := disjointed Q
 have hW (i : Fin k) : MeasurableSet (W i) :=
   disjointedRec (fun _ j ht => ht.diff (hQ j)) (hQ i)
 have hsub (i : Fin k) : W i ⊆ Q i := disjointed_subset Q i
 have hcover : (⋃ i, W i) = ⋃ i, Q i := iUnion_disjointed
 have hdisj : Pairwise fun i j => Disjoint (W i) (W j) := disjoint_disjointed Q
 have hslice (t : ℝ) : ((⋃ i,W i) ∩ {p | f p=t}) =
     ⋃ i, W i ∩ {p | f p=t} := Set.iUnion_inter _ _
 have hball : ((⋃ i,W i) ∩ {p | f p ≤ b}) =
     ⋃ i, W i ∩ {p | f p ≤ b} := Set.iUnion_inter _ _
 have hm (i : Fin k) : MeasurableSet (W i ∩ {p | f p ≤ b}) := by
   have he : W i ∩ {p | f p ≤ b} = W i ∩ {p | ⟪g i,p⟫_ℝ+c i ≤ b} := by
     ext p; constructor <;> rintro ⟨hp,ht⟩
     · exact ⟨hp,by simpa only [Set.mem_ofPred_eq,← hf i p (hsub i hp)] using ht⟩
     · exact ⟨hp,by simpa only [Set.mem_ofPred_eq,hf i p (hsub i hp)] using ht⟩
   rw [he]
   exact (hW i).inter (measurableSet_le (by fun_prop) measurable_const)
 rw [← hcover]
 calc
   _ ≤ ∫⁻ t in Ioo r b, ∑ i, μHE[d-1] (W i ∩ {p | f p=t}) := by
     apply lintegral_mono
     intro t
     dsimp only
     rw [hslice]
     simpa only [tsum_fintype] using measure_iUnion_le (μ := μHE[d-1])
       (fun i => W i ∩ {p | f p=t})
   _ = ∑ i, ∫⁻ t in Ioo r b, μHE[d-1] (W i ∩ {p | f p=t}) := by
     apply lintegral_finsetSum
     intro i _
     exact nO (s i) d (hs i) hd (hW i)
       ((hsub i).trans (hQs i)) f (g i) (c i) (fun p hp => hf i p (hsub i hp))
   _ ≤ ∑ i, μHE[d] (W i ∩ {p | f p ≤ b}) := by
     apply Finset.sum_le_sum
     intro i _
     exact Kk (s i) d (hs i) hd (hW i)
       ((hsub i).trans (hQs i)) f (g i) (hg i) (c i) (fun p hp => hf i p (hsub i hp)) r b
   _ = _ := by
     rw [hball,measure_iUnion]
     · exact (tsum_fintype _).symm
     · intro i j hij
       exact (hdisj hij).mono inter_subset_left inter_subset_left
     · exact hm
lemma JR {I : Type*} [Fintype I]
   (s : I → Finset E) (d : ℕ) (hs : ∀ i, (s i).card ≤ d+1)
   (hd : d ≤ Module.finrank ℝ E)
   (Q : I → Set E) (hQ : ∀ i, MeasurableSet (Q i))
   (hQs : ∀ i, Q i ⊆ convexHull ℝ (s i : Set E))
   (f : E → ℝ) (g : I → E) (hg : ∀ i, ‖g i‖ ≤ 1) (c : I → ℝ)
   (hf : ∀ i p, p ∈ Q i → f p = ⟪g i,p⟫_ℝ+c i) (r b : ℝ) :
   (∫⁻ t in Ioo r b, μHE[d-1] ((⋃ i, Q i) ∩ {p | f p=t})) ≤
     μHE[d] ((⋃ i, Q i) ∩ {p | f p ≤ b}) := by
 classical
 let e := (Fintype.equivFin I).symm
 have he : (⋃ j, Q (e j)) = ⋃ i, Q i := e.surjective.iUnion_comp Q
 rw [← he]
 exact DB (fun j => s (e j)) d (fun j => hs (e j)) hd
   (fun j => Q (e j)) (fun j => hQ (e j)) (fun j => hQs (e j)) f
   (fun j => g (e j)) (fun j => hg (e j)) (fun j => c (e j))
   (fun j => hf (e j)) r b
lemma Nh {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
   (s : I → Finset E) (d : ℕ) (hs : ∀ i, (s i).card ≤ d+1)
   (hd : d ≤ Module.finrank ℝ E)
   (Q : I → Set E) (hQ : ∀ i, MeasurableSet (Q i))
   (hQs : ∀ i, Q i ⊆ convexHull ℝ (s i : Set E))
   (g : I → J → E) (hg : ∀ i j, ‖g i j‖ ≤ 1) (c : I → J → ℝ)
   (f : E → ℝ)
   (hf : ∀ i p, p ∈ Q i → f p = Finset.univ.sup' Finset.univ_nonempty
     (fun j => ⟪g i j,p⟫_ℝ+c i j)) (r b : ℝ) :
   (∫⁻ t in Ioo r b, μHE[d-1] ((⋃ i, Q i) ∩ {p | f p=t})) ≤
     μHE[d] ((⋃ i, Q i) ∩ {p | f p ≤ b}) := by
 classical
 let W (a : I × J) := Q a.1 ∩ ⋂ j, {p | ⟪g a.1 j,p⟫_ℝ+c a.1 j ≤
   ⟪g a.1 a.2,p⟫_ℝ+c a.1 a.2}
 have hW (a : I × J) : MeasurableSet (W a) := by
   exact (hQ a.1).inter (MeasurableSet.iInter fun j =>
     measurableSet_le (by fun_prop) (by fun_prop))
 have hWQ (a : I × J) : W a ⊆ Q a.1 := inter_subset_left
 have hcover : (⋃ a, W a) = ⋃ i, Q i := by
   apply Set.Subset.antisymm
   · simp only [iUnion_subset_iff]
     intro a
     exact (hWQ a).trans (subset_iUnion Q a.1)
   · intro p hp
     obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
     obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
       (fun j => ⟪g i j,p⟫_ℝ+c i j)
     apply Set.mem_iUnion.mpr
     refine ⟨(i,j),hi,Set.mem_iInter.mpr ?_⟩
     intro l
     change ⟪g i l,p⟫_ℝ+c i l ≤ ⟪g i j,p⟫_ℝ+c i j
     rw [← hj]
     exact Finset.le_sup' (fun j => ⟪g i j,p⟫_ℝ+c i j) (Finset.mem_univ l)
 have hbranch (a : I × J) (p : E) (hp : p ∈ W a) :
     f p = ⟪g a.1 a.2,p⟫_ℝ+c a.1 a.2 := by
   rw [hf a.1 p hp.1]
   apply le_antisymm
   · exact Finset.sup'_le _ _ (fun j _ => Set.mem_iInter.mp hp.2 j)
   · exact Finset.le_sup' (fun j => ⟪g a.1 j,p⟫_ℝ+c a.1 j) (Finset.mem_univ a.2)
 rw [← hcover]
 exact JR (fun a => s a.1) d (fun a => hs a.1) hd W hW
   (fun a => (hWQ a).trans (hQs a.1)) f (fun a => g a.1 a.2)
   (fun a => hg a.1 a.2) (fun a => c a.1 a.2) hbranch r b
lemma qK {k : ℕ}
   (s : Fin k → Finset E) (d : ℕ) (hs : ∀ i, (s i).card ≤ d+1)
   (hd : d ≤ Module.finrank ℝ E)
   (Q : Fin k → Set E) (hQ : ∀ i, MeasurableSet (Q i))
   (hQs : ∀ i, Q i ⊆ convexHull ℝ (s i : Set E))
   (f : E → ℝ) (g : Fin k → E) (c : Fin k → ℝ)
   (hf : ∀ i p, p ∈ Q i → f p = ⟪g i,p⟫_ℝ+c i) :
   Measurable (fun t => μHE[d-1] ((⋃ i, Q i) ∩ {p | f p=t})) := by
 let W := disjointed Q
 have hW (i : Fin k) : MeasurableSet (W i) :=
   disjointedRec (fun _ j ht => ht.diff (hQ j)) (hQ i)
 have hsub (i : Fin k) : W i ⊆ Q i := disjointed_subset Q i
 have hcover : (⋃ i, W i) = ⋃ i, Q i := iUnion_disjointed
 have hdisj : Pairwise fun i j => Disjoint (W i) (W j) := disjoint_disjointed Q
 have hm (i : Fin k) (t : ℝ) : MeasurableSet (W i ∩ {p | f p=t}) := by
   have he : W i ∩ {p | f p=t} = W i ∩ {p | ⟪g i,p⟫_ℝ+c i=t} := by
     ext p
     constructor <;> rintro ⟨hp,ht⟩
     · exact ⟨hp,by simpa only [Set.mem_ofPred_eq,← hf i p (hsub i hp)] using ht⟩
     · exact ⟨hp,by simpa only [Set.mem_ofPred_eq,hf i p (hsub i hp)] using ht⟩
   rw [he]
   exact (hW i).inter (measurableSet_eq_fun (by fun_prop) measurable_const)
 have he (t : ℝ) : μHE[d-1] ((⋃ i,Q i) ∩ {p | f p=t}) =
     ∑ i, μHE[d-1] (W i ∩ {p | f p=t}) := by
   rw [← hcover,Set.iUnion_inter,measure_iUnion]
   · exact tsum_fintype _
   · intro i j hij
     exact (hdisj hij).mono inter_subset_left inter_subset_left
   · intro i
     exact hm i t
 simp_rw [he]
 apply Finset.measurable_sum
 intro i _
 exact nO (s i) d (hs i) hd (hW i)
   ((hsub i).trans (hQs i)) f (g i) (c i) (fun p hp => hf i p (hsub i hp))
lemma u9 {I : Type*} [Fintype I]
   (s : I → Finset E) (d : ℕ) (hs : ∀ i, (s i).card ≤ d+1)
   (hd : d ≤ Module.finrank ℝ E)
   (Q : I → Set E) (hQ : ∀ i, MeasurableSet (Q i))
   (hQs : ∀ i, Q i ⊆ convexHull ℝ (s i : Set E))
   (f : E → ℝ) (g : I → E) (c : I → ℝ)
   (hf : ∀ i p, p ∈ Q i → f p = ⟪g i,p⟫_ℝ+c i) :
   Measurable (fun t => μHE[d-1] ((⋃ i, Q i) ∩ {p | f p=t})) := by
 classical
 let e := (Fintype.equivFin I).symm
 have he : (⋃ j, Q (e j)) = ⋃ i, Q i := e.surjective.iUnion_comp Q
 rw [← he]
 exact qK (fun j => s (e j)) d (fun j => hs (e j)) hd
   (fun j => Q (e j)) (fun j => hQ (e j)) (fun j => hQs (e j)) f
   (fun j => g (e j)) (fun j => c (e j)) (fun j => hf (e j))
lemma yT {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
   (s : I → Finset E) (d : ℕ) (hs : ∀ i, (s i).card ≤ d+1)
   (hd : d ≤ Module.finrank ℝ E)
   (Q : I → Set E) (hQ : ∀ i, MeasurableSet (Q i))
   (hQs : ∀ i, Q i ⊆ convexHull ℝ (s i : Set E))
   (g : I → J → E) (c : I → J → ℝ) (f : E → ℝ)
   (hf : ∀ i p, p ∈ Q i → f p = Finset.univ.sup' Finset.univ_nonempty
     (fun j => ⟪g i j,p⟫_ℝ+c i j)) :
   Measurable (fun t => μHE[d-1] ((⋃ i, Q i) ∩ {p | f p=t})) := by
 classical
 let W (a : I × J) := Q a.1 ∩ ⋂ j, {p | ⟪g a.1 j,p⟫_ℝ+c a.1 j ≤
   ⟪g a.1 a.2,p⟫_ℝ+c a.1 a.2}
 have hW (a : I × J) : MeasurableSet (W a) := by
   exact (hQ a.1).inter (MeasurableSet.iInter fun j =>
     measurableSet_le (by fun_prop) (by fun_prop))
 have hWQ (a : I × J) : W a ⊆ Q a.1 := inter_subset_left
 have hcover : (⋃ a, W a) = ⋃ i, Q i := by
   apply Set.Subset.antisymm
   · simp only [iUnion_subset_iff]
     intro a
     exact (hWQ a).trans (subset_iUnion Q a.1)
   · intro p hp
     obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
     obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
       (fun j => ⟪g i j,p⟫_ℝ+c i j)
     apply Set.mem_iUnion.mpr
     refine ⟨(i,j),hi,Set.mem_iInter.mpr ?_⟩
     intro l
     change ⟪g i l,p⟫_ℝ+c i l ≤ ⟪g i j,p⟫_ℝ+c i j
     rw [← hj]
     exact Finset.le_sup' (fun j => ⟪g i j,p⟫_ℝ+c i j) (Finset.mem_univ l)
 have hbranch (a : I × J) (p : E) (hp : p ∈ W a) :
     f p = ⟪g a.1 a.2,p⟫_ℝ+c a.1 a.2 := by
   rw [hf a.1 p hp.1]
   apply le_antisymm
   · exact Finset.sup'_le _ _ (fun j _ => Set.mem_iInter.mp hp.2 j)
   · exact Finset.le_sup' (fun j => ⟪g a.1 j,p⟫_ℝ+c a.1 j) (Finset.mem_univ a.2)
 rw [← hcover]
 exact u9 (fun a => s a.1) d (fun a => hs a.1) hd W hW
   (fun a => (hWQ a).trans (hQs a.1)) f (fun a => g a.1 a.2)
   (fun a => c a.1 a.2) hbranch
end
end aE.Sparse
end OAI
end
section
namespace OAI
noncomputable section
namespace aE.Sparse
section
open MeasureTheory Set Finset
open scoped ENNReal InnerProductSpace
lemma BW {n : ℕ} (ℓ : Fin (n+1) → ℝ) (x : Fin n → ℝ) :
   ∑ i, ℓ i * iz x i = ℓ 0 + ∑ i, (ℓ i.succ-ℓ 0)*x i := by
 rw [Fin.sum_univ_succ]
 simp only [Iz,Jx,sub_mul,Finset.sum_sub_distrib,
   ← Finset.mul_sum]
 ring
lemma xZ {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (ℓ : Fin (n+1) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
   (∑ i, ℓ i * dH T hT x i) / Real.sqrt n =
     ⟪k8 T hT ℓ,x⟫_ℝ + ℓ 0 / Real.sqrt n := by
 rw [dH,BW,add_div,Lq]
 rw [real_inner_comm]
 simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
 ring
lemma OT {n : ℕ} (hn : 0<n)
   (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
   (s : I → Finset (Fin (n+1) → ℝ)) (d : ℕ) (hs : ∀ i, (s i).card≤d+1)
   (hd : d≤n) (hplane : ∀ i p, p∈s i → ∑ v,p v=1)
   (Q : I → Set (Fin (n+1) → ℝ)) (hQ : ∀ i, MeasurableSet (Q i))
   (hQs : ∀ i, Q i ⊆ convexHull ℝ (s i : Set (Fin (n+1) → ℝ)))
   (ℓ : I → J → Fin (n+1) → ℝ)
   (hℓ : ∀ i j u v, T.Adj u v → |ℓ i j u-ℓ i j v|≤1)
   (f : (Fin (n+1) → ℝ) → ℝ)
   (hf : ∀ i p, p∈Q i → f p=Finset.univ.sup' Finset.univ_nonempty
     (fun j => (∑ v,ℓ i j v*p v)/Real.sqrt n)) (r b : ℝ) :
   (∫⁻ t in Ioo r b, jS T hT (d-1) ((⋃ i,Q i) ∩ {p | f p=t})) ≤
     jS T hT d ((⋃ i,Q i) ∩ {p | f p≤b}) := by
 classical
 let s' i := (s i).image (e4 T hT)
 let Q' i := dH T hT ⁻¹' Q i
 have hQs' (i : I) : Q' i ⊆ convexHull ℝ (s' i : Set (EuclideanSpace ℝ (Fin n))) := by
   have hh := Set.preimage_mono (f := dH T hT) (hQs i)
   rw [o9 T hT (s i) (hplane i)] at hh
   simpa only [s',Finset.coe_image] using hh
 have hh := Nh s' d (fun i => (Finset.card_image_le).trans (hs i))
   (by simpa only [finrank_euclideanSpace_fin] using hd) Q'
   (fun i => (hQ i).preimage (oP T hT).measurable) hQs'
   (fun i j => k8 T hT (ℓ i j))
   (fun i j => DX hn T hT (ℓ i j) (hℓ i j))
   (fun i j => ℓ i j 0 / Real.sqrt n) (f ∘ dH T hT)
   (fun i p hp => by
     rw [Function.comp_apply,hf i _ hp]
     congr 1
     funext j
     exact xZ T hT (ℓ i j) p) r b
 simpa only [jS,Set.preimage_inter,Set.preimage_iUnion,Set.preimage_ofPred_eq,
   Function.comp_apply,Q'] using hh
lemma pH {n : ℕ}
   (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
   (s : I → Finset (Fin (n+1) → ℝ)) (d : ℕ) (hs : ∀ i, (s i).card≤d+1)
   (hd : d≤n) (hplane : ∀ i p, p∈s i → ∑ v,p v=1)
   (Q : I → Set (Fin (n+1) → ℝ)) (hQ : ∀ i, MeasurableSet (Q i))
   (hQs : ∀ i, Q i ⊆ convexHull ℝ (s i : Set (Fin (n+1) → ℝ)))
   (ℓ : I → J → Fin (n+1) → ℝ)
   (f : (Fin (n+1) → ℝ) → ℝ)
   (hf : ∀ i p, p∈Q i → f p=Finset.univ.sup' Finset.univ_nonempty
     (fun j => (∑ v,ℓ i j v*p v)/Real.sqrt n)) :
   Measurable (fun t => jS T hT (d-1) ((⋃ i,Q i) ∩ {p | f p=t})) := by
 classical
 let s' i := (s i).image (e4 T hT)
 let Q' i := dH T hT ⁻¹' Q i
 have hQs' (i : I) : Q' i ⊆ convexHull ℝ (s' i : Set (EuclideanSpace ℝ (Fin n))) := by
   have hh := Set.preimage_mono (f := dH T hT) (hQs i)
   rw [o9 T hT (s i) (hplane i)] at hh
   simpa only [s',Finset.coe_image] using hh
 have hh := yT s' d (fun i => (Finset.card_image_le).trans (hs i))
   (by simpa only [finrank_euclideanSpace_fin] using hd) Q'
   (fun i => (hQ i).preimage (oP T hT).measurable) hQs'
   (fun i j => k8 T hT (ℓ i j))
   (fun i j => ℓ i j 0 / Real.sqrt n) (f ∘ dH T hT)
   (fun i p hp => by
     rw [Function.comp_apply,hf i _ hp]
     congr 1
     funext j
     exact xZ T hT (ℓ i j) p)
 simpa only [jS,Set.preimage_inter,Set.preimage_iUnion,Set.preimage_ofPred_eq,
   Function.comp_apply,Q'] using hh
lemma Mj {n : ℕ} (hn : 0<n)
   (Γ : SimpleGraph (Fin (n+1)))
   {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
   (s : I → Finset (Fin (n+1) → ℝ)) (d : ℕ) (hs : ∀ i, (s i).card≤d+1)
   (hd : d≤n) (hplane : ∀ i p, p∈s i → ∑ v,p v=1)
   (Q : I → Set (Fin (n+1) → ℝ)) (hQ : ∀ i, MeasurableSet (Q i))
   (hQs : ∀ i, Q i ⊆ convexHull ℝ (s i : Set (Fin (n+1) → ℝ)))
   (ℓ : I → J → Fin (n+1) → ℝ)
   (hℓ : ∀ i j u v, Γ.Adj u v → |ℓ i j u-ℓ i j v|≤1)
   (f : (Fin (n+1) → ℝ) → ℝ)
   (hf : ∀ i p, p∈Q i → f p=Finset.univ.sup' Finset.univ_nonempty
     (fun j => (∑ v,ℓ i j v*p v)/Real.sqrt n)) (r b : ℝ) :
   (∫⁻ t in Ioo r b, d5 Γ (d-1) ((⋃ i,Q i) ∩ {p | f p=t})) ≤
     d5 Γ d ((⋃ i,Q i) ∩ {p | f p≤b}) := by
 classical
 have hm (T : SpanningTree Γ) := pH T.val T.property.2
   s d hs hd hplane Q hQ hQs ℓ f hf
 simp only [d5,div_eq_mul_inv]
 rw [lintegral_mul_const _ (Finset.measurable_sum _ (fun T _ => hm T)),
   lintegral_finsetSum _ (fun T _ => hm T)]
 apply mul_le_mul_left
 apply Finset.sum_le_sum
 intro T _
 exact OT hn T.val T.property.2 s d hs hd hplane Q hQ hQs ℓ
   (fun i j u v huv => hℓ i j u v (T.property.1 huv)) f hf r b
lemma w6 {n : ℕ}
   (Γ : SimpleGraph (Fin (n+1)))
   {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
   (s : I → Finset (Fin (n+1) → ℝ)) (d : ℕ) (hs : ∀ i, (s i).card≤d+1)
   (hd : d≤n) (hplane : ∀ i p, p∈s i → ∑ v,p v=1)
   (Q : I → Set (Fin (n+1) → ℝ)) (hQ : ∀ i, MeasurableSet (Q i))
   (hQs : ∀ i, Q i ⊆ convexHull ℝ (s i : Set (Fin (n+1) → ℝ)))
   (ℓ : I → J → Fin (n+1) → ℝ)
   (f : (Fin (n+1) → ℝ) → ℝ)
   (hf : ∀ i p, p∈Q i → f p=Finset.univ.sup' Finset.univ_nonempty
     (fun j => (∑ v,ℓ i j v*p v)/Real.sqrt n)) :
   Measurable (fun t => d5 Γ (d-1) ((⋃ i,Q i) ∩ {p | f p=t})) := by
 classical
 unfold d5
 apply Measurable.div_const
 exact Finset.measurable_sum _ (fun T _ => pH T.val T.property.2
   s d hs hd hplane Q hQ hQs ℓ f hf)
end
open Set Finset MeasureTheory
open scoped aE.Sparse ENNReal Classical
variable {Y : Type*} [DecidableEq Y]
lemma LO {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
   {p : Fin (n+1) → ℝ} (hp : ∀ i,0≤p i) (y : Y) : 0 ≤ c7 s hs p y := by
 by_cases hy : y∈s
 · obtain ⟨i,hi⟩ := (bD s hs).surjective ⟨y,hy⟩
   have h := congrFun (g3 s hs p) i
   change c7 s hs p (bD s hs i).val = p i at h
   rw [hi] at h
   rw [h]
   exact hp i
 · rw [Finsupp.notMem_support_iff.mp (fun h => hy (kD s hs p h))]
omit [DecidableEq Y] in
lemma M7 {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
   (p : Fin (n+1) → ℝ) : (c7 s hs p).sum (fun _ r=>r)=∑ i,p i := by
 rw [Finsupp.sum_of_support_subset _ (kD s hs p) _ (by intros; rfl)]
 rw [← (Finset.sum_attach s (fun y : Y => c7 s hs p y))]
 change (∑ y : s, c7 s hs p y.val) = _
 rw [← (bD s hs).sum_comp (fun y : s => c7 s hs p y.val)]
 congr 1
 funext i
 exact congrFun (g3 s hs p) i
def wQ {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
   (p : Fin (n+1) → ℝ) (hp : p∈dK n) : aD Y where
 coeff := c7 s hs p
 nonneg := LO s hs hp.1
 total := (M7 s hs p).trans hp.2
variable [MetricSpace Y]
def jI {n : ℕ} (s : Finset Y) (hs : s.card=n+1) (c : aD Y)
   (p : Fin (n+1) → ℝ) : ℝ :=
 if hp : p∈dK n then aD.rho n c (wQ s hs p hp) else 0
lemma yA {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
   (c : aD Y) (p : Fin (n+1) → ℝ) (hp : p∈dK n) :
   jI s hs c p = aD.rho n c (wQ s hs p hp) := by
 simp only [jI,dite_eq_left hp]
omit [MetricSpace Y] in
lemma sI {n : ℕ} (s S : Finset Y) (hs : s.card=n+1) (hsS : s⊆S)
   (c : aD Y) (l : S→ℝ) (p : Fin (n+1) → ℝ) :
   kP S c n l (c7 s hs p) =
     (∑ i,(jQ S c l-l ⟨(bD s hs i).val,
       hsS (bD s hs i).property⟩)*p i)/Real.sqrt n := by
 rw [tA]
 have hm : ∑ y : S,((jQ S c l-l y)/Real.sqrt n)*c7 s hs p y =
     ∑ y : s,((jQ S c l-l ⟨y.val,hsS y.property⟩)/Real.sqrt n)*
       c7 s hs p y := by
   apply Finset.sum_bij_ne_zero (fun y _ _ => ⟨y.val,by
     by_contra hy
     have hzero := Finsupp.notMem_support_iff.mp
       (fun h => hy (kD s hs p h))
     simp [hzero] at *⟩)
   · intros; simp
   · intro a ha hna b hb hnb he
     exact Subtype.ext (congrArg (fun z : s => z.val) he)
   · intro y _ hy
     exact ⟨⟨y.val,hsS y.property⟩,by simp,by simpa using hy,rfl⟩
   · intros; rfl
 rw [hm,← (bD s hs).sum_comp]
 simp_rw [show ∀ i, c7 s hs p (bD s hs i).val=p i from
   fun i=>congrFun (g3 s hs p) i,
   div_mul_eq_mul_div,Finset.sum_div]
def iW {n : ℕ} (s S : Finset Y) (hs : s.card=n+1) (hsS : s⊆S)
   (c : aD Y) (l : S → ℝ) (i : Fin (n+1)) : ℝ :=
 jQ S c l-l ⟨(bD s hs i).val,
   hsS (bD s hs i).property⟩
omit [DecidableEq Y] in
lemma GZ {n : ℕ} (s S : Finset Y) (hs : s.card=n+1)
   (hsS : s⊆S) (c : aD Y) (l : S→ℝ) (hl : l∈cD)
   (u v : Fin (n+1))
   (huv : dist (bD s hs u).val (bD s hs v).val≤1) :
   |iW s S hs hsS c l u-iW s S hs hsS c l v|≤1 := by
 have hh := (mJ l hl).2
   ⟨(bD s hs v).val,hsS (bD s hs v).property⟩
   ⟨(bD s hs u).val,hsS (bD s hs u).property⟩
 unfold iW
 rw [show ∀ a b d : ℝ,(a-b)-(a-d)=d-b from by intros; ring]
 exact hh.trans (by simpa only [Subtype.dist_eq,dist_comm] using huv)
lemma Cj {n : ℕ} (s S : Finset Y) (hs : s.card=n+1) (hsS : s⊆S)
   (c : aD Y) (hc : c.coeff.support⊆S)
   [Nonempty (cD : Finset (S→ℝ))]
   (p : Fin (n+1) → ℝ) (hp : p∈dK n) :
   jI s hs c p=Finset.univ.sup' Finset.univ_nonempty
     (fun l : (cD : Finset (S→ℝ)) =>
       (∑ i,iW s S hs hsS c l.val i*p i)/Real.sqrt n) := by
 have hpS : (wQ s hs p hp).coeff.support⊆S :=
   (kD s hs p).trans hsS
 obtain ⟨l,hl,heq,hmax⟩ := jt S c (wQ s hs p hp) hc hpS n
 rw [yA s hs c p hp]
 apply le_antisymm
 · rw [heq]
   change kP S c n l (c7 s hs p)≤_
   rw [sI s S hs hsS]
   change (∑ i,iW s S hs hsS c l i*p i)/Real.sqrt n ≤ _
   exact Finset.le_sup' (fun l : (cD : Finset (S→ℝ)) =>
     (∑ i,iW s S hs hsS c l.val i*p i)/Real.sqrt n)
     (Finset.mem_univ (⟨l,hl⟩ : (cD : Finset (S→ℝ))))
 · apply Finset.sup'_le
   intro l _
   have hh := hmax l.val l.property
   change kP S c n l.val (c7 s hs p)≤_ at hh
   simpa only [sI s S hs hsS,iW] using hh
theorem Oj {n : ℕ} (hn : 0<n)
   (σ : Finset Y) (hσ : σ.card=n+1) (c : aD Y)
   (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : ∀ u v, Γ.Adj u v →
     dist (bD σ hσ u).val (bD σ hσ v).val≤1)
   {I : Type*} [Fintype I]
   (s : I → Finset (Fin (n+1) → ℝ)) (d : ℕ) (hs : ∀ i,(s i).card≤d+1)
   (hd : d≤n) (hplane : ∀ i p,p∈s i → ∑ v,p v=1)
   (Q : I → Set (Fin (n+1) → ℝ)) (hQ : ∀ i,MeasurableSet (Q i))
   (hQs : ∀ i,Q i⊆convexHull ℝ (s i : Set (Fin (n+1) → ℝ)))
   (hfull : ∀ i,Q i⊆dK n) (r b : ℝ) :
   (∫⁻ t in Ioo r b, d5 Γ (d-1) ((⋃ i,Q i) ∩ {p | jI σ hσ c p=t})) ≤
     d5 Γ d ((⋃ i,Q i) ∩ {p | jI σ hσ c p≤b}) := by
 let S := σ ∪ c.coeff.support
 have hσS : σ⊆S := Finset.subset_union_left
 have hcS : c.coeff.support⊆S := Finset.subset_union_right
 obtain ⟨l,hl,-⟩ := jt S c c hcS hcS n
 let : Nonempty (cD : Finset (S→ℝ)) := ⟨⟨l,hl⟩⟩
 exact Mj hn Γ s d hs hd hplane Q hQ hQs
   (fun _ (l : (cD : Finset (S→ℝ))) => iW σ S hσ hσS c l.val)
   (fun _ l u v huv => GZ σ S hσ hσS c l.val l.property u v (hΓ u v huv))
   (jI σ hσ c) (fun i p hp => Cj σ S hσ hσS c hcS p (hfull i hp)) r b
lemma AH {n : ℕ}
   (σ : Finset Y) (hσ : σ.card=n+1) (c : aD Y)
   (Γ : SimpleGraph (Fin (n+1))) {I : Type*} [Fintype I]
   (s : I → Finset (Fin (n+1) → ℝ)) (d : ℕ) (hs : ∀ i,(s i).card≤d+1)
   (hd : d≤n) (hplane : ∀ i p,p∈s i → ∑ v,p v=1)
   (Q : I → Set (Fin (n+1) → ℝ)) (hQ : ∀ i,MeasurableSet (Q i))
   (hQs : ∀ i,Q i⊆convexHull ℝ (s i : Set (Fin (n+1) → ℝ)))
   (hfull : ∀ i,Q i⊆dK n) :
   Measurable (fun t => d5 Γ (d-1)
     ((⋃ i,Q i) ∩ {p | jI σ hσ c p=t})) := by
 let S := σ ∪ c.coeff.support
 have hσS : σ⊆S := Finset.subset_union_left
 have hcS : c.coeff.support⊆S := Finset.subset_union_right
 obtain ⟨l,hl,-⟩ := jt S c c hcS hcS n
 let : Nonempty (cD : Finset (S→ℝ)) := ⟨⟨l,hl⟩⟩
 exact w6 Γ s d hs hd hplane Q hQ hQs
   (fun _ (l : (cD : Finset (S→ℝ))) => iW σ S hσ hσS c l.val)
   (jI σ hσ c) (fun i p hp => Cj σ S hσ hσS c hcS p (hfull i hp))
end aE.Sparse
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE
open Set MeasureTheory
namespace Sparse
section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma oQ [MeasurableSpace V] [BorelSpace V]
   (s : Finset V) : MeasurableSet (intrinsicInterior ℝ (convexHull ℝ (s : Set V))) := by
 have hA : IsClosed ((affineSpan ℝ (convexHull ℝ (s : Set V))) : Set V) := by
   rw [affineSpan_convexHull]
   let := finiteDimensional_direction_affineSpan_of_finite ℝ s.finite_toSet
   exact (affineSpan ℝ (s : Set V)).closed_of_finiteDimensional
 exact (hA.isClosedEmbedding_subtypeVal.measurableEmbedding.measurableSet_image).mpr
   isOpen_interior.measurableSet
end
section
open Set Finset MeasureTheory
open scoped aE.Sparse ENNReal Classical
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
lemma zQ (s : Finset Y) {p : Y →₀ ℝ}
   (hp : p∈convexHull ℝ (aO s : Set (Y →₀ ℝ))) : p.support⊆s := by
 have hprob : p∈cP s := by
   simpa only [aO,Finset.coe_image,cw] using hp
 exact hprob.2.2
lemma nP {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
   {p : Y →₀ ℝ} (hp : p∈convexHull ℝ (aO s : Set (Y →₀ ℝ))) :
   bU s hs p∈dK n := by
 have hprob : p∈cP s := by
   simpa only [aO,Finset.coe_image,cw] using hp
 exact ⟨fun i => hprob.1 _,jZ s hs hp⟩
lemma xO (Q : aF.cO (H := H) (X := X)
   (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (d : ℕ) (x : X)
   (hd : ∀ t∈(Q.T.val x).complex.faces,
     convexHull ℝ (t : Set (Y →₀ ℝ))⊆Q.P.val x → t.card≤d+1) :
   ∃ (I : Type) (_ : Fintype I) (s : I → Finset (Fin (n+1) → ℝ))
     (A : I → Set (Fin (n+1) → ℝ)),
     (∀ i,(s i).card≤d+1) ∧
     (∀ i p,p∈s i → ∑ v,p v=1) ∧
     (∀ i,MeasurableSet (A i)) ∧
     (∀ i,A i⊆convexHull ℝ (s i : Set (Fin (n+1) → ℝ))) ∧
     (∀ i,A i⊆dK n) ∧
     (⋃ i,A i)=bU σ.val σ.property.2 '' (Q.P.val x∩bZ σ.val) := by
 let : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
 let : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
 let η := bU σ.val σ.property.2
 let e := c7 σ.val σ.property.2
 let L := Cuts.cQ (Cuts.kF (Q.T.val x).complex (Q.P.val x))
   (convexHull ℝ (aO σ.val : Set (Y →₀ ℝ)))
 have hf : L.faces.Finite := ((Q.T.val x).finite (aO σ.val)
   ⟨σ.val,σ.property.1,rfl⟩).subset (fun _ h => ⟨h.1.1,h.2⟩)
 let F := hf.toFinset
 let I := Fin F.card
 let α : I ≃ {t // t∈L.faces} :=
   (F.equivFin).symm.trans (Set.equivOfEq (by ext t; exact hf.mem_toFinset))
 let s (i : I) := (α i).val.image η
 let A (i : I) := convexHull ℝ (s i : Set (Fin (n+1) → ℝ)) ∩ e ⁻¹' bZ σ.val
 have hsource (i : I) : convexHull ℝ ((α i).val : Set (Y →₀ ℝ)) ⊆
     convexHull ℝ (aO σ.val : Set (Y →₀ ℝ)) :=
   convexHull_min (α i).property.2 (convex_convexHull ℝ _)
 have himage (i : I) : convexHull ℝ (s i : Set (Fin (n+1) → ℝ)) =
     η '' convexHull ℝ ((α i).val : Set (Y →₀ ℝ)) := by
   change convexHull ℝ (((α i).val.image η : Finset (Fin (n+1) → ℝ)) : Set (Fin (n+1) → ℝ)) = _
   rw [Finset.coe_image,← η.image_convexHull]
 have hin (i : I) {p : Fin (n+1) → ℝ}
     (hp : p∈convexHull ℝ (s i : Set (Fin (n+1) → ℝ))) :
     e p∈convexHull ℝ ((α i).val : Set (Y →₀ ℝ)) := by
   rw [himage i] at hp
   obtain ⟨q,hq,rfl⟩ := hp
   change c7 σ.val σ.property.2 (bU σ.val σ.property.2 q)∈_
   rw [jd _ _ (zQ _ (hsource i hq))]
   exact hq
 refine ⟨I,inferInstance,s,A,?_,?_,?_,?_,?_,?_⟩
 · intro i
   exact Finset.card_image_le.trans (hd _ (α i).property.1.1 (α i).property.1.2)
 · intro i p hp
   obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
   exact jZ _ _ ((α i).property.2 hq)
 · intro i
   exact ((s i).finite_toSet.isCompact_convexHull ℝ).isClosed.measurableSet.inter
     ((oQ (aO σ.val)).preimage
       e.continuous_of_finiteDimensional.measurable)
 · exact fun _ => Set.inter_subset_left
 · intro i p hp
   have hp' := hp.1
   rw [himage i] at hp'
   obtain ⟨q,hq,rfl⟩ := hp'
   exact nP _ _ (hsource i hq)
 · apply Set.Subset.antisymm
   · intro p hp
     obtain ⟨i,hp⟩ := Set.mem_iUnion.mp hp
     refine ⟨e p,⟨(α i).property.1.2 (hin i hp.1),hp.2⟩,?_⟩
     exact g3 _ _ p
   · rintro _ ⟨p,hp,rfl⟩
     have hpL : p∈L.space := by
       change p∈(Cuts.cQ (Cuts.kF (Q.T.val x).complex (Q.P.val x))
         (convexHull ℝ (aO σ.val : Set (Y →₀ ℝ)))).space
       rw [Q.P.trace_space (aO σ.val) ⟨σ.val,σ.property.1,rfl⟩ x]
       exact ⟨hp.1,intrinsicInterior_subset hp.2⟩
     obtain ⟨t,ht,hpt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hpL
     obtain ⟨i,hi⟩ := α.surjective ⟨t,ht⟩
     apply Set.mem_iUnion.mpr
     refine ⟨i,?_,?_⟩
     · rw [himage i,hi]
       exact ⟨p,hpt,rfl⟩
     · change c7 σ.val σ.property.2 (bU σ.val σ.property.2 p)∈bZ σ.val
       rw [jd _ _ (fG _ hp.2)]
       exact hp.2
end
open Set MeasureTheory
open scoped ENNReal
lemma IsLocallyConstant.measurable_uncurry {X A Y : Type*}
   [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
   [MeasurableSpace Y] {f : X → A} (hf : IsLocallyConstant f)
   (F : A → Y → ℝ≥0∞) (hF : ∀ a∈Set.range f,Measurable (F a)) :
   Measurable (fun p : X×Y => F (f p.1) p.2) := by
 classical
 let S := hf.range_finite.toFinset
 have he : (fun p : X×Y => F (f p.1) p.2) =
     fun p => ∑ a∈S, ({q : X×Y | f q.1=a}.indicator (fun q=>F a q.2)) p := by
   funext p
   rw [Finset.sum_eq_single (f p.1)]
   · simp
   · intro a _ ha
     exact Set.indicator_of_notMem (by exact Ne.symm ha) _
   · intro h
     exact (h (hf.range_finite.mem_toFinset.mpr (Set.mem_range_self _))).elim
 rw [he]
 apply Finset.measurable_sum
 intro a ha
 apply ((hF a (hf.range_finite.mem_toFinset.mp ha)).comp measurable_snd).indicator
 exact ((hf.isClopen_fiber a).isOpen.measurableSet.preimage measurable_fst)
end Sparse
namespace Sparse.aR
open Set Finset MeasureTheory
open scoped aE.Sparse ENNReal Classical
section
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable (Γ : SimpleGraph Y) (hΓ : Γ.Connected)
omit [Group H] [MulAction H Y] [TopologicalSpace X] [MulAction H X] in
lemma p7 (σ : aP K n) (c : aD Y)
   {p : Y →₀ ℝ} (hp : p∈bZ σ.val) :
   letI := bC Γ hΓ
   jI σ.val σ.property.2 c (bU σ.val σ.property.2 p) =
     aV Γ hΓ K n c p := by
 let := bC Γ hΓ
 have hpK : p∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
   Geometry.SimplicialComplex.mem_space_iff.mpr
     ⟨aO σ.val,⟨σ.val,σ.property.1,rfl⟩,intrinsicInterior_subset hp⟩
 rw [yA _ _ _ _ (nP _ _ (intrinsicInterior_subset hp))]
 simp only [aV,dite_eq_left hpK]
 congr 1
 apply aD.z5
 change c7 σ.val σ.property.2 (bU σ.val σ.property.2 p) = _
 rw [jd _ _ (fG _ hp),bT]
omit [Group H] [MulAction H Y] [TopologicalSpace X] [MulAction H X] in
lemma mO (σ : aP K n) (c : aD Y)
   (A : Set (Y →₀ ℝ)) (hA : A⊆bZ σ.val) (R : Set ℝ) :
   letI := bC Γ hΓ
   bU σ.val σ.property.2 '' (A∩(aV Γ hΓ K n c ⁻¹' R)) =
   (bU σ.val σ.property.2 '' A) ∩
     (jI σ.val σ.property.2 c ⁻¹' R) := by
 let := bC Γ hΓ
 ext p
 constructor
 · rintro ⟨q,⟨hq,hqR⟩,rfl⟩
   refine ⟨⟨q,hq,rfl⟩,?_⟩
   simpa only [Set.mem_preimage,p7 Γ hΓ σ c (hA hq)] using hqR
 · rintro ⟨⟨q,hq,rfl⟩,hpR⟩
   refine ⟨q,⟨hq,?_⟩,rfl⟩
   simpa only [Set.mem_preimage,p7 Γ hΓ σ c (hA hq)] using hpR
theorem Mh (hn : 0<n)
   (Q : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (c : aD Y) (d : ℕ) (hdn : d≤n) (x : X)
   (hd : ∀ t∈(Q.T.val x).complex.faces,
     convexHull ℝ (t : Set (Y →₀ ℝ))⊆Q.P.val x → t.card≤d+1) (r b : ℝ) :
   (∫⁻ t in Ioo r b,aZ Γ Q σ (d-1)
     {v | aV Γ hΓ K n c v=t} x) ≤
     aZ Γ Q σ d {v | aV Γ hΓ K n c v≤b} x := by
 let := bC Γ hΓ
 obtain ⟨I,hI,s,A,hs,hplane,hA,hAs,hfull,he⟩ := xO Q σ d x hd
 let : Fintype I := hI
 have hgraph (u v : Fin (n+1)) (huv : (gO Γ σ.val σ.property.2).Adj u v) :
     dist (bD σ.val σ.property.2 u).val
       (bD σ.val σ.property.2 v).val≤1 := by
   change (Γ.dist _ _ : ℝ)≤1
   exact_mod_cast (SimpleGraph.dist_eq_one_iff_adj.mpr (show Γ.Adj _ _ from huv)).le
 have hc := Oj hn σ.val σ.property.2 c
   (gO Γ σ.val σ.property.2) hgraph s d hs hdn hplane A hA hAs hfull r b
 rw [he] at hc
 convert hc using 1
 · congr 1
   funext t
   unfold aZ
   congr 1
   simpa only [Set.inter_assoc, Set.preimage, Set.mem_singleton_iff] using
     mO Γ hΓ σ c (Q.P.val x∩bZ σ.val)
       Set.inter_subset_right {t}
 · unfold aZ
   congr 1
   simpa only [Set.inter_assoc, Set.preimage, Set.mem_Iic] using
     mO Γ hΓ σ c (Q.P.val x∩bZ σ.val)
       Set.inter_subset_right (Iic b)
lemma ow
   (Q : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (c : aD Y) (d : ℕ) (hdn : d≤n) (x : X)
   (hd : ∀ t∈(Q.T.val x).complex.faces,
     convexHull ℝ (t : Set (Y →₀ ℝ))⊆Q.P.val x → t.card≤d+1) :
   Measurable (fun t => aZ Γ Q σ (d-1)
     {v | aV Γ hΓ K n c v=t} x) := by
 let := bC Γ hΓ
 obtain ⟨I,hI,s,A,hs,hplane,hA,hAs,hfull,he⟩ := xO Q σ d x hd
 let : Fintype I := hI
 have hc := AH σ.val σ.property.2 c
   (gO Γ σ.val σ.property.2) s d hs hdn hplane A hA hAs hfull
 rw [he] at hc
 convert hc using 1
 funext t
 unfold aZ
 congr 1
 simpa only [Set.inter_assoc, Set.preimage, Set.mem_singleton_iff] using
   mO Γ hΓ σ c (Q.P.val x∩bZ σ.val)
     Set.inter_subset_right {t}
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable (Γ : SimpleGraph Y) (hΓ : Γ.Connected)
lemma qJ
   (Q : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (c : aD Y) (d : ℕ) (hdn : d≤n)
   (hd : ∀ x t,t∈(Q.T.val x).complex.faces →
     convexHull ℝ (t : Set (Y →₀ ℝ))⊆Q.P.val x → t.card≤d+1) :
   Measurable (fun p : X×ℝ => aZ Γ Q σ (d-1)
     {v | aV Γ hΓ K n c v=p.2} p.1) := by
 let f (x : X) := Q.P.val x∩bZ σ.val
 have hf : IsLocallyConstant f := Q.P.localConstancy_inter (aO σ.val)
   ⟨σ.val,σ.property.1,rfl⟩ _ intrinsicInterior_subset
 let F (A : Set (Y →₀ ℝ)) (t : ℝ) := d5 (gO Γ σ.val σ.property.2)
   (d-1) (bU σ.val σ.property.2 ''
     (A ∩ {v | aV Γ hΓ K n c v=t}))
 have hF : ∀ A∈Set.range f,Measurable (F A) := by
   rintro A ⟨x,rfl⟩
   simpa only [F,f,Set.inter_assoc,aZ] using
     ow Γ hΓ Q σ c d hdn x (hd x)
 simpa only [F,f,Set.inter_assoc,aZ] using aE.Sparse.IsLocallyConstant.measurable_uncurry hf F hF
theorem wT [Countable Y]
   (Q : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (μ : Measure X) [SFinite μ] (B : Set X) (c : aD Y)
   (hn : 0<n) (d : ℕ) (hdn : d≤n)
   (hd : ∀ x t,t∈(Q.T.val x).complex.faces →
     convexHull ℝ (t : Set (Y →₀ ℝ))⊆Q.P.val x → t.card≤d+1) (r b : ℝ) :
   (∫⁻ t in Ioo r b, ∫⁻ x in B, ∑' σ : aP K n,
     aZ Γ Q σ (d-1) {v | aV Γ hΓ K n c v=t} x ∂μ) ≤
     ∫⁻ x in B, ∑' σ : aP K n,
       aZ Γ Q σ d {v | aV Γ hΓ K n c v≤b} x ∂μ := by
 let : Countable (aP K n) :=
   inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
 have hm (σ : aP K n) := qJ Γ hΓ Q σ c d hdn hd
 rw [← lintegral_lintegral_swap ((Measurable.tsum hm).aemeasurable)]
 apply lintegral_mono
 intro x
 dsimp only
 rw [lintegral_tsum (fun σ => (ow Γ hΓ Q σ c d hdn x (hd x)).aemeasurable)]
 exact ENNReal.tsum_le_tsum (fun σ => Mh Γ hΓ hn Q σ c d hdn x (hd x) r b)
end Sparse.aR
end aE
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE
open Set MeasureTheory
namespace Sparse
open Set Finset MeasureTheory
open scoped aE.Sparse Classical ENNReal
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
end Sparse
namespace Sparse.aR
open Set Finset MeasureTheory
open scoped aE.Sparse Classical ENNReal
section
variable {Y : Type*} [DecidableEq Y] [Countable Y]
local instance : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
local instance : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
variable (K : PreAbstractSimplicialComplex Y)
lemma r7 : MeasurableSet
   (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := by
 have he : (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space =
     ⋃ s∈K.faces, convexHull ℝ (aO s : Set (Y →₀ ℝ)) := by
   ext p
   rw [Geometry.SimplicialComplex.mem_space_iff]
   simp only [Set.mem_iUnion]
   constructor
   · rintro ⟨_,⟨s,hs,rfl⟩,hp⟩
     exact ⟨s,hs,hp⟩
   · rintro ⟨s,hs,hp⟩
     exact ⟨aO s,⟨s,hs,rfl⟩,hp⟩
 rw [he]
 exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ =>
   ((aO s).finite_toSet.isCompact_convexHull ℝ).isClosed.measurableSet
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable {n : ℕ} (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
include hn hK in
lemma p8 (c : aD Y) :
   Measurable (aV Γ hΓ K n c) := by
 have hc := lA Γ hΓ hn K
   (fun s hs => by obtain ⟨σ,hσ,hsσ,hcard,-⟩ := hK s hs; exact ⟨σ,hσ,hsσ,hcard⟩)
   (fun σ hσ => by
     obtain ⟨τ,hτ,hστ,hcard,hconn⟩ := hK σ hσ.1
     have he : σ=τ := Finset.eq_of_subset_of_card_le hστ (by rw [hcard,hσ.2])
     exact he.symm ▸ hconn) c
 have hm := hc.measurable_piecewise (continuous_const (y := (0 : ℝ))).continuousOn (r7 K)
 convert hm using 1
 funext p
 by_cases hp : p∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space
 · simp only [Set.piecewise, hp,ite_eq_left]
 · simp [Set.piecewise,aV,hp]
def dS (c : aD Y) (J : Set ℝ) : Set (Y →₀ ℝ) :=
 (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space ∩
   aV Γ hΓ K n c ⁻¹' J
include hn hK in
lemma Jb (c : aD Y) (J : Set ℝ) (hJ : MeasurableSet J) :
   MeasurableSet (dS K Γ hΓ (n := n) c J) :=
 (r7 K).inter (hJ.preimage (p8 K Γ hΓ hn hK c))
end
section
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
 [TopologicalSpace X] [MulAction H X]
variable (K : PreAbstractSimplicialComplex Y)
variable (hact : ∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)
variable (Γ : SimpleGraph Y) (hΓ : Γ.Connected)
variable (hi : ∀ h : H,@Isometry Y Y (bC Γ hΓ).toPseudoEMetricSpace
 (bC Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (n : ℕ)
omit [Countable Y] in
include hact hi in
lemma Fz (c : aD Y) (J : Set ℝ) (h : H) :
   aF.push h '' dS K Γ hΓ (n := n) c J =
     dS K Γ hΓ (n := n) (h•c) J := by
 ext p
 constructor
 · rintro ⟨q,⟨hq,hqr⟩,rfl⟩
   refine ⟨C9 K hact h q hq,?_⟩
   simpa only [Set.mem_preimage,nI K hact Γ hΓ hi n h c q hq] using hqr
 · rintro ⟨hp,hpr⟩
   have hq := C9 K hact h⁻¹ p hp
   refine ⟨aF.push h⁻¹ p,⟨hq,?_⟩,?_⟩
   · have he := nI K hact Γ hΓ hi n h⁻¹ (h•c) p hp
     rw [inv_smul_smul] at he
     simpa only [Set.mem_preimage,he] using hpr
   · simpa only [inv_inv] using aF.oZ h⁻¹ p
omit [Countable Y] in
lemma i9
   (Q : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)) (x : X) :
   Q.P.val x⊆(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := by
 intro p hp
 exact (Q.T.val x).qu ▸ ((Q.P.marked x).subset_space hp)
omit [Countable Y] in
lemma yP
   (Q : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (j : ℕ) (c : aD Y) (J : Set ℝ) (x : X) :
   aZ Γ Q σ j (dS K Γ hΓ (n := n) c J) x =
     aZ Γ Q σ j (aV Γ hΓ K n c ⁻¹' J) x := by
 unfold aZ
 congr 2
 ext p
 simp only [dS,Set.mem_inter_iff]
 constructor
 · tauto
 · rintro ⟨hp,hi,hr⟩
   exact ⟨hp,hi,i9 K Q x hp,hr⟩
omit [Countable Y] in
include hact hi in
lemma Gm (P Z : aF.cO (H := H) (X := X)
   (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (c : aD Y) (B : Set X) (t : ℝ) (x : X) :
   Cuts.mD (P.P.val x) (Z.P.val x)
     (fun i : H×Unit => {v | aV Γ hΓ K n (i.1•c) v<t})
     (fun i : H×Unit => {v | aV Γ hΓ K n (i.1•c) v=t})
     (fun i : H×Unit => (fun x=>i.1⁻¹•x)⁻¹' B) x =
   (Z.P.val x \ ⋃ h : H,bR B (dS K Γ hΓ (n := n) c (Iio t)) h x) ∪
     (P.P.val x ∩ ⋃ h : H,bR B (dS K Γ hΓ (n := n) c {t}) h x) := by
 have hw (J : Set ℝ) (p : Y →₀ ℝ)
     (hp : p∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
     p∈Cuts.oD (fun i : H×Unit => aV Γ hΓ K n (i.1•c) ⁻¹' J)
       (fun i : H×Unit => (fun x=>i.1⁻¹•x)⁻¹' B) x ↔
     p∈⋃ h : H,bR B (dS K Γ hΓ (n := n) c J) h x := by
   simp only [Cuts.oD,bR,Fz K hact Γ hΓ hi n,
     Set.mem_iUnion,Prod.exists,Set.mem_preimage]
   constructor
   · rintro ⟨h,u,hh⟩
     refine ⟨h,?_⟩
     split_ifs at hh ⊢ with hx
     · exact ⟨hp,hh⟩
     · exact hh
   · rintro ⟨h,hh⟩
     refine ⟨h,(),?_⟩
     split_ifs at hh ⊢ with hx
     · exact hh.2
     · exact hh
 ext p
 simp only [Cuts.mD,Set.mem_union,Set.mem_sdiff,Set.mem_inter_iff]
 constructor
 · rintro (⟨hz,hzout⟩ | ⟨hp,hpin⟩)
   · exact Or.inl ⟨hz,fun hh=>hzout ((hw (Iio t) p (i9 K Z x hz)).mpr hh)⟩
   · exact Or.inr ⟨hp,(hw {t} p (i9 K P x hp)).mp hpin⟩
 · rintro (⟨hz,hzout⟩ | ⟨hp,hpin⟩)
   · exact Or.inl ⟨hz,fun hh=>hzout ((hw (Iio t) p (i9 K Z x hz)).mp hh)⟩
   · exact Or.inr ⟨hp,(hw {t} p (i9 K P x hp)).mpr hpin⟩
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
 [Countable H] [IsCancelSMul H Y]
 [TopologicalSpace X] [CompactSpace X] [MulAction H X] [ContinuousConstSMul H X]
variable (K : PreAbstractSimplicialComplex Y)
variable (hact : ∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hi : ∀ h : H,@Isometry Y Y (bC Γ hΓ).toPseudoEMetricSpace
 (bC Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable {n : ℕ} (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
include hn hK hact hi in
theorem Ld {R : ℝ} (hR : 0<R)
   (Q : aF.bF (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
     (aW Γ hΓ K n) R n)
   {j : ℕ} (hj : j<n) (c : aD Y) (B : Set X) (hB : IsClopen B) :
   ∀ᵐ t : ℝ, 0<t → t≤R →
     ∃ A : aF.kN (aW Γ hΓ K n) R (Q.pair (j+1)),
       ∀ x,A.result.P.val x =
         ((Q.pair j).P.val x \ ⋃ h : H,bR B (dS K Γ hΓ (n := n) c (Iio t)) h x) ∪
         ((Q.pair (j+1)).P.val x ∩ ⋃ h : H,bR B (dS K Γ hΓ (n := n) c {t}) h x) := by
 let := bC Γ hΓ
 let S (_ : Unit) := g5 Γ c n R
 let d := bY.data S (fun _ : Unit=>c) n
 have hfaces : (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces.Countable :=
   (Set.to_countable K.faces).image (fun s=>aO s)
 have hb := (Q.pair (j+1)).T.countable_exceptional_levels hfaces (fun k : H×bY.Index S => fun v=>aF.form d k v)
 have hae : ∀ᵐ t : ℝ,∀ x F,F∈((Q.pair (j+1)).T.val x).complex.faces →
     ∀ k y,y∈F → aF.form d k y≠t := ae_iff.mpr (hb.measure_zero volume)
 filter_upwards [hae] with t htgen
 intro ht htR
 obtain ⟨A,hA,hZ,hval⟩ := Fd Γ hΓ rfl hn K hK hact hi
   (Q.pair (j+1)).T (Q.pair (j+1)).P hR ht htR (Q.admissibleStep hj)
   (Q.pair j).equivariant (Q.pair (j+1)).jP (Q.pair j).jP
   (fun _ :Unit=>c) (fun _ :Unit=>B) (fun _=>hB) (by
     intro x F hF k
     obtain ⟨v,hv⟩ := ((Q.pair (j+1)).T.val x).complex.nonempty_of_mem_faces hF
     exact ⟨v,hv,htgen x F hF k v hv⟩)
 refine ⟨⟨A,hA,hZ⟩,fun x=>?_⟩
 change A.zero.val x=_
 rw [hval x]
 exact Gm K hact Γ hΓ hi n (Q.pair (j+1)) (Q.pair j) c B t x
end Sparse.aR
namespace Sparse
open Set Finset MeasureTheory
open scoped aE.Sparse Classical ENNReal
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X]
omit [DecidableEq Y] [TopologicalSpace X] in
lemma Cr {U V : Set (Y →₀ ℝ)} (hUV : U⊆V) (B : Set X) (h : H) (x : X) :
   bR B U h x⊆bR B V h x := by
 unfold bR
 split_ifs
 · exact Set.image_mono hUV
 · exact Set.Subset.refl _
end Sparse
namespace Sparse.aR
open Set Finset MeasureTheory
open scoped aE.Sparse Classical ENNReal
section
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
 [Countable H] [IsCancelSMul H Y]
 [TopologicalSpace X] [CompactSpace X] [MulAction H X] [ContinuousConstSMul H X]
 [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)]
local instance : MulAction H (aP K n) := e5 K n hact.out
local instance : Countable (aP K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : aP K n) : Finite (MulAction.stabilizer H σ) :=
 d9 K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (aP K n))]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hΓaut : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
variable (hi : ∀ h : H,@Isometry Y Y (bC Γ hΓ).toPseudoEMetricSpace
 (bC Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
include hi hn hK hΓaut in
theorem ED (μ : Measure X) [IsFiniteMeasure μ]
   (hμ : ∀ h : H,MeasurePreserving (fun x : X=>h•x) μ μ)
   {R ε : ℝ} (hR : 0<R) (hε : 0≤ε)
   (Q : aF.bF (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
     (aW Γ hΓ K n) R n)
   (hmin : Q.NearMinimal (aW Γ hΓ K n) R
     (fun d P=>(gY Γ μ (f5.jW (H := H) (T := aP K n)) P d).toReal) ε)
   {j : ℕ} (hj : j<n) (c : aD Y) (B : Set X) (hB : IsClopen B)
   (hdisj : ∀ x,Pairwise (fun h k : H=>Disjoint
     (bR B (dS K Γ hΓ (n := n) c (Iic R)) h x)
     (bR B (dS K Γ hΓ (n := n) c (Iic R)) k x))) :
   ∀ᵐ t : ℝ,0<t → t≤R →
     (∫⁻ x in B,∑' σ : aP K n,aZ Γ (Q.pair j) σ j
       {v | aV Γ hΓ K n c v<t} x ∂μ) ≤
     (∫⁻ x in B,∑' σ : aP K n,aZ Γ (Q.pair (j+1)) σ j
       {v | aV Γ hΓ K n c v=t} x ∂μ)+ENNReal.ofReal ε := by
 let : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
 let : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
 have hKn (s) (hs : s∈K.faces) : s.card≤n+1 := by
   obtain ⟨τ,hτ,hst,hcard,-⟩ := hK s hs
   exact (Finset.card_le_card hst).trans_eq hcard
 have hconn (σ : aP K n) : (Γ.induce (σ.val : Set Y)).Connected := by
   obtain ⟨τ,hτ,hst,hcard,hct⟩ := hK σ.val σ.property.1
   have he : σ.val=τ := Finset.eq_of_subset_of_card_le hst (by rw [hcard,σ.property.2])
   exact he.symm ▸ hct
 let reps := f5.jW (H := H) (T := aP K n)
 have hfinite := tj Γ μ reps (fun σ _=>hconn σ) Q hKn hj.le
 filter_upwards [Ld K hact.out Γ hΓ hi hn hK hR Q hj c B hB] with t htgen
 intro ht htR
 obtain ⟨A,hnew⟩ := htgen ht htR
 have hfinite' := aF.BZ Γ μ reps (fun σ _=>hconn σ) Q hKn hj A
 have hgain := Bd (n := n) Γ hΓaut (Q.pair (j+1)) (Q.pair j) A.result
   μ hμ j B hB.isOpen.measurableSet
   (dS K Γ hΓ (n := n) c (Iio t)) (dS K Γ hΓ (n := n) c {t})
   (by
     intro x h
     unfold bR
     split_ifs
     · rw [Fz K hact.out Γ hΓ hi n]
       exact Jb K Γ hΓ hn hK (h•c) (Iio t) measurableSet_Iio
     · exact MeasurableSet.empty)
   (by
     intro x h k hhk
     have hsub : dS K Γ hΓ (n := n) c (Iio t)⊆dS K Γ hΓ (n := n) c (Iic R) :=
       fun _ hp=>⟨hp.1,hp.2.le.trans htR⟩
     exact (hdisj x hhk).mono (Cr hsub B h x) (Cr hsub B k x)) hnew
 have hle := zG hfinite
   (Ao hfinite.ne hfinite'.ne hε (hmin j hj A)) hgain
 simpa only [yP,Set.preimage,Set.mem_Iio,Set.mem_singleton_iff] using hle
end
section
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
 [TopologicalSpace X] [CompactSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
include hn hK in
lemma yD
   (Q : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)) (j : ℕ) (c : aD Y) :
   ∀ᵐ t : ℝ,∀ (σ : aP K n) x,
     aZ Γ Q σ j {v | aV Γ hΓ K n c v≤t} x =
     aZ Γ Q σ j {v | aV Γ hΓ K n c v<t} x := by
 let : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
 let : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
 let : Countable (aP K n) :=
   inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
 apply ae_all_iff.mpr
 intro σ
 let f (x : X) := Q.P.val x∩bZ σ.val
 have hf : IsLocallyConstant f := Q.P.localConstancy_inter (aO σ.val)
   ⟨σ.val,σ.property.1,rfl⟩ _ intrinsicInterior_subset
 let : Finite (Set.range f) := hf.range_finite.to_subtype
 let m := kZ (gO Γ σ.val σ.property.2) σ.val σ.property.2 j
 have ha (A : Set.range f) : ∀ᵐ t : ℝ,
     m (A.val∩{v | aV Γ hΓ K n c v≤t}) =
     m (A.val∩{v | aV Γ hΓ K n c v<t}) := by
   exact ae_iff.mpr ((Dj m A.val
     (p8 K Γ hΓ hn hK c)).measure_zero volume)
 filter_upwards [ae_all_iff.mpr ha] with t ht
 intro x
 simpa only [e8,f,m] using ht ⟨f x,Set.mem_range_self x⟩
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X] [MeasurableSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable (Γ : SimpleGraph Y) (hΓ : Γ.Connected)
def gR
   (Q : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (μ : Measure X) (B : Set X) (j : ℕ) (c : aD Y) (t : ℝ) : ℝ≥0∞ :=
 ∫⁻ x in B,∑' σ : aP K n,aZ Γ Q σ j
   {v | aV Γ hΓ K n c v≤t} x ∂μ
lemma P9
   (Q : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (μ : Measure X) (B : Set X) (j : ℕ) (c : aD Y) :
   Monotone (gR (n := n) Γ hΓ Q μ B j c) := by
 intro s t hst
 unfold gR
 apply lintegral_mono
 intro x
 apply ENNReal.tsum_le_tsum
 intro σ
 simp only [e8]
 exact measure_mono fun _ hp=>⟨hp.1,hp.2.trans hst⟩
end Sparse.aR
end aE
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE
open Set MeasureTheory
namespace Sparse.aR
open Set Finset MeasureTheory
open scoped aE.Sparse Classical ENNReal
section
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
 [Countable H] [IsCancelSMul H Y]
 [TopologicalSpace X] [CompactSpace X] [MulAction H X] [ContinuousConstSMul H X]
 [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)]
local instance : MulAction H (aP K n) := e5 K n hact.out
local instance : Countable (aP K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : aP K n) : Finite (MulAction.stabilizer H σ) :=
 d9 K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (aP K n))]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hΓaut : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
variable (hi : ∀ h : H,@Isometry Y Y (bC Γ hΓ).toPseudoEMetricSpace
 (bC Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
include hi hn hK hΓaut in
theorem Lj (μ : Measure X) [IsFiniteMeasure μ]
   (hμ : ∀ h : H,MeasurePreserving (fun x : X=>h•x) μ μ)
   {R ε : ℝ} (hR : 0<R) (hε : 0≤ε)
   (Q : aF.bF (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
     (aW Γ hΓ K n) R n)
   (hmin : Q.NearMinimal (aW Γ hΓ K n) R
     (fun d P=>(gY Γ μ (f5.jW (H := H) (T := aP K n)) P d).toReal) ε)
   {j : ℕ} (hj : j<n) (c : aD Y) (B : Set X) (hB : IsClopen B)
   (hdisj : ∀ x,Pairwise (fun h k : H=>Disjoint
     (bR B (dS K Γ hΓ (n := n) c (Iic R)) h x)
     (bR B (dS K Γ hΓ (n := n) c (Iic R)) k x)))
   (r b : ℝ) (hr : 0≤r) (hb : b≤R) :
   (∫⁻ t in Ioo r b,gR (n := n) Γ hΓ (Q.pair j) μ B j c t) ≤
     gR (n := n) Γ hΓ (Q.pair (j+1)) μ B (j+1) c b +
       ENNReal.ofReal ε * ENNReal.ofReal (b-r) := by
 have hcomp := ED Γ hΓ hΓaut hi hn hK μ hμ hR hε Q hmin hj c B hB hdisj
 have heq := yD Γ hΓ hn hK (Q.pair j) j c
 have hlocal : ∀ᵐ t ∂volume.restrict (Ioo r b),
     gR (n := n) Γ hΓ (Q.pair j) μ B j c t ≤
     (∫⁻ x in B,∑' σ : aP K n,aZ Γ (Q.pair (j+1)) σ j
       {v | aV Γ hΓ K n c v=t} x ∂μ)+ENNReal.ofReal ε := by
   filter_upwards [ae_restrict_of_ae hcomp,ae_restrict_of_ae heq,
     ae_restrict_mem measurableSet_Ioo] with t ht he htb
   have hc := ht (hr.trans_lt htb.1) (htb.2.le.trans hb)
   simpa only [gR,he] using hc
 have hdim : ∀ x t,t∈((Q.pair (j+1)).T.val x).complex.faces →
     convexHull ℝ (t : Set (Y →₀ ℝ))⊆(Q.pair (j+1)).P.val x → t.card≤j+1+1 := by
   intro x t ht htp
   apply (Q.point x).dimension_bound _ (by omega) ht htp
   rintro _ ⟨s,hs,rfl⟩
   obtain ⟨τ,hτ,hst,hcard,-⟩ := hK s hs
   exact Finset.card_image_le.trans ((Finset.card_le_card hst).trans_eq hcard)
 have hco := wT Γ hΓ (Q.pair (j+1)) μ B c hn
   (j+1) (by omega) hdim r b
 simp only [Nat.add_sub_cancel] at hco
 calc
   _ ≤ ∫⁻ t in Ioo r b, (∫⁻ x in B,∑' σ : aP K n,
         aZ Γ (Q.pair (j+1)) σ j
           {v | aV Γ hΓ K n c v=t} x ∂μ)+ENNReal.ofReal ε :=
     lintegral_mono_ae hlocal
   _ = (∫⁻ t in Ioo r b, ∫⁻ x in B,∑' σ : aP K n,
         aZ Γ (Q.pair (j+1)) σ j
           {v | aV Γ hΓ K n c v=t} x ∂μ) +
       ENNReal.ofReal ε * ENNReal.ofReal (b-r) := by
     rw [lintegral_add_right _ measurable_const,lintegral_const,
       Measure.restrict_apply_univ,Real.volume_Ioo]
   _ ≤ _ := add_le_add hco le_rfl
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [CompactSpace X] [MulAction H X]
 [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
def Fp (c : aD Y) (b : ℝ) : Set (aP K n) :=
 {σ | (bZ σ.val∩{v | aV Γ hΓ K n c v≤b}).Nonempty}
include hn hK in
lemma j6 (c : aD Y) (b : ℝ) (hb : 0≤b) :
   (Fp (K := K) (n := n) Γ hΓ c b).Finite := by
 have hconn (σ : Finset Y) (hs : σ∈K.faces ∧ σ.card=n+1) :
     (Γ.induce (σ : Set Y)).Connected := by
   obtain ⟨τ,hτ,hστ,hcard,hct⟩ := hK σ hs.1
   have he : σ=τ := Finset.eq_of_subset_of_card_le hστ (by rw [hcard,hs.2])
   exact he.symm ▸ hct
 have hfin := lP Γ hΓ hn
   {σ : Finset Y | σ∈K.faces ∧ σ.card=n+1} (fun σ hs=>⟨hs.2,hconn σ hs⟩) c b hb
 apply (hfin.preimage (show Function.Injective (fun σ : aP K n=>σ.val) from Subtype.val_injective).injOn).subset
 rintro σ ⟨v,hv,hvb⟩
 refine ⟨σ.property,?_⟩
 have hvK := (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space
   (show aO σ.val∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces from
     ⟨σ.val,σ.property.1,rfl⟩) (intrinsicInterior_subset hv)
 let p := cE K ⟨v,hvK⟩
 have hp : p.coeff=v := bT K ⟨v,hvK⟩
 refine ⟨p,?_,?_⟩
 · rw [hp]
   exact fG σ.val hv
 · rw [← d7 Γ hΓ K n c p (cV K ⟨v,hvK⟩),hp]
   exact hvb
include hn hK in
lemma pW
   (Q : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (μ : Measure X) [IsFiniteMeasure μ] (B : Set X) (j : ℕ)
   (hd : ∀ x t,t∈(Q.T.val x).complex.faces →
     convexHull ℝ (t : Set (Y →₀ ℝ))⊆Q.P.val x → t.card≤j+1)
   (c : aD Y) (b : ℝ) (hb : 0≤b) :
   gR (n := n) Γ hΓ Q μ B j c b<∞ := by
 let F := (j6 Γ hΓ hn hK c b hb).toFinset
 have hzero (σ : aP K n) (hσ : σ∉F) (x : X) :
     aZ Γ Q σ j {v | aV Γ hΓ K n c v≤b} x=0 := by
   rw [e8]
   have he : (Q.P.val x∩bZ σ.val)∩{v | aV Γ hΓ K n c v≤b}=∅ := by
     apply Set.eq_empty_iff_forall_notMem.mpr
     rintro v ⟨⟨_,hv⟩,hr⟩
     exact hσ ((j6 Γ hΓ hn hK c b hb).mem_toFinset.mpr ⟨v,hv,hr⟩)
   rw [he,measure_empty]
 have hle (x : X) : (∑' σ : aP K n,
       aZ Γ Q σ j {v | aV Γ hΓ K n c v≤b} x) ≤
     ∑ σ∈F,kO Γ Q σ j x := by
   rw [tsum_eq_sum (s := F) (fun σ hσ=>hzero σ hσ x)]
   apply Finset.sum_le_sum
   intro σ _
   rw [e8,qO]
   exact measure_mono Set.inter_subset_left
 apply lt_of_le_of_lt (lintegral_mono hle)
 rw [lintegral_finsetSum F (fun σ _=>(jg Γ Q σ j).continuous.measurable)]
 apply ENNReal.sum_lt_top.mpr
 intro σ _
 apply IsLocallyConstant.lintegral_lt_top (jg Γ Q σ j)
 intro x
 apply xG Γ Q σ _ j x (hd x)
 obtain ⟨τ,hτ,hστ,hcard,hct⟩ := hK σ.val σ.property.1
 have he : σ.val=τ := Finset.eq_of_subset_of_card_le hστ (by rw [hcard,σ.property.2])
 exact he.symm ▸ hct
end Sparse.aR
namespace Sparse.j4
open SimpleGraph
variable {Y : Type*} (Γ : SimpleGraph Y)
lemma QG [DecidableEq Y] {v a b : Y} (p : Γ.Walk v v)
   (ha : a ∈ p.support) (hab : Γ.Adj a b) :
   ∃ q : Γ.Walk v v, q.length = p.length+2 ∧
     q.support.toFinset = insert b p.support.toFinset := by
 let q := (p.takeUntil a ha).append
   ((hab.toWalk.append hab.symm.toWalk).append (p.dropUntil a ha))
 refine ⟨q, ?_, ?_⟩
 · have hl := congrArg SimpleGraph.Walk.length (p.take_spec ha)
   simp only [Walk.length_append] at hl
   simp only [q, Walk.length_append, Adj.length_toWalk]
   omega
 · ext y
   have hm := congrArg (fun r : Γ.Walk v v => y ∈ r.support) (p.take_spec ha)
   simp only [Walk.mem_support_append_iff] at hm
   simp only [q, List.mem_toFinset, Finset.mem_insert, Walk.mem_support_append_iff,
     Adj.support_toWalk, List.mem_cons]
   have haa : a ∈ (p.takeUntil a ha).support := Walk.end_mem_support _
   have hh : y = a → y ∈ (p.takeUntil a ha).support := fun h => h ▸ haa
   tauto
lemma Lc [Fintype Y] [DecidableEq Y] (hΓ : Γ.Connected) (v : Y)
   (k : ℕ) (hk : k < Fintype.card Y) :
   ∃ p : Γ.Walk v v, p.length = 2*k ∧ p.support.toFinset.card = k+1 := by
 induction k with
 | zero => exact ⟨.nil, by simp, by simp⟩
 | succ k ih =>
   obtain ⟨p,hp,hpc⟩ := ih (by omega)
   have hs : p.support.toFinset ≠ Finset.univ := by
     intro he
     have hcc := congrArg Finset.card he
     simp only [Finset.card_univ,hpc] at hcc
     omega
   have hex : ∃ b, b ∉ p.support.toFinset := by
     by_contra! ht
     exact hs (Finset.eq_univ_of_forall ht)
   obtain ⟨b,hb⟩ := hex
   obtain ⟨r⟩ := hΓ.preconnected v b
   obtain ⟨d,_,hd1,hd2⟩ := r.exists_boundary_dart
     (p.support.toFinset : Set Y) (by simp) hb
   obtain ⟨q,hq,hqs⟩ := QG Γ p (by simpa using hd1) d.adj
   refine ⟨q, by omega, ?_⟩
   rw [hqs,Finset.card_insert_of_notMem hd2,hpc]
theorem Ku [Fintype Y] [DecidableEq Y] (hΓ : Γ.Connected)
   (v : Y) : ∃ p : Γ.Walk v v,
     p.length = 2*(Fintype.card Y-1) ∧ p.support.toFinset = Finset.univ := by
 have hn : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr ⟨v⟩
 obtain ⟨p,hp,hpc⟩ := Lc Γ hΓ v (Fintype.card Y-1) (by omega)
 refine ⟨p,hp,Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_⟩
 simp only [Finset.card_univ,hpc]
 omega
lemma qH [DecidableEq Y] (s : Finset Y) (hc : (Γ.induce (s : Set Y)).Connected)
   (v : Y) (hv : v ∈ s) {n : ℕ} (hs : s.card=n+1) :
   ∃ p : Γ.Walk v v, p.length=2*n ∧ p.support.toFinset=s := by
 obtain ⟨p,hp,hps⟩ := Ku (Γ.induce (s : Set Y)) hc ⟨v,hv⟩
 let f := (SimpleGraph.Embedding.induce (G := Γ) (s : Set Y)).toHom
 refine ⟨p.map f, ?_, ?_⟩
 · change (p.map f).length = 2*n
   rw [Walk.length_map,hp]
   have hcard : Fintype.card (s : Set Y) = s.card :=
     Fintype.card_of_subtype s (fun _ => Iff.rfl)
   rw [hcard,hs,Nat.add_sub_cancel]
 · change (p.map f).support.toFinset = s
   rw [Walk.support_map]
   ext y
   simp only [List.mem_toFinset,List.mem_map]
   constructor
   · rintro ⟨a,_,rfl⟩
     exact a.property
   · intro hy
     refine ⟨⟨y,hy⟩,?_,rfl⟩
     have hm : (⟨y,hy⟩ : (s : Set Y)) ∈ p.support.toFinset := hps ▸ Finset.mem_univ _
     exact List.mem_toFinset.mp hm
abbrev jU (v : Y) (n : ℕ) := {p : (b : Y) × Γ.Walk v b // p.2.length = n}
lemma oN (v : Y) : Subsingleton (jU Γ v 0) := by
 refine ⟨?_⟩
 rintro ⟨⟨b,p⟩,hp⟩ ⟨⟨c,q⟩,hq⟩
 have hb := p.eq_of_length_eq_zero hp
 have hc := q.eq_of_length_eq_zero hq
 subst b
 subst c
 have he : p = .nil := Walk.eq_nil_iff_nil.mpr (Walk.length_eq_zero_iff.mp hp)
 have hf : q = .nil := Walk.eq_nil_iff_nil.mpr (Walk.length_eq_zero_iff.mp hq)
 subst p
 subst q
 rfl
def Qm (v : Y) (n : ℕ) :
   jU Γ v (n+1) → (w : Γ.neighborSet v) × jU Γ w n
 | ⟨⟨_,.cons h p⟩,hl⟩ => ⟨⟨_,h⟩,⟨⟨_,p⟩,by simpa using hl⟩⟩
def Qe (v : Y) (n : ℕ) :
   ((w : Γ.neighborSet v) × jU Γ w n) → jU Γ v (n+1)
 | ⟨⟨w,h⟩,⟨⟨b,p⟩,hp⟩⟩ => ⟨⟨b,.cons h p⟩,by change p.length+1=n+1; change p.length=n at hp; omega⟩
lemma q6 (v : Y) (n : ℕ) :
   Function.Injective (Qm Γ v n) := by
 apply Function.LeftInverse.injective (g := Qe Γ v n)
 rintro ⟨⟨b,p⟩,hp⟩
 cases p with
 | nil => simp at hp
 | cons h p => rfl
lemma s7 [Γ.LocallyFinite] (v : Y) (n : ℕ) : Finite (jU Γ v n) := by
 induction n generalizing v with
 | zero =>
   let := oN Γ v
   infer_instance
 | succ n ih =>
   let : ∀ w : Γ.neighborSet v, Finite (jU Γ w n) := fun w => ih w
   exact Finite.of_injective _ (q6 Γ v n)
lemma Nd [Γ.LocallyFinite] (D : ℕ)
   (hD : ∀ v, Fintype.card (Γ.neighborSet v) ≤ D) (v : Y) (n : ℕ) :
   Nat.card (jU Γ v n) ≤ D^n := by
 induction n generalizing v with
 | zero =>
   let := oN Γ v
   rw [Nat.card_of_subsingleton (⟨⟨v,.nil⟩,rfl⟩ : jU Γ v 0)]
   simp
 | succ n ih =>
   let : ∀ w : Γ.neighborSet v, Fintype (jU Γ w n) :=
     fun w => @Fintype.ofFinite _ (s7 Γ w n)
   have hc := Nat.card_le_card_of_injective _ (q6 Γ v n)
   rw [Nat.card_eq_fintype_card (α := (w : Γ.neighborSet v) × jU Γ w n), Fintype.card_sigma] at hc
   calc Nat.card (jU Γ v (n+1)) ≤ _ := hc
        _ ≤ ∑ _w : Γ.neighborSet v, D^n := Finset.sum_le_sum fun w _ => by
          simpa only [Nat.card_eq_fintype_card] using ih w
        _ = Fintype.card (Γ.neighborSet v)*D^n := by simp
        _ ≤ D*D^n := Nat.mul_le_mul_right _ (hD v)
        _ = D^(n+1) := by rw [pow_succ, Nat.mul_comm]
abbrev jz (v : Y) (n : ℕ) :=
 {s : Finset Y // v ∈ s ∧ s.card=n+1 ∧ (Γ.induce (s : Set Y)).Connected}
def mK [DecidableEq Y] (v : Y) (n : ℕ) (s : jz Γ v n) :
   Γ.Walk v v := (qH Γ s.val s.property.2.2 v s.property.1
     s.property.2.1).choose
lemma EI [DecidableEq Y] (v : Y) (n : ℕ) (s : jz Γ v n) :
   (mK Γ v n s).length=2*n :=
 (qH Γ s.val s.property.2.2 v s.property.1 s.property.2.1).choose_spec.1
lemma qz [DecidableEq Y] (v : Y) (n : ℕ) (s : jz Γ v n) :
   (mK Γ v n s).support.toFinset=s.val :=
 (qH Γ s.val s.property.2.2 v s.property.1 s.property.2.1).choose_spec.2
def Kt [DecidableEq Y] (v : Y) (n : ℕ) :
   jz Γ v n → jU Γ v (2*n) :=
 fun s => ⟨⟨v,mK Γ v n s⟩,EI Γ v n s⟩
lemma nS [DecidableEq Y] (v : Y) (n : ℕ) :
   Function.Injective (Kt Γ v n) := by
 intro s t he
 have hs := congrArg (fun w : jU Γ v (2*n) => w.val.2.support.toFinset) he
 change (mK Γ v n s).support.toFinset =
   (mK Γ v n t).support.toFinset at hs
 rw [qz,qz] at hs
 exact Subtype.ext hs
lemma v8 [Γ.LocallyFinite] (v : Y) (n : ℕ) : Finite (jz Γ v n) := by
 classical
 let := s7 Γ v (2*n)
 exact Finite.of_injective _ (nS Γ v n)
theorem Jr [Γ.LocallyFinite] (D : ℕ)
   (hD : ∀ v, Fintype.card (Γ.neighborSet v) ≤ D) (v : Y) (n : ℕ) :
   Nat.card (jz Γ v n) ≤ D^(2*n) := by
 classical
 let := s7 Γ v (2*n)
 exact (Nat.card_le_card_of_injective _ (nS Γ v n)).trans
   (Nd Γ D hD v (2*n))
end Sparse.j4
namespace Sparse.aR
open Set Finset
variable {Y : Type*} (Γ : SimpleGraph Y) [DecidableEq Y] [Γ.LocallyFinite]
lemma EO (D : ℕ) (hD : 2 ≤ D)
   (hdeg : ∀ v, Fintype.card (Γ.neighborSet v) ≤ D) (k : ℕ) (v : Y) :
   (neighborhood Γ k v).card + 1 ≤ D^(k+1) := by
 induction k generalizing v with
 | zero => simpa [neighborhood] using hD
 | succ k ih =>
   have hi : ((Γ.neighborFinset v).biUnion (neighborhood Γ k)).card ≤
       ∑ w ∈ Γ.neighborFinset v, (neighborhood Γ k w).card := Finset.card_biUnion_le
   have hn : (Γ.neighborFinset v).card ≤ D := by
     rw [SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
     exact hdeg v
   have hp := Finset.card_insert_le v ((Γ.neighborFinset v).biUnion (neighborhood Γ k))
   have hexp : 1 ≤ D^(k+1) := Nat.one_le_pow _ _ (by omega)
   have hraw : (neighborhood Γ (k+1) v).card + 1 ≤
       2 + (Γ.neighborFinset v).card * (D^(k+1)-1) := by
     change (insert v ((Γ.neighborFinset v).biUnion (neighborhood Γ k))).card +1 ≤ _
     have hb : (∑ w ∈ Γ.neighborFinset v, (neighborhood Γ k w).card) ≤
         (Γ.neighborFinset v).card * (D^(k+1)-1) := by
       calc
         _ ≤ ∑ _w ∈ Γ.neighborFinset v, (D^(k+1)-1) :=
           Finset.sum_le_sum fun w _ => by have hh := ih w; omega
         _ = _ := by simp
     omega
   calc
     _ ≤ 2 + (Γ.neighborFinset v).card * (D^(k+1)-1) := hraw
     _ ≤ 2 + D * (D^(k+1)-1) := by gcongr
     _ ≤ D * D^(k+1) := by
       have heq : D^(k+1)-1+1 = D^(k+1) := Nat.sub_add_cancel hexp
       nlinarith
     _ = D^(k+1+1) := (pow_succ' D (k+1)).symm
lemma JO (D : ℕ) (hD : 2 ≤ D)
   (hdeg : ∀ v, Fintype.card (Γ.neighborSet v) ≤ D) (k : ℕ) (v : Y) :
   (neighborhood Γ k v).card ≤ D^(k+1) := by
 have h := EO Γ D hD hdeg k v
 omega
lemma z6 (D : ℕ) (hD : 2 ≤ D)
   (hdeg : ∀ v, Fintype.card (Γ.neighborSet v) ≤ D) (k : ℕ) (A : Finset Y) :
   (A.biUnion (neighborhood Γ k)).card ≤ A.card * D^(k+1) := by
 calc
   _ ≤ ∑ v ∈ A, (neighborhood Γ k v).card := Finset.card_biUnion_le
   _ ≤ ∑ _v ∈ A, D^(k+1) := Finset.sum_le_sum fun v _ =>
     JO Γ D hD hdeg k v
   _ = _ := by simp
end Sparse.aR
namespace Sparse.j4
open Set Finset
variable {Y : Type*} (Γ : SimpleGraph Y) [DecidableEq Y] [Γ.LocallyFinite]
abbrev j7 (B : Finset Y) (n : ℕ) :=
 {s : Finset Y // s.card = n+1 ∧ (Γ.induce (s : Set Y)).Connected ∧
   ∃ v ∈ B, v ∈ s}
noncomputable def OQ (B : Finset Y) (n : ℕ) :
   j7 Γ B n → (v : B) × jz Γ v n := fun s =>
 ⟨⟨s.property.2.2.choose,s.property.2.2.choose_spec.1⟩,
   ⟨s.val,s.property.2.2.choose_spec.2,s.property.1,s.property.2.1⟩⟩
omit [DecidableEq Y] [Γ.LocallyFinite] in
lemma pZ (B : Finset Y) (n : ℕ) :
   Function.Injective (OQ Γ B n) := by
 intro s t h
 exact Subtype.ext (congrArg (fun p : (v : B) × jz Γ v n => p.2.val) h)
omit [DecidableEq Y] in
lemma EW (B : Finset Y) (n : ℕ) :
   Finite (j7 Γ B n) := by
 let : ∀ v : B, Finite (jz Γ v n) := fun v => v8 Γ v n
 exact Finite.of_injective _ (pZ Γ B n)
omit [DecidableEq Y] in
theorem DG (D : ℕ)
   (hdeg : ∀ v, Fintype.card (Γ.neighborSet v) ≤ D) (B : Finset Y) (n : ℕ) :
   Nat.card (j7 Γ B n) ≤ B.card * D^(2*n) := by
 let : ∀ v : B, Fintype (jz Γ v n) :=
   fun v => @Fintype.ofFinite _ (v8 Γ v n)
 have hc := Nat.card_le_card_of_injective _ (pZ Γ B n)
 rw [Nat.card_eq_fintype_card (α := (v : B) × jz Γ v n),Fintype.card_sigma] at hc
 calc
   _ ≤ _ := hc
   _ ≤ ∑ _v : B, D^(2*n) := by
     apply Finset.sum_le_sum
     intro v _
     simpa only [Nat.card_eq_fintype_card] using Jr Γ D hdeg v n
   _ = _ := by simp
end Sparse.j4
namespace Sparse.aR
open aD
variable {Y : Type*} (Γ : SimpleGraph Y) [DecidableEq Y] [Γ.LocallyFinite]
lemma EU (hΓ : Γ.Connected) {n : ℕ} (hn : 0<n)
   (c p : aD Y) (σ : Finset Y) (hp : p.coeff.support ⊆ σ)
   (s : ℝ) (hs : 0 ≤ s)
   (hball : @rho Y (bC Γ hΓ).toPseudoMetricSpace n c p ≤ s) :
   ∃ v ∈ c.coeff.support.biUnion (neighborhood Γ ⌊s * Real.sqrt (n : ℝ)⌋₊), v ∈ σ := by
 let : MetricSpace Y := bC Γ hΓ
 obtain ⟨a,ha,v,hv,hav⟩ := vZ hn c p
 have hle : (Γ.dist a v : ℝ) ≤ s * Real.sqrt (n : ℝ) := by
   change (Γ.dist a v : ℝ) ≤ Real.sqrt (n : ℝ) * rho n c p at hav
   calc _ ≤ Real.sqrt (n : ℝ) * rho n c p := hav
        _ ≤ Real.sqrt (n : ℝ) * s := mul_le_mul_of_nonneg_left hball (Real.sqrt_nonneg _)
        _ = _ := mul_comm _ _
 exact ⟨v,Finset.mem_biUnion.mpr ⟨a,ha,m5 Γ hΓ
   ((Nat.le_floor_iff (mul_nonneg hs (Real.sqrt_nonneg _))).mpr hle)⟩,hp hv⟩
abbrev pL (hΓ : Γ.Connected) (n : ℕ) (tops : Set (Finset Y))
   (c : aD Y) (s : ℝ) :=
 {σ : Finset Y // σ ∈ tops ∧ ∃ p : aD Y, p.coeff.support ⊆ σ ∧
   @rho Y (bC Γ hΓ).toPseudoMetricSpace n c p ≤ s}
theorem Ls (hΓ : Γ.Connected) (D : ℕ) (hD : 2 ≤ D)
   (hdeg : ∀ v, Fintype.card (Γ.neighborSet v) ≤ D) {n : ℕ} (hn : 0<n)
   (tops : Set (Finset Y))
   (htop : ∀ σ∈tops, σ.card=n+1 ∧ (Γ.induce (σ : Set Y)).Connected)
   (c : aD Y) (s : ℝ) (hs : 0 ≤ s) :
   Nat.card (pL Γ hΓ n tops c s) ≤
     c.coeff.support.card * D^(⌊s * Real.sqrt (n : ℝ)⌋₊+1) * D^(2*n) := by
 let B := c.coeff.support.biUnion (neighborhood Γ ⌊s * Real.sqrt (n : ℝ)⌋₊)
 let f : pL Γ hΓ n tops c s → j4.j7 Γ B n := fun σ =>
   ⟨σ.val,(htop σ.val σ.property.1).1,(htop σ.val σ.property.1).2,by
     obtain ⟨p,hp,hball⟩ := σ.property.2
     exact EU Γ hΓ hn c p σ.val hp s hs hball⟩
 have hf : Function.Injective f := by
   intro σ τ h
   apply Subtype.ext
   exact congrArg (fun x : j4.j7 Γ B n => x.val) h
 have : Finite (j4.j7 Γ B n) :=
   j4.EW Γ B n
 calc
   _ ≤ Nat.card (j4.j7 Γ B n) := Nat.card_le_card_of_injective f hf
   _ ≤ B.card * D^(2*n) := j4.DG Γ D hdeg B n
   _ ≤ _ := Nat.mul_le_mul_right _ (z6 Γ D hD hdeg _ _)
theorem Az (hΓ : Γ.Connected) (D : ℕ) (hD : 2 ≤ D)
   (hdeg : ∀ v, Fintype.card (Γ.neighborSet v) ≤ D) {n : ℕ} (hn : 0<n)
   (tops : Set (Finset Y))
   (htop : ∀ σ∈tops, σ.card=n+1 ∧ (Γ.induce (σ : Set Y)).Connected)
   (c : aD Y) (hc : c.coeff.support.card ≤ n+1) (s : ℝ) (hs : 0 ≤ s) :
   Nat.card (pL Γ hΓ n tops c s) ≤
     (n+1) * D^(⌊s * Real.sqrt (n : ℝ)⌋₊+1) * D^(2*n) := by
 exact (Ls Γ hΓ D hD hdeg hn tops htop c s hs).trans
   (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))
end Sparse.aR
end aE
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace Sparse
noncomputable def dY (n : ℕ) (t : ℝ) : ℝ :=
 t ^ n / (n.factorial : ℝ)
noncomputable def gW (n : ℕ) (t : ℝ) : ℝ :=
 ∑ i ∈ Finset.range n, dY (i + 1) t
lemma kW (n : ℕ) : Continuous (dY n) := by
 unfold dY
 fun_prop
lemma qX (n : ℕ) : Continuous (gW n) := by
 unfold gW
 exact continuous_finsetSum _ fun _ _ => kW _
@[simp] lemma Q7 (t : ℝ) : dY 0 t = 1 := by
 simp [dY]
@[simp] lemma Q8 (t : ℝ) : gW 0 t = 0 := by
 simp [gW]
@[simp] lemma Oc (t : ℝ) : dY 1 t = t := by
 simp [dY]
lemma uq (n : ℕ) (b : ℝ) :
   (∫ t in 0..b, dY n t) = dY (n + 1) b := by
 unfold dY
 rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero n),
   sub_zero, div_div, Nat.factorial_succ]
 simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
lemma Ja (n : ℕ) (b : ℝ) :
   (∫ t in 0..b, gW n t) + b = gW (n + 1) b := by
 unfold gW
 rw [intervalIntegral.integral_finsetSum (fun i _ =>
   (kW (i + 1)).intervalIntegrable 0 b)]
 simp only [uq]
 rw [Finset.sum_range_succ']
 simp only [zero_add, Oc]
lemma GO (n : ℕ) (b c ε : ℝ) :
   (∫ t in 0..b, c * dY n t - ε * gW n t) - ε * b =
     c * dY (n + 1) b - ε * gW (n + 1) b := by
 have hc : IntervalIntegrable (fun t => c * dY n t) volume 0 b :=
   (continuous_const.mul (kW n)).intervalIntegrable 0 b
 have he : IntervalIntegrable (fun t => ε * gW n t) volume 0 b :=
   (continuous_const.mul (qX n)).intervalIntegrable 0 b
 rw [intervalIntegral.integral_sub hc he,
   intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
   uq]
 have h := Ja n b
 rw [← h]
 ring
theorem yW
   (M : ℕ → ℝ → ℝ) (n : ℕ) (L ε : ℝ)
   (hmono : ∀ k, Monotone (M k))
   (hstep : ∀ k < n, ∀ b ∈ Set.Icc 0 L,
     (∫ t in 0..b, M k t) - ε * b ≤ M (k + 1) b) :
   ∀ k ≤ n, ∀ b ∈ Set.Icc 0 L,
     M 0 0 * dY k b - ε * gW k b ≤ M k b := by
 intro k
 induction k with
 | zero =>
     intro _ b hb
     simpa using hmono 0 hb.1
 | succ k ih =>
     intro hk b hb
     have hk' : k ≤ n := Nat.le_trans (Nat.le_succ k) hk
     have hm :
         (∫ t in 0..b, M 0 0 * dY k t - ε * gW k t) ≤
           ∫ t in 0..b, M k t := by
       apply intervalIntegral.integral_mono_on hb.1
         (((continuous_const.mul (kW k)).sub
           (continuous_const.mul (qX k))).intervalIntegrable 0 b)
         (hmono k).intervalIntegrable
       intro t ht
       exact ih hk' t ⟨ht.1, ht.2.trans hb.2⟩
     have hs := hstep k (Nat.lt_of_succ_le hk) b hb
     rw [← GO k b (M 0 0) ε]
     linarith
theorem zV
   (A V μ M ε E : ℝ) (hVA : V < A) (hV : 0 ≤ V)
   (hμM : μ ≤ M) (hbound : A * M ≤ V * μ + ε * E) :
   M ≤ E / (A - V) * ε := by
 have hpos : 0 < A - V := sub_pos.mpr hVA
 have hmul : V * μ ≤ V * M := mul_le_mul_of_nonneg_left hμM hV
 have h : (A - V) * M ≤ ε * E := by nlinarith
 have h' : M ≤ (ε * E) / (A - V) := (le_div_iff₀ hpos).2 (by nlinarith)
 convert h' using 1
 ring
def lG (D : ℕ) : ℕ := (4 * D ^ 3 + D + 3) ^ 2
lemma Gh {t : ℕ} (ht : 6 ≤ t) : (t + 1) ^ 2 ≤ 2 ^ t := by
 induction t, ht using Nat.le_induction with
 | base => norm_num
 | succ t ht ih =>
     rw [pow_succ (2 : ℕ) t]
     have hsq : (t + 1 + 1) ^ 2 ≤ 2 * (t + 1) ^ 2 := by nlinarith
     omega
lemma real_sqrt_lt_nat_sqrt_succ (n : ℕ) :
   Real.sqrt (n : ℝ) < (Nat.sqrt n : ℝ) + 1 := by
 have hs := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
 have hn : (n : ℝ) < ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
   exact_mod_cast Nat.lt_succ_sqrt' n
 have ht : (0 : ℝ) ≤ Nat.sqrt n := Nat.cast_nonneg _
 nlinarith [Real.sqrt_nonneg (n : ℝ)]
lemma EH (D n : ℕ) :
   ⌊(4 * (D : ℝ) ^ 2) * Real.sqrt (n : ℝ)⌋₊ ≤
     4 * D ^ 2 * (Nat.sqrt n + 1) := by
 have hnonneg : 0 ≤ (4 * (D : ℝ) ^ 2) * Real.sqrt (n : ℝ) := by positivity
 have hfloor := Nat.floor_le hnonneg
 have hroot := (real_sqrt_lt_nat_sqrt_succ n).le
 have hmul := mul_le_mul_of_nonneg_left hroot (by positivity : (0 : ℝ) ≤ 4 * (D : ℝ) ^ 2)
 have h : (⌊(4 * (D : ℝ) ^ 2) * Real.sqrt (n : ℝ)⌋₊ : ℝ) ≤
     4 * (D : ℝ) ^ 2 * ((Nat.sqrt n : ℝ) + 1) := hfloor.trans hmul
 exact_mod_cast h
theorem Dt (D n : ℕ) (hD : 2 ≤ D)
   (hn : lG D ≤ n) :
   (n + 1) * D ^ (⌊(4 * (D : ℝ) ^ 2) * Real.sqrt (n : ℝ)⌋₊ + 1) < 2 ^ n := by
 let t := Nat.sqrt n
 have ht : 4 * D ^ 3 + D + 3 ≤ t := Nat.le_sqrt'.mpr hn
 have htp : 6 ≤ t := by
   have hcube : 1 ≤ D ^ 3 := Nat.one_le_pow 3 D (by omega)
   omega
 have hnt : n + 1 ≤ 2 ^ t :=
   (Nat.succ_le_succ_sqrt' n).trans (Gh htp)
 have hfloor := EH D n
 have hbase : D ≤ 2 ^ D := (Nat.lt_two_pow_self (n := D)).le
 have hexp : t + D * (4 * D ^ 2 * (t + 1) + 1) < t ^ 2 := by
   have h1 : (4 * D ^ 3 + D + 3) * t ≤ t * t := Nat.mul_le_mul_right t ht
   have h2 : 4 * D ^ 3 + D + 3 ≤ 3 * t := by omega
   nlinarith
 calc
   (n + 1) * D ^ (⌊(4 * (D : ℝ) ^ 2) * Real.sqrt (n : ℝ)⌋₊ + 1)
       ≤ 2 ^ t * (2 ^ D) ^ (4 * D ^ 2 * (t + 1) + 1) := by
         apply Nat.mul_le_mul hnt
         exact (Nat.pow_le_pow_left hbase _).trans
           (Nat.pow_le_pow_right (by positivity) (Nat.add_le_add_right hfloor 1))
   _ = 2 ^ (t + D * (4 * D ^ 2 * (t + 1) + 1)) := by
     rw [← pow_mul, ← pow_add]
   _ < 2 ^ (t ^ 2) := Nat.pow_lt_pow_right (by omega) hexp
   _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.sqrt_le' n)
theorem J6 (D n : ℕ) (hD : 2 ≤ D)
   (hn : lG D ≤ n) :
   ((n + 1 : ℕ) : ℝ) * (D : ℝ) ^
      (⌊(4 * (D : ℝ) ^ 2) * Real.sqrt (n : ℝ)⌋₊ + 1) *
      (D : ℝ) ^ (2 * n) / (n.factorial : ℝ) <
     (2 * (D : ℝ) ^ 2) ^ n / (n.factorial : ℝ) := by
 have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
 apply (div_lt_div_iff_of_pos_right hf).2
 have h := Dt D n hD hn
 have hc : ((n + 1 : ℕ) : ℝ) * (D : ℝ) ^
     (⌊(4 * (D : ℝ) ^ 2) * Real.sqrt (n : ℝ)⌋₊ + 1) < (2 : ℝ) ^ n := by
   exact_mod_cast h
 have hDp : (0 : ℝ) < (D : ℝ) ^ (2 * n) := by positivity
 have hm := mul_lt_mul_of_pos_right hc hDp
 simpa only [mul_pow, pow_mul] using hm
end Sparse
namespace Sparse.aR
open Set Finset MeasureTheory
open scoped aE.Sparse Classical ENNReal
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X] [MeasurableSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
omit [DecidableEq Y] [Γ.LocallyFinite] in
include hK in
lemma nF (σ : aP K n) : (Γ.induce (σ.val : Set Y)).Connected := by
 obtain ⟨τ,_,hστ,hcard,hct⟩ := hK σ.val σ.property.1
 have he : σ.val=τ := Finset.eq_of_subset_of_card_le hστ (by rw [hcard,σ.property.2])
 exact he.symm ▸ hct
omit [MeasurableSpace X] [Γ.LocallyFinite] in
include hK in
lemma Ed
   (Q : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (W : Set (Y →₀ ℝ)) (x : X) :
   aZ Γ Q σ n W x ≤ ENNReal.ofReal (1/(n.factorial : ℝ)) := by
 rw [←El (gO Γ σ.val σ.property.2)
   (n5 Γ σ.val σ.property.2 (nF Γ hK σ))]
 apply Oi
 rintro _ ⟨v,⟨_,hv,_⟩,rfl⟩
 exact nP _ _ (intrinsicInterior_subset hv)
include hn hK in
lemma Nm (D : ℕ) (hD : 2≤D)
   (hdeg : ∀ v,Fintype.card (Γ.neighborSet v)≤D)
   (c : aD Y) (hc : c.coeff.support.card≤n+1) (b : ℝ) (hb : 0≤b) :
   Nat.card (Fp (K := K) (n := n) Γ hΓ c b) ≤
     (n+1)*D^(⌊b*Real.sqrt (n : ℝ)⌋₊+1)*D^(2*n) := by
 let tops : Set (Finset Y) := {s | s∈K.faces ∧ s.card=n+1}
 let f : Fp (K := K) (n := n) Γ hΓ c b → pL Γ hΓ n tops c b := fun σ=>by
   refine ⟨σ.val.val,σ.val.property,?_⟩
   obtain ⟨v,hv,hvb⟩ := σ.property
   have hvK := (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space
     (show aO σ.val.val∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces from
       ⟨σ.val.val,σ.val.property.1,rfl⟩) (intrinsicInterior_subset hv)
   let p := cE K ⟨v,hvK⟩
   have hp : p.coeff=v := bT K ⟨v,hvK⟩
   refine ⟨p,?_,?_⟩
   · rw [hp]; exact fG _ hv
   · rw [←d7 Γ hΓ K n c p (cV K ⟨v,hvK⟩),hp]
     exact hvb
 have hf : Function.Injective f := by
   intro σ τ h
   apply Subtype.ext
   apply Subtype.ext
   exact congrArg (fun s : pL Γ hΓ n tops c b=>s.val) h
 have hfin := lP Γ hΓ hn tops
   (fun s hs=>⟨hs.2,nF Γ hK ⟨s,hs⟩⟩) c b hb
 let : Finite (pL Γ hΓ n tops c b) := hfin.to_subtype
 exact (Nat.card_le_card_of_injective f hf).trans
   (Az Γ hΓ D hD hdeg hn tops
     (fun s hs=>⟨hs.2,nF Γ hK ⟨s,hs⟩⟩) c hc b hb)
include hn hK in
lemma MA
   (Q : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (μ : Measure X) (B : Set X) (c : aD Y)
   (hc : c.coeff.support.card≤n+1) (b : ℝ) (hb : 0≤b)
   (D : ℕ) (hD : 2≤D) (hdeg : ∀ v,Fintype.card (Γ.neighborSet v)≤D) :
   gR (n := n) Γ hΓ Q μ B n c b ≤
     ((n+1)*D^(⌊b*Real.sqrt (n : ℝ)⌋₊+1)*D^(2*n) : ℕ) *
       ENNReal.ofReal (1/(n.factorial : ℝ)) * μ B := by
 let F := (j6 Γ hΓ hn hK c b hb).toFinset
 have hzero (σ : aP K n) (hσ : σ∉F) (x : X) :
     aZ Γ Q σ n {v | aV Γ hΓ K n c v≤b} x=0 := by
   rw [e8]
   have he : (Q.P.val x∩bZ σ.val)∩{v | aV Γ hΓ K n c v≤b}=∅ := by
     apply Set.eq_empty_iff_forall_notMem.mpr
     rintro v ⟨⟨_,hv⟩,hr⟩
     exact hσ ((j6 Γ hΓ hn hK c b hb).mem_toFinset.mpr ⟨v,hv,hr⟩)
   rw [he,measure_empty]
 have hle (x : X) : (∑' σ : aP K n,
       aZ Γ Q σ n {v | aV Γ hΓ K n c v≤b} x) ≤
     (F.card : ℝ≥0∞)*ENNReal.ofReal (1/(n.factorial : ℝ)) := by
   rw [tsum_eq_sum (s := F) (fun σ hσ=>hzero σ hσ x)]
   simpa using Finset.sum_le_sum (s := F) (fun σ _=>Ed Γ hK Q σ _ x)
 have hcard : F.card≤(n+1)*D^(⌊b*Real.sqrt (n : ℝ)⌋₊+1)*D^(2*n) := by
   have h := Nm Γ hΓ hn hK D hD hdeg c hc b hb
   simpa only [Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card _ (j6 Γ hΓ hn hK c b hb),F] using h
 calc
   _ ≤ ∫⁻ _x in B, (F.card : ℝ≥0∞)*ENNReal.ofReal (1/(n.factorial : ℝ)) ∂μ := lintegral_mono hle
   _ = (F.card : ℝ≥0∞)*ENNReal.ofReal (1/(n.factorial : ℝ))*μ B := by simp
   _ ≤ _ := by gcongr
end Sparse.aR
namespace Sparse
open Set MeasureTheory
open scoped ENNReal
lemma Bn (F : ℝ → ℝ≥0∞) (hmono : Monotone F)
   (hfin : ∀ t,F t<∞) (r b ε : ℝ) (hrb : r≤b) (hε : 0≤ε)
   (C : ℝ≥0∞) (hC : C<∞)
   (h : (∫⁻ t in Ioo r b,F t)≤C+ENNReal.ofReal ε*ENNReal.ofReal (b-r)) :
   (∫ t in r..b,(F t).toReal)≤C.toReal+ε*(b-r) := by
 rw [intervalIntegral.integral_of_le hrb,integral_Ioc_eq_integral_Ioo,
   integral_toReal hmono.measurable.aemeasurable (Filter.Eventually.of_forall hfin)]
 have ht : C+ENNReal.ofReal ε*ENNReal.ofReal (b-r)≠∞ := by finiteness
 have hh := ENNReal.toReal_mono ht h
 rw [ENNReal.toReal_add hC.ne (by finiteness),ENNReal.toReal_mul,
   ENNReal.toReal_ofReal hε,ENNReal.toReal_ofReal (sub_nonneg.mpr hrb)] at hh
 exact hh
theorem Lg (M : ℕ → ℝ → ℝ≥0∞) (n : ℕ) (r R ε : ℝ)
   (hrR : r≤R) (hε : 0≤ε) (hmono : ∀ k,Monotone (M k))
   (hfin : ∀ k t,M k t<∞)
   (hstep : ∀ k<n,∀ b∈Icc r R,
     (∫⁻ t in Ioo r b,M k t)≤M (k+1) b+ENNReal.ofReal ε*ENNReal.ofReal (b-r)) :
   (M 0 r).toReal*dY n (R-r)-ε*gW n (R-r)≤(M n R).toReal := by
 let F : ℕ → ℝ → ℝ := fun k t=>(M k (r+t)).toReal
 have hFm k : Monotone (F k) := fun a b hab=>
   ENNReal.toReal_mono (hfin k _).ne (hmono k (add_le_add le_rfl hab))
 have hFs k (hk : k<n) b (hb : b∈Icc 0 (R-r)) :
     (∫ t in 0..b,F k t)-ε*b≤F (k+1) b := by
   have hle := Bn (M k) (hmono k) (hfin k) r (r+b) ε
     (by linarith [hb.1]) hε (M (k+1) (r+b)) (hfin _ _) (hstep k hk _ ⟨by linarith [hb.1],by linarith [hb.2]⟩)
   have he : (∫ t in 0..b,F k t) = ∫ t in r..r+b,(M k t).toReal := by
     simpa only [F,add_zero] using intervalIntegral.integral_comp_add_left (a := 0) (b := b) (fun t=>(M k t).toReal) r
   rw [he]
   dsimp [F]
   linarith
 have hi := yW F n (R-r) ε hFm hFs n le_rfl (R-r)
   ⟨sub_nonneg.mpr hrR,le_rfl⟩
 simpa only [F,add_zero,add_sub_cancel] using hi
end Sparse
namespace Sparse.aR
open Set Finset MeasureTheory
open scoped aE.Sparse Classical ENNReal
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
 [Countable H] [IsCancelSMul H Y]
 [TopologicalSpace X] [CompactSpace X] [MulAction H X] [ContinuousConstSMul H X]
 [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)]
local instance : MulAction H (aP K n) := e5 K n hact.out
local instance : Countable (aP K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : aP K n) : Finite (MulAction.stabilizer H σ) :=
 d9 K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (aP K n))]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hΓaut : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
variable (hi : ∀ h : H,@Isometry Y Y (bC Γ hΓ).toPseudoEMetricSpace
 (bC Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
def jh (D n : ℕ) (R : ℝ) : ℝ :=
 ((n+1)*D^(⌊R*Real.sqrt (n : ℝ)⌋₊+1)*D^(2*n) : ℕ) / (n.factorial : ℝ)
include hi hn hK hΓaut in
theorem KG (μ : Measure X) [IsFiniteMeasure μ]
   (hμ : ∀ h : H,MeasurePreserving (fun x : X=>h•x) μ μ)
   {R ε : ℝ} (hR : 0<R) (hε : 0≤ε)
   (Q : aF.bF (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
     (aW Γ hΓ K n) R n)
   (hmin : Q.NearMinimal (aW Γ hΓ K n) R
     (fun d P=>(gY Γ μ (f5.jW (H := H) (T := aP K n)) P d).toReal) ε)
   (c : aD Y) (hc : c.coeff.support.card≤n+1) (B : Set X) (hB : IsClopen B)
   (hdisj : ∀ x,Pairwise (fun h k : H=>Disjoint
     (bR B (dS K Γ hΓ (n := n) c (Iic R)) h x)
     (bR B (dS K Γ hΓ (n := n) c (Iic R)) k x)))
   (r : ℝ) (hr : 0≤r) (hrR : r≤R)
   (D : ℕ) (hD : 2≤D) (hdeg : ∀ v,Fintype.card (Γ.neighborSet v)≤D) :
   dY n (R-r) * (gR (n := n) Γ hΓ (Q.pair 0) μ B 0 c r).toReal ≤
     jh D n R * (μ B).toReal + ε*gW n (R-r) := by
 have hdim j (hj : j≤n) x t (ht : t∈((Q.pair j).T.val x).complex.faces)
     (htp : convexHull ℝ (t : Set (Y →₀ ℝ))⊆(Q.pair j).P.val x) : t.card≤j+1 := by
   apply (Q.point x).dimension_bound _ hj ht htp
   rintro _ ⟨s,hs,rfl⟩
   obtain ⟨τ,_,hst,hcard,_⟩ := hK s hs
   exact Finset.card_image_le.trans ((Finset.card_le_card hst).trans_eq hcard)
 let M : ℕ → ℝ → ℝ≥0∞ := fun j=>
   gR (n := n) Γ hΓ (Q.pair (min j n)) μ B (min j n) c
 have hmono j : Monotone (M j) := P9 Γ hΓ _ _ _ _ _
 have hfin j t : M j t<∞ := by
   apply lt_of_le_of_lt (hmono j (le_max_left t 0))
   exact pW Γ hΓ hn hK _ μ B _ (hdim _ (min_le_right _ _)) c
     (max t 0) (le_max_right _ _)
 have hstep j (hj : j<n) b (hb : b∈Icc r R) :
     (∫⁻ t in Ioo r b,M j t)≤M (j+1) b+ENNReal.ofReal ε*ENNReal.ofReal (b-r) := by
   simpa only [M,min_eq_left hj.le,min_eq_left (Nat.succ_le_iff.mpr hj)] using
     Lj Γ hΓ hΓaut hi hn hK μ hμ hR hε Q hmin hj c B hB hdisj r b hr hb.2
 have ht := Lg M n r R ε hrR hε hmono hfin hstep
 have htop := MA Γ hΓ hn hK (Q.pair n) μ B c hc R hR.le D hD hdeg
 have htop' := ENNReal.toReal_mono (by finiteness) htop
 have hv : (gR (n := n) Γ hΓ (Q.pair n) μ B n c R).toReal ≤
     jh D n R * (μ B).toReal := by
   simpa [jh,ENNReal.toReal_mul,ENNReal.toReal_add,div_eq_mul_inv] using htop'
 simp only [M,min_self,zero_min] at ht
 nlinarith
end Sparse.aR
end aE
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace Sparse.aR
open Set Finset MeasureTheory
open scoped aE.Sparse Classical ENNReal
section
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
def jL
   (Q : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (j : ℕ) (c : aD Y) (t : ℝ) (x : X) : ℝ≥0∞ :=
 ∑' σ : aP K n,aZ Γ Q σ j
   {v | aV Γ hΓ K n c v≤t} x
omit [Γ.LocallyFinite] in
lemma nQ
   (Q : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (j : ℕ) (c : aD Y) (b : ℝ) (σ : aP K n)
   (hσ : σ∉Fp (K := K) (n := n) Γ hΓ c b) (x : X) :
   aZ Γ Q σ j {v | aV Γ hΓ K n c v≤b} x=0 := by
 rw [e8]
 have he : (Q.P.val x∩bZ σ.val)∩{v | aV Γ hΓ K n c v≤b}=∅ := by
   apply Set.eq_empty_iff_forall_notMem.mpr
   rintro v ⟨⟨_,hv⟩,hr⟩
   exact hσ ⟨v,hv,hr⟩
 rw [he,measure_empty]
include hn hK in
lemma oq
   (Q : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (j : ℕ) (c : aD Y) (b : ℝ) (hb : 0≤b) :
   IsLocallyConstant (jL (n := n) Γ hΓ Q j c b) := by
 let F := (j6 Γ hΓ hn hK c b hb).toFinset
 have he (x : X) : jL (n := n) Γ hΓ Q j c b x =
     ∑ σ∈F,aZ Γ Q σ j {v | aV Γ hΓ K n c v≤b} x := by
   apply tsum_eq_sum
   intro σ hσ
   exact nQ Γ hΓ Q j c b σ
     (fun h=>hσ ((j6 Γ hΓ hn hK c b hb).mem_toFinset.mpr h)) x
 apply (IsLocallyConstant.iff_eventually_eq _).mpr
 intro x
 have hall : ∀ᶠ y in nhds x,∀ σ∈F,
     aZ Γ Q σ j {v | aV Γ hΓ K n c v≤b} y=
     aZ Γ Q σ j {v | aV Γ hΓ K n c v≤b} x :=
   F.eventually_all.mpr fun σ _=>(l6 Γ Q σ j _).eventually_eq x
 filter_upwards [hall] with y hy
 rw [he,he]
 exact Finset.sum_congr rfl hy
omit [Γ.LocallyFinite] in
include hK in
lemma kA
   (Q : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (W : Set (Y →₀ ℝ)) (x : X) :
   aZ Γ Q σ 0 W x = Measure.count
     (bU σ.val σ.property.2 '' (Q.P.val x∩(bZ σ.val∩W))) := by
 apply Oa _ (n5 Γ σ.val σ.property.2 (nF Γ hK σ))
 rintro _ ⟨v,⟨_,hv,_⟩,rfl⟩
 exact jZ _ _ (intrinsicInterior_subset hv)
omit [Γ.LocallyFinite] in
include hK in
lemma uW
   (Q : aF.cO (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (c : aD Y) (b : ℝ) (x : X)
   (hx : jL (n := n) Γ hΓ Q 0 c b x≠0) :
   1≤jL (n := n) Γ hΓ Q 0 c b x := by
 have hex : ∃ σ : aP K n,
     aZ Γ Q σ 0 {v | aV Γ hΓ K n c v≤b} x≠0 := by
   by_contra! h
   exact hx (by simp only [jL,h,tsum_zero])
 obtain ⟨σ,hσ⟩ := hex
 rw [kA Γ hK] at hσ
 obtain ⟨v,hv⟩ := Measure.count_ne_zero_iff.mp hσ
 calc
   _ = Measure.count ({v} : Set (Fin (n+1) → ℝ)) := (Measure.count_singleton v).symm
   _ ≤ _ := measure_mono (singleton_subset_iff.mpr hv)
   _ = aZ Γ Q σ 0 {v | aV Γ hΓ K n c v≤b} x :=
     (kA Γ hK Q σ _ x).symm
   _ ≤ _ := ENNReal.le_tsum (f := fun τ : aP K n =>
     aZ Γ Q τ 0 {v | aV Γ hΓ K n c v≤b} x) σ
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
 [Countable H] [IsCancelSMul H Y]
 [TopologicalSpace X] [CompactSpace X] [MulAction H X] [ContinuousConstSMul H X]
 [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)]
local instance : MulAction H (aP K n) := e5 K n hact.out
local instance : Countable (aP K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : aP K n) : Finite (MulAction.stabilizer H σ) :=
 d9 K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (aP K n))]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hΓaut : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
variable (hi : ∀ h : H,@Isometry Y Y (bC Γ hΓ).toPseudoEMetricSpace
 (bC Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
include hi hn hK hΓaut in
theorem Kd (μ : Measure X) [IsFiniteMeasure μ]
   (hμ : ∀ h : H,MeasurePreserving (fun x : X=>h•x) μ μ)
   {R ε : ℝ} (hR : 0<R) (hε : 0≤ε)
   (Q : aF.bF (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
     (aW Γ hΓ K n) R n)
   (hmin : Q.NearMinimal (aW Γ hΓ K n) R
     (fun d P=>(gY Γ μ (f5.jW (H := H) (T := aP K n)) P d).toReal) ε)
   (c : aD Y) (hc : c.coeff.support.card≤n+1) (A : Set X) (hA : IsClopen A)
   (hdisj : ∀ x,Pairwise (fun h k : H=>Disjoint
     (bR A (dS K Γ hΓ (n := n) c (Iic R)) h x)
     (bR A (dS K Γ hΓ (n := n) c (Iic R)) k x)))
   (r : ℝ) (hr : 0≤r) (hrR : r≤R)
   (D : ℕ) (hD : 2≤D) (hdeg : ∀ v,Fintype.card (Γ.neighborSet v)≤D)
   (hmargin : jh D n R<dY n (R-r)) :
   (gR (n := n) Γ hΓ (Q.pair 0) μ A 0 c r).toReal ≤
     gW n (R-r)/(dY n (R-r)-jh D n R)*ε := by
 let f := jL (n := n) Γ hΓ (Q.pair 0) 0 c r
 let S : Set X := {x | f x≠0}
 have hS : IsClopen S :=
   (oq Γ hΓ hn hK (Q.pair 0) 0 c r hr).isClopen_fiber 0 |>.compl
 let B := A∩S
 have hB : IsClopen B := hA.inter hS
 have hwin (h : H) (x : X) : bR B (dS K Γ hΓ (n := n) c (Iic R)) h x ⊆
     bR A (dS K Γ hΓ (n := n) c (Iic R)) h x := by
   unfold bR
   split_ifs with hb ha
   · exact subset_rfl
   · exact False.elim (ha hb.1)
   · exact empty_subset _
   · exact subset_rfl
 have hdisjB x : Pairwise (fun h k : H=>Disjoint
     (bR B (dS K Γ hΓ (n := n) c (Iic R)) h x)
     (bR B (dS K Γ hΓ (n := n) c (Iic R)) k x)) :=
   fun h k hk=>(hdisj x hk).mono (hwin h x) (hwin k x)
 have he : gR (n := n) Γ hΓ (Q.pair 0) μ B 0 c r =
     gR (n := n) Γ hΓ (Q.pair 0) μ A 0 c r := by
   have hh := setLIntegral_eq_of_support_subset (μ := μ.restrict A) (s := S) (f := f)
     (show Function.support f⊆S from subset_rfl)
   rw [Measure.restrict_restrict hS.isClosed.measurableSet,inter_comm] at hh
   exact hh
 have hμle : μ B≤gR (n := n) Γ hΓ (Q.pair 0) μ B 0 c r := by
   calc
     _ = ∫⁻ _x in B,(1 : ℝ≥0∞) ∂μ := by simp
     _ ≤ _ := setLIntegral_mono' hB.isClosed.measurableSet fun x hx=>
       uW Γ hΓ hK (Q.pair 0) c r x hx.2
 have hdim x t (ht : t∈((Q.pair 0).T.val x).complex.faces)
     (htp : convexHull ℝ (t : Set (Y →₀ ℝ))⊆(Q.pair 0).P.val x) : t.card≤0+1 := by
   apply (Q.point x).dimension_bound _ (Nat.zero_le n) ht htp
   rintro _ ⟨s,hs,rfl⟩
   obtain ⟨τ,_,hst,hcard,_⟩ := hK s hs
   exact Finset.card_image_le.trans ((Finset.card_le_card hst).trans_eq hcard)
 have hf := pW Γ hΓ hn hK (Q.pair 0) μ B 0 hdim c r hr
 have hμle' := ENNReal.toReal_mono hf.ne hμle
 have hv := KG Γ hΓ hΓaut hi hn hK μ hμ hR hε Q hmin c hc
   B hB hdisjB r hr hrR D hD hdeg
 rw [he] at hμle' hv
 exact zV _ _ _ _ _ _ hmargin
   (by unfold jh; positivity) hμle' hv
end Sparse.aR
namespace Sparse
section
open Set TopologicalSpace
open scoped Pointwise Function
variable {H X : Type*} [Group H] [TopologicalSpace X] [MulAction H X]
lemma s8
   [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
   [ContinuousConstSMul H X] [IsCancelSMul H X]
   (x : X) (g : H) (hg : g ≠ 1) :
   ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ Disjoint U (g • U) := by
 have hne : x ≠ g • x := by
   intro h
   exact hg (IsCancelSMul.eq_one_of_smul h.symm)
 obtain ⟨V, hV, hx, hgx⟩ := exists_isClopen_of_totally_separated hne
 refine ⟨V ∩ (fun y : X => g • y) ⁻¹' Vᶜ,
   hV.inter (hV.compl.preimage (continuous_const_smul g)), ⟨hx, hgx⟩, ?_⟩
 apply Set.disjoint_left.mpr
 intro y hy hgy
 obtain ⟨z, hz, rfl⟩ := hgy
 exact hz.2 hy.1
lemma rP
   [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
   [ContinuousConstSMul H X] [IsCancelSMul H X]
   (x : X) (s : Finset H) (hs : 1 ∉ s) :
   ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ ∀ g ∈ s, Disjoint U (g • U) := by
 classical
 induction s using Finset.induction_on with
 | empty => exact ⟨Set.univ, isClopen_univ, Set.mem_univ _, by simp⟩
 | @insert g s hgs ih =>
     have hgone : g ≠ 1 := by
       intro hg
       exact hs (by simp [hg])
     obtain ⟨U, hU, hxU, hUD⟩ := ih (fun h => hs (Finset.mem_insert_of_mem h))
     obtain ⟨V, hV, hxV, hVD⟩ := s8 x g hgone
     refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, ?_⟩
     intro k hk
     rcases Finset.mem_insert.mp hk with rfl | hk
     · exact hVD.mono Set.inter_subset_right (Set.smul_set_mono Set.inter_subset_right)
     · exact (hUD k hk).mono Set.inter_subset_left
         (Set.smul_set_mono Set.inter_subset_left)
theorem sK
   [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
   [ContinuousConstSMul H X] [IsCancelSMul H X]
   (s : Finset H) (hs : 1 ∉ s) :
   ∃ (n : ℕ) (W : Fin n → Clopens X),
     (Set.univ : Set X) ⊆ ⋃ j, (W j : Set X) ∧
     Pairwise (Disjoint on W) ∧
     ∀ j g, g ∈ s → Disjoint (W j : Set X) (g • (W j : Set X)) := by
 classical
 choose U hU hx hD using fun x : X => rP x s hs
 let V : X → Opens X := fun x => ⟨U x, (hU x).isOpen⟩
 have hcover : IsOpenCover V := by
   apply IsOpenCover.of_sets
   apply Set.eq_univ_of_forall
   intro x
   exact Set.mem_iUnion.mpr ⟨x, hx x⟩
 obtain ⟨n, W, hWsub, hWcover, hWdisj⟩ :=
   hcover.exists_finite_nonempty_disjoint_clopen_cover
 refine ⟨n, W, hWcover, hWdisj, ?_⟩
 intro j g hg
 obtain ⟨x, hjx⟩ := (hWsub j).2
 exact (hD x g hg).mono hjx (Set.smul_set_mono hjx)
end
open Set Finset
open scoped Pointwise Classical
variable {H Y : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
lemma Gp (W : Finset Y) (U : Set (Y →₀ ℝ))
   (hU : ∀ p∈U,p≠0 ∧ p.support⊆W) :
   {h : H | ¬Disjoint U (aF.push h '' U)}.Finite := by
 have hf : (⋃ w∈(W : Set Y),{h : H | h•w∈W}).Finite := by
   apply W.finite_toSet.biUnion
   intro w _
   exact Set.Finite.preimage (fun h _ k _ he=>IsCancelSMul.right_cancel h k w he)
     W.finite_toSet
 apply hf.subset
 intro h hh
 obtain ⟨p,hp,q,hq,he⟩ := Set.not_disjoint_iff.mp hh
 obtain ⟨w,hw⟩ := Finsupp.support_nonempty_iff.mpr (hU q hq).1
 apply Set.mem_iUnion₂.mpr
 refine ⟨w,(hU q hq).2 hw,?_⟩
 apply (hU p hp).2
 rw [Finsupp.mem_support_iff,← he,aF.Dr,inv_smul_smul]
 exact Finsupp.mem_support_iff.mp hw
variable {X : Type*} [TopologicalSpace X] [MulAction H X]
omit [IsCancelSMul H Y] [TopologicalSpace X] in
lemma Ie (A : Set X) (U : Set (Y →₀ ℝ))
   (hA : ∀ g : H,g≠1 → ¬Disjoint U (aF.push g '' U) →
     Disjoint A (g•A)) :
   ∀ x,Pairwise (fun h k : H=>Disjoint
     (bR A U h x) (bR A U k x)) := by
 intro x h k hne
 by_cases hh : h⁻¹•x∈A
 · by_cases hk : k⁻¹•x∈A
   · simp only [bR,hh,hk,ite_eq_left]
     apply Set.disjoint_left.mpr
     rintro p ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
     have hd : h⁻¹*k≠1 := fun he=>hne (inv_mul_eq_one.mp he)
     have hc : ¬Disjoint U (aF.push (h⁻¹*k) '' U) := by
       apply Set.not_disjoint_iff.mpr
       refine ⟨u,hu,v,hv,?_⟩
       rw [aF.Om,he,aF.oZ]
     have ha := Set.disjoint_left.mp (hA _ hd hc) hh
     apply ha
     refine ⟨k⁻¹•x,hk,?_⟩
     simp [mul_smul]
   · simp [bR,hk]
 · simp [bR,hh]
lemma tw
   [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
   [ContinuousConstSMul H X] [IsCancelSMul H X]
   (W : Finset Y) (U : Set (Y →₀ ℝ))
   (hU : ∀ p∈U,p≠0 ∧ p.support⊆W) :
   ∃ (m : ℕ) (A : Fin m → TopologicalSpace.Clopens X),
     (univ : Set X)⊆⋃ i,(A i : Set X) ∧
     Pairwise (fun i j=>Disjoint (A i : Set X) (A j : Set X)) ∧
     ∀ i x,Pairwise (fun h k : H=>Disjoint
       (bR (A i : Set X) U h x) (bR (A i : Set X) U k x)) := by
 let S := (show ({h : H | ¬Disjoint U (aF.push h '' U)} \ {1}).Finite from
   (Gp W U hU).sdiff).toFinset
 have hS : 1∉S := by simp [S]
 obtain ⟨m,A,hcover,hdisj,hsep⟩ := sK (X := X) S hS
 refine ⟨m,A,hcover,?_,?_⟩
 · exact fun i j hij=>TopologicalSpace.Clopens.coe_disjoint.mpr (hdisj hij)
 · intro i
   apply Ie
   intro g hg hc
   exact hsep i g (by simp [S,hg,hc])
end Sparse
namespace Sparse.aR
section
open Set Finset MeasureTheory
open scoped aE.Sparse Classical ENNReal
section
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [IsCancelSMul H Y]
 [TopologicalSpace X] [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
 [MulAction H X] [ContinuousConstSMul H X] [IsCancelSMul H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
include hn hK in
lemma vE (c : aD Y) {R : ℝ} (hR : 0≤R) :
   ∃ (m : ℕ) (A : Fin m → TopologicalSpace.Clopens X),
     (univ : Set X)⊆⋃ i,(A i : Set X) ∧
     Pairwise (fun i j=>Disjoint (A i : Set X) (A j : Set X)) ∧
     ∀ i x,Pairwise (fun h k : H=>Disjoint
       (bR (A i : Set X) (dS K Γ hΓ (n := n) c (Iic R)) h x)
       (bR (A i : Set X) (dS K Γ hΓ (n := n) c (Iic R)) k x)) := by
 apply tw (g5 Γ c n R)
 rintro v ⟨hv,hball⟩
 let p := cE K ⟨v,hv⟩
 have hp : p.coeff=v := bT K _
 have hpK := cV K ⟨v,hv⟩
 change aV Γ hΓ K n c v≤R at hball
 rw [← hp,d7 Γ hΓ K n _ p hpK] at hball
 rw [← hp]
 exact ⟨Finsupp.support_nonempty_iff.mp p.coeff_support_nonempty,
   vY Γ hΓ hn K hK c p hpK hR hball⟩
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
 [Countable H] [IsCancelSMul H Y]
 [TopologicalSpace X] [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
 [MulAction H X] [ContinuousConstSMul H X] [IsCancelSMul H X]
 [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)]
local instance : MulAction H (aP K n) := e5 K n hact.out
local instance : Countable (aP K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : aP K n) : Finite (MulAction.stabilizer H σ) :=
 d9 K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (aP K n))]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hΓaut : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
variable (hi : ∀ h : H,@Isometry Y Y (bC Γ hΓ).toPseudoEMetricSpace
 (bC Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
include hi hn hK hΓaut in
theorem Bp (μ : Measure X) [IsFiniteMeasure μ]
   (hμ : ∀ h : H,MeasurePreserving (fun x : X=>h•x) μ μ)
   {R : ℝ} (hR : 0<R) (c : aD Y) (hc : c.coeff.support.card≤n+1)
   (r : ℝ) (hr : 0≤r) (hrR : r≤R)
   (D : ℕ) (hD : 2≤D) (hdeg : ∀ v,Fintype.card (Γ.neighborSet v)≤D)
   (hmargin : jh D n R<dY n (R-r)) :
   ∃ C : ℝ,0≤C ∧ ∀ (ε : ℝ),0≤ε →
     ∀ Q : aF.bF (H := H) (X := X)
       (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
       (aW Γ hΓ K n) R n,
     Q.NearMinimal (aW Γ hΓ K n) R
       (fun d P=>(gY Γ μ (f5.jW (H := H) (T := aP K n)) P d).toReal) ε →
     (gR (n := n) Γ hΓ (Q.pair 0) μ univ 0 c r).toReal≤C*ε := by
 obtain ⟨m,A,hcover,hdisj,hactive⟩ := vE (H := H) (X := X) Γ hΓ hn hK c hR.le
 let C := gW n (R-r)/(dY n (R-r)-jh D n R)
 have hC : 0≤C := by
   apply div_nonneg _ (sub_pos.mpr hmargin).le
   apply Finset.sum_nonneg
   intro i _
   exact div_nonneg (pow_nonneg (sub_nonneg.mpr hrR) _) (Nat.cast_nonneg _)
 refine ⟨m*C,mul_nonneg (Nat.cast_nonneg _) hC,?_⟩
 intro ε hε Q hmin
 have hdim x t (ht : t∈((Q.pair 0).T.val x).complex.faces)
     (htp : convexHull ℝ (t : Set (Y →₀ ℝ))⊆(Q.pair 0).P.val x) : t.card≤0+1 := by
   apply (Q.point x).dimension_bound _ (Nat.zero_le n) ht htp
   rintro _ ⟨s,hs,rfl⟩
   obtain ⟨τ,_,hst,hcard,_⟩ := hK s hs
   exact Finset.card_image_le.trans ((Finset.card_le_card hst).trans_eq hcard)
 have hu : (⋃ i,(A i : Set X))=univ := Set.eq_univ_iff_forall.mpr fun x=>hcover (Set.mem_univ x)
 have he : gR (n := n) Γ hΓ (Q.pair 0) μ univ 0 c r=
     ∑ i : Fin m,gR (n := n) Γ hΓ (Q.pair 0) μ (A i : Set X) 0 c r := by
   unfold gR
   rw [← hu,lintegral_iUnion (fun i=>(A i).isClosed.measurableSet) hdisj,tsum_fintype]
 rw [he,ENNReal.toReal_sum (fun i _=>(pW Γ hΓ hn hK (Q.pair 0) μ
   (A i : Set X) 0 hdim c r hr).ne)]
 calc
   _ ≤ ∑ _i : Fin m,C*ε := Finset.sum_le_sum fun i _=>
     Kd Γ hΓ hΓaut hi hn hK μ hμ hR hε Q hmin c hc
       (A i : Set X) (A i).isClopen (hactive i) r hr hrR D hD hdeg hmargin
   _ = (m*C)*ε := by simp [mul_assoc]
end
lemma Dv (D n : ℕ) (hD : 2≤D) (hn : lG D≤n) :
   jh D n (4*(D : ℝ)^2)<
     dY n (4*(D : ℝ)^2-2*(D : ℝ)^2) := by
 have he : 4*(D : ℝ)^2-2*(D : ℝ)^2=2*(D : ℝ)^2 := by ring
 simpa [jh,dY,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,he] using
   J6 D n hD hn
end Sparse.aR
end aE
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace Sparse
open Set Finset MeasureTheory
open scoped aE.Sparse Classical ENNReal
section
variable {Y : Type*} [DecidableEq Y]
lemma vG (s : Finset Y) {p : Y →₀ ℝ}
   (hp : p∈affineSpan ℝ (convexHull ℝ (aO s : Set (Y →₀ ℝ)))) :
   jM p=1 ∧ ∀ y∉s,p y=0 := by
 rw [affineSpan_convexHull] at hp
 refine affineSpan_induction (p := fun p : Y →₀ ℝ=>
   jM p=1 ∧ ∀ y∉s,p y=0) hp ?_ ?_
 · intro q hq
   obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
   refine ⟨by simp,?_⟩
   intro z hz
   simp [show y≠z from fun he=>hz (he ▸ hy)]
 · intro a u v w hu hv hw
   change jM (a•(u-v)+w)=1 ∧ ∀ y∉s,(a•(u-v)+w) y=0
   constructor
   · simp [map_add,map_smul,map_sub,hu.1,hv.1,hw.1]
   · intro y hy
     simp [hu.2 y hy,hv.2 y hy,hw.2 y hy]
lemma vH (s : Finset Y) (p : aD Y)
   (hs : p.coeff.support⊆s) (hp : ∀ y∈s,0<p.coeff y) :
   p.coeff∈bZ s := by
 let C := convexHull ℝ (aO s : Set (Y →₀ ℝ))
 have hC : C=cP s := by
   dsimp [C,aO]
   rw [Finset.coe_image,cw]
 have hpC : p.coeff∈C := hC ▸ ⟨p.nonneg,by simpa using p.total,hs⟩
 let q : affineSpan ℝ C := ⟨p.coeff,(subset_affineSpan ℝ C hpC)⟩
 let U : Set (affineSpan ℝ C) := ⋂ y : s,
   (fun v : affineSpan ℝ C=>v.val y.val) ⁻¹' Ioi 0
 have hU : IsOpen U := isOpen_iInter_of_finite fun y=>isOpen_Ioi.preimage
   ((lQ y.val).continuous.comp continuous_subtype_val)
 have hq : q∈U := Set.mem_iInter.mpr fun y=>hp y.val y.property
 have hUC : U⊆(Subtype.val ⁻¹' C) := by
   intro v hv
   have ha := vG s v.property
   change v.val∈C
   apply (Set.ext_iff.mp hC v.val).mpr
   refine ⟨?_,ha.1,?_⟩
   · intro y
     by_cases hy : y∈s
     · exact (Set.mem_iInter.mp hv ⟨y,hy⟩).le
     · rw [ha.2 y hy]
   · intro y hy
     by_contra h
     exact Finsupp.mem_support_iff.mp hy (ha.2 y h)
 exact ⟨q,mem_interior_iff_mem_nhds.mpr
   (Filter.mem_of_superset (hU.mem_nhds hq) hUC),rfl⟩
lemma rE (p : aD Y) :
   p.coeff∈bZ p.coeff.support :=
 vH _ p subset_rfl fun y hy=>
   lt_of_le_of_ne (p.nonneg y) (Ne.symm (Finsupp.mem_support_iff.mp hy))
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable {ρ : (Y →₀ ℝ) → (Y →₀ ℝ) → ℝ} {R : ℝ}
open aR
variable (Q : aF.bF (H := H) (X := X)
 (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) ρ R n)
variable (hK : ∀ s∈K.faces,s.card≤n+1)
include hK in
lemma Ak (x : X) {v : Y →₀ ℝ}
   (hv : v∈(Q.pair 0).P.val x) : ∃ σ : aP K n,v∈bZ σ.val := by
 have hvK : v∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
   ((Q.pair 0).T.val x).qu ▸ ((Q.pair 0).P.marked x).subset_space hv
 let p := cE K ⟨v,hvK⟩
 have hp : p.coeff=v := bT K _
 have hs := cV K ⟨v,hvK⟩
 have hf : aO p.coeff.support∈
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces := ⟨_,hs,rfl⟩
 have hmem : v∈convexHull ℝ (aO p.coeff.support : Set (Y →₀ ℝ)) := by
   rw [← hp,aO,Finset.coe_image,p.mem_geometric_simplex]
 have hl := (Q.point x).card_lower_of_mem_zero (i := n) le_rfl hv
   (show aO p.coeff.support∈((Q.point x).T n).faces by
     change _∈((Q.pair n).T.val x).complex.faces
     rw [Q.top]; exact hf)
   (show convexHull ℝ (aO p.coeff.support : Set (Y →₀ ℝ))⊆(Q.point x).Z n by
     change _⊆(Q.pair n).P.val x
     rw [Q.zX]
     exact (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space hf) hmem
 have hlow : n+1≤p.coeff.support.card := hl.trans Finset.card_image_le
 have hcard : p.coeff.support.card=n+1 := le_antisymm (hK _ hs) hlow
 exact ⟨⟨p.coeff.support,hs,hcard⟩,hp ▸ rE p⟩
local instance : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
local instance : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
omit [Group H] [MulAction H Y] [TopologicalSpace X] [MulAction H X] in
lemma Nb {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
   (E : Set (Y →₀ ℝ)) (hE : ∀ p∈E,p.support⊆s) :
   Measure.count (bU s hs '' E)=Measure.count E := by
 have he : c7 s hs '' (bU s hs '' E)=E := by
   ext p
   constructor
   · rintro ⟨q,⟨v,hv,rfl⟩,rfl⟩
     rwa [jd s hs (hE v hv)]
   · intro hp
     exact ⟨bU s hs p,⟨p,hp,rfl⟩,jd s hs (hE p hp)⟩
 rw [← Measure.count_injective_image (sO s hs),he]
end Sparse
namespace Sparse.aR
open Set Finset MeasureTheory
open scoped aE.Sparse Classical ENNReal
section
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
 [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable (Γ : SimpleGraph Y) (hΓ : Γ.Connected)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
variable {ρ : (Y →₀ ℝ) → (Y →₀ ℝ) → ℝ} {R : ℝ}
variable (Q : aF.bF (H := H) (X := X)
 (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) ρ R n)
local instance : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
local instance : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
local instance : Countable (aP K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
include hK in
lemma LZ (x : X) (c : aD Y) (b : ℝ) :
   Measure.count ((Q.pair 0).P.val x∩{v | aV Γ hΓ K n c v≤b})≤
     jL (n := n) Γ hΓ (Q.pair 0) 0 c b x := by
 have hd : ∀ s∈K.faces,s.card≤n+1 := by
   intro s hs
   obtain ⟨τ,_,hst,hc,_⟩ := hK s hs
   exact (Finset.card_le_card hst).trans_eq hc
 have hh : (Q.pair 0).P.val x∩{v | aV Γ hΓ K n c v≤b}⊆
     ⋃ σ : aP K n,(Q.pair 0).P.val x∩
       (bZ σ.val∩{v | aV Γ hΓ K n c v≤b}) := by
   rintro v ⟨hv,hb⟩
   obtain ⟨σ,hσ⟩ := Ak Q hd x hv
   exact Set.mem_iUnion.mpr ⟨σ,hv,hσ,hb⟩
 calc
   _ ≤ _ := measure_mono hh
   _ ≤ ∑' σ : aP K n,Measure.count ((Q.pair 0).P.val x∩
       (bZ σ.val∩{v | aV Γ hΓ K n c v≤b})) := measure_iUnion_le _
   _ = _ := by
     unfold jL
     apply tsum_congr
     intro σ
     rw [kA Γ hK,Nb]
     exact fun p hp=>fG _ hp.2.1
end
section
variable {Y : Type*} [DecidableEq Y]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable (Γ : SimpleGraph Y) (hΓ : Γ.Connected) (hn : 0<n)
include hn in
lemma tJ (σ : aP K n) {r : ℝ} (hr : 0<r) :
   ∃ C : Finset (aD Y),
     (∀ c∈C,c.coeff.support⊆σ.val) ∧
     ∀ v∈convexHull ℝ (aO σ.val : Set (Y →₀ ℝ)),
       ∃ c∈C,aV Γ hΓ K n c v≤r := by
 let := bC Γ hΓ
 let := aD.k7 n hn (gG Γ hΓ)
 let S : Set (aD Y) := {p | p.coeff.support⊆σ.val}
 have hSc : IsCompact S := oA σ.val n hn (gG Γ hΓ)
 have hcover : S⊆⋃ p∈S,Metric.ball p r := by
   intro p hp
   exact Set.mem_iUnion₂.mpr ⟨p,hp,Metric.mem_ball_self hr⟩
 obtain ⟨T,hTS,hT,hcoverT⟩ := hSc.elim_finite_subcover_image
   (fun _ _=>Metric.isOpen_ball) hcover
 refine ⟨hT.toFinset,fun c hc=>hTS (hT.mem_toFinset.mp hc),?_⟩
 intro v hv
 have hvK : v∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
   (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space
     ⟨σ.val,σ.property.1,rfl⟩ hv
 let p := cE K ⟨v,hvK⟩
 have hp : p.coeff=v := bT K _
 have hps : p.coeff.support⊆σ.val := by
   have hh := hv
   rw [aO,Finset.coe_image,cw,← hp] at hh
   exact hh.2.2
 obtain ⟨c,hc,hpc⟩ := Set.mem_iUnion₂.mp (hcoverT hps)
 refine ⟨c,hT.mem_toFinset.mpr hc,?_⟩
 rw [← hp,d7 Γ hΓ K n c p (cV K ⟨v,hvK⟩)]
 exact (aD.Kh n p c) ▸ hpc.le
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
 [Countable H] [IsCancelSMul H Y]
 [TopologicalSpace X] [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
 [MulAction H X] [ContinuousConstSMul H X] [IsCancelSMul H X]
 [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)]
local instance : MulAction H (aP K n) := e5 K n hact.out
local instance : Countable (aP K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : aP K n) : Finite (MulAction.stabilizer H σ) :=
 d9 K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (aP K n))]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hΓaut : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
variable (hi : ∀ h : H,@Isometry Y Y (bC Γ hΓ).toPseudoEMetricSpace
 (bC Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
local instance : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
local instance : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
include hi hn hK hΓaut in
lemma C8 (μ : Measure X) [IsFiniteMeasure μ]
   (hμ : ∀ h : H,MeasurePreserving (fun x : X=>h•x) μ μ)
   (D : ℕ) (hD : 2≤D) (hdeg : ∀ v,Fintype.card (Γ.neighborSet v)≤D)
   (hlarge : lG D≤n) (σ : aP K n) :
   ∃ C : ℝ,0≤C ∧ ∀ (ε : ℝ),0≤ε →
     ∀ Q : aF.bF (H := H) (X := X)
       (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
       (aW Γ hΓ K n) (4*(D : ℝ)^2) n,
     Q.NearMinimal (aW Γ hΓ K n) (4*(D : ℝ)^2)
       (fun d P=>(gY Γ μ (f5.jW (H := H) (T := aP K n)) P d).toReal) ε →
     (∫⁻ x,Measure.count ((Q.pair 0).P.val x∩
       convexHull ℝ (aO σ.val : Set (Y →₀ ℝ))) ∂μ).toReal≤C*ε := by
 have hDp : 0<(D : ℝ) := by exact_mod_cast (show 0<D by omega)
 have hRp : 0<4*(D : ℝ)^2 := by positivity
 have hrp : 0<2*(D : ℝ)^2 := by positivity
 have hrR : 2*(D : ℝ)^2≤4*(D : ℝ)^2 := by nlinarith [sq_nonneg (D : ℝ)]
 obtain ⟨T,hT,hcover⟩ := tJ Γ hΓ hn σ hrp
 have hc : ∀ c∈T,c.coeff.support.card≤n+1 := fun c hc=>
   (Finset.card_le_card (hT c hc)).trans_eq σ.property.2
 have hh : ∀ c : T,∃ C : ℝ,0≤C ∧ ∀ (ε : ℝ),0≤ε →
     ∀ Q : aF.bF (H := H) (X := X)
       (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
       (aW Γ hΓ K n) (4*(D : ℝ)^2) n,
     Q.NearMinimal (aW Γ hΓ K n) (4*(D : ℝ)^2)
       (fun d P=>(gY Γ μ (f5.jW (H := H) (T := aP K n)) P d).toReal) ε →
     (gR (n := n) Γ hΓ (Q.pair 0) μ univ 0 c.val (2*(D : ℝ)^2)).toReal≤C*ε :=
   fun c=>Bp Γ hΓ hΓaut hi hn hK μ hμ hRp c.val
     (hc c.val c.property) _ hrp.le hrR D hD hdeg (Dv D n hD hlarge)
 choose C hC hbound using hh
 refine ⟨∑ c : T,C c,Finset.sum_nonneg (fun c _=>hC c),?_⟩
 intro ε hε Q hmin
 have hdim x t (ht : t∈((Q.pair 0).T.val x).complex.faces)
     (htp : convexHull ℝ (t : Set (Y →₀ ℝ))⊆(Q.pair 0).P.val x) : t.card≤0+1 := by
   apply (Q.point x).dimension_bound _ (Nat.zero_le n) ht htp
   rintro _ ⟨s,hs,rfl⟩
   obtain ⟨τ,_,hst,hcard,_⟩ := hK s hs
   exact Finset.card_image_le.trans ((Finset.card_le_card hst).trans_eq hcard)
 have hf c : gR (n := n) Γ hΓ (Q.pair 0) μ univ 0 c (2*(D : ℝ)^2)<⊤ :=
   pW Γ hΓ hn hK (Q.pair 0) μ univ 0 hdim c _ hrp.le
 have hp x : Measure.count ((Q.pair 0).P.val x∩
       convexHull ℝ (aO σ.val : Set (Y →₀ ℝ)))≤
     ∑ c : T,jL (n := n) Γ hΓ (Q.pair 0) 0 c.val (2*(D : ℝ)^2) x := by
   have hsub : (Q.pair 0).P.val x∩
       convexHull ℝ (aO σ.val : Set (Y →₀ ℝ))⊆
       ⋃ c : T,(Q.pair 0).P.val x∩{v | aV Γ hΓ K n c.val v≤2*(D : ℝ)^2} := by
     rintro v ⟨hv,hs⟩
     obtain ⟨c,hc,hcv⟩ := hcover v hs
     exact Set.mem_iUnion.mpr ⟨⟨c,hc⟩,hv,hcv⟩
   exact (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
     (Finset.sum_le_sum fun c _=>LZ Γ hΓ hK Q x c.val _))
 have hint : (∫⁻ x,Measure.count ((Q.pair 0).P.val x∩
       convexHull ℝ (aO σ.val : Set (Y →₀ ℝ))) ∂μ)≤
     ∑ c : T,gR (n := n) Γ hΓ (Q.pair 0) μ univ 0 c.val (2*(D : ℝ)^2) := by
   apply (lintegral_mono hp).trans_eq
   rw [lintegral_finsetSum _ (fun c _=>(oq Γ hΓ hn hK
     (Q.pair 0) 0 c.val _ hrp.le).continuous.measurable)]
   apply Finset.sum_congr rfl
   intro c _
   simp only [gR,Measure.restrict_univ,jL]
 calc
   _ ≤ (∑ c : T,gR (n := n) Γ hΓ (Q.pair 0) μ univ 0 c.val (2*(D : ℝ)^2)).toReal :=
     ENNReal.toReal_mono (by simp [ne_of_lt (hf _)]) hint
   _ = ∑ c : T,(gR (n := n) Γ hΓ (Q.pair 0) μ univ 0 c.val (2*(D : ℝ)^2)).toReal :=
     ENNReal.toReal_sum (fun c _=>(hf c.val).ne)
   _ ≤ ∑ c : T,C c*ε := Finset.sum_le_sum fun c _=>hbound c ε hε Q hmin
   _ = (∑ c : T,C c)*ε := (Finset.sum_mul ..).symm
end Sparse.aR
namespace Sparse
open Set Finset MeasureTheory
open scoped aE.Sparse Classical ENNReal
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable {ρ : (Y →₀ ℝ) → (Y →₀ ℝ) → ℝ} {R : ℝ}
variable (Q : aF.bF (H := H) (X := X)
 (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) ρ R n)
variable (hK : ∀ s∈K.faces,s.card≤n+1)
include hK in
lemma lU (σ : aP K n) (x : X) :
   ((Q.pair 0).P.val x∩convexHull ℝ (aO σ.val : Set (Y →₀ ℝ))).Finite := by
 let L := Cuts.cQ (Cuts.kF ((Q.pair 0).T.val x).complex
   ((Q.pair 0).P.val x)) (convexHull ℝ (aO σ.val : Set (Y →₀ ℝ)))
 have hs : aO σ.val∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces :=
   ⟨σ.val,σ.property.1,rfl⟩
 have hfin : L.faces.Finite := (((Q.pair 0).T.val x).finite _ hs).subset
   (fun t ht=>⟨ht.1.1,ht.2⟩)
 have hf : (⋃ t∈L.faces,(t : Set (Y →₀ ℝ))).Finite :=
   hfin.biUnion (fun t _=>t.finite_toSet)
 apply hf.subset
 intro v hv
 have hvL : v∈L.space := by
   change v∈(Cuts.cQ (Cuts.kF ((Q.pair 0).T.val x).complex
     ((Q.pair 0).P.val x)) (convexHull ℝ (aO σ.val : Set (Y →₀ ℝ)))).space
   rw [(Q.pair 0).P.trace_space _ hs]
   exact hv
 obtain ⟨t,ht,hvt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hvL
 have hc : t.card≤0+1 := (Q.point x).dimension_bound
   (by rintro _ ⟨s,hs,rfl⟩; exact Finset.card_image_le.trans (hK s hs))
   (Nat.zero_le n) ht.1.1 ht.1.2
 obtain ⟨w,rfl⟩ := Finset.card_eq_one.mp (by
   exact Nat.le_antisymm hc (L.nonempty_of_mem_faces ht).card_pos)
 have he : v=w := by simpa using hvt
 exact Set.mem_iUnion₂.mpr ⟨{w},ht,by simp [he]⟩
end Sparse
namespace Sparse.aR
open Set Finset MeasureTheory
open scoped aE.Sparse Classical ENNReal
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
 [Countable H] [IsCancelSMul H Y]
 [TopologicalSpace X] [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
 [MulAction H X] [ContinuousConstSMul H X] [IsCancelSMul H X]
 [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)]
local instance : MulAction H (aP K n) := e5 K n hact.out
local instance : Countable (aP K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : aP K n) : Finite (MulAction.stabilizer H σ) :=
 d9 K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (aP K n))]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hΓaut : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
variable (hi : ∀ h : H,@Isometry Y Y (bC Γ hΓ).toPseudoEMetricSpace
 (bC Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
local instance : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
local instance : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
include hi hn hK hΓaut in
theorem Cz (μ : Measure X) [IsFiniteMeasure μ]
   (hμ : ∀ h : H,MeasurePreserving (fun x : X=>h•x) μ μ)
   (D : ℕ) (hD : 2≤D) (hdeg : ∀ v,Fintype.card (Γ.neighborSet v)≤D)
   (hlarge : lG D≤n)
   (F : Finset (Finset Y)) (hF : ∀ s∈F,s∈K.faces)
   (hrep : ∀ s∈K.faces,∃ h : H,∃ τ∈F,s=τ.map (MulAction.toPerm h).toEmbedding) :
   ∃ C : aP K n → ℝ,(∀ σ,0≤C σ) ∧ ∀ ε : ℝ,0<ε →
     ∃ Q : aF.bF (H := H) (X := X)
       (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
       (aW Γ hΓ K n) (4*(D : ℝ)^2) n,
     ∀ σ : aP K n,
       (∫ x,(Measure.count ((Q.pair 0).P.val x∩
         convexHull ℝ (aO σ.val : Set (Y →₀ ℝ)))).toReal ∂μ)≤C σ*ε := by
 have hall := C8 Γ hΓ hΓaut hi hn hK μ hμ D hD hdeg hlarge
 choose C hC hbound using hall
 refine ⟨C,hC,?_⟩
 intro ε hε
 let := bC Γ hΓ
 have hDp : 0<(D : ℝ) := by exact_mod_cast (show 0<D by omega)
 have hRp : 0<4*(D : ℝ)^2 := by positivity
 obtain ⟨Q,hQ⟩ := w7 Γ hΓ rfl hn K hK hact.out hi
   F hF hrep μ (f5.jW (H := H) (T := aP K n)) hRp hε
 refine ⟨Q,?_⟩
 intro σ
 have hmeas : Measurable (fun x=>Measure.count ((Q.pair 0).P.val x∩
     convexHull ℝ (aO σ.val : Set (Y →₀ ℝ)))) :=
   (((Q.pair 0).P.localConstancy_inter (aO σ.val) ⟨_,σ.property.1,rfl⟩
     _ subset_rfl).comp (fun A=>Measure.count A)).continuous.measurable
 have hd : ∀ s∈K.faces,s.card≤n+1 := by
   intro s hs
   obtain ⟨τ,_,hst,hc,_⟩ := hK s hs
   exact (Finset.card_le_card hst).trans_eq hc
 have hfinite' x : Measure.count ((Q.pair 0).P.val x∩
     convexHull ℝ (aO σ.val : Set (Y →₀ ℝ)))<⊤ :=
   Measure.count_apply_lt_top.mpr (lU Q hd σ x)
 rw [integral_toReal hmeas.aemeasurable (Filter.Eventually.of_forall hfinite')]
 exact hbound σ ε hε.le Q hQ
end Sparse.aR
end aE
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace Sparse.Cuts
open Set Finset
open scoped Classical
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Geometry.SimplicialComplex ℝ V} {n : ℕ}
namespace f7
variable (Q : f7 K n)
def below (i : ℕ) : Set V := if i=0 then ∅ else Q.Z (i-1)
def stratum (i : ℕ) : Set V := Q.Z i \ Q.below i
def f9 (F : Q.FinalFace) : Set V :=
 connectedComponentIn (Q.stratum (Q.faceLevel F)) (dN F.val)
end f7
end Sparse.Cuts
namespace Sparse
open Set Finset
open scoped aE.Sparse Classical
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable {ρ : (Y →₀ ℝ) → (Y →₀ ℝ) → ℝ} {R : ℝ}
variable (Q : aF.bF (H := H) (X := X)
 (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) ρ R n)
variable (hK : ∀ s∈K.faces,s.card≤n+1)
include hK in
lemma tL (x : X) {v : Y →₀ ℝ}
   (hv : v∈(Q.pair 0).P.val x) : v.support∈K.faces ∧ v.support.card=n+1 := by
 have hvK : v∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
   ((Q.pair 0).T.val x).qu ▸ ((Q.pair 0).P.marked x).subset_space hv
 let p := aR.cE K ⟨v,hvK⟩
 have hp : p.coeff=v := aR.bT K _
 have hs : v.support∈K.faces := hp ▸ aR.cV K ⟨v,hvK⟩
 have hf : aO v.support∈
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces := ⟨_,hs,rfl⟩
 have hmem : v∈convexHull ℝ (aO v.support : Set (Y →₀ ℝ)) := by
   rw [← hp,aO,Finset.coe_image,p.mem_geometric_simplex]
 have hl := (Q.point x).card_lower_of_mem_zero (i := n) le_rfl hv
   (show aO v.support∈((Q.point x).T n).faces by
     change _∈((Q.pair n).T.val x).complex.faces
     rw [Q.top]; exact hf)
   (show convexHull ℝ (aO v.support : Set (Y →₀ ℝ))⊆(Q.point x).Z n by
     change _⊆(Q.pair n).P.val x
     rw [Q.zX]
     exact (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space hf) hmem
 exact ⟨hs,le_antisymm (hK _ hs) (hl.trans Finset.card_image_le)⟩
include hK in
lemma Oy (x : X) : IsDiscrete ((Q.pair 0).P.val x) := by
 apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
 intro p hp
 let σ : aP K n := ⟨p.support,tL Q hK x hp⟩
 let U : Set (Y →₀ ℝ) := ⋂ y : p.support,{q | q y.val≠0}
 have hU : IsOpen U := isOpen_iInter_of_finite fun y=>isOpen_ne.preimage
   (lQ y.val).continuous
 have hpU : p∈U := Set.mem_iInter.mpr fun y=>Finsupp.mem_support_iff.mp y.property
 let A := (Q.pair 0).P.val x∩convexHull ℝ (aO σ.val : Set (Y →₀ ℝ))
 have hA : A.Finite := lU Q hK σ x
 have hsub : U∩(Q.pair 0).P.val x⊆A := by
   rintro q ⟨hqU,hq⟩
   have hs : p.support⊆q.support := fun y hy=>Finsupp.mem_support_iff.mpr
     (Set.mem_iInter.mp hqU ⟨y,hy⟩)
   have he : p.support=q.support := Finset.eq_of_subset_of_card_le hs (by
     rw [(tL Q hK x hp).2,(tL Q hK x hq).2])
   have hqK : q∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
     ((Q.pair 0).T.val x).qu ▸ ((Q.pair 0).P.marked x).subset_space hq
   let r := aR.cE K ⟨q,hqK⟩
   refine ⟨hq,?_⟩
   change q∈convexHull ℝ (aO p.support : Set (Y →₀ ℝ))
   rw [show q=r.coeff from (aR.bT K ⟨q,hqK⟩).symm,
     aO,Finset.coe_image,r.mem_geometric_simplex]
   rw [aR.bT K ⟨q,hqK⟩]
   exact he.symm.subset
 refine ⟨U\(A\{p}),hU.sdiff (hA.sdiff.isClosed),?_⟩
 ext q
 constructor
 · rintro ⟨⟨hqu,hqa⟩,hq⟩
   by_contra hne
   exact hqa ⟨hsub ⟨hqu,hq⟩,hne⟩
 · intro hq
   have he : q=p := hq
   subst q
   exact ⟨⟨hpU,fun h=>h.2 rfl⟩,hp⟩
include hK in
lemma AS (x : X) (p : Y →₀ ℝ) :
   (connectedComponentIn ((Q.pair 0).P.val x) p).Subsingleton :=
 (isPreconnected_connectedComponentIn).isDiscrete_iff_subsingleton.mp
   ((Oy Q hK x).mono (connectedComponentIn_subset _ _))
end Sparse
namespace Sparse.aR
open Set Finset
open Cuts.f7
open scoped aE.Sparse Classical
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ} {R : ℝ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (Q : aF.bF (H := H) (X := X)
 (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) (aW Γ hΓ K n) R n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
omit [DecidableEq Y] [Γ.LocallyFinite] in
include hK in
lemma Ln : ∀ s∈K.faces,s.card≤n+1 := by
 intro s hs
 obtain ⟨σ,_,hst,hc,_⟩ := hK s hs
 exact (Finset.card_le_card hst).trans_eq hc
omit [Γ.LocallyFinite] in
lemma jO (x : X) (F : (Q.point x).FinalFace)
   {p : Y →₀ ℝ} (hp : p∈(Q.point x).f9 F) :
   p∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := by
 have hh := ((Q.point x).faceComponent_subset F hp).1
 have htop := (Q.point x).subset ((Q.point x).faceLevel_le F) le_rfl hh
 exact (Q.zX x) ▸ htop
omit [Γ.LocallyFinite] in
include hK in
lemma Gk (hR : 0≤R) (x : X) (F : (Q.point x).FinalFace)
   {p q : Y →₀ ℝ} (hp : p∈(Q.point x).f9 F)
   (hq : q∈(Q.point x).f9 F) :
   aW Γ hΓ K n p q≤2*R := by
 by_cases hz : (Q.point x).faceLevel F=0
 · have he : (Q.point x).f9 F=
       connectedComponentIn ((Q.pair 0).P.val x) (Cuts.dN F.val) := by
     simp only [f9,hz,stratum,below,ite_true,Set.sdiff_empty]
     rfl
   have heq : p=q := (AS Q (Ln Γ hK) x _) (he ▸ hp) (he ▸ hq)
   subst q
   have hr : aW Γ hΓ K n p p=0 := by
     simp [aW,aD.rho,aD.yQ]
   rw [hr]
   positivity
 · have hi : (Q.point x).faceLevel F-1<n := by
     have := (Q.point x).faceLevel_le F
     omega
   apply Q.diameter _ hi x ((Q.point x).f9 F)
     (isPreconnected_connectedComponentIn) ?_ p hp q hq
   have he : (Q.point x).stratum ((Q.point x).faceLevel F)=
       (Q.pair ((Q.point x).faceLevel F-1+1)).P.val x\
         (Q.pair ((Q.point x).faceLevel F-1)).P.val x := by
     have hi' : (Q.point x).faceLevel F-1+1=(Q.point x).faceLevel F := by omega
     rw [hi']
     simp only [stratum,below,ite_eq_right hz]
     rfl
   exact he ▸ (Q.point x).faceComponent_subset F
def kC (n : ℕ) (R : ℝ) (s : Finset Y) : Finset Y :=
 s.biUnion (neighborhood Γ (⌊(2*R)*Real.sqrt (n : ℝ)⌋₊+n))
include hK in
lemma qv (hn : 0<n) (hR : 0≤R) (x : X)
   (F : (Q.point x).FinalFace) (s : Finset Y)
   (hFs : Cuts.dN F.val∈convexHull ℝ (aO s : Set (Y →₀ ℝ)))
   {v : Y →₀ ℝ} (hv : v∈(Q.point x).f9 F) :
   v.support⊆kC Γ n R s := by
 let p := cE K ⟨Cuts.dN F.val,
   jO Γ hΓ Q x F ((Q.point x).mean_mem_component F)⟩
 let q := cE K ⟨v,jO Γ hΓ Q x F hv⟩
 have hp : p.coeff=Cuts.dN F.val := bT K _
 have hq : q.coeff=v := bT K _
 obtain ⟨τ,hτ,hqτ,hcard,hconn⟩ := hK q.coeff.support (cV K _)
 have hdist : @aD.rho Y (bC Γ hΓ).toPseudoMetricSpace n p q≤2*R := by
   rw [← Ds Γ hΓ K n p q (cV K _) (cV K _),hp,hq]
   exact Gk Γ hΓ Q hK hR x F ((Q.point x).mean_mem_component F) hv
 have hmem := kL Γ hΓ hn p q τ hcard hconn hqτ (2*R)
   (by positivity) hdist
 have hps : p.coeff.support⊆s := by
   rw [← hp,aO,Finset.coe_image,p.mem_geometric_simplex] at hFs
   exact hFs
 rw [← hq]
 exact hqτ.trans (hmem.trans (Finset.biUnion_subset_biUnion_of_subset_left _ hps))
end Sparse.aR
namespace Sparse
open Set Finset
open scoped aE.Sparse Classical
variable {Y : Type*}
def lC (U : Set (Y →₀ ℝ)) : Set Y :=
 {y | ∃p∈U,y∈p.support}
variable {H X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ} {R : ℝ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (Q : aF.bF (H := H) (X := X)
 (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
 (aR.aW Γ hΓ K n) R n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
include hK in
lemma qZ (hn : 0<n) (hR : 0≤R) (x : X)
   (F : (Q.point x).FinalFace) (s : Finset Y)
   (hFs : Cuts.dN F.val∈convexHull ℝ (aO s : Set (Y →₀ ℝ))) :
   lC ((Q.point x).f9 F)⊆
     (aR.kC Γ n R s : Set Y) := by
 rintro y ⟨p,hp,hy⟩
 exact aR.qv Γ hΓ Q hK hn hR x F s hFs hp hy
include hK in
lemma EK (hn : 0<n) (hR : 0≤R) (x : X)
   (F : (Q.point x).FinalFace) :
   (lC ((Q.point x).f9 F)).Finite := by
 have hmK := aR.jO Γ hΓ Q x F ((Q.point x).mean_mem_component F)
 let p := aR.cE K ⟨Cuts.dN F.val,hmK⟩
 have hp : p.coeff=Cuts.dN F.val := aR.bT K _
 have hms : Cuts.dN F.val∈convexHull ℝ
     (aO p.coeff.support : Set (Y →₀ ℝ)) := by
   rw [← hp,aO,Finset.coe_image,p.mem_geometric_simplex]
 exact (Finset.finite_toSet (aR.kC Γ n R p.coeff.support)).subset
   (qZ Γ hΓ Q hK hn hR x F p.coeff.support hms)
omit [Γ.LocallyFinite] in
lemma Dl (x : X) (F : (Q.point x).FinalFace) :
   (lC ((Q.point x).f9 F)).Nonempty := by
 let p := aR.cE K ⟨Cuts.dN F.val,
   aR.jO Γ hΓ Q x F ((Q.point x).mean_mem_component F)⟩
 have hp := p.coeff_support_nonempty
 obtain ⟨y,hy⟩ := hp
 refine ⟨y,Cuts.dN F.val,(Q.point x).mean_mem_component F,?_⟩
 have he : p.coeff=Cuts.dN F.val := aR.bT K _
 exact he ▸ hy
end Sparse
end aE
end
end OAI
end
section
namespace OAI
noncomputable section
namespace aE
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace Sparse
open Set Finset
open scoped aE.Sparse Classical
variable {Y X : Type*} [DecidableEq Y] [TopologicalSpace X]
variable {K : PreAbstractSimplicialComplex Y}
variable {T : Cuts.dV X (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)}
variable (P : Cuts.i7 T)
lemma zO (W : Finset Y) :
   IsLocallyConstant (fun x=>P.val x ∩ cP W) := by
 apply (IsLocallyConstant.iff_eventually_eq _).mpr
 intro x
 let A := W.powerset.filter (fun s=>s∈K.faces)
 have hA : ∀ s∈A, ∀ᶠ y in nhds x,
     P.val y ∩ cP s=P.val x ∩ cP s := by
   intro s hs
   have hsK := (Finset.mem_filter.mp hs).2
   have hh := (P.localConstancy_inter (aO s) ⟨s,hsK,rfl⟩
     (convexHull ℝ (aO s : Set (Y →₀ ℝ))) subset_rfl).eventually_eq x
   simpa only [aO,Finset.coe_image,cw] using hh
 filter_upwards [(Filter.eventually_all_finite (Finset.finite_toSet A)).mpr hA] with y hy
 have he (z z' : X) (hz : ∀ s∈A,P.val z ∩ cP s=P.val z' ∩ cP s) :
     P.val z∩cP W⊆P.val z'∩cP W := by
   rintro p ⟨hp,hpW⟩
   have hpK : p∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
     (T.val z).qu ▸ (P.marked z).subset_space hp
   let q := aR.cE K ⟨p,hpK⟩
   have hq : q.coeff=p := aR.bT K _
   have hsK : p.support∈K.faces := hq ▸ aR.cV K ⟨p,hpK⟩
   have hs : p.support∈A := Finset.mem_filter.mpr
     ⟨Finset.mem_powerset.mpr hpW.2.2,hsK⟩
   have hpp : p∈cP p.support := ⟨hpW.1,hpW.2.1,subset_rfl⟩
   exact ⟨((hz _ hs) ▸ (show p∈P.val z∩cP p.support from ⟨hp,hpp⟩)).1,hpW⟩
 exact Set.Subset.antisymm (he y x hy) (he x y (fun s hs=>(hy s hs).symm))
end Sparse
namespace Sparse.Cuts.f7
open Set Finset
open scoped Classical
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Geometry.SimplicialComplex ℝ V} {n : ℕ}
variable (Q Q' : f7 K n)
end Sparse.Cuts.f7
namespace Sparse.aR
open Set Finset
open scoped aE.Sparse Classical
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ} {R : ℝ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (Q : aF.bF (H := H) (X := X)
 (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) (aW Γ hΓ K n) R n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
include hK in
lemma qN (hn : 0<n) (hR : 0≤R) (x : X)
   (F : (Q.point x).FinalFace) (s : Finset Y)
   (hFs : Cuts.dN F.val∈convexHull ℝ (aO s : Set (Y →₀ ℝ))) :
   (Q.point x).f9 F⊆cP (kC Γ n R s) := by
 intro v hv
 let p := cE K ⟨v,jO Γ hΓ Q x F hv⟩
 have hp : p.coeff=v := bT K _
 have hh : v∈cP v.support := by
   rw [←hp]
   exact ⟨p.nonneg,by simpa only [vF] using p.total,subset_rfl⟩
 exact ⟨hh.1,hh.2.1,qv Γ hΓ Q hK hn hR x F s hFs hv⟩
include hK in
lemma E9 (hn : 0<n) (hR : 0≤R) (s : Finset Y) (hs : s∈K.faces)
   (x : X) : ∀ᶠ y in nhds x,
   (Cuts.cQ ((Q.pair 0).T.val y).complex
     (convexHull ℝ (aO s : Set (Y →₀ ℝ)))).faces=
   (Cuts.cQ ((Q.pair 0).T.val x).complex
     (convexHull ℝ (aO s : Set (Y →₀ ℝ)))).faces ∧
   ∀ (F : Finset (Y →₀ ℝ))
     (hFx : F∈((Q.pair 0).T.val x).complex.faces)
     (hFy : F∈((Q.pair 0).T.val y).complex.faces),
     convexHull ℝ (F : Set (Y →₀ ℝ))⊆
       convexHull ℝ (aO s : Set (Y →₀ ℝ)) →
     (Q.point y).f9 ⟨F,hFy⟩=(Q.point x).f9 ⟨F,hFx⟩ := by
 let W := cP (kC Γ n R s)
 have hZ : ∀ i∈Finset.range (n+1), ∀ᶠ y in nhds x,
     (Q.point y).Z i∩W=(Q.point x).Z i∩W := by
   intro i _
   exact (zO (Q.pair i).P (kC Γ n R s)).eventually_eq x
 filter_upwards [((Q.pair 0).T.qM (aO s) ⟨s,hs,rfl⟩).eventually_eq x,
   (Filter.eventually_all_finite (Finset.finite_toSet (Finset.range (n+1)))).mpr hZ] with y hT hy
 refine ⟨hT,?_⟩
 intro F hFx hFy hFs
 have hm := hFs (Cuts.kq
   (((Q.pair 0).T.val x).complex.nonempty_of_mem_faces hFx))
 apply (Q.point y).faceComponent_eq_of_window (Q.point x) F hFy hFx W
   (qN Γ hΓ Q hK hn hR y ⟨F,hFy⟩ s hm)
   (qN Γ hΓ Q hK hn hR x ⟨F,hFx⟩ s hm)
 intro i hi
 exact hy i (Finset.mem_range.mpr (by omega))
end Sparse.aR
namespace Sparse.aF
open Set Finset
open scoped aE.Sparse Classical
variable {H Y : Type*} [Group H] [MulAction H Y]
variable {X : Type*} [TopologicalSpace X] [MulAction H X]
variable {K : Geometry.SimplicialComplex ℝ (Y →₀ ℝ)}
variable {ρ : (Y →₀ ℝ) → (Y →₀ ℝ) → ℝ} {R : ℝ} {n : ℕ}
variable (Q : bF (H := H) (X := X) K ρ R n)
namespace bF
end bF
end Sparse.aF
end aE
end
end OAI
end
section
namespace OAI
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace aE.jA
open Set Finset MeasureTheory
open scoped Classical
noncomputable section
section AlgebraicNorm
variable (V : Type*) [AddCommGroup V] [Module ℝ V]
private abbrev Qz := Module.Free.ChooseBasisIndex ℝ V
private def embedding : V →ₗ[ℝ] lp (fun _ : Qz V=>ℝ) 2 :=
 (Finsupp.linearCombination ℝ (fun i=>lp.single 2 i 1)).comp
   (Module.Free.chooseBasis ℝ V).repr.toLinearMap
private lemma embedding_apply (v : V) (i : Qz V) :
   embedding V v i=(Module.Free.chooseBasis ℝ V).repr v i := by
 simp only [embedding,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
   Finsupp.linearCombination_apply,Finsupp.sum,lp.coeFn_sum,lp.coeFn_smul,
   Finset.sum_apply,Pi.smul_apply,lp.single_apply]
 simp [Pi.single_apply,eq_comm]
private lemma embedding_injective : Function.Injective (embedding V) := by
 intro v w h
 apply (Module.Free.chooseBasis ℝ V).repr.injective
 ext i
 simpa only [embedding_apply] using congrArg (fun f : lp (fun _ : Qz V=>ℝ) 2=>f i) h
private abbrev kH : NormedAddCommGroup V :=
 NormedAddCommGroup.induced _ _ (embedding V) (embedding_injective V)
private abbrev lV : letI := kH V; NormedSpace ℝ V :=
 NormedSpace.induced ℝ _ _ (embedding V)
end AlgebraicNorm
variable {X V W : Type*} [MeasurableSpace X]
 [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable (μ : Measure X)
def average (f : SimpleFunc X V) : V :=
 ∑v∈f.range, μ.real (f⁻¹' {v}) • v
lemma QO [IsFiniteMeasure μ] (f g : SimpleFunc X V) :
   average μ (f+g)=average μ f+average μ g := by
 let :=  kH V
 let :=  lV V
 simpa only [average,SimpleFunc.integral_eq] using
   SimpleFunc.integral_add (f.integrable_of_isFiniteMeasure) (g.integrable_of_isFiniteMeasure)
lemma NV [IsFiniteMeasure μ] (L : V →ₗ[ℝ] W) (f : SimpleFunc X V) :
   average μ (f.map L)=L (average μ f) := by
 let :=  kH V
 let :=  lV V
 let :=  kH W
 let :=  lV W
 rw [average,← SimpleFunc.integral_eq,
   SimpleFunc.map_integral f L f.integrable_of_isFiniteMeasure L.map_zero]
 simp only [average,map_sum,map_smul]
lemma average_const [IsProbabilityMeasure μ] (v : V) :
   average μ (SimpleFunc.const X v)=v := by
 let :=  kH V
 let :=  lV V
 rw [average,← SimpleFunc.integral_eq,SimpleFunc.integral_const]
 simp
lemma OE {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
   (h : Z → X) (hh : MeasurePreserving h ν μ) (hs : Function.Surjective h)
   (f : SimpleFunc X V) :
   average ν (f.comp h hh.measurable)=average μ f := by
 have he : (f.comp h hh.measurable).range=f.range := by
   ext v
   simp only [SimpleFunc.mem_range,Set.mem_range]
   constructor
   · rintro ⟨z,rfl⟩
     exact ⟨h z,rfl⟩
   · rintro ⟨x,rfl⟩
     obtain ⟨z,rfl⟩ := hs x
     exact ⟨z,rfl⟩
 unfold average
 rw [he]
 apply Finset.sum_congr rfl
 intro v _
 congr 1
 exact hh.measureReal_preimage (f.measurableSet_fiber v).nullMeasurableSet
section LocallyConstant
variable [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
variable {A : Type*}
def gC (f : X → A) (hf : IsLocallyConstant f) : SimpleFunc X A where
 toFun := f
 measurableSet_fiber' v := (hf.isClopen_fiber v).isOpen.measurableSet
 finite_range' := hf.range_finite
@[simp] lemma QC (f : X → A) (hf : IsLocallyConstant f) (x : X) :
   gC f hf x=f x := rfl
end LocallyConstant
variable [IsFiniteMeasure μ]
lemma A9 (f : SimpleFunc X ℂ) :
   average μ f=∫x,f x∂μ := by
 rw [average,← SimpleFunc.integral_eq]
 exact f.integral_eq_integral f.integrable_of_isFiniteMeasure
lemma xB (f : SimpleFunc X ℂ) :
   ‖average μ f‖≤∫x,‖f x‖∂μ := by
 rw [A9]
 exact norm_integral_le_integral_norm _
end
end aE.jA
end OAI
end
section
namespace OAI
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
noncomputable section
namespace aE.Sparse
section
open Set Finset
open scoped Classical Pointwise
variable {H Y : Type*} [Group H] [MulAction H Y]
end
section
open Set Finset
open scoped aE.Sparse Classical
variable {Y : Type*}
def g6 (s : Finset Y) : Y →₀ ℂ :=
 ∑y∈s,Finsupp.single y (s.card : ℂ)⁻¹
lemma Ni (s : Finset Y) (hs : s.Nonempty) :
   (g6 s).sum (fun _ c=>c)=1 := by
 have hh : (Finsupp.linearCombination ℂ (fun _ : Y=>(1:ℂ))) (g6 s)=1 := by
   simp [g6,Nat.ne_of_gt hs.card_pos]
 simpa only [Finsupp.linearCombination_apply,smul_eq_mul,mul_one] using hh
lemma Nc (s : Finset Y) {Z : Type*} (e : Y ≃ Z) :
   g6 (s.map e.toEmbedding)=Finsupp.domLCongr (R := ℂ) e (g6 s) := by
 simp only [g6,Finset.sum_map,Finset.card_map,map_sum]
 apply Finset.sum_congr rfl
 intro y _
 exact (Finsupp.domLCongr_single (R := ℂ) e y _).symm
lemma KX {H : Type*} [Group H] [MulAction H Y]
   (h : H) (U : Set (Y →₀ ℝ)) :
   lC (aF.push h '' U)= (fun y=>h • y) '' lC U := by
 ext y
 constructor
 · rintro ⟨p,⟨q,hq,rfl⟩,hy⟩
   refine ⟨h⁻¹ • y,⟨q,hq,?_⟩,smul_inv_smul h y⟩
   simpa only [Finsupp.mem_support_iff,aF.Dr] using hy
 · rintro ⟨z,⟨p,hp,hz⟩,rfl⟩
   refine ⟨aF.push h p,⟨p,hp,rfl⟩,?_⟩
   simpa only [Finsupp.mem_support_iff,aF.Dr,inv_smul_smul] using hz
variable {H X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ} {R : ℝ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (Q : aF.bF (H := H) (X := X)
 (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
 (aR.aW Γ hΓ K n) R n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
variable (hn : 0<n) (hR : 0≤R)
def kQ (x : X) (F : (Q.point x).FinalFace) : Finset Y :=
 (EK Γ hΓ Q hK hn hR x F).toFinset
@[simp] lemma lJ (x : X) (F : (Q.point x).FinalFace) (y : Y) :
   y∈kQ Γ hΓ Q hK hn hR x F ↔
     y∈lC ((Q.point x).f9 F) := Set.Finite.mem_toFinset _
lemma pD (x : X) (F : (Q.point x).FinalFace) :
   (kQ Γ hΓ Q hK hn hR x F).Nonempty := by
 obtain ⟨y,hy⟩ := Dl Γ hΓ Q x F
 exact ⟨y,(lJ Γ hΓ Q hK hn hR x F y).mpr hy⟩
lemma JI (h : H) (x : X) (F : (Q.point x).FinalFace) :
   kQ Γ hΓ Q hK hn hR (h • x) (Q.translateFace h x F)=
     (kQ Γ hΓ Q hK hn hR x F).map (MulAction.toPerm h).toEmbedding := by
 ext y
 simp only [lJ,Finset.mem_map,Equiv.coe_toEmbedding,MulAction.toPerm_apply]
 rw [Q.translateFace_component,KX]
 rfl
def jF (x : X) (F : (Q.point x).FinalFace) : Y →₀ ℂ :=
 g6 (kQ Γ hΓ Q hK hn hR x F)
lemma Lz (x : X) (F : (Q.point x).FinalFace) :
   (jF Γ hΓ Q hK hn hR x F).sum (fun _ c=>c)=1 :=
 Ni _ (pD Γ hΓ Q hK hn hR x F)
lemma La (h : H) (x : X) (F : (Q.point x).FinalFace) :
   jF Γ hΓ Q hK hn hR (h • x) (Q.translateFace h x F)=
     Finsupp.domLCongr (R := ℂ) (MulAction.toPerm h) (jF Γ hΓ Q hK hn hR x F) := by
 unfold jF
 rw [JI,Nc]
lemma nJ (x y : X)
   (F : (Q.point x).FinalFace) (G : (Q.point y).FinalFace)
   (h : (Q.point x).f9 F=(Q.point y).f9 G) :
   jF Γ hΓ Q hK hn hR x F=jF Γ hΓ Q hK hn hR y G := by
 unfold jF
 congr 1
 ext z
 simp only [lJ,h]
end
open Set Finset
open scoped aE.Sparse Classical
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ} {R : ℝ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (Q : aF.bF (H := H) (X := X)
 (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
 (aR.aW Γ hΓ K n) R n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
variable (hn : 0<n) (hR : 0≤R) (y₀ : Y)
def g4 (x : X) (F : Finset (Y →₀ ℝ)) : Y →₀ ℂ :=
 if hF : F∈((Q.pair 0).T.val x).complex.faces then
   jF Γ hΓ Q hK hn hR x ⟨F,hF⟩
 else Finsupp.single y₀ 1
lemma O7 (x : X) (F : Finset (Y →₀ ℝ)) :
   (g4 Γ hΓ Q hK hn hR y₀ x F).sum (fun _ c=>c)=1 := by
 unfold g4
 split_ifs
 · exact Lz Γ hΓ Q hK hn hR x _
 · simp
lemma nV (x : X) (F : (Q.point x).FinalFace) :
   g4 Γ hΓ Q hK hn hR y₀ x F.val=jF Γ hΓ Q hK hn hR x F := by
 unfold g4
 have hf : F.val∈((Q.pair 0).T.val x).complex.faces := F.property
 rw [dite_eq_left hf]
 rfl
lemma O8 (h : H) (x : X) (F : (Q.point x).FinalFace) :
   g4 Γ hΓ Q hK hn hR y₀ (h • x) (F.val.map (aF.push h).toEmbedding)=
     Finsupp.domLCongr (R := ℂ) (MulAction.toPerm h)
       (g4 Γ hΓ Q hK hn hR y₀ x F.val) := by
 change g4 Γ hΓ Q hK hn hR y₀ (h • x) (Q.translateFace h x F).val=_
 rw [nV,nV,La]
lemma wX (x : X) (F G : (Q.point x).FinalFace)
   (hFG : F.val⊆G.val) (hlevel : (Q.point x).faceLevel F=(Q.point x).faceLevel G) :
   g4 Γ hΓ Q hK hn hR y₀ x F.val=g4 Γ hΓ Q hK hn hR y₀ x G.val := by
 rw [nV,nV]
 exact nJ Γ hΓ Q hK hn hR x x F G
   ((Q.point x).faceComponent_eq_of_level_eq F G hFG hlevel)
lemma Ob (s : Finset Y) (hs : s∈K.faces) (x : X) : ∀ᶠ y in nhds x,
   (Cuts.cQ ((Q.pair 0).T.val y).complex
     (convexHull ℝ (aO s : Set (Y →₀ ℝ)))).faces=
   (Cuts.cQ ((Q.pair 0).T.val x).complex
     (convexHull ℝ (aO s : Set (Y →₀ ℝ)))).faces ∧
   ∀ F∈(Cuts.cQ ((Q.pair 0).T.val x).complex
     (convexHull ℝ (aO s : Set (Y →₀ ℝ)))).faces,
     g4 Γ hΓ Q hK hn hR y₀ y F=g4 Γ hΓ Q hK hn hR y₀ x F := by
 filter_upwards [aR.E9 Γ hΓ Q hK hn hR s hs x] with y hy
 refine ⟨hy.1,?_⟩
 intro F hF
 have hF' : F∈(Cuts.cQ ((Q.pair 0).T.val y).complex
     (convexHull ℝ (aO s : Set (Y →₀ ℝ)))).faces := hy.1.symm ▸ hF
 change F∈((Q.pair 0).T.val x).complex.faces ∧ _ at hF
 change F∈((Q.pair 0).T.val y).complex.faces ∧ _ at hF'
 rw [g4,g4,dite_eq_left hF.1,dite_eq_left hF'.1]
 exact nJ Γ hΓ Q hK hn hR y x ⟨F,hF'.1⟩ ⟨F,hF.1⟩
   (hy.2 F hF.1 hF'.1 (convexHull_min hF.2 (convex_convexHull ℝ _)))
end aE.Sparse
namespace aE.iQ
section
open Set Finset
open scoped aE.Sparse Classical
open Sparse Oriented ChainHomotopy Fundamental dW
variable {Y : Type*} [LinearOrder Y] [LinearOrder (Y →₀ ℝ)]
variable {K : PreAbstractSimplicialComplex Y}
variable (T : Cuts.Subdivision (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
def chart {k : ℕ} (v : Fin k → Y) : (Y →₀ ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
 LinearMap.pi (fun i=>Finsupp.lapply (v i))
omit [LinearOrder Y] [LinearOrder (Y →₀ ℝ)] in
@[simp] lemma QJ {k : ℕ} (v : Fin k → Y) (p : Y →₀ ℝ) (i : Fin k) :
   chart v p i=p (v i) := rfl
omit [LinearOrder (Y →₀ ℝ)] in
lemma DM {k : ℕ} (v : Fin k → Y) (hv : Function.Injective v) (j : Fin k) :
   chart v (Finsupp.single (v j) 1)=Pi.single j 1 := by
 ext i
 simp [QJ,Finsupp.single_apply,Pi.single_apply,hv.eq_iff,eq_comm]
def dD (s : Finset Y) :=
 Cuts.cQ T.complex (convexHull ℝ (aO s : Set (Y →₀ ℝ)))
omit [LinearOrder (Y →₀ ℝ)] in
lemma f6 (s : Finset Y) (hs : s∈K.faces) :
   (dD T s).faces.Finite := T.finite (aO s) ⟨s,hs,rfl⟩
omit [LinearOrder (Y →₀ ℝ)] in
lemma m8 (s : Finset Y) (hs : s∈K.faces) :
   (dD T s).space=convexHull ℝ (aO s : Set (Y →₀ ℝ)) := by
 rw [dD,Cuts.l8 _ _
   (T.respects (aO s) ⟨s,hs,rfl⟩),T.qu]
 exact Set.inter_eq_right.mpr
   ((Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space ⟨s,hs,rfl⟩)
def g9 (k : ℕ) (v : Fin (k+1) → Y) : Degree (Y →₀ ℝ) (k+1) :=
 if hs : Finset.univ.image v∈K.faces then
   chain (faces (dD T (Finset.univ.image v))
     (f6 T _ hs) (k+1)) (chart v)
 else 0
omit [LinearOrder Y] in
lemma N5 {k : ℕ} (A : Finset (Set.powersetCard (Y →₀ ℝ) (k+1)))
   (v : Fin (k+1) → Y) (σ : Equiv.Perm (Fin (k+1))) :
   chain A (chart (v ∘ σ))=(Equiv.Perm.sign σ) • chain A (chart v) := by
 unfold chain
 rw [Finset.smul_sum]
 apply Finset.sum_congr rfl
 intro s _
 have he : Matrix.det (fun i=>chart (v ∘ σ) (vertices s i))=
     (Equiv.Perm.sign σ : ℝ)*Matrix.det (fun i=>chart v (vertices s i)) :=
   by exact Matrix.det_permute' σ (fun i j=>vertices s i (v j))
 rw [he]
 rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
 · simp [h]
 · simp only [h,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_one_mul,
     Real.sign_neg,Complex.ofReal_neg,Units.neg_smul,one_smul]
   exact _root_.neg_smul (Real.sign (Matrix.det (fun i=>chart v (vertices s i))) : ℂ)
     (basis (k+1) s)
lemma Jm (k : ℕ) (v : Fin (k+1) → Y)
   (σ : Equiv.Perm (Fin (k+1))) :
   g9 T k (v ∘ σ)=(Equiv.Perm.sign σ) • g9 T k v := by
 unfold g9
 simp only [Ec]
 split_ifs with hs
 · exact N5 _ v σ
 · simp
lemma IG (k : ℕ) (v : Fin (k+1) → Y)
   (hv : ¬Function.Injective v) : g9 T k v=0 := by
 unfold g9
 split_ifs with hs
 · unfold chain
   apply Finset.sum_eq_zero
   intro s _
   obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hv
   have hd : Matrix.det (fun a=>chart v (vertices s a))=0 :=
     Matrix.det_zero_of_column_eq hne (fun a=>congrArg (vertices s a) hij)
   rw [hd,Real.sign_zero,Complex.ofReal_zero,zero_smul]
 · rfl
def Cn (k : ℕ) : jB Y (k+1) (Degree (Y →₀ ℝ) (k+1)) where
 toFun := g9 T k
 perm := Jm T k
 zero := IG T k
def subdivision : ∀ k, Degree Y k →ₗ[ℂ] Degree (Y →₀ ℝ) k
 | 0 => relabel 0 (fun y=>Finsupp.single y (1:ℝ))
 | k+1 => (Cn T k).lift
@[simp] lemma n9 (k : ℕ) (v : Fin (k+1) → Y) :
   subdivision T (k+1) (wedge (k+1) v)=g9 T k v :=
 (Cn T k).Kw v
lemma iw (k : ℕ) (v : Fin (k+1) → Y)
   (hs : Finset.univ.image v∈K.faces) :
   subdivision T (k+1) (wedge (k+1) v)=
     chain (faces (dD T (Finset.univ.image v))
       (f6 T _ hs) (k+1)) (chart v) := by
 rw [n9,g9,dite_eq_left hs]
end
open Set Finset
open scoped aE.Sparse Classical
open Sparse Oriented ChainHomotopy Fundamental dW
variable {Y : Type*} [LinearOrder Y] [LinearOrder (Y →₀ ℝ)]
variable {K : PreAbstractSimplicialComplex Y}
variable (T : Cuts.Subdivision (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
omit [LinearOrder (Y →₀ ℝ)] in
lemma lH {k : ℕ} (v : Fin k → Y) :
   (aO (Finset.univ.image v) : Set (Y →₀ ℝ))=
     Set.range (fun i=>Finsupp.single (v i) (1:ℝ)) := by
 ext p
 simp only [aO,Finset.coe_image,Finset.coe_univ,Set.image_univ,Set.mem_image,
   Set.mem_range]
 constructor
 · rintro ⟨y,⟨i,rfl⟩,rfl⟩
   exact ⟨i,rfl⟩
 · rintro ⟨i,rfl⟩
   exact ⟨v i,⟨i,rfl⟩,rfl⟩
omit [LinearOrder (Y →₀ ℝ)] in
lemma Et {k : ℕ} (v : Fin (k+1) → Y)
   (hv : Function.Injective v) (i : Fin (k+1)) :
   Sparse.cQ (dD T (Finset.univ.image v))
     {p | chart v p i=0}=
   dD T (Finset.univ.image (fun j=>v (i.succAbove j))) := by
 apply Geometry.SimplicialComplex.ext
 ext s
 change (s∈T.complex.faces ∧ (s : Set (Y →₀ ℝ))⊆
     convexHull ℝ (aO (Finset.univ.image v) : Set (Y →₀ ℝ))) ∧
     (s : Set (Y →₀ ℝ))⊆{p | chart v p i=0} ↔ s∈T.complex.faces ∧
     (s : Set (Y →₀ ℝ))⊆convexHull ℝ
       (aO (Finset.univ.image (fun j=>v (i.succAbove j))) : Set (Y →₀ ℝ))
 rw [lH,lH]
 rw [← Nq (fun j=>Finsupp.single (v j) (1:ℝ)) (chart v)
   (DM v hv) i,Set.subset_inter_iff]
 tauto
lemma Ek (k : ℕ) (v : Fin (k+1) → Y)
   (hs : Finset.univ.image v∈K.faces) :
   d k (subdivision T (k+1) (wedge (k+1) v))=
     subdivision T k (d k (wedge (k+1) v)) := by
 by_cases hv : Function.Injective v
 swap
 · rw [g7 _ hv,map_zero,map_zero,map_zero,map_zero]
 cases k with
 | zero =>
   rw [iw T 0 v hs]
   have hsp : (dD T (Finset.univ.image v)).space=
       {Finsupp.single (v 0) (1:ℝ)} := by
     rw [m8 T _ hs,lH]
     have he : Set.range (fun i : Fin 1=>Finsupp.single (v i) (1:ℝ))=
         {Finsupp.single (v 0) (1:ℝ)} := by simp
     rw [he,convexHull_singleton]
   rw [Me _ _ _ hsp _ (by
     simpa only [Pi.single_eq_same] using congrFun (DM v hv 0) 0)]
   change wedge 0 (Fin.elim0 : Fin 0 → (Y →₀ ℝ))=
     relabel 0 (fun y : Y=>Finsupp.single y (1:ℝ)) (d 0 (wedge 1 v))
   rw [uj]
   change _=relabel 0 _ (∑i : Fin 1,(-1:ℂ)^i.val •
     wedge 0 (fun j=>v (i.succAbove j)))
   rw [Fin.sum_univ_one]
   simp only [Fin.val_zero,pow_zero,one_smul,jw]
   congr 1
   exact Subsingleton.elim _ _
 | succ k =>
   rw [iw T (k+1) v hs]
   let w : Fin (k+2) ↪ (Y →₀ ℝ) := ⟨fun i=>Finsupp.single (v i) 1,
     (Finsupp.single_left_injective (by norm_num : (1:ℝ)≠0)).comp hv⟩
   have hw : Set.range w=(aO (Finset.univ.image v) : Set (Y →₀ ℝ)) :=
     (lH v).symm
   rw [Aw _ _ _ w hw (m8 T _ hs)
     (chart v) (DM v hv),uj,map_sum]
   apply Finset.sum_congr rfl
   intro i _
   rw [map_smul]
   congr 1
   have hsub : Finset.univ.image (fun j=>v (i.succAbove j))⊆Finset.univ.image v := by
     intro y hy
     obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
     exact Finset.mem_image.mpr ⟨i.succAbove j,Finset.mem_univ _,rfl⟩
   have hface := (K.isRelLowerSet_faces hs).2 hsub
     (Finset.image_nonempty.mpr Finset.univ_nonempty)
   rw [iw T k _ hface]
   congr 2
   exact Et T v hv i
end aE.iQ
end
end OAI
end
section
namespace OAI
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
noncomputable section
namespace aE.dM
open scoped BigOperators
open Oriented ChainHomotopy
variable {V W Y Z : Type*} [LinearOrder V] [LinearOrder W] [LinearOrder Y]
lemma Gd (b : Finset V → Y →₀ ℂ) (c : Finset W → Z →₀ ℂ)
   (f : V → W) (g : Y → Z) (s : Finset V)
   (hbc : ∀ t : Finset V,t⊆s → t.Nonempty → c (t.image f)=l9 g (b t))
   (n : ℕ) (v : Fin n → V) (hv : ∀i,v i∈s) :
   relabel n g (fF b n (wedge n v))=
     fF c n (wedge n (f ∘ v)) := by
 induction n with
 | zero =>
   simp only [nD,jw]
   congr 1
   exact funext fun i=>Fin.elim0 i
 | succ n ih =>
   rw [kJ,kJ,map_sum]
   have him : Finset.univ.image v⊆s := by
     intro y hy
     obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
     exact hv i
   have hh := hbc _ him (Finset.image_nonempty.mpr Finset.univ_nonempty)
   rw [← Finset.image_image,hh]
   apply Finset.sum_congr rfl
   intro i _
   rw [map_smul,L9,ih (fun j=>v (i.succAbove j)) (fun j=>hv (i.succAbove j))]
   rfl
end aE.dM
namespace aE.Sparse
open Set Finset MeasureTheory
open scoped aE.Sparse Classical
open Oriented ChainHomotopy Fundamental dM iQ
variable {H Y X : Type*} [Group H] [MulAction H Y] [LinearOrder Y]
 [LinearOrder (Y →₀ ℝ)] [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ} {R : ℝ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (Q : aF.bF (H := H) (X := X)
 (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
 (aR.aW Γ hΓ K n) R n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
variable (hn : 0<n) (hR : 0≤R) (y₀ : Y)
def cW (x : X) (k : ℕ) : Degree Y k →ₗ[ℂ] Degree Y k :=
 (fF (g4 Γ hΓ Q hK hn hR y₀ x) k).comp
   (subdivision ((Q.pair 0).T.val x) k)
lemma k4 (x : X) :
   cW Γ hΓ Q hK hn hR y₀ x 0=LinearMap.id := by
 apply iF
 intro v
 change fF (g4 Γ hΓ Q hK hn hR y₀ x) 0
   (relabel 0 (fun y : Y=>Finsupp.single y (1:ℝ)) (wedge 0 v))=wedge 0 v
 rw [jw,nD]
 congr 1
 exact Subsingleton.elim _ _
lemma yJ (x : X) (k : ℕ) (v : Fin (k+1) → Y)
   (hs : Finset.univ.image v∈K.faces) :
   d k (cW Γ hΓ Q hK hn hR y₀ x (k+1) (wedge (k+1) v))=
     cW Γ hΓ Q hK hn hR y₀ x k (d k (wedge (k+1) v)) := by
 unfold cW
 simp only [LinearMap.comp_apply]
 rw [PN _ (fun s _=>by
   simpa only [Chains.augmentation,Finsupp.linearCombination_apply,smul_eq_mul,mul_one]
     using O7 Γ hΓ Q hK hn hR y₀ x s),
   Ek _ k v hs]
def b9 (K : PreAbstractSimplicialComplex Y) : ChainHomotopy.Complex Y where
 faces := insert ∅ K.faces
 empty_mem := Set.mem_insert _ _
 down_closed := by
   intro s t hs hts
   by_cases ht : t.Nonempty
   · rcases hs with rfl | hs
     · exact False.elim (ht.ne_empty (Finset.subset_empty.mp hts))
     · exact Set.mem_insert_of_mem _ ((K.isRelLowerSet_faces hs).2 hts ht)
   · exact Set.mem_insert_iff.mpr (Or.inl (Finset.not_nonempty_iff_eq_empty.mp ht))
lemma E0 (x : X) (k : ℕ) (c : Degree Y (k+1))
   (hc : c∈(b9 K).chains (k+1)) :
   d k (cW Γ hΓ Q hK hn hR y₀ x (k+1) c)=
     cW Γ hΓ Q hK hn hR y₀ x k (d k c) := by
 induction hc using Submodule.span_induction with
 | mem c hc =>
   obtain ⟨v,hv,rfl⟩ := hc
   have hv' : Finset.univ.image v∈K.faces := by
     rcases hv with hv | hv
     · exact False.elim ((Finset.image_nonempty.mpr Finset.univ_nonempty).ne_empty hv)
     · exact hv
   exact yJ Γ hΓ Q hK hn hR y₀ x k v hv'
 | zero => simp
 | add c e _ _ hc he => simp only [map_add,hc,he]
 | smul a c _ hc => simp only [map_smul,hc]
lemma zF (k : ℕ) (v : Fin (k+1) → Y)
   (hs : Finset.univ.image v∈K.faces) : IsLocallyConstant
     (fun x=>cW Γ hΓ Q hK hn hR y₀ x (k+1) (wedge (k+1) v)) := by
 rw [IsLocallyConstant.iff_eventually_eq]
 intro x
 filter_upwards [Ob Γ hΓ Q hK hn hR y₀ _ hs x] with y hy
 unfold cW
 simp only [LinearMap.comp_apply,iw _ _ _ hs]
 have he : faces (dD ((Q.pair 0).T.val y) (Finset.univ.image v))
     (f6 _ _ hs) (k+1)=
   faces (dD ((Q.pair 0).T.val x) (Finset.univ.image v))
     (f6 _ _ hs) (k+1) := by
   ext s
   simp only [jo]
   exact Set.ext_iff.mp hy.1 s.val
 rw [he]
 simp only [chain,map_sum]
 apply Finset.sum_congr rfl
 intro s hss
 simp only [map_smul,gX]
 congr 1
 apply Pk _ _ s.val
 · intro t hts ht
   apply hy.2 t
   exact (dD ((Q.pair 0).T.val x) (Finset.univ.image v)).down_closed
     ((jo _ _ _ s).mp hss) hts ht
 · exact fun i=>dW.kG s i
lemma qU (k : ℕ) (c : Degree Y k) : IsLocallyConstant
   (fun x=>cW Γ hΓ Q hK hn hR y₀ x k c) := by
 have hc : c∈Submodule.span ℂ (Set.range (wedge (Y := Y) k)) := by
   rw [QN]
   trivial
 induction hc using Submodule.span_induction with
 | mem c hc =>
   obtain ⟨v,rfl⟩ := hc
   cases k with
   | zero =>
     have he : (fun x => cW Γ hΓ Q hK hn hR y₀ x 0 (wedge 0 v)) =
         Function.const X (wedge 0 v) := by funext x; rw [k4]; rfl
     rw [he]
     exact IsLocallyConstant.const _
   | succ k =>
     by_cases hs : Finset.univ.image v∈K.faces
     · exact zF Γ hΓ Q hK hn hR y₀ k v hs
     · have hz : ∀x,cW Γ hΓ Q hK hn hR y₀ x (k+1) (wedge (k+1) v)=0 := by
         intro x
         simp only [cW,LinearMap.comp_apply,n9,
           g9,dite_eq_right hs,map_zero]
       have he : (fun x => cW Γ hΓ Q hK hn hR y₀ x (k+1) (wedge (k+1) v)) =
           Function.const X (0 : Degree Y (k+1)) := funext hz
       rw [he]
       exact IsLocallyConstant.const _
 | zero =>
   have he : (fun x => cW Γ hΓ Q hK hn hR y₀ x k 0) =
       Function.const X (0 : Degree Y k) := funext (fun _ => map_zero _)
   rw [he]
   exact IsLocallyConstant.const _
 | add a b _ _ ha hb => simpa only [map_add] using ha.comp₂ hb (· + ·)
 | smul r a _ ha => simpa only [map_smul,Function.comp_def] using ha.comp (r • ·)
end aE.Sparse
namespace aE.QW
section
open Set Finset Oriented ChainHomotopy Paths Detector Sparse dM
open scoped Classical Pointwise aE.Detector
variable {G : Type*} [Group G] {ι : Type*} [Fintype ι]
end
open Oriented ChainHomotopy Paths Detector Sparse dM
open scoped Classical aE.Detector
variable {G : Type*} [Group G]
end aE.QW
end
end OAI
end
section
namespace OAI
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
noncomputable section
namespace aE.iQ
open Set Finset
open scoped aE.Sparse Classical
open Sparse Oriented ChainHomotopy Fundamental dW Sparse.aF
variable {H Y X : Type*} [Group H] [MulAction H Y] [LinearOrder Y]
 [LinearOrder (Y →₀ ℝ)] [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y}
variable (P : cO (H := H) (X := X)
 (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
omit [LinearOrder (Y →₀ ℝ)] in
lemma NR (h : H) (s : Finset Y) :
   convexHull ℝ (aO (s.map (MulAction.toPerm h).toEmbedding) : Set (Y →₀ ℝ))=
     push h '' convexHull ℝ (aO s : Set (Y →₀ ℝ)) := by
 rw [q7]
 exact ((push h).toLinearMap.image_convexHull _).symm
omit [LinearOrder (Y →₀ ℝ)] in
lemma IL (h : H) (x : X) (s : Finset Y) (F : Finset (Y →₀ ℝ))
   (hF : F∈(dD (P.T.val x) s).faces) :
   F.map (push h).toEmbedding∈
     (dD (P.T.val (h • x)) (s.map (MulAction.toPerm h).toEmbedding)).faces := by
 refine ⟨P.equivariant h x F hF.1,?_⟩
 rw [NR]
 intro p hp
 obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
 exact ⟨q,hF.2 hq,rfl⟩
omit [LinearOrder Y] [LinearOrder (Y →₀ ℝ)] in
lemma Ol (h : H) (F : Finset (Y →₀ ℝ)) :
   (F.map (push h).toEmbedding).map (push h⁻¹).toEmbedding=F := by
 rw [Finset.map_map]
 have he : (push h).toEmbedding.trans (push h⁻¹).toEmbedding=Function.Embedding.refl (Y →₀ ℝ) :=
   Function.Embedding.ext (oZ (Y := Y) h)
 rw [he,Finset.map_refl]
omit [LinearOrder Y] [LinearOrder (Y →₀ ℝ)] in
lemma Mb (h : H) (s : Finset Y) :
   (s.map (MulAction.toPerm h).toEmbedding).map (MulAction.toPerm h⁻¹).toEmbedding=s := by
 rw [Finset.map_map]
 have he : (MulAction.toPerm h).toEmbedding.trans (MulAction.toPerm h⁻¹).toEmbedding=
     Function.Embedding.refl Y := Function.Embedding.ext (fun y : Y => inv_smul_smul h y)
 rw [he,Finset.map_refl]
omit [LinearOrder (Y →₀ ℝ)] in
lemma Lm (h : H) (x : X) (s : Finset Y) (hs : s∈K.faces)
   (ht : s.map (MulAction.toPerm h).toEmbedding∈K.faces) (k : ℕ) :
   (faces (dD (P.T.val x) s) (f6 _ _ hs) k).map
     (wc (push h).toEmbedding k)=
   faces (dD (P.T.val (h • x)) (s.map (MulAction.toPerm h).toEmbedding))
     (f6 _ _ ht) k := by
 ext F
 rw [Finset.mem_map,jo]
 constructor
 · rintro ⟨E,hE,rfl⟩
   exact IL P h x s E.val ((jo _ _ _ E).mp hE)
 · intro hF
   refine ⟨⟨F.val.map (push h⁻¹).toEmbedding,by simp⟩,?_,?_⟩
   · rw [jo]
     have hh := IL P h⁻¹ (h • x) (s.map (MulAction.toPerm h).toEmbedding)
       F.val hF
     simpa only [Mb,inv_smul_smul] using hh
   · apply Subtype.ext
     change (F.val.map (push h⁻¹).toEmbedding).map (push h).toEmbedding=F.val
     simpa only [inv_inv] using Ol (Y := Y) h⁻¹ F.val
lemma DY (h : H) (x : X) (k : ℕ) (v : Fin (k+1) → Y)
   (hs : Finset.univ.image v∈K.faces)
   (ht : (Finset.univ.image v).map (MulAction.toPerm h).toEmbedding∈K.faces) :
   relabel (k+1) (push h) (subdivision (P.T.val x) (k+1) (wedge (k+1) v))=
     subdivision (P.T.val (h • x)) (k+1) (wedge (k+1) (fun i=>h • v i)) := by
 have himage : Finset.univ.image (fun i=>h • v i)=
     (Finset.univ.image v).map (MulAction.toPerm h).toEmbedding := by
   simp only [Finset.map_eq_image,Finset.image_image,Function.comp_def,
     Equiv.coe_toEmbedding,MulAction.toPerm_apply]
 have htv : Finset.univ.image (fun i=>h • v i)∈K.faces := himage.symm ▸ ht
 rw [iw _ _ _ hs,iw _ _ _ htv]
 calc
   _ = chain ((faces (dD (P.T.val x) (Finset.univ.image v))
       (f6 _ _ hs) (k+1)).map (wc (push h).toEmbedding (k+1)))
       (chart (fun i=>h • v i)) := by
     exact Qn _ _ (chart (fun i=>h • v i)) (push h).toEmbedding (by
       intro p
       ext i
       change (push h p) (h • v i) = p (v i)
       rw [Dr,inv_smul_smul])
   _ = _ := by
     congr 1
     simpa only [himage] using Lm P h x (Finset.univ.image v) hs ht (k+1)
end aE.iQ
namespace aE.Sparse
open Set Finset MeasureTheory
open scoped aE.Sparse Classical
open Oriented ChainHomotopy Fundamental dM iQ
variable {H Y X : Type*} [Group H] [MulAction H Y] [LinearOrder Y]
 [LinearOrder (Y →₀ ℝ)] [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ} {R : ℝ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (Q : aF.bF (H := H) (X := X)
 (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
 (aR.aW Γ hΓ K n) R n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
variable (hn : 0<n) (hR : 0≤R) (y₀ : Y)
omit [LinearOrder (Y →₀ ℝ)] [LinearOrder Y] in
lemma Pe (h : H) (b : Y →₀ ℂ) :
   l9 (fun y=>h • y) b=Finsupp.domLCongr (R := ℂ) (MulAction.toPerm h) b := by
 ext y
 change Finsupp.mapDomain (MulAction.toPerm h) b y = _
 rw [Finsupp.mapDomain_equiv_apply]
 rfl
lemma wR (h : H) (x : X) (k : ℕ) (v : Fin (k+1) → Y)
   (hs : Finset.univ.image v∈K.faces)
   (ht : (Finset.univ.image v).map (MulAction.toPerm h).toEmbedding∈K.faces) :
   relabel (k+1) (fun y=>h • y)
       (cW Γ hΓ Q hK hn hR y₀ x (k+1) (wedge (k+1) v))=
     cW Γ hΓ Q hK hn hR y₀ (h • x) (k+1)
       (wedge (k+1) (fun i=>h • v i)) := by
 unfold cW
 simp only [LinearMap.comp_apply]
 rw [←DY (Q.pair 0) h x k v hs ht,iw _ _ _ hs]
 simp only [chain,map_sum]
 apply Finset.sum_congr rfl
 intro F hF
 simp only [map_smul,gX,jw]
 congr 1
 apply Gd _ _ _ _ F.val
 · intro t htF htn
   have htf : t∈((Q.pair 0).T.val x).complex.faces :=
     ((Q.pair 0).T.val x).complex.down_closed
       ((jo _ _ _ F).mp hF).1 htF htn
   rw [Pe]
   calc
     _ = g4 Γ hΓ Q hK hn hR y₀ (h • x)
         (t.map (aF.push h).toEmbedding) := by
       apply congrArg (g4 Γ hΓ Q hK hn hR y₀ (h • x))
       ext p
       simp only [Finset.mem_image,Finset.mem_map]
       rfl
     _ = _ := O8 Γ hΓ Q hK hn hR y₀ h x ⟨t,htf⟩
 · exact fun i=>dW.kG F i
lemma Cv
   (hInv : (b9 K).IsInvariant (H := H))
   (h : H) (x : X) (k : ℕ) (c : Degree Y k)
   (hc : c∈(b9 K).chains k) :
   relabel k (fun y=>h • y) (cW Γ hΓ Q hK hn hR y₀ x k c)=
     cW Γ hΓ Q hK hn hR y₀ (h • x) k (relabel k (fun y=>h • y) c) := by
 induction hc using Submodule.span_induction with
 | mem c hc =>
   obtain ⟨v,hv,rfl⟩:=hc
   cases k with
   | zero => rw [k4,k4]; rfl
   | succ k =>
     have hs : Finset.univ.image v∈K.faces := by
       rcases hv with hv | hv
       · exact False.elim ((Finset.image_nonempty.mpr Finset.univ_nonempty).ne_empty hv)
       · exact hv
     rw [jw]
     apply wR Γ hΓ Q hK hn hR y₀ h x k v hs
     have ht := hInv h (Finset.univ.image v) (Set.mem_insert_of_mem ∅ hs)
     rcases ht with ht | ht
     · exact False.elim ((Finset.image_nonempty.mpr (Finset.image_nonempty.mpr
         Finset.univ_nonempty)).ne_empty ht)
     · convert ht using 1
       ext y
       simp only [Finset.mem_image,Finset.mem_map]
       rfl
 | zero => simp
 | add c d _ _ hc hd => simp only [map_add,hc,hd]
 | smul a c _ hc => simp only [map_smul,hc]
end aE.Sparse
namespace aE.jA
open Set Finset MeasureTheory
open scoped Classical
variable {X V W Z : Type*} [TopologicalSpace X] [CompactSpace X]
 [MeasurableSpace X] [OpensMeasurableSpace X]
 [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
 [AddCommGroup Z] [Module ℂ Z]
variable (μ : Measure X) [IsFiniteMeasure μ]
def m9 (F : X → V →ₗ[ℂ] W)
   (hF : ∀v,IsLocallyConstant (fun x=>F x v)) : V →ₗ[ℂ] W where
 toFun v := average μ (gC _ (hF v))
 map_add' a b := by
   have he : gC (fun x=>F x (a+b)) (hF (a+b)) =
       gC (fun x=>F x a) (hF a)+gC (fun x=>F x b) (hF b) := by
     ext x
     exact map_add (F x) a b
   rw [he,QO]
 map_smul' r v := by
   let L : W →ₗ[ℝ] W := (r • (LinearMap.id : W →ₗ[ℂ] W)).restrictScalars ℝ
   have he : gC (fun x=>F x (r • v)) (hF (r • v)) =
       (gC (fun x=>F x v) (hF v)).map L := by
     ext x
     exact map_smul (F x) r v
   rw [he,NV]
   rfl
lemma kT (F : X → V →ₗ[ℂ] W)
   (hF : ∀v,IsLocallyConstant (fun x=>F x v)) (L : W →ₗ[ℂ] Z) (v : V) :
   L (m9 μ F hF v)=
     average μ ((gC (fun x=>F x v) (hF v)).map L) :=
 (NV μ (L.restrictScalars ℝ) _).symm
lemma wJ [IsProbabilityMeasure μ] (F : V →ₗ[ℂ] W) (v : V) :
   m9 μ (fun _=>F) (fun v=>IsLocallyConstant.const (F v)) v=F v := by
 change average μ (gC _ _)=F v
 have he : gC (fun _ : X=>F v) (IsLocallyConstant.const (F v)) =
     SimpleFunc.const X (F v) := by ext; rfl
 rw [he,average_const]
end aE.jA
namespace aE.Sparse
open Set Finset MeasureTheory
open scoped aE.Sparse Classical
open Oriented ChainHomotopy Fundamental dM iQ jA
variable {H Y X : Type*} [Group H] [MulAction H Y] [LinearOrder Y]
 [LinearOrder (Y →₀ ℝ)] [TopologicalSpace X] [MulAction H X]
 [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ} {R : ℝ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (Q : aF.bF (H := H) (X := X)
 (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
 (aR.aW Γ hΓ K n) R n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
variable (hn : 0<n) (hR : 0≤R) (y₀ : Y)
variable (μ : Measure X) [IsProbabilityMeasure μ]
def eo (k : ℕ) : Degree Y k →ₗ[ℂ] Degree Y k :=
 m9 μ (fun x=>cW Γ hΓ Q hK hn hR y₀ x k)
   (qU Γ hΓ Q hK hn hR y₀ k)
lemma Eh (c : Degree Y 0) :
   eo Γ hΓ Q hK hn hR y₀ μ 0 c=c := by
 unfold eo
 simp_rw [k4]
 exact wJ μ LinearMap.id c
lemma CY (k : ℕ) (c : Degree Y (k+1))
   (hc : c∈(b9 K).chains (k+1)) :
   d k (eo Γ hΓ Q hK hn hR y₀ μ (k+1) c)=
     eo Γ hΓ Q hK hn hR y₀ μ k (d k c) := by
 unfold eo
 rw [kT]
 apply congrArg (jA.average μ)
 apply SimpleFunc.ext
 intro x
 exact E0 Γ hΓ Q hK hn hR y₀ x k c hc
lemma Bk
   (hInv : (b9 K).IsInvariant (H := H))
   (hμ : ∀h : H,MeasurePreserving (fun x : X=>h • x) μ μ)
   (h : H) (k : ℕ) (c : Degree Y k) (hc : c∈(b9 K).chains k) :
   relabel k (fun y=>h • y) (eo Γ hΓ Q hK hn hR y₀ μ k c)=
     eo Γ hΓ Q hK hn hR y₀ μ k (relabel k (fun y=>h • y) c) := by
 unfold eo
 rw [kT]
 let f := gC
   (fun x=>cW Γ hΓ Q hK hn hR y₀ x k (relabel k (fun y=>h • y) c))
   (qU Γ hΓ Q hK hn hR y₀ k _)
 change jA.average μ _=jA.average μ f
 rw [←OE μ μ (fun x : X=>h • x) (hμ h)
   (MulAction.bijective h).surjective f]
 apply congrArg (jA.average μ)
 apply SimpleFunc.ext
 intro x
 exact Cv Γ hΓ Q hK hn hR y₀ hInv h x k c hc
lemma v9
   (hInv : (b9 K).IsInvariant (H := H))
   (hμ : ∀h : H,MeasurePreserving (fun x : X=>h • x) μ μ)
   (k : ℕ) (ψ : Degree Y (k+1) →ₗ[ℂ] ℂ)
   (hψ : ∀(h : H) c,ψ (relabel (k+1) (fun y=>h • y) c)=ψ c)
   (hψd : ∀c,ψ (d (k+1) c)=0)
   (c : (b9 K).chains (k+1))
   (hc : (⟨d k c,(b9 K).d_mem k c.property⟩ :
     (b9 K).chains k)∈(b9 K).relations hInv k) :
   ψ (eo Γ hΓ Q hK hn hR y₀ μ (k+1) c)=ψ c := by
 refine w5 (b9 K) hInv
   (fun k=>(eo Γ hΓ Q hK hn hR y₀ μ k).comp
     ((b9 K).chains k).subtype)
   (fun c=>Eh Γ hΓ Q hK hn hR y₀ μ c)
   (fun k c=>CY Γ hΓ Q hK hn hR y₀ μ k c c.property)
   (fun k h c=>Bk Γ hΓ Q hK hn hR y₀ μ hInv hμ h k c c.property)
   k ψ hψ hψd c hc
end aE.Sparse
end
end OAI
end
section
namespace OAI
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
noncomputable section
namespace aE.dM
section
open Set Finset
open scoped Classical
open Oriented ChainHomotopy dW
variable {V Y : Type*} [LinearOrder V]
lemma QI (k : ℕ) (b : Y →₀ ℂ) (c : Degree Y k) :
   cone (k+1) b (cone k b c)=0 := by
 apply Subtype.ext
 change ExteriorAlgebra.ι ℂ b * (ExteriorAlgebra.ι ℂ b * (c : Chains.Algebra Y))=0
 rw [←mul_assoc,ExteriorAlgebra.ι_sq_zero,zero_mul]
lemma O9 {k : ℕ} (s : Set.powersetCard V k) :
   Finset.univ.image (vertices s)=s.val := by
 apply Finset.coe_injective
 simpa only [Finset.coe_image,Finset.coe_univ,Set.image_univ] using mC s
lemma mL (b : Finset V → Y →₀ ℂ) (k : ℕ)
   (s : Set.powersetCard V (k+1)) :
   fF b (k+1) (basis (k+1) s)=
     cone k (b s.val) (∑i : Fin (k+1),(-1:ℂ)^i.val • fF b k (basis k (c9 s i))) := by
 rw [gX,nC,O9,←gX,
   Jg,map_sum]
 simp only [map_smul]
def kS (b : Finset V → Y →₀ ℂ) (ℓ : Finset V → ℕ) :
   ∀k,Set.powersetCard V (k+1) → Degree Y (k+1)
 | 0,s => if ℓ s.val=0 then fF b 1 (basis 1 s) else 0
 | k+1,s => if ℓ s.val=k+1 then cone (k+1) (b s.val)
     (∑i : Fin (k+2),(-1:ℂ)^i.val • kS b ℓ k (c9 s i)) else 0
def c8 (ℓ : Finset V → ℕ) : ∀k,Set.powersetCard V (k+1) → ℕ
 | 0,s => if ℓ s.val=0 then 1 else 0
 | k+1,s => if ℓ s.val=k+1 then ∑i : Fin (k+2),c8 ℓ k (c9 s i) else 0
lemma JX (b : Finset V → Y →₀ ℂ) (ℓ : Finset V → ℕ)
   (P : Set (Finset V))
   (hP : ∀s∈P,∀t⊆s,t.Nonempty→t∈P)
   (hcard : ∀s∈P,s.card≤ℓ s+1)
   (hmono : ∀s∈P,∀t∈P,t⊆s→ℓ t≤ℓ s)
   (heq : ∀s∈P,∀t∈P,t⊆s→ℓ t=ℓ s→b t=b s)
   (k : ℕ) (s : Set.powersetCard V (k+1)) (hs : s.val∈P) (hℓ : ℓ s.val=k) :
   fF b (k+1) (basis (k+1) s)=kS b ℓ k s := by
 induction k with
 | zero => simp only [kS,hℓ,ite_true]
 | succ k ih =>
   rw [kS,ite_eq_left hℓ,mL,map_sum,map_sum]
   apply Finset.sum_congr rfl
   intro i _
   rw [map_smul,map_smul]
   congr 1
   have hsub : (c9 s i).val⊆s.val := Finset.erase_subset _ _
   have hE : (c9 s i).val∈P := hP s.val hs _ hsub
     (Finset.card_pos.mp (by rw [(c9 s i).property]; omega))
   have hlow := hcard _ hE
   rw [(c9 s i).property] at hlow
   have hhigh := hmono s.val hs _ hE hsub
   rw [hℓ] at hhigh
   by_cases he : ℓ (c9 s i).val=k
   · rw [ih (c9 s i) hE he]
   · have he' : ℓ (c9 s i).val=k+1 := by omega
     have hb := heq s.val hs _ hE hsub (he'.trans hℓ.symm)
     rw [mL,hb,QI]
     cases k <;> simp only [kS,ite_eq_right he,map_zero]
end
section
open Set Finset
open scoped Classical
open Oriented ChainHomotopy dW
variable {V : Type*} [LinearOrder V]
lemma Ly {k : ℕ} (s : Set.powersetCard V (k+1)) :
   Function.Injective (c9 s) := by
 intro i j he
 apply (vertices s).injective
 exact (Finset.erase_inj s.val (kG s i)).mp (congrArg Subtype.val he)
lemma Jq (ℓ : Finset V → ℕ) (k : ℕ)
   (s : Set.powersetCard V (k+1)) (hs : ℓ s.val≠k) : c8 ℓ k s=0 := by
 cases k <;> simp only [c8,ite_eq_right hs]
lemma EZ (ℓ : Finset V → ℕ) (k : ℕ)
   (s : Set.powersetCard V (k+1)) (hs : 0<c8 ℓ k s) : ℓ s.val=k := by
 by_contra h
 rw [Jq ℓ k s h] at hs
 exact Nat.lt_irrefl 0 hs
lemma JM (k : ℕ) (A : Finset (Set.powersetCard V (k+2)))
   (B : Finset (Set.powersetCard V (k+1)))
   (hAB : ∀s∈A,∀i,c9 s i∈B) (w : Set.powersetCard V (k+1) → ℕ) :
   ∑s∈A,∑i : Fin (k+2),w (c9 s i)=
     ∑t∈B,(j9 A t).card*w t := by
 rw [←Finset.sum_product A Finset.univ (fun p=>w (c9 p.1 p.2))]
 symm
 calc
   _ = ∑t∈B,∑p∈j9 A t,w (c9 p.1 p.2) := by
     apply Finset.sum_congr rfl
     intro t _
     rw [←Finset.sum_const_nat (s := j9 A t)
       (f := fun p=>w (c9 p.1 p.2)) (fun p hp=>congrArg w (Finset.mem_filter.mp hp).2)]
   _ = _ := Finset.sum_fiberwise_of_maps_to
     (fun p hp=>hAB p.1 (Finset.mem_product.mp hp).1 p.2) _
lemma H7 (k : ℕ) (A : Finset (Set.powersetCard V (k+2)))
   (t : Set.powersetCard V (k+1)) :
   (j9 A t).card≤(A.filter (fun s=>t.val⊆s.val)).card := by
 apply Finset.card_le_card_of_injOn (fun p=>p.1)
 · intro p hp
   obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
   refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp).1,?_⟩
   rw [←he]
   exact Finset.erase_subset _ _
 · intro p hp q hq he
   apply Prod.ext he
   obtain ⟨_,hp⟩ := Finset.mem_filter.mp hp
   obtain ⟨_,hq⟩ := Finset.mem_filter.mp hq
   apply Ly q.1
   simpa only [he] using hp.trans hq.symm
lemma F3 (ℓ : Finset V → ℕ) (k : ℕ)
   (A : Finset (Set.powersetCard V (k+2))) (B : Finset (Set.powersetCard V (k+1)))
   (hAB : ∀s∈A,∀i,c9 s i∈B)
   (hbranch : ∀t∈B,0<c8 ℓ k t →
     ((A.filter (fun s=>ℓ s.val=k+1)).filter (fun s=>t.val⊆s.val)).card≤2) :
   ∑s∈A,c8 ℓ (k+1) s≤2*∑t∈B,c8 ℓ k t := by
 have he : (∑s∈A,c8 ℓ (k+1) s)=
     ∑s∈A.filter (fun s=>ℓ s.val=k+1),∑i : Fin (k+2),c8 ℓ k (c9 s i) := by
   simp only [c8,Finset.sum_filter]
 rw [he,JM k _ B (fun s hs=>hAB s (Finset.mem_filter.mp hs).1),
   Finset.mul_sum]
 apply Finset.sum_le_sum
 intro t ht
 by_cases hw : 0<c8 ℓ k t
 · exact Nat.mul_le_mul_right _ ((H7 k _ t).trans (hbranch t ht hw))
 · have hz : c8 ℓ k t=0 := by omega
   simp only [hz,mul_zero,le_refl]
end
section
open Set Finset
open scoped Classical
open dW Fundamental Sparse
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [LinearOrder V]
variable {K : Geometry.SimplicialComplex ℝ V} {n : ℕ}
namespace e6
variable (Q : Cuts.f7 K n)
def level (s : Finset V) : ℕ := if hs : s∈(Q.T 0).faces then Q.faceLevel ⟨s,hs⟩ else 0
omit [LinearOrder V] in
lemma lW (s : Finset V) (hs : s∈(Q.T 0).faces) :
   level Q s=Q.faceLevel ⟨s,hs⟩ := dite_eq_left hs
lemma Pd (k : ℕ) (s : Set.powersetCard V (k+1))
   (hs : s.val∈(Q.T 0).faces) (hp : 0<c8 (level Q) k s) :
   ∃z∈s.val,z∈Q.Z 0 := by
 induction k with
 | zero =>
   obtain ⟨z,hz⟩ := Finset.card_eq_one.mp s.property
   have hl := EZ (level Q) 0 s hp
   rw [lW Q s.val hs] at hl
   have hm := Q.mean_mem_faceLevel ⟨s.val,hs⟩
   rw [hl,hz] at hm
   simp only [Cuts.dN,Finset.card_singleton,Nat.cast_one,inv_one,Finset.sum_singleton,one_smul] at hm
   exact ⟨z,hz.symm ▸ Finset.mem_singleton_self z,hm⟩
 | succ k ih =>
   rw [c8] at hp
   split_ifs at hp with hl
   · obtain ⟨i,_,hi⟩ := Finset.sum_pos_iff.mp hp
     have hE : (c9 s i).val∈(Q.T 0).faces :=
       (Q.T 0).down_closed hs (Finset.erase_subset _ _)
         (Finset.card_pos.mp (by rw [(c9 s i).property]; omega))
     obtain ⟨z,hz,hZ⟩ := ih (c9 s i) hE hi
     exact ⟨z,Finset.erase_subset _ _ hz,hZ⟩
   · omega
lemma Oq (L : Geometry.SimplicialComplex ℝ V) (hL : L.faces.Finite)
   (k : ℕ) (s : Set.powersetCard V (k+2)) (hs : s∈faces L hL (k+2)) (i : Fin (k+2)) :
   c9 s i∈faces L hL (k+1) := by
 rw [jo] at hs ⊢
 exact L.down_closed hs (Finset.erase_subset _ _)
   (Finset.card_pos.mp (by rw [(c9 s i).property]; omega))
lemma Ph (hK : ∀s∈K.faces,s.card≤n+1)
   (L : Geometry.SimplicialComplex ℝ V) (hL : L.faces.Finite)
   (hLT : L.faces⊆(Q.T 0).faces) (k : ℕ) (hk : k<n) :
   ∑s∈faces L hL (k+2),c8 (level Q) (k+1) s≤
     2*∑t∈faces L hL (k+1),c8 (level Q) k t := by
 apply F3 (level Q) k _ _ (Oq L hL k)
 intro t ht hp
 obtain ⟨z,hzt,hz⟩ := Pd Q k t (hLT ((jo L hL _ t).mp ht)) hp
 let B := ((faces L hL (k+2)).filter (fun s=>level Q s.val=k+1)).filter (fun s=>t.val⊆s.val)
 have hh : (B.image Subtype.val).card≤2 := by
   apply Q.flagged_cofaces_card_le_two hK hk hz t.property hzt
   intro E hE
   obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hE
   obtain ⟨hs,hsub⟩ := Finset.mem_filter.mp hs
   obtain ⟨hs,hl⟩ := Finset.mem_filter.mp hs
   have hsf := hLT ((jo L hL _ s).mp hs)
   refine ⟨hsf,s.property,?_,hsub⟩
   rw [lW Q s.val hsf] at hl
   exact (Q.hull_mem_iff_level_le ⟨s.val,hsf⟩ (show k+1≤n by omega)).mpr hl.le
 simpa only [Finset.card_image_of_injective _ Subtype.val_injective] using hh
lemma Oz (hK : ∀s∈K.faces,s.card≤n+1)
   (L : Geometry.SimplicialComplex ℝ V) (hL : L.faces.Finite)
   (hLT : L.faces⊆(Q.T 0).faces) (k : ℕ) (hk : k≤n) :
   ∑s∈faces L hL (k+1),c8 (level Q) k s≤
     2^k * ((faces L hL 1).filter (fun s=>level Q s.val=0)).card := by
 induction k with
 | zero => simp [c8]
 | succ k ih =>
   calc
     _ ≤ 2*∑s∈faces L hL (k+1),c8 (level Q) k s :=
       Ph Q hK L hL hLT k (by omega)
     _ ≤ 2*(2^k * _) := Nat.mul_le_mul_left 2 (ih (by omega))
     _ = _ := by rw [pow_succ]; ac_rfl
end e6
end
section
open Set Finset
open scoped Classical
open Oriented ChainHomotopy dW Sparse
variable {V Y : Type*} [LinearOrder V]
def Rg (k : ℕ) (c : Degree Y k) : (Y →₀ ℂ) →ₗ[ℂ] Degree Y (k+1) where
 toFun b:=cone k b c
 map_add' a b:=by ext; simp only [Kq,map_add,add_mul,Submodule.coe_add]
 map_smul' r b:=by ext; simp only [Kq,map_smul,smul_mul_assoc,Submodule.coe_smul,RingHom.id_apply]
lemma Nu (k : ℕ) (y : Y) (v : Fin k → Y) :
   cone k (Finsupp.single y 1) (wedge k v)=wedge (k+1) (Fin.cons y v) := by
 apply Subtype.ext
 simp only [Kq,wedge,exteriorPower.ιMulti_apply_coe,ExteriorAlgebra.ιMulti_succ_apply,
   Fin.cons_zero,Matrix.vecTail,Function.comp_def,Fin.cons_succ]
lemma ME (k : ℕ) (s : Finset Y) (v : Fin k → Y) :
   cone k (g6 s) (wedge k v)=
     ∑y∈s,(s.card : ℂ)⁻¹ • wedge (k+1) (Fin.cons y v) := by
 change Rg k (wedge k v) (g6 s)=_
 rw [g6,map_sum]
 apply Finset.sum_congr rfl
 intro y _
 have he : Finsupp.single y (s.card : ℂ)⁻¹=(s.card : ℂ)⁻¹ • Finsupp.single y 1 := by simp
 rw [he,map_smul]
 exact congrArg ((s.card : ℂ)⁻¹ • ·) (Nu k y v)
lemma q8 (k : ℕ) (W s : Finset Y) (hs : s.Nonempty) (hsW : s⊆W)
   (ψ : Degree Y (k+1) →ₗ[ℂ] ℂ) (M : ℝ)
   (hM : ∀v : Fin (k+1) → Y,(∀i,v i∈W)→‖ψ (wedge (k+1) v)‖≤M)
   (v : Fin k → Y) (hv : ∀i,v i∈W) :
   ‖ψ (cone k (g6 s) (wedge k v))‖≤M := by
 rw [ME,map_sum]
 apply (norm_sum_le _ _).trans
 calc
   _ ≤ ∑_y∈s,(s.card : ℝ)⁻¹*M := by
     apply Finset.sum_le_sum
     intro y hy
     rw [map_smul,norm_smul,norm_inv,Complex.norm_natCast]
     apply mul_le_mul_of_nonneg_left (hM (Fin.cons y v) ?_) (inv_nonneg.mpr (Nat.cast_nonneg _))
     intro i
     exact Fin.cases (hsW hy) hv i
   _ = M := by
     rw [Finset.sum_const, nsmul_eq_mul, ←mul_assoc, mul_inv_cancel₀,one_mul]
     exact_mod_cast hs.card_pos.ne'
lemma LY (b : Finset V → Y →₀ ℂ) (ℓ : Finset V → ℕ)
   (P : Set (Finset V)) (hP : ∀s∈P,∀t⊆s,t.Nonempty→t∈P)
   (W : Finset Y)
   (hb : ∀s∈P,∃t : Finset Y,t.Nonempty ∧ t⊆W ∧ b s=g6 t)
   (M : ℝ) (_hM0 : 0≤M)
   (k : ℕ) (s : Set.powersetCard V (k+1)) (hs : s.val∈P)
   (ψ : Degree Y (k+1) →ₗ[ℂ] ℂ)
   (hM : ∀v : Fin (k+1) → Y,(∀i,v i∈W)→‖ψ (wedge (k+1) v)‖≤M) :
   ‖ψ (kS b ℓ k s)‖≤M*(c8 ℓ k s : ℝ) := by
 induction k with
 | zero =>
   rw [kS,c8]
   split_ifs with he
   · obtain ⟨t,ht,htW,hsb⟩:=hb s.val hs
     rw [mL,Fin.sum_univ_one]
     simp only [Fin.val_zero,pow_zero,one_smul]
     rw [gX,
       nD,hsb,Nat.cast_one,mul_one]
     exact q8 0 W t ht htW ψ M hM _ (fun i=>Fin.elim0 i)
   · simp only [map_zero,norm_zero,Nat.cast_zero,mul_zero,le_refl]
 | succ k ih =>
   rw [kS,c8]
   split_ifs with he
   · obtain ⟨t,ht,htW,hsb⟩:=hb s.val hs
     rw [map_sum,map_sum,Nat.cast_sum,Finset.mul_sum]
     apply (norm_sum_le _ _).trans
     apply Finset.sum_le_sum
     intro i _
     rw [map_smul,map_smul,norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
     apply ih (c9 s i)
       (hP s.val hs _ (Finset.erase_subset _ _)
         (Finset.card_pos.mp (by rw [(c9 s i).property]; omega)))
       (ψ.comp (cone (k+1) (b s.val)))
     intro v hv
     change ‖ψ (cone (k+1) (b s.val) (wedge (k+1) v))‖≤M
     rw [hsb]
     exact q8 (k+1) W t ht htW ψ M hM v hv
   · simpa only [map_zero,norm_zero,Nat.cast_zero,mul_zero] using (le_refl (0:ℝ))
end
open Set Finset
open scoped Classical
open Oriented ChainHomotopy dW Sparse Fundamental
variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [LinearOrder V]
variable {K : Geometry.SimplicialComplex ℝ V} {n : ℕ}
lemma JT (r : ℝ) : ‖(Real.sign r : ℂ)‖≤1 := by
 rcases Real.sign_apply_eq r with h|h|h <;> simp [h]
lemma K5 (Q : Cuts.f7 K n)
   (hK : ∀s∈K.faces,s.card≤n+1)
   (L : Geometry.SimplicialComplex ℝ V) (hL : L.faces.Finite)
   (hLT : L.faces⊆(Q.T 0).faces)
   (b : Finset V → Y →₀ ℂ)
   (heq : ∀s∈L.faces,∀t∈L.faces,t⊆s→
     e6.level Q t=e6.level Q s→b t=b s)
   (W : Finset Y) (hb : ∀s∈L.faces,∃t : Finset Y,t.Nonempty ∧ t⊆W ∧ b s=g6 t)
   (p : V → (Fin (n+1) → ℝ))
   (ψ : Degree Y (n+1) →ₗ[ℂ] ℂ) (M : ℝ) (hM0 : 0≤M)
   (hM : ∀v : Fin (n+1) → Y,(∀i,v i∈W)→‖ψ (wedge (n+1) v)‖≤M) :
   ‖ψ (fF b (n+1) (chain (faces L hL (n+1)) p))‖≤
     M*(2^n * ((faces L hL 1).filter (fun s=>e6.level Q s.val=0)).card : ℕ) := by
 have hcard s (hs : s∈L.faces) : s.card≤e6.level Q s+1 := by
   rw [e6.lW Q s (hLT hs)]
   exact Q.final_face_card_le_level hK ⟨s,hLT hs⟩
 have hmono s (hs : s∈L.faces) t (ht : t∈L.faces) (hts : t⊆s) :
     e6.level Q t≤e6.level Q s := by
   rw [e6.lW Q t (hLT ht),e6.lW Q s (hLT hs)]
   exact Q.faceLevel_mono ⟨t,hLT ht⟩ ⟨s,hLT hs⟩ hts
 calc
   _ ≤ ∑s∈faces L hL (n+1),‖ψ ((fF b (n+1))
       ((Real.sign (Matrix.det (fun i=>p (vertices s i))) : ℂ) • basis (n+1) s))‖ := by
     rw [chain,map_sum,map_sum]
     exact norm_sum_le _ _
   _ ≤ ∑s∈faces L hL (n+1),M*(c8 (e6.level Q) n s : ℝ) := by
     apply Finset.sum_le_sum
     intro s hs
     have hsf := (jo L hL _ s).mp hs
     have hl : e6.level Q s.val=n := by
       have hlow := hcard s.val hsf
       rw [s.property] at hlow
       have hhigh := Q.faceLevel_le ⟨s.val,hLT hsf⟩
       rw [←e6.lW Q s.val (hLT hsf)] at hhigh
       omega
     rw [map_smul,map_smul,norm_smul]
     apply (mul_le_of_le_one_left (norm_nonneg _) (JT _)).trans
     rw [JX b (e6.level Q) L.faces
       (fun s hs t hts ht=>L.down_closed hs hts ht) hcard hmono heq n s hsf hl]
     exact LY b (e6.level Q) L.faces
       (fun s hs t hts ht=>L.down_closed hs hts ht) W hb M hM0 n s hsf ψ hM
   _ = M*((∑s∈faces L hL (n+1),c8 (e6.level Q) n s : ℕ):ℝ) := by
     rw [Nat.cast_sum,Finset.mul_sum]
   _ ≤ _ := mul_le_mul_of_nonneg_left
     (by exact_mod_cast e6.Oz Q hK L hL hLT n le_rfl) hM0
end aE.dM
namespace aE.dM.e6
open Set Finset MeasureTheory
open scoped Classical
open Sparse Fundamental
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Geometry.SimplicialComplex ℝ V} {n : ℕ}
lemma Je (s : Set.powersetCard V 1) : s.val={Cuts.dN s.val} := by
 obtain ⟨z,hz⟩ := Finset.card_eq_one.mp s.property
 simp only [hz,Cuts.dN,Finset.card_singleton,Nat.cast_one,inv_one,Finset.sum_singleton,one_smul]
lemma Nk (Q : Cuts.f7 K n)
   (L : Geometry.SimplicialComplex ℝ V) (hL : L.faces.Finite)
   (hLT : L.faces⊆(Q.T 0).faces) (S : Set V) (hLS : L.space⊆S)
   (hfin : (Q.Z 0∩S).Finite) :
   ((faces L hL 1).filter (fun s=>level Q s.val=0)).card≤hfin.toFinset.card := by
 apply Finset.card_le_card_of_injOn (fun s=>Cuts.dN s.val)
 · intro s hs
   obtain ⟨hs,hl⟩ := Finset.mem_filter.mp hs
   have hsf := (jo L hL _ s).mp hs
   change Cuts.dN s.val∈hfin.toFinset
   rw [Set.Finite.mem_toFinset]
   refine ⟨?_,hLS (L.convexHull_subset_space hsf
     (Cuts.kq (L.nonempty_of_mem_faces hsf)))⟩
   rw [lW Q s.val (hLT hsf)] at hl
   exact hl ▸ Q.mean_mem_faceLevel ⟨s.val,hLT hsf⟩
 · intro s _ t _ he
   apply Subtype.ext
   dsimp only at he
   rw [Je s,Je t,he]
lemma Fj [MeasurableSpace V] [MeasurableSingletonClass V]
   (Q : Cuts.f7 K n)
   (L : Geometry.SimplicialComplex ℝ V) (hL : L.faces.Finite)
   (hLT : L.faces⊆(Q.T 0).faces) (S : Set V) (hLS : L.space⊆S)
   (hfin : (Q.Z 0∩S).Finite) :
   (((faces L hL 1).filter (fun s=>level Q s.val=0)).card : ℝ)≤
     (Measure.count (Q.Z 0∩S)).toReal := by
 rw [Measure.count_apply_finite _ hfin,ENNReal.toReal_natCast]
 exact_mod_cast Nk Q L hL hLT S hLS hfin
end aE.dM.e6
end
end OAI
end
section
namespace OAI
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
noncomputable section
namespace aE.Sparse
section
open Set Finset MeasureTheory
open scoped aE.Sparse Classical
open Oriented ChainHomotopy Fundamental dM iQ
variable {H Y X : Type*} [Group H] [MulAction H Y] [LinearOrder Y]
 [LinearOrder (Y →₀ ℝ)] [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ} {R : ℝ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (Q : aF.bF (H := H) (X := X)
 (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
 (aR.aW Γ hΓ K n) R n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
variable (hn : 0<n) (hR : 0≤R) (y₀ : Y)
local instance : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
local instance : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
lemma Fh (x : X) (v : Fin (n+1) → Y)
   (hs : Finset.univ.image v∈K.faces) (hv : Function.Injective v)
   (ψ : Degree Y (n+1) →ₗ[ℂ] ℂ) (M : ℝ) (hM0 : 0≤M)
   (hM : ∀w : Fin (n+1) → Y,(∀i,w i∈aR.kC Γ n R (Finset.univ.image v))→
     ‖ψ (wedge (n+1) w)‖≤M) :
   ‖ψ (cW Γ hΓ Q hK hn hR y₀ x (n+1) (wedge (n+1) v))‖≤
     M*(2^n : ℕ)*(Measure.count ((Q.pair 0).P.val x∩
       convexHull ℝ (aO (Finset.univ.image v) : Set (Y →₀ ℝ)))).toReal := by
 let s := Finset.univ.image v
 let L := dD ((Q.pair 0).T.val x) s
 have hfin : L.faces.Finite := f6 ((Q.pair 0).T.val x) s hs
 have hLT : L.faces⊆((Q.point x).T 0).faces := fun _ h=>h.1
 have hd : ∀s∈K.faces,s.card≤n+1 := by
   intro s hs
   obtain ⟨t,_,hst,hc,_⟩ := hK s hs
   exact (Finset.card_le_card hst).trans_eq hc
 have hdim : ∀s∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces,s.card≤n+1 := by
   rintro _ ⟨s,hs,rfl⟩
   exact Finset.card_image_le.trans (hd s hs)
 have hLspace := m8 ((Q.pair 0).T.val x) s hs
 have hsc : s.card=n+1 := by rw [Finset.card_image_of_injective _ hv,Finset.card_univ,Fintype.card_fin]
 have hzero := lU Q hd ⟨s,hs,hsc⟩ x
 have hbound := K5 (Q.point x) hdim L hfin hLT
   (g4 Γ hΓ Q hK hn hR y₀ x) (fun s hs t ht hts he=>by
     rw [e6.lW (Q.point x) t (hLT ht),
       e6.lW (Q.point x) s (hLT hs)] at he
     exact wX Γ hΓ Q hK hn hR y₀ x
       ⟨t,hLT ht⟩ ⟨s,hLT hs⟩ hts he)
   (aR.kC Γ n R s) (fun F hF=>by
     refine ⟨kQ Γ hΓ Q hK hn hR x ⟨F,hLT hF⟩,
       pD Γ hΓ Q hK hn hR x _,?_,?_⟩
     · intro y hy
       exact qZ Γ hΓ Q hK hn hR x ⟨F,hLT hF⟩ s
         ((convexHull_min hF.2 (convex_convexHull ℝ _))
           (Cuts.kq (L.nonempty_of_mem_faces hF)))
         ((lJ Γ hΓ Q hK hn hR x _ y).mp hy)
     · exact nV Γ hΓ Q hK hn hR y₀ x ⟨F,hLT hF⟩)
   (chart v) ψ M hM0 hM
 change ‖ψ (fF _ (n+1) (subdivision _ (n+1) (wedge (n+1) v)))‖≤_
 rw [n9,g9,dite_eq_left hs]
 apply hbound.trans
 rw [Nat.cast_mul,←mul_assoc]
 apply mul_le_mul_of_nonneg_left
   (e6.Fj (Q.point x) L hfin hLT _ hLspace.subset hzero)
   (mul_nonneg hM0 (Nat.cast_nonneg _))
end
open Set Finset MeasureTheory
open scoped aE.Sparse Classical
open Oriented ChainHomotopy Fundamental dM iQ
variable {H Y X : Type*} [Group H] [MulAction H Y] [LinearOrder Y]
 [LinearOrder (Y →₀ ℝ)] [TopologicalSpace X] [MulAction H X]
 [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ} {R : ℝ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (Q : aF.bF (H := H) (X := X)
 (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
 (aR.aW Γ hΓ K n) R n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
variable (hn : 0<n) (hR : 0≤R) (y₀ : Y)
variable (μ : Measure X) [IsProbabilityMeasure μ]
local instance : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
local instance : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
lemma C4 (v : Fin (n+1) → Y)
   (hs : Finset.univ.image v∈K.faces) (hv : Function.Injective v)
   (ψ : Degree Y (n+1) →ₗ[ℂ] ℂ) (M : ℝ) (hM0 : 0≤M)
   (hM : ∀w : Fin (n+1) → Y,(∀i,w i∈aR.kC Γ n R (Finset.univ.image v))→
     ‖ψ (wedge (n+1) w)‖≤M) :
   ‖ψ (eo Γ hΓ Q hK hn hR y₀ μ (n+1) (wedge (n+1) v))‖≤
     M*(2^n : ℕ)*(∫x,(Measure.count ((Q.pair 0).P.val x∩
       convexHull ℝ (aO (Finset.univ.image v) : Set (Y →₀ ℝ)))).toReal ∂μ) := by
 unfold eo
 rw [jA.kT]
 apply (jA.xB μ _).trans
 have hZ : IsLocallyConstant (fun x=>(Measure.count ((Q.pair 0).P.val x∩
     convexHull ℝ (aO (Finset.univ.image v) : Set (Y →₀ ℝ)))).toReal) :=
   ((Q.pair 0).P.localConstancy_inter (aO (Finset.univ.image v))
     ⟨_,hs,rfl⟩ _ subset_rfl).comp (fun A=>(Measure.count A).toReal)
 rw [← MeasureTheory.integral_const_mul]
 apply MeasureTheory.integral_mono
 · exact SimpleFunc.integrable_of_isFiniteMeasure _ |>.norm
 · exact (jA.gC _ hZ).integrable_of_isFiniteMeasure.const_mul _
 · intro x
   exact Fh Γ hΓ Q hK hn hR y₀ x v hs hv ψ M hM0 hM
end aE.Sparse
namespace aE.dM
open Set Finset
open scoped Classical
open Oriented ChainHomotopy
lemma Nl {I : Type*} [Finite I] (f : I → ℂ) :
   ∃M : ℝ,0≤M ∧ ∀i,‖f i‖≤M := by
 let _ := Fintype.ofFinite I
 refine ⟨∑i,‖f i‖,Finset.sum_nonneg (fun _ _=>norm_nonneg _),?_⟩
 intro i
 exact Finset.single_le_sum (fun _ _=>norm_nonneg _) (Finset.mem_univ i)
lemma CZ {Y : Type*} (k : ℕ) (W : Finset Y)
   (ψ : Degree Y k →ₗ[ℂ] ℂ) :
   ∃M : ℝ,0≤M ∧ ∀v : Fin k → Y,(∀i,v i∈W)→‖ψ (wedge k v)‖≤M := by
 let f : (Fin k → {y // y∈W}) → ℂ := fun v=>ψ (wedge k (fun i=>(v i).val))
 obtain ⟨M,hM,h⟩ := Nl f
 refine ⟨M,hM,?_⟩
 intro v hv
 exact h (fun i=>⟨v i,hv i⟩)
end aE.dM
namespace aE.Sparse
open Set Finset MeasureTheory
open scoped aE.Sparse Classical
open Oriented ChainHomotopy Fundamental dM iQ aR
variable {H Y X : Type*} [Group H] [MulAction H Y] [LinearOrder Y]
 [LinearOrder (Y →₀ ℝ)] [TopologicalSpace X] [MulAction H X]
 [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ} {R : ℝ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
variable (hn : 0<n) (hR : 0≤R) (y₀ : Y)
variable (μ : Measure X) [IsProbabilityMeasure μ]
local instance : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
local instance : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
lemma M5 (C : aP K n → ℝ) (hC : ∀σ,0≤C σ)
   (ψ : Degree Y (n+1) →ₗ[ℂ] ℂ) (c : Degree Y (n+1))
   (hc : c∈(b9 K).chains (n+1)) :
   ∃B : ℝ,0≤B ∧ ∀ε : ℝ,0<ε →
     ∀Q : aF.bF (H := H) (X := X)
       (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
       (aW Γ hΓ K n) R n,
     (∀σ : aP K n,(∫x,(Measure.count ((Q.pair 0).P.val x∩
       convexHull ℝ (aO σ.val : Set (Y →₀ ℝ)))).toReal ∂μ)≤C σ*ε) →
     ‖ψ (eo Γ hΓ Q hK hn hR y₀ μ (n+1) c)‖≤B*ε := by
 induction hc using Submodule.span_induction with
 | mem c hc =>
   obtain ⟨v,hv,rfl⟩ := hc
   by_cases hinj : Function.Injective v
   · have hs : Finset.univ.image v∈K.faces := by
       rcases hv with hv|hv
       · exact False.elim ((Finset.image_nonempty.mpr Finset.univ_nonempty).ne_empty hv)
       · exact hv
     have hsc : (Finset.univ.image v).card=n+1 := by
       rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]
     let σ : aP K n := ⟨Finset.univ.image v,hs,hsc⟩
     obtain ⟨M,hM0,hM⟩ := CZ (n+1) (kC Γ n R σ.val) ψ
     refine ⟨M*(2^n : ℕ)*C σ,mul_nonneg (mul_nonneg hM0 (Nat.cast_nonneg _)) (hC σ),?_⟩
     intro ε _ Q hQ
     apply (C4 Γ hΓ Q hK hn hR y₀ μ v hs hinj ψ M hM0 hM).trans
     calc
       _ ≤ M*(2^n : ℕ)*(C σ*ε) := mul_le_mul_of_nonneg_left (hQ σ)
         (mul_nonneg hM0 (Nat.cast_nonneg _))
       _ = _ := by ring
   · refine ⟨0,le_rfl,?_⟩
     intro ε _ Q _
     rw [g7 _ hinj,map_zero,map_zero,norm_zero,zero_mul]
 | zero =>
   refine ⟨0,le_rfl,?_⟩
   intro ε _ Q _
   simp only [map_zero,norm_zero,zero_mul,le_refl]
 | add a b _ _ ha hb =>
   obtain ⟨A,hA,hA'⟩ := ha
   obtain ⟨B,hB,hB'⟩ := hb
   refine ⟨A+B,add_nonneg hA hB,?_⟩
   intro ε hε Q hQ
   rw [map_add,map_add,add_mul]
   exact (norm_add_le _ _).trans (add_le_add (hA' ε hε Q hQ) (hB' ε hε Q hQ))
 | smul r a _ ha =>
   obtain ⟨A,hA,hA'⟩ := ha
   refine ⟨‖r‖*A,mul_nonneg (norm_nonneg _) hA,?_⟩
   intro ε hε Q hQ
   rw [map_smul,map_smul,norm_smul,mul_assoc]
   exact mul_le_mul_of_nonneg_left (hA' ε hε Q hQ) (norm_nonneg _)
include hK hn hR y₀ in
lemma D5
   (hInv : (b9 K).IsInvariant (H := H))
   (hμ : ∀h : H,MeasurePreserving (fun x : X=>h • x) μ μ)
   (C : aP K n → ℝ) (hC : ∀σ,0≤C σ)
   (hzero : ∀ε : ℝ,0<ε → ∃Q : aF.bF (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
     (aW Γ hΓ K n) R n,
     ∀σ : aP K n,(∫x,(Measure.count ((Q.pair 0).P.val x∩
       convexHull ℝ (aO σ.val : Set (Y →₀ ℝ)))).toReal ∂μ)≤C σ*ε)
   (ψ : Degree Y (n+1) →ₗ[ℂ] ℂ)
   (hψ : ∀(h : H) c,ψ (relabel (n+1) (fun y=>h • y) c)=ψ c)
   (hψd : ∀c,ψ (d (n+1) c)=0)
   (c : (b9 K).chains (n+1))
   (hc : (⟨d n c,(b9 K).d_mem n c.property⟩ :
     (b9 K).chains n)∈(b9 K).relations hInv n) : ψ c=0 := by
 obtain ⟨B,hB,hbound⟩ := M5 (H := H) Γ hΓ hK hn hR y₀ μ C hC ψ c c.property
 apply norm_eq_zero.mp
 apply le_antisymm _ (norm_nonneg _)
 by_contra hh
 have hp : 0<‖ψ c‖ := lt_of_not_ge hh
 let ε := ‖ψ c‖/(2*(B+1))
 have hε : 0<ε := div_pos hp (by positivity)
 obtain ⟨Q,hQ⟩ := hzero ε hε
 have hb := hbound ε hε Q hQ
 rw [v9 Γ hΓ Q hK hn hR y₀ μ hInv hμ n ψ hψ hψd c hc] at hb
 have he : ε*(2*(B+1))=‖ψ c‖ := div_mul_cancel₀ _ (by positivity)
 nlinarith
end aE.Sparse
namespace aE.Sparse.aR
section
open Set Finset MeasureTheory
open scoped aE.Sparse Classical ENNReal
open Oriented ChainHomotopy
variable {H Y X : Type*} [Group H] [MulAction H Y] [LinearOrder Y]
 [LinearOrder (Y →₀ ℝ)] [Countable Y] [Countable H] [IsCancelSMul H Y]
 [TopologicalSpace X] [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
 [MulAction H X] [ContinuousConstSMul H X] [IsCancelSMul H X]
 [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)]
local instance : MulAction H (aP K n) := e5 K n hact.out
local instance : Countable (aP K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : aP K n) : Finite (MulAction.stabilizer H σ) :=
 d9 K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (aP K n))]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hΓaut : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
variable (hi : ∀ h : H,@Isometry Y Y (bC Γ hΓ).toPseudoEMetricSpace
 (bC Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
omit [LinearOrder (Y →₀ ℝ)] [Countable Y] [Countable H] [IsCancelSMul H Y] in
lemma j3 : (b9 K).IsInvariant (H := H) := by
 intro h s hs
 rcases hs with rfl|hs
 · exact Set.mem_insert_iff.mpr (Or.inl (by simp))
 · apply Set.mem_insert_of_mem
   have hh := hact.out h s hs
   rw [Finset.map_eq_image] at hh
   exact hh
include hi hn hK hΓaut in
theorem N6 (μ : Measure X) [IsProbabilityMeasure μ]
   (hμ : ∀ h : H,MeasurePreserving (fun x : X=>h•x) μ μ)
   (D : ℕ) (hD : 2≤D) (hdeg : ∀ v,Fintype.card (Γ.neighborSet v)≤D)
   (hlarge : lG D≤n)
   (F : Finset (Finset Y)) (hF : ∀ s∈F,s∈K.faces)
   (hrep : ∀ s∈K.faces,∃ h : H,∃ τ∈F,s=τ.map (MulAction.toPerm h).toEmbedding)
   (y₀ : Y) (ψ : Degree Y (n+1) →ₗ[ℂ] ℂ)
   (hψ : ∀(h : H) c,ψ (relabel (n+1) (fun y=>h • y) c)=ψ c)
   (hψd : ∀c,ψ (d (n+1) c)=0)
   (c : (b9 K).chains (n+1))
   (hc : (⟨d n c,(b9 K).d_mem n c.property⟩ :
     (b9 K).chains n)∈(b9 K).relations (j3 (H := H)) n) :
   ψ c=0 := by
 obtain ⟨C,hC,hzero⟩ := Cz Γ hΓ hΓaut hi hn hK μ hμ D hD hdeg hlarge F hF hrep
 exact D5 Γ hΓ hK hn (by positivity) y₀ μ
   (j3 (H := H)) hμ C hC hzero ψ hψ hψd c hc
end
open scoped Classical
lemma Bh {H Y : Type*} [Group H] [MulAction H Y]
   (Γ : SimpleGraph Y) (hΓ : Γ.Connected)
   (hAut : ∀(h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v) (h : H) :
   @Isometry Y Y (bC Γ hΓ).toPseudoEMetricSpace
     (bC Γ hΓ).toPseudoEMetricSpace (fun y=>h•y) := by
 let _ := bC Γ hΓ
 have hle (h : H) (u v : Y) : Γ.dist (h•u) (h•v)≤Γ.dist u v := by
   let f : Γ →g Γ := ⟨fun y=>h•y,fun ha=>(hAut h _ _).mpr ha⟩
   obtain ⟨p,hp⟩ := hΓ.exists_walk_length_eq_dist u v
   calc _ ≤ (p.map f).length := SimpleGraph.dist_le _
        _ = _ := by rw [SimpleGraph.Walk.length_map,hp]
 apply Isometry.of_dist_eq
 intro u v
 change (Γ.dist (h•u) (h•v) : ℝ)=(Γ.dist u v : ℝ)
 congr 1
 apply le_antisymm (hle h u v)
 simpa only [inv_smul_smul] using hle h⁻¹ (h•u) (h•v)
end aE.Sparse.aR
end
end OAI
end
namespace OAI
namespace aE.Sparse.aR
open Set Finset MeasureTheory
open scoped Classical
open Oriented ChainHomotopy
theorem Ra : OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1.H1 := by
 unfold OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1.H1
 intro D n hD hn H Y X _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ hμ1 hμ Γ hΓ hfin hΓaut K hKinv hK hFr ψ hψ hψd c r hc hr hcr
 haveI := hμ1
 obtain ⟨F,hFr⟩ := hFr
 have hact : ∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces := by
  intro h s hs
  convert hKinv h s hs using 1
  ext y
  simp
 haveI : Γ.LocallyFinite := fun v=>(hfin v).1.fintype
 obtain ⟨y₀⟩ := hΓ.nonempty
 letI : LinearOrder Y := linearOrderOfSTO WellOrderingRel
 letI : LinearOrder (Y →₀ ℝ) := linearOrderOfSTO WellOrderingRel
 haveI : Fact (∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces) := ⟨hact⟩
 letI := e5 K n hact
 haveI : Finite (MulAction.orbitRel.Quotient H (aP K n)) := by
  refine Finite.of_surjective (fun t : ↥(F.filter fun τ=>τ∈K.faces ∧ τ.card=n+1)=>
   (Quotient.mk _ ⟨t.1,(Finset.mem_filter.mp t.2).2⟩ :
    MulAction.orbitRel.Quotient H (aP K n))) ?_
  intro q
  induction q using Quotient.inductionOn with | _ σ =>
   obtain ⟨h,τ,hτF,hτK,hst⟩ := hFr σ.val σ.property.1
   have hτc : τ.card=n+1 := by
    rw [←σ.property.2,hst,Finset.card_image_of_injective _ (MulAction.injective h)]
   refine ⟨⟨τ,Finset.mem_filter.mpr ⟨hτF,hτK,hτc⟩⟩,Quotient.sound ?_⟩
   refine MulAction.mem_orbit_iff.mpr ⟨h⁻¹,Subtype.ext ?_⟩
   change h⁻¹ • σ.val=τ
   ext y
   simp [Finset.mem_smul_finset,hst]
 have hn0 : 0<n := lt_of_lt_of_le (by positivity) hn
 have hmem : ∀ (m : ℕ) (v : Fin m → Y),Finset.univ.image v∈insert ∅ K.faces →
   wedge m v∈(b9 K).chains m := by
  intro m v hv
  refine Submodule.subset_span ⟨v,?_,rfl⟩
  show _∈insert ∅ K.faces
  convert hv
 have hψd' : ∀ x,ψ (d (n+1) x)=0 := by
  have h0 : ψ.comp (d (n+1))=0 := by
   apply iF
   intro w
   rw [LinearMap.comp_apply,uj,map_sum,LinearMap.zero_apply]
   simp only [map_smul,smul_eq_mul]
   exact hψd w
  exact fun x=>LinearMap.congr_fun h0 x
 let x : Degree Y (n+1) := c.sum fun v a=>a • wedge (n+1) v
 have hxmem : x∈(b9 K).chains (n+1) := by
  apply Submodule.finsuppSum_mem
  intro v hv
  apply Submodule.smul_mem
  apply hmem
  convert Set.mem_insert_of_mem ∅ (hc v (Finsupp.mem_support_iff.mpr hv))
 have hd : d n x=r.sum fun p a=>a • (wedge n (fun j=>p.1 • p.2 j)-wedge n p.2) := by
  simp only [x,map_finsuppSum,map_smul,uj]
  exact hcr
 let C := (b9 K).chains n
 let g : H × (Fin n → Y) → C := fun p=>
  if hp : Finset.univ.image p.2∈insert ∅ K.faces then
   ⟨relabel n (fun y=>p.1 • y) (wedge n p.2),
    (b9 K).Gv (j3 (H := H)) n p.1 (hmem n p.2 hp)⟩-
    ⟨wedge n p.2,hmem n p.2 hp⟩
  else 0
 have key : (⟨d n x,(b9 K).d_mem n hxmem⟩ : C)=r.sum fun p a=>a • g p := by
  apply Subtype.ext
  change d n x=C.subtype (r.sum fun p a=>a • g p)
  rw [map_finsuppSum,hd]
  apply Finsupp.sum_congr
  intro p hp
  have hp' : Finset.univ.image p.2∈insert ∅ K.faces := by convert hr p hp
  simp only [g,dif_pos hp',map_smul,map_sub,Submodule.subtype_apply,jw]
  rfl
 have hrel : (⟨d n x,(b9 K).d_mem n hxmem⟩ : C)∈
   (b9 K).relations (j3 (H := H)) n := by
  rw [key]
  apply Submodule.finsuppSum_mem
  intro p _
  apply Submodule.smul_mem
  by_cases hp : Finset.univ.image p.2∈insert ∅ K.faces
  · simp only [g,dif_pos hp]
    exact Submodule.subset_span ⟨(p.1,⟨wedge n p.2,hmem n p.2 hp⟩),rfl⟩
  · simp only [g,dif_neg hp]
    exact Submodule.zero_mem _
 exact N6 (H := H) (X := X) (K := K) (n := n) Γ hΓ hΓaut
  (Bh Γ hΓ hΓaut) hn0 hK μ hμ D hD
  (fun v=>by rw [Fintype.card_eq_nat_card,Nat.card_coe_set_eq]; exact (hfin v).2) hn
  (F.filter (·∈K.faces)) (fun s hs=>(Finset.mem_filter.mp hs).2)
  (fun s hs=>by
   obtain ⟨h,τ,hτF,hτK,hst⟩ := hFr s hs
   refine ⟨h,τ,Finset.mem_filter.mpr ⟨hτF,hτK⟩,?_⟩
   subst hst
   ext y
   simp)
  y₀ ψ (fun h c=>hψ h c) hψd' ⟨x,hxmem⟩ hrel
end aE.Sparse.aR
end OAI
theorem OMA.solution : OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1.H1 :=
 OAI.aE.Sparse.aR.Ra
