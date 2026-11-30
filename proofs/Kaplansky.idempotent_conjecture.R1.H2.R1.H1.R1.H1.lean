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
lemma R8 (α : M →ₗ[R] R) (x : ExteriorAlgebra R M) :
   contraction α (contraction α x) = 0 :=
 CliffordAlgebra.contractLeft_contractLeft α x
@[simp] lemma V7 (α : M →ₗ[R] R) :
   contraction α (1 : ExteriorAlgebra R M) = 0 :=
 CliffordAlgebra.contractLeft_one _ α
lemma q9 (α : M →ₗ[R] R) (v : M) (x : ExteriorAlgebra R M) :
   contraction α (ExteriorAlgebra.ι R v * x) =
     α v • x - ExteriorAlgebra.ι R v * contraction α x :=
 CliffordAlgebra.contractLeft_ι_mul α v x
lemma U7 (α : M →ₗ[R] R) {v : M} (hv : α v = 1)
   (x : ExteriorAlgebra R M) :
   contraction α (ExteriorAlgebra.ι R v * x) +
     ExteriorAlgebra.ι R v * contraction α x = x := by
 rw [q9, hv, one_smul, sub_add_cancel]
lemma V0 (α : M →ₗ[R] R) (β : N →ₗ[R] R) (f : M →ₗ[R] N)
   (hf : ∀ v, β (f v) = α v) (x : ExteriorAlgebra R M) :
   contraction β (ExteriorAlgebra.map f x) =
     ExteriorAlgebra.map f (contraction α x) := by
 induction x using CliffordAlgebra.left_induction with
 | algebraMap r => simp [contraction, AlgHom.commutes]
 | add x y hx hy => simp only [map_add, hx, hy]
 | ι_mul x v hx =>
   change contraction β (ExteriorAlgebra.map f (ExteriorAlgebra.ι R v * x)) = _
   rw [map_mul, ExteriorAlgebra.map_apply_ι, q9, q9,
     hf, hx, map_sub, map_smul, map_mul, ExteriorAlgebra.map_apply_ι]
lemma nC (α : M →ₗ[R] R) {n : ℕ} (v : Fin (n+1) → M) :
   contraction α (ExteriorAlgebra.ιMulti R (n+1) v) =
     α (v 0) • ExteriorAlgebra.ιMulti R n (fun i => v i.succ) -
       ExteriorAlgebra.ι R (v 0) *
         contraction α (ExteriorAlgebra.ιMulti R n (fun i => v i.succ)) := by
 rw [ExteriorAlgebra.ιMulti_succ_apply, q9]
 rfl
lemma SN (α : M →ₗ[R] R) (n : ℕ) (v : Fin (n+1) → M) :
   contraction α (ExteriorAlgebra.ιMulti R (n+1) v) =
     ∑ i : Fin (n+1), ((-1 : R)^i.val * α (v i)) •
       ExteriorAlgebra.ιMulti R n (fun j => v (i.succAbove j)) := by
 induction n with
 | zero =>
   rw [nC]
   simp
 | succ n ih =>
   rw [nC, ih]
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
lemma Dj (α : M →ₗ[R] R) (n : ℕ)
   {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^(n+1) M) :
   contraction α x ∈ ⋀[R]^n M := by
 rw [← ExteriorAlgebra.ιMulti_span_fixedDegree R (n+1)] at hx
 induction hx using Submodule.span_induction with
 | mem x hx =>
   obtain ⟨v, rfl⟩ := hx
   induction n with
   | zero =>
     rw [nC]
     simp only [ExteriorAlgebra.ιMulti_zero_apply, V7, mul_zero, sub_zero]
     exact Submodule.smul_mem _ _ (by simp [ExteriorAlgebra.exteriorPower])
   | succ n ih =>
     rw [nC]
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
@[simp] lemma QX (y : Y) (c : ℂ) :
   augmentation Y (Finsupp.single y c) = c := by
 simp [augmentation]
lemma Wd (x : Algebra Y) : boundary Y (boundary Y x) = 0 :=
 R8 _ x
end Chains
namespace Oriented
open scoped BigOperators
variable {Y A : Type*} [AddCommGroup A] [Module ℂ A]
abbrev Degree (Y : Type*) (n : ℕ) := ⋀[ℂ]^n (Y →₀ ℂ)
def wedge (n : ℕ) (v : Fin n → Y) : Degree Y n :=
 exteriorPower.ιMulti ℂ n (fun i => Finsupp.single (v i) 1)
lemma Cj (n : ℕ) (v : Fin n → Y) (σ : Equiv.Perm (Fin n)) :
   wedge n (v ∘ σ) = Equiv.Perm.sign σ • wedge n v :=
 by simpa only [wedge, Function.comp_def] using
   (exteriorPower.ιMulti ℂ n).map_perm (fun i => Finsupp.single (v i) 1) σ
lemma iQ (n : ℕ) {v : Fin n → Y}
   (hv : ¬ Function.Injective v) : wedge n v = 0 := by
 apply (exteriorPower.ιMulti ℂ n).map_eq_zero_of_not_injective
 intro h
 exact hv fun i j hij => h (by simpa only using congrArg (fun y => Finsupp.single y (1 : ℂ)) hij)
structure jO (Y : Type*) (n : ℕ) (A : Type*) [AddCommGroup A] where
 toFun : (Fin n → Y) → A
 perm : ∀ v (σ : Equiv.Perm (Fin n)), toFun (v ∘ σ) = Equiv.Perm.sign σ • toFun v
 zero : ∀ v, ¬ Function.Injective v → toFun v = 0
instance {n : ℕ} : CoeFun (jO Y n A) (fun _ => (Fin n → Y) → A) :=
 ⟨jO.toFun⟩
variable [LinearOrder Y]
abbrev basis (n : ℕ) : Module.Basis (Set.powersetCard Y n) ℂ (Degree Y n) :=
 (Finsupp.basisSingleOne : Module.Basis Y ℂ (Y →₀ ℂ)).exteriorPower n
lemma jo (n : ℕ) (s : Set.powersetCard Y n) :
   basis n s = wedge n (Set.powersetCard.ofFinEmbEquiv.symm s) := by
 rw [exteriorPower.basis_apply]
 rfl
lemma E5 {n : ℕ} (v : Fin n → Y) (hv : Function.Injective v) :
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
def jO.lift {n : ℕ} (f : jO Y n A) : Degree Y n →ₗ[ℂ] A :=
 (basis n).constr ℂ fun s => f (Set.powersetCard.ofFinEmbEquiv.symm s)
@[simp] lemma jO.JQ {n : ℕ} (f : jO Y n A)
   (v : Fin n → Y) : f.lift (wedge n v) = f v := by
 classical
 by_cases hv : Function.Injective v
 · obtain ⟨s, σ, rfl⟩ := E5 v hv
   rw [Cj, f.perm, ← jo]
   simp only [Units.smul_def, map_zsmul, jO.lift, Module.Basis.constr_basis]
 · rw [iQ n hv, map_zero, f.zero v hv]
lemma jQ {n : ℕ} {f g : Degree Y n →ₗ[ℂ] A}
   (h : ∀ v, f (wedge n v) = g (wedge n v)) : f = g := by
 apply (basis n).ext
 intro s
 rw [jo]
 exact h _
lemma UK (n : ℕ) :
   Submodule.span ℂ (Set.range (wedge (Y := Y) n)) = ⊤ := by
 apply top_unique
 rw [← (basis n).span_eq]
 apply Submodule.span_mono
 rintro _ ⟨s, rfl⟩
 exact ⟨_, (jo n s).symm⟩
end Oriented
namespace ChainHomotopy
open scoped BigOperators
open Oriented
variable {Y : Type*}
def average (n : ℕ) (v : Fin n → Y) : Y →₀ ℂ :=
 (n : ℂ)⁻¹ • ∑ i, Finsupp.single (v i) 1
lemma W5 (n : ℕ) (v : Fin n → Y) (σ : Equiv.Perm (Fin n)) :
   average n (v ∘ σ) = average n v := by
 unfold average
 congr 1
 exact Equiv.sum_comp σ (fun y => Finsupp.single (v y) (1 : ℂ))
lemma Qj {n : ℕ} (hn : n ≠ 0) (v : Fin n → Y) :
   Chains.augmentation Y (average n v) = 1 := by
 simp [average, Nat.cast_ne_zero.mpr hn]
def cone (n : ℕ) (v : Y →₀ ℂ) : Degree Y n →ₗ[ℂ] Degree Y (n+1) where
 toFun x := ⟨ExteriorAlgebra.ι ℂ v * x, by
   change _ ∈ (ExteriorAlgebra.ι ℂ).range ^ (n+1)
   rw [pow_succ']
   exact Submodule.mul_mem_mul (LinearMap.mem_range.mpr ⟨v, rfl⟩) x.property⟩
 map_add' a b := by ext; exact mul_add _ _ _
 map_smul' a x := by ext; exact mul_smul_comm _ _ _
@[simp] lemma Qb (n : ℕ) (v : Y →₀ ℂ) (x : Degree Y n) :
   (cone n v x : Chains.Algebra Y) = ExteriorAlgebra.ι ℂ v * x := rfl
def d (n : ℕ) : Degree Y (n+1) →ₗ[ℂ] Degree Y n :=
 ((Chains.boundary Y).comp (Degree Y (n+1)).subtype).codRestrict _ fun x =>
   Chains.Dj (Chains.augmentation Y) n x.property
@[simp] lemma XQ (n : ℕ) (x : Degree Y (n+1)) :
   (d n x : Chains.Algebra Y) = Chains.boundary Y x := rfl
lemma W9 (n : ℕ) (x : Degree Y (n+2)) : d n (d (n+1) x) = 0 := by
 ext
 exact Chains.Wd _ _
lemma Ky (n : ℕ) (v : Y →₀ ℂ) (hv : Chains.augmentation Y v = 1)
   (x : Degree Y n) (hx : Chains.boundary Y x = 0) :
   d n (cone n v x) = x := by
 ext
 change Chains.boundary Y (ExteriorAlgebra.ι ℂ v * (x : Chains.Algebra Y)) = _
 have he : Chains.boundary Y (ExteriorAlgebra.ι ℂ v * (x : Chains.Algebra Y)) +
     ExteriorAlgebra.ι ℂ v * Chains.boundary Y x = (x : Chains.Algebra Y) :=
   Chains.U7 (Chains.augmentation Y) hv (x : Chains.Algebra Y)
 simpa only [hx, mul_zero, add_zero] using he
def SH {n : ℕ} (r : Degree Y n →ₗ[ℂ] Degree Y n) :
   jO Y n (Degree Y (n+1)) where
 toFun v := cone n (average n v) (r (wedge n v))
 perm v σ := by
   rw [W5, Cj]
   simp only [Units.smul_def, map_zsmul]
 zero v hv := by
   rw [iQ n hv, map_zero, map_zero]
variable [LinearOrder Y]
def coneLift {n : ℕ} (r : Degree Y n →ₗ[ℂ] Degree Y n) :
   Degree Y n →ₗ[ℂ] Degree Y (n+1) := (SH r).lift
@[simp] lemma Pe {n : ℕ} (r : Degree Y n →ₗ[ℂ] Degree Y n)
   (v : Fin n → Y) :
   coneLift r (wedge n v) = cone n (average n v) (r (wedge n v)) :=
 (SH r).JQ v
omit [LinearOrder Y] in
lemma z8 (n : ℕ) (v : Fin (n+1) → Y) :
   d n (wedge (n+1) v) =
     ∑ i : Fin (n+1), (-1 : ℂ)^i.val • wedge n (fun j => v (i.succAbove j)) := by
 apply Subtype.ext
 change Chains.boundary Y (ExteriorAlgebra.ιMulti ℂ (n+1)
     (fun i => Finsupp.single (v i) 1)) = _
 rw [Chains.boundary, Chains.SN]
 simp only [Chains.QX, mul_one, Submodule.coe_sum,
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
namespace f7
section
open scoped BigOperators
open Oriented ChainHomotopy
variable {V : Type*} [LinearOrder V]
abbrev vertices {n : ℕ} (s : Set.powersetCard V n) : Fin n ↪o V :=
 Set.powersetCard.ofFinEmbEquiv.symm s
lemma l6 {n : ℕ} (s : Set.powersetCard V n) (i : Fin n) : vertices s i ∈ s.val :=
 Finset.orderEmbOfFin_mem s.val s.property i
lemma oZ {n : ℕ} (s : Set.powersetCard V n) : Set.range (vertices s) = s.val :=
 Finset.range_orderEmbOfFin s.val s.property
def e5 {n : ℕ} (s : Set.powersetCard V (n+1)) (i : Fin (n+1)) :
   Set.powersetCard V n :=
 ⟨s.val.erase (vertices s i), by simp [Finset.card_erase_of_mem (l6 s i)]⟩
@[simp] lemma WM {n : ℕ} (s : Set.powersetCard V (n+1)) (i : Fin (n+1)) :
   (e5 s i).val = s.val.erase (vertices s i) := rfl
lemma F9 {n : ℕ} (s : Set.powersetCard V (n+1)) (i : Fin (n+1)) :
   vertices (e5 s i) = i.succAboveOrderEmb.comp (vertices s) := by
 symm
 apply Finset.orderEmbOfFin_unique' (e5 s i).property
 intro j
 apply Finset.mem_erase.mpr
 exact ⟨fun h => Fin.succAbove_ne i j ((vertices s).injective h),l6 s _⟩
lemma Ow (n : ℕ) (s : Set.powersetCard V (n+1)) :
   d n (basis (Y := V) (n+1) s) =
     ∑ i : Fin (n+1), (-1 : ℂ)^i.val • basis n (e5 s i) := by
 rw [jo,z8]
 apply Finset.sum_congr rfl
 intro i _
 rw [jo]
 congr 2
 exact congrArg (fun e : Fin n ↪o V => (e : Fin n → V)) (F9 s i).symm
lemma Io (n : ℕ) (s : Set.powersetCard V (n+1))
   (t : Set.powersetCard V n) :
   (basis n).repr (d n (basis (Y := V) (n+1) s)) t =
     ∑ i : Fin (n+1), if e5 s i = t then (-1 : ℂ)^i.val else 0 := by
 simp only [Ow,map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,
   Module.Basis.repr_self,Finsupp.single_apply,smul_eq_mul]
 apply Finset.sum_congr rfl
 intro i _
 split_ifs <;> simp_all
end
open scoped BigOperators
open Oriented ChainHomotopy
variable {V : Type*} [LinearOrder V] {n : ℕ}
lemma zA (s : Set.powersetCard V (n+1)) (i : Fin (n+1)) :
   insert (vertices s i) (e5 s i).val = s.val :=
 Finset.insert_erase (l6 s i)
lemma WJ (s : Set.powersetCard V (n+1)) (i : Fin (n+1)) :
   vertices s i ∉ (e5 s i).val := Finset.notMem_erase _ _
lemma Kk (t : Set.powersetCard V n)
   {a b : Set.powersetCard V (n+1) × Fin (n+1)}
   (ha : e5 a.1 a.2 = t) (hb : e5 b.1 b.2 = t)
   (he : vertices a.1 a.2 = vertices b.1 b.2) : a = b := by
 have hs : a.1 = b.1 := by
   apply Subtype.ext
   rw [← zA a.1 a.2,← zA b.1 b.2,ha,hb,he]
 apply Prod.ext hs
 exact (vertices b.1).injective (by simpa only [hs] using he)
def lN (F : Finset (Set.powersetCard V (n+1))) (t : Set.powersetCard V n) :
   Finset (Set.powersetCard V (n+1) × Fin (n+1)) :=
 (F ×ˢ Finset.univ).filter fun p => e5 p.1 p.2 = t
def R6 (F : Finset (Set.powersetCard V (n+1))) (t : Set.powersetCard V n) : Finset V :=
 (lN F t).image fun p => vertices p.1 p.2
lemma Wb (F : Finset (Set.powersetCard V (n+1))) (t : Set.powersetCard V n) (u : V) :
   u ∈ R6 F t ↔ u ∉ t.val ∧ ∃ s ∈ F, s.val = insert u t.val := by
 constructor
 · intro h
   obtain ⟨⟨s,i⟩,hp,rfl⟩ := Finset.mem_image.mp h
   obtain ⟨hp,ht⟩ := Finset.mem_filter.mp hp
   have hs := (Finset.mem_product.mp hp).1
   refine ⟨ht ▸ WJ s i,s,hs,?_⟩
   rw [← zA s i,ht]
 · rintro ⟨hu,s,hs,he⟩
   have hus : u ∈ s.val := he ▸ Finset.mem_insert_self _ _
   obtain ⟨i,rfl⟩ := (show u ∈ Set.range (vertices s) from (oZ s).symm ▸ hus)
   apply Finset.mem_image.mpr
   refine ⟨(s,i),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs,Finset.mem_univ _⟩,?_⟩,rfl⟩
   apply Subtype.ext
   simp only [WM,he,Finset.erase_insert hu]
lemma Tj (F : Finset (Set.powersetCard V (n+1))) (t : Set.powersetCard V n)
   {A : Type*} [AddCommMonoid A] (f : V → A) :
   ∑ p ∈ lN F t, f (vertices p.1 p.2) = ∑ u ∈ R6 F t, f u := by
 symm
 apply Finset.sum_image
 intro a ha b hb he
 exact Kk t (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 he
lemma K4 (F : Finset (Set.powersetCard V (n+1)))
   (w : Set.powersetCard V (n+1) → ℂ) (t : Set.powersetCard V n) :
   (basis n).repr (d n (∑ s ∈ F, w s • basis (n+1) s)) t =
     ∑ p ∈ lN F t, w p.1 * (-1 : ℂ)^p.2.val := by
 simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,
   Io,Finset.mul_sum]
 rw [lN,Finset.sum_filter,Finset.sum_product]
 apply Finset.sum_congr rfl
 intro s _
 apply Finset.sum_congr rfl
 intro i _
 split_ifs <;> simp
end f7
namespace Sparse.Orientation
section
open scoped BigOperators
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
def m7 (n : ℕ) (v : Fin n → (Fin (n+1) → ℝ)) : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ :=
 { toFun := fun x => Matrix.detRowAlternating.curryLeft x v
   map_add' := fun x y => by simp
   map_smul' := fun c x => by simp }
@[simp] lemma A8 (n : ℕ) (v : Fin n → (Fin (n+1) → ℝ))
   (x : Fin (n+1) → ℝ) : m7 n v x = Matrix.det (Fin.cons x v) := rfl
lemma Kd (n : ℕ) (v : Fin n → (Fin (n+1) → ℝ)) (j : Fin n) :
   m7 n v (v j) = 0 := by
 rw [A8]
 apply Matrix.det_zero_of_row_eq (i := 0) (j := j.succ) (Fin.succ_ne_zero j).symm
 simp
end
lemma VO {n : ℕ} (v : Fin (n+1) → (Fin (n+1) → ℝ)) (i : Fin (n+1)) :
   Matrix.det (Fin.cons (v i) (fun j => v (i.succAbove j))) =
     (-1 : ℝ)^i.val * Matrix.det v := by
 have h := Matrix.detRowAlternating.neg_one_pow_smul_map_insertNth i (v i) (i.removeNth v)
 rw [Fin.insertNth_removeNth,Function.update_eq_self] at h
 change (-1 : ℤ) ^ i.val • Matrix.det v =
   Matrix.det (Fin.cons (v i) (fun j => v (i.succAbove j))) at h
 simpa only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using h.symm
lemma yZ (k : ℕ) (a : ℝ) :
   Real.sign ((-1 : ℝ)^k * a) = (-1 : ℝ)^k * Real.sign a := by
 induction k with
 | zero => simp
 | succ k ih =>
   rw [pow_succ, mul_neg_one,neg_mul,Real.sign_neg,ih,neg_mul]
lemma zG {n : ℕ}
   (v : Fin (n+1) → (Fin (n+1) → ℝ)) (i : Fin (n+1)) :
   (Real.sign (Matrix.det v) : ℂ) * (-1 : ℂ)^i.val =
     (Real.sign (Matrix.det (Fin.cons (v i) (fun j => v (i.succAbove j)))) : ℂ) := by
 rw [VO,yZ]
 simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one]
 exact mul_comm _ _
open scoped BigOperators
lemma WZ {n : ℕ} (v : Fin n → (Fin (n+1) → ℝ)) (i : Fin (n+1)) :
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
lemma Tw {n : ℕ} (v : Fin n → (Fin (n+1) → ℝ)) (i : Fin (n+1)) :
   m7 n v (Pi.single i 1) =
     (-1 : ℝ)^i.val * Matrix.det (fun j k => v j (i.succAbove k)) :=
 WZ v i
lemma Oy {n : ℕ} (v : Fin n → (Fin (n+1) → ℝ))
   (i : Fin (n+1)) (hi : ∀ j, v j i = 0) (k : Fin (n+1)) (hki : k ≠ i) :
   m7 n v (Pi.single k 1) = 0 := by
 rw [A8]
 apply Matrix.det_eq_zero_of_column_eq_zero i
 intro j
 cases j using Fin.cases with
 | zero => simp [hki.symm]
 | succ j => exact hi j
lemma Gb {n : ℕ} (f : (Fin n → ℝ) →ₗ[ℝ] ℝ)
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
lemma RA {n : ℕ} (v : Fin n → (Fin (n+1) → ℝ)) (i : Fin (n+1)) :
   (if ∀ k, k ≠ i → m7 n v (Pi.single k 1) = 0
      then Real.sign (m7 n v (Pi.single i 1)) else 0) =
   (if ∀ j, v j i = 0 then
      (-1 : ℝ)^i.val * Real.sign (Matrix.det (fun j k => v j (i.succAbove k))) else 0) := by
 by_cases hi : ∀ j, v j i = 0
 · rw [if_pos hi,if_pos (fun k hki => Oy v i hi k hki),
     Tw,yZ]
 · rw [if_neg hi]
   split_ifs with hf
   · have hz : m7 n v (Pi.single i 1) = 0 := by
       by_contra hn
       apply hi
       intro j
       have h := Gb (m7 n v) i hf (v j)
       rw [Kd] at h
       exact (mul_eq_zero.mp h.symm).resolve_right hn
     simp only [hz,Real.sign_zero]
   · rfl
end Sparse.Orientation
namespace Fundamental
open scoped BigOperators
open f7 Oriented ChainHomotopy Sparse.Orientation
variable {V : Type*} [LinearOrder V] {n : ℕ}
def chain (F : Finset (Set.powersetCard V (n+1))) (p : V → (Fin (n+1) → ℝ)) :
   Oriented.Degree V (n+1) :=
 ∑ s ∈ F, (Real.sign (Matrix.det (fun i => p (vertices s i))) : ℂ) • basis (n+1) s
lemma Bm (F : Finset (Set.powersetCard V (n+1)))
   (p : V → (Fin (n+1) → ℝ)) (t : Set.powersetCard V n) :
   (basis n).repr (d n (chain F p)) t =
     ∑ u ∈ R6 F t, (Real.sign (m7 n (fun i => p (vertices t i)) (p u)) : ℂ) := by
 rw [chain,K4]
 rw [← Tj F t]
 apply Finset.sum_congr rfl
 intro a ha
 have ht := (Finset.mem_filter.mp ha).2
 rw [zG]
 congr 2
 rw [A8]
 congr 1
 funext i
 cases i using Fin.cases with
 | zero => rfl
 | succ i =>
   simp only [Fin.cons_succ]
   have h := congrArg (fun e : Fin n ↪o V => e i) (F9 a.1 a.2)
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
lemma zL {s : Finset E} {v : E}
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
lemma C4 {I : Type*} (s : Finset I) (w : I → ℝ)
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
lemma jD (s : Finset E) {w : E → ℝ}
   (hw : ∀ x ∈ s, 0 ≤ w x) (hsum : ∑ x ∈ s, w x = 1) :
   ∑ x ∈ s, w x • x ∈ convexHull ℝ (s : Set E) :=
 (convex_convexHull ℝ (s : Set E)).sum_mem hw hsum
   (fun _ hx => subset_convexHull ℝ (s : Set E) hx)
end
section
open Set Finset
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
lemma Nd [DecidableEq E] {F : Finset E} (hF : F.Nonempty) {u v : E}
   (huF : u ∉ F) (hvspan : v ∈ affineSpan ℝ ((insert u F : Finset E) : Set E))
   (f : E →ₗ[ℝ] ℝ) (b : ℝ) (hFb : ∀ x ∈ F, f x = b)
   (hu : b < f u) (hv : b < f v) :
   ∃ p, p ∈ convexHull ℝ ((insert u F : Finset E) : Set E) ∧
     p ∈ convexHull ℝ ((insert v F : Finset E) : Set E) ∧ b < f p := by
 classical
 obtain ⟨w, hw, hvw⟩ := zL hvspan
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
   jD F (fun _ _ => hc.le) hcsum
 have hfq : f q = b := by
   change f (∑ x ∈ F, c • x) = b
   simp only [map_sum, map_smul, smul_eq_mul]
   rw [Finset.sum_congr rfl (fun x hx => congrArg (c * ·) (hFb x hx)),
     ← Finset.sum_mul, hcsum, one_mul]
 obtain ⟨δ, hδ, hδ1, hδw⟩ := C4 F w hc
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
   exact jD _ hz hzsum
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
lemma NW {F : Finset E} {u : E} (hu : u ∉ F)
   (h : AffineIndependent ℝ ((↑) : ↥(insert u F) → E)) :
   u ∉ affineSpan ℝ (F : Set E) := by
 let i : ↥(insert u F) := ⟨u, Finset.mem_insert_self _ _⟩
 have hnot := h.notMem_affineSpan_sdiff i Set.univ
 have he : ((↑) : ↥(insert u F) → E) '' (Set.univ \ {i}) = (F : Set E) := by
   ext x
   constructor
   · rintro ⟨j, hj, rfl⟩
     rcases Finset.mem_insert.mp j.property with hj' | hj'
     · exact False.elim (hj.2 (Set.mem_singleton_iff.mpr (Subtype.ext hj')))
     · exact hj'
   · intro hx
     refine ⟨⟨x, Finset.mem_insert_of_mem hx⟩, ⟨Set.mem_univ _, ?_⟩, rfl⟩
     intro hi
     have hxu : x = u := congrArg Subtype.val (Set.mem_singleton_iff.mp hi)
     exact hu (hxu ▸ hx)
 simpa only [he] using hnot
lemma TA {F : Finset E} (hF : F.Nonempty) {u : E}
   (hu : u ∉ affineSpan ℝ (F : Set E)) :
   ∃ (f : E →ₗ[ℝ] ℝ) (b : ℝ), (∀ x ∈ F, f x = b) ∧ f u ≠ b := by
 obtain ⟨a, ha⟩ := hF
 have has : a ∈ affineSpan ℝ (F : Set E) := subset_affineSpan ℝ _ ha
 have hua : u - a ∉ (affineSpan ℝ (F : Set E)).direction := by
   simpa only [← AffineSubspace.vsub_right_mem_direction_iff_mem has u,
     vsub_eq_sub] using hu
 obtain ⟨f, hfu, hfker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hua inferInstance
 refine ⟨f, f a, ?_, ?_⟩
 · intro x hx
   have hxa : x - a ∈ (affineSpan ℝ (F : Set E)).direction :=
     (AffineSubspace.vsub_right_mem_direction_iff_mem has x).mpr
       (subset_affineSpan ℝ _ hx)
   have hz : f (x-a) = 0 := by
     have hm : f (x-a) ∈ (affineSpan ℝ (F : Set E)).direction.map f :=
       Submodule.mem_map.mpr ⟨x-a, hxa, rfl⟩
     rw [hfker, Submodule.mem_bot] at hm
     exact hm
   simpa only [map_sub, sub_eq_zero] using hz
 · simpa only [map_sub, sub_ne_zero] using hfu
lemma nZ {F : Finset E} (f : E →ₗ[ℝ] ℝ) (b : ℝ)
   (h : ∀ x ∈ F, f x = b) {p : E} (hp : p ∈ convexHull ℝ (F : Set E)) : f p = b := by
 have he : (F : Set E).EqOn f.toAffineMap (AffineMap.const ℝ E b) := h
 exact AffineMap.eqOn_affineSpan he (convexHull_subset_affineSpan _ hp)
lemma rP (K : Geometry.SimplicialComplex ℝ E)
   {F : Finset E} (hF : F.Nonempty) {u v : E} (huF : u ∉ F) (hvF : v ∉ F)
   (huK : insert u F ∈ K.faces) (hvK : insert v F ∈ K.faces)
   (hspan : v ∈ affineSpan ℝ ((insert u F : Finset E) : Set E))
   (f : E →ₗ[ℝ] ℝ) (b : ℝ) (hFb : ∀ x ∈ F, f x = b)
   (hu : b < f u) (hv : b < f v) : u = v := by
 by_contra huv
 obtain ⟨p, hpu, hpv, hp⟩ := Nd hF huF hspan f b hFb hu hv
 have hinter : ((insert u F : Finset E) : Set E) ∩
     ((insert v F : Finset E) : Set E) = (F : Set E) := by
   ext x
   simp only [Finset.coe_insert, Set.mem_inter_iff, Set.mem_insert_iff]
   aesop
 have hpf := K.inter_subset_convexHull huK hvK ⟨hpu, hpv⟩
 rw [hinter] at hpf
 exact (ne_of_gt hp) (nZ f b hFb hpf)
lemma N4 (K : Geometry.SimplicialComplex ℝ E)
   {F A : Finset E} (hF : F.Nonempty)
   (hAK : ∀ u ∈ A, insert u F ∈ K.faces) (hAF : ∀ u ∈ A, u ∉ F)
   (hcarrier : ∀ u ∈ A, ∀ v ∈ A,
     affineSpan ℝ ((insert u F : Finset E) : Set E) =
       affineSpan ℝ ((insert v F : Finset E) : Set E)) : A.card ≤ 2 := by
 rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
 · simp
 obtain ⟨f, b, hFb, hab⟩ := TA hF
   (NW (hAF a ha) (K.indep (hAK a ha)))
 have hne (u : E) (hu : u ∈ A) : f u ≠ b := by
   intro hub
   have hon : ((insert u F : Finset E) : Set E).EqOn
       f.toAffineMap (AffineMap.const ℝ E b) := by
     intro x hx
     rcases Finset.mem_insert.mp hx with rfl | hx
     · exact hub
     · exact hFb x hx
   have he := AffineMap.eqOn_affineSpan hon
   apply hab
   apply he
   rw [hcarrier u hu a ha]
   exact subset_affineSpan ℝ _ (Finset.mem_insert_self _ _)
 let side : A → Bool := fun u => decide (b < f u)
 have hinj : Function.Injective side := by
   intro u v huv
   apply Subtype.ext
   have hs : (b < f u) ↔ (b < f v) := by
     exact decide_eq_decide.mp huv
   have hspan : (v : E) ∈ affineSpan ℝ ((insert (u : E) F : Finset E) : Set E) := by
     rw [hcarrier u u.property v v.property]
     exact subset_affineSpan ℝ _ (Finset.mem_insert_self _ _)
   by_cases hu : b < f u
   · exact rP K hF (hAF u u.property) (hAF v v.property)
       (hAK u u.property) (hAK v v.property) hspan f b hFb hu (hs.mp hu)
   · have hv : ¬ b < f v := fun hv => hu (hs.mpr hv)
     have hul : f u < b := lt_of_le_of_ne (le_of_not_gt hu) (hne u u.property)
     have hvl : f v < b := lt_of_le_of_ne (le_of_not_gt hv) (hne v v.property)
     exact rP K hF (hAF u u.property) (hAF v v.property)
       (hAK u u.property) (hAK v v.property) hspan (-f) (-b)
       (fun x hx => congrArg Neg.neg (hFb x hx))
       (neg_lt_neg hul) (neg_lt_neg hvl)
 simpa using Fintype.card_le_of_injective side hinj
lemma vN {s t : Finset E}
   (ht : AffineIndependent ℝ ((↑) : t → E))
   (hst : (t : Set E) ⊆ convexHull ℝ (s : Set E)) (hc : t.card = s.card) :
   affineSpan ℝ (t : Set E) = affineSpan ℝ (s : Set E) := by
 have hle : affineSpan ℝ (t : Set E) ≤ affineSpan ℝ (s : Set E) :=
   affineSpan_le.mpr (hst.trans (convexHull_subset_affineSpan _))
 by_contra hne
 have hlt := ht.card_lt_card_of_affineSpan_lt_affineSpan (lt_of_le_of_ne hle hne)
 omega
lemma Ld (K : Geometry.SimplicialComplex ℝ E)
   {F S : Finset E} {B : Finset (Finset E)} (hF : F.Nonempty)
   (hS : S.card = F.card + 1) (hB : ∀ t ∈ B, t ∈ K.faces)
   (hFB : ∀ t ∈ B, F ⊆ t ∧ t.card = F.card + 1)
   (hBS : ∀ t ∈ B, (t : Set E) ⊆ convexHull ℝ (S : Set E)) : B.card ≤ 2 := by
 have hex (t : B) : ∃ u ∉ F, insert u F = (t : Finset E) :=
   Finset.exists_eq_insert_iff.mpr ⟨(hFB t t.property).1, (hFB t t.property).2.symm⟩
 let apex : B → E := fun t => (hex t).choose
 have ha (t : B) : apex t ∉ F ∧ insert (apex t) F = (t : Finset E) :=
   (hex t).choose_spec
 let A : Finset E := Finset.univ.image apex
 have hAK : ∀ u ∈ A, insert u F ∈ K.faces := by
   intro u hu
   obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
   rw [(ha t).2]
   exact hB t t.property
 have hAF : ∀ u ∈ A, u ∉ F := by
   intro u hu
   obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
   exact (ha t).1
 have hsp (u : E) (hu : u ∈ A) :
     affineSpan ℝ ((insert u F : Finset E) : Set E) = affineSpan ℝ (S : Set E) := by
   obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
   rw [(ha t).2]
   exact vN (K.indep (hB t t.property)) (hBS t t.property)
     ((hFB t t.property).2.trans hS.symm)
 have hA := N4 K hF hAK hAF
   (fun u hu v hv => (hsp u hu).trans (hsp v hv).symm)
 have hinj : Function.Injective apex := by
   intro t t' he
   apply Subtype.ext
   calc (t : Finset E) = insert (apex t) F := (ha t).2.symm
        _ = insert (apex t') F := by rw [he]
        _ = (t' : Finset E) := (ha t').2
 have hc : A.card = B.card := by simp [A, Finset.card_image_of_injective _ hinj]
 rwa [hc] at hA
end
section
open Set Finset
open scoped Topology Classical
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma sI {F T : Finset E}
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
lemma kN (K : Geometry.SimplicialComplex ℝ E)
   {F T : Finset E} (hF : F ∈ K.faces) (hT : T ∈ K.faces)
   (w : E → ℝ) (hw : ∀ x ∈ F, 0 < w x) (hws : ∑ x ∈ F, w x = 1)
   (hq : (∑ x ∈ F, w x • x) ∈ convexHull ℝ (T : Set E)) : F ⊆ T := by
 classical
 have hqF := jD F (fun x hx => (hw x hx).le) hws
 have hqI := K.inter_subset_convexHull hF hT ⟨hqF,hq⟩
 have hs := sI (K.indep hF) Finset.inter_subset_left w hw hws
   (by simpa only [Finset.coe_inter] using hqI)
 exact hs.trans Finset.inter_subset_right
lemma xB (K : Geometry.SimplicialComplex ℝ E)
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
     exact hFT (kN K hF hT w hw hws hq)
   have hc : IsClosed (convexHull ℝ (T : Set E)) := (T.finite_toSet.isCompact_convexHull ℝ).isClosed
   have he : ∀ᶠ q in 𝓝 (∑ x ∈ F, w x • x), q ∉ convexHull ℝ (T : Set E) :=
     hc.isOpen_compl.mem_nhds hnot
   exact he.mono (fun _ hq hh => False.elim (hq hh))
end
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem Fp (K : Geometry.SimplicialComplex ℝ E)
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
   jD F (fun _ _ => hc.le) hcs
 have hfq : f q = b := nZ f b hFb hqF
 have hev := xB K hK hF (fun _ => c) (fun _ _ => hc) hcs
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
   have heq := nZ f b hFb hδT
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
lemma fO (S : Set E) (f : E →ₗ[ℝ] ℝ) (b : ℝ)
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
lemma Qy (K : Geometry.SimplicialComplex ℝ E) {S T : Finset E}
   (hspace : K.space ⊆ convexHull ℝ (S : Set E)) (hT : T ∈ K.faces)
   (hc : T.card = S.card) : affineSpan ℝ (T : Set E) = affineSpan ℝ (S : Set E) :=
 vN (K.indep hT) ((subset_convexHull ℝ _).trans
   ((K.convexHull_subset_space hT).trans hspace)) hc
def qQ (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
   (F : Finset E) : Finset E :=
 (hK.toFinset.biUnion id).filter (fun u => u ∉ F ∧ insert u F ∈ K.faces)
@[simp] lemma qI (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
   (F : Finset E) (u : E) : u ∈ qQ K hK F ↔ u ∉ F ∧ insert u F ∈ K.faces := by
 simp only [qQ,Finset.mem_filter,Finset.mem_biUnion,Set.Finite.mem_toFinset,id_eq]
 exact ⟨fun h => h.2,fun h => ⟨⟨insert u F,h.2,Finset.mem_insert_self _ _⟩,h⟩⟩
lemma Tv (K : Geometry.SimplicialComplex ℝ E) {S : Finset E}
   (hspace : K.space ⊆ convexHull ℝ (S : Set E)) :
   ∀ T ∈ K.faces, T.card ≤ S.card := by
 intro T hT
 exact (K.indep hT).card_le_card_of_subset_affineSpan ((subset_convexHull ℝ _).trans
   ((K.convexHull_subset_space hT).trans (hspace.trans (convexHull_subset_affineSpan _))))
lemma vZ (K : Geometry.SimplicialComplex ℝ E)
   (hK : K.faces.Finite) {S F : Finset E}
   (hspace : K.space = convexHull ℝ (S : Set E)) (hF : F ∈ K.faces)
   (hc : F.card+1 = S.card) (f : E →ₗ[ℝ] ℝ) (b : ℝ)
   (hFb : ∀ x ∈ F, f x = b) :
   ((qQ K hK F).filter (fun u => b < f u)).card =
     if ∃ v ∈ S, b < f v then 1 else 0 := by
 let A := (qQ K hK F).filter (fun u => b < f u)
 have hAc : A.card ≤ 1 := by
   apply Finset.card_le_one.mpr
   intro u hu v hv
   obtain ⟨huA,hu⟩ := Finset.mem_filter.mp hu
   obtain ⟨hvA,hv⟩ := Finset.mem_filter.mp hv
   obtain ⟨huF,huK⟩ := (qI K hK F u).mp huA
   obtain ⟨hvF,hvK⟩ := (qI K hK F v).mp hvA
   apply rP K (K.nonempty_of_mem_faces hF) huF hvF huK hvK _ f b hFb hu hv
   rw [Qy K hspace.subset huK (by simp [Finset.card_insert_of_notMem huF,hc])]
   exact convexHull_subset_affineSpan _ (hspace ▸ K.convexHull_subset_space hvK
     (subset_convexHull ℝ _ (Finset.mem_insert_self _ _)))
 have hAn : A.Nonempty ↔ ∃ v ∈ S, b < f v := by
   constructor
   · rintro ⟨u,hu⟩
     obtain ⟨huA,hu⟩ := Finset.mem_filter.mp hu
     have huK := ((qI K hK F u).mp huA).2
     by_contra hn
     push Not at hn
     have hh : convexHull ℝ (S : Set E) ⊆ {x | f x ≤ b} :=
       convexHull_min hn (convex_halfSpace_le f.isLinear b)
     exact (not_le_of_gt hu) (hh (hspace ▸ K.convexHull_subset_space huK
       (subset_convexHull ℝ _ (Finset.mem_insert_self _ _))))
   · rintro ⟨v,hv,hfv⟩
     obtain ⟨u,hu,huK,hfu⟩ := Fp K hK
       (hspace.symm ▸ convex_convexHull ℝ (S : Set E)) hF
       (fun T hT => hc ▸ Tv K hspace.subset T hT) f b hFb
       (hspace.symm ▸ subset_convexHull ℝ (S : Set E) hv) hfv
     exact ⟨u,Finset.mem_filter.mpr ⟨(qI K hK F u).mpr ⟨hu,huK⟩,hfu⟩⟩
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
lemma WO {A : Finset E} (f : E → ℝ) :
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
lemma NY (K : Geometry.SimplicialComplex ℝ E)
   (hK : K.faces.Finite) {S F : Finset E}
   (hspace : K.space = convexHull ℝ (S : Set E)) (hF : F ∈ K.faces)
   (hc : F.card+1 = S.card) (f : E →ₗ[ℝ] ℝ) (b : ℝ)
   (hFb : ∀ x ∈ F, f x = b) :
   ∑ u ∈ qQ K hK F, Real.sign (f u-b) =
     (if ∃ v ∈ S, b < f v then (1:ℝ) else 0) -
     (if ∃ v ∈ S, f v < b then (1:ℝ) else 0) := by
 rw [WO]
 simp only [sub_pos,sub_neg]
 rw [vZ K hK hspace hF hc f b hFb]
 have hn := vZ K hK hspace hF hc (-f) (-b)
   (fun x hx => by simp [hFb x hx])
 simp only [LinearMap.neg_apply,neg_lt_neg_iff] at hn
 rw [hn]
 split_ifs <;> norm_num
lemma w6 {S F : Finset E}
   (hF : AffineIndependent ℝ ((↑) : F → E)) (hc : F.card+1 = S.card)
   (hFS : (F : Set E) ⊆ convexHull ℝ (S : Set E))
   (f : E →ₗ[ℝ] ℝ) (b : ℝ) (hFb : ∀ x ∈ F, f x = b)
   (hSb : ∀ x ∈ S, f x ≤ b) (hne : ∃ x ∈ S, f x ≠ b) :
   ∃! v, v ∈ S ∧ f v ≠ b := by
 let T := S.filter (fun x => f x = b)
 have hFT : (F : Set E) ⊆ convexHull ℝ (T : Set E) := by
   intro x hx
   have hh : x ∈ convexHull ℝ (S : Set E) ∩ {x | f x = b} := ⟨hFS hx,hFb x hx⟩
   rw [fO (S : Set E) f b hSb] at hh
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
lemma K8 {S F : Finset E}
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
     obtain ⟨v,⟨hv,hvn⟩,huniq⟩ := w6 hF hc hFS (-f) (-b)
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
     · rw [if_pos hzero]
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
     obtain ⟨v,⟨hv,hvn⟩,huniq⟩ := w6 hF hc hFS f b hFb hs
       ⟨q,hqS,ne_of_lt hqv⟩
     have hvn : f v < b := lt_of_le_of_ne (hs v hv) hvn
     have hzero (w : E) (hw : w ∈ S) (hwv : w ≠ v) : f w = b := by
       by_contra hh
       exact hwv (huniq w ⟨hw,hh⟩)
     rw [Finset.sum_eq_single v]
     · rw [if_pos hzero]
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
lemma OO (K : Geometry.SimplicialComplex ℝ E)
   (hK : K.faces.Finite) {S F : Finset E}
   (hspace : K.space = convexHull ℝ (S : Set E)) (hF : F ∈ K.faces)
   (hc : F.card+1 = S.card) (f : E →ₗ[ℝ] ℝ) (b : ℝ)
   (hFb : ∀ x ∈ F, f x = b) :
   ∑ u ∈ qQ K hK F, Real.sign (f u-b) =
     ∑ v ∈ S, (if ∀ w ∈ S, w ≠ v → f w = b then Real.sign (f v-b) else 0) := by
 rw [NY K hK hspace hF hc f b hFb]
 symm
 exact K8 (K.indep hF) hc
   (fun x hx => hspace ▸ K.convexHull_subset_space hF (subset_convexHull ℝ _ hx)) f b hFb
end Sparse
namespace Fundamental
section
open scoped BigOperators
open f7 Oriented ChainHomotopy Sparse.Orientation
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
def faces (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite) (k : ℕ) :
   Finset (Set.powersetCard E k) := by
 classical
 exact hK.toFinset.subtype fun s : Finset E => s ∈ Set.powersetCard E k
omit [LinearOrder E] in
@[simp] lemma kq (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
   (k : ℕ) (s : Set.powersetCard E k) : s ∈ faces K hK k ↔ s.val ∈ K.faces := by
 classical
 simp only [faces,Finset.mem_subtype,Set.Finite.mem_toFinset]
lemma W7 (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
   {n : ℕ} (t : Set.powersetCard E n) :
   R6 (faces K hK (n+1)) t = Sparse.qQ K hK t.val := by
 classical
 ext u
 rw [Wb,Sparse.qI]
 constructor
 · rintro ⟨hu,s,hs,he⟩
   refine ⟨hu,?_⟩
   convert (kq K hK _ s).mp hs using 1
   ext x
   simp [he]
 · rintro ⟨hu,hs⟩
   refine ⟨hu,⟨insert u t.val,?_⟩,?_,rfl⟩
   · simp [Finset.card_insert_of_notMem hu]
   · apply (kq K hK _ _).mpr
     convert hs using 1
     ext x
     simp
theorem AH (K : Geometry.SimplicialComplex ℝ E)
   (hK : K.faces.Finite) {n : ℕ} {S : Finset E}
   (hspace : K.space = convexHull ℝ (S : Set E)) (hc : S.card = n+1)
   (p : E →ₗ[ℝ] (Fin (n+1) → ℝ)) (t : Set.powersetCard E n) (ht : t.val ∈ K.faces) :
   (basis n).repr (d n (chain (faces K hK (n+1)) p)) t =
     ∑ v ∈ S, (if ∀ w ∈ S, w ≠ v → m7 n (fun i => p (vertices t i)) (p w) = 0
       then (Real.sign (m7 n (fun i => p (vertices t i)) (p v)) : ℂ) else 0) := by
 rw [Bm,W7]
 let f : E →ₗ[ℝ] ℝ := (m7 n (fun i => p (vertices t i))).comp p
 have hf (x : E) (hx : x ∈ t.val) : f x = 0 := by
   obtain ⟨i,rfl⟩ := (show x ∈ Set.range (vertices t) from (oZ t).symm ▸ hx)
   exact Kd n (fun i => p (vertices t i)) i
 have hh := Sparse.OO K hK hspace ht (by rw [t.property,hc]) f 0 hf
 have hh := congrArg (fun r : ℝ => (r : ℂ)) hh
 simpa only [Complex.ofReal_sum,Complex.ofReal_sub,Complex.ofReal_zero,sub_zero,
   f,LinearMap.comp_apply,apply_ite,Complex.ofReal_zero] using hh
end
section
variable {V : Type*} [LinearOrder V]
lemma Uq {n : ℕ} (F : Finset (Set.powersetCard V (n+1)))
   (p : V → (Fin (n+1) → ℝ)) (t : Set.powersetCard V (n+1)) :
   (basis (n+1)).repr (chain F p) t =
     if t ∈ F then (Real.sign (Matrix.det (fun j => p (vertices t j))) : ℂ) else 0 := by
 simp only [chain,map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,
   Module.Basis.repr_self,Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,
   Finset.sum_ite_eq']
end
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
lemma Eb (K : Geometry.SimplicialComplex ℝ E)
   (hK : K.faces.Finite) {n : ℕ} (p : E → (Fin (n+2) → ℝ))
   (t : Set.powersetCard E (n+1)) (ht : t.val ∉ K.faces) :
   (basis (n+1)).repr (d (n+1) (chain (faces K hK (n+2)) p)) t = 0 := by
 classical
 rw [Bm]
 have hem : R6 (faces K hK (n+2)) t = ∅ := by
   apply Finset.eq_empty_iff_forall_notMem.mpr
   intro u hu
   obtain ⟨_,s,hs,he⟩ := (Wb _ t u).mp hu
   apply ht
   apply K.down_closed ((kq K hK _ s).mp hs)
   · intro x hx
     rw [he]
     exact Finset.mem_insert_of_mem hx
   · exact Finset.card_pos.mp (by rw [t.property]; omega)
 rw [hem,Finset.sum_empty]
def Ew (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
   {n : ℕ} (p : E → (Fin (n+2) → ℝ)) (i : Fin (n+2)) : Degree E (n+1) := by
 classical
 exact chain ((faces K hK (n+1)).filter fun t => ∀ x ∈ t.val, p x i = 0)
   (fun x j => p x (i.succAbove j))
open scoped Classical
lemma OD (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
   {n : ℕ} (p : E → (Fin (n+2) → ℝ)) (i : Fin (n+2)) (t : Set.powersetCard E (n+1)) :
   (basis (n+1)).repr (Ew K hK p i) t =
     if t.val ∈ K.faces ∧ ∀ j, p (vertices t j) i = 0 then
       (Real.sign (Matrix.det (fun j k => p (vertices t j) (i.succAbove k))) : ℂ) else 0 := by
 classical
 rw [Ew,Uq]
 congr 1
 rw [Finset.mem_filter,kq]
 congr 1
 apply propext
 constructor
 · exact fun h j => h _ (l6 t j)
 · intro h x hx
   obtain ⟨j,rfl⟩ := (show x ∈ Set.range (vertices t) from (oZ t).symm ▸ hx)
   exact h j
end
open scoped BigOperators Classical
open f7 Oriented ChainHomotopy Sparse.Orientation
section
variable {V : Type*} [LinearOrder V]
end
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Wa {k : ℕ} (S : Finset E) (v : Fin k ↪ E)
   (hv : Set.range v = S) {A : Type*} [AddCommMonoid A] (f : E → A) :
   (∑ x ∈ S, f x) = ∑ i : Fin k, f (v i) := by
 have he : Finset.univ.image v = S := by
   apply Finset.coe_injective
   simpa only [Finset.coe_image,Finset.coe_univ,Set.image_univ] using hv
 rw [← he,Finset.sum_image v.injective.injOn]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E] in
lemma Jb {k : ℕ} (S : Finset E) (v : Fin k ↪ E)
   (hv : Set.range v = S) (i : Fin k) (P : E → Prop) :
   (∀ x ∈ S, x ≠ v i → P x) ↔ ∀ j, j ≠ i → P (v j) := by
 constructor
 · intro h j hji
   exact h _ (show v j ∈ (S : Set E) from hv ▸ Set.mem_range_self j) (fun he => hji (v.injective he))
 · intro h x hx hxi
   obtain ⟨j,rfl⟩ := (show x ∈ Set.range v from hv.symm ▸ hx)
   exact h j (fun he => hxi (congrArg v he))
theorem Qr (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
   {n : ℕ} (S : Finset E) (v : Fin (n+2) ↪ E) (hv : Set.range v = S)
   (hspace : K.space = convexHull ℝ (S : Set E))
   (p : E →ₗ[ℝ] (Fin (n+2) → ℝ))
   (hp : ∀ i, p (v i) = Pi.single i 1) :
   d (n+1) (chain (faces K hK (n+2)) p) =
     ∑ i : Fin (n+2), (-1 : ℂ)^i.val • Ew K hK p i := by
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
   OD]
 by_cases ht : t.val ∈ K.faces
 · rw [AH K hK hspace hcard p t ht,Wa S v hv]
   simp only [ht,true_and]
   apply Finset.sum_congr rfl
   intro i _
   simp only [Jb S v hv, hp]
   have hh := congrArg (fun r : ℝ => (r : ℂ))
     (RA (fun j => p (vertices t j)) i)
   simpa only [apply_ite,Complex.ofReal_zero,Complex.ofReal_mul,Complex.ofReal_pow,
     Complex.ofReal_neg,Complex.ofReal_one,mul_ite,mul_zero] using hh
 · rw [Eb K hK p t ht]
   simp only [ht,false_and,ite_false,mul_zero,Finset.sum_const_zero]
end
section
variable {V : Type*}
def term (n : ℕ) (p : V → (Fin n → ℝ)) (v : Fin n → V) : Degree V n :=
 (Real.sign (Matrix.det (fun j => p (v j))) : ℂ) • wedge n v
lemma Xy (n : ℕ) (p : V → (Fin n → ℝ)) (v : Fin n → V)
   (σ : Equiv.Perm (Fin n)) : term n p (v ∘ σ) = term n p v := by
 unfold term
 have hdet : Matrix.det (fun j => p (v (σ j))) =
     (Equiv.Perm.sign σ : ℝ) * Matrix.det (fun j => p (v j)) := by
   have hh := Matrix.detRowAlternating.map_perm (fun j => p (v j)) σ
   change Matrix.det (fun j => p (v (σ j))) =
     (Equiv.Perm.sign σ) • Matrix.det (fun j => p (v j)) at hh
   simpa only [Units.smul_def,zsmul_eq_mul] using hh
 rw [Cj]
 change (Real.sign (Matrix.det (fun j => p (v (σ j)))) : ℂ) •
   ((Equiv.Perm.sign σ) • wedge n v) = _
 rw [hdet]
 rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he
 · simp [he]
 · simp only [he,Int.cast_neg,Int.cast_one,Units.val_neg,Units.val_one,neg_one_mul,
     Real.sign_neg,Complex.ofReal_neg,neg_smul_neg,Units.neg_smul,one_smul]
end
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
lemma Uw {n : ℕ} (v : Fin (n+1) → E)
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
 have hh := Sparse.fO (Set.range v)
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
def oR (f : Y → Z) : (Y →₀ ℂ) →ₗ[ℂ] (Z →₀ ℂ) := Finsupp.lmapDomain ℂ ℂ f
def relabel (n : ℕ) (f : Y → Z) : Degree Y n →ₗ[ℂ] Degree Z n :=
 exteriorPower.map n (oR f)
@[simp] lemma zP (f : Y → Z) (y : Y) (a : ℂ) :
   oR f (Finsupp.single y a) = Finsupp.single (f y) a :=
 Finsupp.mapDomain_single
@[simp] lemma jX (n : ℕ) (f : Y → Z) (v : Fin n → Y) :
   relabel n f (wedge n v) = wedge n (f ∘ v) := by
 simp only [relabel, wedge, exteriorPower.map_apply_ιMulti, Function.comp_def,
   zP]
end ChainHomotopy
namespace Fundamental
open scoped BigOperators Classical
open f7 Oriented ChainHomotopy Sparse.Orientation
variable {V W : Type*} [LinearOrder V] [LinearOrder W]
lemma Wh {n : ℕ} (s : Set.powersetCard V n)
   (p : V → (Fin n → ℝ)) (v : Fin n → V) (hi : Function.Injective v)
   (hv : Set.range v = s.val) :
   term n p v = (Real.sign (Matrix.det (fun j => p (vertices s j))) : ℂ) • basis n s := by
 obtain ⟨t,σ,he⟩ := E5 v hi
 have hts : t = s := by
   apply Subtype.ext
   apply Finset.coe_injective
   rw [← oZ t,← hv,he]
   exact (σ.surjective.range_comp (vertices t)).symm
 subst t
 rw [he,Xy]
 rw [jo]
 rfl
def Bl (f : V ↪ W) (n : ℕ) : Set.powersetCard V n ↪ Set.powersetCard W n where
 toFun s := ⟨s.val.map f,by simp⟩
 inj' := by
   intro s t h
   apply Subtype.ext
   exact Finset.map_injective f (congrArg Subtype.val h)
omit [LinearOrder W] in
lemma U5 (f : V ↪ W) {n : ℕ} (s : Set.powersetCard V n) :
   Set.range (f ∘ vertices s) = (Bl f n s).val := by
 ext y
 constructor
 · rintro ⟨j,rfl⟩
   exact Finset.mem_map.mpr ⟨vertices s j,l6 s j,rfl⟩
 · intro hy
   obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
   obtain ⟨j,rfl⟩ := (show x ∈ Set.range (vertices s) from (oZ s).symm ▸ hx)
   exact ⟨j,rfl⟩
lemma WK {n : ℕ} (F : Finset (Set.powersetCard V (n+1)))
   (p : V → (Fin (n+1) → ℝ)) (q : W → (Fin (n+1) → ℝ))
   (f : V ↪ W) (hpq : ∀ x, q (f x) = p x) :
   relabel (n+1) f (chain F p) = chain (F.map (Bl f (n+1))) q := by
 simp only [chain,map_sum,Finset.sum_map]
 apply Finset.sum_congr rfl
 intro s _
 rw [jo,map_smul,jX]
 have hh := Wh (Bl f (n+1) s) q (f ∘ vertices s)
   (f.injective.comp (vertices s).injective) (U5 f s)
 simpa only [term,Function.comp_apply,hpq] using hh
end Fundamental
namespace Sparse
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
def bC (B : Geometry.SimplicialComplex ℝ E) (P : Set E) :
   Geometry.SimplicialComplex ℝ E where
 faces := {s | s ∈ B.faces ∧ (s : Set E) ⊆ P}
 isRelLowerSet_faces := by
   intro s hs
   refine ⟨B.nonempty_of_mem_faces hs.1, ?_⟩
   intro t hts ht
   exact ⟨B.down_closed hs.1 hts ht, fun _ hx => hs.2 (hts hx)⟩
 indep hs := B.indep hs.1
 inter_subset_convexHull hs ht := B.inter_subset_convexHull hs.1 ht.1
lemma lC (B : Geometry.SimplicialComplex ℝ E) (P : Set E)
   (hB : B.faces.Finite) : (bC B P).faces.Finite :=
 hB.subset (fun _ hs => hs.1)
end Sparse
namespace Fundamental
open scoped BigOperators Classical
open f7 Oriented ChainHomotopy Sparse.Orientation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
lemma Ob (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
   {n : ℕ} (p : E → (Fin (n+2) → ℝ)) (i : Fin (n+2)) :
   Ew K hK p i = chain
     (faces (Sparse.bC K {x | p x i = 0})
       (Sparse.lC K _ hK) (n+1)) (fun x j => p x (i.succAbove j)) := by
 unfold Ew
 congr 1
 ext s
 simp only [Finset.mem_filter,kq,Sparse.bC]
 rfl
theorem Fy (K : Geometry.SimplicialComplex ℝ E)
   (hK : K.faces.Finite) {n : ℕ} (S : Finset E) (v : Fin (n+2) ↪ E)
   (hv : Set.range v = S) (hspace : K.space = convexHull ℝ (S : Set E))
   (p : E →ₗ[ℝ] (Fin (n+2) → ℝ)) (hp : ∀ i, p (v i) = Pi.single i 1) :
   d (n+1) (chain (faces K hK (n+2)) p) =
     ∑ i : Fin (n+2), (-1 : ℂ)^i.val • chain
       (faces (Sparse.bC K {x | p x i = 0})
         (Sparse.lC K _ hK) (n+1))
       (fun x j => p x (i.succAbove j)) := by
 rw [Qr K hK S v hv hspace p hp]
 simp only [Ob]
omit [LinearOrder E] in
lemma D7 (K : Geometry.SimplicialComplex ℝ E)
   (hK : K.faces.Finite) (x : E) (hspace : K.space = {x}) :
   faces K hK 1 = {⟨{x},by simp⟩} := by
 ext s
 rw [kq,Finset.mem_singleton]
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
theorem R5 (K : Geometry.SimplicialComplex ℝ E)
   (hK : K.faces.Finite) (x : E) (hspace : K.space = {x})
   (p : E → (Fin 1 → ℝ)) (hp : p x 0 = 1) :
   d 0 (chain (faces K hK 1) p) = wedge 0 (Fin.elim0 : Fin 0 → E) := by
 rw [D7 K hK x hspace]
 simp only [chain,Finset.sum_singleton,jo,map_smul,z8]
 have hv : ∀ j, vertices (⟨{x},by simp⟩ : Set.powersetCard E 1) j = x := by
   intro j
   exact Finset.mem_singleton.mp (l6 (⟨{x},by simp⟩ : Set.powersetCard E 1) j)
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
instance {n : ℕ} : CoeFun (jO Y n A) (fun _ => (Fin n → Y) → A) :=
 ⟨jO.toFun⟩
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
lemma Complex.EW (K : Complex Y) {n : ℕ} (v : Fin n → Y)
   (hv : Finset.univ.image v ∈ K.faces) : wedge n v ∈ K.chains n :=
 Submodule.subset_span ⟨v, hv, rfl⟩
lemma Complex.d_mem (K : Complex Y) (n : ℕ) {x : Degree Y (n+1)}
   (hx : x ∈ K.chains (n+1)) : d n x ∈ K.chains n := by
 induction hx using Submodule.span_induction with
 | mem x hx =>
   obtain ⟨v, hv, rfl⟩ := hx
   rw [z8]
   apply Submodule.sum_mem
   intro i _
   apply Submodule.smul_mem
   apply K.EW
   apply K.down_closed hv
   intro y hy
   obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
   exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
 | zero => simp
 | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
 | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx
lemma Complex.OV (K : Complex Y) {n : ℕ} (hn : n ≠ 0)
   (r : Degree Y n →ₗ[ℂ] Degree Y n)
   (hr : ∀ x ∈ K.chains n, Chains.boundary Y (r x : Chains.Algebra Y) = 0)
   {x : Degree Y n} (hx : x ∈ K.chains n) : d n (coneLift r x) = r x := by
 induction hx using Submodule.span_induction with
 | mem x hx =>
   obtain ⟨v, hv, rfl⟩ := hx
   rw [Pe]
   exact Ky n _ (Qj hn v) _ (hr _ (K.EW v hv))
 | zero => simp
 | add x y _ _ hx hy => simp only [map_add, hx, hy]
 | smul a x _ hx => simp only [map_smul, hx]
def homotopy (F : ∀ n, Degree Y n →ₗ[ℂ] Degree Y n) :
   ∀ n, Degree Y n →ₗ[ℂ] Degree Y (n+1)
 | 0 => 0
 | n+1 => coneLift (F (n+1) - LinearMap.id - (homotopy F n).comp (d n))
lemma Uk (K : Complex Y)
   (F : ∀ n, Degree Y n →ₗ[ℂ] Degree Y n)
   (hF0 : F 0 = LinearMap.id)
   (hF : ∀ n x, x ∈ K.chains (n+1) → d n (F (n+1) x) = F n (d n x))
   (n : ℕ) {x : Degree Y (n+1)} (hx : x ∈ K.chains (n+1)) :
   d (n+1) (homotopy F (n+1) x) = F (n+1) x - x - homotopy F n (d n x) := by
 induction n with
 | zero =>
   apply K.OV (by omega) _ ?_ hx
   intro y hy
   simp only [homotopy, LinearMap.zero_comp, LinearMap.sub_apply,
     LinearMap.id_apply, LinearMap.zero_apply, sub_zero]
   change Chains.boundary Y (F 1 y - y : Degree Y 1) = 0
   have he := hF 0 y hy
   rw [hF0] at he
   have hz : d 0 (F 1 y - y) = 0 := by simp only [map_sub, he, LinearMap.id_apply, sub_self]
   exact congrArg Subtype.val hz
 | succ n ih =>
   apply K.OV (by omega) _ ?_ hx
   intro y hy
   have he := hF (n+1) y hy
   have hp := ih (K.d_mem (n+1) hy)
   have hz : d (n+1) (F (n+2) y - y - homotopy F (n+1) (d (n+1) y)) = 0 := by
     rw [map_sub, map_sub, he, hp, W9, map_zero, sub_zero, sub_self]
   exact congrArg Subtype.val hz
end
section
open scoped BigOperators
open Oriented
variable {Y Z W : Type*}
lemma Tx (n : ℕ) (f : Y → Z) (v : Fin n → Y) :
   oR f (average n v) = average n (f ∘ v) := by
 simp only [average, map_smul, map_sum, zP, Function.comp_apply]
lemma Np (f : Y → Z) (x : Y →₀ ℂ) :
   Chains.augmentation Z (oR f x) = Chains.augmentation Y x := by
 induction x using Finsupp.induction_linear with
 | zero => simp
 | add x y hx hy => simp only [map_add, hx, hy]
 | single y c => simp
variable [LinearOrder Y]
lemma UG (n : ℕ) (f : Y → Z) (x : Degree Y n) :
   (relabel n f x : Chains.Algebra Z) =
     ExteriorAlgebra.map (oR f) (x : Chains.Algebra Y) := by
 have he : (Degree Z n).subtype.comp (relabel n f) =
     (ExteriorAlgebra.map (oR f)).toLinearMap.comp (Degree Y n).subtype := by
   apply jQ
   intro v
   simp only [LinearMap.comp_apply, Submodule.subtype_apply, AlgHom.toLinearMap_apply]
   rw [jX]
   simp only [wedge, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti,
     Function.comp_def, zP]
 exact LinearMap.congr_fun he x
lemma RY (n : ℕ) (f : Y → Z) (v : Y →₀ ℂ) (x : Degree Y n) :
   relabel (n+1) f (cone n v x) = cone n (oR f v) (relabel n f x) := by
 apply Subtype.ext
 simp only [UG, Qb, map_mul, ExteriorAlgebra.map_apply_ι]
lemma Xx (n : ℕ) (f : Y → Z) (x : Degree Y (n+1)) :
   d n (relabel (n+1) f x) = relabel n f (d n x) := by
 apply Subtype.ext
 simp only [XQ, UG]
 exact Chains.V0 (Chains.augmentation Y) (Chains.augmentation Z)
   (oR f) (Np f) x
lemma Vc [LinearOrder Z] {n : ℕ}
   (r : Degree Y n →ₗ[ℂ] Degree Y n) (s : Degree Z n →ₗ[ℂ] Degree Z n)
   (f : Y → Z) (hf : ∀ x, relabel n f (r x) = s (relabel n f x)) (x : Degree Y n) :
   relabel (n+1) f (coneLift r x) = coneLift s (relabel n f x) := by
 have he : (relabel (n+1) f).comp (coneLift r) = (coneLift s).comp (relabel n f) := by
   apply jQ
   intro v
   simp only [LinearMap.comp_apply, Pe, jX,
     RY, Tx, hf]
 exact LinearMap.congr_fun he x
lemma Vh [LinearOrder Z]
   (F : ∀ n, Degree Y n →ₗ[ℂ] Degree Y n)
   (G : ∀ n, Degree Z n →ₗ[ℂ] Degree Z n) (f : Y → Z)
   (hf : ∀ n x, relabel n f (F n x) = G n (relabel n f x))
   (n : ℕ) (x : Degree Y n) :
   relabel (n+1) f (homotopy F n x) = homotopy G n (relabel n f x) := by
 induction n with
 | zero => simp only [homotopy, LinearMap.zero_apply, map_zero]
 | succ n ih =>
   apply Vc _ _ f ?_ x
   intro y
   simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
     map_sub, hf, ih, Xx]
end
open scoped BigOperators
open Oriented
variable {Y H : Type*} [LinearOrder Y] [Monoid H] [MulAction H Y]
def Complex.IsInvariant (K : Complex Y) : Prop :=
 ∀ h : H, ∀ s ∈ K.faces, s.image (fun y => h • y) ∈ K.faces
lemma Complex.ND (K : Complex Y) (hK : K.IsInvariant (H := H))
   (n : ℕ) (h : H) {x : Degree Y n} (hx : x ∈ K.chains n) :
   relabel n (fun y => h • y) x ∈ K.chains n := by
 induction hx using Submodule.span_induction with
 | mem x hx =>
   obtain ⟨v, hv, rfl⟩ := hx
   rw [jX]
   apply K.EW
   simpa only [Finset.image_image] using hK h (Finset.univ.image v) hv
 | zero => simp
 | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
 | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx
def Complex.relations (K : Complex Y) (hK : K.IsInvariant (H := H)) (n : ℕ) :
   Submodule ℂ (K.chains n) :=
 Submodule.span ℂ (Set.range fun p : H × K.chains n =>
   (⟨relabel n (fun y => p.1 • y) p.2, K.ND hK n p.1 p.2.property⟩ : K.chains n) - p.2)
lemma Cu (K : Complex Y) (hK : K.IsInvariant (H := H))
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
       ← Vh F F (fun y => h • y) (fun i => hFeq i h), hψ, sub_self]
   | zero => exact map_zero u
   | add x y _ _ hx hy => simp only [map_add, hx, hy, add_zero]
   | smul a x _ hx => simp only [map_smul, hx, smul_zero]
 have hzero : ψ (homotopy F n (d n c)) = 0 :=
   hu ⟨d n c, K.d_mem n c.property⟩ hc
 have he := congrArg ψ (Uk K F hF0 hF n c.property)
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
lemma zF {n : ℕ} (v : Fin n → Y) (σ : Equiv.Perm (Fin n)) :
   Finset.univ.image (v ∘ σ) = Finset.univ.image v := by
 classical
 ext y
 simp only [Finset.mem_image, Finset.mem_univ, true_and]
 exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩,
   fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi⟩⟩
def Complex.K6 (K : Complex Y) (n : ℕ) : jO Y n (K.chains n) := by
 classical
 refine {
 toFun := ?_, perm := ?_, zero := ?_ }
 · exact fun v => if hv : Finset.univ.image v ∈ K.faces then ⟨wedge n v, K.EW v hv⟩ else 0
 · intro v σ
   have he := zF v σ
   by_cases hv : Finset.univ.image v ∈ K.faces
   · simp only [he, dif_pos hv]
     apply Subtype.ext
     exact Cj n v σ
   · simp only [he, dif_neg hv, smul_zero]
 · intro v hv
   split_ifs
   · apply Subtype.ext
     exact iQ n hv
   · rfl
def Complex.projection (K : Complex Y) (n : ℕ) : Degree Y n →ₗ[ℂ] K.chains n :=
 (K.K6 n).lift
open Classical in
lemma Complex.Lk (K : Complex Y) (n : ℕ) (v : Fin n → Y) :
   (K.projection n (wedge n v) : Degree Y n) =
     if Finset.univ.image v ∈ K.faces then wedge n v else 0 := by
 classical
 rw [projection, jO.JQ]
 dsimp only [Complex.K6]
 split_ifs <;> rfl
lemma Complex.M4 (K : Complex Y) (n : ℕ) {x : Degree Y n}
   (hx : x ∈ K.chains n) : (K.projection n x : Degree Y n) = x := by
 classical
 induction hx using Submodule.span_induction with
 | mem x hx =>
   obtain ⟨v, hv, rfl⟩ := hx
   rw [K.Lk, if_pos hv]
 | zero => simp only [map_zero, Submodule.coe_zero]
 | add x y _ _ hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
 | smul a x _ hx => simp only [map_smul, Submodule.coe_smul, hx]
lemma Complex.Xn (K : Complex Y) : K.chains 0 = ⊤ := by
 apply top_unique
 rw [← UK 0]
 apply Submodule.span_le.mpr
 rintro x ⟨v, rfl⟩
 apply K.EW
 simpa using K.empty_mem
variable [Group H] [MulAction H Y]
lemma Complex.WV (K : Complex Y) (hK : K.IsInvariant (H := H))
   (h : H) (s : Finset Y) : s.image (fun y => h • y) ∈ K.faces ↔ s ∈ K.faces := by
 constructor
 · intro hs
   have he := hK h⁻¹ _ hs
   simpa only [Finset.image_image, Function.comp_def, inv_smul_smul, Finset.image_id'] using he
 · exact hK h s
lemma Complex.S8 (K : Complex Y) (hK : K.IsInvariant (H := H))
   (n : ℕ) (h : H) (x : Degree Y n) :
   (K.projection n (relabel n (fun y => h • y) x) : Degree Y n) =
     relabel n (fun y => h • y) (K.projection n x : Degree Y n) := by
 classical
 have he : ((K.chains n).subtype.comp (K.projection n)).comp
     (relabel n (fun y => h • y)) =
     (relabel n (fun y => h • y)).comp ((K.chains n).subtype.comp (K.projection n)) := by
   apply jQ
   intro v
   simp only [LinearMap.comp_apply, Submodule.subtype_apply, jX,
     K.Lk]
   have he : Finset.univ.image ((fun y => h • y) ∘ v) ∈ K.faces ↔
       Finset.univ.image v ∈ K.faces := by
     rw [← Finset.image_image]
     exact K.WV hK h _
   by_cases hv : Finset.univ.image v ∈ K.faces
   · rw [if_pos (he.mpr hv), if_pos hv, jX]
   · rw [if_neg (mt he.mp hv), if_neg hv, map_zero]
 exact LinearMap.congr_fun he x
lemma CY (K : Complex Y) (hK : K.IsInvariant (H := H))
   (F : ∀ n, K.chains n →ₗ[ℂ] Degree Y n)
   (hF0 : ∀ x, F 0 x = x)
   (hF : ∀ n (x : K.chains (n+1)), d n (F (n+1) x) =
     F n ⟨d n x, K.d_mem n x.property⟩)
   (hFeq : ∀ n (h : H) (x : K.chains n),
     relabel n (fun y => h • y) (F n x) =
       F n ⟨relabel n (fun y => h • y) x, K.ND hK n h x.property⟩)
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
   rw [hF0, K.M4 0]
   rw [K.Xn]
   trivial
 have hGK (n : ℕ) (x : K.chains n) : G n x = F n x := by
   apply congrArg (F n)
   apply Subtype.ext
   exact K.M4 n x.property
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
   exact (K.S8 hK n h x).symm
 have he := Cu K hK G hG0 hG hGeq n ψ hψ hψd c hc
 rw [hGK] at he
 exact he
end ChainHomotopy
namespace fF
open scoped BigOperators
open Oriented ChainHomotopy
variable {V Y : Type*} [LinearOrder V]
def Xr {n : ℕ} (b : Finset V → Y →₀ ℂ)
   (F : Degree V n →ₗ[ℂ] Degree Y n) : jO V (n+1) (Degree Y (n+1)) where
 toFun v := cone n (b (Finset.univ.image v)) (F (d n (wedge (n+1) v)))
 perm v σ := by
   rw [zF, Cj]
   simp only [Units.smul_def,map_zsmul]
 zero v hv := by
   rw [iQ _ hv,map_zero,map_zero,map_zero]
def g6 (b : Finset V → Y →₀ ℂ) : ∀ n, Degree V n →ₗ[ℂ] Degree Y n
 | 0 => exteriorPower.map 0 (0 : (V →₀ ℂ) →ₗ[ℂ] (Y →₀ ℂ))
 | n+1 => (Xr b (g6 b n)).lift
@[simp] lemma p9 (b : Finset V → Y →₀ ℂ) (n : ℕ) (v : Fin (n+1) → V) :
   g6 b (n+1) (wedge (n+1) v) =
     cone n (b (Finset.univ.image v)) (g6 b n (d n (wedge (n+1) v))) := by
 rw [g6,jO.JQ]
 rfl
@[simp] lemma p7 (b : Finset V → Y →₀ ℂ) (v : Fin 0 → V) :
   g6 b 0 (wedge 0 v) = wedge 0 (fun i => Fin.elim0 i) := by
 rw [g6,wedge,exteriorPower.map_apply_ιMulti]
 congr 1
 exact funext fun i => Fin.elim0 i
lemma l9 (b : Finset V → Y →₀ ℂ) (n : ℕ) (v : Fin (n+1) → V) :
   g6 b (n+1) (wedge (n+1) v) =
     ∑ i : Fin (n+1), (-1 : ℂ)^i.val •
       cone n (b (Finset.univ.image v))
         (g6 b n (wedge n (fun j => v (i.succAbove j)))) := by
 rw [p9,z8,map_sum,map_sum]
 simp only [map_smul]
lemma Py [LinearOrder Y] (x : Degree Y 0) :
   Chains.boundary Y (x : Chains.Algebra Y) = 0 := by
 have he : (Chains.boundary Y).comp (Degree Y 0).subtype = 0 := by
   apply jQ
   intro v
   simp [wedge,exteriorPower.ιMulti_apply_coe,Chains.boundary]
 exact LinearMap.congr_fun he x
lemma Wk [LinearOrder Y] (b : Finset V → Y →₀ ℂ)
   (hb : ∀ s : Finset V, s.Nonempty → Chains.augmentation Y (b s) = 1)
   (n : ℕ) (x : Degree V (n+1)) :
   d n (g6 b (n+1) x) = g6 b n (d n x) := by
 induction n with
 | zero =>
   have he : (d 0).comp (g6 b 1) = (g6 b 0).comp (d 0) := by
     apply jQ
     intro v
     simp only [LinearMap.comp_apply,p9]
     exact Ky 0 _ (hb _ (Finset.image_nonempty.mpr Finset.univ_nonempty)) _
       (Py _)
   exact LinearMap.congr_fun he x
 | succ n ih =>
   have he : (d (n+1)).comp (g6 b (n+2)) = (g6 b (n+1)).comp (d (n+1)) := by
     apply jQ
     intro v
     simp only [LinearMap.comp_apply,p9]
     apply Ky
     · exact hb _ (Finset.image_nonempty.mpr Finset.univ_nonempty)
     · have hz : d n (g6 b (n+1) (d (n+1) (wedge (n+2) v))) = 0 := by
         rw [ih,W9,map_zero]
       exact congrArg Subtype.val hz
   exact LinearMap.congr_fun he x
lemma Wg (b c : Finset V → Y →₀ ℂ) (s : Finset V)
   (hbc : ∀ t : Finset V, t ⊆ s → t.Nonempty → b t = c t)
   (n : ℕ) (v : Fin n → V) (hv : ∀ i, v i ∈ s) :
   g6 b n (wedge n v) = g6 c n (wedge n v) := by
 induction n with
 | zero => simp only [p7]
 | succ n ih =>
   rw [l9,l9]
   have him : Finset.univ.image v ⊆ s := by
     intro y hy
     obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
     exact hv i
   rw [hbc _ him (Finset.image_nonempty.mpr Finset.univ_nonempty)]
   apply Finset.sum_congr rfl
   intro i _
   rw [ih (fun j => v (i.succAbove j)) (fun j => hv (i.succAbove j))]
end fF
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
noncomputable def bY (s : Finset E) : E :=
 (s.card : ℝ)⁻¹ • ∑ x ∈ s, x
lemma d6 {s : Finset E} (hs : s.Nonempty) :
   bY s ∈ convexHull ℝ (s : Set E) := by
 have h := s.centerMass_id_mem_convexHull (R := ℝ) (w := fun _ => 1)
   (fun _ _ => zero_le_one) (by simpa using (Nat.cast_pos.mpr hs.card_pos : (0 : ℝ) < s.card))
 simpa [Finset.centerMass, bY] using h
lemma T8 (f : E →ₗ[ℝ] ℝ) (s : Finset E) :
   f (bY s) = (s.card : ℝ)⁻¹ * ∑ x ∈ s, f x := by
 simp [bY]
lemma pW (f : E →ₗ[ℝ] ℝ) {s : Finset E} (hs : s.Nonempty)
   {b : ℝ} (hb : ∀ x ∈ s, f x ≤ b) :
   f (bY s) = b ↔ ∀ x ∈ s, f x = b := by
 have hn : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
 rw [T8]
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
lemma nS {s : Finset E} (hs : s.Nonempty) :
   bY s = s.centroid ℝ id := by
 rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
   (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs)]
 simp only [Finset.centroidWeights_apply, id_eq]
 exact Finset.smul_sum
lemma Wq {F : Type*} [AddCommGroup F] [Module ℝ F]
   (f : E ≃ᵃ[ℝ] F) {s : Finset E} (hs : s.Nonempty) :
   bY (s.map f.toEquiv.toEmbedding) = f (bY s) := by
 rw [nS hs, nS hs.map, Finset.centroid_map]
 simp only [Finset.centroid_def]
 convert (s.map_affineCombination id (s.centroidWeights ℝ)
   (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs) f.toAffineMap).symm using 1 <;> rfl
def cell {I : Type*} (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) : Set E :=
 {x | ∀ i, a i x ≤ b i}
lemma Ro {I : Type*} [Fintype I]
   (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) {c x : E}
   (hc : c ∈ cell a b) (hx : x ∈ cell a b)
   (hp : ∃ i, 0 < a i (x - c)) :
   ∃ (i : I) (t : ℝ), 1 ≤ t ∧
     c + t • (x - c) ∈ cell a b ∧
     a i (c + t • (x - c)) = b i ∧ a i c < b i ∧
     x ∈ segment ℝ c (c + t • (x - c)) := by
 classical
 let S : Finset I := Finset.univ.filter (fun i => 0 < a i (x - c))
 have hs : S.Nonempty := by
   obtain ⟨i, hi⟩ := hp
   exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
 obtain ⟨i, hi, hmin⟩ := S.exists_min_image (fun i => (b i - a i c) / a i (x - c)) hs
 have hip : 0 < a i (x - c) := (Finset.mem_filter.mp hi).2
 let t := (b i - a i c) / a i (x - c)
 have ht : 1 ≤ t := by
   rw [le_div_iff₀ hip]
   simp only [one_mul, map_sub]
   linarith [hx i]
 have hteq : t * a i (x - c) = b i - a i c := by
   exact div_mul_cancel₀ _ (ne_of_gt hip)
 have hmem : c + t • (x - c) ∈ cell a b := by
   intro j
   simp only [map_add, map_smul, smul_eq_mul]
   by_cases hj : 0 < a j (x - c)
   · have hbound : t ≤ (b j - a j c) / a j (x - c) :=
       hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
     have hmul := (le_div_iff₀ hj).mp hbound
     linarith
   · have hmul : t * a j (x - c) ≤ 0 :=
       mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_not_gt hj)
     linarith [hc j]
 refine ⟨i, t, ht, hmem, ?_, ?_, ?_⟩
 · simp only [map_add, map_smul, smul_eq_mul]
   linarith
 · have : 0 < a i x - a i c := by simpa using hip
   linarith [hx i]
 · have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
   refine ⟨1 - t⁻¹, t⁻¹, ?_, inv_nonneg.mpr ht0.le, by ring, ?_⟩
   · have := inv_le_one_of_one_le₀ ht
     linarith
   · simp only [smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt ht0), one_smul,
       sub_smul, one_smul, smul_sub]
     module
section BoundedRay
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma z9 {I : Type*}
   (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) (hbounded : Bornology.IsBounded (cell a b))
   {c v : V} (hc : c ∈ cell a b) (hv : v ≠ 0) : ∃ i, 0 < a i v := by
 by_contra! h
 obtain ⟨R, hR⟩ := hbounded.exists_norm_le
 have hR0 : 0 ≤ R := (norm_nonneg c).trans (hR c hc)
 have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
 let t : ℝ := (R + ‖c‖ + 1) / ‖v‖
 have ht : 0 < t := div_pos (by positivity) hv0
 have hmem : c + t • v ∈ cell a b := by
   intro i
   simp only [map_add, map_smul, smul_eq_mul]
   have := mul_nonpos_of_nonneg_of_nonpos ht.le (h i)
   linarith [hc i]
 have hn : ‖t • v‖ ≤ R + ‖c‖ := by
   calc
     ‖t • v‖ = ‖(c + t • v) - c‖ := by congr 1; abel
     _ ≤ ‖c + t • v‖ + ‖c‖ := norm_sub_le _ _
     _ ≤ R + ‖c‖ := add_le_add (hR _ hmem) le_rfl
 rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hn
 have hteq : t * ‖v‖ = R + ‖c‖ + 1 := div_mul_cancel₀ _ (ne_of_gt hv0)
 linarith
lemma r8 {I : Type*} [Fintype I]
   (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) (hbounded : Bornology.IsBounded (cell a b))
   {c x : V} (hc : c ∈ cell a b) (hx : x ∈ cell a b) (hxc : x ≠ c) :
   ∃ (i : I) (t : ℝ), 1 ≤ t ∧
     c + t • (x - c) ∈ cell a b ∧
     a i (c + t • (x - c)) = b i ∧ a i c < b i ∧
     x ∈ segment ℝ c (c + t • (x - c)) :=
 Ro a b hc hx
   (z9 a b hbounded hc (sub_ne_zero.mpr hxc))
end BoundedRay
lemma Dq {I : Type*}
   (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) {c y z : E}
   (hy : y ∈ cell a b) (hz : z ∈ cell a b)
   (hyi : ∃ i, a i y = b i ∧ a i c < b i)
   (hzi : ∃ i, a i z = b i ∧ a i c < b i)
   {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
   (he : t • (y - c) = u • (z - c)) : t = u ∧ y = z := by
 obtain ⟨i, hiy, hic⟩ := hyi
 obtain ⟨j, hjz, hjc⟩ := hzi
 have he1 := congrArg (a i) he
 have he2 := congrArg (a j) he
 simp only [map_smul, map_sub, smul_eq_mul, hiy] at he1
 simp only [map_smul, map_sub, smul_eq_mul, hjz] at he2
 have htu : t ≤ u := by
   have hi := hz i
   have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hi (a i c)) hu.le
   nlinarith
 have hut : u ≤ t := by
   have hj := hy j
   have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hj (a j c)) ht.le
   nlinarith
 have h : t = u := le_antisymm htu hut
 refine ⟨h, ?_⟩
 rw [← h] at he
 have hdiff : y - c = z - c := by
   have hh := congrArg ((t⁻¹ : ℝ) • ·) he
   simpa [smul_smul, ne_of_gt ht] using hh
 exact sub_left_injective hdiff
lemma qz (f : E →ₗ[ℝ] ℝ) {S : Set E} {b : ℝ}
   (hS : ∀ x ∈ S, f x = b) {x : E} (hx : x ∈ affineSpan ℝ S) : f x = b := by
 refine affineSpan_induction hx hS ?_
 intro t u v w hu hv hw
 simp only [vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub, hu, hv, hw,
   sub_self, smul_zero, zero_add]
lemma fO (S : Set E) (f : E →ₗ[ℝ] ℝ) (b : ℝ)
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
   exact qz f (fun _ hy => hy.2)
     (convexHull_subset_affineSpan _ hx)
lemma iF {S : Set E} {c x : E}
   (hx : x ∈ convexHull ℝ (insert c S)) (hxc : x ≠ c) :
   ∃ y ∈ convexHull ℝ S, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
     x = c + t • (y-c) ∧ x ∈ segment ℝ c y := by
 have hS : S.Nonempty := by
   by_contra h
   rw [Set.not_nonempty_iff_eq_empty.mp h] at hx
   have : x = c := by simpa using hx
   exact hxc this
 rw [convexHull_insert hS, convexJoin_singleton_left] at hx
 obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp hx
 have hseg := hxy
 obtain ⟨u, t, hu, ht, hut, he⟩ := hxy
 have ht0 : t ≠ 0 := by
   intro ht0
   have hu1 : u = 1 := by linarith
   apply hxc
   simpa [ht0, hu1] using he.symm
 refine ⟨y, hy, t, lt_of_le_of_ne ht (Ne.symm ht0), by linarith, ?_, hseg⟩
 rw [← he, show u = 1-t by linarith, sub_smul, one_smul, smul_sub]
 abel
def g3 {I : Type*} (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
   (c : E) : Set E :=
 {y | y ∈ cell a b ∧ ∃ i, a i y = b i ∧ a i c < b i}
lemma rJ {I : Type*} (a : I → E →ₗ[ℝ] ℝ)
   (b : I → ℝ) (c : E) : c ∉ g3 a b c := by
 rintro ⟨_, i, he, hi⟩
 exact (ne_of_lt hi) he
lemma V6 {I : Type*} (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
   {c : E} {S T : Set E}
   (hS : convexHull ℝ S ⊆ g3 a b c)
   (hT : convexHull ℝ T ⊆ g3 a b c)
   (hST : convexHull ℝ S ∩ convexHull ℝ T ⊆ convexHull ℝ (S ∩ T)) :
   convexHull ℝ (insert c S) ∩ convexHull ℝ (insert c T) =
     convexHull ℝ (insert c (S ∩ T)) := by
 apply subset_antisymm
 · intro x hx
   by_cases hxc : x = c
   · subst x
     exact subset_convexHull ℝ _ (Set.mem_insert c _)
   obtain ⟨y, hy, t, ht, _, hxy, hseg⟩ :=
     iF hx.1 hxc
   obtain ⟨z, hz, u, hu, _, hxz, _⟩ :=
     iF hx.2 hxc
   have hray : t • (y-c) = u • (z-c) := by
     exact add_left_cancel (hxy.symm.trans hxz)
   have hyz := (Dq a b (hS hy).1 (hT hz).1
     (hS hy).2 (hT hz).2 ht hu hray).2
   have hyST : y ∈ convexHull ℝ (S ∩ T) := hST ⟨hy, hyz ▸ hz⟩
   exact (convex_convexHull ℝ _).segment_subset
     (subset_convexHull ℝ _ (Set.mem_insert c _))
     (convexHull_mono (Set.subset_insert c _) hyST) hseg
 · exact Set.subset_inter
     (convexHull_mono (Set.insert_subset_insert Set.inter_subset_left))
     (convexHull_mono (Set.insert_subset_insert Set.inter_subset_right))
lemma Ku {I : Type*} (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
   {c : E} {S T : Set E}
   (hS : convexHull ℝ S ⊆ g3 a b c)
   (hT : convexHull ℝ T ⊆ g3 a b c)
   (hST : convexHull ℝ S ∩ convexHull ℝ T ⊆ convexHull ℝ (S ∩ T)) :
   convexHull ℝ (insert c S) ∩ convexHull ℝ T = convexHull ℝ (S ∩ T) := by
 apply subset_antisymm
 · intro x hx
   have hxc : x ≠ c := by
     intro hh
     exact rJ a b c (hh ▸ hT hx.2)
   obtain ⟨y, hy, t, ht, _, hxy, _⟩ :=
     iF hx.1 hxc
   have hray : t • (y-c) = (1 : ℝ) • (x-c) := by
     rw [one_smul, hxy]
     abel
   have hyx := (Dq a b (hS hy).1 (hT hx.2).1
     (hS hy).2 (hT hx.2).2 ht zero_lt_one hray).2
   exact hST ⟨hyx ▸ hy, hx.2⟩
 · exact Set.subset_inter
     (convexHull_mono (Set.inter_subset_left.trans (Set.subset_insert c S)))
     (convexHull_mono Set.inter_subset_right)
lemma Lh {S : Set E} {c : E}
   (hS : AffineIndependent ℝ ((↑) : S → E)) (hc : c ∉ affineSpan ℝ S) :
   AffineIndependent ℝ (fun x : (insert c S : Set E) => (x : E)) := by
 let i : (insert c S : Set E) := ⟨c, Set.mem_insert c S⟩
 let f : {j : (insert c S : Set E) // j ≠ i} → S := fun j =>
   ⟨j.val.val, by
     rcases j.val.property with he | hm
     · exact False.elim (j.property (Subtype.ext he))
     · exact hm⟩
 have hf : Function.Injective f := by
   intro j k hjk
   apply Subtype.ext
   apply Subtype.ext
   exact congrArg (fun z : S => (z : E)) hjk
 have hi : AffineIndependent ℝ (fun j : {j : (insert c S : Set E) // j ≠ i} =>
     (j.val : E)) := hS.comp_embedding ⟨f, hf⟩
 apply hi.affineIndependent_of_notMem_span
 intro hmem
 apply hc
 apply affineSpan_mono ℝ (s₁ := (fun x : (insert c S : Set E) => (x : E)) '' {j | j ≠ i})
   (s₂ := S) ?_ hmem
 rintro x ⟨j, hj, rfl⟩
 exact (f ⟨j, hj⟩).property
variable [DecidableEq E]
def sw (B : Geometry.SimplicialComplex ℝ E) (c : E) : Set (Finset E) :=
 {{c}} ∪ B.faces ∪ (fun s => insert c s) '' B.faces
lemma jc (B : Geometry.SimplicialComplex ℝ E) (c : E) (s : Finset E) :
   s ∈ sw B c ↔ s = {c} ∨ s ∈ B.faces ∨ ∃ t ∈ B.faces, s = insert c t := by
 simp only [sw, Set.mem_union, Set.mem_singleton_iff, Set.mem_image]
 aesop
lemma Ph (B : Geometry.SimplicialComplex ℝ E) (c : E) :
   IsRelLowerSet (sw B c) Finset.Nonempty := by
 intro s hs
 rw [jc] at hs
 have hpos : s.Nonempty := by
   rcases hs with rfl | hs | ⟨t, _, rfl⟩
   · exact Finset.singleton_nonempty _
   · exact B.nonempty_of_mem_faces hs
   · exact Finset.insert_nonempty _ _
 refine ⟨hpos, ?_⟩
 intro t hts ht
 rw [jc]
 rcases hs with rfl | hs | ⟨u, hu, rfl⟩
 · left
   exact Finset.Subset.antisymm hts (Finset.singleton_subset_iff.mpr
     (by obtain ⟨x, hx⟩ := ht; simpa only [Finset.mem_singleton.mp (hts hx)] using hx))
 · exact Or.inr (Or.inl (B.down_closed hs hts ht))
 · by_cases hct : c ∈ t
   · by_cases he : t.erase c = ∅
     · exact Or.inl ((Finset.erase_eq_empty_iff t c).mp he |>.resolve_left ht.ne_empty)
     · right; right
       refine ⟨t.erase c, B.down_closed hu ?_ (Finset.nonempty_iff_ne_empty.mpr he),
         (Finset.insert_erase hct).symm⟩
       intro x hx
       exact (Finset.mem_insert.mp (hts (Finset.mem_of_mem_erase hx))).resolve_left
         (Finset.ne_of_mem_erase hx)
   · right; left
     apply B.down_closed hu _ ht
     intro x hx
     rcases Finset.mem_insert.mp (hts hx) with rfl | hu'
     · exact False.elim (hct hx)
     · exact hu'
lemma rT {I : Type*}
   (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
   (B : Geometry.SimplicialComplex ℝ E) (c : E)
   (hB : B.space ⊆ g3 a b c) {s : Finset E} (hs : s ∈ sw B c) :
   c ∈ convexHull ℝ (s : Set E) ↔ c ∈ s := by
 constructor
 · intro hc
   rcases (jc B c s).mp hs with rfl | hs | ⟨t, _, rfl⟩
   · exact Finset.mem_singleton_self _
   · exact False.elim (rJ a b c
       (hB (B.convexHull_subset_space hs hc)))
   · exact Finset.mem_insert_self _ _
 · intro hc
   exact subset_convexHull ℝ (s : Set E) hc
lemma Nl {I : Type*}
   (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
   (B : Geometry.SimplicialComplex ℝ E) (c : E)
   (hB : B.space ⊆ g3 a b c)
   {s t : Finset E} (hs : s ∈ sw B c) (ht : t ∈ sw B c) :
   convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
     convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
 intro x hx
 by_cases hxc : x = c
 · subst x
   exact subset_convexHull ℝ _
     ⟨(rT a b B c hB hs).mp hx.1,
      (rT a b B c hB ht).mp hx.2⟩
 have hnotS : s ≠ {c} := by
   intro hh
   apply hxc
   simpa [hh] using hx.1
 have hnotT : t ≠ {c} := by
   intro hh
   apply hxc
   simpa [hh] using hx.2
 have hs' := ((jc B c s).mp hs).resolve_left hnotS
 have ht' := ((jc B c t).mp ht).resolve_left hnotT
 have hcone (u v : Finset E) (hu : u ∈ B.faces) (hv : v ∈ B.faces) :=
   V6 a b (B.convexHull_subset_space hu |>.trans hB)
     (B.convexHull_subset_space hv |>.trans hB) (B.inter_subset_convexHull hu hv)
 have hmixed (u v : Finset E) (hu : u ∈ B.faces) (hv : v ∈ B.faces) :=
   Ku a b (B.convexHull_subset_space hu |>.trans hB)
     (B.convexHull_subset_space hv |>.trans hB) (B.inter_subset_convexHull hu hv)
 rcases hs' with hs | ⟨u, hu, rfl⟩ <;> rcases ht' with ht | ⟨v, hv, rfl⟩
 · exact B.inter_subset_convexHull hs ht hx
 · have hh : x ∈ convexHull ℝ ((v : Set E) ∩ s) := by
     rw [← hmixed v s hv hs]
     exact ⟨by simpa only [Finset.coe_insert] using hx.2, hx.1⟩
   exact convexHull_mono (by intro y hy; exact ⟨hy.2, Finset.mem_insert_of_mem hy.1⟩) hh
 · have hh : x ∈ convexHull ℝ ((u : Set E) ∩ t) := by
     rw [← hmixed u t hu ht]
     exact ⟨by simpa only [Finset.coe_insert] using hx.1, hx.2⟩
   exact convexHull_mono (by intro y hy; exact ⟨Finset.mem_insert_of_mem hy.1, hy.2⟩) hh
 · have hh : x ∈ convexHull ℝ (insert c ((u : Set E) ∩ v)) := by
     rw [← hcone u v hu hv]
     simpa only [Finset.coe_insert] using hx
   apply convexHull_mono _ hh
   intro y hy
   rcases hy with rfl | hy
   · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
   · exact ⟨Finset.mem_insert_of_mem hy.1, Finset.mem_insert_of_mem hy.2⟩
def Ep {I : Type*} (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
   (B : Geometry.SimplicialComplex ℝ E) (c : E)
   (hB : B.space ⊆ g3 a b c)
   (hspan : ∀ s ∈ B.faces, c ∉ affineSpan ℝ (s : Set E)) :
   Geometry.SimplicialComplex ℝ E where
 faces := sw B c
 isRelLowerSet_faces := Ph B c
 indep := by
   intro s hs
   rcases (jc B c s).mp hs with rfl | hs | ⟨t, ht, rfl⟩
   · exact affineIndependent_of_subsingleton ℝ _
   · exact B.indep hs
   · have hh := Lh (B.indep ht) (hspan t ht)
     rw [← Finset.coe_insert] at hh
     exact hh
 inter_subset_convexHull := Nl a b B c hB
lemma SZ {I : Type*} (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
   (B : Geometry.SimplicialComplex ℝ E) (c : E)
   (hB : B.space ⊆ g3 a b c)
   (hspan : ∀ s ∈ B.faces, c ∉ affineSpan ℝ (s : Set E))
   (hfinite : B.faces.Finite) : (Ep a b B c hB hspan).faces.Finite := by
 exact ((Set.finite_singleton _).union hfinite).union (hfinite.image _)
omit [DecidableEq E] in
lemma nL {I : Type*}
   (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
   (B : Geometry.SimplicialComplex ℝ E) (c : E)
   (hB : B.space ⊆ g3 a b c)
   {s : Finset E} (hs : s ∈ B.faces) : c ∉ affineSpan ℝ (s : Set E) := by
 have hn := B.nonempty_of_mem_faces hs
 obtain ⟨_, i, hi, hic⟩ := hB (B.convexHull_subset_space hs
   (d6 hn))
 have hle : ∀ x ∈ s, a i x ≤ b i := fun x hx =>
   (hB (B.subset_space hs hx)).1 i
 have he := (pW (a i) hn hle).mp hi
 intro hc
 exact (ne_of_lt hic) (qz (a i) he hc)
lemma JO {I : Type*}
   (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
   (B : Geometry.SimplicialComplex ℝ E) (c : E)
   (hB : B.space ⊆ g3 a b c)
   (hspan : ∀ s ∈ B.faces, c ∉ affineSpan ℝ (s : Set E)) (x : E) :
   x ∈ (Ep a b B c hB hspan).space ↔
     x = c ∨ ∃ y ∈ B.space, x ∈ segment ℝ c y := by
 classical
 constructor
 · intro hx
   by_cases hxc : x = c
   · exact Or.inl hxc
   right
   obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
   rcases (jc B c s).mp hs with rfl | hs | ⟨t, ht, rfl⟩
   · exact (hxc (by simpa using hx)).elim
   · exact ⟨x, B.convexHull_subset_space hs hx, right_mem_segment _ _ _⟩
   · obtain ⟨y, hy, _, _, _, _, hxy⟩ :=
       iF (by simpa using hx) hxc
     exact ⟨y, B.convexHull_subset_space ht hy, hxy⟩
 · intro hh
   rcases hh with hxc | ⟨y, hy, hx⟩
   · subst x
     apply Geometry.SimplicialComplex.mem_space_iff.mpr
     exact ⟨{c}, (jc B c {c}).mpr (Or.inl rfl), by simp⟩
   · obtain ⟨s, hs, hy⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hy
     apply Geometry.SimplicialComplex.mem_space_iff.mpr
     refine ⟨insert c s, (jc B c _).mpr (Or.inr (Or.inr ⟨s, hs, rfl⟩)), ?_⟩
     apply (convex_convexHull ℝ (insert c s : Finset E)).segment_subset _ _ hx
     · exact subset_convexHull ℝ _ (Finset.mem_insert_self _ _)
     · exact convexHull_mono (by intro z hz; exact Finset.mem_insert_of_mem hz) hy
omit [DecidableEq E] in
lemma UN {I : Type*} (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) :
   Convex ℝ (cell a b) := by
 intro x hx y hy r s hr hs hrs i
 simp only [map_add, map_smul, smul_eq_mul]
 calc
   r * a i x + s * a i y ≤ r * b i + s * b i :=
     add_le_add (mul_le_mul_of_nonneg_left (hx i) hr)
       (mul_le_mul_of_nonneg_left (hy i) hs)
   _ = b i := by rw [← add_mul, hrs, one_mul]
lemma Jy {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
   [DecidableEq V]
   {I : Type*} [Fintype I] (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
   (hbounded : Bornology.IsBounded (cell a b))
   (B : Geometry.SimplicialComplex ℝ V) (c : V) (hc : c ∈ cell a b)
   (hB : B.space = g3 a b c) :
   (Ep a b B c hB.subset
     (fun _ hs => nL a b B c hB.subset hs)).space
     = cell a b := by
 ext x
 rw [JO]
 constructor
 · rintro (rfl | ⟨y, hy, hx⟩)
   · exact hc
   · exact (UN a b).segment_subset hc (hB.subset hy).1 hx
 · intro hx
   by_cases hxc : x = c
   · exact Or.inl hxc
   obtain ⟨i, t, _, hy, hi, hic, hxy⟩ :=
     r8 a b hbounded hc hx hxc
   exact Or.inr ⟨c + t • (x-c), hB.symm.subset ⟨hy, i, hi, hic⟩, hxy⟩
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
def bC (B : Geometry.SimplicialComplex ℝ E) (P : Set E) :
   Geometry.SimplicialComplex ℝ E where
 faces := {s | s ∈ B.faces ∧ (s : Set E) ⊆ P}
 isRelLowerSet_faces := by
   intro s hs
   refine ⟨B.nonempty_of_mem_faces hs.1, ?_⟩
   intro t hts ht
   exact ⟨B.down_closed hs.1 hts ht, fun _ hx => hs.2 (hts hx)⟩
 indep hs := B.indep hs.1
 inter_subset_convexHull hs ht := B.inter_subset_convexHull hs.1 ht.1
lemma lC (B : Geometry.SimplicialComplex ℝ E) (P : Set E)
   (hB : B.faces.Finite) : (bC B P).faces.Finite :=
 hB.subset (fun _ hs => hs.1)
def Eo (B C : Geometry.SimplicialComplex ℝ E)
   (hcross : ∀ s ∈ B.faces, ∀ t ∈ C.faces,
     convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
       convexHull ℝ ((s : Set E) ∩ (t : Set E))) :
   Geometry.SimplicialComplex ℝ E where
 faces := B.faces ∪ C.faces
 isRelLowerSet_faces := by
   intro s hs
   rcases hs with hs | hs
   · exact ⟨B.nonempty_of_mem_faces hs, fun _ ht hn => Or.inl (B.down_closed hs ht hn)⟩
   · exact ⟨C.nonempty_of_mem_faces hs, fun _ ht hn => Or.inr (C.down_closed hs ht hn)⟩
 indep := by
   intro s hs
   exact hs.elim B.indep C.indep
 inter_subset_convexHull := by
   intro s t hs ht
   rcases hs with hs | hs <;> rcases ht with ht | ht
   · exact B.inter_subset_convexHull hs ht
   · exact hcross s hs t ht
   · simpa only [Set.inter_comm] using hcross t ht s hs
   · exact C.inter_subset_convexHull hs ht
lemma RJ (B C : Geometry.SimplicialComplex ℝ E)
   (hcross : ∀ s ∈ B.faces, ∀ t ∈ C.faces,
     convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
       convexHull ℝ ((s : Set E) ∩ (t : Set E)))
   (hB : B.faces.Finite) (hC : C.faces.Finite) :
   (Eo B C hcross).faces.Finite := hB.union hC
lemma Uh (B C : Geometry.SimplicialComplex ℝ E)
   (hcross : ∀ s ∈ B.faces, ∀ t ∈ C.faces,
     convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
       convexHull ℝ ((s : Set E) ∩ (t : Set E))) :
   (Eo B C hcross).space = B.space ∪ C.space := by
 ext x
 simp only [Geometry.SimplicialComplex.mem_space_iff, Set.mem_union,
   show (Eo B C hcross).faces = B.faces ∪ C.faces from rfl]
 aesop
end Restriction
section Trace
def dL (B : Geometry.SimplicialComplex ℝ E) (P : Set E) : Prop :=
 ∀ s ∈ B.faces, convexHull ℝ (s : Set E) ∩ P = convexHull ℝ ((s : Set E) ∩ P)
lemma g7 (B : Geometry.SimplicialComplex ℝ E)
   (P : Set E) (h : dL B P) :
   (bC B P).space = B.space ∩ P := by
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
lemma sK (s : Finset E) (P Q : Set E)
   (hsP : convexHull ℝ (s : Set E) ⊆ P) (f : E →ₗ[ℝ] ℝ) (b : ℝ)
   (hf : ∀ x ∈ P, f x ≤ b) (hface : P ∩ Q = P ∩ {x | f x = b}) :
   convexHull ℝ (s : Set E) ∩ Q = convexHull ℝ ((s : Set E) ∩ Q) := by
 have hiff (x : E) (hx : x ∈ P) : x ∈ Q ↔ f x = b := by
   constructor
   · intro hq
     exact (hface.subset ⟨hx, hq⟩).2
   · intro he
     exact (hface.symm.subset ⟨hx, he⟩).2
 calc
   _ = convexHull ℝ (s : Set E) ∩ {x | f x = b} := by
     ext x
     exact and_congr_right (fun hx => hiff x (hsP hx))
   _ = convexHull ℝ ((s : Set E) ∩ {x | f x = b}) :=
     fO _ f b (fun x hx => hf x (hsP (subset_convexHull _ _ hx)))
   _ = _ := by
     congr 1
     ext x
     exact and_congr_right (fun hx => (hiff x (hsP (subset_convexHull _ _ hx))).symm)
lemma DY (B : Geometry.SimplicialComplex ℝ E)
   (P Q : Set E) (hBP : B.space ⊆ P) (f : E →ₗ[ℝ] ℝ) (b : ℝ)
   (hf : ∀ x ∈ P, f x ≤ b) (hface : P ∩ Q = P ∩ {x | f x = b}) :
   dL B Q := by
 intro s hs
 exact sK s P Q ((B.convexHull_subset_space hs).trans hBP)
   f b hf hface
lemma LG (B C : Geometry.SimplicialComplex ℝ E)
   (P : Set E) (hB : dL B P) (hC : C.space ⊆ P)
   (hcommon : bC B P ≤ C)
   {s t : Finset E} (hs : s ∈ B.faces) (ht : t ∈ C.faces) :
   convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
     convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
 classical
 intro x hx
 let u := s.filter (· ∈ P)
 have hu : (u : Set E) = (s : Set E) ∩ P := by ext; simp [u]
 have hxu : x ∈ convexHull ℝ (u : Set E) := by
   rw [hu, ← hB s hs]
   exact ⟨hx.1, hC (C.convexHull_subset_space ht hx.2)⟩
 have hne : u.Nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxu⟩)
 have huB : u ∈ (bC B P).faces :=
   ⟨B.down_closed hs (Finset.filter_subset _ _) hne,
     fun _ hy => (Finset.mem_filter.mp hy).2⟩
 have hi := C.inter_subset_convexHull (hcommon huB) ht ⟨hxu, hx.2⟩
 apply convexHull_mono _ hi
 intro y hy
 exact ⟨(Finset.mem_filter.mp hy.1).1, hy.2⟩
end Trace
section GeneralBoundary
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma zX {I : Type*} [Fintype I]
   (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) (hbounded : Bornology.IsBounded (cell a b))
   {c x : V} (hc : c ∈ cell a b) (hx : x ∈ cell a b)
   (f : V →ₗ[ℝ] ℝ) (d : ℝ) (hf : ∀ y ∈ cell a b, f y ≤ d)
   (hfc : f c < d) (hfx : f x = d) : x ∈ g3 a b c := by
 have hxc : x ≠ c := by intro he; subst x; exact (ne_of_lt hfc) hfx
 obtain ⟨i, t, ht, hy, hi, hic, _⟩ := r8 a b hbounded hc hx hxc
 have hfy := hf _ hy
 simp only [map_add, map_smul, map_sub, smul_eq_mul, hfx] at hfy
 have ht1 : t = 1 := by nlinarith
 subst t
 simp only [one_smul, add_sub_cancel] at hi
 exact ⟨hx, i, hi, hic⟩
end GeneralBoundary
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
def bD (Q P : Set V) : Prop :=
 ∃ (f : V →ₗ[ℝ] ℝ) (b : ℝ), (∀ x ∈ P, f x ≤ b) ∧
   Q = P ∩ {x | f x = b}
lemma bD.subset {Q P : Set V} (h : bD Q P) : Q ⊆ P := by
 obtain ⟨f, b, _, rfl⟩ := h
 exact Set.inter_subset_left
lemma Ds (P : Set V) : bD P P := by
 refine ⟨0, 0, by simp, ?_⟩
 simp
lemma qA (s : Set V) (f : V →ₗ[ℝ] ℝ) (b : ℝ)
   (hf : ∀ x ∈ s, f x ≤ b) : ∀ x ∈ convexHull ℝ s, f x ≤ b := by
 intro x hx
 apply convexHull_min (s := s) (t := {y | f y ≤ b}) hf _ hx
 intro y hy z hz u v hu hv huv
 simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at *
 calc
   u * f y + v * f z ≤ u * b + v * b :=
     add_le_add (mul_le_mul_of_nonneg_left hy hu) (mul_le_mul_of_nonneg_left hz hv)
   _ = b := by rw [← add_mul, huv, one_mul]
lemma bD.Iw {s : Finset V} {Q R : Set V}
   (hQ : bD Q (convexHull ℝ (s : Set V)))
   (hR : bD R Q) : bD R (convexHull ℝ (s : Set V)) := by
 classical
 obtain ⟨f, b, hf, hQ⟩ := hQ
 obtain ⟨g, d, hg, hR⟩ := hR
 have hfv (x : V) (hx : x ∈ s) : f x ≤ b := hf x (subset_convexHull ℝ _ hx)
 have hgv (x : V) (hx : x ∈ s) (he : f x = b) : g x ≤ d := by
   apply hg
   rw [hQ]
   exact ⟨subset_convexHull ℝ _ hx, he⟩
 let M : ℝ := 1 + ∑ x ∈ s, |g x - d| / (b - f x)
 let k : V →ₗ[ℝ] ℝ := M • f + g
 have hk (x : V) : k x = M * f x + g x := by simp [k]
 have hstrict (x : V) (hx : x ∈ s) (he : f x ≠ b) : k x < M*b+d := by
   have hb : 0 < b - f x := sub_pos.mpr (lt_of_le_of_ne (hfv x hx) he)
   have hterm : |g x-d| / (b-f x) ≤ ∑ y ∈ s, |g y-d| / (b-f y) :=
     Finset.single_le_sum (fun y hy => div_nonneg (abs_nonneg (g y-d)) (sub_nonneg.mpr (hfv y hy))) hx
   have hratio : |g x-d| / (b-f x) < M := by dsimp [M]; linarith
   have hm := (div_lt_iff₀ hb).mp hratio
   rw [hk]
   have hab := le_abs_self (g x-d)
   nlinarith only [hm, hab]
 have hkv (x : V) (hx : x ∈ s) : k x ≤ M*b+d := by
   by_cases he : f x = b
   · rw [hk, he]
     linarith [hgv x hx he]
   · exact (hstrict x hx he).le
 have hkeq (x : V) (hx : x ∈ s) :
     k x = M*b+d ↔ f x = b ∧ g x = d := by
   by_cases he : f x = b
   · rw [hk, he]
     constructor
     · intro hh; exact ⟨rfl, by linarith⟩
     · rintro ⟨_, rfl⟩; rfl
   · exact iff_of_false (ne_of_lt (hstrict x hx he)) (fun hh => he hh.1)
 refine ⟨k, M*b+d, qA _ k _ hkv, ?_⟩
 have hvQ : Q = convexHull ℝ ((s : Set V) ∩ {x | f x = b}) := by
   rw [hQ, fO _ f b hfv]
 calc
   R = convexHull ℝ ((s : Set V) ∩ {x | f x = b}) ∩ {x | g x = d} := by rw [hR, hvQ]
   _ = convexHull ℝ (((s : Set V) ∩ {x | f x = b}) ∩ {x | g x = d}) :=
     fO _ g d (fun x hx => hgv x hx.1 hx.2)
   _ = convexHull ℝ ((s : Set V) ∩ {x | k x = M*b+d}) := by
     congr 1
     ext x
     constructor
     · rintro ⟨⟨hx, hfx⟩, hgx⟩
       exact ⟨hx, (hkeq x hx).mpr ⟨hfx, hgx⟩⟩
     · rintro ⟨hx, hkx⟩
       exact ⟨⟨hx, ((hkeq x hx).mp hkx).1⟩, ((hkeq x hx).mp hkx).2⟩
   _ = convexHull ℝ (s : Set V) ∩ {x | k x = M*b+d} :=
     (fO _ k _ hkv).symm
lemma bD.restrict {Q P S : Set V} (h : bD Q P)
   (hSP : S ⊆ P) : bD (S ∩ Q) S := by
 obtain ⟨f, b, hf, hQ⟩ := h
 refine ⟨f, b, fun x hx => hf x (hSP hx), ?_⟩
 ext x
 rw [hQ]
 exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hSP hx.1, hx.2⟩⟩
lemma bD.Vm {Q S P : Set V}
   (hQ : bD Q P) (hS : bD S P) :
   bD (Q ∩ S) P := by
 obtain ⟨f, b, hf, hQ⟩ := hQ
 obtain ⟨g, d, hg, hS⟩ := hS
 refine ⟨f+g, b+d, fun x hx => add_le_add (hf x hx) (hg x hx), ?_⟩
 ext x
 simp only [hQ, hS, Set.mem_inter_iff, Set.mem_ofPred_eq, LinearMap.add_apply]
 constructor
 · rintro ⟨⟨hxP, hfx⟩, _, hgx⟩
   exact ⟨hxP, by rw [hfx, hgx]⟩
 · rintro ⟨hxP, hfgx⟩
   exact ⟨⟨hxP, by linarith [hf x hxP, hg x hxP]⟩,
     hxP, by linarith [hf x hxP, hg x hxP]⟩
lemma bD.lZ {s : Finset V} {Q : Set V}
   (hQ : bD Q (convexHull ℝ (s : Set V))) :
   ∃ t : Finset V, t ⊆ s ∧ Q = convexHull ℝ (t : Set V) := by
 classical
 obtain ⟨f, b, hf, he⟩ := hQ
 refine ⟨s.filter (fun x => f x = b), Finset.filter_subset _ _, ?_⟩
 rw [he, fO _ f b (fun x hx => hf x (subset_convexHull ℝ _ hx))]
 congr 1
 ext x
 simp
lemma Nq (s : Finset V) :
   {Q : Set V | Q.Nonempty ∧ bD Q (convexHull ℝ (s : Set V))}.Finite := by
 classical
 apply ((s.powerset.image (fun t : Finset V => convexHull ℝ (t : Set V))).finite_toSet).subset
 intro Q hQ
 obtain ⟨t, ht, rfl⟩ := hQ.2.lZ
 exact Finset.mem_image_of_mem (fun t : Finset V => convexHull ℝ (t : Set V))
   (Finset.mem_powerset.mpr ht)
lemma bD.z5 {s : Finset V} {P Q R S : Set V}
   (hQ : bD Q P) (hR : bD R S)
   (hPS : bD (P ∩ S) P)
   (hs : Q = convexHull ℝ (s : Set V)) : bD (Q ∩ R) Q := by
 have hQS : bD (Q ∩ S) Q := by
   have h := hPS.restrict hQ.subset
   have he : Q ∩ (P ∩ S) = Q ∩ S := by
     ext x
     exact ⟨fun hx => ⟨hx.1, hx.2.2⟩,
       fun hx => ⟨hx.1, hQ.subset hx.1, hx.2⟩⟩
   rwa [he] at h
 have hQR : bD ((Q ∩ S) ∩ R) (Q ∩ S) := hR.restrict Set.inter_subset_right
 have he : (Q ∩ S) ∩ R = Q ∩ R := by
   ext x
   exact ⟨fun hx => ⟨hx.1.1, hx.2⟩,
     fun hx => ⟨⟨hx.1, hR.subset hx.2⟩, hx.2⟩⟩
 rw [he] at hQR
 rw [hs] at hQS ⊢
 exact hQS.Iw (by simpa only [hs] using hQR)
structure gG (P : Set V) where
 n : ℕ
 a : Fin n → V →ₗ[ℝ] ℝ
 b : Fin n → ℝ
 mO : P = cell a b
 bounded : Bornology.IsBounded P
 center : V
 nQ : center ∈ P
 wA : ∀ (f : V →ₗ[ℝ] ℝ) (d : ℝ), (∀ x ∈ P, f x ≤ d) →
   f center = d → ∀ x ∈ P, f x = d
lemma Xg {I J : Type*} (e : I ≃ J) (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) :
   cell (fun j => a (e.symm j)) (fun j => b (e.symm j)) = cell a b := by
 ext x
 constructor
 · intro hx i
   simpa only [Equiv.symm_apply_apply] using hx (e i)
 · intro hx j
   exact hx (e.symm j)
noncomputable def gG.OJ {I : Type*} [Fintype I]
   (P : Set V) (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) (he : P = cell a b)
   (hb : Bornology.IsBounded P) (c : V) (hc : c ∈ P)
   (hcs : ∀ (f : V →ₗ[ℝ] ℝ) (d : ℝ), (∀ x ∈ P, f x ≤ d) →
     f c = d → ∀ x ∈ P, f x = d) : gG P where
 n := Fintype.card I
 a := fun i => a ((Fintype.equivFin I).symm i)
 b := fun i => b ((Fintype.equivFin I).symm i)
 mO := he.trans (Xg (Fintype.equivFin I) a b).symm
 bounded := hb
 center := c
 nQ := hc
 wA := hcs
lemma uW {s : Finset V} (hs : s.Nonempty)
   (f : V →ₗ[ℝ] ℝ) (d : ℝ)
   (hf : ∀ x ∈ convexHull ℝ (s : Set V), f x ≤ d)
   (hc : f (bY s) = d) :
   ∀ x ∈ convexHull ℝ (s : Set V), f x = d := by
 have hv := (pW f hs (fun x hx =>
   hf x (subset_convexHull ℝ _ hx))).mp hc
 intro x hx
 exact qz f hv (convexHull_subset_affineSpan (s : Set V) hx)
noncomputable def gG.Om {P Q : Set V} (p : gG P)
   (s : Finset V) (hs : P = convexHull ℝ (s : Set V))
   (hQ : bD Q P) (hne : Q.Nonempty) : gG Q := by
 classical
 refine Classical.choice ?_
 obtain ⟨f, d, hf, he⟩ := hQ
 let a' : Fin p.n ⊕ Bool → V →ₗ[ℝ] ℝ := Sum.elim p.a (fun j => if j then -f else f)
 let b' : Fin p.n ⊕ Bool → ℝ := Sum.elim p.b (fun j => if j then -d else d)
 have hcell : Q = cell a' b' := by
   ext x
   rw [he]
   constructor
   · rintro ⟨hx, hfx⟩ i
     change f x = d at hfx
     rcases i with i | i
     · exact (p.mO ▸ hx) i
     · cases i <;> simp [a', b', hfx]
   · intro hx
     refine ⟨?_, le_antisymm (hx (Sum.inr false)) ?_⟩
     · rw [p.mO]
       exact fun i => hx (Sum.inl i)
     · have hh := hx (Sum.inr true)
       simpa [a', b'] using hh
 have hQ' : bD Q (convexHull ℝ (s : Set V)) := hs ▸ ⟨f, d, hf, he⟩
 obtain ⟨t, _, ht⟩ := hQ'.lZ
 have htn : t.Nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp (ht ▸ hne))
 refine ⟨gG.OJ Q a' b' hcell (p.bounded.subset ?_) (bY t) ?_ ?_⟩
 · exact fun x hx => (he.subset hx).1
 · rw [ht]
   exact d6 htn
 · intro g c hg heq x hx
   rw [ht] at hg hx
   exact uW htn g c hg heq x hx
lemma gG.P8 {P Q : Set V} (p : gG P)
   (hQ : bD Q P) (hproper : Q ≠ P) :
   Q ⊆ g3 p.a p.b p.center := by
 obtain ⟨f, d, hf, hQ⟩ := hQ
 have hc : f p.center < d := lt_of_le_of_ne (hf _ p.nQ) (by
   intro he
   apply hproper
   rw [hQ]
   exact Set.inter_eq_left.mpr (fun x hx => p.wA f d hf he x hx))
 intro x hx
 have hPx : x ∈ P := (hQ.subset hx).1
 apply zX p.a p.b
   (p.mO ▸ p.bounded) (p.mO ▸ p.nQ) (p.mO ▸ hPx) f d
   (by simpa only [← p.mO] using hf) hc
 exact (hQ.subset hx).2
lemma gG.UC {P : Set V} (p : gG P)
   {x : V} (hx : x ∈ g3 p.a p.b p.center) :
   ∃ Q, bD Q P ∧ Q ≠ P ∧ x ∈ Q := by
 obtain ⟨hxp, i, hi, hic⟩ := hx
 refine ⟨P ∩ {y | p.a i y = p.b i}, ?_, ?_, ?_⟩
 · exact ⟨p.a i, p.b i, fun y hy => (p.mO ▸ hy) i, rfl⟩
 · intro he
   have hc := he.symm.subset p.nQ
   exact (ne_of_lt hic) hc.2
 · exact ⟨p.mO.symm ▸ hxp, hi⟩
structure kP (F : Finset (Set V)) : Prop where
 data : ∀ P ∈ F, Nonempty (gG P)
 faces : ∀ P ∈ F, ∀ Q, bD Q P → Q.Nonempty → Q ∈ F
 inter : ∀ P ∈ F, ∀ Q ∈ F, bD (P ∩ Q) P
lemma kP.W3 {F : Finset (Set V)}
   (hF : kP F) {P : Set V} (hm : Maximal (· ∈ F) P) :
   kP (F.erase P) := by
 classical
 refine ⟨fun Q hQ => hF.data Q (Finset.mem_of_mem_erase hQ), ?_, ?_⟩
 · intro Q hQ R hR hne
   apply Finset.mem_erase.mpr
   refine ⟨?_, hF.faces Q (Finset.mem_of_mem_erase hQ) R hR hne⟩
   intro he
   subst R
   have hQP : Q ⊆ P := hm.2 (Finset.mem_of_mem_erase hQ) hR.subset
   exact (Finset.mem_erase.mp hQ).1 (Set.Subset.antisymm hQP hR.subset)
 · intro Q hQ R hR
   exact hF.inter Q (Finset.mem_of_mem_erase hQ) R (Finset.mem_of_mem_erase hR)
def yT (F : Finset (Set V)) : Set V := {x | ∃ P ∈ F, x ∈ P}
structure dQ (F : Finset (Set V)) where
 complex : Geometry.SimplicialComplex ℝ V
 finite : complex.faces.Finite
 space : complex.space = yT F
 trace : ∀ P ∈ F, dL complex P
 carrier : ∀ s ∈ complex.faces, ∃ P ∈ F, convexHull ℝ (s : Set V) ⊆ P
lemma dQ.Dm {F : Finset (Set V)}
   (B : dQ F) (P : Set V)
   (hP : ∀ Q ∈ F, bD (Q ∩ P) Q) : dL B.complex P := by
 intro s hs
 obtain ⟨Q, hQ, hsQ⟩ := B.carrier s hs
 obtain ⟨f, b, hf, he⟩ := hP Q hQ
 exact sK s Q P hsQ f b hf he
noncomputable def dQ.extend {F : Finset (Set V)}
   (hF : kP F) {P : Set V} (hm : Maximal (· ∈ F) P)
   (B : dQ (F.erase P)) (p : gG P) : dQ F := by
 classical
 have hBP : dL B.complex P := B.Dm P (fun Q hQ =>
   hF.inter Q (Finset.mem_of_mem_erase hQ) P hm.1)
 let T := bC B.complex P
 have hT : T.space = g3 p.a p.b p.center := by
   rw [show T.space = B.complex.space ∩ P from
     g7 B.complex P hBP, B.space]
   ext x
   constructor
   · rintro ⟨⟨Q, hQ, hxQ⟩, hxP⟩
     have hproper : P ∩ Q ≠ P := by
       intro he
       have hPQ : P ⊆ Q := fun y hy => (he.symm.subset hy).2
       have hQP := hm.2 (Finset.mem_of_mem_erase hQ) hPQ
       exact (Finset.mem_erase.mp hQ).1 (Set.Subset.antisymm hQP hPQ)
     exact p.P8
       (hF.inter P hm.1 Q (Finset.mem_of_mem_erase hQ)) hproper ⟨hxP, hxQ⟩
   · intro hx
     obtain ⟨Q, hQ, hproper, hxQ⟩ := p.UC hx
     exact ⟨⟨Q, Finset.mem_erase.mpr ⟨hproper, hF.faces P hm.1 Q hQ ⟨x, hxQ⟩⟩,
       hxQ⟩, hQ.subset hxQ⟩
 have hspan : ∀ s ∈ T.faces, p.center ∉ affineSpan ℝ (s : Set V) :=
   fun s hs => nL p.a p.b T p.center hT.subset hs
 let C := Ep p.a p.b T p.center hT.subset hspan
 have hC : C.space = P := by
   rw [p.mO]
   exact Jy p.a p.b (p.mO ▸ p.bounded)
     T p.center (p.mO ▸ p.nQ) hT
 have hTC : T ≤ C := by
   intro s hs
   exact (jc T p.center s).mpr (Or.inr (Or.inl hs))
 have hcross : ∀ s ∈ B.complex.faces, ∀ t ∈ C.faces,
     convexHull ℝ (s : Set V) ∩ convexHull ℝ (t : Set V) ⊆
       convexHull ℝ ((s : Set V) ∩ (t : Set V)) :=
   fun _ hs _ ht => LG B.complex C P hBP hC.subset hTC hs ht
 refine ⟨Eo B.complex C hcross, ?_, ?_, ?_, ?_⟩
 · exact RJ B.complex C hcross B.finite
     (SZ p.a p.b T p.center hT.subset hspan
       (lC B.complex P B.finite))
 · rw [Uh, B.space, hC]
   ext x
   constructor
   · rintro (⟨Q, hQ, hxQ⟩ | hxP)
     · exact ⟨Q, Finset.mem_of_mem_erase hQ, hxQ⟩
     · exact ⟨P, hm.1, hxP⟩
   · rintro ⟨Q, hQ, hxQ⟩
     by_cases he : Q = P
     · exact Or.inr (he ▸ hxQ)
     · exact Or.inl ⟨Q, Finset.mem_erase.mpr ⟨he, hQ⟩, hxQ⟩
 · intro Q hQ s hs
   rcases hs with hs | hs
   · by_cases he : Q = P
     · exact he ▸ hBP s hs
     · exact B.trace Q (Finset.mem_erase.mpr ⟨he, hQ⟩) s hs
   · obtain ⟨f, b, hf, he⟩ := hF.inter P hm.1 Q hQ
     exact DY C P Q hC.subset f b hf he s hs
 · intro s hs
   rcases hs with hs | hs
   · obtain ⟨Q, hQ, hsQ⟩ := B.carrier s hs
     exact ⟨Q, Finset.mem_of_mem_erase hQ, hsQ⟩
   · exact ⟨P, hm.1, (C.convexHull_subset_space hs).trans hC.subset⟩
open scoped Classical
lemma dQ.Ve {F : Finset (Set V)}
   (hF : kP F) {P : Set V} (hm : Maximal (· ∈ F) P)
   (B : dQ (F.erase P)) (p : gG P) (s : Finset V) :
   s ∈ (B.extend hF hm p).complex.faces ↔
     s ∈ B.complex.faces ∨ s = {p.center} ∨
       ∃ t ∈ B.complex.faces, (t : Set V) ⊆ P ∧ s = insert p.center t := by
 classical
 change s ∈ B.complex.faces ∨ s ∈ sw (bC B.complex P) p.center ↔ _
 rw [jc]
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
lemma gG.Oa {P Q : Set V} (p : gG Q)
   (h : bD (Q ∩ P) Q) : p.center ∈ P ↔ Q ⊆ P := by
 constructor
 · intro hp
   obtain ⟨f, d, hf, he⟩ := h
   have hc := he.subset ⟨p.nQ, hp⟩
   intro x hx
   exact (he.symm.subset ⟨hx, p.wA f d hf hc.2 x hx⟩).2
 · intro h
   exact h p.nQ
noncomputable def e6 (F : Finset (Set V)) (c : Set V → V) : Set (Finset V) :=
 {s | ∃ t : Finset (Set V), t.Nonempty ∧ t ⊆ F ∧
     (t : Set (Set V)).Pairwise (fun P Q => P ⊆ Q ∨ Q ⊆ P) ∧ s = t.image c}
omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
lemma Gd {F : Finset (Set V)} {P : Set V}
   {c : Set V → V} {s : Finset V} (hs : s ∈ e6 (F.erase P) c) :
   s ∈ e6 F c := by
 classical
 obtain ⟨t, hne, hsub, hchain, he⟩ := hs
 exact ⟨t, hne, hsub.trans (Finset.erase_subset _ _), hchain, he⟩
omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
lemma SM {F : Finset (Set V)} {P : Set V}
   (hm : Maximal (· ∈ F) P) (c : Set V → V)
   (hc : ∀ Q ∈ F, c Q ∈ P ↔ Q ⊆ P) (s : Finset V) :
   s ∈ e6 F c ↔ s ∈ e6 (F.erase P) c ∨
     s = {c P} ∨ ∃ t ∈ e6 (F.erase P) c,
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
   · exact Gd hs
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
theorem AG (F : Finset (Set V))
   (hF : kP F) (c : Set V → V)
   (hcenters : ∀ P ∈ F, ∃ p : gG P, p.center = c P) :
   ∃ B : dQ F, B.complex.faces = e6 F c := by
 classical
 revert hF hcenters
 refine F.strongInductionOn ?_
 intro F ih hF hcenters
 by_cases hne : F.Nonempty
 · obtain ⟨P, hm⟩ := Finset.exists_maximal hne
   obtain ⟨B, hB⟩ := ih (F.erase P) (Finset.erase_ssubset hm.1)
     (hF.W3 hm) (fun Q hQ => hcenters Q (Finset.mem_of_mem_erase hQ))
   obtain ⟨p, hp⟩ := hcenters P hm.1
   refine ⟨B.extend hF hm p, ?_⟩
   ext s
   rw [dQ.Ve, hB, hp]
   exact (SM hm c (fun Q hQ => by
     obtain ⟨q, hq⟩ := hcenters Q hQ
     rw [← hq]
     exact q.Oa (hF.inter Q hQ P hm.1)) s).symm
 · have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
   subst F
   let B : dQ (∅ : Finset (Set V)) := {
     complex := ⊥
     finite := by simp [Geometry.SimplicialComplex.faces_bot]
     space := by ext x; simp [yT, Geometry.SimplicialComplex.space_bot]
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
noncomputable def jd (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) : Finset I :=
 Finset.univ.filter fun i => a i x = b i
lemma lQ (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) (i : I) :
   i ∈ jd a b x ↔ a i x = b i := by
 classical
 simp [jd]
lemma qO
   (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) {x y : E}
   (hx : x ∈ cell a b)
   (hactive : jd a b x = jd a b y) :
   ∃ t : ℝ, 0 < t ∧ x + t • (x - y) ∈ cell a b := by
 have hi (i : I) : ∀ᶠ t : ℝ in 𝓝 0, a i (x + t • (x - y)) ≤ b i := by
   by_cases h : a i x = b i
   · have hyi : a i y = b i := by
       rw [← lQ, ← hactive, lQ]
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
lemma kO
   (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) :
   Set.InjOn (jd a b) ((cell a b).extremePoints ℝ) := by
 intro x hx y hy hactive
 obtain ⟨t, ht, hz⟩ := qO a b hx.1 hactive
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
lemma Jw
   (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) :
   ((cell a b).extremePoints ℝ).Finite := by
 classical
 exact Set.Finite.of_injOn (t := Set.univ) (Set.mapsTo_univ _ _)
   (kO a b) Set.finite_univ
noncomputable def g4 (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) : Finset E :=
 (Jw a b).toFinset
@[simp] lemma qW
   (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) :
   x ∈ g4 a b ↔ x ∈ (cell a b).extremePoints ℝ :=
 Set.Finite.mem_toFinset _
variable [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
 [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
lemma Fo
   (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
   (hc : IsCompact (cell a b)) :
   cell a b = convexHull ℝ (g4 a b : Set E) := by
 have hv : Convex ℝ (cell a b) := by
   intro x hx y hy r s hr hs hrs i
   simp only [map_add, map_smul, smul_eq_mul]
   calc
     r * a i x + s * a i y ≤ r * b i + s * b i :=
       add_le_add (mul_le_mul_of_nonneg_left (hx i) hr)
         (mul_le_mul_of_nonneg_left (hy i) hs)
     _ = b i := by rw [← add_mul, hrs, one_mul]
 have he : (g4 a b : Set E) =
     (cell a b).extremePoints ℝ := by
   ext x
   exact qW a b x
 have h := closure_convexHull_extremePoints hc hv
 rw [← he, ((g4 a b).finite_toSet.isClosed_convexHull (𝕜 := ℝ)).closure_eq] at h
 exact h.symm
end CellVertices
section Arrangements
variable {V I J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [FiniteDimensional ℝ V] [Fintype I] [Fintype J]
omit [Fintype I] in
lemma WQ (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) : IsClosed (cell a b) := by
 have he : cell a b = ⋂ i, {x | a i x ≤ b i} := by ext x; simp [cell]
 rw [he]
 exact isClosed_iInter fun i => isClosed_le (a i).continuous_of_finiteDimensional continuous_const
lemma m9 (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
   (hb : Bornology.IsBounded (cell a b)) :
   cell a b = convexHull ℝ (g4 a b : Set V) :=
 Fo a b (Metric.isCompact_of_isClosed_isBounded (WQ a b) hb)
noncomputable def gG.ofBounded (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
   (hb : Bornology.IsBounded (cell a b)) (hne : (cell a b).Nonempty) :
   gG (cell a b) := by
 have he := m9 a b hb
 have hvn : (g4 a b).Nonempty :=
   Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp (he ▸ hne))
 exact gG.OJ _ a b rfl hb (bY (g4 a b))
   (he ▸ d6 hvn) (fun f d hf hc x hx =>
     uW hvn f d (he ▸ hf) hc x (he ▸ hx))
def gO (a : J → V →ₗ[ℝ] ℝ) (s : J → Bool) (j : J) : V →ₗ[ℝ] ℝ :=
 if s j then a j else -a j
def gW (b : J → ℝ) (s : J → Bool) (j : J) : ℝ :=
 if s j then b j else -b j
def gd (P : Set V) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
   (s : J → Bool) : Set V := P ∩ cell (gO a s) (gW b s)
lemma rW {P : Set V} (p : gG P)
   (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ) (s : J → Bool)
   (hne : (gd P a b s).Nonempty) :
   Nonempty (gG (gd P a b s)) ∧
   ∃ v : Finset V, gd P a b s = convexHull ℝ (v : Set V) := by
 let a' : Fin p.n ⊕ J → V →ₗ[ℝ] ℝ := Sum.elim p.a (gO a s)
 let b' : Fin p.n ⊕ J → ℝ := Sum.elim p.b (gW b s)
 have he : gd P a b s = cell a' b' := by
   ext x
   constructor
   · rintro ⟨hx, hy⟩ i
     cases i with
     | inl i => exact (p.mO ▸ hx) i
     | inr j => exact hy j
   · intro hx
     exact ⟨p.mO.symm ▸ (show x ∈ cell p.a p.b from fun i => hx (Sum.inl i)),
       fun j => hx (Sum.inr j)⟩
 have hb : Bornology.IsBounded (cell a' b') :=
   he ▸ p.bounded.subset Set.inter_subset_left
 exact ⟨⟨he ▸ gG.ofBounded a' b' hb (he ▸ hne)⟩,
   g4 a' b', he.trans (m9 a' b' hb)⟩
omit [FiniteDimensional ℝ V] in
lemma Lm (P : Set V) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
   (s t : J → Bool) : bD (gd P a b s ∩ gd P a b t)
     (gd P a b s) := by
 classical
 let T : Finset J := Finset.univ.filter fun j => s j ≠ t j
 let f : V →ₗ[ℝ] ℝ := ∑ j ∈ T, gO a s j
 let d : ℝ := ∑ j ∈ T, gW b s j
 have hle {x : V} (hx : x ∈ gd P a b s) : f x ≤ d := by
   simp only [f, LinearMap.sum_apply]
   exact Finset.sum_le_sum fun j _ => hx.2 j
 have heq {x : V} (hx : x ∈ gd P a b s) :
     f x = d ↔ ∀ j ∈ T, gO a s j x = gW b s j := by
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
     simp only [hs', ht', gO, gW, Bool.false_eq_true, ↓reduceIte,
       LinearMap.neg_apply, ne_eq, not_true_eq_false] at hst hs ht ⊢ <;> linarith
 · rintro ⟨hxs, hfx⟩
   refine ⟨hxs, hxs.1, ?_⟩
   intro j
   by_cases hst : s j = t j
   · simpa only [gO, gW, ← hst] using hxs.2 j
   · have hjeq := (heq hxs).mp hfx j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hst⟩)
     cases hs' : s j <;> cases ht' : t j <;>
       simp only [hs', ht', gO, gW, Bool.false_eq_true, ↓reduceIte,
         LinearMap.neg_apply, not_true_eq_false] at hst hjeq ⊢ <;> linarith
omit [Fintype J] [FiniteDimensional ℝ V] in
lemma WT (P : Set V) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ) :
   P = ⋃ s : J → Bool, gd P a b s := by
 classical
 ext x
 constructor
 · intro hx
   apply Set.mem_iUnion.mpr
   refine ⟨fun j => decide (a j x ≤ b j), hx, ?_⟩
   intro j
   by_cases h : a j x ≤ b j
   · simp [gO, gW, h]
   · simp only [gO, gW, h, decide_false, Bool.false_eq_true,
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
lemma bD.inter_restrict {P Q S : Set V}
   (h : bD (P ∩ Q) P) (hSP : S ⊆ P) : bD (S ∩ Q) S := by
 have hh := h.restrict hSP
 convert hh using 1
 ext x
 exact ⟨fun hx => ⟨hx.1, hSP hx.1, hx.2⟩, fun hx => ⟨hx.1, hx.2.2⟩⟩
omit [FiniteDimensional ℝ V] in
lemma pO {P Q : Set V}
   (hPQ : bD (P ∩ Q) P) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
   (s t : J → Bool) : bD
     (gd P a b s ∩ gd Q a b t) (gd P a b s) := by
 have hQ := hPQ.inter_restrict (show gd P a b s ⊆ P from Set.inter_subset_left)
 have hT := Lm P a b s t
 have hh := hQ.Vm hT
 convert hh using 1
 ext x
 simp only [gd, Set.mem_inter_iff]
 tauto
noncomputable def dD (A : Finset (Set V))
   (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ) : Finset (Set V) := by
 classical
 exact ((A ×ˢ Finset.univ).image (fun ps : Set V × (J → Bool) => gd ps.1 a b ps.2)).filter
   Set.Nonempty
omit [FiniteDimensional ℝ V] in
lemma dN (A : Finset (Set V)) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
   (Q : Set V) : Q ∈ dD A a b ↔
     ∃ P ∈ A, ∃ s : J → Bool, Q = gd P a b s ∧ Q.Nonempty := by
 classical
 simp only [dD, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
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
lemma i7 (f : V →ᵃ[ℝ] ℝ) (x : V) : f x = f.linear x + f 0 := by
 exact congrFun f.decomp x
theorem Pw (s : Finset V) (hs : s.Nonempty)
   (hi : AffineIndependent ℝ ((↑) : s → V)) :
   Nonempty (gG (convexHull ℝ (s : Set V))) := by
 classical
 obtain ⟨t, hst, htind, httop⟩ :=
   exists_subset_affineIndependent_affineSpan_eq_top hi
 let B : AffineBasis t ℝ V := ⟨Subtype.val, htind, by simpa using httop⟩
 let : Finite t := B.finite
 let : Fintype t := Fintype.ofFinite t
 let v : Finset V := (B.finite_set).toFinset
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
     have hd := i7 (B.coord i) x
     have hc := hx i
     change -(B.coord i).linear x ≤ B.coord i 0
     linarith
   · intro hx i
     have hd := i7 (B.coord i) x
     have hc : -(B.coord i).linear x ≤ B.coord i 0 := hx i
     linarith
 have hfull_ne : (cell a b).Nonempty := by
   apply hfull ▸ ((convexHull_nonempty_iff).mpr ?_)
   obtain ⟨x, hx⟩ := hs
   exact ⟨x, by rw [hv]; exact hst hx⟩
 have hbounded : Bornology.IsBounded (cell a b) := by
   rw [← hfull]
   exact (v.finite_toSet.isCompact_convexHull ℝ).isBounded
 let p : gG (convexHull ℝ (v : Set V)) :=
   hfull ▸ gG.ofBounded a b hbounded hfull_ne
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
   have hd := i7 f x
   change f x = if x ∈ s then 1 else 0 at hh
   split_ifs at hh <;> linarith
 have he : (v : Set V) ∩ {x | f.linear x = 1-f 0} = (s : Set V) := by
   ext x
   constructor
   · rintro ⟨hx, he⟩
     have hxt : x ∈ t := hv ▸ hx
     have hh := hf_basis ⟨x, hxt⟩
     have hd := i7 f x
     change f x = if x ∈ s then 1 else 0 at hh
     by_contra hxs
     change x ∉ s at hxs
     rw [if_neg hxs] at hh
     change f.linear x = 1-f 0 at he
     linarith
   · intro hx
     have hxt := hst hx
     refine ⟨by rw [hv]; exact hxt, ?_⟩
     have hh := hf_basis ⟨x, hxt⟩
     have hd := i7 f x
     change f x = if x ∈ s then 1 else 0 at hh
     change x ∈ s at hx
     rw [if_pos hx] at hh
     change f.linear x = 1-f 0
     linarith
 have hface : bD (convexHull ℝ (s : Set V))
     (convexHull ℝ (v : Set V)) := by
   refine ⟨f.linear, 1-f 0, qA _ _ _ hle, ?_⟩
   rw [fO _ f.linear (1-f 0) hle, he]
 exact ⟨p.Om v rfl hface (convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr hs))⟩
omit [FiniteDimensional ℝ V] in
lemma K5 (s t : Finset V)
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
lemma wN (s t : Finset V)
   (hi : AffineIndependent ℝ ((↑) : s → V)) (ht : t ⊆ s) :
   bD (convexHull ℝ (t : Set V)) (convexHull ℝ (s : Set V)) := by
 classical
 obtain ⟨f, hf⟩ := K5 s t hi
 have hle : ∀ x ∈ (s : Set V), f.linear x ≤ 1-f 0 := by
   intro x hx
   have hh := hf x hx
   have hd := i7 f x
   split_ifs at hh <;> linarith
 refine ⟨f.linear, 1-f 0, qA _ _ _ hle, ?_⟩
 rw [fO _ f.linear (1-f 0) hle]
 congr 1
 ext x
 constructor
 · intro hx
   refine ⟨ht hx, ?_⟩
   have hh := hf x (ht hx)
   have hd := i7 f x
   change x ∈ t at hx
   rw [if_pos hx] at hh
   change f.linear x = 1-f 0
   linarith
 · rintro ⟨hx, he⟩
   have hh := hf x hx
   have hd := i7 f x
   change f.linear x = 1-f 0 at he
   by_contra hxt
   change x ∉ t at hxt
   rw [if_neg hxt] at hh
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
noncomputable def jW (P : Set V) : Finset V :=
 if h : (P.extremePoints ℝ).Finite then h.toFinset else ∅
noncomputable def cZ (P : Set V) : V := bY (jW P)
lemma lO {P : Set V} (hP : (P.extremePoints ℝ).Finite) :
   (jW P : Set V) = P.extremePoints ℝ := by
 simp [jW, hP]
lemma lW (s : Finset V) :
   ((convexHull ℝ (s : Set V)).extremePoints ℝ).Finite :=
 s.finite_toSet.subset extremePoints_convexHull_subset
lemma iJ (s : Finset V) :
   convexHull ℝ (s : Set V) =
     convexHull ℝ (jW (convexHull ℝ (s : Set V)) : Set V) := by
 have hfin := lW s
 rw [lO hfin]
 have hk := closure_convexHull_extremePoints (s.finite_toSet.isCompact_convexHull ℝ)
   (convex_convexHull ℝ (s : Set V))
 rw [(hfin.isClosed_convexHull ℝ).closure_eq] at hk
 exact hk.symm
lemma qN {s : Finset V} (hs : s.Nonempty) :
   cZ (convexHull ℝ (s : Set V)) ∈ convexHull ℝ (s : Set V) := by
 have hne : (jW (convexHull ℝ (s : Set V))).Nonempty := by
   apply Finset.coe_nonempty.mp
   have hh : (convexHull ℝ (s : Set V)).Nonempty :=
     convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr hs)
   exact convexHull_nonempty_iff.mp ((iJ s) ▸ hh)
 exact (iJ s).symm.subset (d6 hne)
lemma ow {s : Finset V} (hs : s.Nonempty)
   (f : V →ₗ[ℝ] ℝ) (d : ℝ)
   (hf : ∀ x ∈ convexHull ℝ (s : Set V), f x ≤ d)
   (he : f (cZ (convexHull ℝ (s : Set V))) = d) :
   ∀ x ∈ convexHull ℝ (s : Set V), f x = d := by
 have hne : (jW (convexHull ℝ (s : Set V))).Nonempty := by
   apply Finset.coe_nonempty.mp
   have hh : (convexHull ℝ (s : Set V)).Nonempty :=
     convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr hs)
   exact convexHull_nonempty_iff.mp ((iJ s) ▸ hh)
 intro x hx
 exact uW hne f d ((iJ s) ▸ hf)
   he x ((iJ s) ▸ hx)
variable [FiniteDimensional ℝ V]
noncomputable def gG.canonical {P : Set V} (p : gG P) : gG P := by
 let v := g4 p.a p.b
 have he : P = convexHull ℝ (v : Set V) := p.mO.trans
   (m9 p.a p.b (p.mO ▸ p.bounded))
 have hv : v.Nonempty := Finset.coe_nonempty.mp
   (convexHull_nonempty_iff.mp (he ▸ (show P.Nonempty from ⟨p.center, p.nQ⟩)))
 exact { p with
   center := cZ P
   nQ := by rw [he]; exact qN hv
   wA := by
     rw [he]
     exact fun f d hf he => ow hv f d hf he }
theorem w9 (F : Finset (Set V))
   (hF : kP F) :
   ∃ B : dQ F, B.complex.faces = e6 F cZ := by
 apply AG F hF cZ
 intro P hP
 obtain ⟨p⟩ := hF.data P hP
 exact ⟨p.canonical, rfl⟩
omit [FiniteDimensional ℝ V] [NormedAddCommGroup V] [NormedSpace ℝ V] in
lemma RH (F : Finset (Set V)) (c : Set V → V) (P : Set V)
   (hc : ∀ Q ∈ F, c Q ∈ P ↔ Q ⊆ P) (s : Finset V) :
   s ∈ e6 F c ∧ (s : Set V) ⊆ P ↔
     s ∈ e6 (F.filter fun Q => Q ⊆ P) c := by
 classical
 constructor
 · rintro ⟨⟨t, hne, hsub, hchain, rfl⟩, hP⟩
   refine ⟨t, hne, ?_, hchain, rfl⟩
   intro Q hQ
   exact Finset.mem_filter.mpr ⟨hsub hQ,
     (hc Q (hsub hQ)).mp (hP (Finset.mem_image_of_mem c hQ))⟩
 · rintro ⟨t, hne, hsub, hchain, rfl⟩
   refine ⟨⟨t, hne, hsub.trans (Finset.filter_subset _ _), hchain, rfl⟩, ?_⟩
   intro x hx
   obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hx
   have hh := Finset.mem_filter.mp (hsub hQ)
   exact (hc Q hh.1).mpr hh.2
end CanonicalCenters
section CanonicalFaceFamilies
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [NormedAddCommGroup W] [NormedSpace ℝ W]
noncomputable def EY (P : Set V) : Finset (Set V) :=
 if h : {Q : Set V | Q.Nonempty ∧ bD Q P}.Finite then h.toFinset else ∅
noncomputable def d5 (A : Finset (Set V)) : Finset (Set V) :=
 A.biUnion EY
lemma tL {P Q : Set V} (hP : ∃ s : Finset V, P = convexHull ℝ (s : Set V)) :
   Q ∈ EY P ↔ Q.Nonempty ∧ bD Q P := by
 obtain ⟨s, rfl⟩ := hP
 simp [EY, Nq s]
lemma oz (A : Finset (Set V))
   (hvertices : ∀ P ∈ A, ∃ s : Finset V, P = convexHull ℝ (s : Set V)) (Q : Set V) :
   Q ∈ d5 A ↔ ∃ P ∈ A, Q.Nonempty ∧ bD Q P := by
 simp only [d5, Finset.mem_biUnion]
 constructor
 · rintro ⟨P, hP, hQ⟩
   exact ⟨P, hP, (tL (hvertices P hP)).mp hQ⟩
 · rintro ⟨P, hP, hQ⟩
   exact ⟨P, hP, (tL (hvertices P hP)).mpr hQ⟩
theorem Kz (A : Finset (Set V))
   (hdata : ∀ P ∈ A, Nonempty (gG P))
   (hvertices : ∀ P ∈ A, ∃ s : Finset V, P = convexHull ℝ (s : Set V))
   (hinter : ∀ P ∈ A, ∀ Q ∈ A, bD (P ∩ Q) P) :
   kP (d5 A) := by
 have hmem := oz A hvertices
 refine ⟨?_, ?_, ?_⟩
 · intro Q hQ
   obtain ⟨P, hP, hne, hQP⟩ := (hmem Q).mp hQ
   obtain ⟨p⟩ := hdata P hP
   obtain ⟨s, hs⟩ := hvertices P hP
   exact ⟨p.Om s hs hQP hne⟩
 · intro Q hQ R hRQ hne
   obtain ⟨P, hP, _, hQP⟩ := (hmem Q).mp hQ
   obtain ⟨s, hs⟩ := hvertices P hP
   apply (hmem R).mpr
   refine ⟨P, hP, hne, ?_⟩
   rw [hs] at hQP ⊢
   exact hQP.Iw hRQ
 · intro Q hQ R hR
   obtain ⟨P, hP, _, hQP⟩ := (hmem Q).mp hQ
   obtain ⟨S, hS, _, hRS⟩ := (hmem R).mp hR
   obtain ⟨s, hs⟩ := hvertices P hP
   obtain ⟨t, _, ht⟩ := (hs ▸ hQP).lZ
   exact hQP.z5 hRS (hinter P hP S hS) ht
variable [FiniteDimensional ℝ V]
theorem v8 (A : Finset (Set V))
   (hdata : ∀ P ∈ A, Nonempty (gG P))
   (hvertices : ∀ P ∈ A, ∃ s : Finset V, P = convexHull ℝ (s : Set V))
   (hinter : ∀ P ∈ A, ∀ Q ∈ A, bD (P ∩ Q) P) :
   ∃ B : dQ A,
     B.complex.faces = e6 (d5 A) cZ := by
 have hmem := oz A hvertices
 have hsubset : A ⊆ d5 A := by
   intro P hP
   apply (hmem P).mpr
   obtain ⟨p⟩ := hdata P hP
   exact ⟨P, hP, ⟨p.center, p.nQ⟩, Ds P⟩
 obtain ⟨B, hB⟩ := w9 (d5 A)
   (Kz A hdata hvertices hinter)
 let C : dQ A := {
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
lemma Eh (f : E →ᵃ[ℝ] F) (hf : Function.Injective f)
   {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) :
   AffineIndependent ℝ ((↑) : s.map ⟨f, hf⟩ → F) := by
 have h := hs.map' f hf
 have he : f ∘ ((↑) : s → E) =
     ((↑) : s.map ⟨f, hf⟩ → F) ∘ (s.equivMap ⟨f, hf⟩) := rfl
 rw [he, affineIndependent_equiv] at h
 exact h
noncomputable def kA (K : Geometry.SimplicialComplex ℝ E)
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
   exact Eh f hf (K.indep ht)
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
lemma uZ (K : Geometry.SimplicialComplex ℝ E)
   (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) (hK : K.faces.Finite) :
   (kA K f hf).faces.Finite := hK.image _
lemma KQ (K : Geometry.SimplicialComplex ℝ E)
   (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) :
   (kA K f hf).space = f '' K.space := by
 ext y
 simp only [Geometry.SimplicialComplex.mem_space_iff, kA, Set.mem_image]
 constructor
 · rintro ⟨s, ⟨t, ht, rfl⟩, hy⟩
   rw [Finset.coe_map] at hy
   change y ∈ convexHull ℝ (f '' (t : Set E)) at hy
   rw [← f.image_convexHull] at hy
   obtain ⟨x, hx, rfl⟩ := hy
   exact ⟨x, ⟨t, ht, hx⟩, rfl⟩
 · rintro ⟨x, ⟨t, ht, hx⟩, rfl⟩
   refine ⟨t.map ⟨f, hf⟩, ⟨t, ht, rfl⟩, ?_⟩
   rw [Finset.coe_map]
   change f x ∈ convexHull ℝ (f '' (t : Set E))
   rw [← f.image_convexHull]
   exact ⟨x, hx, rfl⟩
lemma nY (f : E →ᵃ[ℝ] F)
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
noncomputable def r6 (K : Geometry.SimplicialComplex ℝ F)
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
lemma D9 (K : Geometry.SimplicialComplex ℝ F)
   (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) (hK : K.faces.Finite) :
   (r6 K f hf).faces.Finite := by
 exact hK.preimage (Finset.map_injective ⟨f, hf⟩).injOn
lemma DH (K : Geometry.SimplicialComplex ℝ F)
   (f : E →ᵃ[ℝ] F) (hf : Function.Injective f)
   (hK : ∀ s ∈ K.faces, (s : Set F) ⊆ Set.range f) :
   kA (r6 K f hf) f hf = K := by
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
lemma O2 (f : V →ᵃ[ℝ] W) (hf : Function.Injective f)
   {s : Finset V} (hs : s.Nonempty) :
   bY (s.map ⟨f, hf⟩) = f (bY s) := by
 rw [nS hs, nS hs.map, Finset.centroid_map]
 simp only [Finset.centroid_def]
 convert (s.map_affineCombination id (s.centroidWeights ℝ)
   (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs) f).symm using 1
 rfl
lemma En (f : V →ᵃ[ℝ] W) (hf : Function.Injective f)
   (P : Set V) (hP : (P.extremePoints ℝ).Finite) :
   jW (f '' P) = (jW P).map ⟨f, hf⟩ := by
 have himg : ((f '' P).extremePoints ℝ).Finite :=
   (nY f hf P) ▸ hP.image f
 apply Finset.coe_injective
 rw [lO himg, Finset.coe_map, lO hP]
 exact (nY f hf P).symm
lemma H7 (f : V →ᵃ[ℝ] W) (hf : Function.Injective f)
   (P : Set V) (hP : (P.extremePoints ℝ).Finite) (hne : (P.extremePoints ℝ).Nonempty) :
   cZ (f '' P) = f (cZ P) := by
 unfold cZ
 rw [En f hf P hP]
 apply O2 f hf
 apply Finset.coe_nonempty.mp
 rwa [lO hP]
lemma bD.Nb {P Q : Set V} (h : bD Q P)
   (f : V →ᵃ[ℝ] W) (hf : Function.Injective f) :
   bD (f '' Q) (f '' P) := by
 obtain ⟨a, d, ha, he⟩ := h
 obtain ⟨g, hg⟩ := f.linear.exists_leftInverse_of_injective
   (LinearMap.ker_eq_bot.mpr (f.linear_injective_iff.mpr hf))
 let a' : W →ₗ[ℝ] ℝ := a.comp g
 have hh (x : V) : a' (f x) = a x + a' (f 0) := by
   have hd := i7 (a'.toAffineMap.comp f) x
   have hgx := LinearMap.congr_fun hg x
   change g (f.linear x) = x at hgx
   simpa [a', hgx] using hd
 refine ⟨a', d + a' (f 0), ?_, ?_⟩
 · rintro y ⟨x, hx, rfl⟩
   rw [hh]
   linarith [ha x hx]
 · ext y
   constructor
   · rintro ⟨x, hx, rfl⟩
     rw [he] at hx
     refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
     change a' (f x) = d + a' (f 0)
     rw [hh x]
     exact congrArg (fun z => z + a' (f 0)) hx.2
   · rintro ⟨⟨x, hx, rfl⟩, hax⟩
     refine ⟨x, ?_, rfl⟩
     rw [he]
     change a' (f x) = d + a' (f 0) at hax
     rw [hh x] at hax
     exact ⟨hx, add_right_cancel hax⟩
lemma bD.affine_preimage {P Q : Set W} (h : bD Q P)
   (f : V →ᵃ[ℝ] W) : bD (f ⁻¹' Q) (f ⁻¹' P) := by
 obtain ⟨a, d, ha, he⟩ := h
 let a' : V →ₗ[ℝ] ℝ := a.comp f.linear
 have hh (x : V) : a (f x) = a' x + a (f 0) :=
   i7 (a.toAffineMap.comp f) x
 refine ⟨a', d - a (f 0), ?_, ?_⟩
 · intro x hx
   have ht := ha (f x) hx
   rw [hh] at ht
   linarith
 · ext x
   simp only [Set.mem_preimage, he, Set.mem_inter_iff, Set.mem_ofPred_eq]
   rw [hh x]
   exact and_congr_right (fun _ => eq_sub_iff_add_eq.symm)
lemma Cn (f : V →ᵃ[ℝ] W) (hf : Function.Injective f)
   {P : Set V} (hP : ∃ s : Finset V, P = convexHull ℝ (s : Set V)) :
   EY (f '' P) = (EY P).image (fun Q => f '' Q) := by
 have himg : ∃ s : Finset W, f '' P = convexHull ℝ (s : Set W) := by
   obtain ⟨s, rfl⟩ := hP
   refine ⟨s.map ⟨f, hf⟩, ?_⟩
   rw [Finset.coe_map]
   exact f.image_convexHull (s : Set V)
 ext Q
 rw [tL himg, Finset.mem_image]
 constructor
 · rintro ⟨hne, hface⟩
   have hsub := hface.subset
   have he : f '' (f ⁻¹' Q) = Q := Set.image_preimage_eq_of_subset (hsub.trans (Set.image_subset_range f P))
   refine ⟨f ⁻¹' Q, (tL hP).mpr ⟨?_, ?_⟩, he⟩
   · obtain ⟨y, hy⟩ := hne
     obtain ⟨x, _, rfl⟩ := hsub hy
     exact ⟨x, hy⟩
   · have hh := hface.affine_preimage f
     simpa only [hf.preimage_image] using hh
 · rintro ⟨R, hR, rfl⟩
   obtain ⟨hne, hface⟩ := (tL hP).mp hR
   exact ⟨hne.image _, hface.Nb f hf⟩
lemma dL.affine_image {K : Geometry.SimplicialComplex ℝ V} {P : Set V}
   (h : dL K P) (f : V →ᵃ[ℝ] W) (hf : Function.Injective f) :
   dL (kA K f hf) (f '' P) := by
 rintro s ⟨t, ht, rfl⟩
 rw [Finset.coe_map]
 change convexHull ℝ (f '' (t : Set V)) ∩ f '' P =
   convexHull ℝ ((f '' (t : Set V)) ∩ f '' P)
 rw [← f.image_convexHull, ← Set.image_inter hf, h t ht,
   f.image_convexHull, Set.image_inter hf]
noncomputable def dQ.UZ {A : Finset (Set V)}
   (B : dQ A) (f : V →ᵃ[ℝ] W) (hf : Function.Injective f) :
   dQ (A.image fun P => f '' P) where
 complex := kA B.complex f hf
 finite := uZ B.complex f hf B.finite
 space := by
   rw [KQ, B.space]
   ext y
   constructor
   · rintro ⟨x, ⟨P, hP, hx⟩, rfl⟩
     exact ⟨f '' P, Finset.mem_image_of_mem _ hP, x, hx, rfl⟩
   · rintro ⟨Q, hQ, hy⟩
     obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
     obtain ⟨x, hx, rfl⟩ := hy
     exact ⟨x, ⟨P, hP, hx⟩, rfl⟩
 trace := by
   rintro Q hQ
   obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
   exact (B.trace P hP).affine_image f hf
 carrier := by
   rintro s ⟨t, ht, rfl⟩
   obtain ⟨P, hP, htP⟩ := B.carrier t ht
   refine ⟨f '' P, Finset.mem_image_of_mem _ hP, ?_⟩
   rw [Finset.coe_map]
   change convexHull ℝ (f '' (t : Set V)) ⊆ f '' P
   rw [← f.image_convexHull]
   exact Set.image_mono htP
lemma pJ (f : V →ᵃ[ℝ] W) (hf : Function.Injective f)
   (A : Finset (Set V))
   (hvertices : ∀ P ∈ A, ∃ s : Finset V, P = convexHull ℝ (s : Set V)) :
   d5 (A.image fun P => f '' P) =
     (d5 A).image (fun P => f '' P) := by
 unfold d5
 rw [Finset.biUnion_image, Finset.image_biUnion]
 apply Finset.biUnion_congr rfl
 intro P hP
 exact Cn f hf (hvertices P hP)
end EmbeddingNaturality
section CanonicalCuts
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [FiniteDimensional ℝ V] {J : Type*} [Fintype J]
theorem xW (A : Finset (Set V))
   (hdata : ∀ P ∈ A, Nonempty (gG P))
   (hinter : ∀ P ∈ A, ∀ Q ∈ A, bD (P ∩ Q) P)
   (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ) :
   ∃ B : dQ A,
     B.complex.faces = e6 (d5 (dD A a b)) cZ ∧
     ∀ P ∈ A, ∀ s : J → Bool, dL B.complex (gd P a b s) := by
 classical
 let C := dD A a b
 have hCdata : ∀ Q ∈ C, Nonempty (gG Q) := by
   intro Q hQ
   obtain ⟨P, hP, s, rfl, hne⟩ := (dN A a b Q).mp hQ
   obtain ⟨p⟩ := hdata P hP
   exact (rW p a b s hne).1
 have hCvertices : ∀ Q ∈ C, ∃ v : Finset V, Q = convexHull ℝ (v : Set V) := by
   intro Q hQ
   obtain ⟨P, hP, s, rfl, hne⟩ := (dN A a b Q).mp hQ
   obtain ⟨p⟩ := hdata P hP
   exact (rW p a b s hne).2
 have hCinter : ∀ Q ∈ C, ∀ R ∈ C, bD (Q ∩ R) Q := by
   intro Q hQ R hR
   obtain ⟨P, hP, s, rfl, _⟩ := (dN A a b Q).mp hQ
   obtain ⟨P', hP', t, rfl, _⟩ := (dN A a b R).mp hR
   exact pO (hinter P hP P' hP') a b s t
 obtain ⟨B, hB⟩ := v8 C hCdata hCvertices hCinter
 have hspace : yT C = yT A := by
   ext x
   constructor
   · rintro ⟨Q, hQ, hxQ⟩
     obtain ⟨P, hP, s, rfl, _⟩ := (dN A a b Q).mp hQ
     exact ⟨P, hP, hxQ.1⟩
   · rintro ⟨P, hP, hxP⟩
     obtain ⟨s, hs⟩ := Set.mem_iUnion.mp ((WT P a b).subset hxP)
     exact ⟨gd P a b s, (dN A a b _).mpr ⟨P, hP, s, rfl, x, hs⟩, hs⟩
 have htrace : ∀ P ∈ A, dL B.complex P := by
   intro P hP
   apply B.Dm
   intro Q hQ
   obtain ⟨P', hP', s, rfl, _⟩ := (dN A a b Q).mp hQ
   exact (hinter P' hP' P hP).inter_restrict Set.inter_subset_left
 have hcarrier : ∀ s ∈ B.complex.faces,
     ∃ P ∈ A, convexHull ℝ (s : Set V) ⊆ P := by
   intro s hs
   obtain ⟨Q, hQ, hsQ⟩ := B.carrier s hs
   obtain ⟨P, hP, t, rfl, _⟩ := (dN A a b Q).mp hQ
   exact ⟨P, hP, hsQ.trans Set.inter_subset_left⟩
 refine ⟨⟨B.complex, B.finite, B.space.trans hspace, htrace, hcarrier⟩, hB, ?_⟩
 intro P hP s
 by_cases hne : (gd P a b s).Nonempty
 · exact B.trace _ ((dN A a b _).mpr ⟨P, hP, s, rfl, hne⟩)
 · have he : gd P a b s = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
   intro t ht
   simp [he]
end CanonicalCuts
section GeneralChains
variable {V W : Type*}
lemma Lb (A : Finset (Set V)) (c : Set V → V)
   (d : Set W → W) (f : V → W) (hf : Function.Injective f)
   (hcd : ∀ P ∈ A, d (f '' P) = f (c P)) :
   e6 (A.image fun P => f '' P) d =
     (fun s : Finset V => s.map ⟨f, hf⟩) '' e6 A c := by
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
lemma tq (f : V →ₗ[ℝ] W) (P : Set V)
   (a : J → W →ₗ[ℝ] ℝ) (b : J → ℝ) (s : J → Bool) :
   f '' gd P (fun j => (a j).comp f) b s = gd (f '' P) a b s := by
 have hh (x : V) (j : J) :
     gO (fun j => (a j).comp f) s j x = gO a s j (f x) := by
   cases h : s j <;> simp [gO, h]
 ext y
 constructor
 · rintro ⟨x, ⟨hx, hxa⟩, rfl⟩
   exact ⟨⟨x, hx, rfl⟩, fun j => (hh x j) ▸ hxa j⟩
 · rintro ⟨⟨x, hx, rfl⟩, hxa⟩
   exact ⟨x, ⟨hx, fun j => (hh x j).symm ▸ hxa j⟩, rfl⟩
lemma wT (f : V →ₗ[ℝ] W) (A : Finset (Set V))
   (a : J → W →ₗ[ℝ] ℝ) (b : J → ℝ) :
   dD (A.image fun P => f '' P) a b =
     (dD A (fun j => (a j).comp f) b).image (fun P => f '' P) := by
 ext Q
 rw [dN, Finset.mem_image]
 constructor
 · rintro ⟨P, hP, s, rfl, hne⟩
   obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hP
   rw [← tq] at hne ⊢
   exact ⟨_, (dN A _ b _).mpr
     ⟨R, hR, s, rfl, Set.image_nonempty.mp hne⟩, rfl⟩
 · rintro ⟨R, hR, rfl⟩
   obtain ⟨P, hP, s, rfl, hne⟩ := (dN A _ b R).mp hR
   refine ⟨f '' P, Finset.mem_image_of_mem _ hP, s, ?_, ?_⟩
   · exact tq f P a b s
   · exact hne.image _
lemma oI (F : Finset (Set V))
   (f : V →ᵃ[ℝ] W) (hf : Function.Injective f)
   (hF : ∀ P ∈ F, ∃ s : Finset V, s.Nonempty ∧ P = convexHull ℝ (s : Set V)) :
   e6 (F.image fun P => f '' P) cZ =
     (fun s : Finset V => s.map ⟨f, hf⟩) '' e6 F cZ := by
 apply Lb F cZ cZ f hf
 intro P hP
 obtain ⟨s, hs, rfl⟩ := hF P hP
 apply H7 f hf _ (lW s)
 have hne : (jW (convexHull ℝ (s : Set V))).Nonempty := by
   apply Finset.coe_nonempty.mp
   apply (convexHull_nonempty_iff (𝕜 := ℝ)).mp
   rw [← iJ]
   exact convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr hs)
 have := Finset.coe_nonempty.mpr hne
 rwa [lO (lW s)] at this
end LinearCutNaturality
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [NormedAddCommGroup W] [NormedSpace ℝ W]
lemma yW (A : Finset (Set V))
   (hvertices : ∀ P ∈ A, ∃ s : Finset V, P = convexHull ℝ (s : Set V)) :
   ∀ P ∈ d5 A, ∃ s : Finset V, s.Nonempty ∧ P = convexHull ℝ (s : Set V) := by
 intro Q hQ
 obtain ⟨P, hP, hne, hface⟩ := (oz A hvertices Q).mp hQ
 obtain ⟨t, rfl⟩ := hvertices P hP
 obtain ⟨s, _, rfl⟩ := hface.lZ
 exact ⟨s, Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp hne), rfl⟩
variable [FiniteDimensional ℝ V] {J : Type*} [Fintype J]
theorem rG (A : Finset (Set V))
   (hdata : ∀ P ∈ A, Nonempty (gG P))
   (hinter : ∀ P ∈ A, ∀ Q ∈ A, bD (P ∩ Q) P)
   (f : V →ₗ[ℝ] W) (hf : Function.Injective f)
   (a : J → W →ₗ[ℝ] ℝ) (b : J → ℝ) :
   ∃ B : dQ (A.image fun P => f '' P),
     B.complex.faces = e6
       (d5 (dD (A.image fun P => f '' P) a b)) cZ ∧
     ∀ P ∈ A, ∀ s : J → Bool,
       dL B.complex (gd (f '' P) a b s) := by
 let a' : J → V →ₗ[ℝ] ℝ := fun j => (a j).comp f
 obtain ⟨B, hB, htr⟩ := xW A hdata hinter a' b
 have hv : ∀ P ∈ dD A a' b, ∃ s : Finset V, P = convexHull ℝ (s : Set V) := by
   intro P hP
   obtain ⟨Q, hQ, s, rfl, hne⟩ := (dN A a' b P).mp hP
   obtain ⟨q⟩ := hdata Q hQ
   exact (rW q a' b s hne).2
 refine ⟨B.UZ f.toAffineMap hf, ?_, ?_⟩
 · change (fun s : Finset V => s.map ⟨f, hf⟩) '' B.complex.faces = _
   rw [hB, wT]
   change (fun s : Finset V => s.map ⟨f.toAffineMap, hf⟩) ''
     e6 (d5 (dD A a' b)) cZ =
     e6 (d5 ((dD A a' b).image
       fun P => f.toAffineMap '' P)) cZ
   rw [pJ f.toAffineMap hf _ hv]
   exact (oI _ f.toAffineMap hf
     (yW _ hv)).symm
 · intro P hP s
   have hh := (htr P hP s).affine_image f.toAffineMap hf
   change dL (B.UZ f.toAffineMap hf).complex (f '' gd P a' b s) at hh
   rwa [tq] at hh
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
theorem Bp (K : Geometry.SimplicialComplex ℝ V)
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
noncomputable def dH (K : Geometry.SimplicialComplex ℝ V) (hK : K.faces.Finite) :
   Finset (Set V) := hK.toFinset.image fun (s : Finset V) => convexHull ℝ (s : Set V)
lemma dV (K : Geometry.SimplicialComplex ℝ V) (hK : K.faces.Finite)
   (P : Set V) : P ∈ dH K hK ↔
     ∃ s ∈ K.faces, P = convexHull ℝ (s : Set V) := by
 simp only [dH, Finset.mem_image, Set.Finite.mem_toFinset, eq_comm]
lemma G8 (K : Geometry.SimplicialComplex ℝ V)
   (hK : K.faces.Finite) (f : V →ᵃ[ℝ] W) (hf : Function.Injective f) :
   dH (kA K f hf) (uZ K f hf hK) =
     (dH K hK).image (fun P => f '' P) := by
 apply Finset.ext
 intro P
 rw [dV, Finset.mem_image]
 constructor
 · rintro ⟨s, ⟨t, ht, rfl⟩, rfl⟩
   refine ⟨convexHull ℝ (t : Set V), (dV K hK _).mpr ⟨t, ht, rfl⟩, ?_⟩
   rw [Finset.coe_map]
   exact f.image_convexHull (t : Set V)
 · rintro ⟨Q, hQ, rfl⟩
   obtain ⟨t, ht, rfl⟩ := (dV K hK Q).mp hQ
   refine ⟨t.map ⟨f,hf⟩, ⟨t, ht, rfl⟩, ?_⟩
   rw [Finset.coe_map]
   exact f.image_convexHull (t : Set V)
lemma tj (K : Geometry.SimplicialComplex ℝ V) (hK : K.faces.Finite) :
   yT (dH K hK) = K.space := by
 ext x
 constructor
 · rintro ⟨P, hP, hx⟩
   obtain ⟨s, hs, rfl⟩ := (dV K hK P).mp hP
   exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, hs, hx⟩
 · intro hx
   obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
   exact ⟨_, (dV K hK _).mpr ⟨s, hs, rfl⟩, hx⟩
theorem kG (K : Geometry.SimplicialComplex ℝ V)
   (hK : K.faces.Finite) {J : Type*} [Fintype J]
   (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ) :
   ∃ B : dQ (dH K hK),
     B.complex.faces = e6
       (d5 (dD (dH K hK) a b)) cZ ∧
     ∀ s ∈ K.faces, ∀ e : J → Bool,
       dL B.complex (gd (convexHull ℝ (s : Set V)) a b e) := by
 obtain ⟨U, hdim, hU⟩ := Bp K hK
 let : FiniteDimensional ℝ U := hdim
 let f := U.subtype
 have hf : Function.Injective f := U.subtype_injective
 let L := r6 K f.toAffineMap hf
 have hL : L.faces.Finite := D9 K f.toAffineMap hf hK
 have hLK : kA L f.toAffineMap hf = K :=
   DH K f.toAffineMap hf hU
 have hA : (dH L hL).image (fun P => f '' P) = dH K hK := by
   have hh := G8 L hL f.toAffineMap hf
   change (dH L hL).image (fun P => f.toAffineMap '' P) = _
   simpa only [hLK] using hh.symm
 have hdata : ∀ P ∈ dH L hL, Nonempty (gG P) := by
   intro P hP
   obtain ⟨t, ht, rfl⟩ := (dV L hL P).mp hP
   exact Pw t (L.nonempty_of_mem_faces ht) (L.indep ht)
 have hinter : ∀ P ∈ dH L hL, ∀ Q ∈ dH L hL,
     bD (P ∩ Q) P := by
   intro P hP Q hQ
   obtain ⟨s, hs, rfl⟩ := (dV L hL P).mp hP
   obtain ⟨t, ht, rfl⟩ := (dV L hL Q).mp hQ
   rw [L.convexHull_inter_convexHull hs ht, ← Finset.coe_inter]
   exact wN s (s ∩ t) (L.indep hs) Finset.inter_subset_left
 obtain ⟨B, hB, htr⟩ := rG
   (dH L hL) hdata hinter f hf a b
 have htr' : ∀ P ∈ (dH L hL).image (fun P => f '' P), ∀ e : J → Bool,
     dL B.complex (gd P a b e) := by
   intro P hP e
   obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
   exact htr Q hQ e
 have hres : ∃ C : dQ ((dH L hL).image (fun P => f '' P)),
     C.complex.faces = e6
       (d5 (dD ((dH L hL).image (fun P => f '' P)) a b)) cZ ∧
     ∀ P ∈ (dH L hL).image (fun P => f '' P), ∀ e : J → Bool,
       dL C.complex (gd P a b e) := ⟨B, hB, htr'⟩
 rw [hA] at hres
 obtain ⟨C, hC, hCt⟩ := hres
 exact ⟨C, hC, fun s hs e => hCt _ ((dV K hK _).mpr ⟨s, hs, rfl⟩) e⟩
end FiniteComplexPatches
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
def s8 {I : Type*} (K : I → Geometry.SimplicialComplex ℝ V)
   (hK : Directed (· ≤ ·) K) : Geometry.SimplicialComplex ℝ V where
 faces := {s | ∃ i, s ∈ (K i).faces}
 indep := by
   rintro s ⟨i, hi⟩
   exact (K i).indep hi
 isRelLowerSet_faces := by
   rintro s ⟨i, hi⟩
   exact ⟨(K i).nonempty_of_mem_faces hi, fun t hts ht =>
     ⟨i, (K i).down_closed hi hts ht⟩⟩
 inter_subset_convexHull := by
   rintro s t ⟨i, hi⟩ ⟨j, hj⟩
   obtain ⟨k, hik, hjk⟩ := hK i j
   exact (K k).inter_subset_convexHull (hik hi) (hjk hj)
lemma Gz {I : Type*} (K : I → Geometry.SimplicialComplex ℝ V)
   (hK : Directed (· ≤ ·) K) : (s8 K hK).space = ⋃ i, (K i).space := by
 ext x
 simp only [Geometry.SimplicialComplex.mem_space_iff, Set.mem_iUnion]
 exact ⟨fun ⟨s, ⟨i, hs⟩, hx⟩ => ⟨i, s, hs, hx⟩,
   fun ⟨i, s, hs, hx⟩ => ⟨s, ⟨i, hs⟩, hx⟩⟩
def jz (K : Geometry.SimplicialComplex ℝ V)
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
lemma jF (K : Geometry.SimplicialComplex ℝ V)
   (A : Finset (Finset V)) (hA : ∀ s ∈ A, s ∈ K.faces) :
   (jz K A hA).faces.Finite := by
 classical
 apply (A.biUnion Finset.powerset).finite_toSet.subset
 rintro s ⟨_, t, ht, hst⟩
 exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_powerset.mpr hst⟩
lemma Vf (K : Geometry.SimplicialComplex ℝ V)
   {A B : Finset (Finset V)} (hA : ∀ s ∈ A, s ∈ K.faces) (hB : ∀ s ∈ B, s ∈ K.faces)
   (hAB : A ⊆ B) : jz K A hA ≤ jz K B hB := by
 rintro s ⟨hs, t, ht, hst⟩
 exact ⟨hs, t, hAB ht, hst⟩
lemma qE (K : Geometry.SimplicialComplex ℝ V)
   (A : Finset (Finset V)) (hA : ∀ s ∈ A, s ∈ K.faces) {s : Finset V} (hs : s ∈ A) :
   s ∈ (jz K A hA).faces :=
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
lemma U4 {A B : Finset (Set V)} (h : A ⊆ B) :
   d5 A ⊆ d5 B := by
 classical
 intro P hP
 obtain ⟨Q, hQ, hPQ⟩ := Finset.mem_biUnion.mp hP
 exact Finset.mem_biUnion.mpr ⟨Q, h hQ, hPQ⟩
omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
lemma VE {A B : Finset (Set V)} {c : Set V → V} (h : A ⊆ B) :
   e6 A c ⊆ e6 B c := by
 rintro s ⟨t, hn, ht, hc, he⟩
 exact ⟨t, hn, ht.trans h, hc, he⟩
lemma vF (P : Set V) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
   {I L : Finset J} (hIL : I ⊆ L) (s : I → Bool)
   (hz : ∀ j ∈ L, j ∉ I → ∀ x ∈ P, a j x = 0)
   (hb : ∀ j ∈ L, 0 ≤ b j) :
   ∃ t : L → Bool, gd P (fun j : I => a j) (fun j : I => b j) s =
     gd P (fun j : L => a j) (fun j : L => b j) t := by
 classical
 let t : L → Bool := fun j => if h : j.val ∈ I then s ⟨j.val, h⟩ else true
 refine ⟨t, ?_⟩
 ext x
 constructor
 · rintro ⟨hx, hs⟩
   refine ⟨hx, ?_⟩
   intro j
   by_cases hj : j.val ∈ I
   · simpa only [gO, gW, t, dif_pos hj] using hs ⟨j.val, hj⟩
   · simp only [gO, gW, t, dif_neg hj, ↓reduceIte]
     rw [hz j.val j.property hj x hx]
     exact hb j.val j.property
 · rintro ⟨hx, ht⟩
   refine ⟨hx, ?_⟩
   intro j
   simpa only [gO, gW, t, dif_pos j.property] using
     ht ⟨j.val, hIL j.property⟩
lemma tQ {A B : Finset (Set V)} (hAB : A ⊆ B)
   (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ) {I L : Finset J} (hIL : I ⊆ L)
   (hz : ∀ P ∈ A, ∀ j ∈ L, j ∉ I → ∀ x ∈ P, a j x = 0)
   (hb : ∀ j ∈ L, 0 ≤ b j) :
   dD A (fun j : I => a j) (fun j : I => b j) ⊆
     dD B (fun j : L => a j) (fun j : L => b j) := by
 intro Q hQ
 obtain ⟨P, hP, s, rfl, hn⟩ := (dN _ _ _ _).mp hQ
 obtain ⟨t, ht⟩ := vF P a b hIL s (hz P hP) hb
 exact (dN _ _ _ _).mpr ⟨P, hAB hP, t, ht, hn⟩
lemma Rk {K L : Geometry.SimplicialComplex ℝ V}
   (hK : K.faces.Finite) (hL : L.faces.Finite) (hKL : K ≤ L) :
   dH K hK ⊆ dH L hL := by
 intro P hP
 obtain ⟨s, hs, rfl⟩ := (dV K hK P).mp hP
 exact (dV L hL _).mpr ⟨s, hKL hs, rfl⟩
lemma Bz (K : Geometry.SimplicialComplex ℝ V)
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
lemma Ni (K : Geometry.SimplicialComplex ℝ V) (hK : K.faces.Finite)
   (P : Set V) (hc : Convex ℝ P) (hP : P ⊆ K.space) (htr : dL K P) :
   ∃ s : Finset V, P = convexHull ℝ (s : Set V) := by
 have he : (bC K P).space = P := by
   rw [g7 K P htr]
   exact Set.inter_eq_right.mpr hP
 obtain ⟨s, hs⟩ := Bz (bC K P)
   (lC K P hK) (he.symm ▸ hc)
 exact ⟨s, he.symm.trans hs⟩
lemma pD (K : Geometry.SimplicialComplex ℝ V)
   (hK : K.faces.Finite) {I : Type*} [Fintype I]
   (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) :
   ∀ P ∈ dD (dH K hK) a b,
     ∃ s : Finset V, P = convexHull ℝ (s : Set V) := by
 obtain ⟨B, _, htr⟩ := kG K hK a b
 intro P hP
 obtain ⟨Q, hQ, e, rfl, _⟩ := (dN _ _ _ _).mp hP
 obtain ⟨t, ht, rfl⟩ := (dV K hK Q).mp hQ
 apply Ni B.complex B.finite _
   ((convex_convexHull ℝ _).inter (UN _ _)) ?_ (htr t ht e)
 rw [B.space, tj]
 exact Set.inter_subset_left.trans (K.convexHull_subset_space ht)
lemma Cv {P Q : Set V}
   (hn : Q.Nonempty) (hv : ∃ s : Finset V, Q = convexHull ℝ (s : Set V))
   (hface : bD (Q ∩ P) Q) : cZ Q ∈ P ↔ Q ⊆ P := by
 obtain ⟨s, rfl⟩ := hv
 have hs : s.Nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp hn)
 have hmem := qN hs
 constructor
 · intro hc
   obtain ⟨f, b, hf, he⟩ := hface
   have hcb : f (cZ (convexHull ℝ (s : Set V))) = b :=
     (he.subset ⟨hmem, hc⟩).2
   intro x hx
   exact (he.symm.subset ⟨hx, ow hs f b hf hcb x hx⟩).2
 · exact fun h => h hmem
lemma xO (K : Geometry.SimplicialComplex ℝ V)
   (hK : K.faces.Finite) {P Q : Set V} (hP : P ∈ dH K hK)
   (hQ : Q ∈ dH K hK) : bD (P ∩ Q) P := by
 obtain ⟨s, hs, rfl⟩ := (dV _ _ _).mp hP
 obtain ⟨t, ht, rfl⟩ := (dV _ _ _).mp hQ
 rw [K.convexHull_inter_convexHull hs ht, ← Finset.coe_inter]
 exact wN s (s ∩ t) (K.indep hs) Finset.inter_subset_left
lemma MY {I : Type*} [Fintype I] {A B : Finset (Set V)}
   (hAB : A ⊆ B) (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) :
   dD A a b ⊆ dD B a b := by
 intro P hP
 obtain ⟨Q, hQ, e, he, hn⟩ := (dN _ _ _ _).mp hP
 exact (dN _ _ _ _).mpr ⟨Q, hAB hQ, e, he, hn⟩
lemma C8 {I : Type*} [Fintype I]
   (A : Finset (Set V)) (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
   (hv : ∀ Q ∈ dD A a b, ∃ s : Finset V, Q = convexHull ℝ (s : Set V))
   (hi : ∀ P ∈ A, ∀ Q ∈ A, bD (P ∩ Q) P)
   {P : Set V} (hP : P ∈ A) :
   (d5 (dD A a b)).filter (fun Q => Q ⊆ P) =
     d5 (dD {P} a b) := by
 classical
 have hsub : dD {P} a b ⊆ dD A a b :=
   MY (Finset.singleton_subset_iff.mpr hP) a b
 have hvP := fun Q hQ => hv Q (hsub hQ)
 apply Finset.ext
 intro Q
 rw [Finset.mem_filter, oz _ hv, oz _ hvP]
 constructor
 · rintro ⟨⟨R, hR, hn, hQR⟩, hQP⟩
   obtain ⟨S, hS, e, rfl, _⟩ := (dN _ _ _ _).mp hR
   let X := gd P a b e
   have hQX : Q ⊆ X := fun x hx => ⟨hQP hx, (hQR.subset hx).2⟩
   have hX : X ∈ dD {P} a b :=
     (dN _ _ _ _).mpr ⟨P, Finset.mem_singleton_self _, e, rfl, hn.mono hQX⟩
   obtain ⟨s, hs⟩ := hvP X hX
   have hface := (Ds X).z5 hQR
     (pO (hi P hP S hS) a b e e) hs
   rw [Set.inter_eq_right.mpr hQX] at hface
   exact ⟨X, hX, hn, hface⟩
 · rintro ⟨R, hR, hn, hQR⟩
   refine ⟨⟨R, hsub hR, hn, hQR⟩, ?_⟩
   obtain ⟨S, hS, e, rfl, _⟩ := (dN _ _ _ _).mp hR
   have hSP : S = P := Finset.mem_singleton.mp hS
   subst S
   exact hQR.subset.trans Set.inter_subset_left
lemma vI {I : Type*} [Fintype I]
   (A : Finset (Set V)) (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
   (hv : ∀ Q ∈ dD A a b, ∃ s : Finset V, Q = convexHull ℝ (s : Set V))
   (hi : ∀ P ∈ A, ∀ Q ∈ A, bD (P ∩ Q) P)
   {P : Set V} (hP : P ∈ A) (s : Finset V) :
   s ∈ e6 (d5 (dD A a b)) cZ ∧ (s : Set V) ⊆ P ↔
     s ∈ e6 (d5 (dD {P} a b)) cZ := by
 have hc : ∀ Q ∈ d5 (dD A a b), cZ Q ∈ P ↔ Q ⊆ P := by
   intro Q hQ
   obtain ⟨R, hR, hn, hQR⟩ := (oz _ hv Q).mp hQ
   obtain ⟨v, hvR⟩ := hv R hR
   have hvQ : ∃ u : Finset V, Q = convexHull ℝ (u : Set V) := by
     rw [hvR] at hQR
     obtain ⟨u, _, hu⟩ := hQR.lZ
     exact ⟨u, hu⟩
   obtain ⟨S, hS, e, rfl, _⟩ := (dN _ _ _ _).mp hR
   exact Cv hn hvQ
     ((hi S hS P hP).inter_restrict (hQR.subset.trans Set.inter_subset_left))
 rw [RH _ _ P hc s, C8 A a b hv hi hP]
lemma ED (P : Set V) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
   {I L : Finset J} (hIL : I ⊆ L) (t : L → Bool)
   (hz : ∀ j ∈ L, j ∉ I → ∀ x ∈ P, a j x = 0)
   (hb : ∀ j ∈ L, 0 < b j)
   (hn : (gd P (fun j : L => a j) (fun j : L => b j) t).Nonempty) :
   gd P (fun j : L => a j) (fun j : L => b j) t =
     gd P (fun j : I => a j) (fun j : I => b j)
       (fun j => t ⟨j.val, hIL j.property⟩) := by
 classical
 obtain ⟨z, hzP, hzt⟩ := hn
 have ht {j : L} (hj : j.val ∉ I) : t j = true := by
   have hh := hzt j
   have hzero := hz j.val j.property hj z hzP
   cases he : t j
   · simp only [gO, gW, he, Bool.false_eq_true, ↓reduceIte,
       LinearMap.neg_apply, hzero, neg_zero] at hh
     linarith [hb j.val j.property]
   · rfl
 ext x
 constructor
 · rintro ⟨hx, hxL⟩
   exact ⟨hx, fun j => hxL ⟨j.val, hIL j.property⟩⟩
 · rintro ⟨hx, hxI⟩
   refine ⟨hx, ?_⟩
   intro j
   by_cases hj : j.val ∈ I
   · exact hxI ⟨j.val, hj⟩
   · simp only [gO, gW, ht hj, ↓reduceIte, hz j.val j.property hj x hx]
     exact (hb j.val j.property).le
lemma KG (A : Finset (Set V))
   (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ) {I L : Finset J} (hIL : I ⊆ L)
   (hz : ∀ P ∈ A, ∀ j ∈ L, j ∉ I → ∀ x ∈ P, a j x = 0)
   (hb : ∀ j ∈ L, 0 < b j) :
   dD A (fun j : I => a j) (fun j : I => b j) =
     dD A (fun j : L => a j) (fun j : L => b j) := by
 apply Finset.Subset.antisymm
 · exact tQ (Finset.Subset.refl _) a b hIL hz
     (fun j hj => (hb j hj).le)
 · intro Q hQ
   obtain ⟨P, hP, e, rfl, hn⟩ := (dN _ _ _ _).mp hQ
   exact (dN _ _ _ _).mpr ⟨P, hP, _,
     ED P a b hIL e (hz P hP) hb hn, hn⟩
omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
lemma Tz (F : Finset (Set V)) (c : Set V → V) : (e6 F c).Finite := by
 classical
 apply (F.powerset.image (fun t : Finset (Set V) => t.image c)).finite_toSet.subset
 rintro s ⟨t, _, ht, _, rfl⟩
 exact Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr ht)
structure iw (K : Geometry.SimplicialComplex ℝ V) (J : Type*) where
 form : J → V →ₗ[ℝ] ℝ
 level : J → ℝ
 positive : ∀ j, 0 < level j
 relevant : Finset V → Finset J
 vanish : ∀ s ∈ K.faces, ∀ j, j ∉ relevant s →
   ∀ x ∈ convexHull ℝ (s : Set V), form j x = 0
abbrev kJ (K : Geometry.SimplicialComplex ℝ V) :=
 {A : Finset (Finset V) // ∀ s ∈ A, s ∈ K.faces}
lemma N9 (K : Geometry.SimplicialComplex ℝ V) (p : kJ K) :
   jz K p.val p.property ≤ K := by
 rintro s ⟨hs, t, ht, hst⟩
 exact K.down_closed (p.property t ht) hst hs
namespace iw
variable {K : Geometry.SimplicialComplex ℝ V} (d : iw K J)
noncomputable def jg (p : kJ K) : Finset J := p.val.biUnion d.relevant
lemma Ut {p q : kJ K} (hpq : p.val ⊆ q.val) :
   d.jg p ⊆ d.jg q := by
 classical
 intro j hj
 obtain ⟨s, hs, hj⟩ := Finset.mem_biUnion.mp hj
 exact Finset.mem_biUnion.mpr ⟨s, hpq hs, hj⟩
lemma W8 (p : kJ K) (P : Set V)
   (hP : P ∈ dH (jz K p.val p.property)
     (jF K p.val p.property)) (j : J) (hj : j ∉ d.jg p) :
   ∀ x ∈ P, d.form j x = 0 := by
 classical
 obtain ⟨s, ⟨_, t, ht, hst⟩, rfl⟩ := (dV _ _ P).mp hP
 have hjt : j ∉ d.relevant t := fun h =>
   hj (Finset.mem_biUnion.mpr ⟨t, ht, h⟩)
 exact fun x hx => d.vanish t (p.property t ht) j hjt x (convexHull_mono hst hx)
noncomputable def f9 (p : kJ K) :
   dQ (dH (jz K p.val p.property)
     (jF K p.val p.property)) :=
 Classical.choose (kG (jz K p.val p.property)
   (jF K p.val p.property)
   (fun j : d.jg p => d.form j) (fun j : d.jg p => d.level j))
lemma vT (p : kJ K) :
   (d.f9 p).complex.faces = e6
     (d5 (dD (dH (jz K p.val p.property)
       (jF K p.val p.property))
       (fun j : d.jg p => d.form j) (fun j : d.jg p => d.level j)))
     cZ :=
 (Classical.choose_spec (kG (jz K p.val p.property)
   (jF K p.val p.property)
   (fun j : d.jg p => d.form j) (fun j : d.jg p => d.level j))).1
lemma Lc (p : kJ K) (s : Finset V)
   (hs : s ∈ (jz K p.val p.property).faces) (e : d.jg p → Bool) :
   dL (d.f9 p).complex
     (gd (convexHull ℝ (s : Set V))
       (fun j : d.jg p => d.form j) (fun j : d.jg p => d.level j) e) :=
 (Classical.choose_spec (kG (jz K p.val p.property)
   (jF K p.val p.property)
   (fun j : d.jg p => d.form j) (fun j : d.jg p => d.level j))).2 s hs e
lemma k3 {p q : kJ K} (hpq : p.val ⊆ q.val) :
   (d.f9 p).complex ≤ (d.f9 q).complex := by
 intro s hs
 change s ∈ (d.f9 p).complex.faces at hs
 change s ∈ (d.f9 q).complex.faces
 rw [d.vT] at hs ⊢
 refine VE (U4 (tQ ?_
   d.form d.level (d.Ut hpq) ?_ ?_)) hs
 · exact Rk _ _ (Vf K p.property q.property hpq)
 · intro P hP j _ hj
   exact d.W8 p P hP j hj
 · exact fun j _ => (d.positive j).le
lemma sO : Directed (· ≤ ·) (fun p : kJ K =>
   (d.f9 p).complex) := by
 classical
 intro p q
 let u : kJ K := ⟨p.val ∪ q.val, fun s hs => (Finset.mem_union.mp hs).elim
   (p.property s) (q.property s)⟩
 exact ⟨u, d.k3 Finset.subset_union_left,
   d.k3 Finset.subset_union_right⟩
noncomputable def c7 : Geometry.SimplicialComplex ℝ V :=
 s8 (fun p : kJ K => (d.f9 p).complex)
   d.sO
lemma jR : d.c7.space = K.space := by
 change (s8 _ d.sO).space = _
 rw [Gz]
 ext x
 constructor
 · intro hx
   obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx
   rw [(d.f9 p).space, tj] at hp
   obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hp
   exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, N9 K p hs, hx⟩
 · intro hx
   obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
   let p : kJ K := ⟨{s}, by simpa using hs⟩
   apply Set.mem_iUnion.mpr
   refine ⟨p, ?_⟩
   rw [(d.f9 p).space, tj]
   exact Geometry.SimplicialComplex.mem_space_iff.mpr
     ⟨s, qE K p.val p.property (Finset.mem_singleton_self s), hx⟩
lemma n7 {s : Finset V} (hs : s ∈ d.c7.faces) :
   ∃ t ∈ K.faces, convexHull ℝ (s : Set V) ⊆ convexHull ℝ (t : Set V) := by
 obtain ⟨p, hp⟩ := hs
 obtain ⟨P, hP, hsP⟩ := (d.f9 p).carrier s hp
 obtain ⟨t, ht, rfl⟩ := (dV _ _ P).mp hP
 exact ⟨t, N9 K p ht, hsP⟩
lemma Ru (s : Finset V) (hs : s ∈ K.faces) :
   dL d.c7 (convexHull ℝ (s : Set V)) := by
 classical
 rintro t ⟨p, hp⟩
 let q : kJ K := ⟨insert s p.val, by
   intro u hu
   rcases Finset.mem_insert.mp hu with rfl | hu
   · exact hs
   · exact p.property u hu⟩
 have hpq : p.val ⊆ q.val := Finset.subset_insert _ _
 have hsq : s ∈ (jz K q.val q.property).faces :=
   qE K q.val q.property (Finset.mem_insert_self _ _)
 exact (d.f9 q).trace _ ((dV _ _ _).mpr ⟨s, hsq, rfl⟩)
   t (d.k3 hpq hp)
lemma w5 (s : Finset V) (hs : s ∈ K.faces)
   (e : d.relevant s → Bool) : dL d.c7
     (gd (convexHull ℝ (s : Set V)) (fun j : d.relevant s => d.form j)
       (fun j : d.relevant s => d.level j) e) := by
 classical
 rintro t ⟨p, hp⟩
 let q : kJ K := ⟨insert s p.val, by
   intro u hu
   rcases Finset.mem_insert.mp hu with rfl | hu
   · exact hs
   · exact p.property u hu⟩
 have hsq : s ∈ (jz K q.val q.property).faces :=
   qE K q.val q.property (Finset.mem_insert_self _ _)
 have hi : d.relevant s ⊆ d.jg q := fun j hj =>
   Finset.mem_biUnion.mpr ⟨s, Finset.mem_insert_self _ _, hj⟩
 obtain ⟨e', he⟩ := vF (convexHull ℝ (s : Set V))
   d.form d.level hi e (fun j _ hj => d.vanish s hs j hj) (fun j _ => (d.positive j).le)
 rw [he]
 exact d.Lc q s hsq e' t
   (d.k3 (Finset.subset_insert _ _) hp)
lemma oW (p : kJ K) (s : Finset V)
   (hs : s ∈ p.val) :
   (bC (d.f9 p).complex
     (convexHull ℝ (s : Set V))).faces =
     e6 (d5 (dD {convexHull ℝ (s : Set V)}
       (fun j : d.relevant s => d.form j) (fun j : d.relevant s => d.level j)))
       cZ := by
 classical
 let L := jz K p.val p.property
 have hsL : s ∈ L.faces := qE K p.val p.property hs
 have hsub : d.relevant s ⊆ d.jg p := fun j hj =>
   Finset.mem_biUnion.mpr ⟨s, hs, hj⟩
 have he := KG {convexHull ℝ (s : Set V)}
   d.form d.level hsub (by
     intro P hP j _ hj x hx
     have hP' : P = convexHull ℝ (s : Set V) := Finset.mem_singleton.mp hP
     subst P
     exact d.vanish s (p.property s hs) j hj x hx)
   (fun j _ => d.positive j)
 ext t
 change t ∈ (d.f9 p).complex.faces ∧
   (t : Set V) ⊆ convexHull ℝ (s : Set V) ↔ _
 rw [d.vT]
 rw [vI _ _ _
   (pD L (jF K p.val p.property) _ _)
   (fun P hP Q hQ => xO L _ hP hQ)
   ((dV L _ _).mpr ⟨s, hsL, rfl⟩)]
 rw [← he]
lemma kV (s : Finset V) (hs : s ∈ K.faces) :
   (bC d.c7 (convexHull ℝ (s : Set V))).faces =
     e6 (d5 (dD {convexHull ℝ (s : Set V)}
       (fun j : d.relevant s => d.form j) (fun j : d.relevant s => d.level j)))
       cZ := by
 classical
 ext t
 constructor
 · rintro ⟨⟨p, hp⟩, ht⟩
   let q : kJ K := ⟨insert s p.val, by
     intro u hu
     rcases Finset.mem_insert.mp hu with rfl | hu
     · exact hs
     · exact p.property u hu⟩
   have hq : t ∈ (bC (d.f9 q).complex
       (convexHull ℝ (s : Set V))).faces :=
     ⟨d.k3 (Finset.subset_insert _ _) hp, ht⟩
   rwa [d.oW q s (Finset.mem_insert_self _ _)] at hq
 · intro ht
   let p : kJ K := ⟨{s}, by simpa using hs⟩
   rw [← d.oW p s (Finset.mem_singleton_self _)] at ht
   exact ⟨⟨p, ht.1⟩, ht.2⟩
end iw
end LocallyFiniteCuts
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 {I J : Type*} [Fintype I] [Fintype J]
omit [Fintype I] [Fintype J] in
lemma M5 (P : Set V) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
   (e : I ≃ J) (s : J → Bool) :
   gd P (a ∘ e) (b ∘ e) (s ∘ e) = gd P a b s := by
 ext x
 have h (i : I) :
     gO (a ∘ e) (s ∘ e) i x ≤ gW (b ∘ e) (s ∘ e) i ↔
     gO a s (e i) x ≤ gW b s (e i) := Iff.rfl
 change (x ∈ P ∧ ∀ i, gO (a ∘ e) (s ∘ e) i x ≤
   gW (b ∘ e) (s ∘ e) i) ↔
   (x ∈ P ∧ ∀ j, gO a s j x ≤ gW b s j)
 simp only [h]
 constructor
 · rintro ⟨hx, hle⟩
   exact ⟨hx, fun j => by simpa using hle (e.symm j)⟩
 · rintro ⟨hx, hle⟩
   exact ⟨hx, fun i => hle (e i)⟩
lemma RU (A : Finset (Set V)) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
   (e : I ≃ J) : dD A (a ∘ e) (b ∘ e) = dD A a b := by
 classical
 apply Finset.ext
 intro Q
 rw [dN, dN]
 constructor
 · rintro ⟨P, hP, s, rfl, hn⟩
   let t : J → Bool := s ∘ e.symm
   have he : t ∘ e = s := by funext i; simp [t]
   rw [← he, M5] at hn ⊢
   exact ⟨P, hP, t, rfl, hn⟩
 · rintro ⟨P, hP, s, rfl, hn⟩
   refine ⟨P, hP, s ∘ e, ?_, hn⟩
   exact (M5 P a b e s).symm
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
def gP (K : Geometry.SimplicialComplex ℝ E) (P : Set E) :
   Geometry.SimplicialComplex ℝ E where
 faces := {s | s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ P}
 isRelLowerSet_faces := by
   intro s hs
   refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
   intro t hts ht
   exact ⟨K.down_closed hs.1 hts ht, (convexHull_mono hts).trans hs.2⟩
 indep hs := K.indep hs.1
 inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1
def bU (K : Geometry.SimplicialComplex ℝ E) (P : Set E) : Prop :=
 ∀ x ∈ P, ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set E) ∧
   convexHull ℝ (s : Set E) ⊆ P
lemma bU.subset_space {K : Geometry.SimplicialComplex ℝ E} {P : Set E}
   (hP : bU K P) : P ⊆ K.space := by
 intro x hx
 obtain ⟨s, hs, hxs, _⟩ := hP x hx
 exact K.convexHull_subset_space hs hxs
lemma bU.Iq {K : Geometry.SimplicialComplex ℝ E} {P : Set E}
   (hP : bU K P) : (gP K P).space = P := by
 ext x
 constructor
 · intro hx
   obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
   exact hs.2 hxs
 · intro hx
   obtain ⟨s, hs, hxs, hsub⟩ := hP x hx
   exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, ⟨hs, hsub⟩, hxs⟩
lemma Wf (K : Geometry.SimplicialComplex ℝ E) : bU K ∅ := by
 intro x hx
 exact hx.elim
lemma O9 (K : Geometry.SimplicialComplex ℝ E) : bU K K.space := by
 intro x hx
 obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
 exact ⟨s, hs, hxs, K.convexHull_subset_space hs⟩
lemma bU.iUnion {K : Geometry.SimplicialComplex ℝ E} {I : Sort*}
   {P : I → Set E} (hP : ∀ i, bU K (P i)) : bU K (⋃ i, P i) := by
 intro x hx
 obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
 obtain ⟨s, hs, hxs, hsub⟩ := hP i x hxi
 exact ⟨s, hs, hxs, hsub.trans (Set.subset_iUnion P i)⟩
lemma bU.union {K : Geometry.SimplicialComplex ℝ E} {P Q : Set E}
   (hP : bU K P) (hQ : bU K Q) : bU K (P ∪ Q) := by
 intro x hx
 rcases hx with hx | hx
 · obtain ⟨s, hs, hxs, hsub⟩ := hP x hx
   exact ⟨s, hs, hxs, hsub.trans Set.subset_union_left⟩
 · obtain ⟨s, hs, hxs, hsub⟩ := hQ x hx
   exact ⟨s, hs, hxs, hsub.trans Set.subset_union_right⟩
lemma bU.inter {K : Geometry.SimplicialComplex ℝ E} {P Q : Set E}
   (hP : bU K P) (hQ : bU K Q) : bU K (P ∩ Q) := by
 classical
 intro x hx
 obtain ⟨s, hs, hxs, hsP⟩ := hP x hx.1
 obtain ⟨t, ht, hxt, htQ⟩ := hQ x hx.2
 have hxst : x ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
   rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hs ht]
   exact ⟨hxs, hxt⟩
 have hne : (s ∩ t).Nonempty :=
   Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxst⟩)
 refine ⟨s ∩ t, K.down_closed hs Finset.inter_subset_left hne, hxst, ?_⟩
 exact subset_inter ((convexHull_mono Finset.inter_subset_left).trans hsP)
   ((convexHull_mono Finset.inter_subset_right).trans htQ)
lemma bU.refinement {K L : Geometry.SimplicialComplex ℝ E} {P : Set E}
   (hP : bU K P)
   (hcover : ∀ s ∈ K.faces, bU L (convexHull ℝ (s : Set E))) :
   bU L P := by
 intro x hx
 obtain ⟨s, hs, hxs, hsP⟩ := hP x hx
 obtain ⟨t, ht, hxt, hts⟩ := hcover s hs x hxs
 exact ⟨t, ht, hxt, hts.trans hsP⟩
lemma q6 {s t : Finset E}
   (ht : AffineIndependent ℝ ((↑) : t → E))
   (hst : (t : Set E) ⊆ convexHull ℝ (s : Set E))
   (f : E →ₗ[ℝ] ℝ) (b : ℝ)
   (heq : ∀ x ∈ t, f x = b) (hne : ∃ x ∈ s, f x ≠ b) :
   t.card < s.card := by
 apply ht.card_lt_card_of_affineSpan_lt_affineSpan
 have hle : affineSpan ℝ (t : Set E) ≤ affineSpan ℝ (s : Set E) := by
   apply affineSpan_le.mpr
   exact hst.trans (convexHull_subset_affineSpan (s : Set E))
 apply lt_of_le_of_ne hle
 intro h
 have he : (t : Set E).EqOn f.toAffineMap (AffineMap.const ℝ E b) := heq
 have he' := AffineMap.eqOn_affineSpan he
 obtain ⟨x, hx, hnx⟩ := hne
 apply hnx
 exact he' (by rw [h]; exact subset_affineSpan ℝ (s : Set E) hx)
lemma EI {I : Type*} (a : I → E →ₗ[ℝ] ℝ)
   (b : ℝ) {t : Finset E} (ht : t.Nonempty)
   (hle : ∀ x ∈ convexHull ℝ (t : Set E), ∀ i, a i x ≤ b)
   (heq : ∀ x ∈ convexHull ℝ (t : Set E), ∃ i, a i x = b) :
   ∃ i, ∀ x ∈ t, a i x = b := by
 obtain ⟨i, hi⟩ := heq (bY t) (d6 ht)
 refine ⟨i, (pW (a i) ht ?_).mp hi⟩
 intro x hx
 exact hle x (subset_convexHull ℝ (t : Set E) hx) i
lemma El {I : Type*} (a : I → E →ₗ[ℝ] ℝ)
   (b : ℝ) {s t : Finset E} (ht : t.Nonempty)
   (hind : AffineIndependent ℝ ((↑) : t → E))
   (hst : (t : Set E) ⊆ convexHull ℝ (s : Set E))
   (hgeneric : ∀ i, ∃ x ∈ s, a i x ≠ b)
   (hle : ∀ x ∈ convexHull ℝ (t : Set E), ∀ i, a i x ≤ b)
   (heq : ∀ x ∈ convexHull ℝ (t : Set E), ∃ i, a i x = b) :
   t.card < s.card := by
 obtain ⟨i, hi⟩ := EI a b ht hle heq
 exact q6 hind hst (a i) b hi (hgeneric i)
end
section
open Set
end
section
open Set Finset
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma dL.Xb {K : Geometry.SimplicialComplex ℝ V} {P : Set V}
   (h : dL K P) : bU K (K.space ∩ P) := by
 intro x hx
 have hx' : x ∈ (bC K P).space := by
   rw [g7 K P h]
   exact hx
 obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx'
 refine ⟨s, hs.1, hxs, fun y hy => ⟨K.convexHull_subset_space hs.1 hy, ?_⟩⟩
 have he : (s : Set V) ∩ P = s := Set.inter_eq_left.mpr hs.2
 have hy' : y ∈ convexHull ℝ (s : Set V) ∩ P := by
   rw [h s hs.1, he]
   exact hy
 exact hy'.2
end
section
open Set Finset
section
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [NormedAddCommGroup W] [NormedSpace ℝ W]
lemma Ak (K : Geometry.SimplicialComplex ℝ V)
   (s : Finset V) (hs : s ∈ K.faces) {I : Type*} [Fintype I]
   (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) :
   ∀ P ∈ dD {convexHull ℝ (s : Set V)} a b,
     ∃ t : Finset V, P = convexHull ℝ (t : Set V) := by
 classical
 let p : kJ K := ⟨{s},by simpa using hs⟩
 let L := jz K p.val p.property
 have hsub : {convexHull ℝ (s : Set V)} ⊆
     dH L (jF K p.val p.property) := by
   intro P hP
   have hP' := Finset.mem_singleton.mp hP
   subst P
   exact (dV _ _ _).mpr
     ⟨s,qE K p.val p.property (Finset.mem_singleton_self _),rfl⟩
 intro P hP
 exact pD L (jF K p.val p.property) a b P
   (MY hsub a b hP)
lemma Kw (K : Geometry.SimplicialComplex ℝ V)
   (s : Finset V) (hs : s ∈ K.faces) (f : V →ₗ[ℝ] W) (hf : Function.Injective f)
   {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J)
   (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
   (a' : J → W →ₗ[ℝ] ℝ) (b' : J → ℝ)
   (ha : ∀ i, (a' (e i)).comp f = a i) (hb : ∀ i, b' (e i) = b i) :
   e6 (d5 (dD {convexHull ℝ ((s.map ⟨f,hf⟩) : Set W)} a' b'))
     cZ =
     (fun t : Finset V => t.map ⟨f,hf⟩) ''
       e6 (d5 (dD {convexHull ℝ (s : Set V)} a b)) cZ := by
 have hp : dD {convexHull ℝ ((s.map ⟨f,hf⟩) : Set W)} a' b' =
     (dD {convexHull ℝ (s : Set V)} a b).image (fun P => f '' P) := by
   rw [← RU _ a' b' e]
   have hcoe : convexHull ℝ ((s.map ⟨f,hf⟩) : Set W) = f '' convexHull ℝ (s : Set V) := by
     rw [Finset.coe_map]
     exact (f.toAffineMap.image_convexHull _).symm
   rw [hcoe,← Finset.image_singleton,wT]
   congr 1
   · congr 1
     · exact funext ha
     · exact funext hb
 rw [hp]
 have hfinite := Ak K s hs a b
 have hfaces := pJ f.toAffineMap hf _ hfinite
 change d5 ((dD {convexHull ℝ (s : Set V)} a b).image
   (fun P => f '' P)) = (d5 (dD {convexHull ℝ (s : Set V)} a b)).image
   (fun P => f '' P) at hfaces
 rw [hfaces]
 exact oI _ f.toAffineMap hf
   (yW _ hfinite)
namespace iw
variable {K : Geometry.SimplicialComplex ℝ V} {K' : Geometry.SimplicialComplex ℝ W}
 {I J : Type*} (d : iw K I) (d' : iw K' J)
lemma TY (f : V →ₗ[ℝ] W) (hf : Function.Injective f)
   (hk : ∀ s ∈ K.faces, s.map ⟨f,hf⟩ ∈ K'.faces)
   (e : ∀ s, s ∈ K.faces → d.relevant s ≃ d'.relevant (s.map ⟨f,hf⟩))
   (ha : ∀ s hs i, (d'.form (e s hs i)).comp f = d.form i)
   (hb : ∀ s hs i, d'.level (e s hs i) = d.level i)
   {u : Finset V} (hu : u ∈ d.c7.faces) :
   u.map ⟨f,hf⟩ ∈ d'.c7.faces := by
 obtain ⟨s,hs,hus⟩ := d.n7 hu
 have hlocal : u ∈ (bC d.c7 (convexHull ℝ (s : Set V))).faces :=
   ⟨hu,Subset.trans (subset_convexHull ℝ _) hus⟩
 rw [d.kV s hs] at hlocal
 have hlocal' := Set.mem_image_of_mem (fun t : Finset V => t.map ⟨f,hf⟩) hlocal
 rw [← Kw K s hs f hf (e s hs)
   (fun i : d.relevant s => d.form i) (fun i : d.relevant s => d.level i)
   (fun j : d'.relevant (s.map ⟨f,hf⟩) => d'.form j)
   (fun j : d'.relevant (s.map ⟨f,hf⟩) => d'.level j) (ha s hs) (hb s hs),
   ← d'.kV _ (hk s hs)] at hlocal'
 exact hlocal'.1
end iw
end
open Set Finset
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma wQ (K : Geometry.SimplicialComplex ℝ V) {x : V}
   (hx : x ∈ K.space) :
   ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set V) ∧
     ∀ t ∈ K.faces, x ∈ convexHull ℝ (t : Set V) → s ⊆ t := by
 classical
 let P : ℕ → Prop := fun n => ∃ s ∈ K.faces,
   x ∈ convexHull ℝ (s : Set V) ∧ s.card = n
 have hex : ∃ n, P n := by
   obtain ⟨s,hs,hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
   exact ⟨s.card,s,hs,hxs,rfl⟩
 obtain ⟨s,hs,hxs,hcard⟩ := Nat.find_spec hex
 refine ⟨s,hs,hxs,fun t ht hxt => ?_⟩
 have hxst : x ∈ convexHull ℝ ((s ∩ t : Finset V) : Set V) := by
   rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hs ht]
   exact ⟨hxs,hxt⟩
 have hne : (s ∩ t).Nonempty :=
   Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x,hxst⟩)
 have hst := K.down_closed hs Finset.inter_subset_left hne
 have hmin : s.card ≤ (s ∩ t).card := by
   rw [hcard]
   exact Nat.find_min' hex ⟨s ∩ t,hst,hxst,rfl⟩
 have he : s ∩ t = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hmin
 exact he ▸ Finset.inter_subset_right
namespace iw
variable {J : Type*} {K : Geometry.SimplicialComplex ℝ V} (d : iw K J)
lemma wI (j : J) :
   bU d.c7 (K.space ∩ {x | d.form j x ≤ d.level j}) := by
 classical
 intro x hx
 have hxj : d.form j x ≤ d.level j := hx.2
 obtain ⟨s,hs,hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx.1
 let e : d.relevant s → Bool := fun i => decide (d.form i x ≤ d.level i)
 have hxc : x ∈ gd (convexHull ℝ (s : Set V))
     (fun i : d.relevant s => d.form i) (fun i : d.relevant s => d.level i) e := by
   refine ⟨hxs,fun i => ?_⟩
   simp only [gO,gW,e,decide_eq_true_eq]
   split_ifs with h
   · exact h
   · exact neg_le_neg (le_of_not_ge h)
 have hm := (d.w5 s hs e).Xb
 obtain ⟨t,ht,hxt,htc⟩ := hm x ⟨d.jR.symm ▸ hx.1,hxc⟩
 refine ⟨t,ht,hxt,fun y hy => ⟨d.jR ▸
   d.c7.convexHull_subset_space ht hy,?_⟩⟩
 change d.form j y ≤ d.level j
 by_cases hj : j ∈ d.relevant s
 · have he : e ⟨j,hj⟩ = true := by simpa only [e,decide_eq_true_eq] using hxj
   have hh := (htc hy).2.2 ⟨j,hj⟩
   simpa only [gO,gW,he,ite_true] using hh
 · rw [d.vanish s hs j hj y (htc hy).2.1]
   exact (d.positive j).le
lemma wW (j : J) :
   bU d.c7 (K.space ∩ {x | d.level j ≤ d.form j x}) := by
 classical
 intro x hx
 have hxj : d.level j ≤ d.form j x := hx.2
 obtain ⟨s,hs,hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx.1
 have hj : j ∈ d.relevant s := by
   by_contra hn
   have hh := d.vanish s hs j hn x hxs
   have := d.positive j
   linarith
 let e : d.relevant s → Bool := fun i => decide (d.form i x < d.level i)
 have hxc : x ∈ gd (convexHull ℝ (s : Set V))
     (fun i : d.relevant s => d.form i) (fun i : d.relevant s => d.level i) e := by
   refine ⟨hxs,fun i => ?_⟩
   simp only [gO,gW,e,decide_eq_true_eq]
   split_ifs with h
   · exact h.le
   · exact neg_le_neg (le_of_not_gt h)
 have hm := (d.w5 s hs e).Xb
 obtain ⟨t,ht,hxt,htc⟩ := hm x ⟨d.jR.symm ▸ hx.1,hxc⟩
 refine ⟨t,ht,hxt,fun y hy => ⟨d.jR ▸
   d.c7.convexHull_subset_space ht hy,?_⟩⟩
 change d.level j ≤ d.form j y
 have he : e ⟨j,hj⟩ = false := by simp only [e,decide_eq_false_iff_not,not_lt]; exact hxj
 have hh := (htc hy).2.2 ⟨j,hj⟩
 simpa only [gO,gW,he,Bool.false_eq_true,ite_false,
   LinearMap.neg_apply,neg_le_neg_iff] using hh
lemma wS (j : J) :
   bU d.c7 (K.space ∩ {x | d.form j x = d.level j}) := by
 have hh := (d.wI j).inter (d.wW j)
 convert hh using 1
 ext x
 simp only [Set.mem_inter_iff,Set.mem_ofPred_eq]
 exact ⟨fun h => ⟨⟨h.1,h.2.le⟩,h.1,h.2.ge⟩,
   fun h => ⟨h.1.1,le_antisymm h.1.2 h.2.2⟩⟩
end iw
end
open Set Finset
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
open scoped Classical
omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
lemma nJ (s : Finset V) (P : Set V) :
   ((s.filter (· ∈ P) : Finset V) : Set V) = (s : Set V) ∩ P := by
 ext x
 simp
lemma pI {K : Geometry.SimplicialComplex ℝ V} {P : Set V}
   (hP : dL K P) {s : Finset V} (hs : s ∈ K.faces)
   (hne : (convexHull ℝ (s : Set V) ∩ P).Nonempty) :
   s.filter (· ∈ P) ∈ K.faces := by
 classical
 apply K.down_closed hs (Finset.filter_subset _ _)
 have hh := hP s hs
 rw [hh] at hne
 rw [← nJ s P] at hne
 exact Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp hne)
namespace iw
variable {J : Type*} {K : Geometry.SimplicialComplex ℝ V} (d : iw K J)
lemma J6 {P : Set V} (hP : dL K P)
   {s : Finset V} (hs : s ∈ d.c7.faces) (hsP : (s : Set V) ⊆ P) :
   ∃ t ∈ K.faces, (t : Set V) ⊆ P ∧
     convexHull ℝ (s : Set V) ⊆ convexHull ℝ (t : Set V) := by
 classical
 obtain ⟨t,ht,hst⟩ := d.n7 hs
 have hv : (s : Set V) ⊆ convexHull ℝ (t : Set V) ∩ P :=
   subset_inter ((subset_convexHull ℝ _).trans hst) hsP
 have hne : (convexHull ℝ (t : Set V) ∩ P).Nonempty :=
   (d.c7.nonempty_of_mem_faces hs).to_set.mono hv
 refine ⟨t.filter (· ∈ P),pI hP ht hne,?_,?_⟩
 · intro x hx
   exact (Finset.mem_filter.mp hx).2
 · apply convexHull_min
   · simpa only [nJ] using (hP t ht ▸ hv)
   · exact convex_convexHull ℝ _
lemma zU {P : Set V} (hP : dL K P) :
   dL d.c7 P := by
 classical
 intro s hs
 obtain ⟨t,ht,hst⟩ := d.n7 hs
 by_cases hh : (convexHull ℝ (t : Set V) ∩ P).Nonempty
 · let u := t.filter (· ∈ P)
   have hu : u ∈ K.faces := pI hP ht hh
   have huet : convexHull ℝ (u : Set V) = convexHull ℝ (t : Set V) ∩ P := by
     simpa only [u,nJ] using (hP t ht).symm
   have htrace := d.Ru u hu s hs
   have hleft : convexHull ℝ (s : Set V) ∩ convexHull ℝ (u : Set V) =
       convexHull ℝ (s : Set V) ∩ P := by
     rw [huet]
     rw [← Set.inter_assoc,Set.inter_eq_left.mpr hst]
   have hv : (s : Set V) ∩ convexHull ℝ (u : Set V) = (s : Set V) ∩ P := by
     rw [huet]
     have hsub := (subset_convexHull ℝ (s : Set V)).trans hst
     rw [← Set.inter_assoc,Set.inter_eq_left.mpr hsub]
   simpa only [hleft,hv] using htrace
 · have he : convexHull ℝ (s : Set V) ∩ P = ∅ :=
     Set.eq_empty_iff_forall_notMem.mpr (fun y hy => hh ⟨y,hst hy.1,hy.2⟩)
   have hv : (s : Set V) ∩ P = ∅ :=
     Set.eq_empty_iff_forall_notMem.mpr (fun y hy => hh ⟨y,
       hst (subset_convexHull ℝ _ hy.1),hy.2⟩)
   rw [he,hv,convexHull_empty]
end iw
structure fG (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (J : Type*) where
 form : J → V →ₗ[ℝ] ℝ
 level : J → ℝ
 positive : ∀ j, 0 < level j
 relevant : Finset V → Finset J
 vanish : ∀ s j, j ∉ relevant s →
   ∀ x ∈ convexHull ℝ (s : Set V), form j x = 0
namespace fG
variable {J : Type*} (d : fG V J)
def fD (K : Geometry.SimplicialComplex ℝ V) : iw K J :=
 ⟨d.form,d.level,d.positive,d.relevant,fun s _ => d.vanish s⟩
def JR (s : Finset V) : Set (Finset V) :=
 e6 (d5 (dD {convexHull ℝ (s : Set V)}
   (fun i : d.relevant s => d.form i) (fun i : d.relevant s => d.level i))) cZ
lemma Oc {K : Geometry.SimplicialComplex ℝ V} {P : Set V}
   (hP : dL K P) (s : Finset V) :
   s ∈ (bC (d.fD K).c7 P).faces ↔
     ∃ t ∈ (bC K P).faces, s ∈ d.JR t := by
 constructor
 · intro hs
   obtain ⟨t,ht,htP,hst⟩ := (d.fD K).J6 hP hs.1 hs.2
   refine ⟨t,⟨ht,htP⟩,?_⟩
   have hh : s ∈ (bC (d.fD K).c7
       (convexHull ℝ (t : Set V))).faces :=
     ⟨hs.1,(subset_convexHull ℝ _).trans hst⟩
   rwa [(d.fD K).kV t ht] at hh
 · rintro ⟨t,⟨ht,htP⟩,hst⟩
   have hh : s ∈ (bC (d.fD K).c7
       (convexHull ℝ (t : Set V))).faces := by
     rw [(d.fD K).kV t ht]
     exact hst
   have htrace := hP t ht
   have htconv : convexHull ℝ (t : Set V) ⊆ P := by
     have he : (t : Set V) ∩ P = t := Set.inter_eq_left.mpr htP
     rw [he] at htrace
     exact Set.inter_eq_left.mp htrace
   exact ⟨hh.1,hh.2.trans htconv⟩
end fG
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
 jC : complex.space = K.space
 carrier : ∀ s ∈ complex.faces, ∃ t ∈ K.faces,
   convexHull ℝ (s : Set V) ⊆ convexHull ℝ (t : Set V)
 respects : ∀ s ∈ K.faces, dL complex (convexHull ℝ (s : Set V))
 finite : ∀ s ∈ K.faces,
   (bC complex (convexHull ℝ (s : Set V))).faces.Finite
lemma Kh (K : Geometry.SimplicialComplex ℝ V)
   {t : Finset V} (ht : t ∈ K.faces) : dL K (convexHull ℝ (t : Set V)) := by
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
lemma LJ (K : Geometry.SimplicialComplex ℝ V)
   {t : Finset V} (ht : t ∈ K.faces) :
   (bC K (convexHull ℝ (t : Set V))).faces.Finite := by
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
 jC := rfl
 carrier := fun s hs => ⟨s,hs,subset_rfl⟩
 respects := fun _ hs => Kh K hs
 finite := fun _ hs => LJ K hs
lemma marked (T : Subdivision K) {s : Finset V} (hs : s ∈ K.faces) :
   bU T.complex (convexHull ℝ (s : Set V)) := by
 classical
 intro x hx
 have hxsp : x ∈ T.complex.space := T.jC.symm ▸ K.convexHull_subset_space hs hx
 obtain ⟨t,ht,hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hxsp
 have he := T.respects s hs t ht
 have hxs : x ∈ convexHull ℝ ((t : Set V) ∩ convexHull ℝ (s : Set V)) := by
   rw [← he]
   exact ⟨hxt,hx⟩
 let u := t.filter (· ∈ convexHull ℝ (s : Set V))
 have hu : u ∈ T.complex.faces := pI (T.respects s hs) ht ⟨x,hxt,hx⟩
 refine ⟨u,hu,?_,?_⟩
 · simpa only [u,nJ] using hxs
 · apply convexHull_min
   · intro y hy
     exact (Finset.mem_filter.mp hy).2
   · exact convex_convexHull ℝ _
end Subdivision
namespace fG
variable {J : Type*} (d : fG V J)
lemma Tk (s : Finset V) : (d.JR s).Finite :=
 Tz _ _
lemma restrict_finite {K : Geometry.SimplicialComplex ℝ V} {P : Set V}
   (hP : dL K P) (hf : (bC K P).faces.Finite) :
   (bC (d.fD K).c7 P).faces.Finite := by
 have he : (bC (d.fD K).c7 P).faces =
     ⋃ t ∈ (bC K P).faces, d.JR t := by
   ext s
   simp only [d.Oc hP,Set.mem_iUnion,exists_prop]
 rw [he]
 exact hf.biUnion (fun t _ => d.Tk t)
def refine {K : Geometry.SimplicialComplex ℝ V} (T : Subdivision K) : Subdivision K where
 complex := (d.fD T.complex).c7
 jC := (d.fD T.complex).jR.trans T.jC
 carrier := by
   intro s hs
   obtain ⟨t,ht,hst⟩ := (d.fD T.complex).n7 hs
   obtain ⟨u,hu,htu⟩ := T.carrier t ht
   exact ⟨u,hu,hst.trans htu⟩
 respects := fun s hs => (d.fD T.complex).zU (T.respects s hs)
 finite := fun s hs => d.restrict_finite (T.respects s hs) (T.finite s hs)
end fG
structure cQ (X : Type*) [TopologicalSpace X]
   (K : Geometry.SimplicialComplex ℝ V) where
 val : X → Subdivision K
 j6 : ∀ s ∈ K.faces, IsLocallyConstant
   (fun x => (bC (val x).complex (convexHull ℝ (s : Set V))).faces)
namespace fG
variable {J X : Type*} [TopologicalSpace X] (d : fG V J)
def Cd {K : Geometry.SimplicialComplex ℝ V} (T : cQ X K) :
   cQ X K where
 val := fun x => d.refine (T.val x)
 j6 := by
   intro s hs
   let F : Set (Finset V) → Set (Finset V) := fun A => ⋃ t ∈ A, d.JR t
   have he (x : X) : (bC (d.refine (T.val x)).complex
       (convexHull ℝ (s : Set V))).faces = F
       ((bC (T.val x).complex (convexHull ℝ (s : Set V))).faces) := by
     ext u
     simp only [refine,Oc d ((T.val x).respects s hs),F,Set.mem_iUnion,exists_prop]
   simp_rw [he]
   exact (T.j6 s hs).comp F
end fG
end
section
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [TopologicalSpace X] [CompactSpace X]
variable {K : Geometry.SimplicialComplex ℝ V}
namespace cQ
lemma VZ (T : cQ X K) (s : Finset V) (hs : s ∈ K.faces) :
   (⋃ x, (bC (T.val x).complex (convexHull ℝ (s : Set V))).faces).Finite := by
 let f := fun x => (bC (T.val x).complex (convexHull ℝ (s : Set V))).faces
 have hf : (Set.range f).Finite := (T.j6 s hs).range_finite
 have hh : (⋃ F ∈ Set.range f, F).Finite := hf.biUnion (by
   rintro F ⟨x,rfl⟩
   exact (T.val x).finite s hs)
 apply hh.subset
 intro u hu
 obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hu
 exact Set.mem_iUnion₂.mpr ⟨f x,⟨x,rfl⟩,hx⟩
lemma VJ (T : cQ X K) (hK : K.faces.Countable) :
   (⋃ x, (T.val x).complex.faces).Countable := by
 have hh : (⋃ s ∈ K.faces, ⋃ x,
     (bC (T.val x).complex (convexHull ℝ (s : Set V))).faces).Countable :=
   hK.biUnion (fun s hs => (T.VZ s hs).countable)
 apply hh.mono
 intro u hu
 obtain ⟨x,hxu⟩ := Set.mem_iUnion.mp hu
 obtain ⟨s,hs,hus⟩ := (T.val x).carrier u hxu
 exact Set.mem_iUnion₂.mpr ⟨s,hs,Set.mem_iUnion.mpr
   ⟨x,hxu,(subset_convexHull ℝ _).trans hus⟩⟩
lemma EO (T : cQ X K) (hK : K.faces.Countable) :
   (⋃ x, (T.val x).complex.vertices).Countable := by
 have hh : (⋃ s ∈ (⋃ x, (T.val x).complex.faces), (s : Set V)).Countable :=
   (T.VJ hK).biUnion (fun s _ => s.countable_toSet)
 apply hh.mono
 intro y hy
 obtain ⟨x,hxy⟩ := Set.mem_iUnion.mp hy
 exact Set.mem_iUnion₂.mpr ⟨{y},Set.mem_iUnion.mpr ⟨x,hxy⟩,by simp⟩
lemma P7 (T : cQ X K) (hK : K.faces.Countable)
   {J : Type*} [Countable J] (a : J → V → ℝ) {r R : ℝ} (hr : r < R) :
   ∃ t ∈ Set.Ioo r R, ∀ x s, s ∈ (T.val x).complex.faces →
     ∀ j y, y ∈ s → a j y ≠ t := by
 let bad : Set ℝ := ⋃ j, a j '' (⋃ x, (T.val x).complex.vertices)
 have hb : bad.Countable := Set.countable_iUnion fun j => (T.EO hK).image (a j)
 obtain ⟨t,hnt,ht⟩ := hb.dense_compl ℝ |>.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hr)
 refine ⟨t,ht,?_⟩
 intro x s hs j y hy he
 apply hnt
 apply Set.mem_iUnion.mpr
 refine ⟨j,y,Set.mem_iUnion.mpr ⟨x,?_⟩,he⟩
 exact (T.val x).complex.down_closed hs (Finset.singleton_subset_iff.mpr hy)
   (Finset.singleton_nonempty _)
end cQ
end
section
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [TopologicalSpace X]
variable {K : Geometry.SimplicialComplex ℝ V}
def k9 (L K : Geometry.SimplicialComplex ℝ V) : Prop :=
 ∃ S : Subdivision K, S.complex = L
lemma Xh (K : Geometry.SimplicialComplex ℝ V) : k9 K K :=
 ⟨Subdivision.original K,rfl⟩
lemma fG.N7 {J : Type*} (d : fG V J)
   (T : Subdivision K) : k9 (d.refine T).complex T.complex := by
 exact ⟨d.refine (Subdivision.original T.complex),rfl⟩
structure d7 (T : cQ X K) where
 val : X → Set V
 marked : ∀ x, bU (T.val x).complex (val x)
 j6 : ∀ s ∈ K.faces, IsLocallyConstant (fun x =>
   (bC (gP (T.val x).complex (val x))
     (convexHull ℝ (s : Set V))).faces)
def mL (ρ : V → V → ℝ) (P : Set V) (R : ℝ) : Prop :=
 ∀ C : Set V, IsPreconnected C → C ⊆ P →
   ∀ p ∈ C, ∀ q ∈ C, ρ p q ≤ R
def kQ (T S : Geometry.SimplicialComplex ℝ V) (P Z : Set V) : Prop :=
 ∀ F ∈ T.faces, convexHull ℝ (F : Set V) ⊆ P →
   ∀ E ∈ S.faces, convexHull ℝ (E : Set V) ⊆ convexHull ℝ (F : Set V) ∩ Z →
     E.card < F.card
structure j5 (ρ : V → V → ℝ) (R : ℝ)
   (T : cQ X K) (P : d7 T) where
 next : cQ X K
 finer : ∀ x, k9 (next.val x).complex (T.val x).complex
 S5 : ∀ x, bU (next.val x).complex (P.val x)
 zero : d7 next
 subset : ∀ x, zero.val x ⊆ P.val x
 qC : ∀ x, kQ (T.val x).complex (next.val x).complex (P.val x) (zero.val x)
 diameter : ∀ x, mL ρ (P.val x \ zero.val x) (2*R)
end
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace Subdivision
variable {K : Geometry.SimplicialComplex ℝ V} (S : Subdivision K)
lemma jI {P : Set V} (hP : bU K P) : bU S.complex P :=
 hP.refinement (fun _ hs => S.marked hs)
lemma Xt {P : Set V} (hP : dL K P) {s : Finset V}
   (hs : s ∈ S.complex.faces) (hsp : (s : Set V) ⊆ P) :
   ∃ t ∈ K.faces, (t : Set V) ⊆ P ∧ convexHull ℝ (s : Set V) ⊆ convexHull ℝ (t : Set V) := by
 classical
 obtain ⟨t,ht,hst⟩ := S.carrier s hs
 have hv := Set.subset_inter ((subset_convexHull ℝ _).trans hst) hsp
 have hne := (S.complex.nonempty_of_mem_faces hs).to_set.mono hv
 refine ⟨t.filter (· ∈ P),pI hP ht hne,?_,?_⟩
 · intro x hx
   exact (Finset.mem_filter.mp hx).2
 · apply convexHull_min _ (convex_convexHull ℝ _)
   simpa only [nJ] using (hP t ht ▸ hv)
lemma Sd {P : Set V} (hP : dL K P) : dL S.complex P := by
 classical
 intro s hs
 obtain ⟨t,ht,hst⟩ := S.carrier s hs
 by_cases hh : (convexHull ℝ (t : Set V) ∩ P).Nonempty
 · let u := t.filter (· ∈ P)
   have hu : u ∈ K.faces := pI hP ht hh
   have he : convexHull ℝ (u : Set V) = convexHull ℝ (t : Set V) ∩ P := by
     simpa only [u,nJ] using (hP t ht).symm
   have htrace := S.respects u hu s hs
   have hc : convexHull ℝ (s : Set V) ∩ convexHull ℝ (u : Set V) =
       convexHull ℝ (s : Set V) ∩ P := by
     rw [he,← Set.inter_assoc,Set.inter_eq_left.mpr hst]
   have hv : (s : Set V) ∩ convexHull ℝ (u : Set V) = (s : Set V) ∩ P := by
     rw [he,← Set.inter_assoc,Set.inter_eq_left.mpr ((subset_convexHull ℝ _).trans hst)]
   simpa only [hc,hv] using htrace
 · have hc : convexHull ℝ (s : Set V) ∩ P = ∅ :=
     Set.eq_empty_iff_forall_notMem.mpr (fun x hx => hh ⟨x,hst hx.1,hx.2⟩)
   have hv : (s : Set V) ∩ P = ∅ := Set.eq_empty_iff_forall_notMem.mpr
     (fun x hx => hh ⟨x,hst (subset_convexHull ℝ _ hx.1),hx.2⟩)
   rw [hc,hv,convexHull_empty]
lemma Rg {P : Set V} (hP : dL K P)
   (hf : (bC K P).faces.Finite) : (bC S.complex P).faces.Finite := by
 have hh : (⋃ t ∈ (bC K P).faces,
     (bC S.complex (convexHull ℝ (t : Set V))).faces).Finite :=
   hf.biUnion (fun t ht => S.finite t ht.1)
 apply hh.subset
 intro s hs
 obtain ⟨t,ht,htP,hst⟩ := S.Xt hP hs.1 hs.2
 exact Set.mem_iUnion₂.mpr ⟨t,⟨ht,htP⟩,hs.1,(subset_convexHull ℝ _).trans hst⟩
def trans {L : Geometry.SimplicialComplex ℝ V} (T : Subdivision L)
   (h : T.complex = K) : Subdivision L where
 complex := S.complex
 jC := S.jC.trans (h ▸ T.jC)
 carrier := by
   intro s hs
   obtain ⟨t,ht,hst⟩ := S.carrier s hs
   obtain ⟨u,hu,htu⟩ := T.carrier t (h.symm ▸ ht)
   exact ⟨u,hu,hst.trans htu⟩
 respects := fun s hs => S.Sd (h ▸ T.respects s hs)
 finite := fun s hs => S.Rg (h ▸ T.respects s hs) (h ▸ T.finite s hs)
end Subdivision
lemma k9.trans {K L M : Geometry.SimplicialComplex ℝ V}
   (hML : k9 M L) (hLK : k9 L K) : k9 M K := by
 obtain ⟨S,rfl⟩ := hML
 obtain ⟨T,hT⟩ := hLK
 exact ⟨S.trans T hT,rfl⟩
lemma k9.jI {K L : Geometry.SimplicialComplex ℝ V}
   (h : k9 L K) {P : Set V} (hP : bU K P) : bU L P := by
 obtain ⟨S,rfl⟩ := h
 exact S.jI hP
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
lemma Subdivision.rV {K : Geometry.SimplicialComplex ℝ V}
   (S : Subdivision K) {P : Set V} (hP : bU K P) {E : Finset V}
   (hE : E ∈ S.complex.faces) (hEP : convexHull ℝ (E : Set V) ⊆ P) :
   ∃ F ∈ K.faces, convexHull ℝ (F : Set V) ⊆ P ∧
     convexHull ℝ (E : Set V) ⊆ convexHull ℝ (F : Set V) := by
 classical
 let c : ℝ := (E.card : ℝ)⁻¹
 have hc : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr
   (S.complex.nonempty_of_mem_faces hE).card_pos)
 have hsum : ∑ x ∈ E, c = 1 := by
   simp only [Finset.sum_const, nsmul_eq_mul]
   exact mul_inv_cancel₀ (ne_of_gt (inv_pos.mp hc))
 have hb := Sparse.jD E (fun _ _ => hc.le) hsum
 obtain ⟨F,hF,hbF,hFP⟩ := hP _ (hEP hb)
 let A := E.filter (· ∈ convexHull ℝ (F : Set V))
 have hbA : (∑ x ∈ E, c • x) ∈ convexHull ℝ (A : Set V) := by
   simpa only [A,nJ] using (S.respects F hF E hE ▸
     (show (∑ x ∈ E, c • x) ∈ convexHull ℝ (E : Set V) ∩
       convexHull ℝ (F : Set V) from ⟨hb,hbF⟩))
 have hEA := Sparse.sI (S.complex.indep hE)
   (Finset.filter_subset _ _) (fun _ => c) (fun _ _ => hc) hsum hbA
 refine ⟨F,hF,hFP,convexHull_min ?_ (convex_convexHull ℝ _)⟩
 intro x hx
 exact (Finset.mem_filter.mp (hEA hx)).2
structure eD (K : Geometry.SimplicialComplex ℝ V) (n : ℕ) where
 T : ℕ → Geometry.SimplicialComplex ℝ V
 Z : ℕ → Set V
 top : T n = K
 qG : Z n = K.space
 marked : ∀ i, i ≤ n → bU (T i) (Z i)
 finer : ∀ i, i < n → k9 (T i) (T (i+1))
 nested : ∀ i, i < n → Z i ⊆ Z (i+1)
 drop : ∀ i, i < n → kQ (T (i+1)) (T i) (Z (i+1)) (Z i)
namespace eD
variable {K : Geometry.SimplicialComplex ℝ V} {n : ℕ} (Q : eD K n)
lemma refines {j i : ℕ} (hji : j ≤ i) (hin : i ≤ n) : k9 (Q.T j) (Q.T i) := by
 induction i, hji using Nat.le_induction with
 | base => exact Xh _
 | succ i hji ih => exact ih (by omega) |>.trans (Q.finer i (by omega))
lemma subset {j i : ℕ} (hji : j ≤ i) (hin : i ≤ n) : Q.Z j ⊆ Q.Z i := by
 induction i, hji using Nat.le_induction with
 | base => exact subset_rfl
 | succ i hji ih => exact (ih (by omega)).trans (Q.nested i (by omega))
lemma QO {j i : ℕ} (hji : j ≤ i) (hin : i ≤ n)
   {F : Finset V} (hF : F ∈ (Q.T i).faces) (_hFZ : convexHull ℝ (F : Set V) ⊆ Q.Z i)
   {E : Finset V} (hE : E ∈ (Q.T j).faces)
   (hEF : convexHull ℝ (E : Set V) ⊆ convexHull ℝ (F : Set V) ∩ Q.Z j) :
   E.card + (i-j) ≤ F.card := by
 classical
 generalize hd : i-j = d
 induction d using Nat.strong_induction_on generalizing j E with
 | h d ih =>
   by_cases hji' : j = i
   · subst j
     have hcard := (Q.T i).indep hE |>.card_le_card_of_subset_affineSpan
       ((subset_convexHull ℝ _).trans ((hEF.trans Set.inter_subset_left).trans
         (convexHull_subset_affineSpan _)))
     have : d = 0 := by simpa using hd.symm
     simpa [this] using hcard
   · have hj : j < i := by omega
     obtain ⟨S,hS⟩ := Q.finer j (by omega)
     obtain ⟨W,hW⟩ := Q.refines (show j+1 ≤ i by omega) hin
     have hm : bU (Q.T (j+1)) (convexHull ℝ (F : Set V) ∩ Q.Z (j+1)) :=
       (hW ▸ W.marked hF).inter (Q.marked (j+1) (by omega))
     have hEP : convexHull ℝ (E : Set V) ⊆
         convexHull ℝ (F : Set V) ∩ Q.Z (j+1) :=
       Set.subset_inter (hEF.trans Set.inter_subset_left)
         ((hEF.trans Set.inter_subset_right).trans (Q.nested j (by omega)))
     obtain ⟨U,hU,hUP,hEU⟩ := S.rV hm (hS.symm ▸ hE) hEP
     have hcard := Q.drop j (by omega) U hU (hUP.trans Set.inter_subset_right)
       E hE (Set.subset_inter hEU (hEF.trans Set.inter_subset_right))
     have hrec := ih (i-(j+1)) (by omega) (show j+1 ≤ i by omega) hU hUP rfl
     omega
lemma jG (hK : ∀ F ∈ K.faces, F.card ≤ n+1) {i : ℕ} (hi : i ≤ n)
   {E : Finset V} (hE : E ∈ (Q.T i).faces) (hEZ : convexHull ℝ (E : Set V) ⊆ Q.Z i) :
   E.card ≤ i+1 := by
 obtain ⟨S,hS⟩ := Q.refines hi le_rfl
 obtain ⟨F,hF,hEF⟩ := S.carrier E (hS.symm ▸ hE)
 have hFZ : convexHull ℝ (F : Set V) ⊆ Q.Z n := by
   rw [Q.qG]
   exact K.convexHull_subset_space (Q.top ▸ hF)
 have hb := Q.QO hi le_rfl hF hFZ hE (Set.subset_inter hEF hEZ)
 have hc := hK F (Q.top ▸ hF)
 omega
lemma qP {i : ℕ} (hi : i ≤ n) {z : V} (hz : z ∈ Q.Z 0)
   {F : Finset V} (hF : F ∈ (Q.T i).faces) (hFZ : convexHull ℝ (F : Set V) ⊆ Q.Z i)
   (hzF : z ∈ convexHull ℝ (F : Set V)) : i+1 ≤ F.card := by
 obtain ⟨S,hS⟩ := Q.refines (Nat.zero_le i) hi
 have hm : bU (Q.T 0) (convexHull ℝ (F : Set V) ∩ Q.Z 0) :=
   (hS ▸ S.marked hF).inter (Q.marked 0 (Nat.zero_le n))
 obtain ⟨E,hE,_,hEF⟩ := hm z ⟨hzF,hz⟩
 have hb := Q.QO (Nat.zero_le i) hi hF hFZ hE hEF
 have hc := (Q.T 0).nonempty_of_mem_faces hE |>.card_pos
 omega
lemma Xf (hK : ∀ F ∈ K.faces, F.card ≤ n+1) {i : ℕ} (hi : i ≤ n)
   {z : V} (hz : z ∈ Q.Z 0) :
   ∃ F ∈ (Q.T i).faces, convexHull ℝ (F : Set V) ⊆ Q.Z i ∧
     z ∈ convexHull ℝ (F : Set V) ∧ F.card = i+1 ∧
     (∀ E ∈ (Q.T i).faces, z ∈ convexHull ℝ (E : Set V) → F ⊆ E) ∧
     (∀ E ∈ (Q.T i).faces, z ∈ convexHull ℝ (E : Set V) →
       E.card = i+1 → E = F) := by
 have hzi := Q.subset (Nat.zero_le i) hi hz
 obtain ⟨F,hF,hzF,hmin⟩ := wQ (Q.T i)
   ((Q.marked i hi).subset_space hzi)
 obtain ⟨E,hE,hzE,hEZ⟩ := Q.marked i hi z hzi
 have hFZ := (convexHull_mono (hmin E hE hzE)).trans hEZ
 have hb := Q.jG hK hi hF hFZ
 have hl := Q.qP hi hz hF hFZ hzF
 have hc : F.card = i+1 := by omega
 refine ⟨F,hF,hFZ,hzF,hc,hmin,?_⟩
 intro E hE hzE hcard
 exact (Finset.eq_of_subset_of_card_le (hmin E hE hzE) (by omega)).symm
end eD
end
section
open Set Finset
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K S T : Geometry.SimplicialComplex ℝ V}
lemma bU.Az {P : Set V} (hP : bU K P)
   {F : Finset V} (hF : F ∈ K.faces) (w : V → ℝ)
   (hw : ∀ x ∈ F, 0 < w x) (hws : ∑ x ∈ F, w x = 1)
   (hp : (∑ x ∈ F, w x • x) ∈ P) : convexHull ℝ (F : Set V) ⊆ P := by
 obtain ⟨E,hE,hpE,hEP⟩ := hP _ hp
 exact (convexHull_mono (Sparse.kN K hF hE w hw hws hpE)).trans hEP
lemma bU.QJ {I : Type*} {P : I → Set V}
   (hP : ∀ i, bU K (P i)) {F : Finset V} (hF : F ∈ K.faces)
   (hFU : convexHull ℝ (F : Set V) ⊆ ⋃ i, P i) :
   ∃ i, convexHull ℝ (F : Set V) ⊆ P i := by
 let c : ℝ := (F.card : ℝ)⁻¹
 have hc : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr (K.nonempty_of_mem_faces hF).card_pos)
 have hs : ∑ x ∈ F, c = 1 := by simp [c,ne_of_gt (Nat.cast_pos.mpr
   (K.nonempty_of_mem_faces hF).card_pos : (0 : ℝ) < F.card)]
 obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hFU (Sparse.jD F
   (fun _ _ => hc.le) hs))
 exact ⟨i,(hP i).Az hF _ (fun _ _ => hc) hs hi⟩
lemma kQ.refine {P Z : Set V} (h : kQ T S P Z)
   (hZ : bU S Z) {L : Geometry.SimplicialComplex ℝ V}
   (hL : k9 L S) (hST : k9 S T) : kQ T L P Z := by
 obtain ⟨A,rfl⟩ := hL
 obtain ⟨B,rfl⟩ := hST
 intro F hF hFP E hE hEF
 have hm : bU B.complex (convexHull ℝ (F : Set V) ∩ Z) :=
   (B.marked hF).inter hZ
 obtain ⟨C,hC,hCP,hEC⟩ := A.rV hm hE hEF
 have hcard : E.card ≤ C.card := (A.complex.indep hE).card_le_card_of_subset_affineSpan
   ((subset_convexHull ℝ _).trans (hEC.trans (convexHull_subset_affineSpan _)))
 exact lt_of_le_of_lt hcard (h F hF hFP C hC hCP)
end
section
open Set Finset
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Geometry.SimplicialComplex ℝ V}
lemma bU.inter_iInter {I : Type*} {P : Set V} {Q : I → Set V}
   (hP : bU K P) (hQ : ∀ i, bU K (K.space ∩ Q i)) :
   bU K (P ∩ ⋂ i, Q i) := by
 intro x hx
 obtain ⟨F,hF,hxF,hmin⟩ := wQ K (hP.subset_space hx.1)
 obtain ⟨E,hE,hxE,hEP⟩ := hP _ hx.1
 refine ⟨F,hF,hxF,fun y hy => ⟨hEP (convexHull_mono (hmin E hE hxE) hy),?_⟩⟩
 apply Set.mem_iInter.mpr
 intro i
 obtain ⟨E,hE,hxE,hEQ⟩ := hQ i _ ⟨hP.subset_space hx.1,Set.mem_iInter.mp hx.2 i⟩
 exact (hEQ (convexHull_mono (hmin E hE hxE) hy)).2
namespace fG
variable {J : Type*} (d : fG V J)
def M7 (P : Set V) (A : Finset J) : Set V :=
 P ∩ {x | ∀ j ∈ A, d.form j x ≤ d.level j}
def Jt (P : Set V) (A : Finset J) : Set V :=
 P ∩ {x | ∃ j ∈ A, d.level j ≤ d.form j x}
def jK (P : Set V) (A : Finset J) : Set V :=
 d.M7 P A ∩ {x | ∃ j ∈ A, d.form j x = d.level j}
lemma SY {S : Geometry.SimplicialComplex ℝ V} {P : Set V}
   (hP : bU (d.fD S).c7 P) (A : Finset J) :
   bU (d.fD S).c7 (d.M7 P A) := by
 have hh := hP.inter_iInter (I := A) (Q := fun j => {x | d.form j x ≤ d.level j})
   (fun j => by simpa only [iw.jR,fG.fD]
     using (d.fD S).wI j)
 convert hh using 1
 ext x
 simp only [M7,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_iInter,Subtype.forall]
lemma TD {S : Geometry.SimplicialComplex ℝ V} {P : Set V}
   (hP : bU (d.fD S).c7 P) (A : Finset J) :
   bU (d.fD S).c7 (d.Jt P A) := by
 have hh := hP.inter (bU.iUnion (fun j : A => (d.fD S).wW j))
 convert hh using 1
 ext x
 simp only [Jt,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_iUnion,Subtype.exists]
 constructor
 · rintro ⟨hx,j,hj,hh⟩
   exact ⟨hx,j,hj,(iw.jR (d.fD S)) ▸ hP.subset_space hx,hh⟩
 · rintro ⟨hx,j,hj,_,hh⟩
   exact ⟨hx,j,hj,hh⟩
lemma vY {S : Geometry.SimplicialComplex ℝ V} {P : Set V}
   (hP : bU (d.fD S).c7 P) (A : Finset J) :
   bU (d.fD S).c7 (d.jK P A) := by
 have hC := d.SY hP A
 have hh := hC.inter (bU.iUnion (fun j : A => (d.fD S).wS j))
 convert hh using 1
 ext x
 simp only [jK,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_iUnion,Subtype.exists]
 constructor
 · rintro ⟨hx,j,hj,hh⟩
   exact ⟨hx,j,hj,(iw.jR (d.fD S)) ▸ hC.subset_space hx,hh⟩
 · rintro ⟨hx,j,hj,_,hh⟩
   exact ⟨hx,j,hj,hh⟩
lemma F5 {I : Type*} {S : Geometry.SimplicialComplex ℝ V}
   {P : I → Set V} (hP : ∀ i, bU (d.fD S).c7 (P i))
   (A : I → Finset J) (t : ℝ) (ht : ∀ j, d.level j = t)
   (hg : ∀ F ∈ S.faces, ∀ j, ∃ v ∈ F, d.form j v ≠ t) (Z : Set V) :
   kQ S (d.fD S).c7 Z (⋃ i, d.jK (P i) (A i)) := by
 intro F hF _ E hE hEF
 obtain ⟨i,hi⟩ := bU.QJ (fun i => d.vY (hP i) (A i))
   hE (fun x hx => (hEF hx).2)
 apply El (fun j : A i => d.form j) t
   ((d.fD S).c7.nonempty_of_mem_faces hE)
   ((d.fD S).c7.indep hE)
   ((subset_convexHull ℝ _).trans (fun x hx => (hEF hx).1))
   (fun j => hg F hF j)
 · intro x hx j
   simpa only [← ht j] using (hi hx).1.2 j j.property
 · intro x hx
   obtain ⟨j,hj,hjx⟩ := (hi hx).2
   exact ⟨⟨j,hj⟩,hjx.trans (ht j)⟩
end fG
end
open Set Finset
open scoped Classical Topology
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [TopologicalSpace X] {K : Geometry.SimplicialComplex ℝ V}
namespace d7
lemma qH {T : cQ X K} (P : d7 T)
   (s : Finset V) (hs : s ∈ K.faces) :
   IsLocallyConstant (fun x => P.val x ∩ convexHull ℝ (s : Set V)) := by
 let U : Set (Finset V) → Set V := fun A => ⋃ t ∈ A, convexHull ℝ (t : Set V)
 have he (x : X) : P.val x ∩ convexHull ℝ (s : Set V) = U
     ((bC (gP (T.val x).complex (P.val x))
       (convexHull ℝ (s : Set V))).faces) := by
   have hh := g7
     (gP (T.val x).complex (P.val x)) (convexHull ℝ (s : Set V))
     (fun t ht => (T.val x).respects s hs t ht.1)
   rw [(P.marked x).Iq] at hh
   exact hh.symm
 simp_rw [he]
 exact (P.j6 s hs).comp U
def ofSets (T : cQ X K) (P : X → Set V)
   (hP : ∀ x, bU (T.val x).complex (P x))
   (hLC : ∀ s ∈ K.faces, IsLocallyConstant (fun x => P x ∩ convexHull ℝ (s : Set V))) :
   d7 T where
 val := P
 marked := hP
 j6 := by
   intro s hs
   let F : Set (Finset V) → Set V → Set (Finset V) :=
     fun A Q => {t | t ∈ A ∧ convexHull ℝ (t : Set V) ⊆ Q}
   have he (x : X) :
       (bC (gP (T.val x).complex (P x))
         (convexHull ℝ (s : Set V))).faces = F
       ((bC (T.val x).complex (convexHull ℝ (s : Set V))).faces)
       (P x ∩ convexHull ℝ (s : Set V)) := by
     ext t
     change ((t ∈ (T.val x).complex.faces ∧ convexHull ℝ (t : Set V) ⊆ P x) ∧
       (t : Set V) ⊆ convexHull ℝ (s : Set V)) ↔
       ((t ∈ (T.val x).complex.faces ∧ (t : Set V) ⊆ convexHull ℝ (s : Set V)) ∧
         convexHull ℝ (t : Set V) ⊆ P x ∩ convexHull ℝ (s : Set V))
     constructor
     · rintro ⟨⟨ht,hP⟩,hst⟩
       exact ⟨⟨ht,hst⟩,Set.subset_inter hP (convexHull_min hst (convex_convexHull _ _))⟩
     · rintro ⟨⟨ht,hst⟩,hP⟩
       exact ⟨⟨ht,fun _ hy => (hP hy).1⟩,hst⟩
   simp_rw [he]
   exact (T.j6 s hs).comp₂ (hLC s hs) F
def refine {T S : cQ X K} (P : d7 T)
   (hS : ∀ x, k9 (S.val x).complex (T.val x).complex) : d7 S :=
 ofSets S P.val (fun x => by
   obtain ⟨W,hW⟩ := hS x
   rw [← hW]
   exact W.jI (P.marked x)) P.qH
omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
lemma rF {I : Type*} (A : I → Set V) (B : I → Set X)
   (hB : ∀ i, IsClopen (B i)) (Q : Set V)
   (hfinite : {i | (A i ∩ Q).Nonempty}.Finite) :
   IsLocallyConstant (fun x => (⋃ i, if x ∈ B i then A i else ∅) ∩ Q) := by
 classical
 apply (IsLocallyConstant.iff_eventually_eq _).mpr
 intro x
 have hp (i : I) : ∀ᶠ y in 𝓝 x, (y ∈ B i ↔ x ∈ B i) := by
   by_cases hx : x ∈ B i
   · exact Filter.Eventually.mono ((hB i).2.mem_nhds hx) (by intro y hy; exact ⟨fun _ => hx, fun _ => hy⟩)
   · exact Filter.Eventually.mono ((hB i).1.isOpen_compl.mem_nhds hx)
       (by intro y hy; exact ⟨fun h => False.elim (hy h), fun h => False.elim (hx h)⟩)
 filter_upwards [hfinite.eventually_all.mpr (fun i _ => hp i)] with y hy
 ext p
 simp only [Set.mem_inter_iff,Set.mem_iUnion]
 constructor
 · rintro ⟨⟨i,hi⟩,hpQ⟩
   by_cases hyB : y ∈ B i
   · simp only [hyB,ite_true] at hi
     have hxB := (hy i ⟨p,hi,hpQ⟩).mp hyB
     exact ⟨⟨i,by simpa only [hxB,ite_true] using hi⟩,hpQ⟩
   · simp only [hyB,ite_false,Set.mem_empty_iff_false] at hi
 · rintro ⟨⟨i,hi⟩,hpQ⟩
   by_cases hxB : x ∈ B i
   · simp only [hxB,ite_true] at hi
     have hyB := (hy i ⟨p,hi,hpQ⟩).mpr hxB
     exact ⟨⟨i,by simpa only [hyB,ite_true] using hi⟩,hpQ⟩
   · simp only [hxB,ite_false,Set.mem_empty_iff_false] at hi
end d7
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
def jt (A : I → Set V) (B : I → Set X) (x : X) : Set V :=
 ⋃ i, if x ∈ B i then A i else ∅
def i6 (P Z : Set V) (U S : I → Set V) (B : I → Set X) (x : X) : Set V :=
 (Z \ jt U B x) ∪ (P ∩ jt S B x)
omit [TopologicalSpace X] in
lemma Oz (T : Geometry.SimplicialComplex ℝ V)
   (A : I → Set V) (hA : ∀ i, bU T (A i)) (B : I → Set X) (x : X) :
   bU T (jt A B x) := by
 apply bU.iUnion
 intro i
 split_ifs
 · exact hA i
 · intro p hp
   exact hp.elim
omit [TopologicalSpace X] in
lemma zW (T : Geometry.SimplicialComplex ℝ V)
   {Z : Set V} (hZ : bU T Z) (U : I → Set V)
   (hU : ∀ i, bU T (T.space \ U i)) (B : I → Set X) (x : X) :
   bU T (Z \ jt U B x) := by
 have hh := hZ.inter_iInter (I := I)
   (Q := fun i => if x ∈ B i then (U i)ᶜ else Set.univ) (by
     intro i
     split_ifs
     · exact hU i
     · simpa only [Set.inter_univ] using O9 T)
 convert hh using 1
 ext p
 simp only [Set.mem_sdiff,jt,Set.mem_iUnion,Set.mem_inter_iff,
   Set.mem_iInter]
 constructor
 · rintro ⟨hp,hout⟩
   refine ⟨hp,fun i => ?_⟩
   by_cases hi : x ∈ B i
   · simp only [hi,ite_true,Set.mem_compl_iff]
     intro hpi
     exact hout ⟨i,by simpa only [hi,ite_true] using hpi⟩
   · simp only [hi,ite_false,Set.mem_univ]
 · rintro ⟨hp,hout⟩
   refine ⟨hp,fun ⟨i,hi⟩ => ?_⟩
   have hoi := hout i
   by_cases hxi : x ∈ B i
   · simp only [hxi,ite_true] at hi hoi
     exact hoi hi
   · simp only [hxi,ite_false,Set.mem_empty_iff_false] at hi
omit [TopologicalSpace X] in
lemma OE (T : Geometry.SimplicialComplex ℝ V)
   {P Z : Set V} (hP : bU T P) (hZ : bU T Z)
   (U S : I → Set V) (hU : ∀ i, bU T (T.space \ U i))
   (hS : ∀ i, bU T (S i)) (B : I → Set X) (x : X) :
   bU T (i6 P Z U S B x) := by
 exact (zW T hZ U hU B x).union
   (hP.inter (Oz T S hS B x))
omit [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X] in
lemma Ol {P Z : Set V} (hZ : Z ⊆ P)
   (U S : I → Set V) (B : I → Set X) (x : X) :
   i6 P Z U S B x ⊆ P := by
 intro p hp
 exact hp.elim (fun h => hZ h.1) (fun h => h.1)
namespace d7
def replacement {T : cQ X K} (P Z : d7 T)
   (U S : I → Set V) (B : I → Set X) (hB : ∀ i, IsClopen (B i))
   (hU : ∀ x i, bU (T.val x).complex ((T.val x).complex.space \ U i))
   (hS : ∀ x i, bU (T.val x).complex (S i))
   (hfinU : ∀ s ∈ K.faces, {i | (U i ∩ convexHull ℝ (s : Set V)).Nonempty}.Finite)
   (hfinS : ∀ s ∈ K.faces, {i | (S i ∩ convexHull ℝ (s : Set V)).Nonempty}.Finite) :
   d7 T :=
 ofSets T (fun x => i6 (P.val x) (Z.val x) U S B x)
   (fun x => OE (T.val x).complex (P.marked x) (Z.marked x)
     U S (hU x) (hS x) B x) (by
   intro s hs
   let Q := convexHull ℝ (s : Set V)
   have hZ := Z.qH s hs
   have hP := P.qH s hs
   have hU' := rF U B hB Q (hfinU s hs)
   have hS' := rF S B hB Q (hfinS s hs)
   have hh := (hZ.comp₂ hU' Set.diff).comp₂ (hP.comp₂ hS' Set.inter) Set.union
   convert hh using 1
   ext x p
   change (((p ∈ Z.val x ∧ p ∉ jt U B x) ∨
     (p ∈ P.val x ∧ p ∈ jt S B x)) ∧ p ∈ Q) ↔
     (((p ∈ Z.val x ∧ p ∈ Q) ∧ ¬ (p ∈ jt U B x ∧ p ∈ Q)) ∨
      ((p ∈ P.val x ∧ p ∈ Q) ∧ (p ∈ jt S B x ∧ p ∈ Q)))
   tauto)
end d7
end
open Set Finset
open scoped Topology
variable {V X I J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [TopologicalSpace X]
variable {K : Geometry.SimplicialComplex ℝ V}
lemma CJ (ρ : V → V → ℝ) (P : Set V)
   (hP : P ⊆ K.space) (f : I → V → ℝ) (t R : ℝ)
   (hcont : ∀ i, ContinuousOn (f i) K.space)
   (hcover : ∀ p ∈ K.space, ∃ i, f i p < t)
   (htriangle : ∀ i p, p ∈ K.space → ∀ q, q ∈ K.space → ρ p q ≤ f i p + f i q)
   (ht : t ≤ R) :
   mL ρ (P \ (P ∩ ⋃ i, {p | f i p = t})) (2*R) := by
 intro C hC hCP p hp q hq
 have hCK : C ⊆ K.space := fun y hy => hP (hCP hy).1
 obtain ⟨i,hip⟩ := hcover p (hCK hp)
 have hq' : f i q < t := by
   by_contra hh
   obtain ⟨z,hz,hzt⟩ := hC.intermediate_value hp hq ((hcont i).mono hCK)
     ⟨hip.le,le_of_not_gt hh⟩
   exact (hCP hz).2 ⟨(hCP hz).1,Set.mem_iUnion.mpr ⟨i,hzt⟩⟩
 exact (htriangle i p (hCK hp) q (hCK hq)).trans (by linarith)
namespace fG
variable (d : fG V J)
def Xv (T : cQ X K) (P : d7 T)
   (ρ : V → V → ℝ) (R t : ℝ) (f : I → V → ℝ)
   (patch : I → Set V) (A : I → Finset J)
   (hpatch : ∀ i, bU K (patch i))
   (hsphere : ∀ i, K.space ∩ {p | f i p = t} = d.jK (patch i) (A i))
   (hlevel : ∀ j, d.level j = t)
   (hgeneric : ∀ x F, F ∈ (T.val x).complex.faces → ∀ j, ∃ v ∈ F, d.form j v ≠ t)
   (hcont : ∀ i, ContinuousOn (f i) K.space)
   (hcover : ∀ p ∈ K.space, ∃ i, f i p < t)
   (htriangle : ∀ i p, p ∈ K.space → ∀ q, q ∈ K.space → ρ p q ≤ f i p + f i q)
   (ht : t ≤ R) : j5 ρ R T P := by
 let S := d.Cd T
 have hfiner (x : X) : k9 (S.val x).complex (T.val x).complex :=
   d.N7 (T.val x)
 have hpatch' (x : X) (i : I) : bU (S.val x).complex (patch i) := by
   exact (S.val x).jI (hpatch i)
 let W : Set V := ⋃ i, d.jK (patch i) (A i)
 have hW (x : X) : bU (S.val x).complex W :=
   bU.iUnion fun i => d.vY (hpatch' x i) (A i)
 have hspace (x : X) : (T.val x).complex.space = K.space := (T.val x).jC
 have hP (x : X) : P.val x ⊆ K.space := by
   rw [← hspace x]
   exact (P.marked x).subset_space
 have hP' (x : X) : bU (S.val x).complex (P.val x) :=
   (hfiner x).jI (P.marked x)
 let Z : d7 S := d7.ofSets S (fun x => P.val x ∩ W)
   (fun x => (hP' x).inter (hW x)) (by
     intro s hs
     have hh := (P.qH s hs).comp (fun Q => Q ∩ W)
     convert hh using 1
     ext x p
     simp only [Function.comp_apply,Set.mem_inter_iff]
     tauto)
 refine { next := S
          finer := hfiner
          S5 := hP'
          zero := Z
          subset := fun _ => Set.inter_subset_left
          qC := ?_
          diameter := ?_ }
 · intro x F hF hFP E hE hEF
   apply d.F5 (hpatch' x) A t hlevel (hgeneric x) (P.val x)
     F hF hFP E hE
   exact fun p hp => ⟨(hEF hp).1,(hEF hp).2.2⟩
 · intro x
   have he : P.val x ∩ W = P.val x ∩ ⋃ i, {p | f i p = t} := by
     ext p
     simp only [W,Set.mem_inter_iff,Set.mem_iUnion]
     constructor
     · rintro ⟨hp,i,hi⟩
       exact ⟨hp,i,((hsphere i).symm ▸ hi).2⟩
     · rintro ⟨hp,i,hi⟩
       exact ⟨hp,i,(hsphere i) ▸ ⟨hP x hp,hi⟩⟩
   change mL ρ (P.val x \ (P.val x ∩ W)) (2*R)
   rw [he]
   exact CJ ρ (P.val x) (hP x) f t R hcont hcover htriangle ht
end fG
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
theorem sW {p q : aD Y} (h : p.coeff = q.coeff) : p = q := by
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
lemma VY (p : aD Y) (f g : Y → ℝ) :
   p.expectation (fun y => f y - g y) = p.expectation f - p.expectation g := by
 classical
 simp [expectation, Finsupp.sum, mul_sub, Finset.sum_sub_distrib]
lemma MZ (p : aD Y) (f : Y → ℝ) :
   p.expectation (-f) = - p.expectation f := by
 classical
 simp [expectation, Finsupp.sum]
lemma K3 (p : aD Y) {f g : Y → ℝ} (h : ∀ y, f y ≤ g y) :
   p.expectation f ≤ p.expectation g := by
 classical
 exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (p.nonneg y)
lemma RV (p : aD Y) {f : Y → ℝ} (h : ∀ y, 0 ≤ f y) :
   0 ≤ p.expectation f := by
 classical
 exact Finset.sum_nonneg fun y _ => mul_nonneg (p.nonneg y) (h y)
lemma FU (p : aD Y) (f : Y → ℝ) :
   |p.expectation f| ≤ p.expectation (fun y => |f y|) := by
 classical
 unfold expectation Finsupp.sum
 calc
   |∑ y ∈ p.coeff.support, p.coeff y * f y|
     ≤ ∑ y ∈ p.coeff.support, |p.coeff y * f y| := Finset.abs_sum_le_sum_abs _ _
   _ = ∑ y ∈ p.coeff.support, p.coeff y * |f y| := by
     congr 1
     funext y
     rw [abs_mul, abs_of_nonneg (p.nonneg y)]
noncomputable def gap (p q : aD Y) (f : Y → ℝ) : ℝ :=
 p.expectation f - q.expectation f
lemma WE (p q : aD Y) (c : ℝ) : p.gap q (fun _ => c) = 0 := by
 simp [gap, rD]
lemma WX (p q : aD Y) (f : Y → ℝ) (c : ℝ) :
   p.gap q (fun y => f y - c) = p.gap q f := by
 simp only [gap, VY, rD]
 ring
lemma XO (p q : aD Y) (f : Y → ℝ) :
   p.gap q (-f) = -p.gap q f := by
 simp only [gap, MZ]
 ring
lemma WI (p q r : aD Y) (f : Y → ℝ) :
   p.gap r f = p.gap q f + q.gap r f := by
 simp only [gap]
 ring
lemma gC (p : aD Y) : p.coeff.support.Nonempty := by
 by_contra h
 have he := Finset.not_nonempty_iff_eq_empty.mp h
 have hz : p.coeff = 0 := Finsupp.support_eq_empty.mp he
 have ht := p.total
 simp [hz] at ht
lemma XB [PseudoMetricSpace Y] (p q : aD Y)
   (f : Y → ℝ) (hf : LipschitzWith 1 f) (o : Y) :
   |p.gap q f| ≤ p.expectation (fun y => dist y o) +
     q.expectation (fun y => dist y o) := by
 rw [← WX p q f (f o)]
 unfold gap
 calc
   |p.expectation (fun y => f y - f o) - q.expectation (fun y => f y - f o)|
     ≤ |p.expectation (fun y => f y - f o)| +
       |q.expectation (fun y => f y - f o)| := abs_sub _ _
   _ ≤ p.expectation (fun y => dist y o) + q.expectation (fun y => dist y o) := by
     apply add_le_add
     · apply (p.FU _).trans
       apply p.K3
       intro y
       simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hf.dist_le_mul y o
     · apply (q.FU _).trans
       apply q.K3
       intro y
       simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hf.dist_le_mul y o
noncomputable def transport [PseudoMetricSpace Y] (p q : aD Y) : ℝ :=
 sSup {r : ℝ | ∃ f : Y → ℝ, LipschitzWith 1 f ∧ p.gap q f = r}
lemma I8 [PseudoMetricSpace Y] (p q : aD Y) :
   {r : ℝ | ∃ f : Y → ℝ, LipschitzWith 1 f ∧ p.gap q f = r}.Nonempty := by
 refine ⟨0, fun _ => 0, (LipschitzWith.const 0).weaken (by norm_num), ?_⟩
 exact WE p q 0
lemma JG [PseudoMetricSpace Y] (p q : aD Y) :
   BddAbove {r : ℝ | ∃ f : Y → ℝ, LipschitzWith 1 f ∧ p.gap q f = r} := by
 classical
 obtain ⟨o, _⟩ := p.gC
 refine ⟨p.expectation (fun y => dist y o) + q.expectation (fun y => dist y o), ?_⟩
 rintro r ⟨f, hf, rfl⟩
 exact (le_abs_self _).trans (XB p q f hf o)
lemma kC [PseudoMetricSpace Y] (p q : aD Y)
   (f : Y → ℝ) (hf : LipschitzWith 1 f) : p.gap q f ≤ p.transport q :=
 le_csSup (JG p q) ⟨f, hf, rfl⟩
lemma BK [PseudoMetricSpace Y] (p q : aD Y)
   (f : Y → ℝ) (hf : LipschitzWith 1 f) : |p.gap q f| ≤ p.transport q := by
 apply abs_le.mpr
 constructor
 · have h := kC p q (-f) hf.neg
   rw [XO] at h
   linarith
 · exact kC p q f hf
lemma U9 [PseudoMetricSpace Y] (p q : aD Y) :
   0 ≤ p.transport q := by
 simpa [WE] using kC p q (fun _ => 0) ((LipschitzWith.const 0).weaken (by norm_num))
lemma vG [PseudoMetricSpace Y] (p q : aD Y) (b : ℝ)
   (h : ∀ f : Y → ℝ, LipschitzWith 1 f → p.gap q f ≤ b) : p.transport q ≤ b := by
 apply csSup_le (I8 p q)
 rintro r ⟨f, hf, rfl⟩
 exact h f hf
lemma Ed [PseudoMetricSpace Y] (p : aD Y) : p.transport p = 0 := by
 apply le_antisymm _ (U9 p p)
 apply vG
 intro f _
 simp [gap]
lemma R9 [PseudoMetricSpace Y] (p q r : aD Y) :
   p.transport r ≤ p.transport q + q.transport r := by
 apply vG
 intro f hf
 rw [WI p q r f]
 exact add_le_add (kC p q f hf) (kC q r f hf)
lemma Wm [PseudoMetricSpace Y] (p q : aD Y) :
   p.transport q = q.transport p := by
 suffices ∀ p q : aD Y, p.transport q ≤ q.transport p from
   le_antisymm (this p q) (this q p)
 intro p q
 apply vG
 intro f hf
 have h := kC q p (-f) hf.neg
 simp only [gap, MZ] at *
 linarith
lemma DG [DecidableEq Y] (p : aD Y) (v : Y) :
   p.expectation (fun y => if y = v then (1 : ℝ) else 0) = p.coeff v := by
 classical
 simp only [expectation, Finsupp.sum, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
 split_ifs with h
 · rfl
 · exact (Finsupp.notMem_support_iff.mp h).symm
lemma Se [MetricSpace Y] (p q : aD Y)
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
 simpa only [gap, f, DG] using BK p q f hf
lemma OP [MetricSpace Y] (p q : aD Y)
   (hdiscrete : ∀ y z : Y, y ≠ z → 1 ≤ dist y z) : p.transport q = 0 ↔ p = q := by
 constructor
 · intro h
   apply sW
   ext v
   have hv := Se p q hdiscrete v
   rw [h] at hv
   exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hv (abs_nonneg _)))
 · rintro rfl
   exact Ed _
lemma AS (p : aD Y) (f : Y → ℝ)
   (hf : ∀ y ∈ p.coeff.support, f y = 0) : p.expectation f = 0 := by
 classical
 unfold expectation Finsupp.sum
 exact Finset.sum_eq_zero fun y hy => by
   change p.coeff y * f y = 0
   rw [hf y hy, mul_zero]
lemma Dd (p : aD Y) (f : Y → ℝ) :
   ∃ y ∈ p.coeff.support, f y ≤ p.expectation f := by
 classical
 by_contra! h
 have hlt : p.expectation (fun _ => p.expectation f) < p.expectation f := by
   unfold expectation Finsupp.sum
   apply Finset.sum_lt_sum
   · intro y hy
     exact (mul_lt_mul_of_pos_left (h y hy)
       (lt_of_le_of_ne (p.nonneg y) (Ne.symm (Finsupp.mem_support_iff.mp hy)))).le
   · obtain ⟨y, hy⟩ := p.gC
     exact ⟨y, hy, mul_lt_mul_of_pos_left (h y hy)
       (lt_of_le_of_ne (p.nonneg y) (Ne.symm (Finsupp.mem_support_iff.mp hy)))⟩
 rw [rD] at hlt
 exact (lt_irrefl _ hlt)
lemma Ao [MetricSpace Y] (c p : aD Y) :
   p.expectation (fun y => Metric.infDist y (c.coeff.support : Set Y)) ≤
     c.transport p := by
 have hc : c.expectation (fun y => Metric.infDist y (c.coeff.support : Set Y)) = 0 := by
   apply AS
   intro y hy
   exact Metric.infDist_zero_of_mem hy
 have hp : 0 ≤ p.expectation (fun y => Metric.infDist y (c.coeff.support : Set Y)) :=
   p.RV fun _ => Metric.infDist_nonneg
 have h := BK c p
   (fun y => Metric.infDist y (c.coeff.support : Set Y))
   (Metric.lipschitz_infDist_pt _)
 simpa only [gap, hc, zero_sub, abs_neg, abs_of_nonneg hp] using h
lemma E3 [MetricSpace Y] (c p : aD Y) :
   ∃ a ∈ c.coeff.support, ∃ v ∈ p.coeff.support, dist a v ≤ c.transport p := by
 obtain ⟨v, hv, hvl⟩ := Dd p
   (fun y => Metric.infDist y (c.coeff.support : Set Y))
 obtain ⟨a, ha, hva⟩ := c.coeff.support.finite_toSet.isCompact.exists_infDist_eq_dist
   (by simpa using c.gC) v
 refine ⟨a, ha, v, hv, ?_⟩
 rw [dist_comm, ← hva]
 exact hvl.trans (Ao c p)
noncomputable def rho [PseudoMetricSpace Y] (n : ℕ) (p q : aD Y) : ℝ :=
 p.transport q / Real.sqrt (n : ℝ)
lemma RW [PseudoMetricSpace Y] (n : ℕ) (p q r : aD Y) :
   rho n p r ≤ rho n p q + rho n q r := by
 unfold rho
 rw [← add_div]
 exact div_le_div_of_nonneg_right (R9 p q r) (Real.sqrt_nonneg _)
lemma QG [PseudoMetricSpace Y] (n : ℕ) (p q : aD Y) :
   rho n p q = rho n q p := by rw [rho, rho, Wm p q]
lemma Sz [PseudoMetricSpace Y] {n : ℕ} (hn : 0 < n) (p q : aD Y) :
   Real.sqrt (n : ℝ) * rho n p q = p.transport q := by
 have hs : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast hn))
 unfold rho
 field_simp
lemma Bh [MetricSpace Y] {n : ℕ} (hn : 0 < n)
   (c p : aD Y) :
   ∃ a ∈ c.coeff.support, ∃ v ∈ p.coeff.support,
     dist a v ≤ Real.sqrt (n : ℝ) * rho n c p := by
 rw [Sz hn]
 exact E3 c p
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
def lA (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) : Set E :=
 {x | ∀ i, a i x ≤ b i}
noncomputable def jd (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) : Finset I :=
 Finset.univ.filter fun i => a i x = b i
lemma lQ (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) (i : I) :
   i ∈ jd a b x ↔ a i x = b i := by
 classical
 simp [jd]
lemma qO
   (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) {x y : E}
   (hx : x ∈ lA a b)
   (hactive : jd a b x = jd a b y) :
   ∃ t : ℝ, 0 < t ∧ x + t • (x - y) ∈ lA a b := by
 have hi (i : I) : ∀ᶠ t : ℝ in 𝓝 0, a i (x + t • (x - y)) ≤ b i := by
   by_cases h : a i x = b i
   · have hyi : a i y = b i := by
       rw [← lQ, ← hactive, lQ]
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
lemma kO
   (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) :
   Set.InjOn (jd a b) ((lA a b).extremePoints ℝ) := by
 intro x hx y hy hactive
 obtain ⟨t, ht, hz⟩ := qO a b hx.1 hactive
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
lemma s9
   (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) :
   ((lA a b).extremePoints ℝ).Finite := by
 classical
 exact Set.Finite.of_injOn (t := Set.univ) (Set.mapsTo_univ _ _)
   (kO a b) Set.finite_univ
noncomputable def g4 (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) : Finset E :=
 (s9 a b).toFinset
@[simp] lemma qW
   (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) :
   x ∈ g4 a b ↔ x ∈ (lA a b).extremePoints ℝ :=
 Set.Finite.mem_toFinset _
section Compact
variable [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
 [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
lemma Lg {s : Set E} (hs : IsCompact s) (hne : s.Nonempty)
   (f : E →L[ℝ] ℝ) :
   ∃ x ∈ s.extremePoints ℝ, ∀ y ∈ s, f y ≤ f x := by
 obtain ⟨x, hx, hxmax⟩ := hs.exists_isMaxOn hne f.continuous.continuousOn
 have hex : IsExposed ℝ s {x ∈ s | ∀ y ∈ s, f y ≤ f x} := fun _ => ⟨f, rfl⟩
 obtain ⟨z, hz⟩ := (hex.isCompact hs).extremePoints_nonempty ⟨x, hx, hxmax⟩
 exact ⟨z, hex.isExtreme.extremePoints_subset_extremePoints hz, hz.1.2⟩
end Compact
section Potential
variable {V : Type*} [Fintype V] [MetricSpace V]
def jY : Set (V → ℝ) :=
 {l | (∑ v, l v) = 0 ∧ ∀ v w, |l v - l w| ≤ dist v w}
noncomputable def n9 : (V × V) ⊕ Bool → (V → ℝ) →ₗ[ℝ] ℝ
 | .inl (v,w) => LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) v - LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) w
 | .inr false => ∑ v : V, LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) v
 | .inr true => -∑ v : V, LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) v
def oY : (V × V) ⊕ Bool → ℝ
 | .inl (v,w) => dist v w
 | .inr _ => 0
lemma wc :
   (jY : Set (V → ℝ)) = lA n9 oY := by
 classical
 ext l
 constructor
 · rintro ⟨hzero, hdist⟩ (⟨v,w⟩ | b)
   · exact le_trans (le_abs_self _) (hdist v w)
   · cases b <;> simp [n9, oY, hzero]
 · intro h
   have hle : (∑ v, l v) ≤ 0 := by simpa [n9, oY] using h (.inr false)
   have hge : 0 ≤ ∑ v, l v := by simpa [n9, oY] using h (.inr true)
   refine ⟨le_antisymm hle hge, fun v w => abs_le.mpr ⟨?_, ?_⟩⟩
   · have h' : l w - l v ≤ dist v w := by
       simpa [n9, oY, dist_comm] using h (.inl (w,v))
     linarith
   · exact h (.inl (v,w))
lemma Pk : (0 : V → ℝ) ∈ jY := by
 simp [jY, dist_nonneg]
lemma O6 : IsClosed (jY : Set (V → ℝ)) := by
 have heq : (jY : Set (V → ℝ)) =
     {l | (∑ v, l v) = 0} ∩ ⋂ v, ⋂ w, {l | |l v - l w| ≤ dist v w} := by
   ext l
   simp [jY]
 rw [heq]
 apply IsClosed.inter
 · exact isClosed_eq (by fun_prop) continuous_const
 · exact isClosed_iInter fun v => isClosed_iInter fun w =>
     isClosed_le (by fun_prop) continuous_const
noncomputable def wD : ℝ := ∑ v : V, ∑ w : V, dist v w
lemma yP (v w : V) : dist v w ≤ wD (V := V) := by
 classical
 apply (Finset.single_le_sum (f := fun w' : V => dist v w') (fun _ _ => dist_nonneg) (Finset.mem_univ w)).trans
 exact Finset.single_le_sum (f := fun v' : V => ∑ w' : V, dist v' w')
   (fun _ _ => Finset.sum_nonneg fun _ _ => dist_nonneg) (Finset.mem_univ v)
lemma tP [Nonempty V] {l : V → ℝ} (hl : l ∈ jY) (v : V) :
   |l v| ≤ wD (V := V) := by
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
 have hvw := (hl.2 v w).trans (yP v w)
 have hvz := (hl.2 v z).trans (yP v z)
 rw [abs_le] at hvw hvz ⊢
 constructor <;> linarith
lemma Nu [Nonempty V] : IsCompact (jY : Set (V → ℝ)) := by
 apply IsCompact.of_isClosed_subset (s := Set.Icc (fun _ : V => - wD (V := V))
   (fun _ : V => wD (V := V))) isCompact_Icc O6
 intro l hl
 constructor <;> intro v
 · exact (abs_le.mp (tP hl v)).1
 · exact (abs_le.mp (tP hl v)).2
noncomputable def cV : Finset (V → ℝ) :=
 g4 n9 oY
lemma z7 (l : V → ℝ) :
   l ∈ cV ↔ l ∈ (jY : Set (V → ℝ)).extremePoints ℝ := by
 rw [cV, qW, ← wc]
lemma pL (l : V → ℝ) (hl : l ∈ cV) : l ∈ jY :=
 (z7 l).mp hl |>.1
lemma oP [Nonempty V] (f : (V → ℝ) →L[ℝ] ℝ) :
   ∃ l ∈ cV, ∀ k ∈ jY, f k ≤ f l := by
 simpa only [z7] using
   Lg Nu ⟨0, Pk⟩ f
noncomputable def oc (l : V → ℝ) (v : V) : ℝ :=
 l v - (∑ w, l w) / Fintype.card V
lemma Rh [Nonempty V] {l : V → ℝ} (hl : LipschitzWith 1 l) :
   oc l ∈ jY := by
 classical
 have hc : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
 constructor
 · simp only [oc, Finset.sum_sub_distrib, Finset.sum_const,
     Finset.card_univ, nsmul_eq_mul]
   field_simp
   ring
 · intro v w
   have h := hl.dist_le_mul v w
   simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
   convert h using 1
   unfold oc
   congr 1
   ring
noncomputable def o7 (k : V → ℝ) : (V → ℝ) →L[ℝ] ℝ :=
 ∑ v : V, (k v) • ContinuousLinearMap.proj v
omit [MetricSpace V] in
lemma yQ (k l : V → ℝ) :
   o7 k l = ∑ v, k v * l v := by
 classical
 simp [o7]
omit [MetricSpace V] in
lemma Mj (k l : V → ℝ) (hk : ∑ v, k v = 0) :
   o7 k (oc l) = o7 k l := by
 classical
 simp only [yQ, oc, mul_sub, Finset.sum_sub_distrib,
   ← Finset.sum_mul, hk, zero_mul, sub_zero]
end Potential
variable {Y : Type*} [MetricSpace Y] (S : Finset Y)
lemma oT {l : S → ℝ} (hl : l ∈ jY) :
   ∃ f : Y → ℝ, LipschitzWith 1 f ∧ ∀ v : S, f v = l v := by
 classical
 let p : Y → ℝ := fun y => if h : y ∈ S then l ⟨y,h⟩ else 0
 have hp : LipschitzOnWith 1 p (S : Set Y) := by
   apply LipschitzOnWith.of_dist_le_mul
   intro v hv w hw
   change v ∈ S at hv
   change w ∈ S at hw
   simpa only [p, dif_pos hv, dif_pos hw, Real.dist_eq, NNReal.coe_one, one_mul, Subtype.dist_eq]
     using hl.2 ⟨v,hv⟩ ⟨w,hw⟩
 obtain ⟨f, hf, hpf⟩ := hp.extend_real
 refine ⟨f, hf, fun v => ?_⟩
 have h := hpf v.2
 simpa [p, v.2, eq_comm] using h
lemma B9 (hne : S.Nonempty) (k : S → ℝ)
   (hk : ∑ v, k v = 0) :
   ∃ l ∈ (cV : Finset (S → ℝ)),
     (∃ f : Y → ℝ, LipschitzWith 1 f ∧ ∀ v : S, f v = l v) ∧
     ∀ f : Y → ℝ, LipschitzWith 1 f →
       (∑ v : S, k v * f v) ≤ ∑ v : S, k v * l v := by
 have : Nonempty S := by
   obtain ⟨v, hv⟩ := hne
   exact ⟨⟨v,hv⟩⟩
 obtain ⟨l, hl, hmax⟩ := oP (o7 k)
 refine ⟨l, hl, oT S (pL l hl), ?_⟩
 intro f hf
 have hsub : LipschitzWith 1 (fun v : S => f v) := by
   apply LipschitzWith.of_dist_le_mul
   intro v w
   simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq] using hf.dist_le_mul v.val w.val
 have hm := hmax (oc (fun v : S => f v)) (Rh hsub)
 rw [Mj k _ hk] at hm
 simpa only [yQ] using hm
end aE.Sparse
end OAI
end
section
namespace OAI
noncomputable section
namespace aE.Sparse
section
variable {Y : Type*}
private def k7 : (Y →₀ ℝ) →ₗ[ℝ] lp (fun _ : Y => ℝ) 2 := by
 classical
 exact Finsupp.linearCombination ℝ (fun y => lp.single 2 y 1)
private lemma r5 (v : Y →₀ ℝ) (y : Y) :
   k7 v y = v y := by
 classical
 simp only [k7,Finsupp.linearCombination_apply, Finsupp.sum,
   lp.coeFn_sum,lp.coeFn_smul,Finset.sum_apply,Pi.smul_apply,lp.single_apply]
 simp [Pi.single_apply,eq_comm]
private lemma J4 :
   Function.Injective (k7 (Y := Y)) := by
 intro v w h
 ext y
 simpa only [r5] using congrArg (fun f : lp (fun _ : Y => ℝ) 2 => f y) h
scoped instance realFinsuppNormedAddCommGroup : NormedAddCommGroup (Y →₀ ℝ) :=
 NormedAddCommGroup.induced _ _ k7 J4
scoped instance realFinsuppNormedSpace : NormedSpace ℝ (Y →₀ ℝ) :=
 NormedSpace.induced ℝ _ _ k7
open scoped aE.Sparse
lemma Sh (v : Y →₀ ℝ) (y : Y) : ‖v y‖ ≤ ‖v‖ := by
 change ‖v y‖ ≤ ‖ k7 v‖
 rw [← r5 v y]
 exact lp.norm_apply_le_norm (by norm_num) _ _
def oD (y : Y) : (Y →₀ ℝ) →L[ℝ] ℝ :=
 (Finsupp.lapply y).mkContinuous 1 (fun v => by simpa using Sh v y)
@[simp] lemma QV (y : Y) (v : Y →₀ ℝ) : oD y v = v y := rfl
end
open Set Finset MeasureTheory
open scoped aE.Sparse ENNReal Classical
variable {Y Z : Type*} [DecidableEq Y] [DecidableEq Z]
def xT (e : Y ≃ Z) : (Y →₀ ℝ) ≃ₗᵢ[ℝ] (Z →₀ ℝ) where
 __ := Finsupp.domLCongr (R := ℝ) e
 norm_map' v := by
   change ‖ k7 (Finsupp.domLCongr (R := ℝ) e v)‖ = ‖ k7 v‖
   rw [lp.norm_eq_tsum_rpow (by norm_num),lp.norm_eq_tsum_rpow (by norm_num)]
   simp only [r5]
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
omit [MetricSpace Y] in
lemma r7 (p : aD Y) (S : Finset Y)
   (hp : p.coeff.support ⊆ S) (f : Y → ℝ) :
   p.expectation f = ∑ y : S, p.coeff y * f y := by
 rw [expectation,p.coeff.sum_of_support_subset hp _ (by intros; simp)]
 exact Finset.sum_subtype S (fun _ => Iff.rfl) _
omit [MetricSpace Y] in
lemma Cw (p : aD Y) (S : Finset Y)
   (hp : p.coeff.support ⊆ S) : ∑ y : S, p.coeff y = 1 := by
 simpa only [mul_one] using (p.r7 S hp (fun _ => 1)).symm.trans
   (p.rD 1)
omit [MetricSpace Y] in
lemma Ip (c p : aD Y) (S : Finset Y)
   (hc : c.coeff.support ⊆ S) (hp : p.coeff.support ⊆ S) (f : Y → ℝ) :
   c.gap p f = ∑ y : S, (c.coeff y-p.coeff y)*f y := by
 rw [gap,c.r7 S hc,p.r7 S hp]
 simp only [sub_mul,Finset.sum_sub_distrib]
end aD
def k4 (S : Finset Y) (c : aD Y) (l : S → ℝ) : ℝ :=
 ∑ y : S, c.coeff y * l y
def l5 (S : Finset Y) (c : aD Y) (n : ℕ) (l : S → ℝ) :
   (Y →₀ ℝ) →L[ℝ] ℝ :=
 ∑ y : S, ((k4 S c l - l y) / Real.sqrt n) • oD (y : Y)
omit [MetricSpace Y] in
lemma zV (S : Finset Y) (c : aD Y) (n : ℕ)
   (l : S → ℝ) (p : Y →₀ ℝ) :
   l5 S c n l p = ∑ y : S,
     ((k4 S c l-l y)/Real.sqrt n) * p y := by
 simp only [l5,_root_.sum_apply,smul_apply,
   QV,smul_eq_mul]
omit [MetricSpace Y] in
lemma n8 (S : Finset Y) (c p : aD Y)
   (hp : p.coeff.support ⊆ S) (n : ℕ) (l : S → ℝ) :
   l5 S c n l p.coeff =
     (∑ y : S, (c.coeff y-p.coeff y)*l y) / Real.sqrt n := by
 rw [zV]
 simp_rw [div_mul_eq_mul_div,← Finset.sum_div,sub_mul]
 rw [Finset.sum_sub_distrib,← Finset.mul_sum,p.Cw S hp,mul_one]
 simp only [k4,Finset.sum_sub_distrib]
 congr 1
 congr 1
 apply Finset.sum_congr rfl
 intro y _
 exact mul_comm _ _
theorem kB (S : Finset Y) (c p : aD Y)
   (hc : c.coeff.support ⊆ S) (hp : p.coeff.support ⊆ S) (n : ℕ) :
   ∃ l ∈ (cV : Finset (S → ℝ)),
     aD.rho n c p = l5 S c n l p.coeff ∧
     ∀ l' ∈ (cV : Finset (S → ℝ)),
       l5 S c n l' p.coeff ≤ aD.rho n c p := by
 classical
 have hS : S.Nonempty := c.gC.mono hc
 let k : S → ℝ := fun y => c.coeff y-p.coeff y
 have hk : ∑ y, k y = 0 := by
   simp only [k,Finset.sum_sub_distrib,c.Cw S hc,p.Cw S hp,
     sub_self]
 obtain ⟨l,hl,⟨f,hf,hfl⟩,hmax⟩ := B9 S hS k hk
 have heq : c.transport p = ∑ y : S, k y*l y := by
   apply le_antisymm
   · apply aD.vG
     intro g hg
     rw [c.Ip p S hc hp]
     exact hmax g hg
   · have hh := c.kC p f hf
     rw [c.Ip p S hc hp] at hh
     simpa only [k,hfl] using hh
 refine ⟨l,hl,?_,?_⟩
 · rw [aD.rho,heq,n8 S c p hp]
 · intro l' hl'
   obtain ⟨g,hg,hgl⟩ := oT S (pL l' hl')
   rw [n8 S c p hp,aD.rho]
   apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
   have hh := c.kC p g hg
   rw [c.Ip p S hc hp] at hh
   simpa only [hgl] using hh
end
open Set Finset
open scoped aE.Sparse
section
variable {Y : Type*}
def lT : (Y →₀ ℝ) →ₗ[ℝ] ℝ :=
 Finsupp.linearCombination ℝ (fun _ : Y => (1 : ℝ))
@[simp] lemma Bk (v : Y →₀ ℝ) :
   lT v = v.sum (fun _ r => r) := by
 simp [lT,Finsupp.linearCombination_apply]
def c9 (s : Finset Y) : Set (Y →₀ ℝ) :=
 {v | (∀ y, 0 ≤ v y) ∧ lT v = 1 ∧ v.support ⊆ s}
lemma N8 (s : Finset Y) : Convex ℝ (c9 s) := by
 intro v hv w hw a b ha hb hab
 refine ⟨?_,?_,?_⟩
 · intro y
   change 0 ≤ a * v y + b * w y
   exact add_nonneg (mul_nonneg ha (hv.1 y)) (mul_nonneg hb (hw.1 y))
 · change lT (a • v + b • w) = 1
   rw [map_add,map_smul,map_smul,hv.2.1,hw.2.1]
   simpa using hab
 · intro y hy
   by_contra h
   have hv0 : v y = 0 := Finsupp.notMem_support_iff.mp (fun hy => h (hv.2.2 hy))
   have hw0 : w y = 0 := Finsupp.notMem_support_iff.mp (fun hy => h (hw.2.2 hy))
   exact (Finsupp.mem_support_iff.mp hy) (by simp [Finsupp.add_apply,Finsupp.smul_apply,hv0,hw0])
lemma Jq (s : Finset Y) {y : Y} (hy : y ∈ s) :
   Finsupp.single y (1 : ℝ) ∈ c9 s := by
 classical
 refine ⟨?_, by simp, ?_⟩
 · intro z
   simp only [Finsupp.single_apply]
   split_ifs <;> norm_num
 · simpa using Finset.singleton_subset_iff.mpr hy
lemma Ee (s : Finset Y) (v : Y →₀ ℝ)
   (hv : v.support ⊆ s) :
   ∑ y ∈ s, v y • Finsupp.single y (1 : ℝ) = v := by
 classical
 ext z
 simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.single_apply]
 by_cases hz : z ∈ s
 · simp [hz,eq_comm]
 · have hvz := Finsupp.notMem_support_iff.mp (fun h => hz (hv h))
   simp [hz,hvz,eq_comm]
lemma s6 (s : Finset Y) (v : Y →₀ ℝ)
   (hv : v.support ⊆ s) : ∑ y ∈ s, v y = lT v := by
 rw [Bk,Finsupp.sum]
 exact (Finset.sum_subset hv (fun y _ hy => Finsupp.notMem_support_iff.mp hy)).symm
lemma cO (s : Finset Y) :
   convexHull ℝ ((fun y : Y => Finsupp.single y (1 : ℝ)) '' (s : Set Y)) =
     c9 s := by
 apply Set.Subset.antisymm
 · apply convexHull_min
   · rintro _ ⟨y,hy,rfl⟩
     exact Jq s hy
   · exact N8 s
 · intro v hv
   rw [← Ee s v hv.2.2]
   apply (convex_convexHull ℝ _).sum_mem
   · exact fun y _ => hv.1 y
   · exact (s6 s v hv.2.2).trans hv.2.1
   · intro y hy
     exact subset_convexHull ℝ _ ⟨y,hy,rfl⟩
lemma aD.j8 (p : aD Y) (s : Finset Y) :
   p.coeff ∈ convexHull ℝ
       ((fun y : Y => Finsupp.single y (1 : ℝ)) '' (s : Set Y)) ↔
     p.coeff.support ⊆ s := by
 rw [cO]
 exact ⟨fun h => h.2.2,fun h => ⟨p.nonneg,by simpa using p.total,h⟩⟩
lemma IG (s : Finset Y) :
   c9 s = {v | ∃ p : aD Y, p.coeff = v ∧ p.coeff.support ⊆ s} := by
 ext v
 constructor
 · intro h
   exact ⟨⟨v,h.1,by simpa using h.2.1⟩,rfl,h.2.2⟩
 · rintro ⟨p,rfl,hp⟩
   exact ⟨p.nonneg,by simpa using p.total,hp⟩
lemma vE (s : Finset Y) :
   IsCompact (c9 s) := by
 rw [← cO]
 exact (s.finite_toSet.image _).isCompact_convexHull ℝ
end
section
variable {Y : Type*} [DecidableEq Y]
lemma VN (K : PreAbstractSimplicialComplex Y) :
   (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces =
     (fun s : Finset Y => s.image (fun y => Finsupp.single y (1 : ℝ))) '' K.faces := rfl
lemma kM (K : PreAbstractSimplicialComplex Y) :
   (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space =
     {v | ∃ p : aD Y, p.coeff = v ∧ p.coeff.support ∈ K.faces} := by
 ext v
 rw [Geometry.SimplicialComplex.mem_space_iff]
 constructor
 · rintro ⟨s,hs,hv⟩
   rw [VN] at hs
   obtain ⟨t,ht,rfl⟩ := hs
   rw [Finset.coe_image,cO,IG] at hv
   obtain ⟨p,hp,hpt⟩ := hv
   exact ⟨p,hp,(K.isRelLowerSet_faces ht).2 hpt p.gC⟩
 · rintro ⟨p,rfl,hp⟩
   refine ⟨p.coeff.support.image (fun y => Finsupp.single y (1 : ℝ)),?_,?_⟩
   · exact ⟨p.coeff.support,hp,rfl⟩
   · rw [Finset.coe_image,p.j8]
end
variable {Y : Type*} [MetricSpace Y]
def aD.nV (n : ℕ) (hn : 0 < n)
   (hd : ∀ y z : Y, y ≠ z → 1 ≤ dist y z) : MetricSpace (aD Y) where
 dist := aD.rho n
 dist_self p := by simp [aD.rho,aD.Ed]
 dist_comm := aD.QG n
 dist_triangle := aD.RW n
 eq_of_dist_eq_zero := by
   intro p q hpq
   apply (aD.OP p q hd).mp
   rw [← aD.Sz hn,hpq,mul_zero]
def nU (S : Finset Y) (v : c9 S) : aD Y :=
 ⟨v.val,v.property.1,by simpa using v.property.2.1⟩
lemma tW (S : Finset Y) (hS : S.Nonempty) :
   (cV : Finset (S → ℝ)).Nonempty := by
 let : Nonempty S := hS.to_subtype
 obtain ⟨l,hl,_⟩ := oP (V := S) (0 : (S → ℝ) →L[ℝ] ℝ)
 exact ⟨l,hl⟩
lemma TQ (S : Finset Y) (hS : S.Nonempty) (n : ℕ)
   (p q : aD Y) (hp : p.coeff.support ⊆ S) (hq : q.coeff.support ⊆ S) :
   aD.rho n p q =
     (cV : Finset (S → ℝ)).sup' (tW S hS)
       (fun l => (∑ y : S, (p.coeff y-q.coeff y)*l y)/Real.sqrt n) := by
 obtain ⟨l,hl,heq,hmax⟩ := kB S p q hp hq n
 apply le_antisymm
 · rw [heq,n8 S p q hq]
   exact Finset.le_sup' (fun l => (∑ y : S, (p.coeff y-q.coeff y)*l y)/Real.sqrt n) hl
 · apply (Finset.sup'_le_iff _ _).mpr
   intro l' hl'
   rw [← n8 S p q hq]
   exact hmax l' hl'
lemma q5 (S : Finset Y) (n : ℕ) (hn : 0 < n)
   (hd : ∀ y z : Y, y ≠ z → 1 ≤ dist y z) :
   let := aD.nV n hn hd
   Continuous (nU S) := by
 let := aD.nV n hn hd
 by_cases hS : S.Nonempty
 · rw [continuous_iff_continuous_dist]
   have heq : (fun p : c9 S × c9 S =>
       dist (nU S p.1) (nU S p.2)) =
       fun p => (cV : Finset (S → ℝ)).sup' (tW S hS)
         (fun l => (∑ y : S, (p.1.val y-p.2.val y)*l y)/Real.sqrt n) := by
     funext p
     exact TQ S hS n _ _ p.1.property.2.2 p.2.property.2.2
   rw [heq]
   apply Continuous.finset_sup'_apply
   intro l _
   apply Continuous.div_const
   apply continuous_finsetSum
   intro y _
   apply Continuous.mul_const
   apply Continuous.sub
   · exact (oD (y : Y)).continuous.comp (continuous_subtype_val.comp continuous_fst)
   · exact (oD (y : Y)).continuous.comp (continuous_subtype_val.comp continuous_snd)
 · have : IsEmpty (c9 S) := ⟨fun v => hS
       ((nU S v).gC.mono v.property.2.2)⟩
   exact continuous_iff_continuousAt.mpr (fun v => isEmptyElim v)
lemma q7 (S : Finset Y) (n : ℕ) (hn : 0 < n)
   (hd : ∀ y z : Y, y ≠ z → 1 ≤ dist y z) :
   let := aD.nV n hn hd
   IsCompact {p : aD Y | p.coeff.support ⊆ S} := by
 let := aD.nV n hn hd
 let : CompactSpace (c9 S) := isCompact_iff_compactSpace.mp (vE S)
 have heq : {p : aD Y | p.coeff.support ⊆ S} =
     Set.range (nU S) := by
   ext p
   constructor
   · intro hp
     exact ⟨⟨p.coeff,p.nonneg,by simpa using p.total,hp⟩,rfl⟩
   · rintro ⟨v,rfl⟩
     exact v.property.2.2
 rw [heq]
 exact isCompact_range (q5 S n hn hd)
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
def bT (hΓ : Γ.Connected) : MetricSpace Y where
 dist a b := (Γ.dist a b : ℝ)
 dist_self a := by simp
 dist_comm a b := by rw [Γ.dist_comm]
 dist_triangle a b c := by
   exact_mod_cast (hΓ.preconnected a b).dist_triangle_left c
 eq_of_dist_eq_zero {a b} hab := by
   exact (hΓ.preconnected a b).dist_eq_zero_iff.mp (by exact_mod_cast hab)
lemma iG (hΓ : Γ.Connected) (a b : Y) (hab : a ≠ b) :
   (1 : ℝ) ≤ (Γ.dist a b : ℝ) := by
 have hd : Γ.dist a b ≠ 0 := by
   intro he
   exact hab ((hΓ.preconnected a b).dist_eq_zero_iff.mp he)
 exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
variable [DecidableEq Y] [Γ.LocallyFinite]
def neighborhood : ℕ → Y → Finset Y
 | 0, a => {a}
 | k+1, a => insert a ((Γ.neighborFinset a).biUnion (neighborhood k))
lemma JH {a b : Y} (p : Γ.Walk a b) (k : ℕ)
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
lemma o9 (hΓ : Γ.Connected) {a b : Y} {k : ℕ}
   (hab : Γ.dist a b ≤ k) : b ∈ neighborhood Γ k a := by
 obtain ⟨p,_,hp⟩ := hΓ.exists_path_of_dist a b
 exact JH Γ p k (hp ▸ hab)
omit [DecidableEq Y] [Γ.LocallyFinite] in
lemma xQ (σ : Finset Y) {n : ℕ} (hcard : σ.card=n+1)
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
lemma mK (hΓ : Γ.Connected) {n : ℕ} (hn : 0<n)
   (c p : aD Y) (σ : Finset Y) (hcard : σ.card=n+1)
   (hc : (Γ.induce (σ : Set Y)).Connected) (hp : p.coeff.support ⊆ σ)
   (s : ℝ) (hs : 0 ≤ s)
   (hball : @rho Y (bT Γ hΓ).toPseudoMetricSpace n c p ≤ s) :
   σ ⊆ c.coeff.support.biUnion
     (neighborhood Γ (⌊s * Real.sqrt (n : ℝ)⌋₊+n)) := by
 let : MetricSpace Y := bT Γ hΓ
 obtain ⟨a,ha,v,hv,hav⟩ := Bh hn c p
 have hle : (Γ.dist a v : ℝ) ≤ s * Real.sqrt (n : ℝ) := by
   change (Γ.dist a v : ℝ) ≤ Real.sqrt (n : ℝ) * rho n c p at hav
   calc _ ≤ Real.sqrt (n : ℝ) * rho n c p := hav
        _ ≤ Real.sqrt (n : ℝ) * s := mul_le_mul_of_nonneg_left hball (Real.sqrt_nonneg _)
        _ = _ := mul_comm _ _
 have hnat : Γ.dist a v ≤ ⌊s * Real.sqrt (n : ℝ)⌋₊ :=
   (Nat.le_floor_iff (mul_nonneg hs (Real.sqrt_nonneg _))).mpr hle
 intro w hw
 apply Finset.mem_biUnion.mpr
 refine ⟨a,ha,o9 Γ hΓ ?_⟩
 exact (hΓ.preconnected a v).dist_triangle_left w |>.trans
   (Nat.add_le_add hnat (xQ Γ σ hcard hc (hp hv) hw))
theorem n6 (hΓ : Γ.Connected) {n : ℕ} (hn : 0<n)
   (tops : Set (Finset Y))
   (htop : ∀ σ∈tops, σ.card=n+1 ∧ (Γ.induce (σ : Set Y)).Connected)
   (c : aD Y) (s : ℝ) (hs : 0 ≤ s) :
   {σ | σ∈tops ∧ ∃ p : aD Y, p.coeff.support ⊆ σ ∧
     @rho Y (bT Γ hΓ).toPseudoMetricSpace n c p ≤ s}.Finite := by
 let W := c.coeff.support.biUnion (neighborhood Γ (⌊s * Real.sqrt (n : ℝ)⌋₊+n))
 apply W.powerset.finite_toSet.subset
 rintro σ ⟨hσ,p,hp,hball⟩
 exact Finset.mem_powerset.mpr
   (mK Γ hΓ hn c p σ (htop σ hσ).1 (htop σ hσ).2 hp s hs hball)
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
lemma Bv (hΓ : Γ.Connected) {n : ℕ}
   (tops : Set (Finset Y))
   (htop : ∀ σ ∈ tops, σ.card = n+1 ∧ (Γ.induce (σ : Set Y)).Connected) (v : Y) :
   {σ | σ ∈ tops ∧ v ∈ σ}.Finite := by
 apply (neighborhood Γ n v).powerset.finite_toSet.subset
 intro σ hσ
 apply Finset.mem_powerset.mpr
 intro w hw
 exact o9 Γ hΓ
   (xQ Γ σ (htop σ hσ.1).1 (htop σ hσ.1).2 hσ.2 hw)
def m5 (tops : Set (Finset Y)) : Set (Y →₀ ℝ) :=
 ⋃ σ ∈ tops, c9 σ
def Iz (tops : Set (Finset Y)) (v : m5 tops) : aD Y where
 coeff := v.val
 nonneg := by
   obtain ⟨σ,_,hσ⟩ := Set.mem_iUnion₂.mp v.property
   exact hσ.1
 total := by
   obtain ⟨σ,_,hσ⟩ := Set.mem_iUnion₂.mp v.property
   simpa using hσ.2.1
lemma xg (hΓ : Γ.Connected) {n : ℕ}
   (tops : Set (Finset Y))
   (htop : ∀ σ ∈ tops, σ.card = n+1 ∧ (Γ.induce (σ : Set Y)).Connected) :
   LocallyFinite (fun σ : tops => {v : m5 tops | v.val ∈ c9 σ.val}) := by
 intro p
 let q := Iz tops p
 obtain ⟨y,hy⟩ := q.gC
 have hpos : 0 < q.coeff y := lt_of_le_of_ne (q.nonneg y) (Finsupp.mem_support_iff.mp hy).symm
 let U : Set (m5 tops) := {v | 0 < v.val y}
 have hU : IsOpen U := isOpen_lt continuous_const
   ((oD y).continuous.comp continuous_subtype_val)
 refine ⟨U,hU.mem_nhds hpos,?_⟩
 have hfin := Bv Γ hΓ tops htop y
 apply (hfin.preimage Subtype.val_injective.injOn).subset
 intro σ hσ
 obtain ⟨v,hv,hvU⟩ := hσ
 refine ⟨σ.property,hv.2.2 ?_⟩
 exact Finsupp.mem_support_iff.mpr (ne_of_gt hvU)
lemma DA (hΓ : Γ.Connected) {n : ℕ} (hn : 0 < n)
   (tops : Set (Finset Y))
   (htop : ∀ σ ∈ tops, σ.card = n+1 ∧ (Γ.induce (σ : Set Y)).Connected) :
   letI := bT Γ hΓ
   letI := aD.nV n hn (iG Γ hΓ)
   Continuous (Iz tops) := by
 let := bT Γ hΓ
 let := aD.nV n hn (iG Γ hΓ)
 apply (xg Γ hΓ tops htop).continuous
 · ext v
   simp only [Set.mem_iUnion,Set.mem_ofPred_eq,Set.mem_univ,iff_true]
   obtain ⟨σ,hσ,hv⟩ := Set.mem_iUnion₂.mp v.property
   exact ⟨⟨σ,hσ⟩,hv⟩
 · intro σ
   exact (vE σ.val).isClosed.preimage continuous_subtype_val
 · intro σ
   apply continuousOn_iff_continuous_domRestrict.mpr
   let f : {v : m5 tops | v.val ∈ c9 σ.val} → c9 σ.val :=
     fun v => ⟨v.val.val,v.property⟩
   have hf : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
   exact (q5 σ.val n hn (iG Γ hΓ)).comp hf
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
@[simp] lemma XF (e : Y ≃ Z) (p : aD Y) (z : Z) :
   (push e p).coeff z = p.coeff (e.symm z) := rfl
lemma Xk (e : Y ≃ Z) (p : aD Y) :
   (push e p).coeff.support = p.coeff.support.map e.toEmbedding := rfl
@[simp] lemma XP (e : Y ≃ Z) (p : aD Y) :
   push e.symm (push e p) = p := by
 apply aD.sW
 ext y
 simp
lemma Vw (e : Y ≃ Z) (p : aD Y) (f : Z → ℝ) :
   (push e p).expectation f = p.expectation (f ∘ e) := by
 classical
 unfold expectation Finsupp.sum
 rw [Xk,Finset.sum_map]
 simp
lemma XG (e : Y ≃ Z) (p q : aD Y) (f : Z → ℝ) :
   (push e p).gap (push e q) f = p.gap q (f ∘ e) := by
 simp [gap,Vw]
lemma IL [PseudoMetricSpace Y] [PseudoMetricSpace Z]
   (e : Y ≃ Z) (he : LipschitzWith 1 e) (p q : aD Y) :
   (push e p).transport (push e q) ≤ p.transport q := by
 apply vG
 intro f hf
 rw [XG]
 apply kC
 simpa using hf.comp he
lemma Wt [PseudoMetricSpace Y] [PseudoMetricSpace Z]
   (e : Y ≃ Z) (he : Isometry e) (p q : aD Y) :
   (push e p).transport (push e q) = p.transport q := by
 apply le_antisymm (IL e he.lipschitz p q)
 have hei : Isometry e.symm := by
   intro z w
   simpa using (he (e.symm z) (e.symm w)).symm
 simpa using IL e.symm hei.lipschitz (push e p) (push e q)
lemma XH [PseudoMetricSpace Y] [PseudoMetricSpace Z]
   (e : Y ≃ Z) (he : Isometry e) (n : ℕ) (p q : aD Y) :
   rho n (push e p) (push e q) = rho n p q := by
 simp [rho,Wt e he]
end aE.Sparse.aD
namespace aE.Sparse
open scoped Pointwise
variable {H Y : Type*} [Group H] [MulAction H Y]
scoped instance probabilityMulAction : MulAction H (aD Y) where
 smul h p := p.push (MulAction.toPerm h)
 one_smul p := by
   apply aD.sW
   ext y
   change p.coeff ((1 : H)⁻¹ • y) = p.coeff y
   simp
 mul_smul h k p := by
   apply aD.sW
   ext y
   change p.coeff ((h * k)⁻¹ • y) = p.coeff (k⁻¹ • (h⁻¹ • y))
   simp [mul_smul]
open scoped aE.Sparse
lemma jZ (h : H) (p : aD Y) :
   (h • p).coeff.support = p.coeff.support.map (MulAction.toPerm h).toEmbedding := rfl
lemma mo [PseudoMetricSpace Y]
   (hi : ∀ h : H, Isometry (fun y : Y => h • y))
   (h : H) (n : ℕ) (p q : aD Y) :
   aD.rho n (h • p) (h • q) = aD.rho n p q :=
 aD.XH (MulAction.toPerm h) (hi h) n p q
end aE.Sparse
namespace aE.Sparse.aF
open Set Finset
variable {H Y I : Type*} [Group H] [MulAction H Y]
def push (h : H) : (Y →₀ ℝ) ≃ₗ[ℝ] (Y →₀ ℝ) :=
 Finsupp.domLCongr (MulAction.toPerm h)
@[simp] lemma Bq (h : H) (p : Y →₀ ℝ) (y : Y) :
   push h p y = p (h⁻¹ • y) := by rfl
@[simp] lemma Xj (p : Y →₀ ℝ) : push (1:H) p = p := by ext y; simp
lemma Qg (h k : H) (p : Y →₀ ℝ) : push (h*k) p = push h (push k p) := by
 ext y
 simp [mul_smul]
@[simp] lemma qB (h : H) (p : Y →₀ ℝ) : push h⁻¹ (push h p) = p := by
 rw [← Qg,inv_mul_cancel,Xj]
structure Data (I : Type*) (Y : Type*) where
 form : I → (Y →₀ ℝ) →ₗ[ℝ] ℝ
 support : I → Finset Y
 vanish : ∀ i p, (∀ y ∈ support i, p y = 0) → form i p = 0
variable (d : Data I Y)
def form (j : H × I) : (Y →₀ ℝ) →ₗ[ℝ] ℝ :=
 (d.form j.2).comp (push j.1⁻¹).toLinearMap
lemma DX (k h : H) (i : I) (p : Y →₀ ℝ) :
   form d (k*h,i) (push k p) = form d (h,i) p := by
 change d.form i (push (k*h)⁻¹ (push k p)) = d.form i (push h⁻¹ p)
 rw [mul_inv_rev,Qg,qB]
lemma Qt {j : H × I} {p : Y →₀ ℝ} (hp : form d j p ≠ 0) :
   ∃ y ∈ d.support j.2, j.1 • y ∈ p.support := by
 by_contra! hh
 apply hp
 apply d.vanish
 intro y hy
 simpa using Finsupp.notMem_support_iff.mp (hh y hy)
variable [IsCancelSMul H Y]
lemma Q7 (i : I) (p : Y →₀ ℝ) :
   {h : H | form d (h,i) p ≠ 0}.Finite := by
 apply (Set.Finite.biUnion (d.support i).finite_toSet (fun y _ =>
   Set.Finite.preimage (fun h _ k _ he => IsCancelSMul.right_cancel h k y he)
     p.support.finite_toSet)).subset
 intro h hh
 obtain ⟨y,hy,hyp⟩ := Qt d hh
 exact Set.mem_iUnion₂.mpr ⟨y,hy,hyp⟩
variable [Fintype I]
lemma V8 (s : Finset (Y →₀ ℝ)) :
   {j : H × I | ∃ p ∈ s, form d j p ≠ 0}.Finite := by
 classical
 have hi : (⋃ i : I, (fun h : H => (h,i)) ''
     (⋃ p ∈ (s : Set (Y →₀ ℝ)), {h : H | form d (h,i) p ≠ 0})).Finite := by
   apply Set.finite_iUnion
   intro i
   exact (Set.Finite.biUnion s.finite_toSet
     (fun p _ => Q7 d i p)).image _
 apply hi.subset
 rintro ⟨h,i⟩ ⟨p,hp,hh⟩
 exact Set.mem_iUnion.mpr ⟨i,h,Set.mem_iUnion₂.mpr ⟨p,hp,hh⟩,rfl⟩
def relevant (s : Finset (Y →₀ ℝ)) : Finset (H × I) := (V8 d s).toFinset
@[simp] lemma Sl (s : Finset (Y →₀ ℝ)) (j : H × I) :
   j ∈ relevant d s ↔ ∃ p ∈ s, form d j p ≠ 0 := by simp [relevant]
lemma TJ (s : Finset (Y →₀ ℝ)) (j : H × I)
   (hj : j ∉ relevant d s) : ∀ p ∈ convexHull ℝ (s : Set (Y →₀ ℝ)), form d j p = 0 := by
 have hs : (s : Set (Y →₀ ℝ)) ⊆ (form d j).ker := by
   intro p hp
   by_contra hh
   exact hj ((Sl d s j).mpr ⟨p,hp,hh⟩)
 exact convexHull_min hs (form d j).ker.convex
lemma Fj (k h : H) (i : I) (s : Finset (Y →₀ ℝ)) :
   (k*h,i) ∈ relevant d (s.map (push k).toEmbedding) ↔ (h,i) ∈ relevant d s := by
 simp only [Sl]
 constructor
 · rintro ⟨p,hp,hh⟩
   obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
   exact ⟨q,hq,by simpa [DX] using hh⟩
 · rintro ⟨p,hp,hh⟩
   exact ⟨push k p,Finset.mem_map.mpr ⟨p,hp,rfl⟩,by simpa [DX] using hh⟩
def QN (k : H) (s : Finset (Y →₀ ℝ)) :
   relevant (H := H) d s ≃ relevant (H := H) d (s.map (push k).toEmbedding) where
 toFun j := ⟨(k*j.val.1,j.val.2),(Fj d k j.val.1 j.val.2 s).mpr j.property⟩
 invFun j := ⟨(k⁻¹*j.val.1,j.val.2),by
   have hh := (Fj d k (k⁻¹*j.val.1) j.val.2 s)
   simpa using hh.mp (by simpa only [mul_inv_cancel_left] using j.property)⟩
 left_inv j := by ext <;> simp
 right_inv j := by ext <;> simp
lemma RK (k : H) (s : Finset (Y →₀ ℝ)) (i : relevant (H := H) d s) :
   (form d (QN d k s i).val).comp (push k).toLinearMap = form d i.val := by
 apply LinearMap.ext
 intro p
 exact DX d k i.val.1 i.val.2 p
end aE.Sparse.aF
namespace aE.Sparse.cD
open Set Finset
open scoped aE.Sparse
variable {H Y C : Type*} [Group H] [MulAction H Y] [MetricSpace Y]
variable (S : C → Finset Y) (c : C → aD Y) (n : ℕ)
abbrev Index := Σ i : C, ↥(cV : Finset (S i → ℝ))
def data : aF.Data (Index S) Y where
 form j := (l5 (S j.1) (c j.1) n j.2.val).toLinearMap
 support j := S j.1
 vanish j p hp := by
   rw [ContinuousLinearMap.coe_coe,zV]
   apply Finset.sum_eq_zero
   intro y _
   rw [hp y y.property,mul_zero]
omit [MetricSpace Y] in
lemma Qn (h : H) (p : aD Y) :
   aF.push h p.coeff = (h • p).coeff := by
 ext y
 rfl
lemma RP (h : H) (j : Index S) (p : aD Y) :
   aF.form (data S c n) (h,j) p.coeff =
     l5 (S j.1) (c j.1) n j.2.val (h⁻¹ • p).coeff := by
 change l5 (S j.1) (c j.1) n j.2.val (aF.push h⁻¹ p.coeff) = _
 rw [Qn]
lemma Lj (hi : ∀ h : H, Isometry (fun y : Y => h • y))
   (hc : ∀ i, (c i).coeff.support ⊆ S i) (h : H) (i : C)
   (p : aD Y) (hp : (h⁻¹ • p).coeff.support ⊆ S i) :
   ∃ l : ↥(cV : Finset (S i → ℝ)),
     aD.rho n (h • c i) p =
       aF.form (data S c n) (h,⟨i,l⟩) p.coeff ∧
     ∀ l' : ↥(cV : Finset (S i → ℝ)),
       aF.form (data S c n) (h,⟨i,l'⟩) p.coeff ≤
         aD.rho n (h • c i) p := by
 have he : aD.rho n (h • c i) p = aD.rho n (c i) (h⁻¹ • p) := by
   simpa only [smul_inv_smul] using mo hi h n (c i) (h⁻¹ • p)
 obtain ⟨l,hl,heq,hmax⟩ := kB (S i) (c i) (h⁻¹ • p) (hc i) hp n
 refine ⟨⟨l,hl⟩,?_,?_⟩
 · rw [RP,he]
   exact heq
 · intro l'
   rw [RP,he]
   exact hmax _ l'.property
lemma MW (hi : ∀ h : H, Isometry (fun y : Y => h • y))
   (hc : ∀ i, (c i).coeff.support ⊆ S i) (h : H) (i : C)
   (p : aD Y) (hp : (h⁻¹ • p).coeff.support ⊆ S i) (t : ℝ) :
   t ≤ aD.rho n (h • c i) p ↔
     ∃ l : ↥(cV : Finset (S i → ℝ)),
       t ≤ aF.form (data S c n) (h,⟨i,l⟩) p.coeff := by
 obtain ⟨l,he,hm⟩ := Lj S c n hi hc h i p hp
 exact ⟨fun hh => ⟨l,he ▸ hh⟩,fun ⟨l',hh⟩ => hh.trans (hm l')⟩
lemma ME (hi : ∀ h : H, Isometry (fun y : Y => h • y))
   (hc : ∀ i, (c i).coeff.support ⊆ S i) (h : H) (i : C)
   (p : aD Y) (hp : (h⁻¹ • p).coeff.support ⊆ S i) (t : ℝ) :
   aD.rho n (h • c i) p = t ↔
     (∀ l : ↥(cV : Finset (S i → ℝ)),
       aF.form (data S c n) (h,⟨i,l⟩) p.coeff ≤ t) ∧
     ∃ l : ↥(cV : Finset (S i → ℝ)),
       aF.form (data S c n) (h,⟨i,l⟩) p.coeff = t := by
 obtain ⟨l,he,hm⟩ := Lj S c n hi hc h i p hp
 constructor
 · intro hh
   exact ⟨fun l' => hh ▸ hm l',l,he.symm.trans hh⟩
 · rintro ⟨hle,l',hlt⟩
   exact le_antisymm (he ▸ hle l) (hlt ▸ hm l')
end aE.Sparse.cD
namespace aE.Sparse.aF
open Set Finset
open scoped aE.Sparse
variable {H Y I X : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y] [Fintype I]
variable (d : Data I Y) {t : ℝ} (ht : 0 < t)
def cuts : Cuts.fG (Y →₀ ℝ) (H × I) where
 form := form d
 level := fun _ => t
 positive := fun _ => ht
 relevant := relevant d
 vanish := TJ d
lemma XL {K L : Geometry.SimplicialComplex ℝ (Y →₀ ℝ)} (k : H)
   (hKL : ∀ s ∈ K.faces, s.map (push k).toEmbedding ∈ L.faces)
   {s : Finset (Y →₀ ℝ)} (hs : s ∈ ((cuts (H := H) d ht).fD K).c7.faces) :
   s.map (push k).toEmbedding ∈ ((cuts (H := H) d ht).fD L).c7.faces := by
 apply Cuts.iw.TY ((cuts (H := H) d ht).fD K)
   ((cuts (H := H) d ht).fD L) (push k).toLinearMap (push k).injective hKL
   (fun u _ => QN d k u) _ _ hs
 · intro u _ j
   exact RK d k u j
 · intros
   rfl
variable [TopologicalSpace X] [MulAction H X]
def Equivariant {K : Geometry.SimplicialComplex ℝ (Y →₀ ℝ)}
   (T : Cuts.cQ X K) : Prop :=
 ∀ (k : H) (x : X) s, s ∈ (T.val x).complex.faces →
   s.map (push k).toEmbedding ∈ (T.val (k • x)).complex.faces
lemma vO {K : Geometry.SimplicialComplex ℝ (Y →₀ ℝ)}
   (T : Cuts.cQ X K) (hT : Equivariant (H := H) T) :
   Equivariant (H := H) ((cuts (H := H) d ht).Cd T) := by
 intro k x s hs
 exact XL d ht k (hT k x) hs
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
lemma Jj {Q : Set V} (hQ : IsCompact Q) {r : ℝ} (hr : 0 < r) :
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
theorem Ez (S : Set V) (P : I → Set V) (F : Finset I)
   (hcompact : ∀ i ∈ F, IsCompact (P i)) (hPS : ∀ i ∈ F, P i ⊆ S)
   (hcover : ∀ x ∈ S, ∃ h : H, ∃ i ∈ F, ∃ y ∈ P i, h • y = x)
   (hisom : ∀ h : H, Isometry (fun x : V => h • x)) {r : ℝ} (hr : 0 < r) :
   ∃ C : Finset V, (C : Set V) ⊆ S ∧
     ∀ x ∈ S, ∃ h : H, ∃ c ∈ C, dist x (h • c) < r := by
 have hQ : IsCompact (⋃ i ∈ F, P i) := F.finite_toSet.isCompact_biUnion hcompact
 obtain ⟨C,hC,hcov⟩ := Jj hQ hr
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
lemma Kt (K : PreAbstractSimplicialComplex Y)
   (v : (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
   ∃ p : aD Y, p.coeff = v.val ∧ p.coeff.support ∈ K.faces := by
 exact (show v.val ∈ {w | ∃ p : aD Y, p.coeff=w ∧ p.coeff.support ∈ K.faces} from
   (kM K) ▸ v.property)
def c8 (K : PreAbstractSimplicialComplex Y)
   (v : (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) : aD Y :=
 Classical.choose (Kt K v)
lemma cw (K : PreAbstractSimplicialComplex Y)
   (v : (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
   (c8 K v).coeff = v.val :=
 (Classical.choose_spec (Kt K v)).1
lemma dG (K : PreAbstractSimplicialComplex Y)
   (v : (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
   (c8 K v).coeff.support ∈ K.faces :=
 (Classical.choose_spec (Kt K v)).2
def SO (K : PreAbstractSimplicialComplex Y) (W : Finset Y) : Set (Y →₀ ℝ) :=
 {v | v ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space ∧ v.support ⊆ W}
lemma Rb (K : PreAbstractSimplicialComplex Y) (W : Finset Y) :
   Cuts.bU (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) (SO K W) := by
 intro v hv
 obtain ⟨p,hp,hpK⟩ := (kM K) ▸ hv.1
 subst v
 refine ⟨p.coeff.support.image (fun y => Finsupp.single y (1:ℝ)),
   ⟨p.coeff.support,hpK,rfl⟩,?_,?_⟩
 · rw [Finset.coe_image,p.j8]
 · intro w hw
   have hw' := hw
   rw [Finset.coe_image,cO] at hw'
   exact ⟨(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space
     ⟨p.coeff.support,hpK,rfl⟩ hw,hw'.2.2.trans hv.2⟩
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite]
def jA (c : aD Y) (n : ℕ) (R : ℝ) : Finset Y :=
 c.coeff.support ∪ c.coeff.support.biUnion
   (neighborhood Γ (⌊R * Real.sqrt (n : ℝ)⌋₊+n))
lemma qL (c : aD Y) (n : ℕ) (R : ℝ) :
   c.coeff.support ⊆ jA Γ c n R := Finset.subset_union_left
lemma Bd (hΓ : Γ.Connected) {n : ℕ} (hn : 0 < n)
   (K : PreAbstractSimplicialComplex Y)
   (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
     (Γ.induce (σ : Set Y)).Connected)
   (c p : aD Y) (hp : p.coeff.support ∈ K.faces)
   {R : ℝ} (hR : 0 ≤ R)
   (hball : @aD.rho Y (bT Γ hΓ).toPseudoMetricSpace n c p ≤ R) :
   p.coeff.support ⊆ jA Γ c n R := by
 obtain ⟨σ,_,hs,hcard,hconn⟩ := hK _ hp
 exact hs.trans ((mK Γ hΓ hn c p σ hcard hconn hs R hR hball).trans
   Finset.subset_union_right)
def vQ (K : PreAbstractSimplicialComplex Y) (n : ℕ) : Set (Finset Y) :=
 {s | s ∈ K.faces ∧ s.card=n+1}
lemma vX (K : PreAbstractSimplicialComplex Y) (n : ℕ)
   (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1) :
   (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space =
     m5 (vQ K n) := by
 ext v
 rw [kM]
 constructor
 · rintro ⟨p,rfl,hp⟩
   obtain ⟨σ,hσ,hs,hcard⟩ := hK _ hp
   exact Set.mem_iUnion₂.mpr ⟨σ,⟨hσ,hcard⟩,p.nonneg,by simpa using p.total,hs⟩
 · intro hv
   obtain ⟨σ,hσ,hv⟩ := Set.mem_iUnion₂.mp hv
   rw [IG] at hv
   obtain ⟨p,rfl,hp⟩ := hv
   exact ⟨p,rfl,(K.isRelLowerSet_faces hσ.1).2 hp p.gC⟩
lemma Fz (hΓ : Γ.Connected) {n : ℕ} (hn : 0 < n)
   (K : PreAbstractSimplicialComplex Y)
   (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1)
   (hconn : ∀ σ ∈ vQ K n, (Γ.induce (σ : Set Y)).Connected) :
   letI := bT Γ hΓ
   letI := aD.nV n hn (iG Γ hΓ)
   Continuous (c8 K) := by
 let := bT Γ hΓ
 let := aD.nV n hn (iG Γ hΓ)
 let e : (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space →
     m5 (vQ K n) := fun v =>
   ⟨v.val,(vX K n hK) ▸ v.property⟩
 have he : Continuous e := continuous_subtype_val.subtype_mk _
 have hc := (DA Γ hΓ hn (vQ K n)
   (fun σ hσ => ⟨hσ.2,hconn σ hσ⟩)).comp he
 convert hc using 1
 funext v
 apply aD.sW
 exact cw K v
def aV (hΓ : Γ.Connected) (K : PreAbstractSimplicialComplex Y)
   (n : ℕ) (c : aD Y) (v : Y →₀ ℝ) : ℝ :=
 if hv : v ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space then
   @aD.rho Y (bT Γ hΓ).toPseudoMetricSpace n c (c8 K ⟨v,hv⟩)
 else 0
omit [Γ.LocallyFinite] in
lemma gI (hΓ : Γ.Connected) (K : PreAbstractSimplicialComplex Y)
   (n : ℕ) (c p : aD Y) (hp : p.coeff.support ∈ K.faces) :
   aV Γ hΓ K n c p.coeff =
     @aD.rho Y (bT Γ hΓ).toPseudoMetricSpace n c p := by
 have hv : p.coeff ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := by
   rw [kM]
   exact ⟨p,rfl,hp⟩
 simp only [aV,dif_pos hv]
 congr 1
 apply aD.sW
 exact cw K ⟨p.coeff,hv⟩
lemma n5 (hΓ : Γ.Connected) {n : ℕ} (hn : 0 < n)
   (K : PreAbstractSimplicialComplex Y)
   (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1)
   (hconn : ∀ σ ∈ vQ K n, (Γ.induce (σ : Set Y)).Connected)
   (c : aD Y) :
   ContinuousOn (aV Γ hΓ K n c)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := by
 let := bT Γ hΓ
 let := aD.nV n hn (iG Γ hΓ)
 apply continuousOn_iff_continuous_domRestrict.mpr
 have hc := (continuous_const (y := c)).dist (Fz Γ hΓ hn K hK hconn)
 convert hc using 1
 funext v
 change aV Γ hΓ K n c v.val = _
 simp only [aV,dif_pos v.property]
 rfl
end Sparse.aR
namespace Sparse.cD
open Set Finset
open scoped aE.Sparse Classical
variable {H Y C : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [MetricSpace Y]
variable (S : C → Finset Y) (c : C → aD Y) (n : ℕ)
def branches (h : H) (i : C) : Finset (H × Index S) :=
 Finset.univ.image (fun l : ↥(cV : Finset (S i → ℝ)) => (h,⟨i,l⟩))
omit [Group H] [MulAction H Y] [DecidableEq Y] in
lemma rH (h : H) (i : C) (j : H × Index S) :
   j ∈ branches S h i ↔ ∃ l : ↥(cV : Finset (S i → ℝ)), j=(h,⟨i,l⟩) := by
 simp [branches,eq_comm]
omit [DecidableEq Y] [MetricSpace Y] in
lemma uj (h : H) (p : aD Y) (W : Finset Y) :
   (h⁻¹ • p).coeff.support ⊆ W ↔
     p.coeff.support ⊆ W.map (MulAction.toPerm h).toEmbedding := by
 have hh : p.coeff.support = (h⁻¹ • p).coeff.support.map (MulAction.toPerm h).toEmbedding := by
   rw [← jZ,smul_inv_smul]
 rw [hh,Finset.map_subset_map]
def gY (K : PreAbstractSimplicialComplex Y) (h : H) (i : C) : Set (Y →₀ ℝ) :=
 aR.SO K ((S i).map (MulAction.toPerm h).toEmbedding)
omit [MetricSpace Y] in
lemma qX (K : PreAbstractSimplicialComplex Y) (h : H) (i : C) :
   Cuts.bU (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
     (gY S K h i) := aR.Rb _ _
omit [MetricSpace Y] in
lemma k8 (K : PreAbstractSimplicialComplex Y) (h : H) (i : C)
   (p : aD Y) :
   p.coeff ∈ gY S K h i ↔
     p.coeff ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space ∧
       (h⁻¹ • p).coeff.support ⊆ S i := by
 exact and_congr_right fun _ => (uj h p (S i)).symm
variable [IsCancelSMul H Y] [Fintype C]
lemma MO (hi : ∀ h : H, Isometry (fun y : Y => h • y))
   (hc : ∀ i, (c i).coeff.support ⊆ S i)
   (K : PreAbstractSimplicialComplex Y) (h : H) (i : C) (p : aD Y)
   {t : ℝ} (ht : 0<t) :
   p.coeff ∈ ((aF.cuts (H := H) (data S c n) ht).jK
       (gY S K h i) (branches S h i)) ↔
     p.coeff ∈ gY S K h i ∧ aD.rho n (h • c i) p=t := by
 change (p.coeff ∈ gY S K h i ∧
     ∀ j ∈ branches S h i, aF.form (data S c n) j p.coeff ≤ t) ∧
     (∃ j ∈ branches S h i, aF.form (data S c n) j p.coeff=t) ↔ _
 constructor
 · rintro ⟨⟨hp,hle⟩,j,hj,he⟩
   obtain ⟨l,rfl⟩ := (rH S h i j).mp hj
   refine ⟨hp,(ME S c n hi hc h i p ((k8 S K h i p).mp hp).2 t).mpr ?_⟩
   exact ⟨fun l' => hle _ ((rH S h i _).mpr ⟨l',rfl⟩),l,he⟩
 · rintro ⟨hp,he⟩
   obtain ⟨hle,l,hl⟩ := (ME S c n hi hc h i p
     ((k8 S K h i p).mp hp).2 t).mp he
   refine ⟨⟨hp,?_⟩,(h,⟨i,l⟩),(rH S h i _).mpr ⟨l,rfl⟩,hl⟩
   intro j hj
   obtain ⟨l',rfl⟩ := (rH S h i j).mp hj
   exact hle l'
end Sparse.cD
namespace Sparse.aR
open Set Finset
open scoped aE.Sparse Classical
section
variable {H Y C : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
 [DecidableEq Y] [Fintype C]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable [mY : MetricSpace Y] (hm : mY = bT Γ hΓ)
variable {n : ℕ} (hn : 0<n) (K : PreAbstractSimplicialComplex Y)
variable (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
variable (hi : ∀ h : H, Isometry (fun y : Y => h • y))
include hn hK hact hi hm
omit [IsCancelSMul H Y] [Fintype C] in
lemma Dv (c : C → aD Y) (h : H) (i : C)
   (p : aD Y) (hp : p.coeff.support ∈ K.faces)
   {R : ℝ} (hR : 0≤R) (hball : aD.rho n (h • c i) p ≤ R) :
   (h⁻¹ • p).coeff.support ⊆ jA Γ (c i) n R := by
 subst mY
 let := bT Γ hΓ
 have hp' : (h⁻¹ • p).coeff.support ∈ K.faces := by
   rw [jZ]
   exact hact h⁻¹ _ hp
 apply Bd Γ hΓ hn K hK _ _ hp' hR
 have he := mo hi h⁻¹ n (h • c i) p
 rw [inv_smul_smul] at he
 rw [he]
 exact hball
lemma B8 (c : C → aD Y) (h : H) (i : C)
   {R t : ℝ} (hR : 0≤R) (ht : 0<t) (htR : t≤R) :
   let S := fun i => jA Γ (c i) n R
   (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space ∩
       {v | aV Γ hΓ K n (h • c i) v=t} =
     (aF.cuts (H := H) (cD.data S c n) ht).jK
       (cD.gY S K h i) (cD.branches S h i) := by
 subst mY
 let := bT Γ hΓ
 let S := fun i => jA Γ (c i) n R
 ext v
 constructor
 · rintro ⟨hv,he⟩
   change aV Γ hΓ K n (h • c i) v = t at he
   let p := c8 K ⟨v,hv⟩
   have hp : p.coeff = v := cw K _
   have hpK := dG K ⟨v,hv⟩
   have he' : aD.rho n (h • c i) p=t := by
     rw [← hp,gI Γ hΓ K n _ p hpK] at he
     exact he
   rw [← hp]
   apply (cD.MO S c n hi (fun i => qL Γ (c i) n R) K h i p ht).mpr
   refine ⟨(cD.k8 S K h i p).mpr ⟨hp.symm ▸ hv,?_⟩,he'⟩
   exact Dv Γ hΓ rfl hn K hK hact hi c h i p hpK hR (he' ▸ htR)
 · intro hv
   have hvK : v ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := hv.1.1.1
   let p := c8 K ⟨v,hvK⟩
   have hp : p.coeff=v := cw K _
   rw [← hp] at hv ⊢
   obtain ⟨_,he⟩ := (cD.MO S c n hi
     (fun i => qL Γ (c i) n R) K h i p ht).mp hv
   refine ⟨hp.symm ▸ hvK,?_⟩
   change aV Γ hΓ K n (h • c i) p.coeff = t
   rw [gI Γ hΓ K n _ p (dG K ⟨v,hvK⟩)]
   exact he
end
section
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable [mY : MetricSpace Y] (hm : mY = bT Γ hΓ)
variable {n : ℕ} (hn : 0<n) (K : PreAbstractSimplicialComplex Y)
def aW (n : ℕ) (p q : Y →₀ ℝ) : ℝ :=
 if hp : p ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space then
   if hq : q ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space then
     @aD.rho Y (bT Γ hΓ).toPseudoMetricSpace n
       (c8 K ⟨p,hp⟩) (c8 K ⟨q,hq⟩)
   else 0
 else 0
omit [Γ.LocallyFinite] [MetricSpace Y] in
lemma JN (n : ℕ) (p q : aD Y)
   (hp : p.coeff.support ∈ K.faces) (hq : q.coeff.support ∈ K.faces) :
   aW Γ hΓ K n p.coeff q.coeff =
     @aD.rho Y (bT Γ hΓ).toPseudoMetricSpace n p q := by
 have hp' : p.coeff ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
   (kM K).symm ▸ ⟨p,rfl,hp⟩
 have hq' : q.coeff ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
   (kM K).symm ▸ ⟨q,rfl,hq⟩
 simp only [aW,dif_pos hp',dif_pos hq']
 congr 1 <;> apply aD.sW <;> exact cw K _
omit [Γ.LocallyFinite] [MetricSpace Y] in
lemma oC (n : ℕ) (c : aD Y)
   (p : Y →₀ ℝ) (hp : p ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space)
   (q : Y →₀ ℝ) (hq : q ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
   aW Γ hΓ K n p q ≤ aV Γ hΓ K n c p +
     aV Γ hΓ K n c q := by
 let := bT Γ hΓ
 simp only [aW,aV,dif_pos hp,dif_pos hq]
 exact (aD.RW n _ c _).trans_eq (by rw [aD.QG n _ c])
omit [DecidableEq Y] [Γ.LocallyFinite] in
include hm hn in
lemma Jk
   (hi : ∀ h : H, Isometry (fun y : Y => h • y))
   (F : Finset (Finset Y)) (hF : ∀ s ∈ F, s ∈ K.faces)
   (hrep : ∀ s ∈ K.faces, ∃ h : H, ∃ τ ∈ F, s = τ.map (MulAction.toPerm h).toEmbedding)
   {r : ℝ} (hr : 0<r) :
   ∃ C : Finset (aD Y), (∀ c ∈ C, c.coeff.support ∈ K.faces) ∧
     ∀ p : aD Y, p.coeff.support ∈ K.faces →
       ∃ h : H, ∃ c ∈ C, aD.rho n p (h • c) < r := by
 subst mY
 let := bT Γ hΓ
 let := aD.nV n hn (iG Γ hΓ)
 let S : Set (aD Y) := {p | p.coeff.support ∈ K.faces}
 let P : Finset Y → Set (aD Y) := fun s => {p | p.coeff.support ⊆ s}
 obtain ⟨C,hC,hcov⟩ := Ez (H := H) S P F
   (fun s _ => q7 s n hn (iG Γ hΓ))
   (fun s hs p hp => (K.isRelLowerSet_faces (hF s hs)).2 hp p.gC)
   (by
     intro p hp
     obtain ⟨h,τ,hτ,he⟩ := hrep p.coeff.support hp
     refine ⟨h,τ,hτ,h⁻¹ • p,?_,smul_inv_smul h p⟩
     change (h⁻¹ • p).coeff.support ⊆ τ
     rw [cD.uj]
     exact he.subset)
   (fun h => Isometry.of_dist_eq (fun p q => mo hi h n p q)) hr
 exact ⟨C,hC,hcov⟩
end
variable {H Y : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
variable (K : PreAbstractSimplicialComplex Y)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
include hact in
lemma Jm (h : H) (v : Y →₀ ℝ)
   (hv : v ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
   aF.push h v ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := by
 obtain ⟨p,rfl,hp⟩ := (kM K) ▸ hv
 rw [cD.Qn,kM]
 refine ⟨h • p,rfl,?_⟩
 rw [jZ]
 exact hact h _ hp
include hact in
lemma p8 (Γ : SimpleGraph Y) (hΓ : Γ.Connected)
   (hi : ∀ h : H, @Isometry Y Y (bT Γ hΓ).toPseudoEMetricSpace
     (bT Γ hΓ).toPseudoEMetricSpace (fun y => h • y))
   (n : ℕ) (h : H) (c : aD Y) (v : Y →₀ ℝ)
   (hv : v ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
   aV Γ hΓ K n (h • c) (aF.push h v) =
     aV Γ hΓ K n c v := by
 let := bT Γ hΓ
 obtain ⟨p,rfl,hp⟩ := (kM K) ▸ hv
 have hhp : (h • p).coeff.support ∈ K.faces := by
   rw [jZ]
   exact hact h _ hp
 rw [cD.Qn,gI Γ hΓ K n _ _ hhp,
   gI Γ hΓ K n _ _ hp]
 exact mo hi h n c p
end Sparse.aR
namespace Sparse.aF
open scoped aE.Sparse
variable {H Y X : Type*} [Group H] [MulAction H Y] [TopologicalSpace X] [MulAction H X]
def jS {K : Geometry.SimplicialComplex ℝ (Y →₀ ℝ)}
   {T : Cuts.cQ X K} (P : Cuts.d7 T) : Prop :=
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
variable [mY : MetricSpace Y] (hm : mY = bT Γ hΓ)
variable {n : ℕ} (hn : 0<n) (K : PreAbstractSimplicialComplex Y)
variable (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
variable (hi : ∀ h : H, Isometry (fun y : Y => h • y))
omit [Group H] [MulAction H Y] [IsCancelSMul H Y] [Countable H] [Fintype C]
   [TopologicalSpace X] [CompactSpace X] [MulAction H X]
   [Γ.LocallyFinite] [MetricSpace Y] in
lemma JI :
   (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces.Countable := by
 change (Finset.image (fun y => Finsupp.single y (1:ℝ)) '' K.faces).Countable
 exact (Set.to_countable K.faces).image _
include hm hn hK hact hi in
theorem AY
   (T : Cuts.cQ X (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (P : Cuts.d7 T) (hT : aF.Equivariant (H := H) T)
   (hP : aF.jS (H := H) P)
   (c : C → aD Y) {R : ℝ} (hR : 0<R)
   (hcover : ∀ p : aD Y, p.coeff.support ∈ K.faces →
     ∃ h : H, ∃ i : C, aD.rho n p (h • c i) < R/2) :
   ∃ A : Cuts.j5 (aW Γ hΓ K n) R T P,
     aF.Equivariant (H := H) A.next ∧
     aF.jS (H := H) A.zero := by
 subst mY
 let := bT Γ hΓ
 let S := fun i => jA Γ (c i) n R
 let d := cD.data S c n
 obtain ⟨t,ht,hgen⟩ := T.P7 (JI K)
   (fun j : H × cD.Index S => aF.form d j) (by linarith : R/2<R)
 have ht0 : 0<t := lt_trans (by linarith) ht.1
 let D := aF.cuts (H := H) d ht0
 let A : Cuts.j5 (aW Γ hΓ K n) R T P := by
   refine D.Xv T P (aW Γ hΓ K n) R t
     (fun i : H × C => aV Γ hΓ K n (i.1 • c i.2))
     (fun i : H × C => cD.gY S K i.1 i.2)
     (fun i : H × C => cD.branches S i.1 i.2)
     (fun i => cD.qX S K i.1 i.2)
     (fun i => B8 Γ hΓ rfl hn K hK hact hi c i.1 i.2 hR.le ht0 ht.2.le)
     (fun _ => rfl) ?_ ?_ ?_ ?_ ht.2.le
   · intro x F hF j
     obtain ⟨v,hv⟩ := (T.val x).complex.nonempty_of_mem_faces hF
     exact ⟨v,hv,hgen x F hF j v hv⟩
   · intro i
     apply n5 Γ hΓ hn K
       (fun s hs => by obtain ⟨σ,hσ,hsσ,hcard,_⟩ := hK s hs; exact ⟨σ,hσ,hsσ,hcard⟩)
     intro σ hσ
     obtain ⟨τ,_,hστ,hτ,hconn⟩ := hK σ hσ.1
     have hσcard : σ.card=n+1 := hσ.2
     have he : σ=τ := Finset.eq_of_subset_of_card_le hστ (by omega)
     rw [he]
     exact hconn
   · intro v hv
     let p := c8 K ⟨v,hv⟩
     obtain ⟨h,i,hpi⟩ := hcover p (dG K ⟨v,hv⟩)
     refine ⟨(h,i),?_⟩
     change aV Γ hΓ K n (h • c i) v < t
     have he : p.coeff = v := cw K ⟨v,hv⟩
     rw [← he, gI Γ hΓ K n _ _ (dG K ⟨v,hv⟩)]
     rw [aD.QG n (h • c i) p]
     exact hpi.trans ht.1
   · intro i p hp q hq
     exact oC Γ hΓ K n (i.1 • c i.2) p hp q hq
 refine ⟨A,aF.vO d ht0 T hT,?_⟩
 intro k x v hv
 change aF.push k v ∈ P.val (k • x) ∩
   ⋃ i : H × C, D.jK (cD.gY S K i.1 i.2)
     (cD.branches S i.1 i.2)
 have hv' : v ∈ P.val x ∩
   ⋃ i : H × C, D.jK (cD.gY S K i.1 i.2)
     (cD.branches S i.1 i.2) := hv
 obtain ⟨hPv,hv''⟩ := hv'
 obtain ⟨i,hi'⟩ := Set.mem_iUnion.mp hv''
 have hsp (j : H × C) := B8 Γ hΓ rfl hn K hK hact hi c
   j.1 j.2 hR.le ht0 ht.2.le
 have hvK := (hsp i).symm ▸ hi'
 refine ⟨hP k x v hPv,Set.mem_iUnion.mpr ⟨(k*i.1,i.2),?_⟩⟩
 rw [← hsp (k*i.1,i.2)]
 refine ⟨Jm K hact k v hvK.1,?_⟩
 change aV Γ hΓ K n ((k*i.1) • c i.2) (aF.push k v) = t
 rw [mul_smul,p8 K hact Γ hΓ hi n k (i.1 • c i.2) v hvK.1]
 exact hvK.2
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
 [Countable H] [Countable Y] [DecidableEq Y]
 [TopologicalSpace X] [CompactSpace X] [MulAction H X]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable [mY : MetricSpace Y] (hm : mY = bT Γ hΓ)
variable {n : ℕ} (hn : 0<n) (K : PreAbstractSimplicialComplex Y)
variable (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
variable (hi : ∀ h : H, Isometry (fun y : Y => h • y))
include hm hn hK hact hi in
theorem Oo
   (F : Finset (Finset Y)) (hF : ∀ s ∈ F, s ∈ K.faces)
   (hrep : ∀ s ∈ K.faces, ∃ h : H, ∃ τ ∈ F, s = τ.map (MulAction.toPerm h).toEmbedding)
   (T : Cuts.cQ X (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (P : Cuts.d7 T) (hT : aF.Equivariant (H := H) T)
   (hP : aF.jS (H := H) P)
   {R : ℝ} (hR : 0<R) :
   ∃ A : Cuts.j5 (aW Γ hΓ K n) R T P,
     aF.Equivariant (H := H) A.next ∧
     aF.jS (H := H) A.zero := by
 obtain ⟨C,_,hcov⟩ := Jk Γ hΓ hm hn K hi F hF hrep
   (by linarith : 0 < R/2)
 exact AY Γ hΓ hm hn K hK hact hi T P hT hP
   (fun c : C => c.val) hR (by
     intro p hp
     obtain ⟨h,c,hc,hd⟩ := hcov p hp
     exact ⟨h,⟨c,hc⟩,hd⟩)
end Sparse.aR
namespace Sparse.aF
open Set Finset
variable {H Y X : Type*} [Group H] [MulAction H Y] [TopologicalSpace X] [MulAction H X]
structure cW (K : Geometry.SimplicialComplex ℝ (Y →₀ ℝ)) where
 T : Cuts.cQ X K
 P : Cuts.d7 T
 equivariant : Equivariant (H := H) T
 je : jS (H := H) P
structure bF (K : Geometry.SimplicialComplex ℝ (Y →₀ ℝ))
   (ρ : (Y →₀ ℝ) → (Y →₀ ℝ) → ℝ) (R : ℝ) (n : ℕ) where
 pair : ℕ → cW (H := H) (X := X) K
 top : ∀ x, ((pair n).T.val x).complex = K
 qG : ∀ x, (pair n).P.val x = K.space
 finer : ∀ i, i < n → ∀ x,
   Cuts.k9 (((pair i).T.val x).complex) (((pair (i+1)).T.val x).complex)
 nested : ∀ i, i < n → ∀ x, (pair i).P.val x ⊆ (pair (i+1)).P.val x
 drop : ∀ i, i < n → ∀ x,
   Cuts.kQ (((pair (i+1)).T.val x).complex) (((pair i).T.val x).complex)
     ((pair (i+1)).P.val x) ((pair i).P.val x)
 diameter : ∀ i, i < n → ∀ x,
   Cuts.mL ρ ((pair (i+1)).P.val x \ (pair i).P.val x) (2*R)
def bF.point {K : Geometry.SimplicialComplex ℝ (Y →₀ ℝ)}
   {ρ : (Y →₀ ℝ) → (Y →₀ ℝ) → ℝ} {R : ℝ} {n : ℕ}
   (Q : bF (H := H) (X := X) K ρ R n) (x : X) :
   Cuts.eD K n where
 T := fun i => ((Q.pair i).T.val x).complex
 Z := fun i => (Q.pair i).P.val x
 top := Q.top x
 qG := Q.qG x
 marked := fun i _ => (Q.pair i).P.marked x
 finer := fun i hi => Q.finer i hi x
 nested := fun i hi => Q.nested i hi x
 drop := fun i hi => Q.drop i hi x
end Sparse.aF
namespace Sparse.aR
open Set Finset
open scoped aE.Sparse Classical
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X]
variable (K : PreAbstractSimplicialComplex Y)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
include hact in
lemma PW (h : H) (s : Finset (Y →₀ ℝ))
   (hs : s ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces) :
   s.map (aF.push h).toEmbedding ∈
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces := by
 obtain ⟨t,ht,rfl⟩ := hs
 refine ⟨t.map (MulAction.toPerm h).toEmbedding,hact h t ht,?_⟩
 simp only [Finset.map_eq_image,Finset.image_image]
 congr 1
 funext y
 exact (Finsupp.domLCongr_single (R := ℝ) (MulAction.toPerm h) y (1 : ℝ)).symm
def Sj
   (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces) :
   aF.cW (H := H) (X := X)
   (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) where
 T := {
   val := fun _ => Cuts.Subdivision.original _
   j6 := fun _ _ => IsLocallyConstant.of_constant _ (fun _ _ => rfl) }
 P := {
   val := fun _ => (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space
   marked := fun _ => Cuts.O9 _
   j6 := fun _ _ => IsLocallyConstant.of_constant _ (fun _ _ => rfl) }
 equivariant := fun h _ s hs => PW K hact h s hs
 je := fun h _ v hv => Jm K hact h v hv
variable [IsCancelSMul H Y] [Countable H] [Countable Y] [CompactSpace X]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable [mY : MetricSpace Y] (hm : mY = bT Γ hΓ)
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
def kW (n : ℕ) : Set (Fin n → ℝ) :=
 {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}
def rO (n : ℕ) : Set (Fin n → ℝ) := {x | ∑ i, |x i| ≤ 1}
def Ec {n : ℕ} (ε : Fin n → Bool) (x : Fin n → ℝ) : Fin n → ℝ :=
 fun i => if ε i then x i else -x i
def oQ {n : ℕ} (ε : Fin n → Bool) : Set (Fin n → ℝ) :=
 Ec ε ⁻¹' kW n
lemma jU (n : ℕ) :
   MeasurableSet (kW n) := by
 change MeasurableSet ({x : Fin n → ℝ | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i ≤ 1})
 apply MeasurableSet.inter
 · simp only [ofPred_forall]
   exact MeasurableSet.iInter fun i =>
     (show MeasurableSet {x : Fin n → ℝ | 0 ≤ x i} from
       measurableSet_le measurable_const (measurable_pi_apply i))
 · exact measurableSet_le (by fun_prop) measurable_const
lemma pQ {n : ℕ} (ε : Fin n → Bool) :
   MeasurePreserving (Ec ε) := by
 unfold Ec
 apply volume_preserving_pi (f := fun i t => if ε i then t else -t)
 intro i
 cases h : ε i
 · simpa only [h, Bool.false_eq_true, ↓reduceIte] using
     (Measure.measurePreserving_neg (volume : Measure ℝ))
 · simp only [↓reduceIte]
   exact MeasurePreserving.id (volume : Measure ℝ)
lemma Je {n : ℕ} (ε : Fin n → Bool) :
   MeasurableSet (oQ ε) :=
 (pQ ε).measurable (jU n)
lemma S6 {n : ℕ} (ε : Fin n → Bool) :
   volume (oQ ε) = volume (kW n) :=
 (pQ ε).measure_preimage
   (jU n).nullMeasurableSet
lemma uq {n : ℕ} (ε : Fin n → Bool) (x : Fin n → ℝ) :
   x ∈ oQ ε ↔
     (∀ i, if ε i then 0 ≤ x i else x i ≤ 0) ∧ x ∈ rO n := by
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
lemma TK (n : ℕ) :
   (⋃ ε : Fin n → Bool, oQ ε) = rO n := by
 classical
 ext x
 simp only [mem_iUnion,uq]
 constructor
 · rintro ⟨ε,_,hx⟩
   exact hx
 · intro hx
   refine ⟨fun i => decide (0 ≤ x i),?_,hx⟩
   intro i
   by_cases hi : 0 ≤ x i
   · simp [hi]
   · simp [hi, (not_le.mp hi).le]
lemma Nk {n : ℕ} :
   Pairwise (fun ε η : Fin n → Bool =>
     AEDisjoint (volume : Measure (Fin n → ℝ)) (oQ ε) (oQ η)) := by
 intro ε η hne
 obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
 change volume (oQ ε ∩ oQ η) = 0
 apply measure_mono_null (t := {x | x i = 0})
 · intro x hx
   have hε := ((uq ε x).mp hx.1).1 i
   have hη := ((uq η x).mp hx.2).1 i
   cases he : ε i <;> cases hh : η i <;> simp_all <;> linarith
 · exact Measure.pi_hyperplane (fun _ : Fin n => (volume : Measure ℝ)) i 0
lemma O1 (n : ℕ) :
   volume (rO n) = ENNReal.ofReal ((2 : ℝ)^n / n.factorial) := by
 cases n with
 | zero =>
   have he : rO 0 = Set.univ := by ext x; simp [rO]
   rw [he, Measure.volume_pi_eq_dirac (fun i : Fin 0 => Fin.elim0 i)]
   simp
 | succ n =>
   have h := volume_sum_rpow_le (Fin (n+1)) (p := 1) (by norm_num) 1
   norm_num only [div_one, Real.rpow_one, Fintype.card_fin, ENNReal.ofReal_one,
     one_pow,one_mul] at h
   rw [Real.Gamma_two, mul_one, Real.Gamma_nat_eq_factorial] at h
   exact h
theorem EK (n : ℕ) :
   volume (kW n) = ENNReal.ofReal (1 / (n.factorial : ℝ)) := by
 have hsum := measure_iUnion₀ (Nk (n := n))
   (fun ε => (Je ε).nullMeasurableSet)
 rw [TK, O1] at hsum
 simp only [S6,tsum_fintype,Finset.sum_const,Finset.card_univ,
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
def f5 {n : ℕ} (v : Fin (n+1)) : Fin n → ℤ :=
 fun i => if i.succ=v then 1 else 0
lemma Dp (n : ℕ) : f5 (0 : Fin (n+1)) = 0 := by
 ext i
 simp [f5]
lemma Dt {n : ℕ} (v : Fin n) :
   f5 v.succ = Pi.single v 1 := by
 ext i
 simp [f5,Pi.single_apply,eq_comm]
noncomputable def iE {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
 f5 ((aY Γ hΓ j).val.out.1) i -
 f5 ((aY Γ hΓ j).val.out.2) i
lemma DB {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) {u v : Fin (n+1)} (huv : Γ.Adj u v) :
   f5 u - f5 v ∈
     Submodule.span ℤ (Set.range (iE Γ hΓ).col) := by
 classical
 let e : Γ.edgeSet := ⟨s(u,v),huv⟩
 let j := (aY Γ hΓ).symm e
 have hj : aY Γ hΓ j = e := (aY Γ hΓ).apply_symm_apply e
 have hc := Submodule.subset_span (R := ℤ) (Set.mem_range_self
   (f := (iE Γ hΓ).col) j)
 have he : s(e.val.out.1,e.val.out.2) = s(u,v) := e.val.out_eq
 rcases Sym2.eq_iff.mp he with h | h
 · have heq : f5 u - f5 v = (iE Γ hΓ).col j := by
     ext i
     simp [Matrix.col,iE,hj,h.1,h.2]
   rw [heq]
   exact hc
 · have heq : f5 u - f5 v = -(iE Γ hΓ).col j := by
     ext i
     simp [Matrix.col,iE,hj,h.1,h.2]
   rw [heq]
   exact Submodule.neg_mem _ hc
lemma Ka {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) {u v : Fin (n+1)} (p : Γ.Walk u v) :
   f5 u - f5 v ∈
     Submodule.span ℤ (Set.range (iE Γ hΓ).col) := by
 induction p with
 | nil => simp
 | @cons u v w huv p ih =>
   have h := Submodule.add_mem _ (DB Γ hΓ huv) ih
   convert h using 1
   abel
lemma S7 {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) : Submodule.span ℤ (Set.range (iE Γ hΓ).col) = ⊤ := by
 classical
 apply Submodule.eq_top_iff'.mpr
 intro x
 have hsingle (i : Fin n) : Pi.single i (1 : ℤ) ∈
     Submodule.span ℤ (Set.range (iE Γ hΓ).col) := by
   obtain ⟨p⟩ := hΓ.connected.preconnected i.succ 0
   simpa only [Dp,sub_zero,Dt] using
     Ka Γ hΓ p
 have hx : x = ∑ i, x i • Pi.single i (1 : ℤ) := by
   ext j
   simp [Finset.sum_apply,Pi.single_apply]
 rw [hx]
 exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ (x i) (hsingle i))
theorem Ln {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) : IsUnit (iE Γ hΓ).det := by
 classical
 apply (Matrix.isUnit_iff_isUnit_det _).mp
 apply Matrix.mulVec_surjective_iff_isUnit.mp
 apply (LinearMap.range_eq_top (f := (iE Γ hΓ).mulVecLin)).mp
 rw [Matrix.range_mulVecLin,S7]
theorem tJ {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) : |((iE Γ hΓ).map (Int.castRingHom ℝ)).det| = 1 := by
 classical
 change |((iE Γ hΓ).map (fun x => (x : ℝ))).det| = 1
 rw [← Int.cast_det]
 rcases Int.isUnit_iff.mp (Ln Γ hΓ) with h | h <;> simp [h]
open MeasureTheory Set
noncomputable def fq {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) : Matrix (Fin n) (Fin n) ℝ :=
 (iE Γ hΓ).map (Int.castRingHom ℝ)
lemma jP {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) : (fq Γ hΓ).det ≠ 0 := by
 intro h
 have hh := tJ Γ hΓ
 change |(fq Γ hΓ).det| = 1 at hh
 rw [h,abs_zero] at hh
 exact zero_ne_one hh
theorem Gh {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) : MeasurePreserving (Matrix.toLin' (fq Γ hΓ)) := by
 refine ⟨(Matrix.toLin' (fq Γ hΓ)).continuous_of_finiteDimensional.measurable,?_⟩
 rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (jP Γ hΓ)]
 have hh := tJ Γ hΓ
 change |(fq Γ hΓ).det| = 1 at hh
 rw [abs_inv,hh,inv_one,ENNReal.ofReal_one,one_smul]
noncomputable def nW {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) (ℓ : Fin (n+1) → ℝ) : EuclideanSpace ℝ (Fin n) :=
 WithLp.toLp 2 (fun j =>
   (ℓ ((aY Γ hΓ j).val.out.1) - ℓ ((aY Γ hΓ j).val.out.2)) /
     Real.sqrt n)
lemma KY {n : ℕ} (hn : 0 < n)
   (Γ : SimpleGraph (Fin (n+1))) (hΓ : Γ.IsTree) (ℓ : Fin (n+1) → ℝ)
   (hℓ : ∀ u v, Γ.Adj u v → |ℓ u - ℓ v| ≤ 1) :
   ‖ nW Γ hΓ ℓ‖ ≤ 1 := by
 have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
 apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
 rw [EuclideanSpace.real_norm_sq_eq]
 calc
   ∑ i, ((nW Γ hΓ ℓ).ofLp i)^2 ≤ ∑ _i : Fin n, (1 : ℝ) / n := by
     apply Finset.sum_le_sum
     intro j _
     dsimp [nW]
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
lemma KI {n : ℕ} (ℓ : Fin (n+1) → ℝ) (v : Fin (n+1)) :
   (∑ i, (ℓ i.succ - ℓ 0) * (f5 v i : ℝ)) = ℓ v - ℓ 0 := by
 induction v using Fin.cases with
 | zero => simp [Dp]
 | succ v => simp [Dt,Pi.single_apply]
lemma Rm {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) (ℓ : Fin (n+1) → ℝ) (x : Fin n → ℝ) :
   (∑ i, (ℓ i.succ - ℓ 0) * ((Matrix.toLin' (fq Γ hΓ)) x) i) /
     Real.sqrt n =
   ∑ j, (nW Γ hΓ ℓ).ofLp j * x j := by
 simp only [Matrix.toLin'_apply,Matrix.mulVec, dotProduct, Finset.mul_sum]
 rw [Finset.sum_comm]
 simp only [fq,Matrix.map_apply,iE,map_sub]
 have hcol (j : Fin n) :
     (∑ i, (ℓ i.succ - ℓ 0) *
       (((f5 ((aY Γ hΓ j).val.out.1) i : ℝ) -
         (f5 ((aY Γ hΓ j).val.out.2) i : ℝ)) * x j)) =
     (ℓ ((aY Γ hΓ j).val.out.1) -
       ℓ ((aY Γ hΓ j).val.out.2)) * x j := by
   simp only [← mul_assoc,← Finset.sum_mul,mul_sub,Finset.sum_sub_distrib,
     KI]
   ring
 change (∑ j, ∑ i, (ℓ i.succ - ℓ 0) *
   (((f5 ((aY Γ hΓ j).val.out.1) i : ℝ) -
     (f5 ((aY Γ hΓ j).val.out.2) i : ℝ)) * x j)) /
       Real.sqrt n = _
 simp_rw [hcol]
 rw [Finset.sum_div]
 apply Finset.sum_congr rfl
 intro j _
 dsimp [nW]
 ring
noncomputable def zH {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) : Set (Fin n → ℝ) :=
 (Matrix.toLin' (fq Γ hΓ)) ⁻¹' kW n
lemma Me {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : Γ.IsTree) : volume (zH Γ hΓ) =
     ENNReal.ofReal (1 / (n.factorial : ℝ)) := by
 rw [zH, (Gh Γ hΓ).measure_preimage
   (jU n).nullMeasurableSet,
   EK]
end
open MeasureTheory Set Finset
open scoped ENNReal
noncomputable section
def jN {n : ℕ} (x : Fin n → ℝ) : Fin (n+1) → ℝ :=
 Fin.cases (1-∑ i, x i) x
@[simp] lemma N5 {n : ℕ} (x : Fin n → ℝ) :
   jN x 0 = 1-∑ i, x i := rfl
@[simp] lemma O7 {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
   jN x i.succ = x i := rfl
lemma oO {n : ℕ} (x : Fin n → ℝ) :
   ∑ i, jN x i = 1 := by
 rw [Fin.sum_univ_succ]
 simp
lemma Gm (n : ℕ) :
   Function.Injective (@jN n) := by
 intro x y h
 funext i
 exact congrFun h i.succ
lemma NV (n : ℕ) :
   Set.range (@jN n) = {p | ∑ i, p i = 1} := by
 ext p
 constructor
 · rintro ⟨x,rfl⟩
   exact oO x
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
lemma F6 (n : ℕ) : Continuous (@jN n) := by
 apply continuous_pi
 intro i
 induction i using Fin.cases with
 | zero => exact continuous_const.sub (continuous_finsetSum _ fun _ _ => continuous_apply _)
 | succ i => exact continuous_apply i
def e8 {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (x : EuclideanSpace ℝ (Fin n)) : Fin (n+1) → ℝ :=
 jN (Matrix.toLin' (fq T hT) x.ofLp)
lemma Dk {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree) :
   Function.Injective (e8 T hT) := by
 intro x y h
 apply WithLp.ofLp_injective
 have he := Gm n h
 apply Matrix.mulVec_injective_iff_isUnit.mpr _ he
 exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (jP T hT))
lemma MJ {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree) :
   Set.range (e8 T hT) = {p | ∑ i, p i = 1} := by
 have hsurj : Function.Surjective (fun x : EuclideanSpace ℝ (Fin n) =>
     Matrix.toLin' (fq T hT) x.ofLp) := by
   apply Function.Surjective.comp _ (WithLp.ofLp_surjective 2)
   exact Matrix.mulVec_surjective_iff_isUnit.mpr
     ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (jP T hT)))
 rw [← NV n]
 exact hsurj.range_comp _
lemma tw {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree) :
   Continuous (e8 T hT) :=
 (F6 n).comp
   ((Matrix.toLin' (fq T hT)).continuous_of_finiteDimensional.comp (PiLp.continuous_ofLp _ _))
def jB {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (j : ℕ) (Q : Set (Fin (n+1) → ℝ)) : ℝ≥0∞ :=
 μHE[j] ((e8 T hT) ⁻¹' Q)
lemma QI {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (j : ℕ) {Q W : Set (Fin (n+1) → ℝ)} (h : Q ⊆ W) :
   jB T hT j Q ≤ jB T hT j W := measure_mono (Set.preimage_mono h)
def e9 (n : ℕ) : Set (Fin (n+1) → ℝ) :=
 {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}
lemma DQ {n : ℕ} (x : Fin n → ℝ) :
   jN x ∈ e9 n ↔ x ∈ kW n := by
 simp only [e9,Set.mem_ofPred_eq,oO,and_true]
 constructor
 · intro h
   exact ⟨fun i => h i.succ,by have hh := h 0; dsimp at hh; linarith⟩
 · rintro ⟨hx,hs⟩ i
   induction i using Fin.cases with
   | zero => change 0 ≤ 1-∑ i,x i; linarith
   | succ i => exact hx i
lemma Qo {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree) :
   jB T hT n (e9 n) = ENNReal.ofReal (1/(n.factorial : ℝ)) := by
 have he : (e8 T hT) ⁻¹' e9 n =
     WithLp.ofLp ⁻¹' zH T hT := by
   ext x
   exact DQ _
 rw [jB,he,EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
 rw [(PiLp.volume_preserving_ofLp (Fin n)).measure_preimage]
 · exact Me T hT
 · exact ((jU n).preimage
     (Matrix.toLin' (fq T hT)).continuous_of_finiteDimensional.measurable).nullMeasurableSet
lemma Mc {E : Type*} [MetricSpace E] [MeasurableSpace E]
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
lemma WH {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (Q : Set (Fin (n+1) → ℝ)) (hQ : Q ⊆ {p | ∑ i, p i=1}) :
   jB T hT 0 Q = Measure.count Q := by
 rw [jB,Measure.euclideanHausdorffMeasure_zero,Mc]
 rw [← Measure.count_injective_image (Dk T hT)]
 rw [Set.image_preimage_eq_inter_range,MJ,Set.inter_eq_self_of_subset_left hQ]
def SpanningTree {n : ℕ} (Γ : SimpleGraph (Fin (n+1))) :=
 {T : SimpleGraph (Fin (n+1)) // T ≤ Γ ∧ T.IsTree}
instance {n : ℕ} (Γ : SimpleGraph (Fin (n+1))) : Fintype (SpanningTree Γ) := by
 classical
 unfold SpanningTree
 infer_instance
lemma rS {n : ℕ} {Γ : SimpleGraph (Fin (n+1))} (hΓ : Γ.Connected) :
   Nonempty (SpanningTree Γ) := by
 obtain ⟨T,hT,hTree⟩ := hΓ.exists_isTree_le
 exact ⟨⟨T,hT,hTree⟩⟩
def eo {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (j : ℕ) (Q : Set (Fin (n+1) → ℝ)) : ℝ≥0∞ :=
 (∑ T : SpanningTree Γ, jB T.val T.property.2 j Q) / Fintype.card (SpanningTree Γ)
lemma Vq {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (j : ℕ) {Q W : Set (Fin (n+1) → ℝ)} (h : Q ⊆ W) :
   eo Γ j Q ≤ eo Γ j W := by
 apply ENNReal.div_le_div_right
 exact Finset.sum_le_sum fun T _ => QI T.val T.property.2 j h
lemma Ml {n : ℕ} (Γ : SimpleGraph (Fin (n+1))) (hΓ : Γ.Connected) :
   eo Γ n (e9 n) = ENNReal.ofReal (1/(n.factorial : ℝ)) := by
 let := rS hΓ
 simp only [eo,Qo,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
 rw [mul_comm]; exact ENNReal.mul_div_cancel_right (by exact_mod_cast Fintype.card_ne_zero) (by finiteness)
lemma U8 {n : ℕ} (Γ : SimpleGraph (Fin (n+1))) (hΓ : Γ.Connected)
   (Q : Set (Fin (n+1) → ℝ)) (hQ : Q ⊆ {p | ∑ i, p i=1}) :
   eo Γ 0 Q = Measure.count Q := by
 let := rS hΓ
 simp only [eo,WH _ _ Q hQ,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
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
def Bw {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree) :
   (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
 LinearEquiv.ofBijective (Matrix.toLin' (fq T hT))
   ⟨Matrix.mulVec_injective_iff_isUnit.mpr
     ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (jP T hT))),
    Matrix.mulVec_surjective_iff_isUnit.mpr
     ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (jP T hT)))⟩
def Ny (n : ℕ) : (Fin (n+1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
 toFun p := fun i => p i.succ
 map_add' _ _ := rfl
 map_smul' _ _ := rfl
def gQ {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree) :
   (Fin (n+1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
 (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
   ((Bw T hT).symm.toLinearMap.comp (Ny n))
@[simp] lemma lV {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (x : EuclideanSpace ℝ (Fin n)) : gQ T hT (e8 T hT x) = x := by
 change (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
   ((Bw T hT).symm ((Bw T hT) x.ofLp)) = x
 simp
lemma oK {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (p : Fin (n+1) → ℝ) (hp : ∑ i,p i=1) : e8 T hT (gQ T hT p) = p := by
 obtain ⟨x,rfl⟩ := (show p ∈ Set.range (e8 T hT) by rw [MJ]; exact hp)
 rw [lV]
lemma r9 {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (Q : Set (Fin (n+1) → ℝ)) (hQ : Q ⊆ {p | ∑ i,p i=1}) :
   e8 T hT ⁻¹' Q = gQ T hT '' Q := by
 ext x
 constructor
 · intro hx
   exact ⟨e8 T hT x,hx,lV T hT x⟩
 · rintro ⟨p,hp,rfl⟩
   simpa only [Set.mem_preimage,oK T hT p (hQ hp)] using hp
lemma Ww (n : ℕ) : Convex ℝ {p : Fin (n+1) → ℝ | ∑ i,p i=1} := by
 intro x hx y hy a b _ _ hab
 change ∑ i,(a • x + b • y) i = 1
 simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
 change ∑ i,x i=1 at hx
 change ∑ i,y i=1 at hy
 rw [hx,hy]
 simpa using hab
lemma oG {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (s : Finset (Fin (n+1) → ℝ)) (hs : ∀ p ∈ s, ∑ i,p i=1) :
   e8 T hT ⁻¹' convexHull ℝ (s : Set (Fin (n+1) → ℝ)) =
     convexHull ℝ (gQ T hT '' (s : Set (Fin (n+1) → ℝ))) := by
 rw [r9 T hT _ (convexHull_min (by exact hs) (Ww n))]
 exact (gQ T hT).toAffineMap.image_convexHull _
end
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma zQ {Q : Set E} {d : ℕ}
   (h : dimH Q < (d : ℝ≥0∞)) : μHE[d] Q = 0 := by
 have hh : μH[(d : ℝ)] Q = 0 := by
   apply hausdorffMeasure_of_dimH_lt (d := (d : NNReal))
   simpa using h
 rw [Measure.euclideanHausdorffMeasure_def,Measure.smul_apply,hh,smul_zero]
lemma DU (s : Finset E) {d : ℕ} (hsd : s.card ≤ d+1) :
   μHE[d] (convexHull ℝ (s : Set E)) < ∞ := by
 classical
 by_cases hs : s.Nonempty
 · let Q := convexHull ℝ (s : Set E)
   let W := vectorSpan ℝ Q
   have hspan : W = vectorSpan ℝ (s : Set E) := by
     dsimp [W,Q]
     rw [← direction_affineSpan,affineSpan_convexHull,direction_affineSpan]
   have hdim : Module.finrank ℝ W ≤ d := by
     rw [hspan]
     have hc : Fintype.card s = (s.card-1)+1 := by
       rw [Fintype.card_coe]
       have := Finset.card_pos.mpr hs
       omega
     have hr := finrank_vectorSpan_range_le ℝ ((↑) : s → E) hc
     rw [Subtype.range_coe_subtype] at hr
     exact hr.trans (by omega)
   have hQcv : Convex ℝ Q := convex_convexHull ℝ _
   have hQne : Q.Nonempty := convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr hs)
   rcases lt_or_eq_of_le hdim with hlt|heq
   · rw [zQ (by
       rw [Real.Convex.dimH_eq_finrank_vectorSpan hQcv hQne]
       exact_mod_cast hlt)]
     exact ENNReal.zero_lt_top
   · obtain ⟨c,hc⟩ := hQne
     let f : W → E := fun w => (w : E)+c
     have hf : Isometry f := by
       apply Isometry.of_dist_eq
       intro u v
       simp only [f,dist_add_right,Subtype.dist_eq]
     have hQr : Q ⊆ Set.range f := by
       intro p hp
       refine ⟨⟨p-c,vsub_mem_vectorSpan ℝ hp hc⟩,?_⟩
       dsimp [f]
       abel
     have hcompact : IsCompact (f ⁻¹' Q) :=
       hf.isClosedEmbedding.isCompact_preimage (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
     have hh := hf.euclideanHausdorffMeasure_preimage (d := d) Q
     rw [Set.inter_eq_self_of_subset_left hQr] at hh
     rw [← hh,← heq,InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
     exact hcompact.measure_lt_top
 · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
   simp [he]
lemma LW {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (s : Finset (Fin (n+1) → ℝ)) (hs : ∀ p ∈ s, ∑ i,p i=1)
   {j : ℕ} (hc : s.card ≤ j+1) :
   jB T hT j (convexHull ℝ (s : Set (Fin (n+1) → ℝ))) < ∞ := by
 classical
 unfold jB
 rw [oG T hT s hs]
 rw [← Finset.coe_image]
 exact DU _ ((Finset.card_image_le).trans hc)
lemma RZ {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   {I : Type*} (s : Finset I) (Q : I → Set (Fin (n+1) → ℝ)) (j : ℕ) :
   jB T hT j (⋃ i ∈ s, Q i) ≤ ∑ i ∈ s, jB T hT j (Q i) := by
 simp only [jB,Set.preimage_iUnion]
 exact measure_biUnion_finset_le s _
lemma GO {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (F : Finset (Finset (Fin (n+1) → ℝ))) {j : ℕ}
   (hs : ∀ s ∈ F, ∀ p ∈ s, ∑ i,p i=1) (hc : ∀ s ∈ F, s.card ≤ j+1)
   {Q : Set (Fin (n+1) → ℝ)}
   (hQ : Q ⊆ ⋃ s ∈ F, convexHull ℝ (s : Set (Fin (n+1) → ℝ))) :
   jB T hT j Q < ∞ := by
 exact lt_of_le_of_lt ((QI T hT j hQ).trans (RZ T hT F _ j))
   (ENNReal.sum_lt_top.mpr fun s h => LW T hT s (hs s h) (hc s h))
lemma CH {n : ℕ} (Γ : SimpleGraph (Fin (n+1))) (hΓ : Γ.Connected)
   (F : Finset (Finset (Fin (n+1) → ℝ))) {j : ℕ}
   (hs : ∀ s ∈ F, ∀ p ∈ s, ∑ i,p i=1) (hc : ∀ s ∈ F, s.card ≤ j+1)
   {Q : Set (Fin (n+1) → ℝ)}
   (hQ : Q ⊆ ⋃ s ∈ F, convexHull ℝ (s : Set (Fin (n+1) → ℝ))) :
   eo Γ j Q < ∞ := by
 classical
 let := rS hΓ
 unfold eo
 apply ENNReal.div_lt_top
 · exact ne_of_lt (ENNReal.sum_lt_top.mpr fun T _ => GO T.val T.property.2 F hs hc hQ)
 · exact_mod_cast Fintype.card_ne_zero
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
variable {T : cQ X K} (P : d7 T)
lemma d7.yF (s : Finset V) (hs : s ∈ K.faces) (x : X) :
   (bC (gP (T.val x).complex (P.val x))
     (convexHull ℝ (s : Set V))).space = P.val x ∩ convexHull ℝ (s : Set V) := by
 rw [g7, (P.marked x).Iq]
 intro t ht
 exact (T.val x).respects s hs t ht.1
lemma d7.kT (s : Finset V) (hs : s ∈ K.faces)
   (W : Set V) (hW : W ⊆ convexHull ℝ (s : Set V)) :
   IsLocallyConstant (fun x => P.val x ∩ W) := by
 apply (IsLocallyConstant.iff_eventually_eq _).mpr
 intro x
 filter_upwards [(P.j6 s hs).eventually_eq x] with y hy
 have he : P.val y ∩ convexHull ℝ (s : Set V) = P.val x ∩ convexHull ℝ (s : Set V) := by
   rw [← P.yF s hs y, ← P.yF s hs x]
   congr 1
   exact Geometry.SimplicialComplex.ext hy
 have he' := congrArg (fun Q : Set V => Q ∩ W) he
 simpa only [Set.inter_assoc,Set.inter_eq_self_of_subset_right hW] using he'
def d7.SD {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (η : V →ₗ[ℝ] (Fin (n+1) → ℝ)) (W : Set V) (j : ℕ) (x : X) : ℝ≥0∞ :=
 eo Γ j (η '' (P.val x ∩ W))
lemma d7.u7 {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (η : V →ₗ[ℝ] (Fin (n+1) → ℝ)) (s : Finset V) (hs : s ∈ K.faces)
   (W : Set V) (hW : W ⊆ convexHull ℝ (s : Set V)) (j : ℕ) :
   IsLocallyConstant (P.SD Γ η W j) :=
 (P.kT s hs W hW).comp (fun Q => eo Γ j (η '' Q))
lemma d7.Vk {n : ℕ} (Γ : SimpleGraph (Fin (n+1))) (hΓ : Γ.Connected)
   (η : V →ₗ[ℝ] (Fin (n+1) → ℝ)) (s : Finset V) (hs : s ∈ K.faces)
   (hη : ∀ p ∈ convexHull ℝ (s : Set V), ∑ i, η p i=1)
   (W : Set V) (hW : W ⊆ convexHull ℝ (s : Set V)) (j : ℕ) (x : X)
   (hd : ∀ t ∈ (T.val x).complex.faces,
     convexHull ℝ (t : Set V) ⊆ P.val x → t.card ≤ j+1) :
   P.SD Γ η W j x < ∞ := by
 classical
 let L := bC (gP (T.val x).complex (P.val x))
   (convexHull ℝ (s : Set V))
 have hf : L.faces.Finite := ((T.val x).finite s hs).subset (fun _ h => ⟨h.1.1,h.2⟩)
 let F := hf.toFinset
 let A := F.image (fun t => t.image η)
 have hA : ∀ t ∈ A, ∀ p ∈ t, ∑ i,p i=1 := by
   rintro t ht p hp
   obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
   obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
   have hl : u ∈ L.faces := hf.mem_toFinset.mp hu
   exact hη v (hl.2 hv)
 have hcard : ∀ t ∈ A, t.card ≤ j+1 := by
   rintro t ht
   obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
   have hl : u ∈ L.faces := hf.mem_toFinset.mp hu
   exact (Finset.card_image_le).trans (hd u hl.1.1 hl.1.2)
 apply CH Γ hΓ A hA hcard
 rintro _ ⟨p,hp,rfl⟩
 have hpL : p ∈ L.space := by
   change p ∈ (bC (gP (T.val x).complex (P.val x))
     (convexHull ℝ (s : Set V))).space
   rw [P.yF s hs x]
   exact ⟨hp.1,hW hp.2⟩
 obtain ⟨u,hu,hpu⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hpL
 apply Set.mem_iUnion₂.mpr
 refine ⟨u.image η,Finset.mem_image.mpr ⟨u,hf.mem_toFinset.mpr hu,rfl⟩,?_⟩
 rw [Finset.coe_image]
 change η.toAffineMap p ∈ convexHull ℝ (η.toAffineMap '' (u : Set V))
 rw [← η.toAffineMap.image_convexHull]
 exact ⟨p,hpu,rfl⟩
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
def bR {n : ℕ} (s : Finset Y) (hs : s.card=n+1) : Fin (n+1) ≃ s :=
 (Finset.equivFinOfCardEq hs).symm
def aO (s : Finset Y) : Finset (Y →₀ ℝ) :=
 s.image (fun y => Finsupp.single y (1 : ℝ))
def bZ {n : ℕ} (s : Finset Y) (hs : s.card=n+1) :
   (Y →₀ ℝ) →ₗ[ℝ] (Fin (n+1) → ℝ) :=
 LinearMap.pi (fun i => Finsupp.lapply (bR s hs i).val)
lemma lB {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
   {p : Y →₀ ℝ} (hp : p ∈ convexHull ℝ (aO s : Set (Y →₀ ℝ))) :
   ∑ i, bZ s hs p i = 1 := by
 have hprob : p ∈ c9 s := by
   simpa only [aO,Finset.coe_image,cO] using hp
 calc
   (∑ i, bZ s hs p i) = ∑ y : s,p y :=
     (bR s hs).sum_comp (fun y : s => p y)
   _ = ∑ y ∈ s,p y := Finset.sum_attach s (fun y => p y)
   _ = 1 := (s6 s p hprob.2.2).trans hprob.2.1
def iO {n : ℕ} (Γ : SimpleGraph Y) (s : Finset Y) (hs : s.card=n+1) :
   SimpleGraph (Fin (n+1)) := Γ.comap (fun i => (bR s hs i).val)
omit [DecidableEq Y] in
lemma qU {n : ℕ} (Γ : SimpleGraph Y) (s : Finset Y) (hs : s.card=n+1)
   (hΓ : (Γ.induce (s : Set Y)).Connected) : (iO Γ s hs).Connected := by
 let e : iO Γ s hs ≃g Γ.induce (s : Set Y) := {
   toEquiv := bR s hs
   map_rel_iff' := by intro a b; rfl }
 exact e.connected_iff.mpr hΓ
def aP (K : PreAbstractSimplicialComplex Y) (n : ℕ) :=
 {s : Finset Y // s ∈ K.faces ∧ s.card=n+1}
instance (K : PreAbstractSimplicialComplex Y) (n : ℕ) : DecidableEq (aP K n) :=
 inferInstanceAs (DecidableEq {s : Finset Y // s ∈ K.faces ∧ s.card=n+1})
def cE (s : Finset Y) : Set (Y →₀ ℝ) :=
 intrinsicInterior ℝ (convexHull ℝ (aO s : Set (Y →₀ ℝ)))
def mC {K : PreAbstractSimplicialComplex Y} {n : ℕ}
   (Γ : SimpleGraph Y)
   (Q : aF.cW (H := H) (X := X) (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (j : ℕ) : X → ℝ≥0∞ :=
 Q.P.SD (iO Γ σ.val σ.property.2) (bZ σ.val σ.property.2)
   (cE σ.val) j
omit [IsCancelSMul H Y] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma j7 {K : PreAbstractSimplicialComplex Y} {n : ℕ}
   (Γ : SimpleGraph Y)
   (Q : aF.cW (H := H) (X := X) (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (j : ℕ) : IsLocallyConstant (mC Γ Q σ j) :=
 Q.P.u7 _ _ (aO σ.val) ⟨σ.val,σ.property.1,rfl⟩
   _ intrinsicInterior_subset j
omit [IsCancelSMul H Y] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma Dx {K : PreAbstractSimplicialComplex Y} {n : ℕ}
   (Γ : SimpleGraph Y)
   (Q : aF.cW (H := H) (X := X) (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (hΓ : (Γ.induce (σ.val : Set Y)).Connected) (j : ℕ) (x : X)
   (hd : ∀ t ∈ (Q.T.val x).complex.faces,
     convexHull ℝ (t : Set (Y →₀ ℝ)) ⊆ Q.P.val x → t.card ≤ j+1) :
   mC Γ Q σ j x < ∞ :=
 Q.P.Vk _ (qU Γ σ.val σ.property.2 hΓ) _
   (aO σ.val) ⟨σ.val,σ.property.1,rfl⟩
   (fun _ hp => lB σ.val σ.property.2 hp)
   _ intrinsicInterior_subset j x hd
lemma Et {K : PreAbstractSimplicialComplex Y} {n : ℕ}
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
def ju {K : PreAbstractSimplicialComplex Y} {n : ℕ}
   (Γ : SimpleGraph Y) (μ : Measure X) (reps : Finset (aP K n))
   (Q : aF.cW (H := H) (X := X) (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (j : ℕ) : ℝ≥0∞ :=
 ∑ σ ∈ reps, (Nat.card (MulAction.stabilizer H σ.val) : ℝ≥0∞)⁻¹ *
   ∫⁻ x, mC Γ Q σ j x ∂μ
omit [BorelSpace X] in
lemma z4 {K : PreAbstractSimplicialComplex Y} {n : ℕ}
   (Γ : SimpleGraph Y) (μ : Measure X) [IsFiniteMeasure μ] (reps : Finset (aP K n))
   (hΓ : ∀ σ ∈ reps, (Γ.induce (σ.val : Set Y)).Connected)
   (Q : aF.cW (H := H) (X := X) (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (j : ℕ) (hd : ∀ x t, t ∈ (Q.T.val x).complex.faces →
     convexHull ℝ (t : Set (Y →₀ ℝ)) ⊆ Q.P.val x → t.card ≤ j+1) :
   ju Γ μ reps Q j < ∞ := by
 apply ENNReal.sum_lt_top.mpr
 intro σ hσ
 apply ENNReal.mul_lt_top
 · let := Et (H := H) σ
   apply ENNReal.inv_lt_top.mpr
   exact_mod_cast (Nat.card_pos : 0 < Nat.card (MulAction.stabilizer H σ.val))
 · exact IsLocallyConstant.lintegral_lt_top (j7 Γ Q σ j)
     (fun x => Dx Γ Q σ (hΓ σ hσ) j x (hd x)) μ
omit [BorelSpace X] in
lemma zS {K : PreAbstractSimplicialComplex Y} {n : ℕ}
   (Γ : SimpleGraph Y) (μ : Measure X) [IsFiniteMeasure μ] (reps : Finset (aP K n))
   (hΓ : ∀ σ ∈ reps, (Γ.induce (σ.val : Set Y)).Connected)
   {ρ : (Y →₀ ℝ) → (Y →₀ ℝ) → ℝ} {R : ℝ}
   (Q : aF.bF (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) ρ R n)
   (hK : ∀ s ∈ K.faces,s.card ≤ n+1) {j : ℕ} (hj : j ≤ n) :
   ju Γ μ reps (Q.pair j) j < ∞ := by
 apply z4 Γ μ reps hΓ
 intro x t ht htp
 apply (Q.point x).jG _ hj ht htp
 rintro _ ⟨s,hs,rfl⟩
 exact Finset.card_image_le.trans (hK s hs)
end
lemma Qd {A : Type*} [Nonempty A] (f : A → ℝ)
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
structure j9 (Q : cW (H := H) (X := X) K) where
 step : Cuts.j5 ρ R Q.T Q.P
 equivariant : Equivariant (H := H) step.next
 je : jS (H := H) step.zero
def j9.result {Q : cW (H := H) (X := X) K}
   (A : j9 ρ R Q) : cW (H := H) (X := X) K where
 T := A.step.next
 P := A.step.zero
 equivariant := A.equivariant
 je := A.je
def bF.nO {n : ℕ}
   (Q : bF (H := H) (X := X) K ρ R n)
   (cost : ℕ → cW (H := H) (X := X) K → ℝ) (ε : ℝ) : Prop :=
 ∀ i, i<n → ∀ A : j9 ρ R (Q.pair (i+1)),
   cost i (Q.pair i) ≤ cost i A.result + ε
omit [DecidableEq Y] in
theorem C5 {n : ℕ}
   (original : cW (H := H) (X := X) K)
   (htop : ∀ x, (original.T.val x).complex = K)
   (hspace : ∀ x, original.P.val x = K.space)
   (hex : ∀ Q : cW (H := H) (X := X) K, Nonempty (j9 ρ R Q))
   (cost : ℕ → cW (H := H) (X := X) K → ℝ)
   (hc : ∀ i Q, 0 ≤ cost i Q) {ε : ℝ} (hε : 0<ε) :
   ∃ Q : bF (H := H) (X := X) K ρ R n,
     Q.nO ρ R cost ε := by
 let Pair := cW (H := H) (X := X) K
 have hm (i : ℕ) (Q : Pair) : ∃ A : j9 ρ R Q,
     ∀ B : j9 ρ R Q, cost i A.result ≤ cost i B.result+ε := by
   let := hex Q
   exact Qd (fun A : j9 ρ R Q => cost i A.result)
     (fun A => hc i A.result) hε
 let step (i : ℕ) (Q : Pair) := (hm i Q).choose
 have hstep (i : ℕ) (Q : Pair) := (hm i Q).choose_spec
 let seq : ℕ → Pair := Nat.rec original (fun k Q => (step (n-(k+1)) Q).result)
 have hseq (k : ℕ) : seq (k+1) = (step (n-(k+1)) (seq k)).result := rfl
 let Q : bF (H := H) (X := X) K ρ R n := {
   pair := fun i => seq (n-i)
   top := by intro x; rw [Nat.sub_self]; exact htop x
   qG := by intro x; rw [Nat.sub_self]; exact hspace x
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
     exact (step _ _).step.qC x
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
variable [mY : MetricSpace Y] (hm : mY = bT Γ hΓ)
variable {n : ℕ} (hn : 0<n) (K : PreAbstractSimplicialComplex Y)
variable (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
variable (hi : ∀ h : H, Isometry (fun y : Y => h • y))
include hm hn hK hact hi in
theorem Db
   (F : Finset (Finset Y)) (hF : ∀ s ∈ F, s ∈ K.faces)
   (hrep : ∀ s ∈ K.faces, ∃ h : H, ∃ τ ∈ F, s = τ.map (MulAction.toPerm h).toEmbedding)
   (μ : Measure X) (reps : Finset (aP K n))
   {R ε : ℝ} (hR : 0<R) (hε : 0<ε) :
   ∃ Q : aF.bF (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
     (aW Γ hΓ K n) R n,
     Q.nO (aW Γ hΓ K n) R
       (fun j P => (ju Γ μ reps P j).toReal) ε := by
 apply aF.C5
   (aW Γ hΓ K n) R (Sj K hact)
   (fun _ => rfl) (fun _ => rfl)
 · intro Q
   obtain ⟨A,hA,hP⟩ := Oo Γ hΓ hm hn K hK hact hi F hF hrep
     Q.T Q.P Q.equivariant Q.je hR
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
lemma Ql
   (Q : bF (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) ρ R n)
   (hK : ∀ s ∈ K.faces, s.card ≤ n+1) {j : ℕ} (hj : j<n)
   (A : j9 ρ R (Q.pair (j+1))) (x : X)
   {t : Finset (Y →₀ ℝ)} (ht : t ∈ (A.result.T.val x).complex.faces)
   (htZ : convexHull ℝ (t : Set (Y →₀ ℝ)) ⊆ A.result.P.val x) : t.card ≤ j+1 := by
 obtain ⟨S,hS⟩ := A.step.finer x
 obtain ⟨F,hF,hFP,htF⟩ := S.rV ((Q.pair (j+1)).P.marked x)
   (hS.symm ▸ ht) (htZ.trans (A.step.subset x))
 have hdrop := A.step.qC x F hF hFP t ht (Set.subset_inter htF htZ)
 have hdim := (Q.point x).jG
   (fun _ hs => by
     obtain ⟨s,hs,rfl⟩ := hs
     exact Finset.card_image_le.trans (hK s hs)) (by omega : j+1 ≤ n) hF hFP
 omega
lemma Gw
   (Γ : SimpleGraph Y) (μ : Measure X) [IsFiniteMeasure μ] (reps : Finset (aP K n))
   (hΓ : ∀ σ ∈ reps, (Γ.induce (σ.val : Set Y)).Connected)
   (Q : bF (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) ρ R n)
   (hK : ∀ s ∈ K.faces, s.card ≤ n+1) {j : ℕ} (hj : j<n)
   (A : j9 ρ R (Q.pair (j+1))) :
   ju Γ μ reps A.result j < ∞ := by
 apply z4 Γ μ reps hΓ
 intro x t ht htp
 exact Ql Q hK hj A x ht htp
end Sparse.aF
namespace Sparse.Cuts
open Set Finset
section
variable {V X I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [TopologicalSpace X] {K : Geometry.SimplicialComplex ℝ V}
omit [TopologicalSpace X] in
lemma Subdivision.Gt (T : Subdivision K)
   (U P O : Set V) (hO : bU T.complex O)
   (hOP : O = P \ U)
   (hpatch : ∀ s ∈ K.faces, (convexHull ℝ (s : Set V) ∩ U).Nonempty →
     convexHull ℝ (s : Set V) ⊆ P) :
   bU T.complex (K.space \ U) := by
 intro p hp
 obtain ⟨s,hs,hps⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hp.1
 by_cases hmeet : (convexHull ℝ (s : Set V) ∩ U).Nonempty
 · have hpO : p ∈ O := hOP ▸ ⟨hpatch s hs hmeet hps,hp.2⟩
   obtain ⟨f,hf,hpf,hfO⟩ := hO p hpO
   refine ⟨f,hf,hpf,fun q hq => ⟨?_,?_⟩⟩
   · exact T.jC ▸ T.complex.convexHull_subset_space hf hq
   · have h := hfO hq
     rw [hOP] at h
     exact h.2
 · obtain ⟨f,hf,hpf,hfs⟩ := T.marked hs p hps
   exact ⟨f,hf,hpf,fun q hq => ⟨K.convexHull_subset_space hs (hfs hq),
     fun hqU => hmeet ⟨q,hfs hq,hqU⟩⟩⟩
omit [TopologicalSpace X] in
lemma CX (ρ : V → V → ℝ) (P Z : Set V)
   (f : I → V → ℝ) (B : I → Set X) (x : X) {t R : ℝ}
   (hP : P ⊆ K.space)
   (hold : mL ρ (P \ Z) (2*R))
   (hc : ∀ i, ContinuousOn (f i) K.space)
   (hrho : ∀ i, ∀ p ∈ K.space, ∀ q ∈ K.space, ρ p q ≤ f i p+f i q)
   (ht : t ≤ R) :
   mL ρ
     (P \ i6 P Z (fun i => {p | f i p<t})
       (fun i => {p | f i p=t}) B x) (2*R) := by
 intro C hC hCP p hp q hq
 have hpP : ∀ y ∈ C, y ∈ P := fun y hy => (hCP hy).1
 have havoid : ∀ i, x ∈ B i → ∀ y ∈ C, f i y ≠ t := by
   intro i hix y hy hyt
   exact (hCP hy).2 (Or.inr ⟨hpP y hy,Set.mem_iUnion.mpr ⟨i,by
     simpa only [hix,ite_true,Set.mem_ofPred_eq] using hyt⟩⟩)
 by_cases hmeet : ∃ i, x ∈ B i ∧ ∃ y ∈ C, f i y<t
 · obtain ⟨i,hix,y,hy,hyt⟩ := hmeet
   have hall : ∀ z ∈ C, f i z<t := by
     intro z hz
     by_contra hzt
     obtain ⟨w,hw,hew⟩ := hC.intermediate_value hy hz
       ((hc i).mono (fun w hw => hP (hpP w hw))) ⟨hyt.le,le_of_not_gt hzt⟩
     exact havoid i hix w hw hew
   have h := hrho i p (hP (hpP p hp)) q (hP (hpP q hq))
   have hpt := hall p hp
   have hqt := hall q hq
   linarith
 · apply hold C hC _ p hp q hq
   intro y hy
   refine ⟨hpP y hy,?_⟩
   intro hyZ
   apply (hCP hy).2
   apply Or.inl
   refine ⟨hyZ,?_⟩
   intro hi
   obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hi
   by_cases hix : x ∈ B i
   · simp only [hix,ite_true] at hi
     exact hmeet ⟨i,hix,y,hy,hi⟩
   · simp only [hix,ite_false,Set.mem_empty_iff_false] at hi
end
variable {V X I J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [TopologicalSpace X] {K : Geometry.SimplicialComplex ℝ V}
omit [TopologicalSpace X] in
lemma kQ.Xc {T S : Geometry.SimplicialComplex ℝ V}
   {P Z W : Set V} (hdrop : kQ T S P Z)
   (hZ : bU S Z) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
   (hlevel : ∀ j, bU S (S.space ∩ {p | a j p=b j}))
   (hgen : ∀ F ∈ T.faces, ∀ j, ∃ v ∈ F, a j v ≠ b j)
   (hW : W ⊆ Z ∪ ⋃ j, S.space ∩ {p | a j p=b j}) :
   kQ T S P W := by
 let A : Option J → Set V := fun o => match o with
   | none => Z
   | some j => S.space ∩ {p | a j p=b j}
 have hA (j : Option J) : bU S (A j) := by
   cases j with
   | none => exact hZ
   | some j => exact hlevel j
 intro F hF hFP E hE hEW
 have hEA : convexHull ℝ (E : Set V) ⊆ ⋃ j, A j := by
   intro p hp
   rcases hW (hEW hp).2 with h | h
   · exact Set.mem_iUnion.mpr ⟨none,h⟩
   · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
     exact Set.mem_iUnion.mpr ⟨some j,hj⟩
 obtain ⟨j,hj⟩ := bU.QJ hA hE hEA
 cases j with
 | none => exact hdrop F hF hFP E hE (fun p hp => ⟨(hEW hp).1,hj hp⟩)
 | some j =>
   exact q6 (S.indep hE)
     ((subset_convexHull ℝ _).trans (fun p hp => (hEW hp).1)) (a j) (b j)
     (fun p hp => (hj (subset_convexHull ℝ _ hp)).2) (hgen F hF j)
namespace fG
variable (d : fG V J)
def VT (T : cQ X K) (P : d7 T)
   (ρ : V → V → ℝ) (R t : ℝ) (old : j5 ρ R T P)
   (f : I → V → ℝ) (patch : I → Set V) (A : I → Finset J)
   (B : I → Set X) (hB : ∀ i, IsClopen (B i))
   (hpatch : ∀ i, bU K (patch i))
   (hsphere : ∀ i, K.space ∩ {p | f i p=t} = d.jK (patch i) (A i))
   (houter : ∀ x i, bU ((d.Cd old.next).val x).complex
     (K.space \ {p | f i p<t}))
   (hlevel : ∀ j, d.level j=t)
   (hgeneric : ∀ x F, F ∈ (T.val x).complex.faces → ∀ j, ∃ v ∈ F, d.form j v≠t)
   (hfinU : ∀ s ∈ K.faces,
     {i | ({p | f i p<t} ∩ convexHull ℝ (s : Set V)).Nonempty}.Finite)
   (hfinS : ∀ s ∈ K.faces,
     {i | (d.jK (patch i) (A i) ∩ convexHull ℝ (s : Set V)).Nonempty}.Finite)
   (hcont : ∀ i, ContinuousOn (f i) K.space)
   (htriangle : ∀ i, ∀ p ∈ K.space, ∀ q ∈ K.space, ρ p q≤f i p+f i q)
   (ht : t≤R) : j5 ρ R T P := by
 let S := d.Cd old.next
 have hS (x : X) : k9 (S.val x).complex (old.next.val x).complex :=
   d.N7 (old.next.val x)
 have hST (x : X) : k9 (S.val x).complex (T.val x).complex :=
   (hS x).trans (old.finer x)
 let P' := P.refine hST
 let Z' := old.zero.refine hS
 have hpatch' (x : X) (i : I) : bU (S.val x).complex (patch i) :=
   (S.val x).jI (hpatch i)
 have hU (x : X) (i : I) : bU (S.val x).complex
     ((S.val x).complex.space \ {p | f i p<t}) := by
   rw [(S.val x).jC]
   exact houter x i
 have hSph (x : X) (i : I) : bU (S.val x).complex
     (d.jK (patch i) (A i)) := d.vY (hpatch' x i) (A i)
 let Z := P'.replacement Z' (fun i => {p | f i p<t})
   (fun i => d.jK (patch i) (A i)) B hB hU hSph hfinU hfinS
 have hP (x : X) : P.val x ⊆ K.space := by
   rw [← (T.val x).jC]
   exact (P.marked x).subset_space
 have hZeq (x : X) : Z.val x = i6 (P.val x) (old.zero.val x)
     (fun i => {p | f i p<t}) (fun i => {p | f i p=t}) B x := by
   change i6 (P.val x) (old.zero.val x) _ _ _ _ = _
   unfold i6 jt
   ext p
   simp only [Set.mem_union,Set.mem_sdiff,Set.mem_inter_iff,Set.mem_iUnion]
   constructor
   · rintro (hp | ⟨hp,i,hi⟩)
     · exact Or.inl hp
     · apply Or.inr
       refine ⟨hp,i,?_⟩
       by_cases hix : x ∈ B i
       · simp only [hix,ite_true] at hi ⊢
         exact ((hsphere i).symm ▸ hi).2
       · simpa only [hix,ite_false] using hi
   · rintro (hp | ⟨hp,i,hi⟩)
     · exact Or.inl hp
     · apply Or.inr
       refine ⟨hp,i,?_⟩
       by_cases hix : x ∈ B i
       · simp only [hix,ite_true] at hi ⊢
         exact hsphere i ▸ ⟨hP x hp,hi⟩
       · simpa only [hix,ite_false] using hi
 refine { next := S
          finer := hST
          S5 := fun x => (hST x).jI (P.marked x)
          zero := Z
          subset := fun x => Ol (old.subset x) _ _ B x
          qC := ?_
          diameter := ?_ }
 · intro x
   apply ((old.qC x).refine (old.zero.marked x) (hS x) (old.finer x)).Xc
     (Z'.marked x) d.form d.level
   · intro j
     have hh := (d.fD (old.next.val x).complex).wS j
     change bU (S.val x).complex
       ((old.next.val x).complex.space ∩ {p | d.form j p=d.level j}) at hh
     simpa only [(old.next.val x).jC,← (S.val x).jC] using hh
   · intro F hF j
     simpa only [hlevel j] using hgeneric x F hF j
   · intro p hp
     change p ∈ i6 (P.val x) (old.zero.val x) _ _ _ _ at hp
     rcases hp with hp | ⟨hp,hi⟩
     · exact Or.inl hp.1
     · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hi
       apply Or.inr
       by_cases hix : x ∈ B i
       · simp only [hix,ite_true] at hi
         obtain ⟨j,hj,he⟩ := hi.2
         exact Set.mem_iUnion.mpr ⟨j,(S.val x).jC.symm ▸ hP x hp,he⟩
       · simp only [hix,ite_false,Set.mem_empty_iff_false] at hi
 · intro x
   rw [hZeq x]
   exact CX ρ (P.val x) (old.zero.val x) f B x
     (hP x) (old.diameter x) hcont htriangle ht
end fG
end Sparse.Cuts
namespace Sparse.cD
open Set Finset
open scoped aE.Sparse Classical
variable {H Y C : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
 [DecidableEq Y] [MetricSpace Y] [Fintype C]
variable (S : C → Finset Y) (c : C → aD Y) (n : ℕ)
lemma OQ (hi : ∀ h : H, Isometry (fun y : Y => h • y))
   (hc : ∀ i, (c i).coeff.support ⊆ S i)
   (K : PreAbstractSimplicialComplex Y) (h : H) (i : C) (p : aD Y)
   {t : ℝ} (ht : 0<t) :
   p.coeff ∈ ((aF.cuts (H := H) (data S c n) ht).Jt
       (gY S K h i) (branches S h i)) ↔
     p.coeff ∈ gY S K h i ∧ t≤ aD.rho n (h • c i) p := by
 change (p.coeff ∈ gY S K h i ∧
   ∃ j ∈ branches S h i, t≤ aF.form (data S c n) j p.coeff) ↔ _
 constructor
 · rintro ⟨hp,j,hj,hle⟩
   obtain ⟨l,rfl⟩ := (rH S h i j).mp hj
   refine ⟨hp,(MW S c n hi hc h i p
     ((k8 S K h i p).mp hp).2 t).mpr ?_⟩
   exact ⟨l,hle⟩
 · rintro ⟨hp,hle⟩
   obtain ⟨l,hl⟩ := (MW S c n hi hc h i p
     ((k8 S K h i p).mp hp).2 t).mp hle
   exact ⟨hp,(h,⟨i,l⟩),(rH S h i _).mpr ⟨l,rfl⟩,hl⟩
end Sparse.cD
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
variable [mY : MetricSpace Y] (hm : mY = bT Γ hΓ)
variable {n : ℕ} (hn : 0<n) (K : PreAbstractSimplicialComplex Y)
variable (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
variable (hi : ∀ h : H, Isometry (fun y : Y => h • y))
include hm hn hK hact hi
omit [IsCancelSMul H Y] [Fintype C] in
lemma OH (c : C → aD Y) (h : H) (i : C)
   {R t : ℝ} (hR : 0≤R) (htR : t≤R)
   (s : Finset Y) (hs : s∈K.faces)
   (hmeet : (convexHull ℝ ((fun y : Y => Finsupp.single y (1:ℝ)) '' (s : Set Y)) ∩
     {v | aV Γ hΓ K n (h • c i) v<t}).Nonempty) :
   convexHull ℝ ((fun y : Y => Finsupp.single y (1:ℝ)) '' (s : Set Y)) ⊆
     cD.gY (fun i => jA Γ (c i) n R) K h i := by
 subst mY
 let := bT Γ hΓ
 let S := fun i => jA Γ (c i) n R
 have hsp : convexHull ℝ ((fun y : Y => Finsupp.single y (1:ℝ)) '' (s : Set Y)) ⊆
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := by
   rw [← Finset.coe_image]
   exact (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space ⟨s,hs,rfl⟩
 obtain ⟨v,hvs,hvt⟩ := hmeet
 let p := c8 K ⟨v,hsp hvs⟩
 have hp : p.coeff=v := cw K _
 have hpS : p.coeff.support ⊆ s := by
   have hv := (cO s) ▸ hvs
   exact hp.symm ▸ hv.2.2
 have hpK := dG K ⟨v,hsp hvs⟩
 have hball : aD.rho n (h • c i) p≤R := by
   change aV Γ hΓ K n (h • c i) v<t at hvt
   rw [← hp,gI Γ hΓ K n _ p hpK] at hvt
   exact hvt.le.trans htR
 let s' := s.map (MulAction.toPerm h⁻¹).toEmbedding
 obtain ⟨σ,hσ,hsσ,hcard,hconn⟩ := hK s' (hact h⁻¹ s hs)
 have hp' : (h⁻¹ • p).coeff.support ⊆ σ := by
   rw [jZ]
   exact (Finset.map_subset_map.mpr hpS).trans hsσ
 have hball' : aD.rho n (c i) (h⁻¹ • p)≤R := by
   have he := mo hi h⁻¹ n (h • c i) p
   rw [inv_smul_smul] at he
   exact he.symm ▸ hball
 have hσS : σ ⊆ S i :=
   (mK Γ hΓ hn (c i) (h⁻¹ • p) σ hcard hconn hp' R hR hball').trans
     Finset.subset_union_right
 intro w hw
 let q := c8 K ⟨w,hsp hw⟩
 have hq : q.coeff=w := cw K _
 have hqS : q.coeff.support ⊆ s := by
   have hh := (cO s) ▸ hw
   exact hq.symm ▸ hh.2.2
 rw [← hq]
 apply (cD.k8 S K h i q).mpr
 refine ⟨hq.symm ▸ hsp hw,?_⟩
 rw [jZ]
 exact (Finset.map_subset_map.mpr hqS).trans (hsσ.trans hσS)
lemma Ot (c : C → aD Y) (h : H) (i : C)
   {R t : ℝ} (hR : 0≤R) (ht : 0<t) (htR : t≤R)
   (T : Cuts.Subdivision (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)) :
   let S := fun i => jA Γ (c i) n R
   let D := aF.cuts (H := H) (cD.data S c n) ht
   Cuts.bU (D.refine T).complex
     ((Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space \
       {v | aV Γ hΓ K n (h • c i) v<t}) := by
 subst mY
 let := bT Γ hΓ
 let S := fun i => jA Γ (c i) n R
 let D := aF.cuts (H := H) (cD.data S c n) ht
 let P := cD.gY S K h i
 let O := D.Jt P (cD.branches S h i)
 apply (D.refine T).Gt _ P O
 · exact D.TD ((D.refine T).jI
     (cD.qX S K h i)) _
 · ext v
   constructor
   · intro hv
     have hvK : v∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := hv.1.1
     let p := c8 K ⟨v,hvK⟩
     have hp : p.coeff=v := cw K _
     rw [← hp] at hv ⊢
     have hh := (cD.OQ S c n hi
       (fun i => qL Γ (c i) n R) K h i p ht).mp hv
     refine ⟨hh.1,?_⟩
     change ¬aV Γ hΓ K n (h • c i) p.coeff<t
     rw [gI Γ hΓ K n _ p (dG K ⟨v,hvK⟩)]
     exact not_lt.mpr hh.2
   · rintro ⟨hv,hout⟩
     have hvK : v∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := hv.1
     let p := c8 K ⟨v,hvK⟩
     have hp : p.coeff=v := cw K _
     rw [← hp] at hv hout ⊢
     apply (cD.OQ S c n hi
       (fun i => qL Γ (c i) n R) K h i p ht).mpr
     refine ⟨hv,?_⟩
     change ¬aV Γ hΓ K n (h • c i) p.coeff<t at hout
     rw [gI Γ hΓ K n _ p (dG K ⟨v,hvK⟩)] at hout
     exact not_lt.mp hout
 · rintro _ ⟨s,hs,rfl⟩ hmeet
   rw [Finset.coe_image] at hmeet ⊢
   exact OH Γ hΓ rfl hn K hK hact hi c h i hR htR s hs hmeet
end Sparse.aR
namespace Sparse
open Set Finset
variable {H Y C : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y] [Fintype C]
lemma yD (S : C → Finset Y) (s : Finset Y) :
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
variable [mY : MetricSpace Y] (hm : mY = bT Γ hΓ)
variable {n : ℕ} (hn : 0<n) (K : PreAbstractSimplicialComplex Y)
variable (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
variable (hi : ∀ h : H, Isometry (fun y : Y => h • y))
include hm hn hK hact hi
lemma Oj (c : C → aD Y) {R : ℝ} (hR : 0≤R)
   (s : Finset (Y →₀ ℝ)) (hs : s∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces) :
   {j : H × C | ({v | aV Γ hΓ K n (j.1 • c j.2) v≤R} ∩
     convexHull ℝ (s : Set (Y →₀ ℝ))).Nonempty}.Finite := by
 subst mY
 let := bT Γ hΓ
 let S := fun i => jA Γ (c i) n R
 obtain ⟨σ,hσ,rfl⟩ := hs
 apply (yD (H := H) S σ).subset
 rintro ⟨h,i⟩ ⟨v,hv,hvs⟩
 have hvK : v∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
   (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space ⟨σ,hσ,rfl⟩ hvs
 let p := c8 K ⟨v,hvK⟩
 have hp : p.coeff=v := cw K _
 have hpK := dG K ⟨v,hvK⟩
 have hpσ : p.coeff.support⊆σ := by
   rw [Finset.coe_image] at hvs
   have hh := (cO σ) ▸ hvs
   exact hp.symm ▸ hh.2.2
 have hball : aD.rho n (h • c i) p≤R := by
   change aV Γ hΓ K n (h • c i) v≤R at hv
   rw [← hp,gI Γ hΓ K n _ p hpK] at hv
   exact hv
 have hsub := Dv Γ hΓ rfl hn K hK hact hi c h i p hpK hR hball
 obtain ⟨y,hy⟩ := p.gC
 have hymap := (cD.uj h p (S i)).mp hsub hy
 obtain ⟨w,hw,he⟩ := Finset.mem_map.mp hymap
 refine ⟨w,hw,?_⟩
 have hey : h • w = y := he
 rw [hey]
 exact hpσ hy
end Sparse.aR
namespace Sparse.Cuts.cQ
open Set Finset MeasureTheory
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
 [TopologicalSpace X] [CompactSpace X]
variable {K : Geometry.SimplicialComplex ℝ V}
lemma Dz (T : cQ X K) (hK : K.faces.Countable)
   {J : Type*} [Countable J] (a : J → V → ℝ) :
   {t : ℝ | ¬∀ x s, s ∈ (T.val x).complex.faces →
     ∀ j y, y ∈ s → a j y ≠ t}.Countable := by
 let bad : Set ℝ := ⋃ j, a j '' (⋃ x, (T.val x).complex.vertices)
 have hb : bad.Countable := Set.countable_iUnion fun j => (T.EO hK).image (a j)
 apply hb.mono
 intro t ht
 simp only [Set.mem_ofPred_eq,not_forall,not_not] at ht
 obtain ⟨x,s,hs,j,y,hy,he⟩ := ht
 exact Set.mem_iUnion.mpr ⟨j,y,Set.mem_iUnion.mpr ⟨x,
   (T.val x).complex.down_closed hs (Finset.singleton_subset_iff.mpr hy)
     (Finset.singleton_nonempty _)⟩,he⟩
end Sparse.Cuts.cQ
namespace Sparse.aR
open Set Finset
open scoped aE.Sparse Classical
variable {H Y C X : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
 [Countable H] [Countable Y] [DecidableEq Y] [Fintype C]
 [TopologicalSpace X] [CompactSpace X] [MulAction H X] [ContinuousConstSMul H X]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable [mY : MetricSpace Y] (hm : mY = bT Γ hΓ)
variable {n : ℕ} (hn : 0<n) (K : PreAbstractSimplicialComplex Y)
variable (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
variable (hi : ∀ h : H, Isometry (fun y : Y => h • y))
include hm hn hK hact hi
omit [Countable H] [Countable Y] [CompactSpace X] in
theorem Mz
   (T : Cuts.cQ X (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (P : Cuts.d7 T)
   {R t : ℝ} (hR : 0<R) (ht : 0<t) (htR : t≤R)
   (old : Cuts.j5 (aW Γ hΓ K n) R T P)
   (hT : aF.Equivariant (H := H) old.next)
   (hP : aF.jS (H := H) P)
   (hZ : aF.jS (H := H) old.zero)
   (c : C → aD Y) (B : C → Set X) (hB : ∀ i, IsClopen (B i))
   (hgeneric : ∀ x F, F ∈ (T.val x).complex.faces →
     ∀ j : H × cD.Index (fun i => jA Γ (c i) n R),
     ∃ v∈F, aF.form (cD.data (fun i => jA Γ (c i) n R) c n) j v≠t) :
   ∃ A : Cuts.j5 (aW Γ hΓ K n) R T P,
     aF.Equivariant (H := H) A.next ∧
     aF.jS (H := H) A.zero ∧
     ∀ x, A.zero.val x = Cuts.i6 (P.val x) (old.zero.val x)
       (fun j : H × C => {v | aV Γ hΓ K n (j.1 • c j.2) v<t})
       (fun j : H × C => {v | aV Γ hΓ K n (j.1 • c j.2) v=t})
       (fun j : H × C => (fun x => j.1⁻¹ • x) ⁻¹' B j.2) x := by
 subst mY
 let := bT Γ hΓ
 let S := fun i => jA Γ (c i) n R
 let d := cD.data S c n
 let D := aF.cuts (H := H) d ht
 let f := fun j : H × C => aV Γ hΓ K n (j.1 • c j.2)
 let patch := fun j : H × C => cD.gY S K j.1 j.2
 let branches := fun j : H × C => cD.branches S j.1 j.2
 let act := fun j : H × C => (fun x => j.1⁻¹ • x) ⁻¹' B j.2
 have hsphere (j : H × C) := B8 Γ hΓ rfl hn K hK hact hi c
   j.1 j.2 hR.le ht htR
 have hfin (s) (hs : s∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces) :=
   Oj Γ hΓ rfl hn K hK hact hi c hR.le s hs
 let A : Cuts.j5 (aW Γ hΓ K n) R T P := by
   refine D.VT T P (aW Γ hΓ K n) R t old
     f patch branches act (fun j => (hB j.2).preimage (continuous_const_smul j.1⁻¹))
     (fun j => cD.qX S K j.1 j.2)
     hsphere (fun x j => Ot Γ hΓ rfl hn K hK hact hi c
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
     apply n5 Γ hΓ hn K
       (fun s hs => by obtain ⟨σ,hσ,hsσ,hcard,_⟩ := hK s hs; exact ⟨σ,hσ,hsσ,hcard⟩)
     intro σ hσ
     obtain ⟨τ,_,hστ,hτ,hconn⟩ := hK σ hσ.1
     have hσcard : σ.card=n+1 := hσ.2
     have he : σ=τ := Finset.eq_of_subset_of_card_le hστ (by omega)
     rw [he]
     exact hconn
   · intro j p hp q hq
     exact oC Γ hΓ K n (j.1 • c j.2) p hp q hq
 have hPk (x : X) : P.val x ⊆ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := by
   rw [← (T.val x).jC]
   exact (P.marked x).subset_space
 have hval (x : X) : A.zero.val x = Cuts.i6 (P.val x) (old.zero.val x)
     (fun j => {v | f j v<t}) (fun j => {v | f j v=t}) act x := by
   change Cuts.i6 (P.val x) (old.zero.val x) _
     (fun j => D.jK (patch j) (branches j)) _ _ = _
   unfold Cuts.i6 Cuts.jt
   have hh (j : H × C) : D.jK (patch j) (branches j) =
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
 refine ⟨A,aF.vO d ht old.next hT,?_,hval⟩
 intro k x v hv
 rw [hval x] at hv
 rw [hval (k • x)]
 have hfk (j : H × C) (hvK : v∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
     f (k*j.1,j.2) (aF.push k v)=f j v := by
   dsimp only [f]
   rw [mul_smul,p8 K hact Γ hΓ hi n k (j.1 • c j.2) v hvK]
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
def ML {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (j : ℕ) : Measure (Fin (n+1) → ℝ) :=
 Measure.map (e8 T hT) μHE[j]
lemma OC {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (j : ℕ) (Q : Set (Fin (n+1) → ℝ)) :
   ML T hT j Q = jB T hT j Q :=
 ((tw T hT).measurableEmbedding (Dk T hT)).map_apply _ _
def v7 {n : ℕ} (Γ : SimpleGraph (Fin (n+1))) (j : ℕ) :
   Measure (Fin (n+1) → ℝ) :=
 (Fintype.card (SpanningTree Γ) : ℝ≥0∞)⁻¹ •
   ∑ T : SpanningTree Γ, ML T.val T.property.2 j
lemma Lq {n : ℕ} (Γ : SimpleGraph (Fin (n+1))) (j : ℕ)
   (Q : Set (Fin (n+1) → ℝ)) : v7 Γ j Q = eo Γ j Q := by
 simp only [v7,Measure.smul_apply,Measure.finsetSum_apply,
   OC,smul_eq_mul,eo,div_eq_mul_inv,mul_comm]
lemma Pz {E : Type*} [MeasurableSpace E] (μ : Measure E)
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
def dW {n : ℕ} (s : Finset Y) (hs : s.card=n+1) :
   (Fin (n+1) → ℝ) →ₗ[ℝ] (Y →₀ ℝ) :=
 (Finsupp.lmapDomain ℝ ℝ (fun i => (bR s hs i).val)).comp
   (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin (n+1))).symm.toLinearMap
omit [DecidableEq Y] in
lemma jv {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
   (p : Fin (n+1) → ℝ) : bZ s hs (dW s hs p) = p := by
 ext i
 change (Finsupp.mapDomain (fun i => (bR s hs i).val)
   ((Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin (n+1))).symm p))
   (bR s hs i).val = p i
 have hi : Function.Injective (fun i => (bR s hs i).val) :=
   Subtype.val_injective.comp (bR s hs).injective
 rw [Finsupp.mapDomain_apply hi]
 exact congrFun ((Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin (n+1))).apply_symm_apply p) i
omit [DecidableEq Y] in
lemma mD {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
   (p : Fin (n+1) → ℝ) : (dW s hs p).support ⊆ s := by
 let f : Fin (n+1) ↪ Y := ⟨fun i => (bR s hs i).val,
   Subtype.val_injective.comp (bR s hs).injective⟩
 change (Finsupp.mapDomain f _).support ⊆ s
 rw [← Finsupp.embDomain_eq_mapDomain, Finsupp.support_embDomain]
 intro y hy
 obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
 exact (bR s hs i).property
lemma j3 {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
   {p : Y →₀ ℝ} (hp : p.support ⊆ s) :
   dW s hs (bZ s hs p) = p := by
 let q := dW s hs (bZ s hs p)
 have hq := mD s hs (bZ s hs p)
 ext y
 by_cases hy : y∈s
 · obtain ⟨i,hi⟩ := (bR s hs).surjective ⟨y,hy⟩
   have h := congrFun (jv s hs (bZ s hs p)) i
   change q (bR s hs i).val = p (bR s hs i).val at h
   simpa only [hi] using h
 · exact (Finsupp.notMem_support_iff.mp (fun h => hy (hq h))).trans
     (Finsupp.notMem_support_iff.mp (fun h => hy (hp h))).symm
omit [DecidableEq Y] in
lemma xZ {n : ℕ} (s : Finset Y) (hs : s.card=n+1) :
   Function.Injective (dW s hs) :=
 Function.HasLeftInverse.injective ⟨bZ s hs,jv s hs⟩
lemma OT {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
   (Q : Set (Y →₀ ℝ)) (hQ : ∀ p∈Q,p.support⊆s) :
   dW s hs ⁻¹' Q = bZ s hs '' Q := by
 ext p
 constructor
 · intro hp
   exact ⟨dW s hs p,hp,jv s hs p⟩
 · rintro ⟨q,hq,rfl⟩
   change dW s hs (bZ s hs q)∈Q
   rw [j3 s hs (hQ q hq)]
   exact hq
def nF {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (s : Finset Y) (hs : s.card=n+1) (j : ℕ) :
   @Measure (Y →₀ ℝ) (borel (Y →₀ ℝ)) :=
 @Measure.map _ _ _ (borel (Y →₀ ℝ)) (dW s hs) (v7 Γ j)
lemma vq {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
   (s : Finset Y) (hs : s.card=n+1) (j : ℕ)
   (Q : Set (Y →₀ ℝ)) (hQ : ∀ p∈Q,p.support⊆s) :
   nF Γ s hs j Q = eo Γ j (bZ s hs '' Q) := by
 let : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
 let : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
 unfold nF
 have he : MeasurableEmbedding (dW s hs) :=
   (dW s hs).continuous_of_finiteDimensional.measurableEmbedding
     (xZ s hs)
 rw [he.map_apply, OT s hs Q hQ,Lq]
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X]
lemma g5 (s : Finset Y) {p : Y →₀ ℝ}
   (hp : p∈ cE s) : p.support⊆s := by
 have hh := intrinsicInterior_subset hp
 rw [show (aO s : Set (Y →₀ ℝ)) =
   (fun y => Finsupp.single y (1 : ℝ)) '' (s : Set Y) from Finset.coe_image] at hh
 rw [cO s] at hh
 exact hh.2.2
lemma wL {K : PreAbstractSimplicialComplex Y} {n : ℕ}
   (Γ : SimpleGraph Y)
   (Q : aF.cW (H := H) (X := X) (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (j : ℕ) (x : X) :
   mC Γ Q σ j x =
     nF (iO Γ σ.val σ.property.2) σ.val σ.property.2 j
     (Q.P.val x ∩ cE σ.val) := by
 symm
 exact vq _ _ _ _ _
   (fun p hp => g5 σ.val hp.2)
end
section
open Finset Set MeasureTheory
variable {n : ℕ}
def d9 (e : Equiv.Perm (Fin (n+1))) :
   (Fin (n+1) → ℝ) ≃ₗ[ℝ] (Fin (n+1) → ℝ) where
 toFun p := p ∘ e.symm
 invFun p := p ∘ e
 left_inv p := by ext i; simp
 right_inv p := by ext i; simp
 map_add' _ _ := rfl
 map_smul' _ _ := rfl
lemma L9 (e : Equiv.Perm (Fin (n+1))) (p : Fin (n+1) → ℝ) :
   ∑ i, d9 e p i = ∑ i,p i := e.symm.sum_comp p
lemma Gv (e : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) :
   d9 e (Pi.single i 1) = Pi.single (e i) 1 := by
 ext j
 change (Pi.single i 1 : Fin (n+1) → ℝ) (e.symm j) = (Pi.single (e i) 1 : Fin (n+1) → ℝ) j
 simp only [Pi.single_apply]
 by_cases h : e.symm j = i
 · have he : j=e i := by simpa using congrArg e h
   simp [he]
 · have he : j≠e i := fun k => h (by simp [k])
   simp [h,he]
def iW (u v : Fin (n+1)) : Fin (n+1) → ℝ := Pi.single u 1 - Pi.single v 1
lemma Wn (u v : Fin (n+1)) : ∑ i, iW u v i = 0 := by
 simp [iW,Pi.sub_apply,Finset.sum_sub_distrib]
lemma SX (e : Equiv.Perm (Fin (n+1))) (u v : Fin (n+1)) :
   d9 e (iW u v) = iW (e u) (e v) := by
 simp only [iW,map_sub,Gv]
lemma O8 {p q : Fin (n+1) → ℝ}
   (hs : ∑ i,p i = ∑ i,q i) (he : ∀ i : Fin n,p i.succ=q i.succ) : p=q := by
 ext i
 induction i using Fin.cases with
 | zero =>
   rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at hs
   have hsum := Finset.sum_congr (s₁ := Finset.univ) (by rfl : (Finset.univ : Finset (Fin n))=Finset.univ)
     (fun i _ => he i)
   linarith
 | succ i => exact he i
lemma Bc (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (x y : EuclideanSpace ℝ (Fin n)) :
   e8 T hT x - e8 T hT y =
     ∑ j, (x.ofLp j-y.ofLp j) • iW
       ((aY T hT j).val.out.1) ((aY T hT j).val.out.2) := by
 apply O8
 · simp only [Pi.sub_apply,Finset.sum_sub_distrib]
   rw [show (∑ i,e8 T hT x i)=1 from oO _,
     show (∑ i,e8 T hT y i)=1 from oO _]
   simp only [sub_self,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
   rw [Finset.sum_comm]
   simp only [← Finset.mul_sum,Wn,mul_zero,Finset.sum_const_zero]
 · intro i
   simp only [e8,jN,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
   change (∑ j, fq T hT i j * x.ofLp j) -
     (∑ j, fq T hT i j * y.ofLp j) = _
   rw [← Finset.sum_sub_distrib]
   apply Finset.sum_congr rfl
   intro j _
   have hc : fq T hT i j = iW
       ((aY T hT j).val.out.1) ((aY T hT j).val.out.2) i.succ := by
     simp [fq,iE,f5,iW,Pi.single_apply]
   rw [hc]
   ring
lemma GZ (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree) (j : Fin n) :
   gQ T hT (iW ((aY T hT j).val.out.1)
     ((aY T hT j).val.out.2)) = WithLp.toLp 2 (Pi.single j 1) := by
 have hh := Bc T hT (WithLp.toLp 2 (Pi.single j 1)) 0
 have hh' : e8 T hT (WithLp.toLp 2 (Pi.single j 1)) - e8 T hT 0 =
     iW ((aY T hT j).val.out.1) ((aY T hT j).val.out.2) := by
   simpa only [WithLp.ofLp_zero,Pi.zero_apply,sub_zero,Pi.single_apply,
     ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using hh
 rw [← hh',map_sub,lV,lV,sub_zero]
def dM (T U : SimpleGraph (Fin (n+1))) (hT : T.IsTree) (hU : U.IsTree)
   (e : T ≃g U) : Equiv.Perm (Fin n) :=
 (aY T hT).trans (e.mapEdgeSet.trans (aY U hU).symm)
lemma Q8 (T U : SimpleGraph (Fin (n+1))) (hT : T.IsTree) (hU : U.IsTree)
   (e : T ≃g U) (j : Fin n) :
   (e ((aY T hT j).val.out.1) =
     (aY U hU (dM T U hT hU e j)).val.out.1 ∧
    e ((aY T hT j).val.out.2) =
     (aY U hU (dM T U hT hU e j)).val.out.2) ∨
   (e ((aY T hT j).val.out.1) =
     (aY U hU (dM T U hT hU e j)).val.out.2 ∧
    e ((aY T hT j).val.out.2) =
     (aY U hU (dM T U hT hU e j)).val.out.1) := by
 apply Sym2.eq_iff.mp
 have ho : s((aY U hU (dM T U hT hU e j)).val.out.1,
     (aY U hU (dM T U hT hU e j)).val.out.2) =
     (aY U hU (dM T U hT hU e j)).val :=
   (aY U hU (dM T U hT hU e j)).val.out_eq
 rw [ho]
 have h : aY U hU (dM T U hT hU e j) =
     e.mapEdgeSet (aY T hT j) := by simp [dM]
 rw [h]
 change s(e ((aY T hT j).val.out.1),e ((aY T hT j).val.out.2)) =
   Sym2.map e ((aY T hT j).val)
 have ho' : s((aY T hT j).val.out.1,(aY T hT j).val.out.2) =
     (aY T hT j).val := (aY T hT j).val.out_eq
 exact congrArg (Sym2.map e) ho'
lemma OL (T U : SimpleGraph (Fin (n+1))) (hT : T.IsTree) (hU : U.IsTree)
   (e : T ≃g U) : ∃ ε : Fin n → ℝ, (∀ j, ε j ^ 2 = 1) ∧ ∀ j,
     d9 e.toEquiv (iW ((aY T hT j).val.out.1)
       ((aY T hT j).val.out.2)) = ε j •
     iW ((aY U hU (dM T U hT hU e j)).val.out.1)
       ((aY U hU (dM T U hT hU e j)).val.out.2) := by
 classical
 have hh : ∀ j : Fin n, ∃ a : ℝ, a^2=1 ∧
     d9 e.toEquiv (iW ((aY T hT j).val.out.1)
       ((aY T hT j).val.out.2)) = a •
     iW ((aY U hU (dM T U hT hU e j)).val.out.1)
       ((aY U hU (dM T U hT hU e j)).val.out.2) := by
   intro j
   rw [SX]
   change ∃ a : ℝ, a^2=1 ∧ iW (e ((aY T hT j).val.out.1))
       (e ((aY T hT j).val.out.2)) = a •
     iW ((aY U hU (dM T U hT hU e j)).val.out.1)
       ((aY U hU (dM T U hT hU e j)).val.out.2)
   rcases Q8 T U hT hU e j with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
   · refine ⟨1,by norm_num,?_⟩
     simpa only [one_smul] using congrArg₂ iW h₁ h₂
   · refine ⟨-1,by norm_num,?_⟩
     rw [h₁,h₂]
     simp [iW]
 choose ε hε he using hh
 exact ⟨ε,hε,he⟩
def tA (π : Equiv.Perm (Fin n)) (ε : Fin n → ℝ) :
   EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
 toFun x := WithLp.toLp 2 (fun j => ε (π.symm j) * x.ofLp (π.symm j))
 map_add' x y := by ext j; simp [mul_add]
 map_smul' a x := by ext j; simp [mul_left_comm]
lemma Nr (π : Equiv.Perm (Fin n)) (ε : Fin n → ℝ)
   (hε : ∀ j, ε j ^ 2 = 1) : Isometry (tA π ε) := by
 apply AddMonoidHomClass.isometry_of_norm
 intro x
 have hsq : ‖ tA π ε x‖ ^ 2 = ‖x‖ ^ 2 := by
   simp only [EuclideanSpace.real_norm_sq_eq]
   change (∑ j, (ε (π.symm j) * x.ofLp (π.symm j)) ^ 2) = ∑ j,x.ofLp j ^ 2
   simp_rw [mul_pow,hε,one_mul]
   exact π.symm.sum_comp (fun j : Fin n => x.ofLp j ^ 2)
 nlinarith [norm_nonneg (tA π ε x),norm_nonneg x]
lemma Ue (π : Equiv.Perm (Fin n)) (ε : Fin n → ℝ)
   (x : EuclideanSpace ℝ (Fin n)) : tA π ε x =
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
lemma RO (T U : SimpleGraph (Fin (n+1))) (hT : T.IsTree) (hU : U.IsTree)
   (e : T ≃g U) (ε : Fin n → ℝ)
   (he : ∀ j, d9 e.toEquiv
     (iW ((aY T hT j).val.out.1) ((aY T hT j).val.out.2)) =
     ε j • iW ((aY U hU (dM T U hT hU e j)).val.out.1)
       ((aY U hU (dM T U hT hU e j)).val.out.2))
   (x y : EuclideanSpace ℝ (Fin n)) :
   gQ U hU (d9 e.toEquiv (e8 T hT x)) -
     gQ U hU (d9 e.toEquiv (e8 T hT y)) =
       tA (dM T U hT hU e) ε (x-y) := by
 rw [← map_sub,← map_sub,Bc]
 simp_rw [map_sum,map_smul,he,map_smul,GZ,smul_smul]
 rw [Ue]
 rfl
lemma LY (T U : SimpleGraph (Fin (n+1))) (hT : T.IsTree) (hU : U.IsTree)
   (e : T ≃g U) : Isometry (fun x =>
     gQ U hU (d9 e.toEquiv (e8 T hT x))) := by
 obtain ⟨ε,hε,he⟩ := OL T U hT hU e
 apply Isometry.of_dist_eq
 intro x y
 rw [dist_eq_norm,RO T U hT hU e ε he,map_sub,← dist_eq_norm]
 exact (Nr _ ε hε).dist_eq x y
lemma Vv (T U : SimpleGraph (Fin (n+1))) (hT : T.IsTree) (hU : U.IsTree)
   (e : T ≃g U) (j : ℕ) (Q : Set (Fin (n+1) → ℝ))
   (hQ : Q ⊆ {p | ∑ i,p i=1}) :
   jB U hU j (d9 e.toEquiv '' Q) = jB T hT j Q := by
 have hQ' : d9 e.toEquiv '' Q ⊆ {p | ∑ i,p i=1} := by
   rintro _ ⟨p,hp,rfl⟩
   simpa only [Set.mem_ofPred_eq,L9] using hQ hp
 unfold jB
 rw [r9 U hU _ hQ']
 have hset : gQ U hU '' (d9 e.toEquiv '' Q) =
     (fun x => gQ U hU (d9 e.toEquiv (e8 T hT x))) ''
       (e8 T hT ⁻¹' Q) := by
   ext z
   constructor
   · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
     refine ⟨gQ T hT p,?_,?_⟩
     · simpa only [Set.mem_preimage,oK T hT p (hQ hp)] using hp
     · change gQ U hU (d9 e.toEquiv (e8 T hT (gQ T hT p))) = _
       rw [oK T hT p (hQ hp)]
   · rintro ⟨x,hx,rfl⟩
     exact ⟨_,⟨e8 T hT x,hx,rfl⟩,rfl⟩
 rw [hset]
 exact (LY T U hT hU e).euclideanHausdorffMeasure_image _
end
open MeasureTheory Set Finset
open scoped ENNReal
variable {n : ℕ}
def uO (Γ : SimpleGraph (Fin (n+1))) (e : Equiv.Perm (Fin (n+1))) :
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
lemma Rz (Γ : SimpleGraph (Fin (n+1)))
   (e : Equiv.Perm (Fin (n+1))) (j : ℕ) (Q : Set (Fin (n+1) → ℝ))
   (hQ : Q ⊆ {p | ∑ i,p i=1}) :
   eo (e.simpleGraph Γ) j (d9 e '' Q) = eo Γ j Q := by
 unfold eo
 rw [← Fintype.card_congr (uO Γ e)]
 congr 1
 rw [← (uO Γ e).sum_comp]
 apply Finset.sum_congr rfl
 intro T _
 exact Vv T.val (e.simpleGraph T.val) T.property.2
   (uO Γ e T).property.2 (SimpleGraph.Iso.comap e.symm T.val).symm j Q hQ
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
lemma Od (e : Y ≃ Z) (y : Y) :
   Finsupp.domLCongr (R := ℝ) e (Finsupp.single y (1 : ℝ)) = Finsupp.single (e y) 1 := by
 ext z
 change (Finsupp.single y (1 : ℝ)) (e.symm z) = (Finsupp.single (e y) 1) z
 simp only [Finsupp.single_apply]
 have hh : y=e.symm z ↔ e y=z := ⟨fun h => by rw [h,Equiv.apply_symm_apply],
   fun h => by rw [←h,Equiv.symm_apply_apply]⟩
 simp [hh]
lemma wJ (e : Y ≃ Z) (s : Finset Y) :
   (aO (s.map e.toEmbedding) : Set (Z →₀ ℝ)) =
     Finsupp.domLCongr (R := ℝ) e '' (aO s : Set (Y →₀ ℝ)) := by
 simp only [aO,Finset.coe_image,Finset.coe_map,Set.image_image]
 congr 1
 funext y
 exact (Od e y).symm
lemma Nz (e : Y ≃ Z) (s : Finset Y) :
   cE (s.map e.toEmbedding) = Finsupp.domLCongr (R := ℝ) e '' cE s := by
 unfold cE
 rw [wJ]
 have hh : convexHull ℝ (Finsupp.domLCongr (R := ℝ) e '' (aO s : Set (Y →₀ ℝ))) =
     (xT e).toAffineIsometryEquiv.toAffineIsometry ''
       convexHull ℝ (aO s : Set (Y →₀ ℝ)) :=
   ((Finsupp.domLCongr (R := ℝ) e).toLinearMap.image_convexHull _).symm
 rw [hh]
 exact (xT e).toAffineIsometryEquiv.toAffineIsometry.intrinsicInterior_image _
def eW {n : ℕ} (e : Y ≃ Z) (s : Finset Y) (hs : s.card=n+1) :
   Equiv.Perm (Fin (n+1)) :=
 ((bR s hs).trans (Finset.equivMap e.toEmbedding s)).trans
   (bR (s.map e.toEmbedding) (by simpa using hs)).symm
omit [DecidableEq Y] [DecidableEq Z] in
lemma mJ {n : ℕ} (e : Y ≃ Z) (s : Finset Y) (hs : s.card=n+1)
   (i : Fin (n+1)) :
   (bR (s.map e.toEmbedding) (by simpa using hs)
     (eW e s hs i)).val = e (bR s hs i).val := by
 simp [eW]
omit [DecidableEq Y] [DecidableEq Z] in
lemma Ih {n : ℕ} (e : Y ≃ Z) (s : Finset Y) (hs : s.card=n+1)
   (p : Y →₀ ℝ) :
   bZ (s.map e.toEmbedding) (by simpa using hs) (Finsupp.domLCongr (R := ℝ) e p) =
     d9 (eW e s hs) (bZ s hs p) := by
 ext j
 obtain ⟨i,rfl⟩ := (eW e s hs).surjective j
 change p (e.symm (bR (s.map e.toEmbedding) _ (eW e s hs i)).val) =
   p (bR s hs ((eW e s hs).symm (eW e s hs i))).val
 rw [mJ,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
omit [DecidableEq Y] [DecidableEq Z] in
lemma QD {n : ℕ} (e : Y ≃ Z) (s : Finset Y) (hs : s.card=n+1)
   (Γ : SimpleGraph Y) (Δ : SimpleGraph Z)
   (he : ∀ u v,Δ.Adj (e u) (e v) ↔ Γ.Adj u v) :
   iO Δ (s.map e.toEmbedding) (by simpa using hs) =
     (eW e s hs).simpleGraph (iO Γ s hs) := by
 ext a b
 obtain ⟨u,rfl⟩ := (eW e s hs).surjective a
 obtain ⟨v,rfl⟩ := (eW e s hs).surjective b
 change Δ.Adj (bR (s.map e.toEmbedding) _ (eW e s hs u)).val
   (bR (s.map e.toEmbedding) _ (eW e s hs v)).val ↔
   Γ.Adj (bR s hs ((eW e s hs).symm (eW e s hs u))).val
     (bR s hs ((eW e s hs).symm (eW e s hs v))).val
 rw [mJ,mJ,
   Equiv.symm_apply_apply,Equiv.symm_apply_apply]
 exact he _ _
omit [DecidableEq Z] in
lemma EZ {n : ℕ} (e : Y ≃ Z) (s : Finset Y) (hs : s.card=n+1)
   (Γ : SimpleGraph Y) (Δ : SimpleGraph Z)
   (he : ∀ u v,Δ.Adj (e u) (e v) ↔ Γ.Adj u v) (j : ℕ)
   (Q : Set (Y →₀ ℝ)) (hQ : Q⊆convexHull ℝ (aO s : Set (Y →₀ ℝ))) :
   eo (iO Δ (s.map e.toEmbedding) (by simpa using hs)) j
     (bZ (s.map e.toEmbedding) (by simpa using hs) '' (Finsupp.domLCongr (R := ℝ) e '' Q)) =
     eo (iO Γ s hs) j (bZ s hs '' Q) := by
 rw [QD e s hs Γ Δ he,Set.image_image]
 have hi : (fun p => bZ (s.map e.toEmbedding) (by simpa using hs)
     (Finsupp.domLCongr (R := ℝ) e p)) =
     (fun p => d9 (eW e s hs) (bZ s hs p)) :=
   funext (Ih e s hs)
 rw [hi,← Set.image_image]
 apply Rz
 rintro _ ⟨p,hp,rfl⟩
 exact lB s hs (hQ hp)
end
open Finset Set
open scoped Pointwise Classical
variable {H Y : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
variable (K : PreAbstractSimplicialComplex Y) (n : ℕ)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
lemma vP (h : H) (s : Finset Y) :
   h • s=s.map (MulAction.toPerm h).toEmbedding := by
 ext y
 simp only [Finset.mem_smul_finset,Finset.mem_map]
 rfl
abbrev gR : MulAction H (aP K n) where
 smul h σ := ⟨h • σ.val,by rw [vP]; exact hact h σ.val σ.property.1,
   by simpa only [Finset.card_smul_finset] using σ.property.2⟩
 one_smul σ := Subtype.ext (one_smul H σ.val)
 mul_smul h k σ := Subtype.ext (mul_smul h k σ.val)
lemma wM (σ : aP K n) :
   letI := gR K n hact
   MulAction.stabilizer H σ=MulAction.stabilizer H σ.val := by
 let := gR K n hact
 ext h
 change (h • σ=σ) ↔ h • σ.val=σ.val
 exact ⟨fun he => congrArg Subtype.val he,fun he => Subtype.ext he⟩
lemma gJ [IsCancelSMul H Y] (σ : aP K n) :
   letI := gR K n hact
   Finite (MulAction.stabilizer H σ) := by
 let := gR K n hact
 rw [wM K n hact]
 obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [σ.property.2]; omega : 0<σ.val.card)
 let f : MulAction.stabilizer H σ.val → σ.val := fun h => ⟨h.val • v,by
   have hh := Finset.smul_mem_smul_finset (a := h.val) hv
   rw [h.property] at hh
   exact hh⟩
 apply Finite.of_injective f
 intro h k he
 exact Subtype.ext (IsCancelSMul.right_cancel h.val k.val v (congrArg Subtype.val he))
end Sparse
namespace Sparse.g8
section
open scoped BigOperators Pointwise ENNReal
variable {H T : Type*} [Group H] [MulAction H T]
def representative (a : T) (b : MulAction.orbit H a) : H := b.property.choose
@[simp] lemma uY (a : T) (b : MulAction.orbit H a) :
   representative a b • a = b.val := b.property.choose_spec
def BL (a : T) : MulAction.orbit H a × MulAction.stabilizer H a ≃ H where
 toFun p := representative a p.1 * p.2.val
 invFun h := (⟨h • a,⟨h,rfl⟩⟩,⟨(representative a ⟨h • a,⟨h,rfl⟩⟩)⁻¹*h,by
   rw [MulAction.mem_stabilizer_iff,mul_smul]
   exact (eq_inv_smul_iff.mpr (uY a ⟨h • a,⟨h,rfl⟩⟩)).symm⟩)
 left_inv p := by
   have he : (representative a p.1 * p.2.val) • a = p.1.val := by
     rw [mul_smul, p.2.property,uY]
   apply Prod.ext
   · exact Subtype.ext he
   · apply Subtype.ext
     dsimp
     have hb : (⟨(representative a p.1 * p.2.val) • a,
         ⟨representative a p.1 * p.2.val,rfl⟩⟩ : MulAction.orbit H a) = p.1 := Subtype.ext he
     rw [hb,inv_mul_cancel_left]
 right_inv h := by simp
@[simp] lemma Jh (a : T)
   (p : MulAction.orbit H a × MulAction.stabilizer H a) :
   BL a p • a = p.1.val := by
 change (representative a p.1 * p.2.val) • a = _
 rw [mul_smul,p.2.property,uY]
lemma NR (a : T) [Finite (MulAction.stabilizer H a)]
   (f : T → ℝ≥0∞) :
   (∑' h : H, f (h • a)) =
     (Nat.card (MulAction.stabilizer H a) : ℝ≥0∞) *
       ∑' b : MulAction.orbit H a, f b.val := by
 let := Fintype.ofFinite (MulAction.stabilizer H a)
 rw [← (BL (H := H) a).tsum_eq (fun h => f (h • a))]
 simp only [Jh]
 rw [ENNReal.tsum_prod (f := fun (b : MulAction.orbit H a) (_ : MulAction.stabilizer H a) => f b.val)]
 simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
 rw [ENNReal.tsum_mul_left,Nat.card_eq_fintype_card]
lemma Qc (a : T) [Finite (MulAction.stabilizer H a)]
   (f : T → ℝ≥0∞) :
   (Nat.card (MulAction.stabilizer H a) : ℝ≥0∞)⁻¹ * (∑' h : H, f (h • a)) =
     ∑' b : MulAction.orbit H a, f b.val := by
 rw [NR,← mul_assoc]
 have hn : Nat.card (MulAction.stabilizer H a) ≠ 0 := Nat.card_pos.ne'
 rw [ENNReal.inv_mul_cancel (by exact_mod_cast hn) (by simp),one_mul]
lemma Ej (a : T) [Finite (MulAction.stabilizer H a)]
   (f : T → ℝ≥0∞) :
   (Nat.card (MulAction.stabilizer H a) : ℝ≥0∞)⁻¹ * (∑' h : H, f (h⁻¹ • a)) =
     ∑' b : MulAction.orbit H a, f b.val := by
 have he : (∑' h : H, f (h⁻¹ • a)) = ∑' h : H, f (h • a) :=
   (Equiv.inv H).tsum_eq (fun h => f (h • a))
 rw [he]
 exact Qc a f
lemma Oe (f : T → ℝ≥0∞)
   [∀ a : T, Finite (MulAction.stabilizer H a)] :
   (∑' o : MulAction.orbitRel.Quotient H T,
     (Nat.card (MulAction.stabilizer H o.out) : ℝ≥0∞)⁻¹ *
       ∑' h : H, f (h⁻¹ • o.out)) = ∑' a : T, f a := by
 simp only [Ej]
 rw [← ENNReal.tsum_sigma]
 exact (MulAction.selfEquivSigmaOrbits H T).symm.tsum_eq f
end
section
open MeasureTheory Set
open scoped ENNReal
variable {H T X : Type*} [Group H] [MulAction H T] [MulAction H X]
 [Countable H] [Countable T] [MeasurableSpace X]
def kH (B : Set X) (f : T → X → ℝ≥0∞) (a : T) (h : H) (x : X) : ℝ≥0∞ :=
 B.indicator (f (h⁻¹ • a)) (h⁻¹ • x)
omit [Countable H] [Countable T] in
lemma JL (μ : Measure X)
   (hμ : ∀ h : H,MeasurePreserving (fun x : X => h • x) μ μ)
   (B : Set X) (hB : MeasurableSet B) (f : T → X → ℝ≥0∞)
   (hf : ∀ a,Measurable (f a)) (a : T) (h : H) :
   Measurable (kH B f a h) :=
 ((hf (h⁻¹ • a)).indicator hB).comp (hμ h⁻¹).measurable
omit [Countable H] [Countable T] in
lemma LL (μ : Measure X)
   (hμ : ∀ h : H,MeasurePreserving (fun x : X => h • x) μ μ)
   (B : Set X) (hB : MeasurableSet B) (f : T → X → ℝ≥0∞)
   (hf : ∀ a,Measurable (f a)) (a : T) (h : H) :
   (∫⁻ x,kH B f a h x ∂μ) = ∫⁻ x in B,f (h⁻¹ • a) x ∂μ := by
 unfold kH
 rw [(hμ h⁻¹).lintegral_comp ((hf _).indicator hB), lintegral_indicator hB]
lemma C7 (μ : Measure X)
   (hμ : ∀ h : H,MeasurePreserving (fun x : X => h • x) μ μ)
   (B : Set X) (hB : MeasurableSet B) (f : T → X → ℝ≥0∞)
   (hf : ∀ a,Measurable (f a))
   [∀ a : T, Finite (MulAction.stabilizer H a)] :
   (∑' o : MulAction.orbitRel.Quotient H T,
     (Nat.card (MulAction.stabilizer H o.out) : ℝ≥0∞)⁻¹ *
       ∫⁻ x,∑' h : H,kH B f o.out h x ∂μ) =
     ∫⁻ x in B,∑' a : T,f a x ∂μ := by
 calc
   _ = ∑' o : MulAction.orbitRel.Quotient H T,
     (Nat.card (MulAction.stabilizer H o.out) : ℝ≥0∞)⁻¹ *
       ∑' h : H,∫⁻ x in B,f (h⁻¹ • o.out) x ∂μ := by
         apply tsum_congr
         intro o
         congr 1
         rw [lintegral_tsum (fun h => (JL μ hμ B hB f hf o.out h).aemeasurable)]
         exact tsum_congr (fun h => LL μ hμ B hB f hf o.out h)
   _ = ∑' a : T,∫⁻ x in B,f a x ∂μ := Oe (fun a => ∫⁻ x in B,f a x ∂μ)
   _ = _ := (lintegral_tsum (fun a => (hf a).aemeasurable)).symm
end
open Set Finset MeasureTheory
open scoped Pointwise ENNReal Classical
variable {H T : Type*} [Group H] [MulAction H T]
variable [Finite (MulAction.orbitRel.Quotient H T)]
def k5 : Finset T :=
 letI := Fintype.ofFinite (MulAction.orbitRel.Quotient H T)
 (Finset.univ : Finset (MulAction.orbitRel.Quotient H T)).image Quotient.out
lemma W0 (f : T → ℝ≥0∞) :
   (∑ a∈ k5 (H := H) (T := T), f a) =
     ∑' o : MulAction.orbitRel.Quotient H T,f o.out := by
 let := Fintype.ofFinite (MulAction.orbitRel.Quotient H T)
 rw [tsum_fintype]
 exact Finset.sum_image (fun a _ b _ h => Quotient.out_injective h)
end Sparse.g8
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
lemma BZ {E A : Type*} [MeasurableSpace E] [Countable A]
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
 apply (Pz μ P Z _ _ (MeasurableSet.iUnion hU)).trans
 apply add_le_add_right
 rw [Set.inter_iUnion]
 exact measure_iUnion_le _
lemma Jp {E : Type*} [MeasurableSpace E] (μ : Measure E)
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
lemma DZ {I I' M N ε : ℝ≥0∞}
   (hI : I<∞) (hmin : I≤I'+ε) (hgain : I'+M≤I+N) : M≤N+ε := by
 have hh : I+M≤I+(N+ε) := by
   calc
     I+M ≤ (I'+ε)+M := add_le_add_left hmin M
     _ = (I'+M)+ε := by ac_rfl
     _ ≤ (I+N)+ε := add_le_add_left hgain ε
     _ = I+(N+ε) := by ac_rfl
 exact (ENNReal.add_le_add_iff_left hI.ne).mp hh
lemma Gq {X T : Type*} [MeasurableSpace X]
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
lemma Er {I I' : ℝ≥0∞} {ε : ℝ}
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
local instance : MulAction H (aP K n) := gR K n hact.out
omit hact in
lemma Vr (Q : aF.cW (H := H) (X := X)
   (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)) (h : H) (x : X) :
   Q.P.val (h • x)= aF.push h '' Q.P.val x := by
 apply Set.Subset.antisymm
 · intro p hp
   refine ⟨aF.push h⁻¹ p,?_,?_⟩
   · simpa only [inv_smul_smul] using Q.je h⁻¹ (h • x) p hp
   · simpa only [inv_inv] using aF.qB h⁻¹ p
 · rintro _ ⟨p,hp,rfl⟩
   exact Q.je h x p hp
def aZ (Γ : SimpleGraph Y)
   (Q : aF.cW (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (j : ℕ) (W : Set (Y →₀ ℝ)) (x : X) : ℝ≥0∞ :=
 eo (iO Γ σ.val σ.property.2) j
   (bZ σ.val σ.property.2 '' (Q.P.val x ∩ (cE σ.val ∩ W)))
omit hact in
lemma oX (Γ : SimpleGraph Y)
   (Q : aF.cW (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (j : ℕ) (W : Set (Y →₀ ℝ)) :
   IsLocallyConstant (aZ Γ Q σ j W) :=
 Q.P.u7 _ _ (aO σ.val) ⟨σ.val,σ.property.1,rfl⟩
   _ (Set.inter_subset_left.trans intrinsicInterior_subset) j
include hact in
lemma FH (Γ : SimpleGraph Y)
   (hΓ : ∀ (h : H) u v,Γ.Adj (h • u) (h • v) ↔ Γ.Adj u v)
   (Q : aF.cW (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (j : ℕ) (W : Set (Y →₀ ℝ)) (h : H) (x : X) :
   aZ Γ Q (h • σ) j (aF.push h '' W) (h • x) =
     aZ Γ Q σ j W x := by
 have hi : cE (h • σ).val= aF.push h '' cE σ.val := by
   change cE (h • σ.val)=_
   rw [vP]
   exact Nz (MulAction.toPerm h) σ.val
 have he : Q.P.val (h • x) ∩ (cE (h • σ).val ∩ aF.push h '' W) =
     aF.push h '' (Q.P.val x ∩ (cE σ.val ∩ W)) := by
   rw [Vr Q h x,hi,Set.image_inter (aF.push h).injective,
     Set.image_inter (aF.push h).injective]
 unfold aZ
 rw [he]
 change eo (iO Γ (h • σ.val) _) j
   (bZ (h • σ.val) _ ''
     (aF.push h '' (Q.P.val x ∩ (cE σ.val ∩ W)))) = _
 simpa only [← vP,aF.push] using EZ (MulAction.toPerm h) σ.val σ.property.2 Γ Γ
   (hΓ h) j _ (fun _ hp => intrinsicInterior_subset hp.2.1)
end
section
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)]
local instance : MulAction H (aP K n) := gR K n hact.out
omit hact in
lemma gX (Γ : SimpleGraph Y)
   (Q : aF.cW (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (j : ℕ) (W : Set (Y →₀ ℝ)) (x : X) :
   aZ Γ Q σ j W x =
     nF (iO Γ σ.val σ.property.2) σ.val σ.property.2 j
       ((Q.P.val x ∩ cE σ.val) ∩ W) := by
 rw [vq _ _ _ _ _
   (fun p hp => g5 σ.val hp.1.2),Set.inter_assoc]
 rfl
omit hact in
lemma Md (Γ : SimpleGraph Y)
   (Q : aF.cW (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (j : ℕ) (x : X) :
   aZ Γ Q σ j ∅ x=0 := by
 rw [gX]
 simp
def b9 (B : Set X) (W : Set (Y →₀ ℝ)) (h : H) (x : X) : Set (Y →₀ ℝ) :=
 if h⁻¹ • x∈B then aF.push h '' W else ∅
include hact in
lemma CZ (Γ : SimpleGraph Y)
   (hΓ : ∀ (h : H) u v,Γ.Adj (h • u) (h • v) ↔ Γ.Adj u v)
   (Q : aF.cW (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (j : ℕ) (B : Set X) (W : Set (Y →₀ ℝ)) (h : H) (x : X) :
   aZ Γ Q σ j (b9 B W h x) x =
     g8.kH B (fun σ x => aZ Γ Q σ j W x) σ h x := by
 by_cases hx : h⁻¹ • x∈B
 · simp only [b9,hx,if_pos,g8.kH,Set.indicator_of_mem hx]
   simpa only [smul_inv_smul] using
     FH Γ hΓ Q (h⁻¹ • σ) j W h (h⁻¹ • x)
 · simp only [b9,hx,g8.kH,Set.indicator_of_notMem hx]
   exact Md Γ Q σ j x
omit hact in
lemma zK [Countable H] (Γ : SimpleGraph Y)
   (P Z Z' : aF.cW (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (j : ℕ) (B : Set X) (U S : Set (Y →₀ ℝ)) (x : X)
   (hU : ∀ h : H, @MeasurableSet _ (borel (Y →₀ ℝ)) (b9 B U h x))
   (hd : Pairwise (fun h k : H => Disjoint (b9 B U h x) (b9 B U k x)))
   (hnew : Z'.P.val x = (Z.P.val x \ ⋃ h : H,b9 B U h x) ∪
     (P.P.val x ∩ ⋃ h : H,b9 B S h x)) :
   mC Γ Z' σ j x + ∑' h : H,aZ Γ Z σ j (b9 B U h x) x ≤
     mC Γ Z σ j x + ∑' h : H,aZ Γ P σ j (b9 B S h x) x := by
 let : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
 simp only [wL,gX]
 have he : Z'.P.val x ∩ cE σ.val =
     ((Z.P.val x ∩ cE σ.val) \ ⋃ h : H,b9 B U h x) ∪
     ((P.P.val x ∩ cE σ.val) ∩ ⋃ h : H,b9 B S h x) := by
   rw [hnew]
   ext p
   simp only [Set.mem_inter_iff,Set.mem_union,Set.mem_sdiff]
   tauto
 rw [he]
 exact BZ _ _ _ _ _ hU hd
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [Countable H] [Countable Y] [IsCancelSMul H Y]
 [TopologicalSpace X] [MulAction H X] [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)]
local instance : MulAction H (aP K n) := gR K n hact.out
local instance : Countable (aP K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : aP K n) : Finite (MulAction.stabilizer H σ) :=
 gJ K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (aP K n))]
lemma qu (Γ : SimpleGraph Y)
   (Q : aF.cW (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (μ : Measure X) (hμ : ∀ h : H,MeasurePreserving (fun x : X => h • x) μ μ)
   (j : ℕ) (B : Set X) (hB : MeasurableSet B) (W : Set (Y →₀ ℝ)) :
   (∑ σ∈ g8.k5 (H := H) (T := aP K n),
     (Nat.card (MulAction.stabilizer H σ.val) : ℝ≥0∞)⁻¹ *
       ∫⁻ x,∑' h : H,g8.kH B
         (fun σ x => aZ Γ Q σ j W x) σ h x ∂μ) =
     ∫⁻ x in B,∑' σ : aP K n,aZ Γ Q σ j W x ∂μ := by
 have hs (σ : aP K n) : MulAction.stabilizer H σ.val=MulAction.stabilizer H σ :=
   (wM K n hact.out σ).symm
 simp_rw [hs]
 rw [g8.W0]
 exact g8.C7 μ hμ B hB _
   (fun σ => (oX Γ Q σ j W).continuous.measurable)
lemma Fe (Γ : SimpleGraph Y)
   (hΓ : ∀ (h : H) u v,Γ.Adj (h • u) (h • v) ↔ Γ.Adj u v)
   (P Z Z' : aF.cW (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (μ : Measure X) (hμ : ∀ h : H,MeasurePreserving (fun x : X => h • x) μ μ)
   (j : ℕ) (B : Set X) (hB : MeasurableSet B) (U S : Set (Y →₀ ℝ))
   (hU : ∀ (x : X) (h : H), @MeasurableSet _ (borel (Y →₀ ℝ)) (b9 B U h x))
   (hd : ∀ x, Pairwise (fun h k : H => Disjoint (b9 B U h x) (b9 B U k x)))
   (hnew : ∀ x,Z'.P.val x = (Z.P.val x \ ⋃ h : H,b9 B U h x) ∪
     (P.P.val x ∩ ⋃ h : H,b9 B S h x)) :
   ju Γ μ (g8.k5 (H := H) (T := aP K n)) Z' j +
       (∫⁻ x in B,∑' σ : aP K n,aZ Γ Z σ j U x ∂μ) ≤
     ju Γ μ (g8.k5 (H := H) (T := aP K n)) Z j +
       (∫⁻ x in B,∑' σ : aP K n,aZ Γ P σ j S x ∂μ) := by
 have hg := Gq μ (g8.k5 (H := H) (T := aP K n))
   (fun σ => (Nat.card (MulAction.stabilizer H σ.val) : ℝ≥0∞)⁻¹)
   (fun σ x => mC Γ Z σ j x) (fun σ x => mC Γ Z' σ j x)
   (fun σ x => ∑' h : H,g8.kH B
     (fun σ x => aZ Γ Z σ j U x) σ h x)
   (fun σ x => ∑' h : H,g8.kH B
     (fun σ x => aZ Γ P σ j S x) σ h x)
   (fun σ _ => (j7 Γ Z' σ j).continuous.measurable)
   (fun σ _ => (j7 Γ Z σ j).continuous.measurable)
   (fun σ _ x => by
     simp_rw [← CZ Γ hΓ]
     exact zK Γ P Z Z' σ j B U S x (hU x) (hd x) (hnew x))
 rw [qu Γ Z μ hμ j B hB U,
   qu Γ P μ hμ j B hB S] at hg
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
lemma LZ (f : ℝ → ℝ≥0∞) (hf : Measurable f)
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
def Br (Q : Set (ℝ × F)) (a c t : ℝ) : Set F :=
 {z | ((t - c) / a, z) ∈ Q}
lemma wX {Q : Set (ℝ × F)} (hQ : MeasurableSet Q) (a c : ℝ) :
   Measurable (fun t : ℝ => ν (Br Q a c t)) := by
 exact (measurable_measure_prodMk_left hQ).comp ((measurable_id.sub_const c).div_const a)
lemma Oq {Q : Set (ℝ × F)} (hQ : MeasurableSet Q)
   {a : ℝ} (ha : 0 < a) (c r b : ℝ) :
   (∫⁻ t in Ioo r b, ν (Br Q a c t)) =
     ENNReal.ofReal a * (volume.prod ν)
       (Q ∩ {p | r < a * p.1 + c ∧ a * p.1 + c < b}) := by
 classical
 let g : ℝ → ℝ≥0∞ := (Ioo r b).indicator (fun t => ν (Br Q a c t))
 have hg : Measurable g := (wX ν hQ a c).indicator measurableSet_Ioo
 have hs : MeasurableSet (Q ∩ {p : ℝ × F | r < a * p.1 + c ∧ a * p.1 + c < b}) := by
   exact hQ.inter ((measurableSet_lt measurable_const
     ((measurable_fst.const_mul a).add_const c)).inter
     (measurableSet_lt ((measurable_fst.const_mul a).add_const c) measurable_const))
 rw [← lintegral_indicator measurableSet_Ioo]
 change (∫⁻ t, g t) = _
 rw [LZ g hg (ne_of_gt ha) c, abs_of_pos ha, Measure.prod_apply hs]
 congr 1
 apply lintegral_congr
 intro s
 have he : (a * s + c - c) / a = s := by field_simp; ring
 by_cases h : r < a * s + c ∧ a * s + c < b
 · have hset : Prod.mk s ⁻¹' (Q ∩ {p : ℝ × F | r < a * p.1 + c ∧ a * p.1 + c < b}) =
       {z | (s,z) ∈ Q} := by ext z; simp [h]
   have hmem : a * s + c ∈ Ioo r b := h
   simp only [g, Set.indicator_of_mem hmem, Br, he, hset]
 · have hset : Prod.mk s ⁻¹' (Q ∩ {p : ℝ × F | r < a * p.1 + c ∧ a * p.1 + c < b}) = ∅ := by
     ext z; simp [h]
   have hmem : a * s + c ∉ Ioo r b := h
   simp only [g, Set.indicator_of_notMem hmem, hset, measure_empty]
end Product
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open scoped InnerProductSpace
noncomputable def Rr (u : E) (hu : ‖u‖ = 1) :
   WithLp 2 (ℝ × (ℝ ∙ u)ᗮ) ≃ₗᵢ[ℝ] E :=
 (LinearIsometryEquiv.withLpProdCongr 2
   (LinearIsometryEquiv.toSpanUnitSingleton u hu)
   (LinearIsometryEquiv.refl ℝ (ℝ ∙ u)ᗮ)).trans
   (ℝ ∙ u).orthogonalDecomposition.symm
lemma CQ (u : E) (hu : ‖u‖ = 1) :
   MeasurePreserving (fun p : ℝ × (ℝ ∙ u)ᗮ => p.1 • u + (p.2 : E))
     (volume.prod volume) volume := by
 have h := (Rr u hu).measurePreserving.comp
   (WithLp.volume_preserving_toLp ℝ (ℝ ∙ u)ᗮ)
 convert! h using 1
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma IU (u : E) (hu : ‖u‖ = 1) (p : ℝ × (ℝ ∙ u)ᗮ) :
   ⟪u, p.1 • u + (p.2 : E)⟫_ℝ = p.1 := by
 rw [inner_add_right, inner_smul_right,
   Submodule.mem_orthogonal_singleton_iff_inner_right.mp p.2.property,
   real_inner_self_eq_norm_sq, hu]
 ring
noncomputable def qK (Q : Set E) (u : E) (a c t : ℝ) : ℝ≥0∞ :=
 volume {z : (ℝ ∙ u)ᗮ | ((t - c) / a) • u + (z : E) ∈ Q}
lemma Ly {Q : Set E} (hQ : MeasurableSet Q)
   (u : E) (hu : ‖u‖ = 1) {a : ℝ} (ha : 0 < a) (c r b : ℝ) :
   (∫⁻ t in Ioo r b, qK Q u a c t) =
     ENNReal.ofReal a * volume
       (Q ∩ {p | r < a * ⟪u, p⟫_ℝ + c ∧ a * ⟪u, p⟫_ℝ + c < b}) := by
 let φ : ℝ × (ℝ ∙ u)ᗮ → E := fun p => p.1 • u + (p.2 : E)
 have hφ : MeasurePreserving φ (volume.prod volume) volume := CQ u hu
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
     IU u hu p]
 calc
   _ = ENNReal.ofReal a * (volume.prod volume)
       ((φ ⁻¹' Q) ∩ {p | r < a * p.1 + c ∧ a * p.1 + c < b}) :=
     Oq volume (hφ.measurable hQ) ha c r b
   _ = _ := by rw [← hpre, hφ.measure_preimage hset.nullMeasurableSet]
lemma Gk {Q : Set E} (hQ : MeasurableSet Q)
   (u : E) (hu : ‖u‖ = 1) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (c r b : ℝ) :
   (∫⁻ t in Ioo r b, qK Q u a c t) ≤
     volume (Q ∩ {p | a * ⟪u, p⟫_ℝ + c ≤ b}) := by
 rw [Ly hQ u hu ha]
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
lemma Qm (u : E) (hu : ‖u‖ = 1) :
   Module.finrank ℝ (ℝ ∙ u)ᗮ = Module.finrank ℝ E - 1 := by
 have hne : u ≠ 0 := by intro h; simp [h] at hu
 have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
 rw [finrank_span_singleton hne] at h
 omega
lemma tO (Q : Set E) (u : E) (hu : ‖u‖ = 1)
   {a : ℝ} (ha : a ≠ 0) (c t : ℝ) :
   qK Q u a c t =
     μHE[Module.finrank ℝ E - 1] (Q ∩ {p | a * ⟪u,p⟫_ℝ + c = t}) := by
 let φ : (ℝ ∙ u)ᗮ → E := fun z => ((t-c)/a) • u + (z : E)
 have hφ : Isometry φ := (isometry_add_left (((t-c)/a) • u)).comp isometry_subtype_coe
 have himage : φ '' {z | φ z ∈ Q} = Q ∩ {p | a * ⟪u,p⟫_ℝ+c=t} := by
   ext p
   constructor
   · rintro ⟨z,hz,rfl⟩
     refine ⟨hz,?_⟩
     dsimp [φ]
     rw [IU u hu (((t-c)/a),z)]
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
 rw [← Qm u hu,InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
 rfl
lemma Ac {Q : Set E} (hQ : MeasurableSet Q)
   (u : E) (hu : ‖u‖ = 1) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (c r b : ℝ) :
   (∫⁻ t in Ioo r b, μHE[Module.finrank ℝ E - 1]
     (Q ∩ {p | a * ⟪u,p⟫_ℝ+c=t})) ≤
     μHE[Module.finrank ℝ E] (Q ∩ {p | a * ⟪u,p⟫_ℝ+c ≤ b}) := by
 simp_rw [← tO Q u hu ha.ne',
   InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
 exact Gk hQ u hu ha ha1 c r b
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma Cr (Q : Set E) (d : ℕ) (c r b : ℝ) :
   (∫⁻ t in Ioo r b, μHE[d] (Q ∩ { _p : E | c=t})) = 0 := by
 apply lintegral_eq_zero_of_ae_eq_zero
 filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne c)] with t ht
 have he : { _p : E | c=t} = ∅ := by ext p; simp [Ne.symm ht]
 simp only [he,inter_empty,measure_empty,Pi.zero_apply]
lemma xP {Q : Set E} (hQ : MeasurableSet Q)
   (g : E) (hg : ‖g‖ ≤ 1) (c r b : ℝ) :
   (∫⁻ t in Ioo r b, μHE[Module.finrank ℝ E - 1]
     (Q ∩ {p | ⟪g,p⟫_ℝ+c=t})) ≤
     μHE[Module.finrank ℝ E] (Q ∩ {p | ⟪g,p⟫_ℝ+c ≤ b}) := by
 by_cases hzero : g = 0
 · subst g
   simp only [inner_zero_left,zero_add]
   rw [Cr]
   exact bot_le
 · let u := (‖g‖⁻¹ : ℝ) • g
   have ha : 0 < ‖g‖ := norm_pos_iff.mpr hzero
   have hu : ‖u‖ = 1 := by simp [u,norm_smul,ha.ne']
   have he (p : E) : ‖g‖ * ⟪u,p⟫_ℝ = ⟪g,p⟫_ℝ := by
     dsimp [u]
     rw [inner_smul_left]
     simp [ha.ne']
   simpa only [he] using Ac hQ u hu ha hg c r b
lemma zO {Q : Set E} (hQ : MeasurableSet Q)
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
   have hm := wX (volume : Measure (ℝ ∙ u)ᗮ)
     (hQ.preimage hφ.measurable) ‖g‖ c
   convert hm using 1
   funext t
   change _ = qK Q u ‖g‖ c t
   rw [tO Q u hu ha.ne']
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
lemma tK (e : F →ᵃⁱ[ℝ] E) (g : E) (c : ℝ) :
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
lemma BU {Q : Set F} (hQ : MeasurableSet Q)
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
 exact xP hQ g hg c r b
omit [FiniteDimensional ℝ E] in
lemma Ij {Q : Set F} (hQ : MeasurableSet Q)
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
 exact zO hQ g c
end
open MeasureTheory Set Finset
open scoped ENNReal InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [MeasurableSpace E] [BorelSpace E] in
lemma Jr (S : Submodule ℝ E) (d : ℕ)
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
lemma tB (s : Finset E) (hs : s.Nonempty) (d : ℕ)
   (hsd : s.card ≤ d+1) (hd : d ≤ Module.finrank ℝ E) :
   ∃ e : EuclideanSpace ℝ (Fin d) →ᵃⁱ[ℝ] E,
     convexHull ℝ (s : Set E) ⊆ Set.range e := by
 have hc : Fintype.card s = (s.card-1)+1 := by
   rw [Fintype.card_coe]; have := Finset.card_pos.mpr hs; omega
 have hdim := finrank_vectorSpan_range_le ℝ ((↑) : s → E) hc
 rw [Subtype.range_coe_subtype] at hdim
 obtain ⟨W,hW,hWd⟩ := Jr (vectorSpan ℝ (s : Set E)) d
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
lemma QE (s : Finset E) (d : ℕ) (hsd : s.card ≤ d+1)
   (hd : d ≤ Module.finrank ℝ E) {Q : Set E} (hQ : MeasurableSet Q)
   (hQs : Q ⊆ convexHull ℝ (s : Set E)) (f : E → ℝ) (g : E) (hg : ‖g‖ ≤ 1)
   (c : ℝ) (hf : ∀ p ∈ Q, f p=⟪g,p⟫_ℝ+c) (r b : ℝ) :
   (∫⁻ t in Ioo r b, μHE[d-1] (Q ∩ {p | f p=t})) ≤
     μHE[d] (Q ∩ {p | f p ≤ b}) := by
 by_cases hs : s.Nonempty
 · obtain ⟨e,he⟩ := tB s hs d hsd hd
   have hQr : Q ⊆ Set.range e := hQs.trans he
   have heQ : e '' (e ⁻¹' Q) = Q := Set.image_preimage_eq_of_subset hQr
   obtain ⟨g',hg',hb⟩ := tK e g c
   have hbranch : ∀ x ∈ e ⁻¹' Q, f (e x)=⟪g',x⟫_ℝ+(⟪g,e 0⟫_ℝ+c) := by
     intro x hx; rw [hf _ hx,hb]
   have hh := BU (e.continuous.measurable hQ)
     e f g' (hg'.trans hg) (⟪g,e 0⟫_ℝ+c) hbranch r b
   simpa only [heQ,finrank_euclideanSpace_fin] using hh
 · have he : s=∅ := Finset.not_nonempty_iff_eq_empty.mp hs
   have hQe : Q=∅ := by apply Set.eq_empty_of_subset_empty; simpa [he] using hQs
   simp [hQe]
lemma qg (s : Finset E) (d : ℕ) (hsd : s.card ≤ d+1)
   (hd : d ≤ Module.finrank ℝ E) {Q : Set E} (hQ : MeasurableSet Q)
   (hQs : Q ⊆ convexHull ℝ (s : Set E)) (f : E → ℝ) (g : E)
   (c : ℝ) (hf : ∀ p ∈ Q, f p=⟪g,p⟫_ℝ+c) :
   Measurable (fun t : ℝ => μHE[d-1] (Q ∩ {p | f p=t})) := by
 by_cases hs : s.Nonempty
 · obtain ⟨e,he⟩ := tB s hs d hsd hd
   have hQr : Q ⊆ Set.range e := hQs.trans he
   have heQ : e '' (e ⁻¹' Q) = Q := Set.image_preimage_eq_of_subset hQr
   obtain ⟨g',_,hb⟩ := tK e g c
   have hbranch : ∀ x ∈ e ⁻¹' Q, f (e x)=⟪g',x⟫_ℝ+(⟪g,e 0⟫_ℝ+c) := by
     intro x hx; rw [hf _ hx,hb]
   have hh := Ij (e.continuous.measurable hQ)
     e f g' (⟪g,e 0⟫_ℝ+c) hbranch
   simpa only [heQ,finrank_euclideanSpace_fin] using hh
 · have he : s=∅ := Finset.not_nonempty_iff_eq_empty.mp hs
   have hQe : Q=∅ := by apply Set.eq_empty_of_subset_empty; simpa [he] using hQs
   simp only [hQe,Set.empty_inter,measure_empty]
   exact measurable_const
lemma KO {k : ℕ} (s : Fin k → Finset E) (d : ℕ)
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
     exact qg (s i) d (hs i) hd (hW i)
       ((hsub i).trans (hQs i)) f (g i) (c i) (fun p hp => hf i p (hsub i hp))
   _ ≤ ∑ i, μHE[d] (W i ∩ {p | f p ≤ b}) := by
     apply Finset.sum_le_sum
     intro i _
     exact QE (s i) d (hs i) hd (hW i)
       ((hsub i).trans (hQs i)) f (g i) (hg i) (c i) (fun p hp => hf i p (hsub i hp)) r b
   _ = _ := by
     rw [hball,measure_iUnion]
     · exact (tsum_fintype _).symm
     · intro i j hij
       exact (hdisj hij).mono inter_subset_left inter_subset_left
     · exact hm
lemma Qa {I : Type*} [Fintype I]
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
 exact KO (fun j => s (e j)) d (fun j => hs (e j)) hd
   (fun j => Q (e j)) (fun j => hQ (e j)) (fun j => hQs (e j)) f
   (fun j => g (e j)) (fun j => hg (e j)) (fun j => c (e j))
   (fun j => hf (e j)) r b
lemma TW {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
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
 exact Qa (fun a => s a.1) d (fun a => hs a.1) hd W hW
   (fun a => (hWQ a).trans (hQs a.1)) f (fun a => g a.1 a.2)
   (fun a => hg a.1 a.2) (fun a => c a.1 a.2) hbranch r b
lemma wB {k : ℕ}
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
 exact qg (s i) d (hs i) hd (hW i)
   ((hsub i).trans (hQs i)) f (g i) (c i) (fun p hp => hf i p (hsub i hp))
lemma Aa {I : Type*} [Fintype I]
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
 exact wB (fun j => s (e j)) d (fun j => hs (e j)) hd
   (fun j => Q (e j)) (fun j => hQ (e j)) (fun j => hQs (e j)) f
   (fun j => g (e j)) (fun j => c (e j)) (fun j => hf (e j))
lemma DK {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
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
 exact Aa (fun a => s a.1) d (fun a => hs a.1) hd W hW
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
lemma G7 {n : ℕ} (ℓ : Fin (n+1) → ℝ) (x : Fin n → ℝ) :
   ∑ i, ℓ i * jN x i = ℓ 0 + ∑ i, (ℓ i.succ-ℓ 0)*x i := by
 rw [Fin.sum_univ_succ]
 simp only [N5,O7,sub_mul,Finset.sum_sub_distrib,
   ← Finset.mul_sum]
 ring
lemma Dl {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
   (ℓ : Fin (n+1) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
   (∑ i, ℓ i * e8 T hT x i) / Real.sqrt n =
     ⟪ nW T hT ℓ,x⟫_ℝ + ℓ 0 / Real.sqrt n := by
 rw [e8,G7,add_div,Rm]
 rw [real_inner_comm]
 simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
 ring
lemma V5 {n : ℕ} (hn : 0<n)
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
   (∫⁻ t in Ioo r b, jB T hT (d-1) ((⋃ i,Q i) ∩ {p | f p=t})) ≤
     jB T hT d ((⋃ i,Q i) ∩ {p | f p≤b}) := by
 classical
 let s' i := (s i).image (gQ T hT)
 let Q' i := e8 T hT ⁻¹' Q i
 have hQs' (i : I) : Q' i ⊆ convexHull ℝ (s' i : Set (EuclideanSpace ℝ (Fin n))) := by
   have hh := Set.preimage_mono (f := e8 T hT) (hQs i)
   rw [oG T hT (s i) (hplane i)] at hh
   simpa only [s',Finset.coe_image] using hh
 have hh := TW s' d (fun i => (Finset.card_image_le).trans (hs i))
   (by simpa only [finrank_euclideanSpace_fin] using hd) Q'
   (fun i => (hQ i).preimage (tw T hT).measurable) hQs'
   (fun i j => nW T hT (ℓ i j))
   (fun i j => KY hn T hT (ℓ i j) (hℓ i j))
   (fun i j => ℓ i j 0 / Real.sqrt n) (f ∘ e8 T hT)
   (fun i p hp => by
     rw [Function.comp_apply,hf i _ hp]
     congr 1
     funext j
     exact Dl T hT (ℓ i j) p) r b
 simpa only [jB,Set.preimage_inter,Set.preimage_iUnion,Set.preimage_ofPred_eq,
   Function.comp_apply,Q'] using hh
lemma tM {n : ℕ}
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
   Measurable (fun t => jB T hT (d-1) ((⋃ i,Q i) ∩ {p | f p=t})) := by
 classical
 let s' i := (s i).image (gQ T hT)
 let Q' i := e8 T hT ⁻¹' Q i
 have hQs' (i : I) : Q' i ⊆ convexHull ℝ (s' i : Set (EuclideanSpace ℝ (Fin n))) := by
   have hh := Set.preimage_mono (f := e8 T hT) (hQs i)
   rw [oG T hT (s i) (hplane i)] at hh
   simpa only [s',Finset.coe_image] using hh
 have hh := DK s' d (fun i => (Finset.card_image_le).trans (hs i))
   (by simpa only [finrank_euclideanSpace_fin] using hd) Q'
   (fun i => (hQ i).preimage (tw T hT).measurable) hQs'
   (fun i j => nW T hT (ℓ i j))
   (fun i j => ℓ i j 0 / Real.sqrt n) (f ∘ e8 T hT)
   (fun i p hp => by
     rw [Function.comp_apply,hf i _ hp]
     congr 1
     funext j
     exact Dl T hT (ℓ i j) p)
 simpa only [jB,Set.preimage_inter,Set.preimage_iUnion,Set.preimage_ofPred_eq,
   Function.comp_apply,Q'] using hh
lemma R7 {n : ℕ} (hn : 0<n)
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
   (∫⁻ t in Ioo r b, eo Γ (d-1) ((⋃ i,Q i) ∩ {p | f p=t})) ≤
     eo Γ d ((⋃ i,Q i) ∩ {p | f p≤b}) := by
 classical
 have hm (T : SpanningTree Γ) := tM T.val T.property.2
   s d hs hd hplane Q hQ hQs ℓ f hf
 simp only [eo,div_eq_mul_inv]
 rw [lintegral_mul_const _ (Finset.measurable_sum _ (fun T _ => hm T)),
   lintegral_finsetSum _ (fun T _ => hm T)]
 apply mul_le_mul_left
 apply Finset.sum_le_sum
 intro T _
 exact V5 hn T.val T.property.2 s d hs hd hplane Q hQ hQs ℓ
   (fun i j u v huv => hℓ i j u v (T.property.1 huv)) f hf r b
lemma Dh {n : ℕ}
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
   Measurable (fun t => eo Γ (d-1) ((⋃ i,Q i) ∩ {p | f p=t})) := by
 classical
 unfold eo
 apply Measurable.div_const
 exact Finset.measurable_sum _ (fun T _ => tM T.val T.property.2
   s d hs hd hplane Q hQ hQs ℓ f hf)
end
open Set Finset MeasureTheory
open scoped aE.Sparse ENNReal Classical
variable {Y : Type*} [DecidableEq Y]
lemma QY {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
   {p : Fin (n+1) → ℝ} (hp : ∀ i,0≤p i) (y : Y) : 0 ≤ dW s hs p y := by
 by_cases hy : y∈s
 · obtain ⟨i,hi⟩ := (bR s hs).surjective ⟨y,hy⟩
   have h := congrFun (jv s hs p) i
   change dW s hs p (bR s hs i).val = p i at h
   rw [hi] at h
   rw [h]
   exact hp i
 · rw [Finsupp.notMem_support_iff.mp (fun h => hy (mD s hs p h))]
omit [DecidableEq Y] in
lemma RQ {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
   (p : Fin (n+1) → ℝ) : (dW s hs p).sum (fun _ r=>r)=∑ i,p i := by
 rw [Finsupp.sum_of_support_subset _ (mD s hs p) _ (by intros; rfl)]
 rw [← (Finset.sum_attach s (fun y : Y => dW s hs p y))]
 change (∑ y : s, dW s hs p y.val) = _
 rw [← (bR s hs).sum_comp (fun y : s => dW s hs p y.val)]
 congr 1
 funext i
 exact congrFun (jv s hs p) i
def BG {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
   (p : Fin (n+1) → ℝ) (hp : p∈ e9 n) : aD Y where
 coeff := dW s hs p
 nonneg := QY s hs hp.1
 total := (RQ s hs p).trans hp.2
variable [MetricSpace Y]
def kR {n : ℕ} (s : Finset Y) (hs : s.card=n+1) (c : aD Y)
   (p : Fin (n+1) → ℝ) : ℝ :=
 if hp : p∈ e9 n then aD.rho n c (BG s hs p hp) else 0
lemma Dw {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
   (c : aD Y) (p : Fin (n+1) → ℝ) (hp : p∈ e9 n) :
   kR s hs c p = aD.rho n c (BG s hs p hp) := by
 simp only [kR,dif_pos hp]
omit [MetricSpace Y] in
lemma yI {n : ℕ} (s S : Finset Y) (hs : s.card=n+1) (hsS : s⊆S)
   (c : aD Y) (l : S→ℝ) (p : Fin (n+1) → ℝ) :
   l5 S c n l (dW s hs p) =
     (∑ i,(k4 S c l-l ⟨(bR s hs i).val,
       hsS (bR s hs i).property⟩)*p i)/Real.sqrt n := by
 rw [zV]
 have hm : ∑ y : S,((k4 S c l-l y)/Real.sqrt n)* dW s hs p y =
     ∑ y : s,((k4 S c l-l ⟨y.val,hsS y.property⟩)/Real.sqrt n)*
       dW s hs p y := by
   apply Finset.sum_bij_ne_zero (fun y _ _ => ⟨y.val,by
     by_contra hy
     have hzero := Finsupp.notMem_support_iff.mp
       (fun h => hy (mD s hs p h))
     simp [hzero] at *⟩)
   · intros; simp
   · intro a ha hna b hb hnb he
     exact Subtype.ext (congrArg (fun z : s => z.val) he)
   · intro y _ hy
     exact ⟨⟨y.val,hsS y.property⟩,by simp,by simpa using hy,rfl⟩
   · intros; rfl
 rw [hm,← (bR s hs).sum_comp]
 simp_rw [show ∀ i, dW s hs p (bR s hs i).val=p i from
   fun i=>congrFun (jv s hs p) i,
   div_mul_eq_mul_div,Finset.sum_div]
def jV {n : ℕ} (s S : Finset Y) (hs : s.card=n+1) (hsS : s⊆S)
   (c : aD Y) (l : S → ℝ) (i : Fin (n+1)) : ℝ :=
 k4 S c l-l ⟨(bR s hs i).val,
   hsS (bR s hs i).property⟩
omit [DecidableEq Y] in
lemma Nc {n : ℕ} (s S : Finset Y) (hs : s.card=n+1)
   (hsS : s⊆S) (c : aD Y) (l : S→ℝ) (hl : l∈ cV)
   (u v : Fin (n+1))
   (huv : dist (bR s hs u).val (bR s hs v).val≤1) :
   |jV s S hs hsS c l u- jV s S hs hsS c l v|≤1 := by
 have hh := (pL l hl).2
   ⟨(bR s hs v).val,hsS (bR s hs v).property⟩
   ⟨(bR s hs u).val,hsS (bR s hs u).property⟩
 unfold jV
 rw [show ∀ a b d : ℝ,(a-b)-(a-d)=d-b from by intros; ring]
 exact hh.trans (by simpa only [Subtype.dist_eq,dist_comm] using huv)
lemma IT {n : ℕ} (s S : Finset Y) (hs : s.card=n+1) (hsS : s⊆S)
   (c : aD Y) (hc : c.coeff.support⊆S)
   [Nonempty (cV : Finset (S→ℝ))]
   (p : Fin (n+1) → ℝ) (hp : p∈ e9 n) :
   kR s hs c p=Finset.univ.sup' Finset.univ_nonempty
     (fun l : (cV : Finset (S→ℝ)) =>
       (∑ i,jV s S hs hsS c l.val i*p i)/Real.sqrt n) := by
 have hpS : (BG s hs p hp).coeff.support⊆S :=
   (mD s hs p).trans hsS
 obtain ⟨l,hl,heq,hmax⟩ := kB S c (BG s hs p hp) hc hpS n
 rw [Dw s hs c p hp]
 apply le_antisymm
 · rw [heq]
   change l5 S c n l (dW s hs p)≤_
   rw [yI s S hs hsS]
   change (∑ i,jV s S hs hsS c l i*p i)/Real.sqrt n ≤ _
   exact Finset.le_sup' (fun l : (cV : Finset (S→ℝ)) =>
     (∑ i,jV s S hs hsS c l.val i*p i)/Real.sqrt n)
     (Finset.mem_univ (⟨l,hl⟩ : (cV : Finset (S→ℝ))))
 · apply Finset.sup'_le
   intro l _
   have hh := hmax l.val l.property
   change l5 S c n l.val (dW s hs p)≤_ at hh
   simpa only [yI s S hs hsS,jV] using hh
theorem Vz {n : ℕ} (hn : 0<n)
   (σ : Finset Y) (hσ : σ.card=n+1) (c : aD Y)
   (Γ : SimpleGraph (Fin (n+1)))
   (hΓ : ∀ u v, Γ.Adj u v →
     dist (bR σ hσ u).val (bR σ hσ v).val≤1)
   {I : Type*} [Fintype I]
   (s : I → Finset (Fin (n+1) → ℝ)) (d : ℕ) (hs : ∀ i,(s i).card≤d+1)
   (hd : d≤n) (hplane : ∀ i p,p∈s i → ∑ v,p v=1)
   (Q : I → Set (Fin (n+1) → ℝ)) (hQ : ∀ i,MeasurableSet (Q i))
   (hQs : ∀ i,Q i⊆convexHull ℝ (s i : Set (Fin (n+1) → ℝ)))
   (hfull : ∀ i,Q i⊆ e9 n) (r b : ℝ) :
   (∫⁻ t in Ioo r b, eo Γ (d-1) ((⋃ i,Q i) ∩ {p | kR σ hσ c p=t})) ≤
     eo Γ d ((⋃ i,Q i) ∩ {p | kR σ hσ c p≤b}) := by
 let S := σ ∪ c.coeff.support
 have hσS : σ⊆S := Finset.subset_union_left
 have hcS : c.coeff.support⊆S := Finset.subset_union_right
 obtain ⟨l,hl,-⟩ := kB S c c hcS hcS n
 let : Nonempty (cV : Finset (S→ℝ)) := ⟨⟨l,hl⟩⟩
 exact R7 hn Γ s d hs hd hplane Q hQ hQs
   (fun _ (l : (cV : Finset (S→ℝ))) => jV σ S hσ hσS c l.val)
   (fun _ l u v huv => Nc σ S hσ hσS c l.val l.property u v (hΓ u v huv))
   (kR σ hσ c) (fun i p hp => IT σ S hσ hσS c hcS p (hfull i hp)) r b
lemma F3 {n : ℕ}
   (σ : Finset Y) (hσ : σ.card=n+1) (c : aD Y)
   (Γ : SimpleGraph (Fin (n+1))) {I : Type*} [Fintype I]
   (s : I → Finset (Fin (n+1) → ℝ)) (d : ℕ) (hs : ∀ i,(s i).card≤d+1)
   (hd : d≤n) (hplane : ∀ i p,p∈s i → ∑ v,p v=1)
   (Q : I → Set (Fin (n+1) → ℝ)) (hQ : ∀ i,MeasurableSet (Q i))
   (hQs : ∀ i,Q i⊆convexHull ℝ (s i : Set (Fin (n+1) → ℝ)))
   (hfull : ∀ i,Q i⊆ e9 n) :
   Measurable (fun t => eo Γ (d-1)
     ((⋃ i,Q i) ∩ {p | kR σ hσ c p=t})) := by
 let S := σ ∪ c.coeff.support
 have hσS : σ⊆S := Finset.subset_union_left
 have hcS : c.coeff.support⊆S := Finset.subset_union_right
 obtain ⟨l,hl,-⟩ := kB S c c hcS hcS n
 let : Nonempty (cV : Finset (S→ℝ)) := ⟨⟨l,hl⟩⟩
 exact Dh Γ s d hs hd hplane Q hQ hQs
   (fun _ (l : (cV : Finset (S→ℝ))) => jV σ S hσ hσS c l.val)
   (kR σ hσ c) (fun i p hp => IT σ S hσ hσS c hcS p (hfull i hp))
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
lemma s7 [MeasurableSpace V] [BorelSpace V]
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
lemma DM (s : Finset Y) {p : Y →₀ ℝ}
   (hp : p∈convexHull ℝ (aO s : Set (Y →₀ ℝ))) : p.support⊆s := by
 have hprob : p∈ c9 s := by
   simpa only [aO,Finset.coe_image,cO] using hp
 exact hprob.2.2
lemma qv {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
   {p : Y →₀ ℝ} (hp : p∈convexHull ℝ (aO s : Set (Y →₀ ℝ))) :
   bZ s hs p∈ e9 n := by
 have hprob : p∈ c9 s := by
   simpa only [aO,Finset.coe_image,cO] using hp
 exact ⟨fun i => hprob.1 _,lB s hs hp⟩
lemma Dr (Q : aF.cW (H := H) (X := X)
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
     (∀ i,A i⊆ e9 n) ∧
     (⋃ i,A i)= bZ σ.val σ.property.2 '' (Q.P.val x∩ cE σ.val) := by
 let : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
 let : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
 let η := bZ σ.val σ.property.2
 let e := dW σ.val σ.property.2
 let L := Cuts.bC (Cuts.gP (Q.T.val x).complex (Q.P.val x))
   (convexHull ℝ (aO σ.val : Set (Y →₀ ℝ)))
 have hf : L.faces.Finite := ((Q.T.val x).finite (aO σ.val)
   ⟨σ.val,σ.property.1,rfl⟩).subset (fun _ h => ⟨h.1.1,h.2⟩)
 let F := hf.toFinset
 let I := Fin F.card
 let α : I ≃ {t // t∈L.faces} :=
   (F.equivFin).symm.trans (Equiv.setCongr (by ext t; exact hf.mem_toFinset))
 let s (i : I) := (α i).val.image η
 let A (i : I) := convexHull ℝ (s i : Set (Fin (n+1) → ℝ)) ∩ e ⁻¹' cE σ.val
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
   change dW σ.val σ.property.2 (bZ σ.val σ.property.2 q)∈_
   rw [j3 _ _ (DM _ (hsource i hq))]
   exact hq
 refine ⟨I,inferInstance,s,A,?_,?_,?_,?_,?_,?_⟩
 · intro i
   exact Finset.card_image_le.trans (hd _ (α i).property.1.1 (α i).property.1.2)
 · intro i p hp
   obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
   exact lB _ _ ((α i).property.2 hq)
 · intro i
   exact ((s i).finite_toSet.isCompact_convexHull ℝ).isClosed.measurableSet.inter
     ((s7 (aO σ.val)).preimage
       e.continuous_of_finiteDimensional.measurable)
 · exact fun _ => Set.inter_subset_left
 · intro i p hp
   have hp' := hp.1
   rw [himage i] at hp'
   obtain ⟨q,hq,rfl⟩ := hp'
   exact qv _ _ (hsource i hq)
 · apply Set.Subset.antisymm
   · intro p hp
     obtain ⟨i,hp⟩ := Set.mem_iUnion.mp hp
     refine ⟨e p,⟨(α i).property.1.2 (hin i hp.1),hp.2⟩,?_⟩
     exact jv _ _ p
   · rintro _ ⟨p,hp,rfl⟩
     have hpL : p∈L.space := by
       change p∈(Cuts.bC (Cuts.gP (Q.T.val x).complex (Q.P.val x))
         (convexHull ℝ (aO σ.val : Set (Y →₀ ℝ)))).space
       rw [Q.P.yF (aO σ.val) ⟨σ.val,σ.property.1,rfl⟩ x]
       exact ⟨hp.1,intrinsicInterior_subset hp.2⟩
     obtain ⟨t,ht,hpt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hpL
     obtain ⟨i,hi⟩ := α.surjective ⟨t,ht⟩
     apply Set.mem_iUnion.mpr
     refine ⟨i,?_,?_⟩
     · rw [himage i,hi]
       exact ⟨p,hpt,rfl⟩
     · change dW σ.val σ.property.2 (bZ σ.val σ.property.2 p)∈ cE σ.val
       rw [j3 _ _ (g5 _ hp.2)]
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
lemma vh (σ : aP K n) (c : aD Y)
   {p : Y →₀ ℝ} (hp : p∈ cE σ.val) :
   letI := bT Γ hΓ
   kR σ.val σ.property.2 c (bZ σ.val σ.property.2 p) =
     aV Γ hΓ K n c p := by
 let := bT Γ hΓ
 have hpK : p∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
   Geometry.SimplicialComplex.mem_space_iff.mpr
     ⟨aO σ.val,⟨σ.val,σ.property.1,rfl⟩,intrinsicInterior_subset hp⟩
 rw [Dw _ _ _ _ (qv _ _ (intrinsicInterior_subset hp))]
 simp only [aV,dif_pos hpK]
 congr 1
 apply aD.sW
 change dW σ.val σ.property.2 (bZ σ.val σ.property.2 p) = _
 rw [j3 _ _ (g5 _ hp),cw]
omit [Group H] [MulAction H Y] [TopologicalSpace X] [MulAction H X] in
lemma pN (σ : aP K n) (c : aD Y)
   (A : Set (Y →₀ ℝ)) (hA : A⊆ cE σ.val) (R : Set ℝ) :
   letI := bT Γ hΓ
   bZ σ.val σ.property.2 '' (A∩(aV Γ hΓ K n c ⁻¹' R)) =
   (bZ σ.val σ.property.2 '' A) ∩
     (kR σ.val σ.property.2 c ⁻¹' R) := by
 let := bT Γ hΓ
 ext p
 constructor
 · rintro ⟨q,⟨hq,hqR⟩,rfl⟩
   refine ⟨⟨q,hq,rfl⟩,?_⟩
   simpa only [Set.mem_preimage,vh Γ hΓ σ c (hA hq)] using hqR
 · rintro ⟨⟨q,hq,rfl⟩,hpR⟩
   refine ⟨q,⟨hq,?_⟩,rfl⟩
   simpa only [Set.mem_preimage,vh Γ hΓ σ c (hA hq)] using hpR
theorem Sm (hn : 0<n)
   (Q : aF.cW (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (c : aD Y) (d : ℕ) (hdn : d≤n) (x : X)
   (hd : ∀ t∈(Q.T.val x).complex.faces,
     convexHull ℝ (t : Set (Y →₀ ℝ))⊆Q.P.val x → t.card≤d+1) (r b : ℝ) :
   (∫⁻ t in Ioo r b,aZ Γ Q σ (d-1)
     {v | aV Γ hΓ K n c v=t} x) ≤
     aZ Γ Q σ d {v | aV Γ hΓ K n c v≤b} x := by
 let := bT Γ hΓ
 obtain ⟨I,hI,s,A,hs,hplane,hA,hAs,hfull,he⟩ := Dr Q σ d x hd
 let : Fintype I := hI
 have hgraph (u v : Fin (n+1)) (huv : (iO Γ σ.val σ.property.2).Adj u v) :
     dist (bR σ.val σ.property.2 u).val
       (bR σ.val σ.property.2 v).val≤1 := by
   change (Γ.dist _ _ : ℝ)≤1
   exact_mod_cast (SimpleGraph.dist_eq_one_iff_adj.mpr (show Γ.Adj _ _ from huv)).le
 have hc := Vz hn σ.val σ.property.2 c
   (iO Γ σ.val σ.property.2) hgraph s d hs hdn hplane A hA hAs hfull r b
 rw [he] at hc
 convert hc using 1
 · congr 1
   funext t
   unfold aZ
   congr 1
   simpa only [Set.inter_assoc, Set.preimage, Set.mem_singleton_iff] using
     pN Γ hΓ σ c (Q.P.val x∩ cE σ.val)
       Set.inter_subset_right {t}
 · unfold aZ
   congr 1
   simpa only [Set.inter_assoc, Set.preimage, Set.mem_Iic] using
     pN Γ hΓ σ c (Q.P.val x∩ cE σ.val)
       Set.inter_subset_right (Iic b)
lemma q8
   (Q : aF.cW (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (c : aD Y) (d : ℕ) (hdn : d≤n) (x : X)
   (hd : ∀ t∈(Q.T.val x).complex.faces,
     convexHull ℝ (t : Set (Y →₀ ℝ))⊆Q.P.val x → t.card≤d+1) :
   Measurable (fun t => aZ Γ Q σ (d-1)
     {v | aV Γ hΓ K n c v=t} x) := by
 let := bT Γ hΓ
 obtain ⟨I,hI,s,A,hs,hplane,hA,hAs,hfull,he⟩ := Dr Q σ d x hd
 let : Fintype I := hI
 have hc := F3 σ.val σ.property.2 c
   (iO Γ σ.val σ.property.2) s d hs hdn hplane A hA hAs hfull
 rw [he] at hc
 convert hc using 1
 funext t
 unfold aZ
 congr 1
 simpa only [Set.inter_assoc, Set.preimage, Set.mem_singleton_iff] using
   pN Γ hΓ σ c (Q.P.val x∩ cE σ.val)
     Set.inter_subset_right {t}
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable (Γ : SimpleGraph Y) (hΓ : Γ.Connected)
lemma wC
   (Q : aF.cW (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (c : aD Y) (d : ℕ) (hdn : d≤n)
   (hd : ∀ x t,t∈(Q.T.val x).complex.faces →
     convexHull ℝ (t : Set (Y →₀ ℝ))⊆Q.P.val x → t.card≤d+1) :
   Measurable (fun p : X×ℝ => aZ Γ Q σ (d-1)
     {v | aV Γ hΓ K n c v=p.2} p.1) := by
 let f (x : X) := Q.P.val x∩ cE σ.val
 have hf : IsLocallyConstant f := Q.P.kT (aO σ.val)
   ⟨σ.val,σ.property.1,rfl⟩ _ intrinsicInterior_subset
 let F (A : Set (Y →₀ ℝ)) (t : ℝ) := eo (iO Γ σ.val σ.property.2)
   (d-1) (bZ σ.val σ.property.2 ''
     (A ∩ {v | aV Γ hΓ K n c v=t}))
 have hF : ∀ A∈Set.range f,Measurable (F A) := by
   rintro A ⟨x,rfl⟩
   simpa only [F,f,Set.inter_assoc,aZ] using
     q8 Γ hΓ Q σ c d hdn x (hd x)
 simpa only [F,f,Set.inter_assoc,aZ] using aE.Sparse.IsLocallyConstant.measurable_uncurry hf F hF
theorem Cz [Countable Y]
   (Q : aF.cW (H := H) (X := X)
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
 have hm (σ : aP K n) := wC Γ hΓ Q σ c d hdn hd
 rw [← lintegral_lintegral_swap ((Measurable.tsum hm).aemeasurable)]
 apply lintegral_mono
 intro x
 dsimp only
 rw [lintegral_tsum (fun σ => (q8 Γ hΓ Q σ c d hdn x (hd x)).aemeasurable)]
 exact ENNReal.tsum_le_tsum (fun σ => Sm Γ hΓ hn Q σ c d hdn x (hd x) r b)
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
def aF.bF.Ws
   {ρ : (Y →₀ ℝ) → (Y →₀ ℝ) → ℝ} {R : ℝ}
   (Q : aF.bF (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) ρ R n)
   {j : ℕ} (hj : j<n) : Cuts.j5 ρ R (Q.pair (j+1)).T (Q.pair (j+1)).P where
 next := (Q.pair j).T
 finer := Q.finer j hj
 S5 := fun x => (Q.finer j hj x).jI ((Q.pair (j+1)).P.marked x)
 zero := (Q.pair j).P
 subset := Q.nested j hj
 qC := Q.drop j hj
 diameter := Q.diameter j hj
end Sparse
namespace Sparse.aR
open Set Finset MeasureTheory
open scoped aE.Sparse Classical ENNReal
section
variable {Y : Type*} [DecidableEq Y] [Countable Y]
local instance : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
local instance : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
variable (K : PreAbstractSimplicialComplex Y)
lemma zj : MeasurableSet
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
lemma vk (c : aD Y) :
   Measurable (aV Γ hΓ K n c) := by
 have hc := n5 Γ hΓ hn K
   (fun s hs => by obtain ⟨σ,hσ,hsσ,hcard,-⟩ := hK s hs; exact ⟨σ,hσ,hsσ,hcard⟩)
   (fun σ hσ => by
     obtain ⟨τ,hτ,hστ,hcard,hconn⟩ := hK σ hσ.1
     have he : σ=τ := Finset.eq_of_subset_of_card_le hστ (by rw [hcard,hσ.2])
     exact he.symm ▸ hconn) c
 have hm := hc.measurable_piecewise (continuous_const (y := (0 : ℝ))).continuousOn (zj K)
 convert hm using 1
 funext p
 by_cases hp : p∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space
 · simp only [Set.piecewise, hp,if_pos]
 · simp [Set.piecewise,aV,hp]
def f6 (c : aD Y) (J : Set ℝ) : Set (Y →₀ ℝ) :=
 (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space ∩
   aV Γ hΓ K n c ⁻¹' J
include hn hK in
lemma Ou (c : aD Y) (J : Set ℝ) (hJ : MeasurableSet J) :
   MeasurableSet (f6 K Γ hΓ (n := n) c J) :=
 (zj K).inter (hJ.preimage (vk K Γ hΓ hn hK c))
end
section
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
 [TopologicalSpace X] [MulAction H X]
variable (K : PreAbstractSimplicialComplex Y)
variable (hact : ∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)
variable (Γ : SimpleGraph Y) (hΓ : Γ.Connected)
variable (hi : ∀ h : H,@Isometry Y Y (bT Γ hΓ).toPseudoEMetricSpace
 (bT Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (n : ℕ)
omit [Countable Y] in
include hact hi in
lemma M6 (c : aD Y) (J : Set ℝ) (h : H) :
   aF.push h '' f6 K Γ hΓ (n := n) c J =
     f6 K Γ hΓ (n := n) (h•c) J := by
 ext p
 constructor
 · rintro ⟨q,⟨hq,hqr⟩,rfl⟩
   refine ⟨Jm K hact h q hq,?_⟩
   simpa only [Set.mem_preimage,p8 K hact Γ hΓ hi n h c q hq] using hqr
 · rintro ⟨hp,hpr⟩
   have hq := Jm K hact h⁻¹ p hp
   refine ⟨aF.push h⁻¹ p,⟨hq,?_⟩,?_⟩
   · have he := p8 K hact Γ hΓ hi n h⁻¹ (h•c) p hp
     rw [inv_smul_smul] at he
     simpa only [Set.mem_preimage,he] using hpr
   · simpa only [inv_inv] using aF.qB h⁻¹ p
omit [Countable Y] in
lemma j4
   (Q : aF.cW (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)) (x : X) :
   Q.P.val x⊆(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := by
 intro p hp
 exact (Q.T.val x).jC ▸ ((Q.P.marked x).subset_space hp)
omit [Countable Y] in
lemma D5
   (Q : aF.cW (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (j : ℕ) (c : aD Y) (J : Set ℝ) (x : X) :
   aZ Γ Q σ j (f6 K Γ hΓ (n := n) c J) x =
     aZ Γ Q σ j (aV Γ hΓ K n c ⁻¹' J) x := by
 unfold aZ
 congr 2
 ext p
 simp only [f6,Set.mem_inter_iff]
 constructor
 · tauto
 · rintro ⟨hp,hi,hr⟩
   exact ⟨hp,hi,j4 K Q x hp,hr⟩
omit [Countable Y] in
include hact hi in
lemma Nw (P Z : aF.cW (H := H) (X := X)
   (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (c : aD Y) (B : Set X) (t : ℝ) (x : X) :
   Cuts.i6 (P.P.val x) (Z.P.val x)
     (fun i : H×Unit => {v | aV Γ hΓ K n (i.1•c) v<t})
     (fun i : H×Unit => {v | aV Γ hΓ K n (i.1•c) v=t})
     (fun i : H×Unit => (fun x=>i.1⁻¹•x)⁻¹' B) x =
   (Z.P.val x \ ⋃ h : H,b9 B (f6 K Γ hΓ (n := n) c (Iio t)) h x) ∪
     (P.P.val x ∩ ⋃ h : H,b9 B (f6 K Γ hΓ (n := n) c {t}) h x) := by
 have hw (J : Set ℝ) (p : Y →₀ ℝ)
     (hp : p∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
     p∈Cuts.jt (fun i : H×Unit => aV Γ hΓ K n (i.1•c) ⁻¹' J)
       (fun i : H×Unit => (fun x=>i.1⁻¹•x)⁻¹' B) x ↔
     p∈⋃ h : H,b9 B (f6 K Γ hΓ (n := n) c J) h x := by
   simp only [Cuts.jt,b9,M6 K hact Γ hΓ hi n,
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
 simp only [Cuts.i6,Set.mem_union,Set.mem_sdiff,Set.mem_inter_iff]
 constructor
 · rintro (⟨hz,hzout⟩ | ⟨hp,hpin⟩)
   · exact Or.inl ⟨hz,fun hh=>hzout ((hw (Iio t) p (j4 K Z x hz)).mpr hh)⟩
   · exact Or.inr ⟨hp,(hw {t} p (j4 K P x hp)).mp hpin⟩
 · rintro (⟨hz,hzout⟩ | ⟨hp,hpin⟩)
   · exact Or.inl ⟨hz,fun hh=>hzout ((hw (Iio t) p (j4 K Z x hz)).mp hh)⟩
   · exact Or.inr ⟨hp,(hw {t} p (j4 K P x hp)).mpr hpin⟩
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
 [Countable H] [IsCancelSMul H Y]
 [TopologicalSpace X] [CompactSpace X] [MulAction H X] [ContinuousConstSMul H X]
variable (K : PreAbstractSimplicialComplex Y)
variable (hact : ∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hi : ∀ h : H,@Isometry Y Y (bT Γ hΓ).toPseudoEMetricSpace
 (bT Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable {n : ℕ} (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
include hn hK hact hi in
theorem Ri {R : ℝ} (hR : 0<R)
   (Q : aF.bF (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
     (aW Γ hΓ K n) R n)
   {j : ℕ} (hj : j<n) (c : aD Y) (B : Set X) (hB : IsClopen B) :
   ∀ᵐ t : ℝ, 0<t → t≤R →
     ∃ A : aF.j9 (aW Γ hΓ K n) R (Q.pair (j+1)),
       ∀ x,A.result.P.val x =
         ((Q.pair j).P.val x \ ⋃ h : H,b9 B (f6 K Γ hΓ (n := n) c (Iio t)) h x) ∪
         ((Q.pair (j+1)).P.val x ∩ ⋃ h : H,b9 B (f6 K Γ hΓ (n := n) c {t}) h x) := by
 let := bT Γ hΓ
 let S (_ : Unit) := jA Γ c n R
 let d := cD.data S (fun _ : Unit=>c) n
 have hfaces : (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces.Countable :=
   (Set.to_countable K.faces).image (fun s=> aO s)
 have hb := (Q.pair (j+1)).T.Dz hfaces (fun k : H× cD.Index S => fun v=> aF.form d k v)
 have hae : ∀ᵐ t : ℝ,∀ x F,F∈((Q.pair (j+1)).T.val x).complex.faces →
     ∀ k y,y∈F → aF.form d k y≠t := ae_iff.mpr (hb.measure_zero volume)
 filter_upwards [hae] with t htgen
 intro ht htR
 obtain ⟨A,hA,hZ,hval⟩ := Mz Γ hΓ rfl hn K hK hact hi
   (Q.pair (j+1)).T (Q.pair (j+1)).P hR ht htR (Q.Ws hj)
   (Q.pair j).equivariant (Q.pair (j+1)).je (Q.pair j).je
   (fun _ :Unit=>c) (fun _ :Unit=>B) (fun _=>hB) (by
     intro x F hF k
     obtain ⟨v,hv⟩ := ((Q.pair (j+1)).T.val x).complex.nonempty_of_mem_faces hF
     exact ⟨v,hv,htgen x F hF k v hv⟩)
 refine ⟨⟨A,hA,hZ⟩,fun x=>?_⟩
 change A.zero.val x=_
 rw [hval x]
 exact Nw K hact Γ hΓ hi n (Q.pair (j+1)) (Q.pair j) c B t x
end Sparse.aR
namespace Sparse
open Set Finset MeasureTheory
open scoped aE.Sparse Classical ENNReal
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X]
omit [DecidableEq Y] [TopologicalSpace X] in
lemma I7 {U V : Set (Y →₀ ℝ)} (hUV : U⊆V) (B : Set X) (h : H) (x : X) :
   b9 B U h x⊆ b9 B V h x := by
 unfold b9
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
local instance : MulAction H (aP K n) := gR K n hact.out
local instance : Countable (aP K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : aP K n) : Finite (MulAction.stabilizer H σ) :=
 gJ K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (aP K n))]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hΓaut : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
variable (hi : ∀ h : H,@Isometry Y Y (bT Γ hΓ).toPseudoEMetricSpace
 (bT Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
include hi hn hK hΓaut in
theorem LD (μ : Measure X) [IsFiniteMeasure μ]
   (hμ : ∀ h : H,MeasurePreserving (fun x : X=>h•x) μ μ)
   {R ε : ℝ} (hR : 0<R) (hε : 0≤ε)
   (Q : aF.bF (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
     (aW Γ hΓ K n) R n)
   (hmin : Q.nO (aW Γ hΓ K n) R
     (fun d P=>(ju Γ μ (g8.k5 (H := H) (T := aP K n)) P d).toReal) ε)
   {j : ℕ} (hj : j<n) (c : aD Y) (B : Set X) (hB : IsClopen B)
   (hdisj : ∀ x,Pairwise (fun h k : H=>Disjoint
     (b9 B (f6 K Γ hΓ (n := n) c (Iic R)) h x)
     (b9 B (f6 K Γ hΓ (n := n) c (Iic R)) k x))) :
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
 let reps := g8.k5 (H := H) (T := aP K n)
 have hfinite := zS Γ μ reps (fun σ _=>hconn σ) Q hKn hj.le
 filter_upwards [Ri K hact.out Γ hΓ hi hn hK hR Q hj c B hB] with t htgen
 intro ht htR
 obtain ⟨A,hnew⟩ := htgen ht htR
 have hfinite' := aF.Gw Γ μ reps (fun σ _=>hconn σ) Q hKn hj A
 have hgain := Fe (n := n) Γ hΓaut (Q.pair (j+1)) (Q.pair j) A.result
   μ hμ j B hB.isOpen.measurableSet
   (f6 K Γ hΓ (n := n) c (Iio t)) (f6 K Γ hΓ (n := n) c {t})
   (by
     intro x h
     unfold b9
     split_ifs
     · rw [M6 K hact.out Γ hΓ hi n]
       exact Ou K Γ hΓ hn hK (h•c) (Iio t) measurableSet_Iio
     · exact MeasurableSet.empty)
   (by
     intro x h k hhk
     have hsub : f6 K Γ hΓ (n := n) c (Iio t)⊆ f6 K Γ hΓ (n := n) c (Iic R) :=
       fun _ hp=>⟨hp.1,hp.2.le.trans htR⟩
     exact (hdisj x hhk).mono (I7 hsub B h x) (I7 hsub B k x)) hnew
 have hle := DZ hfinite
   (Er hfinite.ne hfinite'.ne hε (hmin j hj A)) hgain
 simpa only [D5,Set.preimage,Set.mem_Iio,Set.mem_singleton_iff] using hle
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
lemma Ek
   (Q : aF.cW (H := H) (X := X)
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
 let f (x : X) := Q.P.val x∩ cE σ.val
 have hf : IsLocallyConstant f := Q.P.kT (aO σ.val)
   ⟨σ.val,σ.property.1,rfl⟩ _ intrinsicInterior_subset
 let : Finite (Set.range f) := hf.range_finite.to_subtype
 let m := nF (iO Γ σ.val σ.property.2) σ.val σ.property.2 j
 have ha (A : Set.range f) : ∀ᵐ t : ℝ,
     m (A.val∩{v | aV Γ hΓ K n c v≤t}) =
     m (A.val∩{v | aV Γ hΓ K n c v<t}) := by
   exact ae_iff.mpr ((Jp m A.val
     (vk K Γ hΓ hn hK c)).measure_zero volume)
 filter_upwards [ae_all_iff.mpr ha] with t ht
 intro x
 simpa only [gX,f,m] using ht ⟨f x,Set.mem_range_self x⟩
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
 [TopologicalSpace X] [MulAction H X] [MeasurableSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable (Γ : SimpleGraph Y) (hΓ : Γ.Connected)
def i9
   (Q : aF.cW (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (μ : Measure X) (B : Set X) (j : ℕ) (c : aD Y) (t : ℝ) : ℝ≥0∞ :=
 ∫⁻ x in B,∑' σ : aP K n,aZ Γ Q σ j
   {v | aV Γ hΓ K n c v≤t} x ∂μ
lemma WL
   (Q : aF.cW (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (μ : Measure X) (B : Set X) (j : ℕ) (c : aD Y) :
   Monotone (i9 (n := n) Γ hΓ Q μ B j c) := by
 intro s t hst
 unfold i9
 apply lintegral_mono
 intro x
 apply ENNReal.tsum_le_tsum
 intro σ
 simp only [gX]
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
local instance : MulAction H (aP K n) := gR K n hact.out
local instance : Countable (aP K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : aP K n) : Finite (MulAction.stabilizer H σ) :=
 gJ K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (aP K n))]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hΓaut : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
variable (hi : ∀ h : H,@Isometry Y Y (bT Γ hΓ).toPseudoEMetricSpace
 (bT Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
include hi hn hK hΓaut in
theorem QZ (μ : Measure X) [IsFiniteMeasure μ]
   (hμ : ∀ h : H,MeasurePreserving (fun x : X=>h•x) μ μ)
   {R ε : ℝ} (hR : 0<R) (hε : 0≤ε)
   (Q : aF.bF (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
     (aW Γ hΓ K n) R n)
   (hmin : Q.nO (aW Γ hΓ K n) R
     (fun d P=>(ju Γ μ (g8.k5 (H := H) (T := aP K n)) P d).toReal) ε)
   {j : ℕ} (hj : j<n) (c : aD Y) (B : Set X) (hB : IsClopen B)
   (hdisj : ∀ x,Pairwise (fun h k : H=>Disjoint
     (b9 B (f6 K Γ hΓ (n := n) c (Iic R)) h x)
     (b9 B (f6 K Γ hΓ (n := n) c (Iic R)) k x)))
   (r b : ℝ) (hr : 0≤r) (hb : b≤R) :
   (∫⁻ t in Ioo r b,i9 (n := n) Γ hΓ (Q.pair j) μ B j c t) ≤
     i9 (n := n) Γ hΓ (Q.pair (j+1)) μ B (j+1) c b +
       ENNReal.ofReal ε * ENNReal.ofReal (b-r) := by
 have hcomp := LD Γ hΓ hΓaut hi hn hK μ hμ hR hε Q hmin hj c B hB hdisj
 have heq := Ek Γ hΓ hn hK (Q.pair j) j c
 have hlocal : ∀ᵐ t ∂volume.restrict (Ioo r b),
     i9 (n := n) Γ hΓ (Q.pair j) μ B j c t ≤
     (∫⁻ x in B,∑' σ : aP K n,aZ Γ (Q.pair (j+1)) σ j
       {v | aV Γ hΓ K n c v=t} x ∂μ)+ENNReal.ofReal ε := by
   filter_upwards [ae_restrict_of_ae hcomp,ae_restrict_of_ae heq,
     ae_restrict_mem measurableSet_Ioo] with t ht he htb
   have hc := ht (hr.trans_lt htb.1) (htb.2.le.trans hb)
   simpa only [i9,he] using hc
 have hdim : ∀ x t,t∈((Q.pair (j+1)).T.val x).complex.faces →
     convexHull ℝ (t : Set (Y →₀ ℝ))⊆(Q.pair (j+1)).P.val x → t.card≤j+1+1 := by
   intro x t ht htp
   apply (Q.point x).jG _ (by omega) ht htp
   rintro _ ⟨s,hs,rfl⟩
   obtain ⟨τ,hτ,hst,hcard,-⟩ := hK s hs
   exact Finset.card_image_le.trans ((Finset.card_le_card hst).trans_eq hcard)
 have hco := Cz Γ hΓ (Q.pair (j+1)) μ B c hn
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
def MQ (c : aD Y) (b : ℝ) : Set (aP K n) :=
 {σ | (cE σ.val∩{v | aV Γ hΓ K n c v≤b}).Nonempty}
include hn hK in
lemma lH (c : aD Y) (b : ℝ) (hb : 0≤b) :
   (MQ (K := K) (n := n) Γ hΓ c b).Finite := by
 have hconn (σ : Finset Y) (hs : σ∈K.faces ∧ σ.card=n+1) :
     (Γ.induce (σ : Set Y)).Connected := by
   obtain ⟨τ,hτ,hστ,hcard,hct⟩ := hK σ hs.1
   have he : σ=τ := Finset.eq_of_subset_of_card_le hστ (by rw [hcard,hs.2])
   exact he.symm ▸ hct
 have hfin := n6 Γ hΓ hn
   {σ : Finset Y | σ∈K.faces ∧ σ.card=n+1} (fun σ hs=>⟨hs.2,hconn σ hs⟩) c b hb
 apply (hfin.preimage (show Function.Injective (fun σ : aP K n=>σ.val) from Subtype.val_injective).injOn).subset
 rintro σ ⟨v,hv,hvb⟩
 refine ⟨σ.property,?_⟩
 have hvK := (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space
   (show aO σ.val∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces from
     ⟨σ.val,σ.property.1,rfl⟩) (intrinsicInterior_subset hv)
 let p := c8 K ⟨v,hvK⟩
 have hp : p.coeff=v := cw K ⟨v,hvK⟩
 refine ⟨p,?_,?_⟩
 · rw [hp]
   exact g5 σ.val hv
 · rw [← gI Γ hΓ K n c p (dG K ⟨v,hvK⟩),hp]
   exact hvb
include hn hK in
lemma u9
   (Q : aF.cW (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (μ : Measure X) [IsFiniteMeasure μ] (B : Set X) (j : ℕ)
   (hd : ∀ x t,t∈(Q.T.val x).complex.faces →
     convexHull ℝ (t : Set (Y →₀ ℝ))⊆Q.P.val x → t.card≤j+1)
   (c : aD Y) (b : ℝ) (hb : 0≤b) :
   i9 (n := n) Γ hΓ Q μ B j c b<∞ := by
 let F := (lH Γ hΓ hn hK c b hb).toFinset
 have hzero (σ : aP K n) (hσ : σ∉F) (x : X) :
     aZ Γ Q σ j {v | aV Γ hΓ K n c v≤b} x=0 := by
   rw [gX]
   have he : (Q.P.val x∩ cE σ.val)∩{v | aV Γ hΓ K n c v≤b}=∅ := by
     apply Set.eq_empty_iff_forall_notMem.mpr
     rintro v ⟨⟨_,hv⟩,hr⟩
     exact hσ ((lH Γ hΓ hn hK c b hb).mem_toFinset.mpr ⟨v,hv,hr⟩)
   rw [he,measure_empty]
 have hle (x : X) : (∑' σ : aP K n,
       aZ Γ Q σ j {v | aV Γ hΓ K n c v≤b} x) ≤
     ∑ σ∈F,mC Γ Q σ j x := by
   rw [tsum_eq_sum (s := F) (fun σ hσ=>hzero σ hσ x)]
   apply Finset.sum_le_sum
   intro σ _
   rw [gX,wL]
   exact measure_mono Set.inter_subset_left
 apply lt_of_le_of_lt (lintegral_mono hle)
 rw [lintegral_finsetSum F (fun σ _=>(j7 Γ Q σ j).continuous.measurable)]
 apply ENNReal.sum_lt_top.mpr
 intro σ _
 apply IsLocallyConstant.lintegral_lt_top (j7 Γ Q σ j)
 intro x
 apply Dx Γ Q σ _ j x (hd x)
 obtain ⟨τ,hτ,hστ,hcard,hct⟩ := hK σ.val σ.property.1
 have he : σ.val=τ := Finset.eq_of_subset_of_card_le hστ (by rw [hcard,σ.property.2])
 exact he.symm ▸ hct
end Sparse.aR
namespace Sparse.lD
open SimpleGraph
variable {Y : Type*} (Γ : SimpleGraph Y)
lemma Xo [DecidableEq Y] {v a b : Y} (p : Γ.Walk v v)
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
lemma RD [Fintype Y] [DecidableEq Y] (hΓ : Γ.Connected) (v : Y)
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
   obtain ⟨q,hq,hqs⟩ := Xo Γ p (by simpa using hd1) d.adj
   refine ⟨q, by omega, ?_⟩
   rw [hqs,Finset.card_insert_of_notMem hd2,hpc]
theorem Qw [Fintype Y] [DecidableEq Y] (hΓ : Γ.Connected)
   (v : Y) : ∃ p : Γ.Walk v v,
     p.length = 2*(Fintype.card Y-1) ∧ p.support.toFinset = Finset.univ := by
 have hn : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr ⟨v⟩
 obtain ⟨p,hp,hpc⟩ := RD Γ hΓ v (Fintype.card Y-1) (by omega)
 refine ⟨p,hp,Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_⟩
 simp only [Finset.card_univ,hpc]
 omega
lemma vW [DecidableEq Y] (s : Finset Y) (hc : (Γ.induce (s : Set Y)).Connected)
   (v : Y) (hv : v ∈ s) {n : ℕ} (hs : s.card=n+1) :
   ∃ p : Γ.Walk v v, p.length=2*n ∧ p.support.toFinset=s := by
 obtain ⟨p,hp,hps⟩ := Qw (Γ.induce (s : Set Y)) hc ⟨v,hv⟩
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
abbrev k6 (v : Y) (n : ℕ) := {p : (b : Y) × Γ.Walk v b // p.2.length = n}
lemma sP (v : Y) : Subsingleton (k6 Γ v 0) := by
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
def WR (v : Y) (n : ℕ) :
   k6 Γ v (n+1) → (w : Γ.neighborSet v) × k6 Γ w n
 | ⟨⟨_,.cons h p⟩,hl⟩ => ⟨⟨_,h⟩,⟨⟨_,p⟩,by simpa using hl⟩⟩
def WS (v : Y) (n : ℕ) :
   ((w : Γ.neighborSet v) × k6 Γ w n) → k6 Γ v (n+1)
 | ⟨⟨w,h⟩,⟨⟨b,p⟩,hp⟩⟩ => ⟨⟨b,.cons h p⟩,by change p.length+1=n+1; change p.length=n at hp; omega⟩
lemma w7 (v : Y) (n : ℕ) :
   Function.Injective (WR Γ v n) := by
 apply Function.LeftInverse.injective (g := WS Γ v n)
 rintro ⟨⟨b,p⟩,hp⟩
 cases p with
 | nil => simp at hp
 | cons h p => rfl
lemma zC [Γ.LocallyFinite] (v : Y) (n : ℕ) : Finite (k6 Γ v n) := by
 induction n generalizing v with
 | zero =>
   let := sP Γ v
   infer_instance
 | succ n ih =>
   let : ∀ w : Γ.neighborSet v, Finite (k6 Γ w n) := fun w => ih w
   exact Finite.of_injective _ (w7 Γ v n)
lemma T9 [Γ.LocallyFinite] (D : ℕ)
   (hD : ∀ v, Fintype.card (Γ.neighborSet v) ≤ D) (v : Y) (n : ℕ) :
   Nat.card (k6 Γ v n) ≤ D^n := by
 induction n generalizing v with
 | zero =>
   let := sP Γ v
   rw [Nat.card_of_subsingleton (⟨⟨v,.nil⟩,rfl⟩ : k6 Γ v 0)]
   simp
 | succ n ih =>
   let : ∀ w : Γ.neighborSet v, Fintype (k6 Γ w n) :=
     fun w => @Fintype.ofFinite _ (zC Γ w n)
   have hc := Nat.card_le_card_of_injective _ (w7 Γ v n)
   rw [Nat.card_eq_fintype_card (α := (w : Γ.neighborSet v) × k6 Γ w n), Fintype.card_sigma] at hc
   calc Nat.card (k6 Γ v (n+1)) ≤ _ := hc
        _ ≤ ∑ _w : Γ.neighborSet v, D^n := Finset.sum_le_sum fun w _ => by
          simpa only [Nat.card_eq_fintype_card] using ih w
        _ = Fintype.card (Γ.neighborSet v)*D^n := by simp
        _ ≤ D*D^n := Nat.mul_le_mul_right _ (hD v)
        _ = D^(n+1) := by rw [pow_succ, Nat.mul_comm]
abbrev kD (v : Y) (n : ℕ) :=
 {s : Finset Y // v ∈ s ∧ s.card=n+1 ∧ (Γ.induce (s : Set Y)).Connected}
def pH [DecidableEq Y] (v : Y) (n : ℕ) (s : kD Γ v n) :
   Γ.Walk v v := (vW Γ s.val s.property.2.2 v s.property.1
     s.property.2.1).choose
lemma Mt [DecidableEq Y] (v : Y) (n : ℕ) (s : kD Γ v n) :
   (pH Γ v n s).length=2*n :=
 (vW Γ s.val s.property.2.2 v s.property.1 s.property.2.1).choose_spec.1
lemma vV [DecidableEq Y] (v : Y) (n : ℕ) (s : kD Γ v n) :
   (pH Γ v n s).support.toFinset=s.val :=
 (vW Γ s.val s.property.2.2 v s.property.1 s.property.2.1).choose_spec.2
def Pq [DecidableEq Y] (v : Y) (n : ℕ) :
   kD Γ v n → k6 Γ v (2*n) :=
 fun s => ⟨⟨v,pH Γ v n s⟩,Mt Γ v n s⟩
lemma qM [DecidableEq Y] (v : Y) (n : ℕ) :
   Function.Injective (Pq Γ v n) := by
 intro s t he
 have hs := congrArg (fun w : k6 Γ v (2*n) => w.val.2.support.toFinset) he
 change (pH Γ v n s).support.toFinset =
   (pH Γ v n t).support.toFinset at hs
 rw [vV,vV] at hs
 exact Subtype.ext hs
lemma BT [Γ.LocallyFinite] (v : Y) (n : ℕ) : Finite (kD Γ v n) := by
 classical
 let := zC Γ v (2*n)
 exact Finite.of_injective _ (qM Γ v n)
theorem OI [Γ.LocallyFinite] (D : ℕ)
   (hD : ∀ v, Fintype.card (Γ.neighborSet v) ≤ D) (v : Y) (n : ℕ) :
   Nat.card (kD Γ v n) ≤ D^(2*n) := by
 classical
 let := zC Γ v (2*n)
 exact (Nat.card_le_card_of_injective _ (qM Γ v n)).trans
   (T9 Γ D hD v (2*n))
end Sparse.lD
namespace Sparse.aR
open Set Finset
variable {Y : Type*} (Γ : SimpleGraph Y) [DecidableEq Y] [Γ.LocallyFinite]
lemma LO (D : ℕ) (hD : 2 ≤ D)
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
lemma PN (D : ℕ) (hD : 2 ≤ D)
   (hdeg : ∀ v, Fintype.card (Γ.neighborSet v) ≤ D) (k : ℕ) (v : Y) :
   (neighborhood Γ k v).card ≤ D^(k+1) := by
 have h := LO Γ D hD hdeg k v
 omega
lemma E0 (D : ℕ) (hD : 2 ≤ D)
   (hdeg : ∀ v, Fintype.card (Γ.neighborSet v) ≤ D) (k : ℕ) (A : Finset Y) :
   (A.biUnion (neighborhood Γ k)).card ≤ A.card * D^(k+1) := by
 calc
   _ ≤ ∑ v ∈ A, (neighborhood Γ k v).card := Finset.card_biUnion_le
   _ ≤ ∑ _v ∈ A, D^(k+1) := Finset.sum_le_sum fun v _ =>
     PN Γ D hD hdeg k v
   _ = _ := by simp
end Sparse.aR
namespace Sparse.lD
open Set Finset
variable {Y : Type*} (Γ : SimpleGraph Y) [DecidableEq Y] [Γ.LocallyFinite]
abbrev lJ (B : Finset Y) (n : ℕ) :=
 {s : Finset Y // s.card = n+1 ∧ (Γ.induce (s : Set Y)).Connected ∧
   ∃ v ∈ B, v ∈ s}
noncomputable def VF (B : Finset Y) (n : ℕ) :
   lJ Γ B n → (v : B) × kD Γ v n := fun s =>
 ⟨⟨s.property.2.2.choose,s.property.2.2.choose_spec.1⟩,
   ⟨s.val,s.property.2.2.choose_spec.2,s.property.1,s.property.2.1⟩⟩
omit [DecidableEq Y] [Γ.LocallyFinite] in
lemma u6 (B : Finset Y) (n : ℕ) :
   Function.Injective (VF Γ B n) := by
 intro s t h
 exact Subtype.ext (congrArg (fun p : (v : B) × kD Γ v n => p.2.val) h)
omit [DecidableEq Y] in
lemma LQ (B : Finset Y) (n : ℕ) :
   Finite (lJ Γ B n) := by
 let : ∀ v : B, Finite (kD Γ v n) := fun v => BT Γ v n
 exact Finite.of_injective _ (u6 Γ B n)
omit [DecidableEq Y] in
theorem Kq (D : ℕ)
   (hdeg : ∀ v, Fintype.card (Γ.neighborSet v) ≤ D) (B : Finset Y) (n : ℕ) :
   Nat.card (lJ Γ B n) ≤ B.card * D^(2*n) := by
 let : ∀ v : B, Fintype (kD Γ v n) :=
   fun v => @Fintype.ofFinite _ (BT Γ v n)
 have hc := Nat.card_le_card_of_injective _ (u6 Γ B n)
 rw [Nat.card_eq_fintype_card (α := (v : B) × kD Γ v n),Fintype.card_sigma] at hc
 calc
   _ ≤ _ := hc
   _ ≤ ∑ _v : B, D^(2*n) := by
     apply Finset.sum_le_sum
     intro v _
     simpa only [Nat.card_eq_fintype_card] using OI Γ D hdeg v n
   _ = _ := by simp
end Sparse.lD
namespace Sparse.aR
open aD
variable {Y : Type*} (Γ : SimpleGraph Y) [DecidableEq Y] [Γ.LocallyFinite]
lemma L6 (hΓ : Γ.Connected) {n : ℕ} (hn : 0<n)
   (c p : aD Y) (σ : Finset Y) (hp : p.coeff.support ⊆ σ)
   (s : ℝ) (hs : 0 ≤ s)
   (hball : @rho Y (bT Γ hΓ).toPseudoMetricSpace n c p ≤ s) :
   ∃ v ∈ c.coeff.support.biUnion (neighborhood Γ ⌊s * Real.sqrt (n : ℝ)⌋₊), v ∈ σ := by
 let : MetricSpace Y := bT Γ hΓ
 obtain ⟨a,ha,v,hv,hav⟩ := Bh hn c p
 have hle : (Γ.dist a v : ℝ) ≤ s * Real.sqrt (n : ℝ) := by
   change (Γ.dist a v : ℝ) ≤ Real.sqrt (n : ℝ) * rho n c p at hav
   calc _ ≤ Real.sqrt (n : ℝ) * rho n c p := hav
        _ ≤ Real.sqrt (n : ℝ) * s := mul_le_mul_of_nonneg_left hball (Real.sqrt_nonneg _)
        _ = _ := mul_comm _ _
 exact ⟨v,Finset.mem_biUnion.mpr ⟨a,ha,o9 Γ hΓ
   ((Nat.le_floor_iff (mul_nonneg hs (Real.sqrt_nonneg _))).mpr hle)⟩,hp hv⟩
abbrev tZ (hΓ : Γ.Connected) (n : ℕ) (tops : Set (Finset Y))
   (c : aD Y) (s : ℝ) :=
 {σ : Finset Y // σ ∈ tops ∧ ∃ p : aD Y, p.coeff.support ⊆ σ ∧
   @rho Y (bT Γ hΓ).toPseudoMetricSpace n c p ≤ s}
theorem Ry (hΓ : Γ.Connected) (D : ℕ) (hD : 2 ≤ D)
   (hdeg : ∀ v, Fintype.card (Γ.neighborSet v) ≤ D) {n : ℕ} (hn : 0<n)
   (tops : Set (Finset Y))
   (htop : ∀ σ∈tops, σ.card=n+1 ∧ (Γ.induce (σ : Set Y)).Connected)
   (c : aD Y) (s : ℝ) (hs : 0 ≤ s) :
   Nat.card (tZ Γ hΓ n tops c s) ≤
     c.coeff.support.card * D^(⌊s * Real.sqrt (n : ℝ)⌋₊+1) * D^(2*n) := by
 let B := c.coeff.support.biUnion (neighborhood Γ ⌊s * Real.sqrt (n : ℝ)⌋₊)
 let f : tZ Γ hΓ n tops c s → lD.lJ Γ B n := fun σ =>
   ⟨σ.val,(htop σ.val σ.property.1).1,(htop σ.val σ.property.1).2,by
     obtain ⟨p,hp,hball⟩ := σ.property.2
     exact L6 Γ hΓ hn c p σ.val hp s hs hball⟩
 have hf : Function.Injective f := by
   intro σ τ h
   apply Subtype.ext
   exact congrArg (fun x : lD.lJ Γ B n => x.val) h
 have : Finite (lD.lJ Γ B n) :=
   lD.LQ Γ B n
 calc
   _ ≤ Nat.card (lD.lJ Γ B n) := Nat.card_le_card_of_injective f hf
   _ ≤ B.card * D^(2*n) := lD.Kq Γ D hdeg B n
   _ ≤ _ := Nat.mul_le_mul_right _ (E0 Γ D hD hdeg _ _)
theorem Fd (hΓ : Γ.Connected) (D : ℕ) (hD : 2 ≤ D)
   (hdeg : ∀ v, Fintype.card (Γ.neighborSet v) ≤ D) {n : ℕ} (hn : 0<n)
   (tops : Set (Finset Y))
   (htop : ∀ σ∈tops, σ.card=n+1 ∧ (Γ.induce (σ : Set Y)).Connected)
   (c : aD Y) (hc : c.coeff.support.card ≤ n+1) (s : ℝ) (hs : 0 ≤ s) :
   Nat.card (tZ Γ hΓ n tops c s) ≤
     (n+1) * D^(⌊s * Real.sqrt (n : ℝ)⌋₊+1) * D^(2*n) := by
 exact (Ry Γ hΓ D hD hdeg hn tops htop c s hs).trans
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
noncomputable def f8 (n : ℕ) (t : ℝ) : ℝ :=
 t ^ n / (n.factorial : ℝ)
noncomputable def jf (n : ℕ) (t : ℝ) : ℝ :=
 ∑ i ∈ Finset.range n, f8 (i + 1) t
lemma nD (n : ℕ) : Continuous (f8 n) := by
 unfold f8
 fun_prop
lemma wO (n : ℕ) : Continuous (jf n) := by
 unfold jf
 exact continuous_finsetSum _ fun _ _ => nD _
@[simp] lemma XD (t : ℝ) : f8 0 t = 1 := by
 simp [f8]
@[simp] lemma XC (t : ℝ) : jf 0 t = 0 := by
 simp [jf]
@[simp] lemma Vg (t : ℝ) : f8 1 t = t := by
 simp [f8]
lemma z6 (n : ℕ) (b : ℝ) :
   (∫ t in 0..b, f8 n t) = f8 (n + 1) b := by
 unfold f8
 rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero n),
   sub_zero, div_div, Nat.factorial_succ]
 simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
lemma Ov (n : ℕ) (b : ℝ) :
   (∫ t in 0..b, jf n t) + b = jf (n + 1) b := by
 unfold jf
 rw [intervalIntegral.integral_finsetSum (fun i _ =>
   (nD (i + 1)).intervalIntegrable 0 b)]
 simp only [z6]
 rw [Finset.sum_range_succ']
 simp only [zero_add, Vg]
lemma NU (n : ℕ) (b c ε : ℝ) :
   (∫ t in 0..b, c * f8 n t - ε * jf n t) - ε * b =
     c * f8 (n + 1) b - ε * jf (n + 1) b := by
 have hc : IntervalIntegrable (fun t => c * f8 n t) volume 0 b :=
   (continuous_const.mul (nD n)).intervalIntegrable 0 b
 have he : IntervalIntegrable (fun t => ε * jf n t) volume 0 b :=
   (continuous_const.mul (wO n)).intervalIntegrable 0 b
 rw [intervalIntegral.integral_sub hc he,
   intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
   z6]
 have h := Ov n b
 rw [← h]
 ring
theorem DN
   (M : ℕ → ℝ → ℝ) (n : ℕ) (L ε : ℝ)
   (hmono : ∀ k, Monotone (M k))
   (hstep : ∀ k < n, ∀ b ∈ Set.Icc 0 L,
     (∫ t in 0..b, M k t) - ε * b ≤ M (k + 1) b) :
   ∀ k ≤ n, ∀ b ∈ Set.Icc 0 L,
     M 0 0 * f8 k b - ε * jf k b ≤ M k b := by
 intro k
 induction k with
 | zero =>
     intro _ b hb
     simpa using hmono 0 hb.1
 | succ k ih =>
     intro hk b hb
     have hk' : k ≤ n := Nat.le_trans (Nat.le_succ k) hk
     have hm :
         (∫ t in 0..b, M 0 0 * f8 k t - ε * jf k t) ≤
           ∫ t in 0..b, M k t := by
       apply intervalIntegral.integral_mono_on hb.1
         (((continuous_const.mul (nD k)).sub
           (continuous_const.mul (wO k))).intervalIntegrable 0 b)
         (hmono k).intervalIntegrable
       intro t ht
       exact ih hk' t ⟨ht.1, ht.2.trans hb.2⟩
     have hs := hstep k (Nat.lt_of_succ_le hk) b hb
     rw [← NU k b (M 0 0) ε]
     linarith
theorem Fv
   (A V μ M ε E : ℝ) (hVA : V < A) (hV : 0 ≤ V)
   (hμM : μ ≤ M) (hbound : A * M ≤ V * μ + ε * E) :
   M ≤ E / (A - V) * ε := by
 have hpos : 0 < A - V := sub_pos.mpr hVA
 have hmul : V * μ ≤ V * M := mul_le_mul_of_nonneg_left hμM hV
 have h : (A - V) * M ≤ ε * E := by nlinarith
 have h' : M ≤ (ε * E) / (A - V) := (le_div_iff₀ hpos).2 (by nlinarith)
 convert h' using 1
 ring
def oB (D : ℕ) : ℕ := (4 * D ^ 3 + D + 3) ^ 2
lemma Nj {t : ℕ} (ht : 6 ≤ t) : (t + 1) ^ 2 ≤ 2 ^ t := by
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
lemma Mh (D n : ℕ) :
   ⌊(4 * (D : ℝ) ^ 2) * Real.sqrt (n : ℝ)⌋₊ ≤
     4 * D ^ 2 * (Nat.sqrt n + 1) := by
 have hnonneg : 0 ≤ (4 * (D : ℝ) ^ 2) * Real.sqrt (n : ℝ) := by positivity
 have hfloor := Nat.floor_le hnonneg
 have hroot := (real_sqrt_lt_nat_sqrt_succ n).le
 have hmul := mul_le_mul_of_nonneg_left hroot (by positivity : (0 : ℝ) ≤ 4 * (D : ℝ) ^ 2)
 have h : (⌊(4 * (D : ℝ) ^ 2) * Real.sqrt (n : ℝ)⌋₊ : ℝ) ≤
     4 * (D : ℝ) ^ 2 * ((Nat.sqrt n : ℝ) + 1) := hfloor.trans hmul
 exact_mod_cast h
theorem Jx (D n : ℕ) (hD : 2 ≤ D)
   (hn : oB D ≤ n) :
   (n + 1) * D ^ (⌊(4 * (D : ℝ) ^ 2) * Real.sqrt (n : ℝ)⌋₊ + 1) < 2 ^ n := by
 let t := Nat.sqrt n
 have ht : 4 * D ^ 3 + D + 3 ≤ t := Nat.le_sqrt'.mpr hn
 have htp : 6 ≤ t := by
   have hcube : 1 ≤ D ^ 3 := Nat.one_le_pow 3 D (by omega)
   omega
 have hnt : n + 1 ≤ 2 ^ t :=
   (Nat.succ_le_succ_sqrt' n).trans (Nj htp)
 have hfloor := Mh D n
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
theorem Qz (D n : ℕ) (hD : 2 ≤ D)
   (hn : oB D ≤ n) :
   ((n + 1 : ℕ) : ℝ) * (D : ℝ) ^
      (⌊(4 * (D : ℝ) ^ 2) * Real.sqrt (n : ℝ)⌋₊ + 1) *
      (D : ℝ) ^ (2 * n) / (n.factorial : ℝ) <
     (2 * (D : ℝ) ^ 2) ^ n / (n.factorial : ℝ) := by
 have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
 apply (div_lt_div_iff_of_pos_right hf).2
 have h := Jx D n hD hn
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
lemma qd (σ : aP K n) : (Γ.induce (σ.val : Set Y)).Connected := by
 obtain ⟨τ,_,hστ,hcard,hct⟩ := hK σ.val σ.property.1
 have he : σ.val=τ := Finset.eq_of_subset_of_card_le hστ (by rw [hcard,σ.property.2])
 exact he.symm ▸ hct
omit [MeasurableSpace X] [Γ.LocallyFinite] in
include hK in
lemma KD
   (Q : aF.cW (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (W : Set (Y →₀ ℝ)) (x : X) :
   aZ Γ Q σ n W x ≤ ENNReal.ofReal (1/(n.factorial : ℝ)) := by
 rw [←Ml (iO Γ σ.val σ.property.2)
   (qU Γ σ.val σ.property.2 (qd Γ hK σ))]
 apply Vq
 rintro _ ⟨v,⟨_,hv,_⟩,rfl⟩
 exact qv _ _ (intrinsicInterior_subset hv)
include hn hK in
lemma TU (D : ℕ) (hD : 2≤D)
   (hdeg : ∀ v,Fintype.card (Γ.neighborSet v)≤D)
   (c : aD Y) (hc : c.coeff.support.card≤n+1) (b : ℝ) (hb : 0≤b) :
   Nat.card (MQ (K := K) (n := n) Γ hΓ c b) ≤
     (n+1)*D^(⌊b*Real.sqrt (n : ℝ)⌋₊+1)*D^(2*n) := by
 let tops : Set (Finset Y) := {s | s∈K.faces ∧ s.card=n+1}
 let f : MQ (K := K) (n := n) Γ hΓ c b → tZ Γ hΓ n tops c b := fun σ=>by
   refine ⟨σ.val.val,σ.val.property,?_⟩
   obtain ⟨v,hv,hvb⟩ := σ.property
   have hvK := (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space
     (show aO σ.val.val∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces from
       ⟨σ.val.val,σ.val.property.1,rfl⟩) (intrinsicInterior_subset hv)
   let p := c8 K ⟨v,hvK⟩
   have hp : p.coeff=v := cw K ⟨v,hvK⟩
   refine ⟨p,?_,?_⟩
   · rw [hp]; exact g5 _ hv
   · rw [←gI Γ hΓ K n c p (dG K ⟨v,hvK⟩),hp]
     exact hvb
 have hf : Function.Injective f := by
   intro σ τ h
   apply Subtype.ext
   apply Subtype.ext
   exact congrArg (fun s : tZ Γ hΓ n tops c b=>s.val) h
 have hfin := n6 Γ hΓ hn tops
   (fun s hs=>⟨hs.2,qd Γ hK ⟨s,hs⟩⟩) c b hb
 let : Finite (tZ Γ hΓ n tops c b) := hfin.to_subtype
 exact (Nat.card_le_card_of_injective f hf).trans
   (Fd Γ hΓ D hD hdeg hn tops
     (fun s hs=>⟨hs.2,qd Γ hK ⟨s,hs⟩⟩) c hc b hb)
include hn hK in
lemma Sb
   (Q : aF.cW (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (μ : Measure X) (B : Set X) (c : aD Y)
   (hc : c.coeff.support.card≤n+1) (b : ℝ) (hb : 0≤b)
   (D : ℕ) (hD : 2≤D) (hdeg : ∀ v,Fintype.card (Γ.neighborSet v)≤D) :
   i9 (n := n) Γ hΓ Q μ B n c b ≤
     ((n+1)*D^(⌊b*Real.sqrt (n : ℝ)⌋₊+1)*D^(2*n) : ℕ) *
       ENNReal.ofReal (1/(n.factorial : ℝ)) * μ B := by
 let F := (lH Γ hΓ hn hK c b hb).toFinset
 have hzero (σ : aP K n) (hσ : σ∉F) (x : X) :
     aZ Γ Q σ n {v | aV Γ hΓ K n c v≤b} x=0 := by
   rw [gX]
   have he : (Q.P.val x∩ cE σ.val)∩{v | aV Γ hΓ K n c v≤b}=∅ := by
     apply Set.eq_empty_iff_forall_notMem.mpr
     rintro v ⟨⟨_,hv⟩,hr⟩
     exact hσ ((lH Γ hΓ hn hK c b hb).mem_toFinset.mpr ⟨v,hv,hr⟩)
   rw [he,measure_empty]
 have hle (x : X) : (∑' σ : aP K n,
       aZ Γ Q σ n {v | aV Γ hΓ K n c v≤b} x) ≤
     (F.card : ℝ≥0∞)*ENNReal.ofReal (1/(n.factorial : ℝ)) := by
   rw [tsum_eq_sum (s := F) (fun σ hσ=>hzero σ hσ x)]
   simpa using Finset.sum_le_sum (s := F) (fun σ _=> KD Γ hK Q σ _ x)
 have hcard : F.card≤(n+1)*D^(⌊b*Real.sqrt (n : ℝ)⌋₊+1)*D^(2*n) := by
   have h := TU Γ hΓ hn hK D hD hdeg c hc b hb
   simpa only [Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card _ (lH Γ hΓ hn hK c b hb),F] using h
 calc
   _ ≤ ∫⁻ _x in B, (F.card : ℝ≥0∞)*ENNReal.ofReal (1/(n.factorial : ℝ)) ∂μ := lintegral_mono hle
   _ = (F.card : ℝ≥0∞)*ENNReal.ofReal (1/(n.factorial : ℝ))*μ B := by simp
   _ ≤ _ := by gcongr
end Sparse.aR
namespace Sparse
open Set MeasureTheory
open scoped ENNReal
lemma EH (F : ℝ → ℝ≥0∞) (hmono : Monotone F)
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
theorem Rw (M : ℕ → ℝ → ℝ≥0∞) (n : ℕ) (r R ε : ℝ)
   (hrR : r≤R) (hε : 0≤ε) (hmono : ∀ k,Monotone (M k))
   (hfin : ∀ k t,M k t<∞)
   (hstep : ∀ k<n,∀ b∈Icc r R,
     (∫⁻ t in Ioo r b,M k t)≤M (k+1) b+ENNReal.ofReal ε*ENNReal.ofReal (b-r)) :
   (M 0 r).toReal* f8 n (R-r)-ε* jf n (R-r)≤(M n R).toReal := by
 let F : ℕ → ℝ → ℝ := fun k t=>(M k (r+t)).toReal
 have hFm k : Monotone (F k) := fun a b hab=>
   ENNReal.toReal_mono (hfin k _).ne (hmono k (add_le_add le_rfl hab))
 have hFs k (hk : k<n) b (hb : b∈Icc 0 (R-r)) :
     (∫ t in 0..b,F k t)-ε*b≤F (k+1) b := by
   have hle := EH (M k) (hmono k) (hfin k) r (r+b) ε
     (by linarith [hb.1]) hε (M (k+1) (r+b)) (hfin _ _) (hstep k hk _ ⟨by linarith [hb.1],by linarith [hb.2]⟩)
   have he : (∫ t in 0..b,F k t) = ∫ t in r..r+b,(M k t).toReal := by
     simpa only [F,add_zero] using intervalIntegral.integral_comp_add_left (a := 0) (b := b) (fun t=>(M k t).toReal) r
   rw [he]
   dsimp [F]
   linarith
 have hi := DN F n (R-r) ε hFm hFs n le_rfl (R-r)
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
local instance : MulAction H (aP K n) := gR K n hact.out
local instance : Countable (aP K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : aP K n) : Finite (MulAction.stabilizer H σ) :=
 gJ K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (aP K n))]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hΓaut : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
variable (hi : ∀ h : H,@Isometry Y Y (bT Γ hΓ).toPseudoEMetricSpace
 (bT Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
def kd (D n : ℕ) (R : ℝ) : ℝ :=
 ((n+1)*D^(⌊R*Real.sqrt (n : ℝ)⌋₊+1)*D^(2*n) : ℕ) / (n.factorial : ℝ)
include hi hn hK hΓaut in
theorem Qv (μ : Measure X) [IsFiniteMeasure μ]
   (hμ : ∀ h : H,MeasurePreserving (fun x : X=>h•x) μ μ)
   {R ε : ℝ} (hR : 0<R) (hε : 0≤ε)
   (Q : aF.bF (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
     (aW Γ hΓ K n) R n)
   (hmin : Q.nO (aW Γ hΓ K n) R
     (fun d P=>(ju Γ μ (g8.k5 (H := H) (T := aP K n)) P d).toReal) ε)
   (c : aD Y) (hc : c.coeff.support.card≤n+1) (B : Set X) (hB : IsClopen B)
   (hdisj : ∀ x,Pairwise (fun h k : H=>Disjoint
     (b9 B (f6 K Γ hΓ (n := n) c (Iic R)) h x)
     (b9 B (f6 K Γ hΓ (n := n) c (Iic R)) k x)))
   (r : ℝ) (hr : 0≤r) (hrR : r≤R)
   (D : ℕ) (hD : 2≤D) (hdeg : ∀ v,Fintype.card (Γ.neighborSet v)≤D) :
   f8 n (R-r) * (i9 (n := n) Γ hΓ (Q.pair 0) μ B 0 c r).toReal ≤
     kd D n R * (μ B).toReal + ε* jf n (R-r) := by
 have hdim j (hj : j≤n) x t (ht : t∈((Q.pair j).T.val x).complex.faces)
     (htp : convexHull ℝ (t : Set (Y →₀ ℝ))⊆(Q.pair j).P.val x) : t.card≤j+1 := by
   apply (Q.point x).jG _ hj ht htp
   rintro _ ⟨s,hs,rfl⟩
   obtain ⟨τ,_,hst,hcard,_⟩ := hK s hs
   exact Finset.card_image_le.trans ((Finset.card_le_card hst).trans_eq hcard)
 let M : ℕ → ℝ → ℝ≥0∞ := fun j=>
   i9 (n := n) Γ hΓ (Q.pair (min j n)) μ B (min j n) c
 have hmono j : Monotone (M j) := WL Γ hΓ _ _ _ _ _
 have hfin j t : M j t<∞ := by
   apply lt_of_le_of_lt (hmono j (le_max_left t 0))
   exact u9 Γ hΓ hn hK _ μ B _ (hdim _ (min_le_right _ _)) c
     (max t 0) (le_max_right _ _)
 have hstep j (hj : j<n) b (hb : b∈Icc r R) :
     (∫⁻ t in Ioo r b,M j t)≤M (j+1) b+ENNReal.ofReal ε*ENNReal.ofReal (b-r) := by
   simpa only [M,min_eq_left hj.le,min_eq_left (Nat.succ_le_iff.mpr hj)] using
     QZ Γ hΓ hΓaut hi hn hK μ hμ hR hε Q hmin hj c B hB hdisj r b hr hb.2
 have ht := Rw M n r R ε hrR hε hmono hfin hstep
 have htop := Sb Γ hΓ hn hK (Q.pair n) μ B c hc R hR.le D hD hdeg
 have htop' := ENNReal.toReal_mono (by finiteness) htop
 have hv : (i9 (n := n) Γ hΓ (Q.pair n) μ B n c R).toReal ≤
     kd D n R * (μ B).toReal := by
   simpa [kd,ENNReal.toReal_mul,ENNReal.toReal_add,div_eq_mul_inv] using htop'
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
def kS
   (Q : aF.cW (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (j : ℕ) (c : aD Y) (t : ℝ) (x : X) : ℝ≥0∞ :=
 ∑' σ : aP K n,aZ Γ Q σ j
   {v | aV Γ hΓ K n c v≤t} x
omit [Γ.LocallyFinite] in
lemma qw
   (Q : aF.cW (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (j : ℕ) (c : aD Y) (b : ℝ) (σ : aP K n)
   (hσ : σ∉ MQ (K := K) (n := n) Γ hΓ c b) (x : X) :
   aZ Γ Q σ j {v | aV Γ hΓ K n c v≤b} x=0 := by
 rw [gX]
 have he : (Q.P.val x∩ cE σ.val)∩{v | aV Γ hΓ K n c v≤b}=∅ := by
   apply Set.eq_empty_iff_forall_notMem.mpr
   rintro v ⟨⟨_,hv⟩,hr⟩
   exact hσ ⟨v,hv,hr⟩
 rw [he,measure_empty]
include hn hK in
lemma qZ
   (Q : aF.cW (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (j : ℕ) (c : aD Y) (b : ℝ) (hb : 0≤b) :
   IsLocallyConstant (kS (n := n) Γ hΓ Q j c b) := by
 let F := (lH Γ hΓ hn hK c b hb).toFinset
 have he (x : X) : kS (n := n) Γ hΓ Q j c b x =
     ∑ σ∈F,aZ Γ Q σ j {v | aV Γ hΓ K n c v≤b} x := by
   apply tsum_eq_sum
   intro σ hσ
   exact qw Γ hΓ Q j c b σ
     (fun h=>hσ ((lH Γ hΓ hn hK c b hb).mem_toFinset.mpr h)) x
 apply (IsLocallyConstant.iff_eventually_eq _).mpr
 intro x
 have hall : ∀ᶠ y in nhds x,∀ σ∈F,
     aZ Γ Q σ j {v | aV Γ hΓ K n c v≤b} y=
     aZ Γ Q σ j {v | aV Γ hΓ K n c v≤b} x :=
   F.eventually_all.mpr fun σ _=>(oX Γ Q σ j _).eventually_eq x
 filter_upwards [hall] with y hy
 rw [he,he]
 exact Finset.sum_congr rfl hy
omit [Γ.LocallyFinite] in
include hK in
lemma lX
   (Q : aF.cW (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (σ : aP K n) (W : Set (Y →₀ ℝ)) (x : X) :
   aZ Γ Q σ 0 W x = Measure.count
     (bZ σ.val σ.property.2 '' (Q.P.val x∩(cE σ.val∩W))) := by
 apply U8 _ (qU Γ σ.val σ.property.2 (qd Γ hK σ))
 rintro _ ⟨v,⟨_,hv,_⟩,rfl⟩
 exact lB _ _ (intrinsicInterior_subset hv)
omit [Γ.LocallyFinite] in
include hK in
lemma Aw
   (Q : aF.cW (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
   (c : aD Y) (b : ℝ) (x : X)
   (hx : kS (n := n) Γ hΓ Q 0 c b x≠0) :
   1≤ kS (n := n) Γ hΓ Q 0 c b x := by
 have hex : ∃ σ : aP K n,
     aZ Γ Q σ 0 {v | aV Γ hΓ K n c v≤b} x≠0 := by
   by_contra! h
   exact hx (by simp only [kS,h,tsum_zero])
 obtain ⟨σ,hσ⟩ := hex
 rw [lX Γ hK] at hσ
 obtain ⟨v,hv⟩ := Measure.count_ne_zero_iff.mp hσ
 calc
   _ = Measure.count ({v} : Set (Fin (n+1) → ℝ)) := (Measure.count_singleton v).symm
   _ ≤ _ := measure_mono (singleton_subset_iff.mpr hv)
   _ = aZ Γ Q σ 0 {v | aV Γ hΓ K n c v≤b} x :=
     (lX Γ hK Q σ _ x).symm
   _ ≤ _ := ENNReal.le_tsum (f := fun τ : aP K n =>
     aZ Γ Q τ 0 {v | aV Γ hΓ K n c v≤b} x) σ
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
 [Countable H] [IsCancelSMul H Y]
 [TopologicalSpace X] [CompactSpace X] [MulAction H X] [ContinuousConstSMul H X]
 [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)]
local instance : MulAction H (aP K n) := gR K n hact.out
local instance : Countable (aP K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : aP K n) : Finite (MulAction.stabilizer H σ) :=
 gJ K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (aP K n))]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hΓaut : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
variable (hi : ∀ h : H,@Isometry Y Y (bT Γ hΓ).toPseudoEMetricSpace
 (bT Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
include hi hn hK hΓaut in
theorem Qk (μ : Measure X) [IsFiniteMeasure μ]
   (hμ : ∀ h : H,MeasurePreserving (fun x : X=>h•x) μ μ)
   {R ε : ℝ} (hR : 0<R) (hε : 0≤ε)
   (Q : aF.bF (H := H) (X := X)
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
     (aW Γ hΓ K n) R n)
   (hmin : Q.nO (aW Γ hΓ K n) R
     (fun d P=>(ju Γ μ (g8.k5 (H := H) (T := aP K n)) P d).toReal) ε)
   (c : aD Y) (hc : c.coeff.support.card≤n+1) (A : Set X) (hA : IsClopen A)
   (hdisj : ∀ x,Pairwise (fun h k : H=>Disjoint
     (b9 A (f6 K Γ hΓ (n := n) c (Iic R)) h x)
     (b9 A (f6 K Γ hΓ (n := n) c (Iic R)) k x)))
   (r : ℝ) (hr : 0≤r) (hrR : r≤R)
   (D : ℕ) (hD : 2≤D) (hdeg : ∀ v,Fintype.card (Γ.neighborSet v)≤D)
   (hmargin : kd D n R< f8 n (R-r)) :
   (i9 (n := n) Γ hΓ (Q.pair 0) μ A 0 c r).toReal ≤
     jf n (R-r)/(f8 n (R-r)- kd D n R)*ε := by
 let f := kS (n := n) Γ hΓ (Q.pair 0) 0 c r
 let S : Set X := {x | f x≠0}
 have hS : IsClopen S :=
   (qZ Γ hΓ hn hK (Q.pair 0) 0 c r hr).isClopen_fiber 0 |>.compl
 let B := A∩S
 have hB : IsClopen B := hA.inter hS
 have hwin (h : H) (x : X) : b9 B (f6 K Γ hΓ (n := n) c (Iic R)) h x ⊆
     b9 A (f6 K Γ hΓ (n := n) c (Iic R)) h x := by
   unfold b9
   split_ifs with hb ha
   · exact subset_rfl
   · exact False.elim (ha hb.1)
   · exact empty_subset _
   · exact subset_rfl
 have hdisjB x : Pairwise (fun h k : H=>Disjoint
     (b9 B (f6 K Γ hΓ (n := n) c (Iic R)) h x)
     (b9 B (f6 K Γ hΓ (n := n) c (Iic R)) k x)) :=
   fun h k hk=>(hdisj x hk).mono (hwin h x) (hwin k x)
 have he : i9 (n := n) Γ hΓ (Q.pair 0) μ B 0 c r =
     i9 (n := n) Γ hΓ (Q.pair 0) μ A 0 c r := by
   have hh := setLIntegral_eq_of_support_subset (μ := μ.restrict A) (s := S) (f := f)
     (show Function.support f⊆S from subset_rfl)
   rw [Measure.restrict_restrict hS.isClosed.measurableSet,inter_comm] at hh
   exact hh
 have hμle : μ B≤ i9 (n := n) Γ hΓ (Q.pair 0) μ B 0 c r := by
   calc
     _ = ∫⁻ _x in B,(1 : ℝ≥0∞) ∂μ := by simp
     _ ≤ _ := setLIntegral_mono' hB.isClosed.measurableSet fun x hx=>
       Aw Γ hΓ hK (Q.pair 0) c r x hx.2
 have hdim x t (ht : t∈((Q.pair 0).T.val x).complex.faces)
     (htp : convexHull ℝ (t : Set (Y →₀ ℝ))⊆(Q.pair 0).P.val x) : t.card≤0+1 := by
   apply (Q.point x).jG _ (Nat.zero_le n) ht htp
   rintro _ ⟨s,hs,rfl⟩
   obtain ⟨τ,_,hst,hcard,_⟩ := hK s hs
   exact Finset.card_image_le.trans ((Finset.card_le_card hst).trans_eq hcard)
 have hf := u9 Γ hΓ hn hK (Q.pair 0) μ B 0 hdim c r hr
 have hμle' := ENNReal.toReal_mono hf.ne hμle
 have hv := Qv Γ hΓ hΓaut hi hn hK μ hμ hR hε Q hmin c hc
   B hB hdisjB r hr hrR D hD hdeg
 rw [he] at hμle' hv
 exact Fv _ _ _ _ _ _ hmargin
   (by unfold kd; positivity) hμle' hv
end Sparse.aR
namespace Sparse
section
open Set TopologicalSpace
open scoped Pointwise Function
variable {H X : Type*} [Group H] [TopologicalSpace X] [MulAction H X]
lemma zR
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
lemma yJ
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
     obtain ⟨V, hV, hxV, hVD⟩ := zR x g hgone
     refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, ?_⟩
     intro k hk
     rcases Finset.mem_insert.mp hk with rfl | hk
     · exact hVD.mono Set.inter_subset_right (Set.smul_set_mono Set.inter_subset_right)
     · exact (hUD k hk).mono Set.inter_subset_left
         (Set.smul_set_mono Set.inter_subset_left)
theorem yA
   [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
   [ContinuousConstSMul H X] [IsCancelSMul H X]
   (s : Finset H) (hs : 1 ∉ s) :
   ∃ (n : ℕ) (W : Fin n → Clopens X),
     (Set.univ : Set X) ⊆ ⋃ j, (W j : Set X) ∧
     Pairwise (Disjoint on W) ∧
     ∀ j g, g ∈ s → Disjoint (W j : Set X) (g • (W j : Set X)) := by
 classical
 choose U hU hx hD using fun x : X => yJ x s hs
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
lemma Nt (W : Finset Y) (U : Set (Y →₀ ℝ))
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
 rw [Finsupp.mem_support_iff,← he,aF.Bq,inv_smul_smul]
 exact Finsupp.mem_support_iff.mp hw
variable {X : Type*} [TopologicalSpace X] [MulAction H X]
omit [IsCancelSMul H Y] [TopologicalSpace X] in
lemma M8 (A : Set X) (U : Set (Y →₀ ℝ))
   (hA : ∀ g : H,g≠1 → ¬Disjoint U (aF.push g '' U) →
     Disjoint A (g•A)) :
   ∀ x,Pairwise (fun h k : H=>Disjoint
     (b9 A U h x) (b9 A U k x)) := by
 intro x h k hne
 by_cases hh : h⁻¹•x∈A
 · by_cases hk : k⁻¹•x∈A
   · simp only [b9,hh,hk,if_pos]
     apply Set.disjoint_left.mpr
     rintro p ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
     have hd : h⁻¹*k≠1 := fun he=>hne (inv_mul_eq_one.mp he)
     have hc : ¬Disjoint U (aF.push (h⁻¹*k) '' U) := by
       apply Set.not_disjoint_iff.mpr
       refine ⟨u,hu,v,hv,?_⟩
       rw [aF.Qg,he,aF.qB]
     have ha := Set.disjoint_left.mp (hA _ hd hc) hh
     apply ha
     refine ⟨k⁻¹•x,hk,?_⟩
     simp [mul_smul]
   · simp [b9,hk]
 · simp [b9,hh]
lemma zY
   [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
   [ContinuousConstSMul H X] [IsCancelSMul H X]
   (W : Finset Y) (U : Set (Y →₀ ℝ))
   (hU : ∀ p∈U,p≠0 ∧ p.support⊆W) :
   ∃ (m : ℕ) (A : Fin m → TopologicalSpace.Clopens X),
     (univ : Set X)⊆⋃ i,(A i : Set X) ∧
     Pairwise (fun i j=>Disjoint (A i : Set X) (A j : Set X)) ∧
     ∀ i x,Pairwise (fun h k : H=>Disjoint
       (b9 (A i : Set X) U h x) (b9 (A i : Set X) U k x)) := by
 let S := (show ({h : H | ¬Disjoint U (aF.push h '' U)} \ {1}).Finite from
   (Nt W U hU).sdiff).toFinset
 have hS : 1∉S := by simp [S]
 obtain ⟨m,A,hcover,hdisj,hsep⟩ := yA (X := X) S hS
 refine ⟨m,A,hcover,?_,?_⟩
 · exact fun i j hij=>TopologicalSpace.Clopens.coe_disjoint.mpr (hdisj hij)
 · intro i
   apply M8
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
lemma Bn (c : aD Y) {R : ℝ} (hR : 0≤R) :
   ∃ (m : ℕ) (A : Fin m → TopologicalSpace.Clopens X),
     (univ : Set X)⊆⋃ i,(A i : Set X) ∧
     Pairwise (fun i j=>Disjoint (A i : Set X) (A j : Set X)) ∧
     ∀ i x,Pairwise (fun h k : H=>Disjoint
       (b9 (A i : Set X) (f6 K Γ hΓ (n := n) c (Iic R)) h x)
       (b9 (A i : Set X) (f6 K Γ hΓ (n := n) c (Iic R)) k x)) := by
 apply zY (jA Γ c n R)
 rintro v ⟨hv,hball⟩
 let p := c8 K ⟨v,hv⟩
 have hp : p.coeff=v := cw K _
 have hpK := dG K ⟨v,hv⟩
 change aV Γ hΓ K n c v≤R at hball
 rw [← hp,gI Γ hΓ K n _ p hpK] at hball
 rw [← hp]
 exact ⟨Finsupp.support_nonempty_iff.mp p.gC,
   Bd Γ hΓ hn K hK c p hpK hR hball⟩
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
 [Countable H] [IsCancelSMul H Y]
 [TopologicalSpace X] [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
 [MulAction H X] [ContinuousConstSMul H X] [IsCancelSMul H X]
 [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)]
local instance : MulAction H (aP K n) := gR K n hact.out
local instance : Countable (aP K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : aP K n) : Finite (MulAction.stabilizer H σ) :=
 gJ K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (aP K n))]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hΓaut : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
variable (hi : ∀ h : H,@Isometry Y Y (bT Γ hΓ).toPseudoEMetricSpace
 (bT Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
include hi hn hK hΓaut in
theorem E9 (μ : Measure X) [IsFiniteMeasure μ]
   (hμ : ∀ h : H,MeasurePreserving (fun x : X=>h•x) μ μ)
   {R : ℝ} (hR : 0<R) (c : aD Y) (hc : c.coeff.support.card≤n+1)
   (r : ℝ) (hr : 0≤r) (hrR : r≤R)
   (D : ℕ) (hD : 2≤D) (hdeg : ∀ v,Fintype.card (Γ.neighborSet v)≤D)
   (hmargin : kd D n R< f8 n (R-r)) :
   ∃ C : ℝ,0≤C ∧ ∀ (ε : ℝ),0≤ε →
     ∀ Q : aF.bF (H := H) (X := X)
       (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
       (aW Γ hΓ K n) R n,
     Q.nO (aW Γ hΓ K n) R
       (fun d P=>(ju Γ μ (g8.k5 (H := H) (T := aP K n)) P d).toReal) ε →
     (i9 (n := n) Γ hΓ (Q.pair 0) μ univ 0 c r).toReal≤C*ε := by
 obtain ⟨m,A,hcover,hdisj,hactive⟩ := Bn (H := H) (X := X) Γ hΓ hn hK c hR.le
 let C := jf n (R-r)/(f8 n (R-r)- kd D n R)
 have hC : 0≤C := by
   apply div_nonneg _ (sub_pos.mpr hmargin).le
   apply Finset.sum_nonneg
   intro i _
   exact div_nonneg (pow_nonneg (sub_nonneg.mpr hrR) _) (Nat.cast_nonneg _)
 refine ⟨m*C,mul_nonneg (Nat.cast_nonneg _) hC,?_⟩
 intro ε hε Q hmin
 have hdim x t (ht : t∈((Q.pair 0).T.val x).complex.faces)
     (htp : convexHull ℝ (t : Set (Y →₀ ℝ))⊆(Q.pair 0).P.val x) : t.card≤0+1 := by
   apply (Q.point x).jG _ (Nat.zero_le n) ht htp
   rintro _ ⟨s,hs,rfl⟩
   obtain ⟨τ,_,hst,hcard,_⟩ := hK s hs
   exact Finset.card_image_le.trans ((Finset.card_le_card hst).trans_eq hcard)
 have hu : (⋃ i,(A i : Set X))=univ := Set.eq_univ_iff_forall.mpr fun x=>hcover (Set.mem_univ x)
 have he : i9 (n := n) Γ hΓ (Q.pair 0) μ univ 0 c r=
     ∑ i : Fin m,i9 (n := n) Γ hΓ (Q.pair 0) μ (A i : Set X) 0 c r := by
   unfold i9
   rw [← hu,lintegral_iUnion (fun i=>(A i).isClosed.measurableSet) hdisj,tsum_fintype]
 rw [he,ENNReal.toReal_sum (fun i _=>(u9 Γ hΓ hn hK (Q.pair 0) μ
   (A i : Set X) 0 hdim c r hr).ne)]
 calc
   _ ≤ ∑ _i : Fin m,C*ε := Finset.sum_le_sum fun i _=>
     Qk Γ hΓ hΓaut hi hn hK μ hμ hR hε Q hmin c hc
       (A i : Set X) (A i).isClopen (hactive i) r hr hrR D hD hdeg hmargin
   _ = (m*C)*ε := by simp [mul_assoc]
end
lemma Kp (D n : ℕ) (hD : 2≤D) (hn : oB D≤n) :
   kd D n (4*(D : ℝ)^2)<
     f8 n (4*(D : ℝ)^2-2*(D : ℝ)^2) := by
 have he : 4*(D : ℝ)^2-2*(D : ℝ)^2=2*(D : ℝ)^2 := by ring
 simpa [kd,f8,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,he] using
   Qz D n hD hn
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
lemma BW (s : Finset Y) {p : Y →₀ ℝ}
   (hp : p∈affineSpan ℝ (convexHull ℝ (aO s : Set (Y →₀ ℝ)))) :
   lT p=1 ∧ ∀ y∉s,p y=0 := by
 rw [affineSpan_convexHull] at hp
 refine affineSpan_induction (p := fun p : Y →₀ ℝ=>
   lT p=1 ∧ ∀ y∉s,p y=0) hp ?_ ?_
 · intro q hq
   obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
   refine ⟨by simp,?_⟩
   intro z hz
   simp [show y≠z from fun he=>hz (he ▸ hy)]
 · intro a u v w hu hv hw
   change lT (a•(u-v)+w)=1 ∧ ∀ y∉s,(a•(u-v)+w) y=0
   constructor
   · simp [map_add,map_smul,map_sub,hu.1,hv.1,hw.1]
   · intro y hy
     simp [hu.2 y hy,hv.2 y hy,hw.2 y hy]
lemma AO (s : Finset Y) (p : aD Y)
   (hs : p.coeff.support⊆s) (hp : ∀ y∈s,0<p.coeff y) :
   p.coeff∈ cE s := by
 let C := convexHull ℝ (aO s : Set (Y →₀ ℝ))
 have hC : C= c9 s := by
   dsimp [C,aO]
   rw [Finset.coe_image,cO]
 have hpC : p.coeff∈C := hC ▸ ⟨p.nonneg,by simpa using p.total,hs⟩
 let q : affineSpan ℝ C := ⟨p.coeff,(subset_affineSpan ℝ C hpC)⟩
 let U : Set (affineSpan ℝ C) := ⋂ y : s,
   (fun v : affineSpan ℝ C=>v.val y.val) ⁻¹' Ioi 0
 have hU : IsOpen U := isOpen_iInter_of_finite fun y=>isOpen_Ioi.preimage
   ((oD y.val).continuous.comp continuous_subtype_val)
 have hq : q∈U := Set.mem_iInter.mpr fun y=>hp y.val y.property
 have hUC : U⊆(Subtype.val ⁻¹' C) := by
   intro v hv
   have ha := BW s v.property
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
lemma w8 (p : aD Y) :
   p.coeff∈ cE p.coeff.support :=
 AO _ p subset_rfl fun y hy=>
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
lemma Fw (x : X) {v : Y →₀ ℝ}
   (hv : v∈(Q.pair 0).P.val x) : ∃ σ : aP K n,v∈ cE σ.val := by
 have hvK : v∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
   ((Q.pair 0).T.val x).jC ▸ ((Q.pair 0).P.marked x).subset_space hv
 let p := c8 K ⟨v,hvK⟩
 have hp : p.coeff=v := cw K _
 have hs := dG K ⟨v,hvK⟩
 have hf : aO p.coeff.support∈
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces := ⟨_,hs,rfl⟩
 have hmem : v∈convexHull ℝ (aO p.coeff.support : Set (Y →₀ ℝ)) := by
   rw [← hp,aO,Finset.coe_image,p.j8]
 have hl := (Q.point x).qP (i := n) le_rfl hv
   (show aO p.coeff.support∈((Q.point x).T n).faces by
     change _∈((Q.pair n).T.val x).complex.faces
     rw [Q.top]; exact hf)
   (show convexHull ℝ (aO p.coeff.support : Set (Y →₀ ℝ))⊆(Q.point x).Z n by
     change _⊆(Q.pair n).P.val x
     rw [Q.qG]
     exact (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space hf) hmem
 have hlow : n+1≤p.coeff.support.card := hl.trans Finset.card_image_le
 have hcard : p.coeff.support.card=n+1 := le_antisymm (hK _ hs) hlow
 exact ⟨⟨p.coeff.support,hs,hcard⟩,hp ▸ w8 p⟩
local instance : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
local instance : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
omit [Group H] [MulAction H Y] [TopologicalSpace X] [MulAction H X] in
lemma Tm {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
   (E : Set (Y →₀ ℝ)) (hE : ∀ p∈E,p.support⊆s) :
   Measure.count (bZ s hs '' E)=Measure.count E := by
 have he : dW s hs '' (bZ s hs '' E)=E := by
   ext p
   constructor
   · rintro ⟨q,⟨v,hv,rfl⟩,rfl⟩
     rwa [j3 s hs (hE v hv)]
   · intro hp
     exact ⟨bZ s hs p,⟨p,hp,rfl⟩,j3 s hs (hE p hp)⟩
 rw [← Measure.count_injective_image (xZ s hs),he]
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
lemma Tf (x : X) (c : aD Y) (b : ℝ) :
   Measure.count ((Q.pair 0).P.val x∩{v | aV Γ hΓ K n c v≤b})≤
     kS (n := n) Γ hΓ (Q.pair 0) 0 c b x := by
 have hd : ∀ s∈K.faces,s.card≤n+1 := by
   intro s hs
   obtain ⟨τ,_,hst,hc,_⟩ := hK s hs
   exact (Finset.card_le_card hst).trans_eq hc
 have hh : (Q.pair 0).P.val x∩{v | aV Γ hΓ K n c v≤b}⊆
     ⋃ σ : aP K n,(Q.pair 0).P.val x∩
       (cE σ.val∩{v | aV Γ hΓ K n c v≤b}) := by
   rintro v ⟨hv,hb⟩
   obtain ⟨σ,hσ⟩ := Fw Q hd x hv
   exact Set.mem_iUnion.mpr ⟨σ,hv,hσ,hb⟩
 calc
   _ ≤ _ := measure_mono hh
   _ ≤ ∑' σ : aP K n,Measure.count ((Q.pair 0).P.val x∩
       (cE σ.val∩{v | aV Γ hΓ K n c v≤b})) := measure_iUnion_le _
   _ = _ := by
     unfold kS
     apply tsum_congr
     intro σ
     rw [lX Γ hK,Tm]
     exact fun p hp=> g5 _ hp.2.1
end
section
variable {Y : Type*} [DecidableEq Y]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable (Γ : SimpleGraph Y) (hΓ : Γ.Connected) (hn : 0<n)
include hn in
lemma zD (σ : aP K n) {r : ℝ} (hr : 0<r) :
   ∃ C : Finset (aD Y),
     (∀ c∈C,c.coeff.support⊆σ.val) ∧
     ∀ v∈convexHull ℝ (aO σ.val : Set (Y →₀ ℝ)),
       ∃ c∈C,aV Γ hΓ K n c v≤r := by
 let := bT Γ hΓ
 let := aD.nV n hn (iG Γ hΓ)
 let S : Set (aD Y) := {p | p.coeff.support⊆σ.val}
 have hSc : IsCompact S := q7 σ.val n hn (iG Γ hΓ)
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
 let p := c8 K ⟨v,hvK⟩
 have hp : p.coeff=v := cw K _
 have hps : p.coeff.support⊆σ.val := by
   have hh := hv
   rw [aO,Finset.coe_image,cO,← hp] at hh
   exact hh.2.2
 obtain ⟨c,hc,hpc⟩ := Set.mem_iUnion₂.mp (hcoverT hps)
 refine ⟨c,hT.mem_toFinset.mpr hc,?_⟩
 rw [← hp,gI Γ hΓ K n c p (dG K ⟨v,hvK⟩)]
 exact (aD.QG n p c) ▸ hpc.le
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
 [Countable H] [IsCancelSMul H Y]
 [TopologicalSpace X] [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
 [MulAction H X] [ContinuousConstSMul H X] [IsCancelSMul H X]
 [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)]
local instance : MulAction H (aP K n) := gR K n hact.out
local instance : Countable (aP K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : aP K n) : Finite (MulAction.stabilizer H σ) :=
 gJ K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (aP K n))]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hΓaut : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
variable (hi : ∀ h : H,@Isometry Y Y (bT Γ hΓ).toPseudoEMetricSpace
 (bT Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
local instance : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
local instance : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
include hi hn hK hΓaut in
lemma JX (μ : Measure X) [IsFiniteMeasure μ]
   (hμ : ∀ h : H,MeasurePreserving (fun x : X=>h•x) μ μ)
   (D : ℕ) (hD : 2≤D) (hdeg : ∀ v,Fintype.card (Γ.neighborSet v)≤D)
   (hlarge : oB D≤n) (σ : aP K n) :
   ∃ C : ℝ,0≤C ∧ ∀ (ε : ℝ),0≤ε →
     ∀ Q : aF.bF (H := H) (X := X)
       (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
       (aW Γ hΓ K n) (4*(D : ℝ)^2) n,
     Q.nO (aW Γ hΓ K n) (4*(D : ℝ)^2)
       (fun d P=>(ju Γ μ (g8.k5 (H := H) (T := aP K n)) P d).toReal) ε →
     (∫⁻ x,Measure.count ((Q.pair 0).P.val x∩
       convexHull ℝ (aO σ.val : Set (Y →₀ ℝ))) ∂μ).toReal≤C*ε := by
 have hDp : 0<(D : ℝ) := by exact_mod_cast (show 0<D by omega)
 have hRp : 0<4*(D : ℝ)^2 := by positivity
 have hrp : 0<2*(D : ℝ)^2 := by positivity
 have hrR : 2*(D : ℝ)^2≤4*(D : ℝ)^2 := by nlinarith [sq_nonneg (D : ℝ)]
 obtain ⟨T,hT,hcover⟩ := zD Γ hΓ hn σ hrp
 have hc : ∀ c∈T,c.coeff.support.card≤n+1 := fun c hc=>
   (Finset.card_le_card (hT c hc)).trans_eq σ.property.2
 have hh : ∀ c : T,∃ C : ℝ,0≤C ∧ ∀ (ε : ℝ),0≤ε →
     ∀ Q : aF.bF (H := H) (X := X)
       (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
       (aW Γ hΓ K n) (4*(D : ℝ)^2) n,
     Q.nO (aW Γ hΓ K n) (4*(D : ℝ)^2)
       (fun d P=>(ju Γ μ (g8.k5 (H := H) (T := aP K n)) P d).toReal) ε →
     (i9 (n := n) Γ hΓ (Q.pair 0) μ univ 0 c.val (2*(D : ℝ)^2)).toReal≤C*ε :=
   fun c=> E9 Γ hΓ hΓaut hi hn hK μ hμ hRp c.val
     (hc c.val c.property) _ hrp.le hrR D hD hdeg (Kp D n hD hlarge)
 choose C hC hbound using hh
 refine ⟨∑ c : T,C c,Finset.sum_nonneg (fun c _=>hC c),?_⟩
 intro ε hε Q hmin
 have hdim x t (ht : t∈((Q.pair 0).T.val x).complex.faces)
     (htp : convexHull ℝ (t : Set (Y →₀ ℝ))⊆(Q.pair 0).P.val x) : t.card≤0+1 := by
   apply (Q.point x).jG _ (Nat.zero_le n) ht htp
   rintro _ ⟨s,hs,rfl⟩
   obtain ⟨τ,_,hst,hcard,_⟩ := hK s hs
   exact Finset.card_image_le.trans ((Finset.card_le_card hst).trans_eq hcard)
 have hf c : i9 (n := n) Γ hΓ (Q.pair 0) μ univ 0 c (2*(D : ℝ)^2)<⊤ :=
   u9 Γ hΓ hn hK (Q.pair 0) μ univ 0 hdim c _ hrp.le
 have hp x : Measure.count ((Q.pair 0).P.val x∩
       convexHull ℝ (aO σ.val : Set (Y →₀ ℝ)))≤
     ∑ c : T,kS (n := n) Γ hΓ (Q.pair 0) 0 c.val (2*(D : ℝ)^2) x := by
   have hsub : (Q.pair 0).P.val x∩
       convexHull ℝ (aO σ.val : Set (Y →₀ ℝ))⊆
       ⋃ c : T,(Q.pair 0).P.val x∩{v | aV Γ hΓ K n c.val v≤2*(D : ℝ)^2} := by
     rintro v ⟨hv,hs⟩
     obtain ⟨c,hc,hcv⟩ := hcover v hs
     exact Set.mem_iUnion.mpr ⟨⟨c,hc⟩,hv,hcv⟩
   exact (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
     (Finset.sum_le_sum fun c _=> Tf Γ hΓ hK Q x c.val _))
 have hint : (∫⁻ x,Measure.count ((Q.pair 0).P.val x∩
       convexHull ℝ (aO σ.val : Set (Y →₀ ℝ))) ∂μ)≤
     ∑ c : T,i9 (n := n) Γ hΓ (Q.pair 0) μ univ 0 c.val (2*(D : ℝ)^2) := by
   apply (lintegral_mono hp).trans_eq
   rw [lintegral_finsetSum _ (fun c _=>(qZ Γ hΓ hn hK
     (Q.pair 0) 0 c.val _ hrp.le).continuous.measurable)]
   apply Finset.sum_congr rfl
   intro c _
   simp only [i9,Measure.restrict_univ,kS]
 calc
   _ ≤ (∑ c : T,i9 (n := n) Γ hΓ (Q.pair 0) μ univ 0 c.val (2*(D : ℝ)^2)).toReal :=
     ENNReal.toReal_mono (by simp [ne_of_lt (hf _)]) hint
   _ = ∑ c : T,(i9 (n := n) Γ hΓ (Q.pair 0) μ univ 0 c.val (2*(D : ℝ)^2)).toReal :=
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
lemma oM (σ : aP K n) (x : X) :
   ((Q.pair 0).P.val x∩convexHull ℝ (aO σ.val : Set (Y →₀ ℝ))).Finite := by
 let L := Cuts.bC (Cuts.gP ((Q.pair 0).T.val x).complex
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
   change v∈(Cuts.bC (Cuts.gP ((Q.pair 0).T.val x).complex
     ((Q.pair 0).P.val x)) (convexHull ℝ (aO σ.val : Set (Y →₀ ℝ)))).space
   rw [(Q.pair 0).P.yF _ hs]
   exact hv
 obtain ⟨t,ht,hvt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hvL
 have hc : t.card≤0+1 := (Q.point x).jG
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
local instance : MulAction H (aP K n) := gR K n hact.out
local instance : Countable (aP K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : aP K n) : Finite (MulAction.stabilizer H σ) :=
 gJ K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (aP K n))]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hΓaut : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
variable (hi : ∀ h : H,@Isometry Y Y (bT Γ hΓ).toPseudoEMetricSpace
 (bT Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
local instance : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
local instance : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
include hi hn hK hΓaut in
theorem Ju (μ : Measure X) [IsFiniteMeasure μ]
   (hμ : ∀ h : H,MeasurePreserving (fun x : X=>h•x) μ μ)
   (D : ℕ) (hD : 2≤D) (hdeg : ∀ v,Fintype.card (Γ.neighborSet v)≤D)
   (hlarge : oB D≤n)
   (F : Finset (Finset Y)) (hF : ∀ s∈F,s∈K.faces)
   (hrep : ∀ s∈K.faces,∃ h : H,∃ τ∈F,s=τ.map (MulAction.toPerm h).toEmbedding) :
   ∃ C : aP K n → ℝ,(∀ σ,0≤C σ) ∧ ∀ ε : ℝ,0<ε →
     ∃ Q : aF.bF (H := H) (X := X)
       (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
       (aW Γ hΓ K n) (4*(D : ℝ)^2) n,
     ∀ σ : aP K n,
       (∫ x,(Measure.count ((Q.pair 0).P.val x∩
         convexHull ℝ (aO σ.val : Set (Y →₀ ℝ)))).toReal ∂μ)≤C σ*ε := by
 have hall := JX Γ hΓ hΓaut hi hn hK μ hμ D hD hdeg hlarge
 choose C hC hbound using hall
 refine ⟨C,hC,?_⟩
 intro ε hε
 let := bT Γ hΓ
 have hDp : 0<(D : ℝ) := by exact_mod_cast (show 0<D by omega)
 have hRp : 0<4*(D : ℝ)^2 := by positivity
 obtain ⟨Q,hQ⟩ := Db Γ hΓ rfl hn K hK hact.out hi
   F hF hrep μ (g8.k5 (H := H) (T := aP K n)) hRp hε
 refine ⟨Q,?_⟩
 intro σ
 have hmeas : Measurable (fun x=>Measure.count ((Q.pair 0).P.val x∩
     convexHull ℝ (aO σ.val : Set (Y →₀ ℝ)))) :=
   (((Q.pair 0).P.kT (aO σ.val) ⟨_,σ.property.1,rfl⟩
     _ subset_rfl).comp (fun A=>Measure.count A)).continuous.measurable
 have hd : ∀ s∈K.faces,s.card≤n+1 := by
   intro s hs
   obtain ⟨τ,_,hst,hc,_⟩ := hK s hs
   exact (Finset.card_le_card hst).trans_eq hc
 have hfinite' x : Measure.count ((Q.pair 0).P.val x∩
     convexHull ℝ (aO σ.val : Set (Y →₀ ℝ)))<⊤ :=
   Measure.count_apply_lt_top.mpr (oM Q hd σ x)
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
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma rE {F : Finset E} (hF : F.Nonempty) :
   ∑ _x ∈ F, (F.card : ℝ)⁻¹ = 1 := by
 simp [ne_of_gt (Nat.cast_pos.mpr hF.card_pos : (0:ℝ)<F.card)]
lemma xG (F : Finset E) :
   bY F = ∑ x ∈ F, (F.card : ℝ)⁻¹ • x := by
 simp only [bY,Finset.smul_sum]
lemma JK (K : Geometry.SimplicialComplex ℝ E)
   {Z : Set E} (hZ : bU K Z) {F : Finset E} (hF : F ∈ K.faces) :
   bY F ∈ Z ↔ convexHull ℝ (F : Set E) ⊆ Z := by
 constructor
 · intro hm
   obtain ⟨T,hT,hmt,hTZ⟩ := hZ _ hm
   rw [xG] at hmt
   have hFT := kN K hF hT (fun _ => (F.card : ℝ)⁻¹)
     (fun _ _ => inv_pos.mpr (Nat.cast_pos.mpr (K.nonempty_of_mem_faces hF).card_pos))
     (rE (K.nonempty_of_mem_faces hF)) hmt
   exact (convexHull_mono hFT).trans hTZ
 · exact fun hh => hh (d6 (K.nonempty_of_mem_faces hF))
lemma Jv (K : Geometry.SimplicialComplex ℝ E)
   {Z : Set E} (hZ : bU K Z) {F G : Finset E}
   (hF : F ∈ K.faces) (hG : G ∈ K.faces) (hFG : F ⊆ G)
   (hmF : bY F ∉ Z) (hmG : bY G ∉ Z) :
   Disjoint (segment ℝ (bY F) (bY G)) Z := by
 apply Set.disjoint_left.mpr
 rintro q ⟨a,b,ha,hb,hab,rfl⟩ hq
 by_cases hb0 : b=0
 · have ha1 : a=1 := by linarith
   simp only [ha1,hb0,one_smul,zero_smul,add_zero] at hq
   exact hmF hq
 have hbpos : 0<b := lt_of_le_of_ne hb (Ne.symm hb0)
 let u : E → ℝ := fun x => if x ∈ F then (F.card : ℝ)⁻¹ else 0
 let w : E → ℝ := fun x => a*u x + b*(G.card : ℝ)⁻¹
 have hu : ∑ x ∈ G, u x = 1 := by
   calc
     _ = ∑ x ∈ F, u x := (Finset.sum_subset hFG (fun x _ hx => by simp [u,hx])).symm
     _ = ∑ _x ∈ F, (F.card : ℝ)⁻¹ := Finset.sum_congr rfl (fun x hx => by simp [u,hx])
     _ = 1 := rE (K.nonempty_of_mem_faces hF)
 have hvec : ∑ x ∈ G, u x • x = bY F := by
   calc
     _ = ∑ x ∈ F, u x • x :=
       (Finset.sum_subset hFG (fun x _ hx => by simp [u,hx])).symm
     _ = ∑ x ∈ F, (F.card : ℝ)⁻¹ • x :=
       Finset.sum_congr rfl (fun x hx => by simp [u,hx])
     _ = _ := (xG F).symm
 have hw : ∀ x ∈ G, 0 < w x := by
   intro x _
   have hux : 0 ≤ u x := by dsimp [u]; split_ifs <;> positivity
   exact add_pos_of_nonneg_of_pos (mul_nonneg ha hux)
     (mul_pos hbpos (inv_pos.mpr (Nat.cast_pos.mpr (K.nonempty_of_mem_faces hG).card_pos)))
 have hws : ∑ x ∈ G, w x = 1 := by
   simp only [w,Finset.sum_add_distrib,← Finset.mul_sum,hu,
     rE (K.nonempty_of_mem_faces hG),mul_one]
   exact hab
 have heq : ∑ x ∈ G, w x • x = a • bY F + b • bY G := by
   simp only [w,add_smul,mul_smul,Finset.sum_add_distrib,← Finset.smul_sum,hvec,
     ← xG]
 obtain ⟨T,hT,hqT,hTZ⟩ := hZ _ hq
 rw [← heq] at hqT
 have hGT := kN K hG hT w hw hws hqT
 exact hmG (hTZ (convexHull_mono hGT (d6 (K.nonempty_of_mem_faces hG))))
lemma La (K : Geometry.SimplicialComplex ℝ E)
   {P Z : Set E} (hZ : bU K Z) {F G : Finset E}
   (hF : F ∈ K.faces) (hG : G ∈ K.faces) (hFG : F ⊆ G)
   (hGP : convexHull ℝ (G : Set E) ⊆ P)
   (hmF : bY F ∉ Z) (hmG : bY G ∉ Z) :
   connectedComponentIn (P \ Z) (bY F) =
     connectedComponentIn (P \ Z) (bY G) := by
 have hsub : segment ℝ (bY F) (bY G) ⊆ P \ Z := by
   intro q hq
   refine ⟨?_,fun hqZ => Set.disjoint_left.mp (Jv K hZ hF hG hFG hmF hmG) hq hqZ⟩
   exact hGP ((convex_convexHull ℝ (G : Set E)).segment_subset
     (convexHull_mono hFG (d6 (K.nonempty_of_mem_faces hF)))
     (d6 (K.nonempty_of_mem_faces hG)) hq)
 have hh := (convex_segment (bY F) (bY G)).isPreconnected.subset_connectedComponentIn
   (left_mem_segment ℝ _ _) hsub (right_mem_segment ℝ _ _)
 exact connectedComponentIn_eq hh
end
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Geometry.SimplicialComplex ℝ V} {n : ℕ}
namespace eD
variable (Q : eD K n)
def dY := {F : Finset V // F∈(Q.T 0).faces}
lemma RI (i : ℕ) (hi : i≤n) : bU (Q.T 0) (Q.Z i) :=
 (Q.refines (Nat.zero_le i) hi).jI (Q.marked i hi)
lemma Ud (F : Q.dY) : bY F.val∈Q.Z n := by
 rw [Q.qG]
 obtain ⟨S,hS⟩ := Q.refines (Nat.zero_le n) le_rfl
 have hF : F.val∈S.complex.faces := hS.symm ▸ F.property
 have hh := S.complex.convexHull_subset_space hF
   (d6 (S.complex.nonempty_of_mem_faces hF))
 rw [S.jC,Q.top] at hh
 exact hh
lemma oH (F : Q.dY) : ∃ i,i≤n ∧ bY F.val∈Q.Z i :=
 ⟨n,le_rfl,Q.Ud F⟩
def dS (F : Q.dY) : ℕ := Nat.find (Q.oH F)
lemma g9 (F : Q.dY) : Q.dS F≤n :=
 (Nat.find_spec (Q.oH F)).1
lemma ko (F : Q.dY) : bY F.val∈Q.Z (Q.dS F) :=
 (Nat.find_spec (Q.oH F)).2
lemma LX (F : Q.dY) {i : ℕ} (hi : i<Q.dS F) :
   bY F.val∉Q.Z i := by
 intro h
 exact Nat.not_lt_of_ge (Nat.find_min' (Q.oH F)
   ⟨hi.le.trans (Q.g9 F),h⟩) hi
lemma lU (F : Q.dY) {i : ℕ} (hi : i≤n) :
   bY F.val∈Q.Z i ↔ Q.dS F ≤ i := by
 constructor
 · exact fun h=>Nat.find_min' (Q.oH F) ⟨hi,h⟩
 · exact fun h=>Q.subset h hi (Q.ko F)
lemma lP (F : Q.dY) {i : ℕ} (hi : i≤n) :
   convexHull ℝ (F.val : Set V)⊆Q.Z i ↔ Q.dS F ≤ i := by
 rw [← JK (Q.T 0) (Q.RI i hi) F.property]
 exact Q.lU F hi
lemma Wz (F G : Q.dY) (hFG : F.val⊆G.val) :
   Q.dS F≤Q.dS G := by
 apply (Q.lP F (Q.g9 G)).mp
 exact (convexHull_mono hFG).trans
   ((Q.lP G (Q.g9 G)).mpr le_rfl)
def below (i : ℕ) : Set V := if i=0 then ∅ else Q.Z (i-1)
def stratum (i : ℕ) : Set V := Q.Z i \ Q.below i
def dO (F : Q.dY) : Set V :=
 connectedComponentIn (Q.stratum (Q.dS F)) (bY F.val)
lemma nI (F : Q.dY) :
   bY F.val∈Q.stratum (Q.dS F) := by
 refine ⟨Q.ko F,?_⟩
 unfold below
 split_ifs with h
 · simp
 · exact Q.LX F (by omega)
lemma lK (F : Q.dY) : bY F.val∈Q.dO F :=
 mem_connectedComponentIn (Q.nI F)
lemma BH (F : Q.dY) : Q.dO F⊆Q.stratum (Q.dS F) :=
 connectedComponentIn_subset _ _
lemma DJ (F G : Q.dY) (hFG : F.val⊆G.val)
   (hlevel : Q.dS F=Q.dS G) : Q.dO F=Q.dO G := by
 have hi := Q.g9 G
 have hz : bU (Q.T 0) (Q.below (Q.dS G)) := by
   unfold below
   split_ifs
   · exact Wf _
   · exact Q.RI _ (by omega)
 have hP : convexHull ℝ (G.val : Set V)⊆Q.Z (Q.dS G) :=
   (Q.lP G hi).mpr le_rfl
 have hFZ : bY F.val∉Q.below (Q.dS G) :=
   hlevel ▸ (Q.nI F).2
 exact (by
   unfold dO
   rw [hlevel]
   exact La (Q.T 0) hz F.property G.property hFG hP hFZ
     (Q.nI G).2)
lemma KR (hK : ∀ F∈K.faces,F.card≤n+1) (F : Q.dY) :
   F.val.card≤Q.dS F+1 := by
 obtain ⟨S,hS⟩ := Q.refines (Nat.zero_le (Q.dS F)) (Q.g9 F)
 obtain ⟨T,hT,hTZ,hFT⟩ := S.rV (Q.marked _ (Q.g9 F))
   (hS.symm ▸ F.property)
   ((Q.lP F (Q.g9 F)).mpr le_rfl)
 have hc := (Q.T 0).indep F.property |>.card_le_card_of_subset_affineSpan
   ((subset_convexHull ℝ _).trans (hFT.trans (convexHull_subset_affineSpan _)))
 exact hc.trans (Q.jG hK (Q.g9 F) hT hTZ)
end eD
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
lemma zE (x : X) {v : Y →₀ ℝ}
   (hv : v∈(Q.pair 0).P.val x) : v.support∈K.faces ∧ v.support.card=n+1 := by
 have hvK : v∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
   ((Q.pair 0).T.val x).jC ▸ ((Q.pair 0).P.marked x).subset_space hv
 let p := aR.c8 K ⟨v,hvK⟩
 have hp : p.coeff=v := aR.cw K _
 have hs : v.support∈K.faces := hp ▸ aR.dG K ⟨v,hvK⟩
 have hf : aO v.support∈
     (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces := ⟨_,hs,rfl⟩
 have hmem : v∈convexHull ℝ (aO v.support : Set (Y →₀ ℝ)) := by
   rw [← hp,aO,Finset.coe_image,p.j8]
 have hl := (Q.point x).qP (i := n) le_rfl hv
   (show aO v.support∈((Q.point x).T n).faces by
     change _∈((Q.pair n).T.val x).complex.faces
     rw [Q.top]; exact hf)
   (show convexHull ℝ (aO v.support : Set (Y →₀ ℝ))⊆(Q.point x).Z n by
     change _⊆(Q.pair n).P.val x
     rw [Q.qG]
     exact (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space hf) hmem
 exact ⟨hs,le_antisymm (hK _ hs) (hl.trans Finset.card_image_le)⟩
include hK in
lemma V9 (x : X) : IsDiscrete ((Q.pair 0).P.val x) := by
 apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
 intro p hp
 let σ : aP K n := ⟨p.support,zE Q hK x hp⟩
 let U : Set (Y →₀ ℝ) := ⋂ y : p.support,{q | q y.val≠0}
 have hU : IsOpen U := isOpen_iInter_of_finite fun y=>isOpen_ne.preimage
   (oD y.val).continuous
 have hpU : p∈U := Set.mem_iInter.mpr fun y=>Finsupp.mem_support_iff.mp y.property
 let A := (Q.pair 0).P.val x∩convexHull ℝ (aO σ.val : Set (Y →₀ ℝ))
 have hA : A.Finite := oM Q hK σ x
 have hsub : U∩(Q.pair 0).P.val x⊆A := by
   rintro q ⟨hqU,hq⟩
   have hs : p.support⊆q.support := fun y hy=>Finsupp.mem_support_iff.mpr
     (Set.mem_iInter.mp hqU ⟨y,hy⟩)
   have he : p.support=q.support := Finset.eq_of_subset_of_card_le hs (by
     rw [(zE Q hK x hp).2,(zE Q hK x hq).2])
   have hqK : q∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
     ((Q.pair 0).T.val x).jC ▸ ((Q.pair 0).P.marked x).subset_space hq
   let r := aR.c8 K ⟨q,hqK⟩
   refine ⟨hq,?_⟩
   change q∈convexHull ℝ (aO p.support : Set (Y →₀ ℝ))
   rw [show q=r.coeff from (aR.cw K ⟨q,hqK⟩).symm,
     aO,Finset.coe_image,r.j8]
   rw [aR.cw K ⟨q,hqK⟩]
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
lemma Fh (x : X) (p : Y →₀ ℝ) :
   (connectedComponentIn ((Q.pair 0).P.val x) p).Subsingleton :=
 (isPreconnected_connectedComponentIn).isDiscrete_iff_subsingleton.mp
   ((V9 Q hK x).mono (connectedComponentIn_subset _ _))
end Sparse
namespace Sparse.aR
open Set Finset
open Cuts.eD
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
lemma Ra : ∀ s∈K.faces,s.card≤n+1 := by
 intro s hs
 obtain ⟨σ,_,hst,hc,_⟩ := hK s hs
 exact (Finset.card_le_card hst).trans_eq hc
omit [Γ.LocallyFinite] in
lemma kZ (x : X) (F : (Q.point x).dY)
   {p : Y →₀ ℝ} (hp : p∈(Q.point x).dO F) :
   p∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := by
 have hh := ((Q.point x).BH F hp).1
 have htop := (Q.point x).subset ((Q.point x).g9 F) le_rfl hh
 exact (Q.qG x) ▸ htop
omit [Γ.LocallyFinite] in
include hK in
lemma NA (hR : 0≤R) (x : X) (F : (Q.point x).dY)
   {p q : Y →₀ ℝ} (hp : p∈(Q.point x).dO F)
   (hq : q∈(Q.point x).dO F) :
   aW Γ hΓ K n p q≤2*R := by
 by_cases hz : (Q.point x).dS F=0
 · have he : (Q.point x).dO F=
       connectedComponentIn ((Q.pair 0).P.val x) (Cuts.bY F.val) := by
     simp only [dO,hz,stratum,below,ite_true,Set.sdiff_empty]
     rfl
   have heq : p=q := (Fh Q (Ra Γ hK) x _) (he ▸ hp) (he ▸ hq)
   subst q
   have hr : aW Γ hΓ K n p p=0 := by
     simp [aW,aD.rho,aD.Ed]
   rw [hr]
   positivity
 · have hi : (Q.point x).dS F-1<n := by
     have := (Q.point x).g9 F
     omega
   apply Q.diameter _ hi x ((Q.point x).dO F)
     (isPreconnected_connectedComponentIn) ?_ p hp q hq
   have he : (Q.point x).stratum ((Q.point x).dS F)=
       (Q.pair ((Q.point x).dS F-1+1)).P.val x\
         (Q.pair ((Q.point x).dS F-1)).P.val x := by
     have hi' : (Q.point x).dS F-1+1=(Q.point x).dS F := by omega
     rw [hi']
     simp only [stratum,below,if_neg hz]
     rfl
   exact he ▸ (Q.point x).BH F
def lY (n : ℕ) (R : ℝ) (s : Finset Y) : Finset Y :=
 s.biUnion (neighborhood Γ (⌊(2*R)*Real.sqrt (n : ℝ)⌋₊+n))
include hK in
lemma v9 (hn : 0<n) (hR : 0≤R) (x : X)
   (F : (Q.point x).dY) (s : Finset Y)
   (hFs : Cuts.bY F.val∈convexHull ℝ (aO s : Set (Y →₀ ℝ)))
   {v : Y →₀ ℝ} (hv : v∈(Q.point x).dO F) :
   v.support⊆ lY Γ n R s := by
 let p := c8 K ⟨Cuts.bY F.val,
   kZ Γ hΓ Q x F ((Q.point x).lK F)⟩
 let q := c8 K ⟨v,kZ Γ hΓ Q x F hv⟩
 have hp : p.coeff=Cuts.bY F.val := cw K _
 have hq : q.coeff=v := cw K _
 obtain ⟨τ,hτ,hqτ,hcard,hconn⟩ := hK q.coeff.support (dG K _)
 have hdist : @aD.rho Y (bT Γ hΓ).toPseudoMetricSpace n p q≤2*R := by
   rw [← JN Γ hΓ K n p q (dG K _) (dG K _),hp,hq]
   exact NA Γ hΓ Q hK hR x F ((Q.point x).lK F) hv
 have hmem := mK Γ hΓ hn p q τ hcard hconn hqτ (2*R)
   (by positivity) hdist
 have hps : p.coeff.support⊆s := by
   rw [← hp,aO,Finset.coe_image,p.j8] at hFs
   exact hFs
 rw [← hq]
 exact hqτ.trans (hmem.trans (Finset.biUnion_subset_biUnion_of_subset_left _ hps))
end Sparse.aR
namespace Sparse
open Set Finset
open scoped aE.Sparse Classical
variable {Y : Type*}
def oq (U : Set (Y →₀ ℝ)) : Set Y :=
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
lemma wY (hn : 0<n) (hR : 0≤R) (x : X)
   (F : (Q.point x).dY) (s : Finset Y)
   (hFs : Cuts.bY F.val∈convexHull ℝ (aO s : Set (Y →₀ ℝ))) :
   oq ((Q.point x).dO F)⊆
     (aR.lY Γ n R s : Set Y) := by
 rintro y ⟨p,hp,hy⟩
 exact aR.v9 Γ hΓ Q hK hn hR x F s hFs hp hy
include hK in
lemma Mv (hn : 0<n) (hR : 0≤R) (x : X)
   (F : (Q.point x).dY) :
   (oq ((Q.point x).dO F)).Finite := by
 have hmK := aR.kZ Γ hΓ Q x F ((Q.point x).lK F)
 let p := aR.c8 K ⟨Cuts.bY F.val,hmK⟩
 have hp : p.coeff=Cuts.bY F.val := aR.cw K _
 have hms : Cuts.bY F.val∈convexHull ℝ
     (aO p.coeff.support : Set (Y →₀ ℝ)) := by
   rw [← hp,aO,Finset.coe_image,p.j8]
 exact (Finset.finite_toSet (aR.lY Γ n R p.coeff.support)).subset
   (wY Γ hΓ Q hK hn hR x F p.coeff.support hms)
omit [Γ.LocallyFinite] in
lemma Ja (x : X) (F : (Q.point x).dY) :
   (oq ((Q.point x).dO F)).Nonempty := by
 let p := aR.c8 K ⟨Cuts.bY F.val,
   aR.kZ Γ hΓ Q x F ((Q.point x).lK F)⟩
 have hp := p.gC
 obtain ⟨y,hy⟩ := hp
 refine ⟨y,Cuts.bY F.val,(Q.point x).lK F,?_⟩
 have he : p.coeff=Cuts.bY F.val := aR.cw K _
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
variable {T : Cuts.cQ X (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)}
variable (P : Cuts.d7 T)
lemma D8 (W : Finset Y) :
   IsLocallyConstant (fun x=>P.val x ∩ c9 W) := by
 apply (IsLocallyConstant.iff_eventually_eq _).mpr
 intro x
 let A := W.powerset.filter (fun s=>s∈K.faces)
 have hA : ∀ s∈A, ∀ᶠ y in nhds x,
     P.val y ∩ c9 s=P.val x ∩ c9 s := by
   intro s hs
   have hsK := (Finset.mem_filter.mp hs).2
   have hh := (P.kT (aO s) ⟨s,hsK,rfl⟩
     (convexHull ℝ (aO s : Set (Y →₀ ℝ))) subset_rfl).eventually_eq x
   simpa only [aO,Finset.coe_image,cO] using hh
 filter_upwards [(Filter.eventually_all_finite (Finset.finite_toSet A)).mpr hA] with y hy
 have he (z z' : X) (hz : ∀ s∈A,P.val z ∩ c9 s=P.val z' ∩ c9 s) :
     P.val z∩ c9 W⊆P.val z'∩ c9 W := by
   rintro p ⟨hp,hpW⟩
   have hpK : p∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
     (T.val z).jC ▸ (P.marked z).subset_space hp
   let q := aR.c8 K ⟨p,hpK⟩
   have hq : q.coeff=p := aR.cw K _
   have hsK : p.support∈K.faces := hq ▸ aR.dG K ⟨p,hpK⟩
   have hs : p.support∈A := Finset.mem_filter.mpr
     ⟨Finset.mem_powerset.mpr hpW.2.2,hsK⟩
   have hpp : p∈ c9 p.support := ⟨hpW.1,hpW.2.1,subset_rfl⟩
   exact ⟨((hz _ hs) ▸ (show p∈P.val z∩ c9 p.support from ⟨hp,hpp⟩)).1,hpW⟩
 exact Set.Subset.antisymm (he y x hy) (he x y (fun s hs=>(hy s hs).symm))
omit [DecidableEq Y] [TopologicalSpace X] in
lemma nT {V : Type*} [TopologicalSpace V]
   (S W : Set V) (p : V) (hp : p∈S)
   (hW : connectedComponentIn S p⊆W) :
   connectedComponentIn (S∩W) p=connectedComponentIn S p := by
 apply Set.Subset.antisymm (connectedComponentIn_mono p Set.inter_subset_left)
 exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
   (mem_connectedComponentIn hp) (fun _ h=>⟨connectedComponentIn_subset S p h,hW h⟩)
end Sparse
namespace Sparse.Cuts.eD
open Set Finset
open scoped Classical
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Geometry.SimplicialComplex ℝ V} {n : ℕ}
variable (Q Q' : eD K n)
lemma Nv (F : Finset V)
   (hF : F∈(Q.T 0).faces) (hF' : F∈(Q'.T 0).faces)
   (W : Set V) (hm : bY F∈W)
   (hZ : ∀ i,i≤n → Q.Z i∩W=Q'.Z i∩W) :
   Q.dS ⟨F,hF⟩=Q'.dS ⟨F,hF'⟩ := by
 apply Nat.le_antisymm
 · apply (Q.lU ⟨F,hF⟩ (Q'.g9 ⟨F,hF'⟩)).mp
   exact ((hZ _ (Q'.g9 ⟨F,hF'⟩)).symm ▸
     (show bY F∈Q'.Z (Q'.dS ⟨F,hF'⟩)∩W from
       ⟨Q'.ko ⟨F,hF'⟩,hm⟩)).1
 · apply (Q'.lU ⟨F,hF'⟩ (Q.g9 ⟨F,hF⟩)).mp
   exact ((hZ _ (Q.g9 ⟨F,hF⟩)) ▸
     (show bY F∈Q.Z (Q.dS ⟨F,hF⟩)∩W from
       ⟨Q.ko ⟨F,hF⟩,hm⟩)).1
lemma Gp (W : Set V)
   (hZ : ∀ i,i≤n → Q.Z i∩W=Q'.Z i∩W) (i : ℕ) (hi : i≤n) :
   Q.stratum i∩W=Q'.stratum i∩W := by
 have he (A B : Set V) : (A\B)∩W=(A∩W)\(B∩W) := by ext p; simp; tauto
 unfold stratum
 rw [he,he,hZ i hi]
 congr 1
 unfold below
 split_ifs with hz
 · rfl
 · exact hZ (i-1) (by omega)
lemma Ie (F : Finset V)
   (hF : F∈(Q.T 0).faces) (hF' : F∈(Q'.T 0).faces)
   (W : Set V)
   (hW : Q.dO ⟨F,hF⟩⊆W) (hW' : Q'.dO ⟨F,hF'⟩⊆W)
   (hZ : ∀ i,i≤n → Q.Z i∩W=Q'.Z i∩W) :
   Q.dO ⟨F,hF⟩=Q'.dO ⟨F,hF'⟩ := by
 have hlev := Q.Nv Q' F hF hF' W
   (hW (Q.lK ⟨F,hF⟩)) hZ
 change connectedComponentIn (Q.stratum (Q.dS ⟨F,hF⟩)) (bY F)=
   connectedComponentIn (Q'.stratum (Q'.dS ⟨F,hF'⟩)) (bY F)
 rw [← aE.Sparse.nT
   (Q.stratum (Q.dS ⟨F,hF⟩)) W (bY F)
   (Q.nI ⟨F,hF⟩) hW]
 rw [Q.Gp Q' W hZ _ (Q.g9 ⟨F,hF⟩),hlev]
 exact aE.Sparse.nT
   (Q'.stratum (Q'.dS ⟨F,hF'⟩)) W (bY F)
   (Q'.nI ⟨F,hF'⟩) hW'
end Sparse.Cuts.eD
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
lemma wR (hn : 0<n) (hR : 0≤R) (x : X)
   (F : (Q.point x).dY) (s : Finset Y)
   (hFs : Cuts.bY F.val∈convexHull ℝ (aO s : Set (Y →₀ ℝ))) :
   (Q.point x).dO F⊆ c9 (lY Γ n R s) := by
 intro v hv
 let p := c8 K ⟨v,kZ Γ hΓ Q x F hv⟩
 have hp : p.coeff=v := cw K _
 have hh : v∈ c9 v.support := by
   rw [←hp]
   exact ⟨p.nonneg,by simpa only [Bk] using p.total,subset_rfl⟩
 exact ⟨hh.1,hh.2.1,v9 Γ hΓ Q hK hn hR x F s hFs hv⟩
include hK in
lemma L7 (hn : 0<n) (hR : 0≤R) (s : Finset Y) (hs : s∈K.faces)
   (x : X) : ∀ᶠ y in nhds x,
   (Cuts.bC ((Q.pair 0).T.val y).complex
     (convexHull ℝ (aO s : Set (Y →₀ ℝ)))).faces=
   (Cuts.bC ((Q.pair 0).T.val x).complex
     (convexHull ℝ (aO s : Set (Y →₀ ℝ)))).faces ∧
   ∀ (F : Finset (Y →₀ ℝ))
     (hFx : F∈((Q.pair 0).T.val x).complex.faces)
     (hFy : F∈((Q.pair 0).T.val y).complex.faces),
     convexHull ℝ (F : Set (Y →₀ ℝ))⊆
       convexHull ℝ (aO s : Set (Y →₀ ℝ)) →
     (Q.point y).dO ⟨F,hFy⟩=(Q.point x).dO ⟨F,hFx⟩ := by
 let W := c9 (lY Γ n R s)
 have hZ : ∀ i∈Finset.range (n+1), ∀ᶠ y in nhds x,
     (Q.point y).Z i∩W=(Q.point x).Z i∩W := by
   intro i _
   exact (D8 (Q.pair i).P (lY Γ n R s)).eventually_eq x
 filter_upwards [((Q.pair 0).T.j6 (aO s) ⟨s,hs,rfl⟩).eventually_eq x,
   (Filter.eventually_all_finite (Finset.finite_toSet (Finset.range (n+1)))).mpr hZ] with y hT hy
 refine ⟨hT,?_⟩
 intro F hFx hFy hFs
 have hm := hFs (Cuts.d6
   (((Q.pair 0).T.val x).complex.nonempty_of_mem_faces hFx))
 apply (Q.point y).Ie (Q.point x) F hFy hFx W
   (wR Γ hΓ Q hK hn hR y ⟨F,hFy⟩ s hm)
   (wR Γ hΓ Q hK hn hR x ⟨F,hFx⟩ s hm)
 intro i hi
 exact hy i (Finset.mem_range.mpr (by omega))
end Sparse.aR
namespace Sparse.aF
open Set Finset
open scoped aE.Sparse Classical
variable {H Y : Type*} [Group H] [MulAction H Y]
private def l7 : (Y →₀ ℝ) →ₗ[ℝ] lp (fun _ : Y => ℝ) 2 :=
 Finsupp.linearCombination ℝ (fun y => lp.single 2 y 1)
private lemma Ck (v : Y →₀ ℝ) (y : Y) :
   l7 v y = v y := by
 simp only [l7,Finsupp.linearCombination_apply, Finsupp.sum,
   lp.coeFn_sum,lp.coeFn_smul,Finset.sum_apply,Pi.smul_apply,lp.single_apply]
 simp [Pi.single_apply,eq_comm]
lemma Xz (h : H) (p : Y →₀ ℝ) : ‖push h p‖=‖p‖ := by
 change ‖ l7 (push h p)‖=‖ l7 p‖
 rw [lp.norm_eq_tsum_rpow (by norm_num : 0<(2:ENNReal).toReal),
   lp.norm_eq_tsum_rpow (by norm_num : 0<(2:ENNReal).toReal)]
 congr 1
 simp only [Ck,Bq]
 exact (Equiv.tsum_eq (MulAction.toPerm h⁻¹ : Y ≃ Y) (fun i=>‖p i‖ ^ (2:ENNReal).toReal))
def Xd (h : H) : (Y →₀ ℝ) ≃ₗᵢ[ℝ] (Y →₀ ℝ) where
 __ := push h
 norm_map' := Xz h
def Wv (h : H) : (Y →₀ ℝ) ≃ₜ (Y →₀ ℝ) :=
 (Xd h).toHomeomorph
variable {X : Type*} [TopologicalSpace X] [MulAction H X]
variable {K : Geometry.SimplicialComplex ℝ (Y →₀ ℝ)}
variable {ρ : (Y →₀ ℝ) → (Y →₀ ℝ) → ℝ} {R : ℝ} {n : ℕ}
variable (Q : bF (H := H) (X := X) K ρ R n)
namespace bF
def oF (h : H) (x : X) (F : (Q.point x).dY) :
   (Q.point (h • x)).dY :=
 ⟨F.val.map (push h).toEmbedding,(Q.pair 0).equivariant h x F.val F.property⟩
lemma vH (h : H) (x : X) (F : (Q.point x).dY) :
   Cuts.bY (Q.oF h x F).val=push h (Cuts.bY F.val) :=
 Cuts.Wq (push h).toAffineEquiv
   (((Q.pair 0).T.val x).complex.nonempty_of_mem_faces F.property)
lemma pZ (h : H) (x : X) (i : ℕ) (p : Y →₀ ℝ) :
   push h p∈(Q.point (h • x)).Z i ↔ p∈(Q.point x).Z i := by
 constructor
 · intro hp
   have hh := (Q.pair i).je h⁻¹ (h • x) (push h p) hp
   change p∈(Q.pair i).P.val x
   simpa only [qB,inv_smul_smul] using hh
 · exact (Q.pair i).je h x p
lemma RG (h : H) (x : X) (F : (Q.point x).dY) :
   (Q.point (h • x)).dS (Q.oF h x F)=(Q.point x).dS F := by
 apply Nat.le_antisymm
 · apply ((Q.point (h • x)).lU _ ((Q.point x).g9 F)).mp
   rw [Q.vH,Q.pZ]
   exact (Q.point x).ko F
 · apply ((Q.point x).lU F ((Q.point (h • x)).g9 _)).mp
   have hh := (Q.point (h • x)).ko (Q.oF h x F)
   rwa [Q.vH,Q.pZ] at hh
lemma A9 (h : H) (x : X) (i : ℕ) (p : Y →₀ ℝ) :
   push h p∈(Q.point (h • x)).stratum i ↔ p∈(Q.point x).stratum i := by
 simp only [Cuts.eD.stratum,Cuts.eD.below,Set.mem_sdiff,
   Q.pZ]
 split_ifs <;> simp only [Set.mem_empty_iff_false,Q.pZ]
lemma W2 (h : H) (x : X) (i : ℕ) :
   push h '' (Q.point x).stratum i=(Q.point (h • x)).stratum i := by
 ext p
 constructor
 · rintro ⟨q,hq,rfl⟩
   exact (Q.A9 h x i q).mpr hq
 · intro hp
   refine ⟨push h⁻¹ p,?_,?_⟩
   · have hh := (Q.A9 h⁻¹ (h • x) i p).mpr hp
     simpa only [inv_smul_smul] using hh
   · rw [←Qg,mul_inv_cancel,Xj]
lemma MA (h : H) (x : X) (F : (Q.point x).dY) :
   (Q.point (h • x)).dO (Q.oF h x F)=
     push h '' (Q.point x).dO F := by
 unfold Cuts.eD.dO
 rw [Q.RG,Q.vH]
 rw [←Q.W2 h x ((Q.point x).dS F)]
 exact ((Wv h).image_connectedComponentIn
   ((Q.point x).nI F)).symm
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
namespace aE.Sparse.Cuts
open Set Finset
open scoped Classical
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Geometry.SimplicialComplex ℝ V} {n : ℕ}
namespace eD
variable (Q : eD K n)
lemma Pv (hK : ∀ F ∈ K.faces, F.card ≤ n+1)
   {i : ℕ} (hi : i ≤ n) {z : V} (hz : z ∈ Q.Z 0) :
   ∃ S ∈ (Q.T i).faces, S.card = i+1 ∧ ∀ F ∈ (Q.T 0).faces,
     F.card = i+1 → convexHull ℝ (F : Set V) ⊆ Q.Z i → z ∈ F →
     convexHull ℝ (F : Set V) ⊆ convexHull ℝ (S : Set V) := by
 obtain ⟨S,hS,_,_,hc,_,huniq⟩ := Q.Xf hK hi hz
 refine ⟨S,hS,hc,?_⟩
 intro F hF hFc hFZ hzF
 obtain ⟨D,hD⟩ := Q.refines (Nat.zero_le i) hi
 obtain ⟨U,hU,hUZ,hFU⟩ := D.rV (Q.marked i hi) (hD.symm ▸ hF) hFZ
 have hu := Q.jG hK hi hU hUZ
 have hlu := (Q.T 0).indep hF |>.card_le_card_of_subset_affineSpan
   ((subset_convexHull ℝ _).trans (hFU.trans (convexHull_subset_affineSpan _)))
 have hcU : U.card = i+1 := by omega
 have he : U = S := huniq U hU (hFU (subset_convexHull ℝ _ hzF)) hcU
 exact he ▸ hFU
lemma EU (hK : ∀ F ∈ K.faces, F.card ≤ n+1)
   {i : ℕ} (hi : i < n) {z : V} (hz : z ∈ Q.Z 0) {F : Finset V}
   (hFc : F.card = i+1) (hzF : z ∈ F) (B : Finset (Finset V))
   (hB : ∀ E ∈ B, E ∈ (Q.T 0).faces ∧ E.card = i+2 ∧
     convexHull ℝ (E : Set V) ⊆ Q.Z (i+1) ∧ F ⊆ E) : B.card ≤ 2 := by
 obtain ⟨S,_,hSc,hS⟩ := Q.Pv hK (show i+1 ≤ n by omega) hz
 apply aE.Sparse.Ld (Q.T 0) (S := S) ⟨z,hzF⟩
 · omega
 · exact fun E hE => (hB E hE).1
 · intro E hE
   obtain ⟨_,hc,_,hFE⟩ := hB E hE
   exact ⟨hFE,by omega⟩
 · intro E hE
   obtain ⟨hE,hc,hEZ,hFE⟩ := hB E hE
   exact (subset_convexHull ℝ _).trans (hS E hE (by omega) hEZ (hFE hzF))
end eD
end
end aE.Sparse.Cuts
end OAI
end
section
namespace OAI
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace aE.kF
open Set Finset MeasureTheory
open scoped Classical
noncomputable section
section AlgebraicNorm
variable (V : Type*) [AddCommGroup V] [Module ℝ V]
private abbrev Xl := Module.Free.ChooseBasisIndex ℝ V
private def embedding : V →ₗ[ℝ] lp (fun _ : Xl V=>ℝ) 2 :=
 (Finsupp.linearCombination ℝ (fun i=>lp.single 2 i 1)).comp
   (Module.Free.chooseBasis ℝ V).repr.toLinearMap
private lemma embedding_apply (v : V) (i : Xl V) :
   embedding V v i=(Module.Free.chooseBasis ℝ V).repr v i := by
 simp only [embedding,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
   Finsupp.linearCombination_apply,Finsupp.sum,lp.coeFn_sum,lp.coeFn_smul,
   Finset.sum_apply,Pi.smul_apply,lp.single_apply]
 simp [Pi.single_apply,eq_comm]
private lemma embedding_injective : Function.Injective (embedding V) := by
 intro v w h
 apply (Module.Free.chooseBasis ℝ V).repr.injective
 ext i
 simpa only [embedding_apply] using congrArg (fun f : lp (fun _ : Xl V=>ℝ) 2=>f i) h
private abbrev l8 : NormedAddCommGroup V :=
 NormedAddCommGroup.induced _ _ (embedding V) (embedding_injective V)
private abbrev oL : letI := l8 V; NormedSpace ℝ V :=
 NormedSpace.induced ℝ _ _ (embedding V)
end AlgebraicNorm
variable {X V W : Type*} [MeasurableSpace X]
 [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable (μ : Measure X)
def average (f : SimpleFunc X V) : V :=
 ∑v∈f.range, μ.real (f⁻¹' {v}) • v
lemma Xp [IsFiniteMeasure μ] (f g : SimpleFunc X V) :
   average μ (f+g)=average μ f+average μ g := by
 let :=  l8 V
 let :=  oL V
 simpa only [average,SimpleFunc.integral_eq] using
   SimpleFunc.integral_add (f.integrable_of_isFiniteMeasure) (g.integrable_of_isFiniteMeasure)
lemma UO [IsFiniteMeasure μ] (L : V →ₗ[ℝ] W) (f : SimpleFunc X V) :
   average μ (f.map L)=L (average μ f) := by
 let :=  l8 V
 let :=  oL V
 let :=  l8 W
 let :=  oL W
 rw [average,← SimpleFunc.integral_eq,
   SimpleFunc.map_integral f L f.integrable_of_isFiniteMeasure L.map_zero]
 simp only [average,map_sum,map_smul]
lemma average_const [IsProbabilityMeasure μ] (v : V) :
   average μ (SimpleFunc.const X v)=v := by
 let :=  l8 V
 let :=  oL V
 rw [average,← SimpleFunc.integral_eq,SimpleFunc.integral_const]
 simp
lemma VA {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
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
def jh (f : X → A) (hf : IsLocallyConstant f) : SimpleFunc X A where
 toFun := f
 measurableSet_fiber' v := (hf.isClopen_fiber v).isOpen.measurableSet
 finite_range' := hf.range_finite
end LocallyConstant
variable [IsFiniteMeasure μ]
lemma Fk (f : SimpleFunc X ℂ) :
   average μ f=∫x,f x∂μ := by
 rw [average,← SimpleFunc.integral_eq]
 exact f.integral_eq_integral f.integrable_of_isFiniteMeasure
lemma Da (f : SimpleFunc X ℂ) :
   ‖average μ f‖≤∫x,‖f x‖∂μ := by
 rw [Fk]
 exact norm_integral_le_integral_norm _
end
end aE.kF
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
def jE (s : Finset Y) : Y →₀ ℂ :=
 ∑y∈s,Finsupp.single y (s.card : ℂ)⁻¹
lemma Uz (s : Finset Y) (hs : s.Nonempty) :
   (jE s).sum (fun _ c=>c)=1 := by
 have hh : (Finsupp.linearCombination ℂ (fun _ : Y=>(1:ℂ))) (jE s)=1 := by
   simp [jE,Nat.ne_of_gt hs.card_pos]
 simpa only [Finsupp.linearCombination_apply,smul_eq_mul,mul_one] using hh
lemma Uv (s : Finset Y) {Z : Type*} (e : Y ≃ Z) :
   jE (s.map e.toEmbedding)=Finsupp.domLCongr (R := ℂ) e (jE s) := by
 simp only [jE,Finset.sum_map,Finset.card_map,map_sum]
 apply Finset.sum_congr rfl
 intro y _
 exact (Finsupp.domLCongr_single (R := ℂ) e y _).symm
lemma QC {H : Type*} [Group H] [MulAction H Y]
   (h : H) (U : Set (Y →₀ ℝ)) :
   oq (aF.push h '' U)= (fun y=>h • y) '' oq U := by
 ext y
 constructor
 · rintro ⟨p,⟨q,hq,rfl⟩,hy⟩
   refine ⟨h⁻¹ • y,⟨q,hq,?_⟩,smul_inv_smul h y⟩
   simpa only [Finsupp.mem_support_iff,aF.Bq] using hy
 · rintro ⟨z,⟨p,hp,hz⟩,rfl⟩
   refine ⟨aF.push h p,⟨p,hp,rfl⟩,?_⟩
   simpa only [Finsupp.mem_support_iff,aF.Bq,inv_smul_smul] using hz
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
def m4 (x : X) (F : (Q.point x).dY) : Finset Y :=
 (Mv Γ hΓ Q hK hn hR x F).toFinset
@[simp] lemma og (x : X) (F : (Q.point x).dY) (y : Y) :
   y∈ m4 Γ hΓ Q hK hn hR x F ↔
     y∈ oq ((Q.point x).dO F) := Set.Finite.mem_toFinset _
lemma tD (x : X) (F : (Q.point x).dY) :
   (m4 Γ hΓ Q hK hn hR x F).Nonempty := by
 obtain ⟨y,hy⟩ := Ja Γ hΓ Q x F
 exact ⟨y,(og Γ hΓ Q hK hn hR x F y).mpr hy⟩
lemma Ox (h : H) (x : X) (F : (Q.point x).dY) :
   m4 Γ hΓ Q hK hn hR (h • x) (Q.oF h x F)=
     (m4 Γ hΓ Q hK hn hR x F).map (MulAction.toPerm h).toEmbedding := by
 ext y
 simp only [og,Finset.mem_map,Equiv.coe_toEmbedding,MulAction.toPerm_apply]
 rw [Q.MA,QC]
 rfl
def kL (x : X) (F : (Q.point x).dY) : Y →₀ ℂ :=
 jE (m4 Γ hΓ Q hK hn hR x F)
lemma Rd (x : X) (F : (Q.point x).dY) :
   (kL Γ hΓ Q hK hn hR x F).sum (fun _ c=>c)=1 :=
 Uz _ (tD Γ hΓ Q hK hn hR x F)
lemma Rj (h : H) (x : X) (F : (Q.point x).dY) :
   kL Γ hΓ Q hK hn hR (h • x) (Q.oF h x F)=
     Finsupp.domLCongr (R := ℂ) (MulAction.toPerm h) (kL Γ hΓ Q hK hn hR x F) := by
 unfold kL
 rw [Ox,Uv]
lemma qo (x y : X)
   (F : (Q.point x).dY) (G : (Q.point y).dY)
   (h : (Q.point x).dO F=(Q.point y).dO G) :
   kL Γ hΓ Q hK hn hR x F= kL Γ hΓ Q hK hn hR y G := by
 unfold kL
 congr 1
 ext z
 simp only [og,h]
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
def jw (x : X) (F : Finset (Y →₀ ℝ)) : Y →₀ ℂ :=
 if hF : F∈((Q.pair 0).T.val x).complex.faces then
   kL Γ hΓ Q hK hn hR x ⟨F,hF⟩
 else Finsupp.single y₀ 1
lemma WB (x : X) (F : Finset (Y →₀ ℝ)) :
   (jw Γ hΓ Q hK hn hR y₀ x F).sum (fun _ c=>c)=1 := by
 unfold jw
 split_ifs
 · exact Rd Γ hΓ Q hK hn hR x _
 · simp
lemma qJ (x : X) (F : (Q.point x).dY) :
   jw Γ hΓ Q hK hn hR y₀ x F.val= kL Γ hΓ Q hK hn hR x F := by
 unfold jw
 have hf : F.val∈((Q.pair 0).T.val x).complex.faces := F.property
 rw [dif_pos hf]
 rfl
lemma WA (h : H) (x : X) (F : (Q.point x).dY) :
   jw Γ hΓ Q hK hn hR y₀ (h • x) (F.val.map (aF.push h).toEmbedding)=
     Finsupp.domLCongr (R := ℂ) (MulAction.toPerm h)
       (jw Γ hΓ Q hK hn hR y₀ x F.val) := by
 change jw Γ hΓ Q hK hn hR y₀ (h • x) (Q.oF h x F).val=_
 rw [qJ,qJ,Rj]
lemma C9 (x : X) (F G : (Q.point x).dY)
   (hFG : F.val⊆G.val) (hlevel : (Q.point x).dS F=(Q.point x).dS G) :
   jw Γ hΓ Q hK hn hR y₀ x F.val= jw Γ hΓ Q hK hn hR y₀ x G.val := by
 rw [qJ,qJ]
 exact qo Γ hΓ Q hK hn hR x x F G
   ((Q.point x).DJ F G hFG hlevel)
lemma Vt (s : Finset Y) (hs : s∈K.faces) (x : X) : ∀ᶠ y in nhds x,
   (Cuts.bC ((Q.pair 0).T.val y).complex
     (convexHull ℝ (aO s : Set (Y →₀ ℝ)))).faces=
   (Cuts.bC ((Q.pair 0).T.val x).complex
     (convexHull ℝ (aO s : Set (Y →₀ ℝ)))).faces ∧
   ∀ F∈(Cuts.bC ((Q.pair 0).T.val x).complex
     (convexHull ℝ (aO s : Set (Y →₀ ℝ)))).faces,
     jw Γ hΓ Q hK hn hR y₀ y F= jw Γ hΓ Q hK hn hR y₀ x F := by
 filter_upwards [aR.L7 Γ hΓ Q hK hn hR s hs x] with y hy
 refine ⟨hy.1,?_⟩
 intro F hF
 have hF' : F∈(Cuts.bC ((Q.pair 0).T.val y).complex
     (convexHull ℝ (aO s : Set (Y →₀ ℝ)))).faces := hy.1.symm ▸ hF
 change F∈((Q.pair 0).T.val x).complex.faces ∧ _ at hF
 change F∈((Q.pair 0).T.val y).complex.faces ∧ _ at hF'
 rw [jw,jw,dif_pos hF.1,dif_pos hF'.1]
 exact qo Γ hΓ Q hK hn hR y x ⟨F,hF'.1⟩ ⟨F,hF.1⟩
   (hy.2 F hF.1 hF'.1 (convexHull_min hF.2 (convex_convexHull ℝ _)))
end aE.Sparse
namespace aE.jT
section
open Set Finset
open scoped aE.Sparse Classical
open Sparse Oriented ChainHomotopy Fundamental f7
variable {Y : Type*} [LinearOrder Y] [LinearOrder (Y →₀ ℝ)]
variable {K : PreAbstractSimplicialComplex Y}
variable (T : Cuts.Subdivision (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
def chart {k : ℕ} (v : Fin k → Y) : (Y →₀ ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
 LinearMap.pi (fun i=>Finsupp.lapply (v i))
omit [LinearOrder Y] [LinearOrder (Y →₀ ℝ)] in
@[simp] lemma Xm {k : ℕ} (v : Fin k → Y) (p : Y →₀ ℝ) (i : Fin k) :
   chart v p i=p (v i) := rfl
omit [LinearOrder (Y →₀ ℝ)] in
lemma Km {k : ℕ} (v : Fin k → Y) (hv : Function.Injective v) (j : Fin k) :
   chart v (Finsupp.single (v j) 1)=Pi.single j 1 := by
 ext i
 simp [Xm,Finsupp.single_apply,Pi.single_apply,hv.eq_iff,eq_comm]
def e4 (s : Finset Y) :=
 Cuts.bC T.complex (convexHull ℝ (aO s : Set (Y →₀ ℝ)))
omit [LinearOrder (Y →₀ ℝ)] in
lemma iz (s : Finset Y) (hs : s∈K.faces) :
   (e4 T s).faces.Finite := T.finite (aO s) ⟨s,hs,rfl⟩
omit [LinearOrder (Y →₀ ℝ)] in
lemma o8 (s : Finset Y) (hs : s∈K.faces) :
   (e4 T s).space=convexHull ℝ (aO s : Set (Y →₀ ℝ)) := by
 rw [e4,Cuts.g7 _ _
   (T.respects (aO s) ⟨s,hs,rfl⟩),T.jC]
 exact Set.inter_eq_right.mpr
   ((Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space ⟨s,hs,rfl⟩)
def jL (k : ℕ) (v : Fin (k+1) → Y) : Degree (Y →₀ ℝ) (k+1) :=
 if hs : Finset.univ.image v∈K.faces then
   chain (faces (e4 T (Finset.univ.image v))
     (iz T _ hs) (k+1)) (chart v)
 else 0
omit [LinearOrder Y] in
lemma Vd {k : ℕ} (A : Finset (Set.powersetCard (Y →₀ ℝ) (k+1)))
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
lemma Oi (k : ℕ) (v : Fin (k+1) → Y)
   (σ : Equiv.Perm (Fin (k+1))) :
   jL T k (v ∘ σ)=(Equiv.Perm.sign σ) • jL T k v := by
 unfold jL
 simp only [zF]
 split_ifs with hs
 · exact Vd _ v σ
 · simp
lemma O4 (k : ℕ) (v : Fin (k+1) → Y)
   (hv : ¬Function.Injective v) : jL T k v=0 := by
 unfold jL
 split_ifs with hs
 · unfold chain
   apply Finset.sum_eq_zero
   intro s _
   obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hv
   have hd : Matrix.det (fun a=>chart v (vertices s a))=0 :=
     Matrix.det_zero_of_column_eq hne (fun a=>congrArg (vertices s a) hij)
   rw [hd,Real.sign_zero,Complex.ofReal_zero,zero_smul]
 · rfl
def IQ (k : ℕ) : jO Y (k+1) (Degree (Y →₀ ℝ) (k+1)) where
 toFun := jL T k
 perm := Oi T k
 zero := O4 T k
def subdivision : ∀ k, Degree Y k →ₗ[ℂ] Degree (Y →₀ ℝ) k
 | 0 => relabel 0 (fun y=>Finsupp.single y (1:ℝ))
 | k+1 => (IQ T k).lift
@[simp] lemma qV (k : ℕ) (v : Fin (k+1) → Y) :
   subdivision T (k+1) (wedge (k+1) v)= jL T k v :=
 (IQ T k).JQ v
lemma jM (k : ℕ) (v : Fin (k+1) → Y)
   (hs : Finset.univ.image v∈K.faces) :
   subdivision T (k+1) (wedge (k+1) v)=
     chain (faces (e4 T (Finset.univ.image v))
       (iz T _ hs) (k+1)) (chart v) := by
 rw [qV,jL,dif_pos hs]
end
open Set Finset
open scoped aE.Sparse Classical
open Sparse Oriented ChainHomotopy Fundamental f7
variable {Y : Type*} [LinearOrder Y] [LinearOrder (Y →₀ ℝ)]
variable {K : PreAbstractSimplicialComplex Y}
variable (T : Cuts.Subdivision (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
omit [LinearOrder (Y →₀ ℝ)] in
lemma oA {k : ℕ} (v : Fin k → Y) :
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
lemma LV {k : ℕ} (v : Fin (k+1) → Y)
   (hv : Function.Injective v) (i : Fin (k+1)) :
   Sparse.bC (e4 T (Finset.univ.image v))
     {p | chart v p i=0}=
   e4 T (Finset.univ.image (fun j=>v (i.succAbove j))) := by
 apply Geometry.SimplicialComplex.ext
 ext s
 change (s∈T.complex.faces ∧ (s : Set (Y →₀ ℝ))⊆
     convexHull ℝ (aO (Finset.univ.image v) : Set (Y →₀ ℝ))) ∧
     (s : Set (Y →₀ ℝ))⊆{p | chart v p i=0} ↔ s∈T.complex.faces ∧
     (s : Set (Y →₀ ℝ))⊆convexHull ℝ
       (aO (Finset.univ.image (fun j=>v (i.succAbove j))) : Set (Y →₀ ℝ))
 rw [oA,oA]
 rw [← Uw (fun j=>Finsupp.single (v j) (1:ℝ)) (chart v)
   (Km v hv) i,Set.subset_inter_iff]
 tauto
lemma Lz (k : ℕ) (v : Fin (k+1) → Y)
   (hs : Finset.univ.image v∈K.faces) :
   d k (subdivision T (k+1) (wedge (k+1) v))=
     subdivision T k (d k (wedge (k+1) v)) := by
 by_cases hv : Function.Injective v
 swap
 · rw [iQ _ hv,map_zero,map_zero,map_zero,map_zero]
 cases k with
 | zero =>
   rw [jM T 0 v hs]
   have hsp : (e4 T (Finset.univ.image v)).space=
       {Finsupp.single (v 0) (1:ℝ)} := by
     rw [o8 T _ hs,oA]
     have he : Set.range (fun i : Fin 1=>Finsupp.single (v i) (1:ℝ))=
         {Finsupp.single (v 0) (1:ℝ)} := by simp
     rw [he,convexHull_singleton]
   rw [R5 _ _ _ hsp _ (by
     simpa only [Pi.single_eq_same] using congrFun (Km v hv 0) 0)]
   change wedge 0 (Fin.elim0 : Fin 0 → (Y →₀ ℝ))=
     relabel 0 (fun y : Y=>Finsupp.single y (1:ℝ)) (d 0 (wedge 1 v))
   rw [z8]
   change _=relabel 0 _ (∑i : Fin 1,(-1:ℂ)^i.val •
     wedge 0 (fun j=>v (i.succAbove j)))
   rw [Fin.sum_univ_one]
   simp only [Fin.val_zero,pow_zero,one_smul,jX]
   congr 1
   exact Subsingleton.elim _ _
 | succ k =>
   rw [jM T (k+1) v hs]
   let w : Fin (k+2) ↪ (Y →₀ ℝ) := ⟨fun i=>Finsupp.single (v i) 1,
     (Finsupp.single_left_injective (by norm_num : (1:ℝ)≠0)).comp hv⟩
   have hw : Set.range w=(aO (Finset.univ.image v) : Set (Y →₀ ℝ)) :=
     (oA v).symm
   rw [Fy _ _ _ w hw (o8 T _ hs)
     (chart v) (Km v hv),z8,map_sum]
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
   rw [jM T k _ hface]
   congr 2
   exact LV T v hv i
end aE.jT
end
end OAI
end
section
namespace OAI
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
noncomputable section
namespace aE.fF
open scoped BigOperators
open Oriented ChainHomotopy
variable {V W Y Z : Type*} [LinearOrder V] [LinearOrder W] [LinearOrder Y]
lemma Nm (b : Finset V → Y →₀ ℂ) (c : Finset W → Z →₀ ℂ)
   (f : V → W) (g : Y → Z) (s : Finset V)
   (hbc : ∀ t : Finset V,t⊆s → t.Nonempty → c (t.image f)= oR g (b t))
   (n : ℕ) (v : Fin n → V) (hv : ∀i,v i∈s) :
   relabel n g (g6 b n (wedge n v))=
     g6 c n (wedge n (f ∘ v)) := by
 induction n with
 | zero =>
   simp only [p7,jX]
   congr 1
   exact funext fun i=>Fin.elim0 i
 | succ n ih =>
   rw [l9,l9,map_sum]
   have him : Finset.univ.image v⊆s := by
     intro y hy
     obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
     exact hv i
   have hh := hbc _ him (Finset.image_nonempty.mpr Finset.univ_nonempty)
   rw [← Finset.image_image,hh]
   apply Finset.sum_congr rfl
   intro i _
   rw [map_smul,RY,ih (fun j=>v (i.succAbove j)) (fun j=>hv (i.succAbove j))]
   rfl
end aE.fF
namespace aE.Sparse
open Set Finset MeasureTheory
open scoped aE.Sparse Classical
open Oriented ChainHomotopy Fundamental fF jT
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
def dK (x : X) (k : ℕ) : Degree Y k →ₗ[ℂ] Degree Y k :=
 (g6 (jw Γ hΓ Q hK hn hR y₀ x) k).comp
   (subdivision ((Q.pair 0).T.val x) k)
lemma nP (x : X) :
   dK Γ hΓ Q hK hn hR y₀ x 0=LinearMap.id := by
 apply jQ
 intro v
 change g6 (jw Γ hΓ Q hK hn hR y₀ x) 0
   (relabel 0 (fun y : Y=>Finsupp.single y (1:ℝ)) (wedge 0 v))=wedge 0 v
 rw [jX,p7]
 congr 1
 exact Subsingleton.elim _ _
lemma D4 (x : X) (k : ℕ) (v : Fin (k+1) → Y)
   (hs : Finset.univ.image v∈K.faces) :
   d k (dK Γ hΓ Q hK hn hR y₀ x (k+1) (wedge (k+1) v))=
     dK Γ hΓ Q hK hn hR y₀ x k (d k (wedge (k+1) v)) := by
 unfold dK
 simp only [LinearMap.comp_apply]
 rw [Wk _ (fun s _=>by
   simpa only [Chains.augmentation,Finsupp.linearCombination_apply,smul_eq_mul,mul_one]
     using WB Γ hΓ Q hK hn hR y₀ x s),
   Lz _ k v hs]
def cP (K : PreAbstractSimplicialComplex Y) : ChainHomotopy.Complex Y where
 faces := insert ∅ K.faces
 empty_mem := Set.mem_insert _ _
 down_closed := by
   intro s t hs hts
   by_cases ht : t.Nonempty
   · rcases hs with rfl | hs
     · exact False.elim (ht.ne_empty (Finset.subset_empty.mp hts))
     · exact Set.mem_insert_of_mem _ ((K.isRelLowerSet_faces hs).2 hts ht)
   · exact Set.mem_insert_iff.mpr (Or.inl (Finset.not_nonempty_iff_eq_empty.mp ht))
lemma Mw (x : X) (k : ℕ) (c : Degree Y (k+1))
   (hc : c∈(cP K).chains (k+1)) :
   d k (dK Γ hΓ Q hK hn hR y₀ x (k+1) c)=
     dK Γ hΓ Q hK hn hR y₀ x k (d k c) := by
 induction hc using Submodule.span_induction with
 | mem c hc =>
   obtain ⟨v,hv,rfl⟩ := hc
   have hv' : Finset.univ.image v∈K.faces := by
     rcases hv with hv | hv
     · exact False.elim ((Finset.image_nonempty.mpr Finset.univ_nonempty).ne_empty hv)
     · exact hv
   exact D4 Γ hΓ Q hK hn hR y₀ x k v hv'
 | zero => simp
 | add c e _ _ hc he => simp only [map_add,hc,he]
 | smul a c _ hc => simp only [map_smul,hc]
lemma D6 (k : ℕ) (v : Fin (k+1) → Y)
   (hs : Finset.univ.image v∈K.faces) : IsLocallyConstant
     (fun x=> dK Γ hΓ Q hK hn hR y₀ x (k+1) (wedge (k+1) v)) := by
 rw [IsLocallyConstant.iff_eventually_eq]
 intro x
 filter_upwards [Vt Γ hΓ Q hK hn hR y₀ _ hs x] with y hy
 unfold dK
 simp only [LinearMap.comp_apply,jM _ _ _ hs]
 have he : faces (e4 ((Q.pair 0).T.val y) (Finset.univ.image v))
     (iz _ _ hs) (k+1)=
   faces (e4 ((Q.pair 0).T.val x) (Finset.univ.image v))
     (iz _ _ hs) (k+1) := by
   ext s
   simp only [kq]
   exact Set.ext_iff.mp hy.1 s.val
 rw [he]
 simp only [chain,map_sum]
 apply Finset.sum_congr rfl
 intro s hss
 simp only [map_smul,jo]
 congr 1
 apply Wg _ _ s.val
 · intro t hts ht
   apply hy.2 t
   exact (e4 ((Q.pair 0).T.val x) (Finset.univ.image v)).down_closed
     ((kq _ _ _ s).mp hss) hts ht
 · exact fun i=> f7.l6 s i
lemma wP (k : ℕ) (c : Degree Y k) : IsLocallyConstant
   (fun x=> dK Γ hΓ Q hK hn hR y₀ x k c) := by
 have hc : c∈Submodule.span ℂ (Set.range (wedge (Y := Y) k)) := by
   rw [UK]
   trivial
 induction hc using Submodule.span_induction with
 | mem c hc =>
   obtain ⟨v,rfl⟩ := hc
   cases k with
   | zero =>
     have he : (fun x => dK Γ hΓ Q hK hn hR y₀ x 0 (wedge 0 v)) =
         Function.const X (wedge 0 v) := by funext x; rw [nP]; rfl
     rw [he]
     exact IsLocallyConstant.const _
   | succ k =>
     by_cases hs : Finset.univ.image v∈K.faces
     · exact D6 Γ hΓ Q hK hn hR y₀ k v hs
     · have hz : ∀x,dK Γ hΓ Q hK hn hR y₀ x (k+1) (wedge (k+1) v)=0 := by
         intro x
         simp only [dK,LinearMap.comp_apply,qV,
           jL,dif_neg hs,map_zero]
       have he : (fun x => dK Γ hΓ Q hK hn hR y₀ x (k+1) (wedge (k+1) v)) =
           Function.const X (0 : Degree Y (k+1)) := funext hz
       rw [he]
       exact IsLocallyConstant.const _
 | zero =>
   have he : (fun x => dK Γ hΓ Q hK hn hR y₀ x k 0) =
       Function.const X (0 : Degree Y k) := funext (fun _ => map_zero _)
   rw [he]
   exact IsLocallyConstant.const _
 | add a b _ _ ha hb => simpa only [map_add] using ha.comp₂ hb (· + ·)
 | smul r a _ ha => simpa only [map_smul,Function.comp_def] using ha.comp (r • ·)
end aE.Sparse
namespace aE.Xw
section
open Set Finset Oriented ChainHomotopy Sparse fF
open scoped Classical Pointwise
variable {G : Type*} [Group G] {ι : Type*} [Fintype ι]
end
open Oriented ChainHomotopy Sparse fF
open scoped Classical
variable {G : Type*} [Group G]
end aE.Xw
end
end OAI
end
section
namespace OAI
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
noncomputable section
namespace aE.jT
open Set Finset
open scoped aE.Sparse Classical
open Sparse Oriented ChainHomotopy Fundamental f7 Sparse.aF
variable {H Y X : Type*} [Group H] [MulAction H Y] [LinearOrder Y]
 [LinearOrder (Y →₀ ℝ)] [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y}
variable (P : cW (H := H) (X := X)
 (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
omit [LinearOrder (Y →₀ ℝ)] in
lemma UF (h : H) (s : Finset Y) :
   convexHull ℝ (aO (s.map (MulAction.toPerm h).toEmbedding) : Set (Y →₀ ℝ))=
     push h '' convexHull ℝ (aO s : Set (Y →₀ ℝ)) := by
 rw [wJ]
 exact ((push h).toLinearMap.image_convexHull _).symm
omit [LinearOrder (Y →₀ ℝ)] in
lemma O5 (h : H) (x : X) (s : Finset Y) (F : Finset (Y →₀ ℝ))
   (hF : F∈(e4 (P.T.val x) s).faces) :
   F.map (push h).toEmbedding∈
     (e4 (P.T.val (h • x)) (s.map (MulAction.toPerm h).toEmbedding)).faces := by
 refine ⟨P.equivariant h x F hF.1,?_⟩
 rw [UF]
 intro p hp
 obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
 exact ⟨q,hF.2 hq,rfl⟩
omit [LinearOrder Y] [LinearOrder (Y →₀ ℝ)] in
lemma U6 (h : H) (F : Finset (Y →₀ ℝ)) :
   (F.map (push h).toEmbedding).map (push h⁻¹).toEmbedding=F := by
 rw [Finset.map_map]
 have he : (push h).toEmbedding.trans (push h⁻¹).toEmbedding=Function.Embedding.refl (Y →₀ ℝ) :=
   Function.Embedding.ext (qB (Y := Y) h)
 rw [he,Finset.map_refl]
omit [LinearOrder Y] [LinearOrder (Y →₀ ℝ)] in
lemma S9 (h : H) (s : Finset Y) :
   (s.map (MulAction.toPerm h).toEmbedding).map (MulAction.toPerm h⁻¹).toEmbedding=s := by
 rw [Finset.map_map]
 have he : (MulAction.toPerm h).toEmbedding.trans (MulAction.toPerm h⁻¹).toEmbedding=
     Function.Embedding.refl Y := Function.Embedding.ext (fun y : Y => inv_smul_smul h y)
 rw [he,Finset.map_refl]
omit [LinearOrder (Y →₀ ℝ)] in
lemma QS (h : H) (x : X) (s : Finset Y) (hs : s∈K.faces)
   (ht : s.map (MulAction.toPerm h).toEmbedding∈K.faces) (k : ℕ) :
   (faces (e4 (P.T.val x) s) (iz _ _ hs) k).map
     (Bl (push h).toEmbedding k)=
   faces (e4 (P.T.val (h • x)) (s.map (MulAction.toPerm h).toEmbedding))
     (iz _ _ ht) k := by
 ext F
 rw [Finset.mem_map,kq]
 constructor
 · rintro ⟨E,hE,rfl⟩
   exact O5 P h x s E.val ((kq _ _ _ E).mp hE)
 · intro hF
   refine ⟨⟨F.val.map (push h⁻¹).toEmbedding,by simp⟩,?_,?_⟩
   · rw [kq]
     have hh := O5 P h⁻¹ (h • x) (s.map (MulAction.toPerm h).toEmbedding)
       F.val hF
     simpa only [S9,inv_smul_smul] using hh
   · apply Subtype.ext
     change (F.val.map (push h⁻¹).toEmbedding).map (push h).toEmbedding=F.val
     simpa only [inv_inv] using U6 (Y := Y) h⁻¹ F.val
lemma Ls (h : H) (x : X) (k : ℕ) (v : Fin (k+1) → Y)
   (hs : Finset.univ.image v∈K.faces)
   (ht : (Finset.univ.image v).map (MulAction.toPerm h).toEmbedding∈K.faces) :
   relabel (k+1) (push h) (subdivision (P.T.val x) (k+1) (wedge (k+1) v))=
     subdivision (P.T.val (h • x)) (k+1) (wedge (k+1) (fun i=>h • v i)) := by
 have himage : Finset.univ.image (fun i=>h • v i)=
     (Finset.univ.image v).map (MulAction.toPerm h).toEmbedding := by
   simp only [Finset.map_eq_image,Finset.image_image,Function.comp_def,
     Equiv.coe_toEmbedding,MulAction.toPerm_apply]
 have htv : Finset.univ.image (fun i=>h • v i)∈K.faces := himage.symm ▸ ht
 rw [jM _ _ _ hs,jM _ _ _ htv]
 calc
   _ = chain ((faces (e4 (P.T.val x) (Finset.univ.image v))
       (iz _ _ hs) (k+1)).map (Bl (push h).toEmbedding (k+1)))
       (chart (fun i=>h • v i)) := by
     exact WK _ _ (chart (fun i=>h • v i)) (push h).toEmbedding (by
       intro p
       ext i
       change (push h p) (h • v i) = p (v i)
       rw [Bq,inv_smul_smul])
   _ = _ := by
     congr 1
     simpa only [himage] using QS P h x (Finset.univ.image v) hs ht (k+1)
end aE.jT
namespace aE.Sparse
open Set Finset MeasureTheory
open scoped aE.Sparse Classical
open Oriented ChainHomotopy Fundamental fF jT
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
lemma Wi (h : H) (b : Y →₀ ℂ) :
   oR (fun y=>h • y) b=Finsupp.domLCongr (R := ℂ) (MulAction.toPerm h) b := by
 ext y
 change Finsupp.mapDomain (MulAction.toPerm h) b y = _
 rw [Finsupp.mapDomain_equiv_apply]
 rfl
lemma Cc (h : H) (x : X) (k : ℕ) (v : Fin (k+1) → Y)
   (hs : Finset.univ.image v∈K.faces)
   (ht : (Finset.univ.image v).map (MulAction.toPerm h).toEmbedding∈K.faces) :
   relabel (k+1) (fun y=>h • y)
       (dK Γ hΓ Q hK hn hR y₀ x (k+1) (wedge (k+1) v))=
     dK Γ hΓ Q hK hn hR y₀ (h • x) (k+1)
       (wedge (k+1) (fun i=>h • v i)) := by
 unfold dK
 simp only [LinearMap.comp_apply]
 rw [←Ls (Q.pair 0) h x k v hs ht,jM _ _ _ hs]
 simp only [chain,map_sum]
 apply Finset.sum_congr rfl
 intro F hF
 simp only [map_smul,jo,jX]
 congr 1
 apply Nm _ _ _ _ F.val
 · intro t htF htn
   have htf : t∈((Q.pair 0).T.val x).complex.faces :=
     ((Q.pair 0).T.val x).complex.down_closed
       ((kq _ _ _ F).mp hF).1 htF htn
   rw [Wi]
   calc
     _ = jw Γ hΓ Q hK hn hR y₀ (h • x)
         (t.map (aF.push h).toEmbedding) := by
       apply congrArg (jw Γ hΓ Q hK hn hR y₀ (h • x))
       ext p
       simp only [Finset.mem_image,Finset.mem_map]
       rfl
     _ = _ := WA Γ hΓ Q hK hn hR y₀ h x ⟨t,htf⟩
 · exact fun i=> f7.l6 F i
lemma Jg
   (hInv : (cP K).IsInvariant (H := H))
   (h : H) (x : X) (k : ℕ) (c : Degree Y k)
   (hc : c∈(cP K).chains k) :
   relabel k (fun y=>h • y) (dK Γ hΓ Q hK hn hR y₀ x k c)=
     dK Γ hΓ Q hK hn hR y₀ (h • x) k (relabel k (fun y=>h • y) c) := by
 induction hc using Submodule.span_induction with
 | mem c hc =>
   obtain ⟨v,hv,rfl⟩:=hc
   cases k with
   | zero => rw [nP,nP]; rfl
   | succ k =>
     have hs : Finset.univ.image v∈K.faces := by
       rcases hv with hv | hv
       · exact False.elim ((Finset.image_nonempty.mpr Finset.univ_nonempty).ne_empty hv)
       · exact hv
     rw [jX]
     apply Cc Γ hΓ Q hK hn hR y₀ h x k v hs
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
namespace aE.kF
open Set Finset MeasureTheory
open scoped Classical
variable {X V W Z : Type*} [TopologicalSpace X] [CompactSpace X]
 [MeasurableSpace X] [OpensMeasurableSpace X]
 [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
 [AddCommGroup Z] [Module ℂ Z]
variable (μ : Measure X) [IsFiniteMeasure μ]
def pU (F : X → V →ₗ[ℂ] W)
   (hF : ∀v,IsLocallyConstant (fun x=>F x v)) : V →ₗ[ℂ] W where
 toFun v := average μ (jh _ (hF v))
 map_add' a b := by
   have he : jh (fun x=>F x (a+b)) (hF (a+b)) =
       jh (fun x=>F x a) (hF a)+ jh (fun x=>F x b) (hF b) := by
     ext x
     exact map_add (F x) a b
   rw [he,Xp]
 map_smul' r v := by
   let L : W →ₗ[ℝ] W := (r • (LinearMap.id : W →ₗ[ℂ] W)).restrictScalars ℝ
   have he : jh (fun x=>F x (r • v)) (hF (r • v)) =
       (jh (fun x=>F x v) (hF v)).map L := by
     ext x
     exact map_smul (F x) r v
   rw [he,UO]
   rfl
lemma m8 (F : X → V →ₗ[ℂ] W)
   (hF : ∀v,IsLocallyConstant (fun x=>F x v)) (L : W →ₗ[ℂ] Z) (v : V) :
   L (pU μ F hF v)=
     average μ ((jh (fun x=>F x v) (hF v)).map L) :=
 (UO μ (L.restrictScalars ℝ) _).symm
lemma Ci [IsProbabilityMeasure μ] (F : V →ₗ[ℂ] W) (v : V) :
   pU μ (fun _=>F) (fun v=>IsLocallyConstant.const (F v)) v=F v := by
 change average μ (jh _ _)=F v
 have he : jh (fun _ : X=>F v) (IsLocallyConstant.const (F v)) =
     SimpleFunc.const X (F v) := by ext; rfl
 rw [he,average_const]
end aE.kF
namespace aE.Sparse
open Set Finset MeasureTheory
open scoped aE.Sparse Classical
open Oriented ChainHomotopy Fundamental fF jT kF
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
def gN (k : ℕ) : Degree Y k →ₗ[ℂ] Degree Y k :=
 pU μ (fun x=> dK Γ hΓ Q hK hn hR y₀ x k)
   (wP Γ hΓ Q hK hn hR y₀ k)
lemma KX (c : Degree Y 0) :
   gN Γ hΓ Q hK hn hR y₀ μ 0 c=c := by
 unfold gN
 simp_rw [nP]
 exact Ci μ LinearMap.id c
lemma JT (k : ℕ) (c : Degree Y (k+1))
   (hc : c∈(cP K).chains (k+1)) :
   d k (gN Γ hΓ Q hK hn hR y₀ μ (k+1) c)=
     gN Γ hΓ Q hK hn hR y₀ μ k (d k c) := by
 unfold gN
 rw [m8]
 apply congrArg (kF.average μ)
 apply SimpleFunc.ext
 intro x
 exact Mw Γ hΓ Q hK hn hR y₀ x k c hc
lemma F7
   (hInv : (cP K).IsInvariant (H := H))
   (hμ : ∀h : H,MeasurePreserving (fun x : X=>h • x) μ μ)
   (h : H) (k : ℕ) (c : Degree Y k) (hc : c∈(cP K).chains k) :
   relabel k (fun y=>h • y) (gN Γ hΓ Q hK hn hR y₀ μ k c)=
     gN Γ hΓ Q hK hn hR y₀ μ k (relabel k (fun y=>h • y) c) := by
 unfold gN
 rw [m8]
 let f := jh
   (fun x=> dK Γ hΓ Q hK hn hR y₀ x k (relabel k (fun y=>h • y) c))
   (wP Γ hΓ Q hK hn hR y₀ k _)
 change kF.average μ _= kF.average μ f
 rw [←VA μ μ (fun x : X=>h • x) (hμ h)
   (MulAction.bijective h).surjective f]
 apply congrArg (kF.average μ)
 apply SimpleFunc.ext
 intro x
 exact Jg Γ hΓ Q hK hn hR y₀ hInv h x k c hc
lemma Cm
   (hInv : (cP K).IsInvariant (H := H))
   (hμ : ∀h : H,MeasurePreserving (fun x : X=>h • x) μ μ)
   (k : ℕ) (ψ : Degree Y (k+1) →ₗ[ℂ] ℂ)
   (hψ : ∀(h : H) c,ψ (relabel (k+1) (fun y=>h • y) c)=ψ c)
   (hψd : ∀c,ψ (d (k+1) c)=0)
   (c : (cP K).chains (k+1))
   (hc : (⟨d k c,(cP K).d_mem k c.property⟩ :
     (cP K).chains k)∈(cP K).relations hInv k) :
   ψ (gN Γ hΓ Q hK hn hR y₀ μ (k+1) c)=ψ c := by
 refine CY (cP K) hInv
   (fun k=>(gN Γ hΓ Q hK hn hR y₀ μ k).comp
     ((cP K).chains k).subtype)
   (fun c=> KX Γ hΓ Q hK hn hR y₀ μ c)
   (fun k c=> JT Γ hΓ Q hK hn hR y₀ μ k c c.property)
   (fun k h c=> F7 Γ hΓ Q hK hn hR y₀ μ hInv hμ h k c c.property)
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
namespace aE.fF
section
open Set Finset
open scoped Classical
open Oriented ChainHomotopy f7
variable {V Y : Type*} [LinearOrder V]
lemma Xq (k : ℕ) (b : Y →₀ ℂ) (c : Degree Y k) :
   cone (k+1) b (cone k b c)=0 := by
 apply Subtype.ext
 change ExteriorAlgebra.ι ℂ b * (ExteriorAlgebra.ι ℂ b * (c : Chains.Algebra Y))=0
 rw [←mul_assoc,ExteriorAlgebra.ι_sq_zero,zero_mul]
lemma Wj {k : ℕ} (s : Set.powersetCard V k) :
   Finset.univ.image (vertices s)=s.val := by
 apply Finset.coe_injective
 simpa only [Finset.coe_image,Finset.coe_univ,Set.image_univ] using oZ s
lemma pC (b : Finset V → Y →₀ ℂ) (k : ℕ)
   (s : Set.powersetCard V (k+1)) :
   g6 b (k+1) (basis (k+1) s)=
     cone k (b s.val) (∑i : Fin (k+1),(-1:ℂ)^i.val • g6 b k (basis k (e5 s i))) := by
 rw [jo,p9,Wj,←jo,
   Ow,map_sum]
 simp only [map_smul]
def m6 (b : Finset V → Y →₀ ℂ) (ℓ : Finset V → ℕ) :
   ∀k,Set.powersetCard V (k+1) → Degree Y (k+1)
 | 0,s => if ℓ s.val=0 then g6 b 1 (basis 1 s) else 0
 | k+1,s => if ℓ s.val=k+1 then cone (k+1) (b s.val)
     (∑i : Fin (k+2),(-1:ℂ)^i.val • m6 b ℓ k (e5 s i)) else 0
def eO (ℓ : Finset V → ℕ) : ∀k,Set.powersetCard V (k+1) → ℕ
 | 0,s => if ℓ s.val=0 then 1 else 0
 | k+1,s => if ℓ s.val=k+1 then ∑i : Fin (k+2),eO ℓ k (e5 s i) else 0
lemma P9 (b : Finset V → Y →₀ ℂ) (ℓ : Finset V → ℕ)
   (P : Set (Finset V))
   (hP : ∀s∈P,∀t⊆s,t.Nonempty→t∈P)
   (hcard : ∀s∈P,s.card≤ℓ s+1)
   (hmono : ∀s∈P,∀t∈P,t⊆s→ℓ t≤ℓ s)
   (heq : ∀s∈P,∀t∈P,t⊆s→ℓ t=ℓ s→b t=b s)
   (k : ℕ) (s : Set.powersetCard V (k+1)) (hs : s.val∈P) (hℓ : ℓ s.val=k) :
   g6 b (k+1) (basis (k+1) s)= m6 b ℓ k s := by
 induction k with
 | zero => simp only [m6,hℓ,ite_true]
 | succ k ih =>
   rw [m6,if_pos hℓ,pC,map_sum,map_sum]
   apply Finset.sum_congr rfl
   intro i _
   rw [map_smul,map_smul]
   congr 1
   have hsub : (e5 s i).val⊆s.val := Finset.erase_subset _ _
   have hE : (e5 s i).val∈P := hP s.val hs _ hsub
     (Finset.card_pos.mp (by rw [(e5 s i).property]; omega))
   have hlow := hcard _ hE
   rw [(e5 s i).property] at hlow
   have hhigh := hmono s.val hs _ hE hsub
   rw [hℓ] at hhigh
   by_cases he : ℓ (e5 s i).val=k
   · rw [ih (e5 s i) hE he]
   · have he' : ℓ (e5 s i).val=k+1 := by omega
     have hb := heq s.val hs _ hE hsub (he'.trans hℓ.symm)
     rw [pC,hb,Xq]
     cases k <;> simp only [m6,if_neg he,map_zero]
end
section
open Set Finset
open scoped Classical
open Oriented ChainHomotopy f7
variable {V : Type*} [LinearOrder V]
lemma Rq {k : ℕ} (s : Set.powersetCard V (k+1)) :
   Function.Injective (e5 s) := by
 intro i j he
 apply (vertices s).injective
 exact (Finset.erase_inj s.val (l6 s i)).mp (congrArg Subtype.val he)
lemma N6 (ℓ : Finset V → ℕ) (k : ℕ)
   (s : Set.powersetCard V (k+1)) (hs : ℓ s.val≠k) : eO ℓ k s=0 := by
 cases k <;> simp only [eO,if_neg hs]
lemma Mb (ℓ : Finset V → ℕ) (k : ℕ)
   (s : Set.powersetCard V (k+1)) (hs : 0< eO ℓ k s) : ℓ s.val=k := by
 by_contra h
 rw [N6 ℓ k s h] at hs
 exact Nat.lt_irrefl 0 hs
lemma Qe (k : ℕ) (A : Finset (Set.powersetCard V (k+2)))
   (B : Finset (Set.powersetCard V (k+1)))
   (hAB : ∀s∈A,∀i,e5 s i∈B) (w : Set.powersetCard V (k+1) → ℕ) :
   ∑s∈A,∑i : Fin (k+2),w (e5 s i)=
     ∑t∈B,(lN A t).card*w t := by
 rw [←Finset.sum_product A Finset.univ (fun p=>w (e5 p.1 p.2))]
 symm
 calc
   _ = ∑t∈B,∑p∈ lN A t,w (e5 p.1 p.2) := by
     apply Finset.sum_congr rfl
     intro t _
     rw [←Finset.sum_const_nat (s := lN A t)
       (f := fun p=>w (e5 p.1 p.2)) (fun p hp=>congrArg w (Finset.mem_filter.mp hp).2)]
   _ = _ := Finset.sum_fiberwise_of_maps_to
     (fun p hp=>hAB p.1 (Finset.mem_product.mp hp).1 p.2) _
lemma NG (k : ℕ) (A : Finset (Set.powersetCard V (k+2)))
   (t : Set.powersetCard V (k+1)) :
   (lN A t).card≤(A.filter (fun s=>t.val⊆s.val)).card := by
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
   apply Rq q.1
   simpa only [he] using hp.trans hq.symm
lemma Nh (ℓ : Finset V → ℕ) (k : ℕ)
   (A : Finset (Set.powersetCard V (k+2))) (B : Finset (Set.powersetCard V (k+1)))
   (hAB : ∀s∈A,∀i,e5 s i∈B)
   (hbranch : ∀t∈B,0< eO ℓ k t →
     ((A.filter (fun s=>ℓ s.val=k+1)).filter (fun s=>t.val⊆s.val)).card≤2) :
   ∑s∈A,eO ℓ (k+1) s≤2*∑t∈B,eO ℓ k t := by
 have he : (∑s∈A,eO ℓ (k+1) s)=
     ∑s∈A.filter (fun s=>ℓ s.val=k+1),∑i : Fin (k+2),eO ℓ k (e5 s i) := by
   simp only [eO,Finset.sum_filter]
 rw [he,Qe k _ B (fun s hs=>hAB s (Finset.mem_filter.mp hs).1),
   Finset.mul_sum]
 apply Finset.sum_le_sum
 intro t ht
 by_cases hw : 0< eO ℓ k t
 · exact Nat.mul_le_mul_right _ ((NG k _ t).trans (hbranch t ht hw))
 · have hz : eO ℓ k t=0 := by omega
   simp only [hz,mul_zero,le_refl]
end
section
open Set Finset
open scoped Classical
open f7 Fundamental Sparse
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [LinearOrder V]
variable {K : Geometry.SimplicialComplex ℝ V} {n : ℕ}
namespace gT
variable (Q : Cuts.eD K n)
def level (s : Finset V) : ℕ := if hs : s∈(Q.T 0).faces then Q.dS ⟨s,hs⟩ else 0
omit [LinearOrder V] in
lemma oN (s : Finset V) (hs : s∈(Q.T 0).faces) :
   level Q s=Q.dS ⟨s,hs⟩ := dif_pos hs
lemma WC (k : ℕ) (s : Set.powersetCard V (k+1))
   (hs : s.val∈(Q.T 0).faces) (hp : 0< eO (level Q) k s) :
   ∃z∈s.val,z∈Q.Z 0 := by
 induction k with
 | zero =>
   obtain ⟨z,hz⟩ := Finset.card_eq_one.mp s.property
   have hl := Mb (level Q) 0 s hp
   rw [oN Q s.val hs] at hl
   have hm := Q.ko ⟨s.val,hs⟩
   rw [hl,hz] at hm
   simp only [Cuts.bY,Finset.card_singleton,Nat.cast_one,inv_one,Finset.sum_singleton,one_smul] at hm
   exact ⟨z,hz.symm ▸ Finset.mem_singleton_self z,hm⟩
 | succ k ih =>
   rw [eO] at hp
   split_ifs at hp with hl
   · obtain ⟨i,_,hi⟩ := Finset.sum_pos_iff.mp hp
     have hE : (e5 s i).val∈(Q.T 0).faces :=
       (Q.T 0).down_closed hs (Finset.erase_subset _ _)
         (Finset.card_pos.mp (by rw [(e5 s i).property]; omega))
     obtain ⟨z,hz,hZ⟩ := ih (e5 s i) hE hi
     exact ⟨z,Finset.erase_subset _ _ hz,hZ⟩
   · omega
lemma Vi (L : Geometry.SimplicialComplex ℝ V) (hL : L.faces.Finite)
   (k : ℕ) (s : Set.powersetCard V (k+2)) (hs : s∈faces L hL (k+2)) (i : Fin (k+2)) :
   e5 s i∈faces L hL (k+1) := by
 rw [kq] at hs ⊢
 exact L.down_closed hs (Finset.erase_subset _ _)
   (Finset.card_pos.mp (by rw [(e5 s i).property]; omega))
lemma Wr (hK : ∀s∈K.faces,s.card≤n+1)
   (L : Geometry.SimplicialComplex ℝ V) (hL : L.faces.Finite)
   (hLT : L.faces⊆(Q.T 0).faces) (k : ℕ) (hk : k<n) :
   ∑s∈faces L hL (k+2),eO (level Q) (k+1) s≤
     2*∑t∈faces L hL (k+1),eO (level Q) k t := by
 apply Nh (level Q) k _ _ (Vi L hL k)
 intro t ht hp
 obtain ⟨z,hzt,hz⟩ := WC Q k t (hLT ((kq L hL _ t).mp ht)) hp
 let B := ((faces L hL (k+2)).filter (fun s=>level Q s.val=k+1)).filter (fun s=>t.val⊆s.val)
 have hh : (B.image Subtype.val).card≤2 := by
   apply Q.EU hK hk hz t.property hzt
   intro E hE
   obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hE
   obtain ⟨hs,hsub⟩ := Finset.mem_filter.mp hs
   obtain ⟨hs,hl⟩ := Finset.mem_filter.mp hs
   have hsf := hLT ((kq L hL _ s).mp hs)
   refine ⟨hsf,s.property,?_,hsub⟩
   rw [oN Q s.val hsf] at hl
   exact (Q.lP ⟨s.val,hsf⟩ (show k+1≤n by omega)).mpr hl.le
 simpa only [Finset.card_image_of_injective _ Subtype.val_injective] using hh
lemma VK (hK : ∀s∈K.faces,s.card≤n+1)
   (L : Geometry.SimplicialComplex ℝ V) (hL : L.faces.Finite)
   (hLT : L.faces⊆(Q.T 0).faces) (k : ℕ) (hk : k≤n) :
   ∑s∈faces L hL (k+1),eO (level Q) k s≤
     2^k * ((faces L hL 1).filter (fun s=>level Q s.val=0)).card := by
 induction k with
 | zero => simp [eO]
 | succ k ih =>
   calc
     _ ≤ 2*∑s∈faces L hL (k+1),eO (level Q) k s :=
       Wr Q hK L hL hLT k (by omega)
     _ ≤ 2*(2^k * _) := Nat.mul_le_mul_left 2 (ih (by omega))
     _ = _ := by rw [pow_succ]; ac_rfl
end gT
end
section
open Set Finset
open scoped Classical
open Oriented ChainHomotopy f7 Sparse
variable {V Y : Type*} [LinearOrder V]
def XE (k : ℕ) (c : Degree Y k) : (Y →₀ ℂ) →ₗ[ℂ] Degree Y (k+1) where
 toFun b:=cone k b c
 map_add' a b:=by ext; simp only [Qb,map_add,add_mul,Submodule.coe_add]
 map_smul' r b:=by ext; simp only [Qb,map_smul,smul_mul_assoc,Submodule.coe_smul,RingHom.id_apply]
lemma Uj (k : ℕ) (y : Y) (v : Fin k → Y) :
   cone k (Finsupp.single y 1) (wedge k v)=wedge (k+1) (Fin.cons y v) := by
 apply Subtype.ext
 simp only [Qb,wedge,exteriorPower.ιMulti_apply_coe,ExteriorAlgebra.ιMulti_succ_apply,
   Fin.cons_zero,Matrix.vecTail,Function.comp_def,Fin.cons_succ]
lemma RM (k : ℕ) (s : Finset Y) (v : Fin k → Y) :
   cone k (jE s) (wedge k v)=
     ∑y∈s,(s.card : ℂ)⁻¹ • wedge (k+1) (Fin.cons y v) := by
 change XE k (wedge k v) (jE s)=_
 rw [jE,map_sum]
 apply Finset.sum_congr rfl
 intro y _
 have he : Finsupp.single y (s.card : ℂ)⁻¹=(s.card : ℂ)⁻¹ • Finsupp.single y 1 := by simp
 rw [he,map_smul]
 exact congrArg ((s.card : ℂ)⁻¹ • ·) (Uj k y v)
lemma wZ (k : ℕ) (W s : Finset Y) (hs : s.Nonempty) (hsW : s⊆W)
   (ψ : Degree Y (k+1) →ₗ[ℂ] ℂ) (M : ℝ)
   (hM : ∀v : Fin (k+1) → Y,(∀i,v i∈W)→‖ψ (wedge (k+1) v)‖≤M)
   (v : Fin k → Y) (hv : ∀i,v i∈W) :
   ‖ψ (cone k (jE s) (wedge k v))‖≤M := by
 rw [RM,map_sum]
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
lemma SK (b : Finset V → Y →₀ ℂ) (ℓ : Finset V → ℕ)
   (P : Set (Finset V)) (hP : ∀s∈P,∀t⊆s,t.Nonempty→t∈P)
   (W : Finset Y)
   (hb : ∀s∈P,∃t : Finset Y,t.Nonempty ∧ t⊆W ∧ b s= jE t)
   (M : ℝ) (_hM0 : 0≤M)
   (k : ℕ) (s : Set.powersetCard V (k+1)) (hs : s.val∈P)
   (ψ : Degree Y (k+1) →ₗ[ℂ] ℂ)
   (hM : ∀v : Fin (k+1) → Y,(∀i,v i∈W)→‖ψ (wedge (k+1) v)‖≤M) :
   ‖ψ (m6 b ℓ k s)‖≤M*(eO ℓ k s : ℝ) := by
 induction k with
 | zero =>
   rw [m6,eO]
   split_ifs with he
   · obtain ⟨t,ht,htW,hsb⟩:=hb s.val hs
     rw [pC,Fin.sum_univ_one]
     simp only [Fin.val_zero,pow_zero,one_smul]
     rw [jo,
       p7,hsb,Nat.cast_one,mul_one]
     exact wZ 0 W t ht htW ψ M hM _ (fun i=>Fin.elim0 i)
   · simp only [map_zero,norm_zero,Nat.cast_zero,mul_zero,le_refl]
 | succ k ih =>
   rw [m6,eO]
   split_ifs with he
   · obtain ⟨t,ht,htW,hsb⟩:=hb s.val hs
     rw [map_sum,map_sum,Nat.cast_sum,Finset.mul_sum]
     apply (norm_sum_le _ _).trans
     apply Finset.sum_le_sum
     intro i _
     rw [map_smul,map_smul,norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
     apply ih (e5 s i)
       (hP s.val hs _ (Finset.erase_subset _ _)
         (Finset.card_pos.mp (by rw [(e5 s i).property]; omega)))
       (ψ.comp (cone (k+1) (b s.val)))
     intro v hv
     change ‖ψ (cone (k+1) (b s.val) (wedge (k+1) v))‖≤M
     rw [hsb]
     exact wZ (k+1) W t ht htW ψ M hM v hv
   · simpa only [map_zero,norm_zero,Nat.cast_zero,mul_zero] using (le_refl (0:ℝ))
end
open Set Finset
open scoped Classical
open Oriented ChainHomotopy f7 Sparse Fundamental
variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [LinearOrder V]
variable {K : Geometry.SimplicialComplex ℝ V} {n : ℕ}
lemma QH (r : ℝ) : ‖(Real.sign r : ℂ)‖≤1 := by
 rcases Real.sign_apply_eq r with h|h|h <;> simp [h]
lemma QW (Q : Cuts.eD K n)
   (hK : ∀s∈K.faces,s.card≤n+1)
   (L : Geometry.SimplicialComplex ℝ V) (hL : L.faces.Finite)
   (hLT : L.faces⊆(Q.T 0).faces)
   (b : Finset V → Y →₀ ℂ)
   (heq : ∀s∈L.faces,∀t∈L.faces,t⊆s→
     gT.level Q t= gT.level Q s→b t=b s)
   (W : Finset Y) (hb : ∀s∈L.faces,∃t : Finset Y,t.Nonempty ∧ t⊆W ∧ b s= jE t)
   (p : V → (Fin (n+1) → ℝ))
   (ψ : Degree Y (n+1) →ₗ[ℂ] ℂ) (M : ℝ) (hM0 : 0≤M)
   (hM : ∀v : Fin (n+1) → Y,(∀i,v i∈W)→‖ψ (wedge (n+1) v)‖≤M) :
   ‖ψ (g6 b (n+1) (chain (faces L hL (n+1)) p))‖≤
     M*(2^n * ((faces L hL 1).filter (fun s=> gT.level Q s.val=0)).card : ℕ) := by
 have hcard s (hs : s∈L.faces) : s.card≤ gT.level Q s+1 := by
   rw [gT.oN Q s (hLT hs)]
   exact Q.KR hK ⟨s,hLT hs⟩
 have hmono s (hs : s∈L.faces) t (ht : t∈L.faces) (hts : t⊆s) :
     gT.level Q t≤ gT.level Q s := by
   rw [gT.oN Q t (hLT ht),gT.oN Q s (hLT hs)]
   exact Q.Wz ⟨t,hLT ht⟩ ⟨s,hLT hs⟩ hts
 calc
   _ ≤ ∑s∈faces L hL (n+1),‖ψ ((g6 b (n+1))
       ((Real.sign (Matrix.det (fun i=>p (vertices s i))) : ℂ) • basis (n+1) s))‖ := by
     rw [chain,map_sum,map_sum]
     exact norm_sum_le _ _
   _ ≤ ∑s∈faces L hL (n+1),M*(eO (gT.level Q) n s : ℝ) := by
     apply Finset.sum_le_sum
     intro s hs
     have hsf := (kq L hL _ s).mp hs
     have hl : gT.level Q s.val=n := by
       have hlow := hcard s.val hsf
       rw [s.property] at hlow
       have hhigh := Q.g9 ⟨s.val,hLT hsf⟩
       rw [←gT.oN Q s.val (hLT hsf)] at hhigh
       omega
     rw [map_smul,map_smul,norm_smul]
     apply (mul_le_of_le_one_left (norm_nonneg _) (QH _)).trans
     rw [P9 b (gT.level Q) L.faces
       (fun s hs t hts ht=>L.down_closed hs hts ht) hcard hmono heq n s hsf hl]
     exact SK b (gT.level Q) L.faces
       (fun s hs t hts ht=>L.down_closed hs hts ht) W hb M hM0 n s hsf ψ hM
   _ = M*((∑s∈faces L hL (n+1),eO (gT.level Q) n s : ℕ):ℝ) := by
     rw [Nat.cast_sum,Finset.mul_sum]
   _ ≤ _ := mul_le_mul_of_nonneg_left
     (by exact_mod_cast gT.VK Q hK L hL hLT n le_rfl) hM0
end aE.fF
namespace aE.fF.gT
open Set Finset MeasureTheory
open scoped Classical
open Sparse Fundamental
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Geometry.SimplicialComplex ℝ V} {n : ℕ}
lemma Pd (s : Set.powersetCard V 1) : s.val={Cuts.bY s.val} := by
 obtain ⟨z,hz⟩ := Finset.card_eq_one.mp s.property
 simp only [hz,Cuts.bY,Finset.card_singleton,Nat.cast_one,inv_one,Finset.sum_singleton,one_smul]
lemma Ur (Q : Cuts.eD K n)
   (L : Geometry.SimplicialComplex ℝ V) (hL : L.faces.Finite)
   (hLT : L.faces⊆(Q.T 0).faces) (S : Set V) (hLS : L.space⊆S)
   (hfin : (Q.Z 0∩S).Finite) :
   ((faces L hL 1).filter (fun s=>level Q s.val=0)).card≤hfin.toFinset.card := by
 apply Finset.card_le_card_of_injOn (fun s=>Cuts.bY s.val)
 · intro s hs
   obtain ⟨hs,hl⟩ := Finset.mem_filter.mp hs
   have hsf := (kq L hL _ s).mp hs
   change Cuts.bY s.val∈hfin.toFinset
   rw [Set.Finite.mem_toFinset]
   refine ⟨?_,hLS (L.convexHull_subset_space hsf
     (Cuts.d6 (L.nonempty_of_mem_faces hsf)))⟩
   rw [oN Q s.val (hLT hsf)] at hl
   exact hl ▸ Q.ko ⟨s.val,hLT hsf⟩
 · intro s _ t _ he
   apply Subtype.ext
   dsimp only at he
   rw [Pd s,Pd t,he]
lemma LI [MeasurableSpace V] [MeasurableSingletonClass V]
   (Q : Cuts.eD K n)
   (L : Geometry.SimplicialComplex ℝ V) (hL : L.faces.Finite)
   (hLT : L.faces⊆(Q.T 0).faces) (S : Set V) (hLS : L.space⊆S)
   (hfin : (Q.Z 0∩S).Finite) :
   (((faces L hL 1).filter (fun s=>level Q s.val=0)).card : ℝ)≤
     (Measure.count (Q.Z 0∩S)).toReal := by
 rw [Measure.count_apply_finite _ hfin,ENNReal.toReal_natCast]
 exact_mod_cast Ur Q L hL hLT S hLS hfin
end aE.fF.gT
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
open Oriented ChainHomotopy Fundamental fF jT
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
lemma Mr (x : X) (v : Fin (n+1) → Y)
   (hs : Finset.univ.image v∈K.faces) (hv : Function.Injective v)
   (ψ : Degree Y (n+1) →ₗ[ℂ] ℂ) (M : ℝ) (hM0 : 0≤M)
   (hM : ∀w : Fin (n+1) → Y,(∀i,w i∈ aR.lY Γ n R (Finset.univ.image v))→
     ‖ψ (wedge (n+1) w)‖≤M) :
   ‖ψ (dK Γ hΓ Q hK hn hR y₀ x (n+1) (wedge (n+1) v))‖≤
     M*(2^n : ℕ)*(Measure.count ((Q.pair 0).P.val x∩
       convexHull ℝ (aO (Finset.univ.image v) : Set (Y →₀ ℝ)))).toReal := by
 let s := Finset.univ.image v
 let L := e4 ((Q.pair 0).T.val x) s
 have hfin : L.faces.Finite := iz ((Q.pair 0).T.val x) s hs
 have hLT : L.faces⊆((Q.point x).T 0).faces := fun _ h=>h.1
 have hd : ∀s∈K.faces,s.card≤n+1 := by
   intro s hs
   obtain ⟨t,_,hst,hc,_⟩ := hK s hs
   exact (Finset.card_le_card hst).trans_eq hc
 have hdim : ∀s∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces,s.card≤n+1 := by
   rintro _ ⟨s,hs,rfl⟩
   exact Finset.card_image_le.trans (hd s hs)
 have hLspace := o8 ((Q.pair 0).T.val x) s hs
 have hsc : s.card=n+1 := by rw [Finset.card_image_of_injective _ hv,Finset.card_univ,Fintype.card_fin]
 have hzero := oM Q hd ⟨s,hs,hsc⟩ x
 have hbound := QW (Q.point x) hdim L hfin hLT
   (jw Γ hΓ Q hK hn hR y₀ x) (fun s hs t ht hts he=>by
     rw [gT.oN (Q.point x) t (hLT ht),
       gT.oN (Q.point x) s (hLT hs)] at he
     exact C9 Γ hΓ Q hK hn hR y₀ x
       ⟨t,hLT ht⟩ ⟨s,hLT hs⟩ hts he)
   (aR.lY Γ n R s) (fun F hF=>by
     refine ⟨m4 Γ hΓ Q hK hn hR x ⟨F,hLT hF⟩,
       tD Γ hΓ Q hK hn hR x _,?_,?_⟩
     · intro y hy
       exact wY Γ hΓ Q hK hn hR x ⟨F,hLT hF⟩ s
         ((convexHull_min hF.2 (convex_convexHull ℝ _))
           (Cuts.d6 (L.nonempty_of_mem_faces hF)))
         ((og Γ hΓ Q hK hn hR x _ y).mp hy)
     · exact qJ Γ hΓ Q hK hn hR y₀ x ⟨F,hLT hF⟩)
   (chart v) ψ M hM0 hM
 change ‖ψ (g6 _ (n+1) (subdivision _ (n+1) (wedge (n+1) v)))‖≤_
 rw [qV,jL,dif_pos hs]
 apply hbound.trans
 rw [Nat.cast_mul,←mul_assoc]
 apply mul_le_mul_of_nonneg_left
   (gT.LI (Q.point x) L hfin hLT _ hLspace.subset hzero)
   (mul_nonneg hM0 (Nat.cast_nonneg _))
end
open Set Finset MeasureTheory
open scoped aE.Sparse Classical
open Oriented ChainHomotopy Fundamental fF jT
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
lemma JE (v : Fin (n+1) → Y)
   (hs : Finset.univ.image v∈K.faces) (hv : Function.Injective v)
   (ψ : Degree Y (n+1) →ₗ[ℂ] ℂ) (M : ℝ) (hM0 : 0≤M)
   (hM : ∀w : Fin (n+1) → Y,(∀i,w i∈ aR.lY Γ n R (Finset.univ.image v))→
     ‖ψ (wedge (n+1) w)‖≤M) :
   ‖ψ (gN Γ hΓ Q hK hn hR y₀ μ (n+1) (wedge (n+1) v))‖≤
     M*(2^n : ℕ)*(∫x,(Measure.count ((Q.pair 0).P.val x∩
       convexHull ℝ (aO (Finset.univ.image v) : Set (Y →₀ ℝ)))).toReal ∂μ) := by
 unfold gN
 rw [kF.m8]
 apply (kF.Da μ _).trans
 have hZ : IsLocallyConstant (fun x=>(Measure.count ((Q.pair 0).P.val x∩
     convexHull ℝ (aO (Finset.univ.image v) : Set (Y →₀ ℝ)))).toReal) :=
   ((Q.pair 0).P.kT (aO (Finset.univ.image v))
     ⟨_,hs,rfl⟩ _ subset_rfl).comp (fun A=>(Measure.count A).toReal)
 rw [← MeasureTheory.integral_const_mul]
 apply MeasureTheory.integral_mono
 · exact SimpleFunc.integrable_of_isFiniteMeasure _ |>.norm
 · exact (kF.jh _ hZ).integrable_of_isFiniteMeasure.const_mul _
 · intro x
   exact Mr Γ hΓ Q hK hn hR y₀ x v hs hv ψ M hM0 hM
end aE.Sparse
namespace aE.fF
open Set Finset
open scoped Classical
open Oriented ChainHomotopy
lemma Um {I : Type*} [Finite I] (f : I → ℂ) :
   ∃M : ℝ,0≤M ∧ ∀i,‖f i‖≤M := by
 let _ := Fintype.ofFinite I
 refine ⟨∑i,‖f i‖,Finset.sum_nonneg (fun _ _=>norm_nonneg _),?_⟩
 intro i
 exact Finset.single_le_sum (fun _ _=>norm_nonneg _) (Finset.mem_univ i)
lemma JM {Y : Type*} (k : ℕ) (W : Finset Y)
   (ψ : Degree Y k →ₗ[ℂ] ℂ) :
   ∃M : ℝ,0≤M ∧ ∀v : Fin k → Y,(∀i,v i∈W)→‖ψ (wedge k v)‖≤M := by
 let f : (Fin k → {y // y∈W}) → ℂ := fun v=>ψ (wedge k (fun i=>(v i).val))
 obtain ⟨M,hM,h⟩ := Um f
 refine ⟨M,hM,?_⟩
 intro v hv
 exact h (fun i=>⟨v i,hv i⟩)
end aE.fF
namespace aE.Sparse
open Set Finset MeasureTheory
open scoped aE.Sparse Classical
open Oriented ChainHomotopy Fundamental fF jT aR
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
lemma SI (C : aP K n → ℝ) (hC : ∀σ,0≤C σ)
   (ψ : Degree Y (n+1) →ₗ[ℂ] ℂ) (c : Degree Y (n+1))
   (hc : c∈(cP K).chains (n+1)) :
   ∃B : ℝ,0≤B ∧ ∀ε : ℝ,0<ε →
     ∀Q : aF.bF (H := H) (X := X)
       (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
       (aW Γ hΓ K n) R n,
     (∀σ : aP K n,(∫x,(Measure.count ((Q.pair 0).P.val x∩
       convexHull ℝ (aO σ.val : Set (Y →₀ ℝ)))).toReal ∂μ)≤C σ*ε) →
     ‖ψ (gN Γ hΓ Q hK hn hR y₀ μ (n+1) c)‖≤B*ε := by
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
     obtain ⟨M,hM0,hM⟩ := JM (n+1) (lY Γ n R σ.val) ψ
     refine ⟨M*(2^n : ℕ)*C σ,mul_nonneg (mul_nonneg hM0 (Nat.cast_nonneg _)) (hC σ),?_⟩
     intro ε _ Q hQ
     apply (JE Γ hΓ Q hK hn hR y₀ μ v hs hinj ψ M hM0 hM).trans
     calc
       _ ≤ M*(2^n : ℕ)*(C σ*ε) := mul_le_mul_of_nonneg_left (hQ σ)
         (mul_nonneg hM0 (Nat.cast_nonneg _))
       _ = _ := by ring
   · refine ⟨0,le_rfl,?_⟩
     intro ε _ Q _
     rw [iQ _ hinj,map_zero,map_zero,norm_zero,zero_mul]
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
lemma KV
   (hInv : (cP K).IsInvariant (H := H))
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
   (c : (cP K).chains (n+1))
   (hc : (⟨d n c,(cP K).d_mem n c.property⟩ :
     (cP K).chains n)∈(cP K).relations hInv n) : ψ c=0 := by
 obtain ⟨B,hB,hbound⟩ := SI (H := H) Γ hΓ hK hn hR y₀ μ C hC ψ c c.property
 apply norm_eq_zero.mp
 apply le_antisymm _ (norm_nonneg _)
 by_contra hh
 have hp : 0<‖ψ c‖ := lt_of_not_ge hh
 let ε := ‖ψ c‖/(2*(B+1))
 have hε : 0<ε := div_pos hp (by positivity)
 obtain ⟨Q,hQ⟩ := hzero ε hε
 have hb := hbound ε hε Q hQ
 rw [Cm Γ hΓ Q hK hn hR y₀ μ hInv hμ n ψ hψ hψd c hc] at hb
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
local instance : MulAction H (aP K n) := gR K n hact.out
local instance : Countable (aP K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : aP K n) : Finite (MulAction.stabilizer H σ) :=
 gJ K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (aP K n))]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hΓaut : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
variable (hi : ∀ h : H,@Isometry Y Y (bT Γ hΓ).toPseudoEMetricSpace
 (bT Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
 (Γ.induce (σ : Set Y)).Connected)
omit [LinearOrder (Y →₀ ℝ)] [Countable Y] [Countable H] [IsCancelSMul H Y] in
lemma lG : (cP K).IsInvariant (H := H) := by
 intro h s hs
 rcases hs with rfl|hs
 · exact Set.mem_insert_iff.mpr (Or.inl (by simp))
 · apply Set.mem_insert_of_mem
   have hh := hact.out h s hs
   rw [Finset.map_eq_image] at hh
   exact hh
include hi hn hK hΓaut in
theorem U3 (μ : Measure X) [IsProbabilityMeasure μ]
   (hμ : ∀ h : H,MeasurePreserving (fun x : X=>h•x) μ μ)
   (D : ℕ) (hD : 2≤D) (hdeg : ∀ v,Fintype.card (Γ.neighborSet v)≤D)
   (hlarge : oB D≤n)
   (F : Finset (Finset Y)) (hF : ∀ s∈F,s∈K.faces)
   (hrep : ∀ s∈K.faces,∃ h : H,∃ τ∈F,s=τ.map (MulAction.toPerm h).toEmbedding)
   (y₀ : Y) (ψ : Degree Y (n+1) →ₗ[ℂ] ℂ)
   (hψ : ∀(h : H) c,ψ (relabel (n+1) (fun y=>h • y) c)=ψ c)
   (hψd : ∀c,ψ (d (n+1) c)=0)
   (c : (cP K).chains (n+1))
   (hc : (⟨d n c,(cP K).d_mem n c.property⟩ :
     (cP K).chains n)∈(cP K).relations (lG (H := H)) n) :
   ψ c=0 := by
 obtain ⟨C,hC,hzero⟩ := Ju Γ hΓ hΓaut hi hn hK μ hμ D hD hdeg hlarge F hF hrep
 exact KV Γ hΓ hK hn (by positivity) y₀ μ
   (lG (H := H)) hμ C hC hzero ψ hψ hψd c hc
end
open scoped Classical
lemma E4 {H Y : Type*} [Group H] [MulAction H Y]
   (Γ : SimpleGraph Y) (hΓ : Γ.Connected)
   (hAut : ∀(h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v) (h : H) :
   @Isometry Y Y (bT Γ hΓ).toPseudoEMetricSpace
     (bT Γ hΓ).toPseudoEMetricSpace (fun y=>h•y) := by
 let _ := bT Γ hΓ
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
open scoped Classical Pointwise
open Oriented ChainHomotopy
theorem XM : OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1.H1 := by
 unfold OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1.H1
 intro D n hD hn H Y X _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ hμ1 hμ Γ hΓ hfin hΓaut K hKinv hK hFr ψ hψ hψd c r hc hr hcr
 haveI := hμ1
 obtain ⟨F,hFr⟩ := hFr
 have hact : ∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces := by
  intro h s hs
  convert hKinv h s hs using 1
  ext y
  simp
  constructor
  · intro hy
    exact ⟨_,hy,smul_inv_smul h y⟩
  · rintro ⟨a,ha,rfl⟩
    simpa using ha
 haveI : Γ.LocallyFinite := fun v=>(hfin v).1.fintype
 obtain ⟨y₀⟩ := hΓ.nonempty
 letI : LinearOrder Y := linearOrderOfSTO WellOrderingRel
 letI : LinearOrder (Y →₀ ℝ) := linearOrderOfSTO WellOrderingRel
 haveI : Fact (∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces) := ⟨hact⟩
 letI := gR K n hact
 haveI : Finite (MulAction.orbitRel.Quotient H (aP K n)) := by
  refine Finite.of_surjective (fun t : ↥(F.filter fun τ=>τ∈K.faces ∧ τ.card=n+1)=>
   (Quotient.mk _ ⟨t.1,(Finset.mem_filter.mp t.2).2⟩ :
    MulAction.orbitRel.Quotient H (aP K n))) ?_
  intro q
  induction q using Quotient.inductionOn with | _ σ =>
   obtain ⟨h,τ,hτF,hτK,hst⟩ := hFr σ.val σ.property.1
   have hτc : τ.card=n+1 := by
    rw [←σ.property.2,hst]
    convert (Finset.card_image_of_injective τ (MulAction.injective h)).symm
   refine ⟨⟨τ,Finset.mem_filter.mpr ⟨hτF,hτK,hτc⟩⟩,Quotient.sound ?_⟩
   refine MulAction.mem_orbit_iff.mpr ⟨h⁻¹,Subtype.ext ?_⟩
   change h⁻¹ • σ.val=τ
   ext y
   simp [Finset.mem_smul_finset,hst]
 have hn0 : 0<n := lt_of_lt_of_le (by positivity) hn
 have hmem : ∀ (m : ℕ) (v : Fin m → Y),Finset.univ.image v∈insert ∅ K.faces →
   wedge m v∈(cP K).chains m := by
  intro m v hv
  refine Submodule.subset_span ⟨v,?_,rfl⟩
  show _∈insert ∅ K.faces
  convert hv
 have hψd' : ∀ x,ψ (d (n+1) x)=0 := by
  have h0 : ψ.comp (d (n+1))=0 := by
   apply jQ
   intro w
   rw [LinearMap.comp_apply,z8,map_sum,LinearMap.zero_apply]
   simp only [map_smul,smul_eq_mul]
   exact hψd w
  exact fun x=>LinearMap.congr_fun h0 x
 let x : Degree Y (n+1) := c.sum fun v a=>a • wedge (n+1) v
 have hxmem : x∈(cP K).chains (n+1) := by
  apply Submodule.finsuppSum_mem
  intro v hv
  apply Submodule.smul_mem
  apply hmem
  convert Set.mem_insert_of_mem ∅ (hc v (Finsupp.mem_support_iff.mpr hv))
 have hd : d n x=r.sum fun p a=>a • (wedge n (fun j=>p.1 • p.2 j)-wedge n p.2) := by
  simp only [x,map_finsuppSum,map_smul,z8]
  exact hcr
 have hxdef : x=c.sum fun v a=>a • wedge (n+1) v := rfl
 clear_value x
 let C := (cP K).chains n
 let g : H × (Fin n → Y) → C := fun p=>
  if hp : Finset.univ.image p.2∈insert ∅ K.faces then
   ⟨relabel n (fun y=>p.1 • y) (wedge n p.2),
    (cP K).ND (lG (H := H)) n p.1 (hmem n p.2 hp)⟩-
    ⟨wedge n p.2,hmem n p.2 hp⟩
  else 0
 have key : (⟨d n x,(cP K).d_mem n hxmem⟩ : C)=r.sum fun p a=>a • g p := by
  apply Subtype.ext
  change d n x=C.subtype (r.sum fun p a=>a • g p)
  rw [map_finsuppSum,hd]
  apply Finsupp.sum_congr
  intro p hp
  have hp' : Finset.univ.image p.2∈insert ∅ K.faces := by convert hr p hp
  simp only [g,dif_pos hp',map_smul,Submodule.subtype_apply,jX]
  rfl
 have hrel : (⟨d n x,(cP K).d_mem n hxmem⟩ : C)∈
   (cP K).relations (lG (H := H)) n := by
  rw [key]
  apply Submodule.finsuppSum_mem
  intro p _
  apply Submodule.smul_mem
  by_cases hp : Finset.univ.image p.2∈insert ∅ K.faces
  · simp only [g,dif_pos hp]
    exact Submodule.subset_span ⟨(p.1,⟨wedge n p.2,hmem n p.2 hp⟩),rfl⟩
  · simp only [g,dif_neg hp]
    exact Submodule.zero_mem _
 have hfinal : ψ x=0 := U3 (H := H) (X := X) (K := K) (n := n) Γ hΓ hΓaut
  (E4 Γ hΓ hΓaut) hn0 hK μ hμ D hD
  (fun v=>by rw [Fintype.card_eq_nat_card,Nat.card_coe_set_eq]; exact (hfin v).2) hn
  (F.filter (·∈K.faces)) (fun s hs=>(Finset.mem_filter.mp hs).2)
  (fun s hs=>by
   obtain ⟨h,τ,hτF,hτK,hst⟩ := hFr s hs
   refine ⟨h,τ,Finset.mem_filter.mpr ⟨hτF,hτK⟩,?_⟩
   subst hst
   ext y
   simp
   constructor
   · rintro ⟨a,ha,rfl⟩
     simpa using ha
   · intro hy
     exact ⟨_,hy,smul_inv_smul h y⟩)
  y₀ ψ (fun h c=>hψ h c) hψd' ⟨x,hxmem⟩ hrel
 rw [hxdef] at hfinal
 exact hfinal
end aE.Sparse.aR
end OAI
theorem OMA.solution : OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1.H1 :=
 OAI.aE.Sparse.aR.XM
