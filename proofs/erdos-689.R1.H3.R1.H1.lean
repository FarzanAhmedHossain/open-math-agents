import OMAReductions.R_erdos_689_R1_H3_R1
import Mathlib
/- Formalization: Linmiao Xu (linrock/math-proofs, Palomar PALOMAR-2026-09-20-000002, commit 54f2725,
Apache-2.0), following Przemek Chojecki's manuscript; ported by @FarzanAhmedHossain.
Mechanically compacted bundle: comments stripped, local and declaration names shortened, Mathlib aliases,
whitespace compacted. -/
noncomputable section
open ArithmeticFunction renaming vonMangoldt→ZA,moebius→ZF,isMultiplicative_moebius→Y5,vonMangoldt_ne_zero_iff→Y6,vonMangoldt_apply_prime→Y7,moebius_apply_prime→XE,vonMangoldt_nonneg→XH,vonMangoldt_le_log→XI,zeta→XR,moebius_eq_zero_of_not_squarefree→Xj,moebius_mul_coe_zeta→X9,coe_mul_zeta_apply→ WE,abs_moebius_le_one→ WH,moebius_eq_or→ WU,one_apply→ Wb,map_zero→ SG,mul_apply→ SJ
open Finset renaming mem_filter→ZB,range→ZC,sum_congr→ZG,mem_product→ZH,mem_range→ZI,Ico→ZJ,mem_Icc→ZK,prod_pos→ZL,Icc→ZM,sum_le_sum→ZP,Ioc→ZS,mem_image→Ze,mul_sum→Zk,sum_filter→Zp,mem_Ico→Zv,sum_mul→Z1,card_erase_of_mem→Z4,dvd_prod_of_mem→Z6,mem_Ioc→Z9,sum_comm→YB,mem_coe→YD,univ→YJ,prod_congr→YM,sum_const→YQ,abs_sum_le_sum_abs→YU,card_le_card→YV,mem_univ→YY,sum_sub_distrib→Yl,not_nonempty_iff_eq_empty→Yn,sum_product→Yp,mem_of_mem_filter→Yr,sum_div→Yt,sum_eq_zero→Y1,mem_powerset→XD,mem_insert→XS,sum_nonneg→XU,disjoint_left→XX,sum_le_sum_of_subset_of_nonneg→Xc,prod_mul_distrib→Xi,sum_Ico_eq_sub→Xr,sum_eq_single→Xw,sum_union→ WT,mem_union→ WV,sum_add_distrib→ WX,sum_bij→ Wi,card_product→ Wq,sum_filter_add_sum_filter_not→ Wr,card_eq_zero→ Ws,prod_natCast→ Wt,prod_nonneg→ W3,card_range→VE,sum_insert→VF,prod_image→VG,sum_subset→VO,card_image_of_injective→VY,card_univ→VZ,mem_sdiff→Vc,card_le_card_of_injOn→Vk,card_bij→Vm,prod_div_distrib→UG,mem_union_right→UN,sum_const_zero→UR,mem_union_left→Ue,card_filter_le→Uh,prod_coe_sort→Uv,filter_subset→Uw,card_image_le→Uz,prod_le_prod→U6,subset_sdiff→TA,prod_insert→TI,prod_filter→TJ,mem_biUnion→TK,prod_sdiff→TV,card_equiv→TW,sum_attach→Tk,sum_nbij'→Tv,mem_erase→Tw,sum_image→Tx,prod_add→T9,sum_ite→ SF
open Nat renaming Coprime→ZD,gcd→ZQ,totient→ZT,floor→ZU,pos_of_dvd_of_pos→Za,mul_div_cancel'→Zb,mem_divisors→Zi,coprime_mul_iff_right→Zj,mod_eq_of_lt→Zo,le_div_iff_mul_le→Zt,prime_dvd_prime_iff_eq→Z5,Prime→Z7,primeFactors_prod→YF,prime_two→YG,mod_mod_of_dvd→YI,le_of_dvd→YS,mul_pos→YW,sqrt→YZ,cast_nonneg→Yc,ne_of_gt→Yf,mod_lt→Yh,mul_mod→Yj,log→Yo,dvd_div_iff_mul_dvd→Yw,ModEq→Yx,cast_sub→Y0,totient_pos→Y9,mem_primeFactors_of_ne_zero→XF,dvd_iff_mod_eq_zero→XJ,add_mod→XK,coprime_add_mul_left_left→XM,mul_comm→XN,mod_eq_zero_of_dvd→XO,div_le_self→XT,lcm→XZ,pow_le_pow_right→Xd,cast_ne_zero→Xg,div_pos→Xl,totient_prime→Xq,cast_add→Xt,modEq_zero_iff_dvd→Xv,primeFactors_mono→Xx,Primes→Xy,gcd_dvd_left→Xz,mul_le_mul_right→X4,mem_primeFactors→X5,add_le_add_right→X6,totient_mul→ WA,mod_add_div→ WB,gcd_eq_zero_iff→ WC,gcd_comm→ WG,cast_mul→ WI,dvd_of_mem_primeFactors→ WJ,eq_zero_or_pos→ WM,pos_of_ne_zero→ WO,modEq_iff_dvd→ WR,dvd_lcm_left→ Wa,div_lt_iff_lt_mul→ Wk,dvd_add_iff_right→ Wl,not_even_iff_odd→ Wz,lt_floor_add_one→ W0,floor_mono→ W2,pow_le_pow_left→ W5,mul_le_mul_left→ W9,mul_assoc→VJ,squarefree_iff_prime_squarefree→VK,prod_primeFactors_of_squarefree→VL,div_dvd_of_dvd→VQ,coprime_div_gcd_of_squarefree→Vd,add_comm→Vf,floor_le→Vg,le_of_lt→Vh,gcd_dvd_right→Vi,even_or_odd→V6,div_lt_div_of_lt_of_dvd→V9,totient_eq_card_coprime→UA,sub_le→UF,totient_two_mul_of_odd→UJ,eq_of_mul_eq_mul_left→UO,coprime_mul_iff_left→UZ,mul_div_cancel_left→Um,gcd_pos_of_pos_left→U4,floor_lt→U8,le_mul_of_pos_left→U9,dvd_gcd→TN,lcm_dvd→TY,gcdA→Tf,gcdB→Tj,div_le_div_right→Tm,dvd_lcm_right→ SK,gcd_eq_gcd_ab→ SM,le_floor_iff→ SO,gcd_eq_right→ SP,dvd_gcd_iff→ SX,div_add_mod→ SY,le_self_pow→ SZ,le_add_left→ Sd,div_lt_self→ Se
open Real renaming log→ZE,exp→ZV,pi→ZW,log_natCast_nonneg→Zz,dist_eq→Z8,sin→YH,sqrt→YL,log_le_log→YP,norm_eq_abs→Yq,rpow_natCast→Yv,log_nonneg→XP,exp_pos→Xf,log_pos→ Wg,exp_le_exp→ Wh,pi_pos→ Wn,rpow_mul→ W6,sin_nonneg_of_nonneg_of_le_pi→VB,exp_add→VT,pi_ne_zero→Vz,nat_sqrt_le_real_sqrt→UB,exp_zero→UL,sqrt_sq→Uj,tendsto_log_atTop→Ut,volume_closedBall→U3,cos→TD,add_one_le_exp→TP,natLog_le_logb→TQ,rpow_le_rpow→T7,sqrt_eq_rpow→T8,exp_nat_mul→ SI
open Metric renaming closedBall→ZO,mem_closedBall→Zm,isClosed_closedBall→Ym,closedBall_subset_closedBall→Yz
open Set renaming Ioc→ZR,mem_iUnion→Zr,inter_subset_left→Zu,Icc→Zy,disjoint_left→Xb,mem_inter_iff→ WS,mem_preimage→Vv,mem_iUnion₂→V5,InjOn→Uq,inter_subset_right→TB,mem_Icc→TZ,mem_Ioc→Te
open ZMod renaming natCast_eq_zero_iff→Zd,coprime_mod_iff_coprime→Zn,natCast_eq_natCast_iff→Z3,natCast_zmod_val→YC,natCast_eq_natCast_iff'→Yy,prodEquivPi→Y3,val_natCast_of_lt→Xo
open Filter.Eventually renaming of_forall→Zl
open Int renaming cast_natCast→Zw,gcd→YK,cast_mul→Xh,natCast_dvd_natCast→Xm,cast_zero→X0,gcd_add_mul_left_left→ WQ,gcd_natCast_natCast→ WZ,emod_add_mul_ediv→ Wm,toNat_of_nonneg→VA,emod_lt_of_pos→VS,emod_nonneg→V8,cast_one→U5,ceil_lt_add_one→Ty,gcd_dvd_right→ SH,gcd_dvd_left→ SN
open MeasureTheory renaming integral_const_mul→Yd,norm_integral_le_integral_norm→Y8,setIntegral_mono_on→ Wf,integral_add→ W7,integral_sub→ W8
open Complex renaming norm_real→Yk,abs_re_le_norm→Xk,I→X8,sub_re→Vr,normSq_eq_norm_sq→Vw,exp_eq_one_iff→UC,ofReal_ne_zero→UE,norm_natCast→UU,I_ne_zero→TE,mul_re→Tz,re_sum→ SD
open Continuous renaming intervalIntegrable→XC
open Squarefree renaming squarefree_of_dvd→XG
open Filter renaming eventually_all_finset→XL,atTop→Xn
open Prod renaming ext→XQ,fst→ Sa
open Nat.Prime renaming pow_minFac→Xp,not_coprime_iff_dvd→VN
open Function renaming Periodic→ WK,Injective→Ur,comp_def→U7
open Filter.Tendsto renaming congr'→ WL
open Nat.Coprime renaming prod_right→ WP
open Set.Subset renaming antisymm→ Wd
open Nat.ModEq renaming cancel_right_of_coprime→ Wv
open ArithmeticFunction.IsMultiplicative renaming eulerProduct_hasProd→VR
open Classical renaming byContradiction→Vq
open MeasurableSet renaming iUnion→Vt
open Summable renaming of_nonneg_of_le→V0
open Equiv renaming mulLeft₀→V7,addRight→ SU
open Fintype renaming card→UH,mem_piFinset→Ud,piFinset→TU
open Dvd renaming intro→Uk
open Subtype renaming ext→ Sb
alias Zq:=squeeze_zero'
alias YA:=tendsto_natCast_atTop_atTop
alias YN:=norm_mul
alias YO:=one_div_le_one_div_of_le
alias Yb:=sq_nonneg
alias Y4:=div_le_iff₀
alias XB:=nsmul_eq_mul
alias XV:=dvd_mul_of_dvd_left
alias X7:=mul_assoc
alias WD:=dvd_mul_left
alias Wj:=div_eq_div_iff
alias Ww:=div_le_div_of_nonneg_left
alias Ve:=div_lt_one
alias UK:=sq_pos_of_pos
alias UQ:=div_le_one
alias Tn:=le_div_iff₀
alias Tu:=div_ne_zero
alias Sh:=mul_left_comm
section
open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap
open scoped ContDiff
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n:ℕ}
structure CS (n:ℕ) (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] Jt
 toFun:ℝ→E
 h1:ContDiff ℝ n toFun
 h2:HasCompactSupport toFun
structure W1 (n:ℕ) (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] Jt
 toFun:ℝ→E
 smooth:ContDiff ℝ n toFun
 integrable:∀ ⦃k⦄,k≤n→Integrable (iteratedDeriv k toFun)
abbrev W21:=W1 2 ℂ
section lemmas
lemma acK:ContDiff ℝ ∞ ofReal:=by
 have key x:HasDerivAt ofReal 1 x:=hasDerivAt_id x |>.ofReal_comp
 have key':deriv ofReal= fun _=>1:=by ext x ; exact (key x).deriv
 refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt,?_⟩
 simpa[key'] using contDiff_const
end lemmas
namespace CS
variable {f:CS n E} {R x v:ℝ}
instance:CoeFun (CS n E) (fun _=>ℝ→E) Jt coe:=CS.toFun
instance:Coe (CS n ℝ) (CS n ℂ) Jt coe f:=⟨fun x =>f x,
 acK.of_le (mod_cast le_top) |>.comp f.h1,f.h2.comp_left (g:= ofReal) rfl⟩
def neg (f:CS n E):CS n E Jt
 toFun:= -f
 h1:= f.h1.neg
 h2:=by simpa[HasCompactSupport,anv] using f.h2
instance:Neg (CS n E) Jt neg:=neg
@[simp] lemma neg_apply {x:ℝ}:(-f) x = - (f x):=rfl
def smul (R:ℝ) (f:CS n E):CS n E:=⟨R•f,f.h1.const_smul R,f.h2.smul_left⟩
instance:HSMul ℝ (CS n E) (CS n E) Jt hSMul:=smul
@[simp] lemma smul_apply:(R•f) x =R•f x:=rfl
lemma continuous (f:CS n E):Continuous f:= f.h1.continuous
def deriv (f:CS (n+1) E):CS n E Jt
 toFun:=_root_.deriv f
 h1:=(contDiff_succ_iff_deriv.mp f.h1).2.2
 h2:= f.h2.deriv
lemma hasDerivAt (f:CS (n+1) E) (x:ℝ):HasDerivAt f (f.deriv x) x:=
 (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt
end CS
namespace trunc
end trunc
namespace W1
instance:CoeFun (W1 n E) (fun _=>ℝ→E) Jt coe:=W1.toFun
lemma continuous (f:W1 n E):Continuous f:= f.smooth.continuous
lemma differentiable (f:W1 (n+1) E):Differentiable ℝ f:=
 f.smooth.differentiable (by simp)
lemma iteratedDeriv_sub {f g:ℝ→E} (hf:ContDiff ℝ n f) (hg:ContDiff ℝ n g):
  iteratedDeriv n (f - g)=iteratedDeriv n f - iteratedDeriv n g:=by
 induction n aeT f g with
 | zero=>rfl
 | succ n ih=>
   have hf':ContDiff ℝ n (deriv f):=hf.iterate_deriv' n 1
   have hg':ContDiff ℝ n (deriv g):=hg.iterate_deriv' n 1
   have hfg:deriv (f - g)=deriv f - deriv g:=by
    ext x ; apply deriv_sub
    · exact (hf.differentiable (by simp)).differentiableAt
    · exact (hg.differentiable (by simp)).differentiableAt
   simp_rw[iteratedDeriv_succ', ← ih hf' hg',hfg]
def deriv (f:W1 (n+1) E):W1 n E Jt
 toFun:=_root_.deriv f
 smooth:= contDiff_succ_iff_deriv.mp f.smooth |>.2.2
 integrable k hk:=by
  simpa[iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)
lemma hasDerivAt (f:W1 (n+1) E) (x:ℝ):HasDerivAt f (f.deriv x) x:=
 f.differentiable.differentiableAt.hasDerivAt
def sub (f g:W1 n E):W1 n E Jt
 toFun:= f - g
 smooth:= f.smooth.sub g.smooth
 integrable k hk:=by
  have hf:ContDiff ℝ k f:= f.smooth.of_le (by simp[hk])
  have hg:ContDiff ℝ k g:=g.smooth.of_le (by simp[hk])
  simpa[iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)
instance:Sub (W1 n E) Jt sub:=sub
lemma PN {f:𝓢(ℝ,ℂ)}:Integrable (iteratedDeriv n f):=by
 induction n aeT f with
 | zero=>exact f.integrable
 | succ n ih=>simpa[iteratedDeriv_succ'] using! ih (f:=SchwartzMap.derivCLM ℝ ℂ f)
def afQ (f:𝓢(ℝ,ℂ)):W1 n ℂ Jt
 toFun:= f
 smooth:= f.smooth n
 integrable _ _:=PN
end W1
namespace W21
variable {f:W21}
def norm (f:ℝ→ℂ):ℝ:=
 (∫ v, ‖f v‖)+(4*π^2)⁻¹*(∫ v, ‖deriv (deriv f) v‖)
instance:Norm W21 Jt norm:=norm∘W1.toFun
instance:Coe 𝓢(ℝ,ℂ) W21 Jt coe:=W1.afQ
def ame (f:CS 2 ℂ):W21:=by
 refine ⟨f,f.h1,fun k hk=>?_⟩ ; match k with
 | 0=>exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
 | 1=>simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
 | 2=>simpa[iteratedDeriv_succ] using
   (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv
instance:Coe (CS 2 ℂ) W21 Jt coe:=ame
instance:HMul (CS 2 ℂ) W21 (CS 2 ℂ) Jt
 hMul g f:=⟨g*f,g.h1.mul f.smooth,g.h2.mul_right⟩
instance:HMul (CS 2 ℝ) W21 (CS 2 ℂ) Jt hMul g f:=(g:CS 2 ℂ)*f
end W21
end
section
open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
 SchwartzMap VectorFourier BigOperators
local instance {E:Type*}:Coe (E→ℝ) (E→ℂ):=⟨fun f n=>f n⟩
section lemmas
@[simp] theorem afP (z:Circle): ‖z.val‖₊ =1:=NNReal.coe_eq_one.mp (by simp)
@[simp] theorem ahU (z:Circle) (s:ℂ): ‖z•s‖₊ = ‖s‖₊ :=by
 simp[show z•s=z.val*s from rfl]
def e (u:ℝ):ℝ→ᵇ ℂ Jt
 toFun v:=ak3 (-v*u)
 map_bounded':=
  ⟨2,fun x y=> (dist_le_norm_add_norm _ _).trans (by simp[one_add_one_eq_two])⟩
@[simp] lemma aon (u:ℝ) (v:ℝ):e u v=ak3 (-v*u):=rfl
@[simp] lemma aoN {f:ℝ→ℂ} {u:ℝ}:𝓕 (fun x => -f x) u= - 𝓕 f u:=by
 simp[fourier_eq,integral_neg]
@[simp] lemma amf {f g:ℝ→ℂ} (hf:Integrable f) (hg:Integrable g) (x:ℝ):
  𝓕 (fun x =>f x+g x) x =𝓕 f x+𝓕 g x:=by
 have:Continuous fun p:ℝ×ℝ↦((innerₗ ℝ) p.1) p.2:= continuous_inner
 have:= fourierIntegral_add continuous_fourierChar this hf hg
 exact congr_fun this x
@[simp] lemma aoO {f g:ℝ→ℂ} (hf:Integrable f) (hg:Integrable g) (x:ℝ):
  𝓕 (fun x =>f x - g x) x =𝓕 f x - 𝓕 g x:=by
 simpa[sub_eq_add_neg,Pi.neg_def] using amf hf hg.neg x
@[simp] lemma aoP {f:ℝ→ℂ} {c:ℂ} {u:ℝ}:
  𝓕 (fun x =>c*f x) u= c*𝓕 f u:=by
 exact congr_fun (VectorFourier.fourierIntegral_const_smul ak3 _ _ f c) u
end lemmas
@[simp] lemma ak4:deriv ofReal= fun _=>1:=by
 ext x ; exact ((hasDerivAt_id x).ofReal_comp).deriv
end
section
open Complex Set Topology
open scoped Interval
variable {z w:ℂ} {c:ℝ}
namespace Rectangle
lemma symm:Rectangle z w=Rectangle w z:=by
 simp[Rectangle,uIcc_comm]
end Rectangle
@[simp] theorem ab6 (s t:Set ℝ):
  equivRealProdCLM.symm ⁻¹' (s×ℂ t)=s×ˢ t:=
 rfl
@[simp] theorem ContinuousLinearEquiv.coe_toLinearEquiv_symm {R:Type*} {S:Type*} [Semiring R]
  [Semiring S] {σ:R→+*S} {σ':S→+*R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  (M:Type*) [TopologicalSpace M]
  [AddCommMonoid M] {M₂:Type*} [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M]
  [Module S M₂] (e:M≃SL[σ] M₂):
  ⇑e.toLinearEquiv.symm=e.symm:=
 rfl
end
section
open Complex Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics
open scoped Interval
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g:ℂ→E} {z w p c A:ℂ}
 {x x₁ x₂ y y₁ y₂ σ:ℝ}
def abq (f:ℂ→E) (x₁ x₂ y:ℝ):E:=
 ∫ x in x₁..x₂,f (x+y *I)
def abr (f:ℂ→E) (x y₁ y₂:ℝ):E:=
 I• ∫ y in y₁..y₂,f (x+y *I)
def LV (f:ℂ→E) (z w:ℂ):E:=
 abq f z.re w.re z.im - abq f z.re w.re w.im+
 abr f w.re z.im w.im - abr f z.re z.im w.im
def Gz (f:ℂ→E) (z w:ℂ):Prop:=
 IntervalIntegrable (fun x =>f (x+z.im*I)) volume z.re w.re∧
 IntervalIntegrable (fun x =>f (x+w.im*I)) volume z.re w.re∧
 IntervalIntegrable (fun y=>f (w.re+y *I)) volume z.im w.im∧
 IntervalIntegrable (fun y=>f (z.re+y *I)) volume z.im w.im
lemma Gz.add {f g:ℂ→E}
  (hf:Gz f z w) (hg:Gz g z w):
  LV (f+g) z w=LV f z w+LV g z w:=by
 dsimp[LV,abq,abr]
 have h₁:=intervalIntegral.integral_add hf.1 hg.1
 have h₂:=intervalIntegral.integral_add hf.2.1 hg.2.1
 have h₃:=intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
 have h₄:=intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
 rw[h₁,h₂,h₃,h₄]
 module
end
section
section SWShims
open ArithmeticFunction Complex
end SWShims
open DirichletCharacter Complex
section ConjSymmetry
open Finset Filter Metric Topology
end ConjSymmetry
section ZetaWindow
open Finset Filter Topology Metric
end ZetaWindow
section TrivCharHeight
open Metric
end TrivCharHeight
section Quad341
open Metric
end Quad341
open PowerSeries ArithmeticFunction Finset Filter
section LandauCount
open Metric
end LandauCount
open DirichletCharacter Complex Metric
section CrossFileInputs
open DirichletCharacter Complex Metric MeasureTheory
open DirichletCharacter Complex Metric MeasureTheory
namespace GoldbachChain
open Finset
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
def e (x:ℝ):ℂ:=Complex.exp (2*ZW*X8*x)
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma Nv (x:ℝ): ‖e x‖ =1:=by
 rw[e,Complex.norm_exp]
 have:(2*(ZW:ℂ)*X8*(x:ℂ)).re=0:=by
  simp[Tz,Complex.mul_im]
 rw[this,UL]
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma agH (α:ℝ) (n:ℕ):e (n*α)=(e α)^n:=by
 rw[e,e, ← Complex.exp_nat_mul]
 congr 1
 push_cast; ring
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma LW (x y:ℝ):e x*e y=e (x+y):=by
 rw[e,e,e, ← Complex.exp_add]; congr 1; push_cast; ring
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma ak5 (x:ℝ):(starRingEnd ℂ) (e x)=e (-x):=by
 rw[e,e, ← Complex.exp_conj]; congr 1
 simp g7 [map_mul,Complex.conj_I,Complex.conj_ofReal,map_ofNat]
 push_cast; ring
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma adC (z:ℂ) (hz:z≠1) (hz1: ‖z‖ =1) (N:ℕ):
  ‖∑ n∈ZC N,z^n‖ ≤2/ ‖z - 1‖ :=by
 have aoQ:(0:ℝ)< ‖z - 1‖ :=by
  rw[norm_pos_iff]; exact sub_ne_zero_of_ne hz
 rw[geom_sum_eq hz,norm_div]
 gcongr
 calc ‖z^N - 1‖ ≤ ‖z^N‖ + ‖(1:ℂ)‖ :=norm_sub_le _ _
  _=2:=by rw[norm_pow,hz1]; norm_num
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma Q5 (α:ℝ): ‖e α - 1‖ =2* |YH (ZW*α)| :=by
 have ak6:e α=Complex.exp ((↑(2*ZW*α):ℂ)*X8):=by
  rw[e]; congr 1; push_cast; ring
 have hre:(e α).re=TD (2*ZW*α):=by
  rw[ak6]; exact Complex.exp_ofReal_mul_I_re _
 have him:(e α).im=YH (2*ZW*α):=by
  rw[ak6]; exact Complex.exp_ofReal_mul_I_im _
 have e1:TD (2*ZW*α)=2*TD (ZW*α)^2 - 1:=by
  rw[show 2*ZW*α=2*(ZW*α) by ring]; exact Real.cos_two_mul _
 have e2:YH (2*ZW*α)
   =2*YH (ZW*α)*TD (ZW*α):=by
  rw[show 2*ZW*α=2*(ZW*α) by ring]; exact Real.sin_two_mul _
 have hnn:(0:ℝ)≤2* |YH (ZW*α)| :=by positivity
 rw[← Uj (norm_nonneg (e α - 1)), ← Uj hnn]
 congr 1
 rw[← Vw,Complex.normSq_apply]
 simp g7 [Vr,Complex.sub_im,Complex.one_re,Complex.one_im,hre,him]
 rw[e1,e2,mul_pow,sq_abs]
 nlinarith[Real.sin_sq_add_cos_sq (ZW*α)]
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma adD (α:ℝ) (oK:YH (ZW*α)≠0) (N:ℕ):
  ‖∑ n∈ZC N,e (n*α)‖ ≤1/ |YH (ZW*α)| :=by
 have L6:e α≠1:=by
  intro h
  have h0: ‖e α - 1‖ =2* |YH (ZW*α)| :=Q5 α
  rw[h,sub_self,norm_zero]at h0
  have: |YH (ZW*α)| =0:=by linarith[abs_nonneg (YH (ZW*α))]
  exact oK (abs_eq_zero.mp this)
 have v7:∑ n∈ZC N,e (n*α)=∑ n∈ZC N,(e α)^n:=
  ZG rfl (fun n _=>agH α n)
 have key: ‖∑ n∈ZC N,e (n*α)‖ ≤2/ ‖e α - 1‖ :=by
  rw[v7]; exact adC (e α) L6 (Nv α) N
 rw[Q5 α]at key
 have aiN:(0:ℝ)< |YH (ZW*α)| :=abs_pos.mpr oK
 calc ‖∑ n∈ZC N,e (n*α)‖ ≤2/(2* |YH (ZW*α)|):=key
  _=1/ |YH (ZW*α)| :=by rw[div_mul_eq_div_div]; norm_num
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma abp (α:ℝ):2* |α - round α| ≤ |YH (ZW*α)| :=by
 set m:ℤ:=round α with hm
 set r :ℝ:=α - (m:ℝ) with hr
 have agI: |r| ≤1/2:=by rw[hr]; exact abs_sub_round α
 have aiO:ZW*α=ZW*r+(m:ℝ)*ZW:=by
  rw[hr]; ring
 have aeU:YH (ZW*α)=(-1)^m*YH (ZW*r):=by
  rw[aiO,Real.sin_add_int_mul_pi]
 have amg: |YH (ZW*α)| = |YH (ZW*r)| :=by
  rw[aeU,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul]
 have hpr : |YH (ZW*r)| =YH (ZW* |r|):=by
  by_cases aeO:0≤ r
  · rw [abs_of_nonneg aeO,
     abs_of_nonneg (VB (by positivity)
      (by nlinarith[Wn,(abs_le.mp agI).2]))]
  · replace aeO:r<0:=not_le.mp aeO
    have anw:YH (ZW*r)≤ 0:=by
     have h1:0≤YH (ZW*(-r)):=
      VB (by nlinarith[Wn])
       (by nlinarith[Wn,(abs_le.mp agI).1])
     rw[show ZW*(-r)= -(ZW*r) by ring,Real.sin_neg]at h1
     linarith
    rw [abs_of_neg aeO,abs_of_nonpos anw,
     show ZW* -r= -(ZW*r) by ring,Real.sin_neg]
 have ajW:2* |r| ≤YH (ZW* |r|):=by
  have hj:=Real.le_sin_mul (x:=2* |r|) (by positivity) (by nlinarith[agI])
  rwa[show ZW/2*(2* |r|)=ZW* |r| by ring]at hj
 calc 2* |α - round α| =2* |r| :=by rw[hr]
  _≤YH (ZW* |r|):=ajW
  _= |YH (ZW*r)| :=hpr.symm
  _= |YH (ZW*α)| :=amg.symm
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma aej (α:ℝ) (oK:YH (ZW*α)≠0) (N:ℕ):
  ‖∑ n∈ZC N,e (n*α)‖ ≤1/(2* |α - round α|):=by
 have h2:=abp α
 have hd:(0:ℝ)<2* |α - round α| :=by
  rcases (abs_nonneg (α - (round α:ℝ))).lt_or_eq with h | h
  · positivity
  · exfalso; apply oK
    have hz:α - (round α:ℝ)=0:=abs_eq_zero.mp h.symm
    have amh:α=(round α:ℝ):=by linarith
    rw [amh,show ZW*(round α:ℝ)=(round α:ℝ)*ZW by ring,
     Real.sin_int_mul_pi]
 exact le_trans (adD α oK N) (YO hd h2)
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma aap (α:ℝ) (N:ℕ): ‖∑ n∈ZC N,e (n*α)‖ ≤N:=by
 calc ‖∑ n∈ZC N,e (n*α)‖
   ≤∑ n∈ZC N, ‖e (n*α)‖ :=norm_sum_le _ _
  _=N:=by simp[Nv]
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma ab7 (β:ℝ) (M:ℕ):
  ‖∑ n ∈ZC M,e (n*β)‖
   ≤(if β - round β=0 then (M:ℝ)
    else min (M:ℝ) (1/(2* |β - round β|))):=by
 split
 · exact aap β M
 · rename_i L6
   apply le_min (aap β M)
   have aeU:YH (ZW*β)≠0:=by
    intro h0
    apply L6
    rw[Real.sin_eq_zero_iff]at h0
    obtain ⟨n,hn⟩:=h0
    have h2:ZW*(n:ℝ)=ZW*β:=by linear_combination hn
    have hβ:β=(n:ℝ):=(mul_left_cancel₀ Vz h2).symm
    rw[hβ,round_intCast]
    ring
   exact aej β aeU M
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma abt (α:ℝ):e α=1↔∃ k:ℤ,α=(k:ℝ):=by
 rw[e,UC]
 have ami:(2*(ZW:ℂ)*X8)≠0:=
  mul_ne_zero (mul_ne_zero (by norm_num) (UE.mpr Vz))
   TE
 constructor
 · rintro ⟨k,hk⟩
   refine ⟨k,?_⟩
   rw[mul_comm ((k:ℤ):ℂ) (2*(ZW:ℂ)*X8)]at hk
   exact_mod_cast mul_left_cancel₀ ami hk
 · rintro ⟨k,rfl⟩
   exact ⟨k,by push_cast; ring⟩
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
def qX (P Q:ℕ):Set ℝ:=
 ⋃ q∈Zy 1 P, ⋃ a:ℤ,ZO ((a:ℝ)/q) (1/(q*(Q+1)))
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
def nP (P:ℕ):Finset (ℕ×ℤ):=
 (ZM 1 P×ˢ ZM (-(P:ℤ)) (2*P)).filter
   (fun pq=>YK pq.2 pq.1=1)
namespace MinSum
open Finset
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma aaH (β:ℝ) (A B:ℕ):
  ‖∑ d ∈ZJ A B,e (d*β)‖
   ≤(if β - round β=0 then ((B - A:ℕ):ℝ)
    else min ((B - A:ℕ):ℝ) (1/(2* |β - round β|))):=by
 have pU:∑ d∈ZJ A B,e (d*β)
   =e (A*β)*∑ k∈ZC (B - A),e (k*β):=by
  rw[Finset.sum_Ico_eq_sum_range,Zk]
  apply ZG rfl
  intro k _
  rw[LW]
  congr 1
  push_cast
  ring
 rw[pU,YN,Nv,one_mul]
 exact ab7 β (B - A)
section VaughanDecomposition
open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
end VaughanDecomposition
end MinSum
open MinSum
open Finset
namespace MinorArc
end MinorArc
namespace MinorArc
open Finset
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma aaU (a:ℤ):e ((a:ℝ))=1:=(abt _).mpr ⟨a,rfl⟩
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma D5 (a:ℤ) (q:ℕ) (hq:q≠0):
  ∑ n∈ZC q,e ((a:ℝ)*n/q)=if (q:ℤ)∣a then (q:ℂ) else 0:=by
 have hqR:(q:ℝ)≠0:=Xg.mpr hq
 have E3:∀ n:ℕ,e ((a:ℝ)*n/q)=(e ((a:ℝ)/q))^n:=by
  intro n
  rw[← agH,show (n:ℝ)*((a:ℝ)/q)=(a:ℝ)*n/q by ring]
 rw[ZG rfl (fun n _=>E3 n)]
 have hzq:(e ((a:ℝ)/q))^q=1:=by
  rw[← agH,show (q:ℝ)*((a:ℝ)/q)=(a:ℝ) by field_simp]
  exact aaU a
 by_cases Om:(q:ℤ)∣a
 · obtain ⟨k,hk⟩:= Om
   have hz:e ((a:ℝ)/q)=1:=by
    rw[show ((a:ℝ)/q)=(k:ℝ) by rw[hk]; push_cast; field_simp]
    exact aaU k
   rw[if_pos ⟨k,hk⟩]
   simp[hz]
 · have anx:e ((a:ℝ)/q)≠1:=by
    intro hz
    rw[abt]at hz
    obtain ⟨k,hk⟩:=hz
    apply Om
    refine ⟨k,?_⟩
    have h1:(a:ℝ)=(k:ℝ)*(q:ℝ):=by rw[← hk]; field_simp
    have h2:(a:ℝ)=(q:ℝ)*(k:ℝ):=by rw[h1]; ring
    exact_mod_cast h2
   rw[geom_sum_eq anx,hzq,sub_self,zero_div,if_neg Om]
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma agJ (k:ℤ):
  ∫ α in (0:ℝ)..1,e ((k:ℝ)*α)=if k=0 then 1 else 0:=by
 by_cases hk:k=0
 · subst hk
   rw[if_pos rfl]
   have amj:∀ α∈Set.uIcc (0:ℝ) 1,e (((0:ℤ):ℝ)*α)=1:=by
    intro α _; simp g7 [X0,zero_mul]; simp[e]
   rw[intervalIntegral.integral_congr amj,intervalIntegral.integral_const]
   norm_num
 · rw [if_neg hk]
   set c:ℂ:=2*(ZW:ℂ)*X8*(k:ℂ) with hc
   have ak7:c≠0:=by
    rw[hc]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
     (UE.mpr Vz)) TE)
     (by exact_mod_cast hk)
   have amk:Complex.exp c=1:=by
    rw[hc,UC]; exact ⟨k,by ring⟩
   have ak8:∀ α∈Set.uIcc (0:ℝ) 1,
     HasDerivAt (fun α:ℝ=>Complex.exp (c*↑α)/c) (e ((k:ℝ)*α)) α:=by
    intro α _
    have h1:HasDerivAt (fun α:ℝ=>c*(↑α:ℂ)) c α:=by
     simpa using (Complex.ofRealCLM.hasDerivAt).const_mul c
    have h2:HasDerivAt (fun α:ℝ=>Complex.exp (c*↑α))
     (Complex.exp (c*↑α)*c) α:=h1.cexp
    have h3:=h2.div_const c
    rw[mul_div_assoc,div_self ak7,mul_one]at h3
    have aaV:e ((k:ℝ)*α)=Complex.exp (c*↑α):=by
     rw[e,hc]; push_cast; ring_nf
    rw[aaV]; exact h3
   have aml:IntervalIntegrable (fun α:ℝ=>e ((k:ℝ)*α)) MeasureTheory.volume 0 1:=by
    apply XC; unfold e; fun_prop
   rw[intervalIntegral.integral_eq_sub_of_hasDerivAt ak8 aml]
   rw[Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,Complex.exp_zero,amk]
   ring
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
open MeasureTheory in
lemma aaq (f:ℝ→ℂ) (hf:Continuous f) (m:Set ℝ)
  (aaW:m⊆ZR (0:ℝ) 1):
  ∫ α in m, ‖f α‖ ^2≤ ∫ α in (0:ℝ)..1, ‖f α‖ ^2:=by
 rw[intervalIntegral.integral_of_le zero_le_one]
 apply setIntegral_mono_set ((hf.norm.pow 2).integrableOn_Ioc)
 · exact Zl (fun α=>Yb ‖f α‖)
 · exact HasSubset.Subset.eventuallyLE aaW
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma abu (a : ℕ →ℂ) (β:ℝ) (N:ℕ) (B:ℝ)
  (hB:∀ t≤N, ‖∑ n∈ZC t,a n‖ ≤B):
  ‖∑ n∈ZC N,a n*e ((n:ℝ)*β)‖
   ≤B*(1+2*ZW*N* |β|):=by
 have hB0:0≤B:=le_trans (norm_nonneg _) (hB 0 (Nat.zero_le N))
 have ao3:(0:ℝ)≤2*ZW*N* |β| :=by positivity
 rcases WM N with hN0 | aoR
 · subst hN0
   simp g7 [Finset.range_zero,Finset.sum_empty,norm_zero]
   exact mul_nonneg hB0 (by linarith)
 have RV:∀ i:ℕ, ‖e (((i+1:ℕ):ℝ)*β) - e ((i:ℝ)*β)‖
    ≤2*ZW* |β| :=by
   intro i
   have amm:e (((i+1:ℕ):ℝ)*β) - e ((i:ℝ)*β)
     =e ((i:ℝ)*β)*(e β - 1):=by
    rw[mul_sub,mul_one,LW]
    congr 1
    push_cast
    ring
   rw[amm,YN,Nv,one_mul,Q5]
   have aeU:=Real.abs_sin_le_abs (x:=ZW*β)
   have hpi: |ZW*β| =ZW* |β| :=by
    rw[abs_mul,abs_of_pos Wn]
   linarith[aeU,hpi.le,hpi.ge]
 have agK : ∑ n∈ZC N,a n*e ((n:ℝ)*β)
    = e (((N - 1:ℕ):ℝ)*β)*(∑ n∈ZC N,a n)
     - ∑ i∈ZC (N - 1),
      (e (((i+1:ℕ):ℝ)*β) - e ((i:ℝ)*β))*∑ j∈ZC (i+1),a j:=by
  have h:=Finset.sum_range_by_parts (f:= fun m:ℕ=>e ((m:ℝ)*β)) (g:=a) (n:=N)
  simp g7 [smul_eq_mul]at h
  calc ∑ n∈ZC N,a n*e ((n:ℝ)*β)
     = ∑ n∈ZC N,e ((n:ℝ)*β)*a n:=by
        apply ZG rfl
        intro n _
        ring
    _=_:=h
 rw[agK]
 calc ‖e (((N - 1:ℕ):ℝ)*β)*(∑ n∈ZC N,a n)
       - ∑ i∈ZC (N - 1),
        (e (((i+1:ℕ):ℝ)*β) - e ((i:ℝ)*β))*∑ j∈ZC (i+1),a j‖
    ≤ ‖e (((N - 1:ℕ):ℝ)*β)*(∑ n∈ZC N,a n)‖
       + ‖∑ i∈ZC (N - 1),
        (e (((i+1:ℕ):ℝ)*β) - e ((i:ℝ)*β))*∑ j∈ZC (i+1),a j‖ :=
       norm_sub_le _ _
   _ ≤ B + ((N - 1:ℕ):ℝ)*(2*ZW* |β| *B):=by
       apply add_le_add
       · rw[YN,Nv,one_mul]
         exact hB N le_rfl
       · calc ‖∑ i∈ZC (N - 1),
           (e (((i+1:ℕ):ℝ)*β) - e ((i:ℝ)*β))*∑ j∈ZC (i+1),a j‖
           ≤ ∑ i∈ZC (N - 1),
               ‖(e (((i+1:ℕ):ℝ)*β) - e ((i:ℝ)*β))*∑ j∈ZC (i+1),a j‖ :=
               norm_sum_le _ _
          _ ≤ ∑ _i∈ZC (N - 1),2*ZW* |β| *B:=by
               apply ZP
               intro i hi
               rw[YN]
               apply mul_le_mul (RV i) (hB (i+1) ?_) (norm_nonneg _) (by positivity)
               rw[ZI]at hi
               omega
          _ = ((N - 1:ℕ):ℝ)*(2*ZW* |β| *B):=by
               rw[YQ,XB,VE]
   _ ≤ B *(1+2*ZW*N* |β|):=by
       have hle:((N - 1:ℕ):ℝ)≤(N:ℝ):=by
        exact_mod_cast UF N 1
       have hnn:(0:ℝ)≤2*ZW* |β| :=by positivity
       nlinarith[hB0,hnn,hle,mul_le_mul_of_nonneg_right hle hnn]
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma acr (g :ℕ→ℂ) (κ:ℂ) (q r N:ℕ) (β:ℝ) (B:ℝ)
  (hB :∀ t≤N, ‖(∑ n∈(ZC t).filter (fun n=>n % q=r),g n)
   - (t:ℂ)*κ‖ ≤B):
  ‖(∑ n∈(ZC N).filter (fun n=>n % q=r),g n*e ((n:ℝ)*β))
   - κ*∑ n∈ZC N,e ((n:ℝ)*β)‖
   ≤B*(1+2*ZW*N* |β|):=by
 set a:ℕ→ℂ:= fun n=> (if n % q=r then g n else 0) - κ with ha
 have aiP:∀ t:ℕ,∑ n∈ZC t,a n
   =(∑ n∈(ZC t).filter (fun n=>n % q=r),g n) - (t:ℂ)*κ:=by
  intro t
  rw[ha]
  rw [Yl,SF,UR,add_zero,
   YQ,VE]
  simp[XB]
 have ahV : ∑ n∈ZC N,a n*e ((n:ℝ)*β)
   = (∑ n∈(ZC N).filter (fun n=>n % q=r),g n*e ((n:ℝ)*β))
    - κ*∑ n∈ZC N,e ((n:ℝ)*β):=by
  rw[ha]
  have E3:∀ n:ℕ,((if n % q=r then g n else 0) - κ)*e ((n:ℝ)*β)
    =(if n % q=r then g n*e ((n:ℝ)*β) else 0) - κ*e ((n:ℝ)*β):=by
   intro n
   by_cases h:n % q=r
   · rw[if_pos h,if_pos h]
     ring
   · rw[if_neg h,if_neg h]
     ring
  calc ∑ n ∈ZC N,((if n % q=r then g n else 0) - κ)*e ((n:ℝ)*β)
    = ∑ n∈ZC N,
         ((if n % q=r then g n*e ((n:ℝ)*β) else 0) - κ*e ((n:ℝ)*β)):=by
        apply ZG rfl
        intro n _
        exact E3 n
   _ = (∑ n∈ZC N,if n % q=r then g n*e ((n:ℝ)*β) else 0)
        - ∑ n∈ZC N,κ*e ((n:ℝ)*β):=by
        rw[Yl]
   _ = (∑ n∈(ZC N).filter (fun n=>n % q=r),g n*e ((n:ℝ)*β))
        - κ*∑ n∈ZC N,e ((n:ℝ)*β):=by
        rw[SF,UR,add_zero,Zk]
 rw[← ahV]
 apply abu
 intro t ht
 rw[aiP t]
 exact hB t ht
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
open ArithmeticFunction in
lemma P7 (a : ℤ) (q:ℕ) (hq:0<q) (ha:YK a q=1):
  ∑ r∈(ZC q).filter (fun r=>ZQ r q=1),e ((a:ℝ)*r/q)
   =(ZF q:ℂ):=by
 classical
 have Ky:q≠0:=hq.ne'
 have aiQ:∀ n:ℕ,n≠0→
   (∑ d∈n.divisors,(ZF d:ℂ))=if n=1 then 1 else 0:=by
  intro n hn
  have h:((ZF*XR:
    ArithmeticFunction ℤ)) n=(1:ArithmeticFunction ℤ) n:=by
   rw[X9]
  rw[WE,Wb]at h
  by_cases h1:n=1
  · rw[if_pos h1,h1]
    simp
  · rw[if_neg h1]
    rw[if_neg h1]at h
    have:((∑ d∈n.divisors,ZF d:ℤ):ℂ)=0:=by
     rw[h]
     norm_num
    push_cast at this
    exact this
 have adG:∀ r :ℕ,(ZQ r q).divisors=q.divisors.filter (fun d=>d∣r):=by
  intro r
  ext d
  simp g7 [Zi,ZB]
  constructor
  · rintro ⟨Om, -⟩
    rw[SX]at Om
    exact ⟨⟨Om.2,Ky⟩,Om.1⟩
  · rintro ⟨⟨Ri, -⟩,hdr⟩
    exact ⟨TN hdr Ri,fun hc=>Ky (WC.mp hc).2⟩
 have RV : ∑ r∈(ZC q).filter (fun r=>ZQ r q=1),e ((a:ℝ)*r/q)
   = ∑ d∈q.divisors,(ZF d:ℂ)
    *∑ r∈(ZC q).filter (fun r=>d∣r),e ((a:ℝ)*r/q):=by
  rw[Zp]
  have hpt : ∀ r∈ZC q,
    (if ZQ r q=1 then e ((a:ℝ)*r/q) else 0)
    = ∑ d∈q.divisors,if d∣r then (ZF d:ℂ)
      *e ((a:ℝ)*r/q) else 0:=by
   intro r _
   have agL:ZQ r q≠0:= fun hc=>Ky (WC.mp hc).2
   calc (if ZQ r q=1 then e ((a:ℝ)*r/q) else 0)
     = (if ZQ r q=1 then (1:ℂ) else 0)*e ((a:ℝ)*r/q):=by
         by_cases h:ZQ r q=1
         · rw[if_pos h,if_pos h,one_mul]
         · rw[if_neg h,if_neg h,zero_mul]
    _ = (∑ d∈(ZQ r q).divisors,(ZF d:ℂ))
          *e ((a:ℝ)*r/q):=by rw[aiQ _ agL]
    _ = ∑ d∈q.divisors.filter (fun d=>d∣r),
          (ZF d:ℂ)*e ((a:ℝ)*r/q):=by
         rw[adG r,Z1]
    _ = ∑ d∈q.divisors,if d∣r then (ZF d:ℂ)
          *e ((a:ℝ)*r/q) else 0:=by
         rw[Zp]
  rw[ZG rfl hpt,YB]
  apply ZG rfl
  intro d _
  rw[Zk,Zp]
 have L7 :∀ d∈q.divisors,
   (∑ r∈(ZC q).filter (fun r=>d∣r),e ((a:ℝ)*r/q))
   =if ((q/d:ℕ):ℤ)∣a then ((q/d:ℕ):ℂ) else 0:=by
  intro d hd
  rw[Zi]at hd
  obtain ⟨Ri, -⟩:=hd
  have hd0:0<d:=Za Ri hq
  have hm0:q/d≠0:=(Xl (YS hq Ri) hd0).ne'
  have hqe:d*(q/d)=q:=Zb Ri
  have Iz:(∑ r∈(ZC q).filter (fun r=>d∣r),e ((a:ℝ)*r/q))
    =∑ s∈ZC (q/d),e ((a:ℝ)*s /(q/d:ℕ)):=by
   apply Tv (fun r=>r/d) (fun s=>d*s)
   · intro r hr
     simp g7 [ZB,ZI]at hr
     rw[ZI]
     exact V9 Ri hr.1
   · intro s hs
     rw[ZI]at hs
     simp g7 [ZB,ZI]
     refine ⟨?_,Uk s rfl⟩
     have h1:d*s<d*(q/d):=mul_lt_mul_of_pos_left hs hd0
     rwa[hqe]at h1
   · intro r hr
     simp g7 [ZB]at hr
     exact Zb hr.2
   · intro s _
     exact Um s hd0
   · intro r hr
     simp g7 [ZB,ZI]at hr
     congr 1
     have o7:((q:ℝ))=(d:ℝ)*((q/d:ℕ):ℝ):=by
      exact_mod_cast hqe.symm
     have hrr :(r :ℝ)=(d:ℝ)*((r/d:ℕ):ℝ):=by
      exact_mod_cast (Zb hr.2).symm
     have anz:(d:ℝ)≠0:=Xg.mpr hd0.ne'
     have anA:((q/d:ℕ):ℝ)≠0:=Xg.mpr hm0
     rw[o7,hrr]
     field_simp
  rw[Iz,D5 a (q/d) hm0]
 rw[RV]
 have ak9:∑ d∈q.divisors,(ZF d:ℂ)
   *∑ r∈(ZC q).filter (fun r=>d∣r),e ((a:ℝ)*r/q)
   = ∑ d∈q.divisors,(ZF d:ℂ)
    *(if ((q/d:ℕ):ℤ)∣a then ((q/d:ℕ):ℂ) else 0):=
  ZG rfl (fun d hd=>by rw[L7 d hd])
 rw[ak9,Xw q]
 · rw[Nat.div_self hq]
   simp
 · intro d hd L6
   rw[Zi]at hd
   obtain ⟨Ri, -⟩:=hd
   have hd0:0<d:=Za Ri hq
   rw[if_neg,mul_zero]
   intro Om
   have hmq:(q/d:ℕ)∣q:=VQ Ri
   have aeV:(q/d)∣YK a q:=Int.dvd_gcd Om (by exact_mod_cast hmq)
   rw[ha]at aeV
   have hm1:(q/d:ℕ)=1:=Nat.dvd_one.mp aeV
   apply L6
   have hqe:d*(q/d)=q:=Zb Ri
   rw[hm1,mul_one]at hqe
   omega
 · intro agM
   exact absurd (Nat.mem_divisors_self q Ky) agM
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma L8 (a : ℤ) (q:ℕ) (hq:0<q):
  ∑ r ∈ (ZC q).filter (fun r=>ZQ r q=1),e ((a:ℝ)*r/q)
   = ∑ d∈q.divisors,(ZF d:ℂ)
    *(if ((q/d:ℕ):ℤ)∣a then ((q/d:ℕ):ℂ) else 0):=by
 classical
 have Ky:q≠0:=hq.ne'
 have aiQ:∀ n:ℕ,n≠0→
   (∑ d∈n.divisors,(ZF d:ℂ))=if n=1 then 1 else 0:=by
  intro n hn
  have h:((ZF*XR:
    ArithmeticFunction ℤ)) n=(1:ArithmeticFunction ℤ) n:=by
   rw[X9]
  rw[WE,Wb]at h
  by_cases h1:n=1
  · rw[if_pos h1,h1]
    simp
  · rw[if_neg h1]
    rw[if_neg h1]at h
    have:((∑ d∈n.divisors,ZF d:ℤ):ℂ)=0:=by
     rw[h]
     norm_num
    push_cast at this
    exact this
 have adG:∀ r :ℕ,(ZQ r q).divisors=q.divisors.filter (fun d=>d∣r):=by
  intro r
  ext d
  simp g7 [Zi,ZB]
  constructor
  · rintro ⟨Om, -⟩
    rw[SX]at Om
    exact ⟨⟨Om.2,Ky⟩,Om.1⟩
  · rintro ⟨⟨Ri, -⟩,hdr⟩
    exact ⟨TN hdr Ri,fun hc=>Ky (WC.mp hc).2⟩
 have RV : ∑ r∈(ZC q).filter (fun r=>ZQ r q=1),e ((a:ℝ)*r/q)
   = ∑ d∈q.divisors,(ZF d:ℂ)
    *∑ r∈(ZC q).filter (fun r=>d∣r),e ((a:ℝ)*r/q):=by
  rw[Zp]
  have hpt : ∀ r∈ZC q,
    (if ZQ r q=1 then e ((a:ℝ)*r/q) else 0)
    = ∑ d∈q.divisors,if d∣r then (ZF d:ℂ)
      *e ((a:ℝ)*r/q) else 0:=by
   intro r _
   have agL:ZQ r q≠0:= fun hc=>Ky (WC.mp hc).2
   calc (if ZQ r q=1 then e ((a:ℝ)*r/q) else 0)
     = (if ZQ r q=1 then (1:ℂ) else 0)*e ((a:ℝ)*r/q):=by
         by_cases h:ZQ r q=1
         · rw[if_pos h,if_pos h,one_mul]
         · rw[if_neg h,if_neg h,zero_mul]
    _ = (∑ d∈(ZQ r q).divisors,(ZF d:ℂ))
          *e ((a:ℝ)*r/q):=by rw[aiQ _ agL]
    _ = ∑ d∈q.divisors.filter (fun d=>d∣r),
          (ZF d:ℂ)*e ((a:ℝ)*r/q):=by
         rw[adG r,Z1]
    _ = ∑ d∈q.divisors,if d∣r then (ZF d:ℂ)
          *e ((a:ℝ)*r/q) else 0:=by
         rw[Zp]
  rw[ZG rfl hpt,YB]
  apply ZG rfl
  intro d _
  rw[Zk,Zp]
 have L7 :∀ d∈q.divisors,
   (∑ r∈(ZC q).filter (fun r=>d∣r),e ((a:ℝ)*r/q))
   =if ((q/d:ℕ):ℤ)∣a then ((q/d:ℕ):ℂ) else 0:=by
  intro d hd
  rw[Zi]at hd
  obtain ⟨Ri, -⟩:=hd
  have hd0:0<d:=Za Ri hq
  have hm0:q/d≠0:=(Xl (YS hq Ri) hd0).ne'
  have hqe:d*(q/d)=q:=Zb Ri
  have Iz:(∑ r∈(ZC q).filter (fun r=>d∣r),e ((a:ℝ)*r/q))
    =∑ s∈ZC (q/d),e ((a:ℝ)*s /(q/d:ℕ)):=by
   apply Tv (fun r=>r/d) (fun s=>d*s)
   · intro r hr
     simp g7 [ZB,ZI]at hr
     rw[ZI]
     exact V9 Ri hr.1
   · intro s hs
     rw[ZI]at hs
     simp g7 [ZB,ZI]
     refine ⟨?_,Uk s rfl⟩
     have h1:d*s<d*(q/d):=mul_lt_mul_of_pos_left hs hd0
     rwa[hqe]at h1
   · intro r hr
     simp g7 [ZB]at hr
     exact Zb hr.2
   · intro s _
     exact Um s hd0
   · intro r hr
     simp g7 [ZB,ZI]at hr
     congr 1
     have o7:((q:ℝ))=(d:ℝ)*((q/d:ℕ):ℝ):=by
      exact_mod_cast hqe.symm
     have hrr :(r :ℝ)=(d:ℝ)*((r/d:ℕ):ℝ):=by
      exact_mod_cast (Zb hr.2).symm
     have anz:(d:ℝ)≠0:=Xg.mpr hd0.ne'
     have anA:((q/d:ℕ):ℝ)≠0:=Xg.mpr hm0
     rw[o7,hrr]
     field_simp
  rw[Iz,D5 a (q/d) hm0]
 rw[RV]
 exact ZG rfl (fun d hd=>by rw[L7 d hd])
section VonMangoldtParseval
open ArithmeticFunction
open scoped ArithmeticFunction
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma aaI (N:ℕ):
  ∑ n∈ZS 0 N,Λ n^2≤(N:ℝ)*ZE N^2:=by
 calc ∑ n∈ZS 0 N,Λ n^2
   ≤ ∑ _n∈ZS 0 N,ZE N^2:=by
       apply ZP
       intro n hn
       simp g7 [Z9]at hn
       have h1:Λ n≤ZE n:=vonMangoldt_le_log
       have h2:ZE n≤ZE N:=by
        apply YP (by exact_mod_cast hn.1)
        exact_mod_cast hn.2
       have h3:Λ n≤ZE N:=le_trans h1 h2
       exact pow_le_pow_left₀ vonMangoldt_nonneg h3 2
  _ = (N:ℝ)*ZE N^2:=by
       rw[YQ,Nat.card_Ioc,Nat.sub_zero,XB]
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma aay (n:ℕ):
  (((ZS 0 n).filter (fun m=> ¬ m.Prime∧Λ m≠0)).card:ℝ)
    ≤(YZ n:ℝ)*(Yo 2 n+1):=by
 set s:=(ZS 0 n).filter (fun m=> ¬ m.Prime∧Λ m≠0) with hs
 have vE :s.card≤(Yo 2 n+1)*(ZS 0 (YZ n)).card:=by
  apply Finset.card_le_mul_card_image_of_maps_to (f:=Nat.minFac)
  · intro m hm
    rw[hs,ZB,Z9]at hm
    obtain ⟨⟨hm0,hmn⟩,hnp,hΛ⟩:=hm
    rw[Y6]at hΛ
    obtain ⟨p,k,hp,hk,rfl⟩:=hΛ
    have hp':=hp.nat_prime
    have hmf:(p^k).minFac=p:=Xp hp' hk.ne'
    rw[hmf,Z9]
    have hk2:2≤k:=by
     by_contra anB
     interval_cases k
     exact hnp (by simpa using hp')
    refine ⟨hp'.pos,?_⟩
    rw[Nat.le_sqrt]
    calc p*p=p^2:=by ring
     _≤p^k:=Xd hp'.pos hk2
     _≤n:=hmn
  · intro p _
    have ahW:(s.filter (fun m=>m.minFac=p)).card
      ≤(ZM 2 (Yo 2 n)).card:=by
     apply Vk (fun m=>Yo p m)
     · intro m hm
       simp g7 [YD,ZB]at hm
       obtain ⟨hms,hmf⟩:=hm
       rw[hs,ZB,Z9]at hms
       obtain ⟨⟨hm0,hmn⟩,hnp,hΛ⟩:=hms
       rw[Y6]at hΛ
       obtain ⟨q,k,hq,hk,rfl⟩:=hΛ
       have Ky:=hq.nat_prime
       have hqf:(q^k).minFac=q:=Xp Ky hk.ne'
       have hqp:q=p:=by rw[← hqf,hmf]
       subst hqp
       have hk2:2≤k:=by
        by_contra anB
        interval_cases k
        exact hnp (by simpa using Ky)
       simp g7 [YD,ZK,Nat.log_pow Ky.one_lt]
       refine ⟨hk2,?_⟩
       have h2k:2^k≤n:=le_trans (W5 Ky.two_le k) hmn
       exact Nat.le_log_of_pow_le (by norm_num) h2k
     · intro m1 hm1 m2 hm2 nD
       simp g7 [YD,ZB]at hm1 hm2
       obtain ⟨ak_,anC⟩:=hm1
       obtain ⟨ala,anD⟩:=hm2
       rw[hs,ZB]at ak_ ala
       obtain ⟨-, -,alb⟩:=ak_
       obtain ⟨-, -,ald⟩:=ala
       rw[Y6]at alb ald
       obtain ⟨q1,k1,hq1,hk1,rfl⟩:=alb
       obtain ⟨q2,k2,hq2,hk2,rfl⟩:=ald
       have ale:=hq1.nat_prime
       have anE:=hq2.nat_prime
       have hf1:(q1^k1).minFac=q1:=Xp ale hk1.ne'
       have hf2:(q2^k2).minFac=q2:=Xp anE hk2.ne'
       have anF:q1=p:=by rw[← hf1,anC]
       have anG:q2=p:=by rw[← hf2,anD]
       subst anF
       subst anG
       simp g7 [Nat.log_pow ale.one_lt]at nD
       rw[nD]
    calc (s.filter (fun m=>m.minFac=p)).card
      ≤(ZM 2 (Yo 2 n)).card:=ahW
     _≤Yo 2 n+1:=by rw[Nat.card_Icc]; omega
 have anH:(ZS 0 (YZ n)).card=YZ n:=by
  rw[Nat.card_Ioc,Nat.sub_zero]
 rw[anH]at vE
 calc (s.card:ℝ)≤((Yo 2 n+1)*YZ n:ℕ):=by exact_mod_cast vE
  _=(YZ n:ℝ)*(Yo 2 n+1):=by push_cast; ring
end VonMangoldtParseval
section ArcDecomposition
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma aao (P Q:ℕ):MeasurableSet (qX P Q):=by
 apply MeasurableSet.biUnion (Set.to_countable _)
 intro q _
 apply Vt
 intro a
 exact measurableSet_closedBall
open ArithmeticFunction
open scoped ArithmeticFunction
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma Rj (N:ℕ):
  ∑ n∈ZC N,Λ n^2≤(N:ℝ)*ZE N^2:=by
 calc ∑ n ∈ZC N,Λ n^2
   ≤ ∑ n∈ZC (N+1),Λ n^2:=by
       apply Xc
       · intro x hx; simp g7 [ZI]at hx⊢; omega
       · intro n _ _; exact Yb _
  _ = ∑ n∈ZS 0 N,Λ n^2:=by
       rw [show ZC (N+1)=insert 0 (ZS 0 N) from by
        ext k; simp g7 [ZI,XS,Z9]; omega,
        VF (by simp)]
       simp[SG]
  _≤(N:ℝ)*ZE N^2:=aaI N
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma Sl (P Q:ℕ) (hP:0<P):
  qX P Q ∩ZR (0:ℝ) 1
   ⊆ ⋃ pq∈nP P,
    ZO (((pq.2:ℤ):ℝ)/(pq.1:ℕ)) (1/(pq.1*(Q+1))):=by
 rintro x ⟨hx,alf⟩
 rw[qX,V5]at hx
 obtain ⟨q,⟨hq1,hqP⟩,hxq⟩:=hx
 rw[Zr]at hxq
 obtain ⟨a,ha⟩:=hxq
 rw[Zm,Z8]at ha
 have hqR:(1:ℝ)≤(q:ℝ):=by exact_mod_cast hq1
 have hQR:(0:ℝ)≤(Q:ℝ):=Yc Q
 have ao4:1/((q:ℝ)*(Q+1))≤1:=by
  rw[UQ (by nlinarith)]
  nlinarith
 have hx0:(0:ℝ)<x:=alf.1
 have hx1:x≤1:=alf.2
 have aiN:=abs_le.mp ha
 have aar :(0:ℝ)< (q:ℝ):=by linarith
 have agN: -(q:ℝ)≤(a:ℝ):=by
  have h1: -1≤(a:ℝ)/q:=by
   have:(a:ℝ)/q≥x - 1/((q:ℝ)*(Q+1)):=by linarith[aiN.2]
   linarith
  have:=mul_le_mul_of_nonneg_right h1 aar.le
  rw[div_mul_cancel₀ _ aar.ne']at this
  linarith
 have aeP:(a:ℝ)≤2*q:=by
  have h1:(a:ℝ)/q≤2:=by
   have:(a:ℝ)/q≤x+1/((q:ℝ)*(Q+1)):=by linarith[aiN.1]
   linarith
  have:=mul_le_mul_of_nonneg_right h1 aar.le
  rw[div_mul_cancel₀ _ aar.ne']at this
  linarith
 set g:ℕ:=YK a q with hg
 have hg0:0<g:=by
  rw[hg]
  apply Int.gcd_pos_of_ne_zero_right
  exact_mod_cast hq1.trans_lt' Nat.zero_lt_one |>.ne'
 set a':ℤ:=a/g with ha'
 set q':ℕ:=q/g with Ky
 have ajX:(g:ℤ)∣a:=by
  rw[hg]
  exact SN a (q:ℤ)
 have ags:g∣q:=by
  have h:=SH a (q:ℤ)
  rw[← hg]at h
  exact_mod_cast h
 have ahX:0<q':=Xl (YS (by omega) ags) hg0
 have acL:q'≤q:=XT q g
 have acs:a=g*a':=(Int.mul_ediv_cancel' ajX).symm
 have abw:q=g*q':=(Zb ags).symm
 have amn:YK a' q'=1:=by
  rw[ha',Ky]
  have h:=Int.gcd_div_gcd_div_gcd (i:=a) (j:=(q:ℤ)) (by
   rw[← hg]
   exact_mod_cast hg0)
  rw[← hg]at h
  convert h using 2
  push_cast
  rfl
 have dM:((a:ℝ))/q=((a':ℝ))/q':=by
  rw[acs,abw]
  push_cast
  rw[mul_comm ((g:ℝ)) ((a':ℝ)),mul_comm ((g:ℝ)) ((q':ℝ))]
  rw[mul_div_mul_right _ _ (by exact_mod_cast hg0.ne':((g:ℝ))≠0)]
 have alh:1/((q:ℝ)*(Q+1))≤1/((q':ℝ)*(Q+1)):=by
  apply YO
  · have:(0:ℝ)< (q':ℝ):=by exact_mod_cast ahX
    nlinarith
  · have h1:((q':ℕ):ℝ)≤((q:ℕ):ℝ):=by exact_mod_cast acL
    nlinarith
 have aoz:(0:ℝ)< (g:ℝ):=by exact_mod_cast hg0
 have ali: -(q':ℤ)≤a':=by
  have hR: -((q':ℕ):ℝ)≤((a':ℤ):ℝ):=by
   have h1: -((q:ℝ))≤(((g:ℤ)*a':ℤ):ℝ):=by
    rw[← acs]
    exact agN
   push_cast at h1
   have h2:(q:ℝ)=(g:ℝ)*((q':ℕ):ℝ):=by exact_mod_cast abw
   nlinarith
  exact_mod_cast hR
 have ajY:a'≤2*q':=by
  have hR:((a':ℤ):ℝ)≤2*((q':ℕ):ℝ):=by
   have h1:(((g:ℤ)*a':ℤ):ℝ)≤2*(q:ℝ):=by
    rw[← acs]
    exact aeP
   push_cast at h1
   have h2:(q:ℝ)=(g:ℝ)*((q':ℕ):ℝ):=by exact_mod_cast abw
   nlinarith
  exact_mod_cast hR
 rw[V5]
 refine ⟨(q',a'),?_,?_⟩
 · rw [nP, ZB,ZH,ZK,ZK]
   refine ⟨⟨⟨ahX,le_trans acL hqP⟩,?_,?_⟩,amn⟩
   · calc -(P:ℤ)≤ -(q':ℤ):=by
           have:(q':ℤ)≤P:=by exact_mod_cast le_trans acL hqP
           omega
      _≤a':=ali
   · calc a'≤2*q':=ajY
      _ ≤ 2*P:=by
           have:(q':ℤ)≤P:=by exact_mod_cast le_trans acL hqP
           omega
 · rw [Zm,Z8]
   calc |x - ((a':ℤ):ℝ)/(q':ℕ)| = |x - (a:ℝ)/q| :=by rw[dM]
    _≤1/((q:ℝ)*(Q+1)):=ha
    _≤1/((q':ℝ)*(Q+1)):=alh
end ArcDecomposition
end MinorArc
open MinorArc
open scoped ArithmeticFunction
section CrossFileInputs
end CrossFileInputs
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
abbrev _root_.v8:Prop:=
 ∀ (B :ℝ) (hB:1≤B),∃ c C:ℝ,0<c∧0<C∧∃ N₀:ℕ,∀ N:ℕ,N₀≤N→
  ∀ q:ℕ,0<q→(q:ℝ)≤ZE N^(B:ℝ)→
  ∀ r :ℕ,r<q→ZQ r q=1→
  ∀ t:ℕ,t≤N→
  ‖(∑ n∈(ZC t).filter (fun n=>n % q=r),((Λ n:ℝ):ℂ))
   - (t:ℂ)*(1/(q.totient:ℂ))‖
   ≤C*N*ZV (-c*ZE N^((1:ℝ)/10))
section CrossFileInputsD
end CrossFileInputsD
section CrossFileInputsE
end CrossFileInputsE
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma Oo (P Q:ℕ):
  (⋃ pq∈nP P,
     ZO ((pq.2:ℝ)/(pq.1:ℕ)) (1/(pq.1*(Q+1))))
    ⊆qX P Q:=by
 intro x hx
 simp g7 [Zr]at hx
 obtain ⟨pq,hpq,amp⟩:=hx
 simp g7 [nP,ZB,ZH,ZK]at hpq
 obtain ⟨⟨⟨hq1,hqP⟩,_⟩,_⟩:=hpq
 rw[qX]
 refine V5.mpr ⟨pq.1,⟨hq1,hqP⟩,?_⟩
 exact Zr.mpr ⟨pq.2,amp⟩
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma RD (P Q:ℕ) (hP:0<P):
  qX P Q ∩ZR (0:ℝ) 1
   = (⋃ pq∈nP P,
     ZO ((pq.2:ℝ)/(pq.1:ℕ)) (1/(pq.1*(Q+1))))
    ∩ZR (0:ℝ) 1:=by
 apply Wd
 · intro x hx
   exact ⟨Sl P Q hP hx,hx.2⟩
 · intro x hx
   exact ⟨Oo P Q hx.1,hx.2⟩
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma aaJ (c:ℝ) (hc:0<c) (k:ℕ) (δ:ℝ) (hδ:0<δ):
  ∃ N₀:ℕ,∀ N:ℕ,N₀≤N→
   (ZE N)^k*ZV (-c*(ZE N)^((1:ℝ)/10))≤δ:=by
 set s:ℝ:= c /(20*k+20) with acM
 have hs:0<s:=by rw[acM]; positivity
 have hs2:0<s^2:=by positivity
 have ak7:c≠0:=ne_of_gt hc
 have amq:(10*(k:ℝ))*s≤ c /2:=by
  have anI:(0:ℝ)<20*(k:ℝ)+20:=by positivity
  have key:(10*(k:ℝ))*s=(10*(k:ℝ)*c)/(20*(k:ℝ)+20):=by rw[acM]; ring
  rw[key,Y4 anI]
  have hk0:(0:ℝ)≤(k:ℝ):=by positivity
  nlinarith[hc,hk0,mul_nonneg hk0 hc.le]
 set D:ℝ:=4/s^2+(2/c)* |ZE δ| +1 with aaX
 have hD4:4/s^2≤D:=by
  rw[aaX]; linarith[mul_nonneg (show (0:ℝ)≤2/c by positivity) (abs_nonneg (ZE δ))]
 have amr :(2/c)* |ZE δ| ≤D:=by
  rw[aaX]; linarith[show (0:ℝ)≤4/s^2 by positivity]
 have hD0:0<D:=by rw[aaX]; positivity
 refine ⟨Nat.ceil (ZV (D^10))+1,fun N hN=>?_⟩
 have acN:ZV (D^10)≤(N:ℝ):=by
  have h1:(⌈ZV (D^10)⌉₊ :ℝ)≤(N:ℝ):=by
   have: ⌈ZV (D^10)⌉₊ ≤N:=by omega
   exact_mod_cast this
  linarith[Nat.le_ceil (ZV (D^10))]
 have agO:(1:ℝ)≤ZV (D^10):=by
  rw[← UL]; exact Wh.mpr (by positivity)
 have hN1:(1:ℝ)≤(N:ℝ):=le_trans agO acN
 have alj:(0:ℝ)≤ZE N:=XP hN1
 have abx:D^10≤ZE N:=by
  calc D^10=ZE (ZV (D^10)):=(Real.log_exp _).symm
   _≤ZE N:=YP (Xf _) acN
 have aiR:(0:ℝ)<ZE N:=lt_of_lt_of_le (by positivity) abx
 set L:ℝ:=ZE N^((1:ℝ)/10) with agP
 have hL0:0<L:=by rw[agP]; exact Real.rpow_pos_of_pos aiR _
 have ams:L^(10*k)=(ZE N)^k:=by
  rw[agP, ← Yv (ZE N^((1:ℝ)/10)) (10*k),
   ← W6 alj, ← Yv (ZE N) k]
  congr 1; push_cast; ring
 have hLD:D ≤L:=by
  rw[agP]
  have anJ:D =(D^10:ℝ)^((1:ℝ)/10):=by
   rw[← Yv D 10, ← W6 hD0.le]; norm_num
  rw[anJ]
  exact T7 (by positivity) abx (by norm_num)
 have agQ:L≤ZV (s*L):=by
  have hq:=TP (s*L/2)
  have hsq:ZV (s*L)=ZV (s*L/2)*ZV (s*L/2):=by
   rw[← VT]; congr 1; ring
  have adH:(0:ℝ)≤ s*L/2+1:=by positivity
  have agR:(s*L/2+1)^2≤ZV (s*L):=by
   rw[hsq]; nlinarith[mul_le_mul hq hq adH (Xf (s*L/2)).le]
  have hge:4/s^2≤L:=le_trans hD4 hLD
  have anK:(4:ℝ)≤L*s^2:=(Y4 hs2).mp hge
  have anL:L≤ s^2*L^2/4:=by nlinarith[anK,hL0]
  nlinarith[agR,anL,mul_nonneg hs.le hL0.le]
 have hLk:L^(10*k)≤ZV ((10*(k:ℝ))*s*L):=by
  calc L ^(10*k)≤(ZV (s*L))^(10*k):=pow_le_pow_left₀ hL0.le agQ (10*k)
   _ = ZV ((10*(k:ℝ))*(s*L)):=by
        rw[← SI]; congr 1; push_cast; ring
   _=ZV ((10*(k:ℝ))*s*L):=by congr 1; ring
 have aiS:ZV ((10*(k:ℝ))*s*L)*ZV (-c*L)≤ZV (-(c/2)*L):=by
  rw[← VT]
  apply Wh.mpr
  nlinarith[amq,hL0.le]
 have anM:ZV (-(c/2)*L)≤δ:=by
  rw[← Real.le_log_iff_exp_le hδ]
  have h1: -(c/2)*L≤ -(c/2)*D:=by
   nlinarith[mul_nonneg (show (0:ℝ)≤ c/2 by positivity) (show (0:ℝ)≤L - D by linarith[hLD])]
  have P8: |ZE δ| ≤(c/2)*D:=by
   calc |ZE δ| =(c/2)*((2/c)* |ZE δ|):=by field_simp
    _≤(c/2)*D:=mul_le_mul_of_nonneg_left amr (by positivity)
  have h2: -(c/2)*D ≤ZE δ:=by
   have aeW: -|ZE δ| ≤ZE δ:=neg_abs_le _
   linarith[P8,aeW]
  linarith
 calc (ZE N)^k*ZV (-c*L)
   =L^(10*k)*ZV (-c*L):=by rw[ams]
  _ ≤ ZV ((10*(k:ℝ))*s*L)*ZV (-c*L):=
       mul_le_mul_of_nonneg_right hLk (Xf _).le
  _≤ZV (-(c/2)*L):=aiS
  _≤δ:=anM
section CrossFileInputsMinor
end CrossFileInputsMinor
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma acO (k:ℕ) (K:ℝ) (hK:0<K):
  ∃ N₀:ℕ,∀ N:ℕ,N₀≤N→K*(ZE N)^k≤(N:ℝ):=by
 set s:ℝ:=1/(2*k+2) with acM
 have hs:0<s:=by rw[acM]; positivity
 have hs2:0<s^2:=by positivity
 have hks:(k:ℝ)*s≤1/2:=by
  rw[acM]
  rw[show (k:ℝ)*(1/(2*k+2))=(k:ℝ)/(2*k+2) from by ring,
   div_le_div_iff₀ (by positivity) (by norm_num)]
  have hk0:(0:ℝ)≤(k:ℝ):=by positivity
  nlinarith[hk0]
 set D:ℝ:=4/s^2+2* |ZE K| +1 with aaX
 have hD4:4/s^2≤D:=by
  rw[aaX]; linarith[abs_nonneg (ZE K)]
 have hDK:2* |ZE K| ≤D:=by
  rw[aaX]; linarith[show (0:ℝ)≤4/s^2 by positivity]
 have hD0:0<D:=by rw[aaX]; positivity
 refine ⟨Nat.ceil (ZV D)+1,fun N hN=>?_⟩
 have acN:ZV D ≤(N:ℝ):=by
  have h1:(⌈ZV D⌉₊ :ℝ)≤(N:ℝ):=by
   have: ⌈ZV D⌉₊ ≤N:=by omega
   exact_mod_cast this
  linarith[Nat.le_ceil (ZV D)]
 have agO:(1:ℝ)≤ZV D:=by
  rw[← UL]; exact Wh.mpr (by positivity)
 have hN1:(1:ℝ)≤(N:ℝ):=le_trans agO acN
 have abx:D ≤ZE N:=by
  calc D =ZE (ZV D):=(Real.log_exp _).symm
   _≤ZE N:=YP (Xf _) acN
 set u:ℝ:=ZE N with aoS
 have hu0:0<u:=lt_of_lt_of_le hD0 abx
 have huD:D ≤u:=abx
 have anN:(N:ℝ)=ZV u:=(Real.exp_log (by linarith)).symm
 have agQ:u≤ZV (s*u):=by
  have hq:=TP (s*u/2)
  have hsq:ZV (s*u)=ZV (s*u/2)*ZV (s*u/2):=by
   rw[← VT]; congr 1; ring
  have adH:(0:ℝ)≤ s*u/2+1:=by positivity
  have agR:(s*u/2+1)^2≤ZV (s*u):=by
   rw[hsq]; nlinarith[mul_le_mul hq hq adH (Xf (s*u/2)).le]
  have hge:4/s^2≤u:=le_trans hD4 huD
  have anO:(4:ℝ)≤u*s^2:=(Y4 hs2).mp hge
  have anP:u≤ s^2*u^2/4:=by nlinarith[anO,hu0]
  nlinarith[agR,anP,mul_nonneg hs.le hu0.le]
 have huk:u^k≤ZV (u/2):=by
  calc u ^k≤(ZV (s*u))^k:=pow_le_pow_left₀ hu0.le agQ k
   _=ZV ((k:ℝ)*(s*u)):=by rw[← SI]
   _ ≤ ZV (u/2):=by
        apply Wh.mpr; nlinarith[hks,hu0.le]
 have amt:K≤ZV (u/2):=by
  rw[← Real.log_le_iff_le_exp hK]
  have aeW:ZE K≤ |ZE K| :=le_abs_self _
  linarith[hDK,huD,aeW]
 calc K *u^k≤ZV (u/2)*ZV (u/2):=
       mul_le_mul amt huk (by positivity) (Xf _).le
  _=ZV u:=by rw[← VT]; congr 1; ring
  _=(N:ℝ):=anN.symm
open scoped ArithmeticFunction
open Finset
section CrossFileInputs
end CrossFileInputs
namespace MajorArcMainTerm
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
def Pa (q n:ℕ):ℂ:=
 ∑ r∈(ZC q).filter (fun r=>ZQ r q=1),e ((n:ℝ)*r/q)
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
def K7 (q n:ℕ):ℤ:=
 ∑ d∈q.divisors,ZF d*(if q/d∣n then ((q/d:ℕ):ℤ) else 0)
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma OE (q n:ℕ) (hq:0<q):Pa q n=(K7 q n:ℂ):=by
 have h:=L8 (n:ℤ) q hq
 rw[Pa]
 have anQ:(∑ r∈(ZC q).filter (fun r=>ZQ r q=1),e ((n:ℝ)*r/q))
   =∑ r∈(ZC q).filter (fun r=>ZQ r q=1),e (((n:ℤ):ℝ)*r/q):=by
  apply ZG rfl; intro r _; rw[Zw]
 rw[anQ,h,K7,Int.cast_sum]
 refine ZG rfl (fun d _=>?_)
 rw[Xh,Int.cast_ite,Zw,X0]
 congr 1
 exact if_congr Xm rfl rfl
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
def acP (n:ℕ):ArithmeticFunction ℤ:=
 ⟨fun m=>if m∣n then (m:ℤ) else 0,by simp⟩
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma Sm (n m:ℕ):acP n m=if m∣n then (m:ℤ) else 0:=rfl
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma Sz (q n:ℕ):K7 q n=(ZF*acP n) q:=by
 rw[SJ,Nat.sum_divisorsAntidiagonal
  (f:= fun d e=> (ZF d)*acP n e)]
 rw[K7]
 apply ZG rfl
 intro d _
 rw[Sm]
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma aek (n:ℕ):(acP n).IsMultiplicative:=by
 refine ⟨by rw[Sm]; simp,?_⟩
 intro a b hab
 simp g7 [Sm]
 by_cases ha:a∣n<;>by_cases hb:b∣n
 · rw[if_pos ha,if_pos hb,if_pos (ZD.mul_dvd_of_dvd_of_dvd hab ha hb)]; push_cast; ring
 · rw[if_pos ha,if_neg hb,if_neg (fun h=>hb (dvd_trans (Dvd.intro_left a rfl) h))]; ring
 · rw[if_neg ha,if_pos hb,if_neg (fun h=>ha (dvd_trans (Uk b rfl) h))]; ring
 · rw[if_neg ha,if_neg hb,if_neg (fun h=>ha (dvd_trans (Uk b rfl) h))]; ring
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma aiT (n q1 q2:ℕ) (h:ZD q1 q2):
  K7 (q1*q2) n=K7 q1 n*K7 q2 n:=by
 rw[Sz,Sz,Sz]
 exact (Y5.mul (aek n)).2 h
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma aeX (p n:ℕ) (hp:p.Prime):
  Pa p n=if p∣n then (p - 1:ℂ) else -1:=by
 by_cases hd:p∣n
 · rw [if_pos hd]
   have hp0:(p:ℝ)≠0:=Xg.mpr hp.pos.ne'
   obtain ⟨k,hk⟩:=hd
   have aaV :Pa p n
     =∑ _r∈(ZC p).filter (fun r=>ZQ r p=1),(1:ℂ):=by
    rw[Pa]
    apply ZG rfl
    intro r _
    have hpr :((n:ℝ)*(r :ℝ)/(p:ℝ))=((k*r :ℕ):ℝ):=by
     rw[hk]; push_cast; field_simp
    rw[hpr]
    simp g7 [e]
    rw[show (2*ZW*X8*(((k*r :ℕ):ℝ):ℂ))
          =((k*r :ℤ):ℂ)*(2*(ZW:ℂ)*X8) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
   rw[aaV,YQ,XB,mul_one]
   have vE:((ZC p).filter (fun r=>ZQ r p=1)).card=p - 1:=by
    rw[← Xq hp,UA]
    apply Vm (fun r _=>r)
    · intro r hr
      rw[ZB]at hr⊢
      exact ⟨hr.1,by rw[ZD,WG]; exact hr.2⟩
    · intro r _ r' _ h; exact h
    · intro r hr
      rw[ZB]at hr
      exact ⟨r,by rw[ZB]; exact ⟨hr.1,by rw[WG]; exact hr.2⟩,rfl⟩
   rw[vE]
   have hp1:1≤p:=hp.one_lt.le
   push_cast[Y0 hp1]
   ring
 · rw [if_neg hd]
   have aeY:YK (n:ℤ) p=1:=by
    have hc:ZD n p:=(hp.coprime_iff_not_dvd.mpr hd).symm
    rw[WZ]; exact hc
   have hr :=P7 (n:ℤ) p hp.pos aeY
   have adI :Pa p n
     = ∑ r∈(ZC p).filter (fun r=>ZQ r p=1),
      e ((((n:ℤ):ℝ))*r/p):=by
    rw[Pa]
    apply ZG rfl
    intro r _
    rw[Zw]
   rw[adI,hr]
   norm_num[XE hp]
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma agS (p n:ℕ) (hp:p.Prime):
  K7 p n=if p∣n then ((p:ℤ) - 1) else -1:=by
 have h1:(K7 p n:ℂ)=if p∣n then ((p:ℂ) - 1) else -1:=by
  rw[← OE p n hp.pos,aeX p n hp]
 have h2:((if p∣n then ((p:ℤ) - 1) else -1:ℤ):ℂ)
   =if p∣n then ((p:ℂ) - 1) else -1:=by
  split<;>push_cast<;>ring
 exact_mod_cast h1.trans h2.symm
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
def aeZ (n:ℕ):ArithmeticFunction ℝ:=
 ⟨fun q=> (ZF q:ℝ)^2*(K7 q n:ℝ)/(ZT q:ℝ)^2,
  by simp⟩
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma aby (n q:ℕ):
 aeZ n q=(ZF q:ℝ)^2*(K7 q n:ℝ)
  /(ZT q:ℝ)^2:=rfl
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma ab8 (p:ℕ) (hp:3≤p):
  (p:ℝ)^((6:ℝ)/5)≤((p:ℝ) - 1)^2:=by
 have hpR:(3:ℝ)≤(p:ℝ):=by exact_mod_cast hp
 have aiU:(p:ℝ)^6≤((p:ℝ) - 1)^10:=by
  obtain ⟨k,rfl⟩:∃ k,p=k+3:=⟨p - 3,by omega⟩
  push_cast
  have hpm:((k:ℝ)+3 - 1)=(k:ℝ)+2:=by ring
  have h5:((k:ℝ)+3)^3≤((k:ℝ)+2)^5:=by
   nlinarith[pow_nonneg (show (0:ℝ)≤(k:ℝ) by positivity) 5,
    pow_nonneg (show (0:ℝ)≤(k:ℝ) by positivity) 4,
    pow_nonneg (show (0:ℝ)≤(k:ℝ) by positivity) 3,Yb (k:ℝ)]
  calc ((k:ℝ)+3)^6=(((k:ℝ)+3)^3)^2:=by ring
   _≤(((k:ℝ)+2)^5)^2:=by apply pow_le_pow_left₀ (by positivity) h5
   _=((k:ℝ)+2)^10:=by ring
   _=((k:ℝ)+3 - 1)^10:=by rw[hpm]
 have h15:=T7 (by positivity:(0:ℝ)≤(p:ℝ)^6) aiU
  (by norm_num:(0:ℝ)≤(1:ℝ)/5)
 rw [← Yv (p:ℝ) 6, ← Yv ((p:ℝ) - 1) 10,
  ← W6 (by positivity:(0:ℝ)≤(p:ℝ)),
  ← W6 (by linarith:(0:ℝ)≤(p:ℝ) - 1)]at h15
 norm_num at h15
 exact h15
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma Rk (q :ℕ) (hq:Squarefree q) (vF:Odd q):
  (q:ℝ)^((6:ℝ)/5)≤(ZT q:ℝ)^2:=by
 induction q using Nat.strong_induction_on with
 | _ q IH =>
   rcases eq_or_ne q 1 with rfl | hq1
   · norm_num
   · have hq0:q≠0:=hq.ne_zero
     have hq2:2≤q:=by omega
     have hpp:(q.minFac).Prime:=Nat.minFac_prime hq1
     have ajL:q.minFac∣q:=Nat.minFac_dvd q
     set p:=q.minFac with hp
     set m:=q/p with hm
     have hpm:p*m=q:=Zb ajL
     have ajM:0< m:=by
      rcases WM m with h | h
      · rw[h,mul_zero]at hpm; omega
      · exact h
     have hp3:3≤p:=by
      have hp2:p≠2:=by
       intro h2
       have h2q:(2:ℕ)∣q:=h2▸ajL
       exact (Wz.mpr vF) (even_iff_two_dvd.mpr h2q)
      have:=hpp.two_le; omega
     have amu:m∣q:=⟨p,by rw[← hpm]; ring⟩
     have aeY:ZD p m:=by
      rw[hpp.coprime_iff_not_dvd]
      intro Om
      have anR:p*p∣q:=by rw[← hpm]; exact mul_dvd_mul_left p Om
      exact hpp.ne_one (Nat.isUnit_iff.mp (hq p anR))
     have aiV:Squarefree m:=XG amu hq
     have aeQ:Odd m:=by
      rcases V6 m with he | ho
      · exfalso
        have hqe:Even q:=by rw[← hpm]; exact he.mul_left p
        exact (Wz.mpr vF) hqe
      · exact ho
     have anS:m<q:=by
      rw[← hpm]; exact (Nat.lt_mul_iff_one_lt_left ajM).mpr hpp.one_lt
     have hIH:=IH m anS aiV aeQ
     rw[← hpm,WA aeY,Xq hpp]
     have hp1:1≤p:=hpp.one_le
     push_cast[Y0 hp1]
     rw[Real.mul_rpow (by positivity) (by positivity)]
     calc (p:ℝ)^((6:ℝ)/5)*(m:ℝ)^((6:ℝ)/5)
       ≤ ((p:ℝ) - 1)^2*(ZT m:ℝ)^2:=
           mul_le_mul (ab8 p hp3) hIH (by positivity) (by positivity)
      _=(((p:ℝ) - 1)*(ZT m:ℝ))^2:=by ring
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma aaK (q:ℕ) (hq:Squarefree q):
  (q:ℝ)^((6:ℝ)/5)≤4*(ZT q:ℝ)^2:=by
 rcases V6 q with he | ho
 · obtain ⟨m,hm⟩:=he
   have hm2:q=2*m:=by omega
   have ajM:0< m:=by
    rcases WM m with h | h
    · rw[h,mul_zero]at hm2; exact absurd hm2 hq.ne_zero
    · exact h
   have aeQ:Odd m:=by
    rcases V6 m with hme | hmo
    · exfalso
      obtain ⟨k,hk⟩:=hme
      have:(2*2)∣q:=⟨k,by omega⟩
      exact (by decide:¬ IsUnit 2) (hq 2 this)
    · exact hmo
   have aiV:Squarefree m:=hq.squarefree_of_dvd ⟨2,by rw[hm2]; ring⟩
   have aeY:ZD 2 m:=by
    rw[Z7.coprime_iff_not_dvd YG]
    intro h
    exact (Wz.mpr aeQ) (even_iff_two_dvd.mpr h)
   have hIH:=Rk m aiV aeQ
   rw[hm2,WA aeY,Xq YG]
   push_cast
   rw[Real.mul_rpow (by positivity) (by positivity)]
   have h2r :(2:ℝ)^((6:ℝ)/5)≤4:=by
    calc (2:ℝ)^((6:ℝ)/5)≤(2:ℝ)^(2:ℝ):=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
     _=4:=by norm_num
   have RV:(2:ℝ)^((6:ℝ)/5)*(m:ℝ)^((6:ℝ)/5)
     ≤4*(ZT m:ℝ)^2:=
    mul_le_mul h2r hIH (by positivity) (by norm_num)
   nlinarith[RV]
 · have h:=Rk q hq ho
   nlinarith[h,Yb (ZT q:ℝ)]
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma afR (q n :ℕ) (hn:1≤n):
  |K7 q n| ≤∑ d∈n.divisors,(d:ℤ):=by
 rw[K7]
 calc |∑ d ∈ q.divisors,ZF d
       *(if q/d∣n then ((q/d:ℕ):ℤ) else 0)|
   ≤ ∑ d∈q.divisors, |ZF d
       *(if q/d∣n then ((q/d:ℕ):ℤ) else 0)| :=YU _ _
  _ ≤ ∑ d ∈ q.divisors,(if q/d∣n then ((q/d:ℕ):ℤ) else 0):=by
       apply ZP
       intro d _
       rw[abs_mul]
       have hμ: |(ZF d:ℤ)| ≤1:=WH
       have hnn:(0:ℤ)≤(if q/d∣n then ((q/d:ℕ):ℤ) else 0):=by
        split<;>positivity
       calc |(ZF d:ℤ)| * |if q/d∣n then ((q/d:ℕ):ℤ) else 0|
         ≤ 1* |if q/d∣n then ((q/d:ℕ):ℤ) else 0| :=
             mul_le_mul_of_nonneg_right hμ (abs_nonneg _)
        _=(if q/d∣n then ((q/d:ℕ):ℤ) else 0):=by rw[one_mul,abs_of_nonneg hnn]
  _ = ∑ d∈q.divisors,(if d∣n then ((d:ℕ):ℤ) else 0):=
       Nat.sum_div_divisors q (fun e=>if e∣n then ((e:ℕ):ℤ) else 0)
  _=∑ d∈q.divisors.filter (fun d=>d∣n),(d:ℤ):=(Zp _ _).symm
  _ ≤ ∑ d∈n.divisors,(d:ℤ):=by
       apply Xc
       · intro d hd
         rw[ZB]at hd
         rw[Zi]
         exact ⟨hd.2,by omega⟩
       · intro d _ _; positivity
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma acQ (n:ℕ) (hn:1≤n):Summable (fun q=> ‖aeZ n q‖):=by
 have hσ:(0:ℝ)≤(∑ d∈n.divisors,(d:ℝ)):=by positivity
 apply V0 (fun q=>norm_nonneg _)
  (f:= fun q:ℕ=>4*(∑ d∈n.divisors,(d:ℝ))*(1/(q:ℝ)^((6:ℝ)/5)))
 · intro q
   rw[aby,norm_div,YN]
   have amv: ‖(ZF q:ℝ)^2‖ =(ZF q:ℝ)^2:=by
    rw[Yq,abs_of_nonneg (by positivity)]
   have amw: ‖(ZT q:ℝ)^2‖ =(ZT q:ℝ)^2:=by
    rw[Yq,abs_of_nonneg (by positivity)]
   rw[amv,amw]
   have hcR: ‖(K7 q n:ℝ)‖ ≤(∑ d∈n.divisors,(d:ℝ)):=by
    have nD: ‖(K7 q n:ℝ)‖ =((|K7 q n| :ℤ):ℝ):=by
     rw[Yq,Int.cast_abs]
    rw[nD]
    calc ((|K7 q n| :ℤ):ℝ)≤((∑ d∈n.divisors,(d:ℤ):ℤ):ℝ):=by
          exact_mod_cast afR q n hn
     _=∑ d∈n.divisors,(d:ℝ):=by push_cast; rfl
   have ajN:(0:ℝ)≤ ‖(K7 q n:ℝ)‖ :=norm_nonneg _
   by_cases hsf:Squarefree q
   · have anT:(ZF q:ℝ)^2≤1:=by
      have h': |(ZF q:ℝ)| ≤1:=by
         exact_mod_cast WH (n:=q)
      nlinarith[sq_abs (ZF q:ℝ),
         abs_nonneg (ZF q:ℝ),h']
     have alk:(0:ℝ)< (ZT q:ℝ)^2:=by
      have:0<ZT q:=Y9.mpr hsf.ne_zero.bot_lt
      positivity
     have aar :(0:ℝ)< (q:ℝ)^((6:ℝ)/5):=by
      have hq0:0<q:=hsf.ne_zero.bot_lt
      have:(0:ℝ)< (q:ℝ):=by exact_mod_cast hq0
      positivity
     rw[mul_one_div,div_le_div_iff₀ alk aar]
     nlinarith[anT,hcR,ajN,hσ,aaK q hsf,
      mul_le_mul hcR (aaK q hsf) aar.le hσ,
      mul_nonneg ajN aar.le]
   · rw[Xj hsf]
     simp
     positivity
 · apply Summable.mul_left
   exact (Real.summable_one_div_nat_rpow).mpr (by norm_num)
end MajorArcMainTerm
open MajorArcMainTerm
open Finset
section B1
open MeasureTheory
end B1
section B2
open MeasureTheory
end B2
section B3
end B3
section B4
open MeasureTheory
end B4
open MeasureTheory
section Inputs
end Inputs
open Finset
section Inputs
end Inputs
section TruncationMinkowski
end TruncationMinkowski
section EpsSmall
open Filter Topology
end EpsSmall
section TruncFinal
open Filter Topology
end TruncFinal
section SingSeriesBridge
end SingSeriesBridge
section HabB
open MeasureTheory Finset
end HabB
open Finset
namespace GoldbachReduction
variable (Bad:ℕ→Prop) [DecidablePred Bad]
open ArithmeticFunction
open scoped ArithmeticFunction
section PhaseF
open scoped ArithmeticFunction
open ArithmeticFunction
end PhaseF
end GoldbachReduction
namespace GoldbachReduction
end GoldbachReduction
end GoldbachChain
end CrossFileInputs
end
section
open Finset MeasureTheory
namespace Erdos689
def aO
  (iQ:Finset ℕ) (c8:ℕ→ℂ) (b9:ℤ)
  (α:ℝ):ℂ:=
 ∑ n∈iQ,
  c8 n*GoldbachChain.e (((b9:ℝ)*n)*α)
lemma Nw
  (bD n residue:ℕ) (f9:0<bD):
  (∑ j ∈ZC bD,
    GoldbachChain.e
     (((n:ℝ) - (residue:ℝ))*j/bD))=
    if n % bD =residue % bD
    then (bD:ℂ)
    else 0:=by
 have ael:
   ((bD:ℤ)∣(n:ℤ) - (residue:ℤ))↔
     n % bD =residue % bD:=by
  constructor
  · intro h
    exact (WR.mpr h).symm
  · intro h
    exact WR.mp h.symm
 have adJ:=
  GoldbachChain.MinorArc.D5
   ((n:ℤ) - (residue:ℤ)) bD f9.ne'
 simpa g7 [Int.cast_sub,Zw,ael]
  using adJ
lemma M5
  (iQ:Finset ℕ) (c8:ℕ→ℂ)
  (bD residue:ℕ) (f9:0<bD) (α:ℝ):
  aO
   (iQ.filter fun n=>n % bD =residue % bD)
   c8 1 α =
     (bD : ℂ)⁻¹*
      ∑ j ∈ ZC bD,
       GoldbachChain.e
         (-((residue:ℝ)*j/bD))*
        aO iQ c8 1
         (α+(j:ℝ)/bD):=by
 classical
 have acR:(bD:ℂ)≠0:=by
  exact_mod_cast f9.ne'
 unfold aO
 simp g7 [U5,one_mul]
 rw[Zp,Zk]
 simp_rw[Zk]
 rw[YB]
 apply ZG rfl
 intro n _
 have Kz:=
  Nw bD n residue f9
 have AN : ∀ j:ℕ,
   GoldbachChain.e (-((residue:ℝ)*j/bD))*
        GoldbachChain.e ((n:ℝ)*(α+(j:ℝ)/bD))=
       GoldbachChain.e ((n:ℝ)*α)*
        GoldbachChain.e
         (((n:ℝ) - (residue:ℝ))*j/bD):=by
  intro j
  rw[GoldbachChain.LW,GoldbachChain.LW]
  congr 1
  ring
 calc
  (if n % bD =residue % bD
    then c8 n*GoldbachChain.e ((n:ℝ)*α)
    else 0)=
       c8 n *GoldbachChain.e ((n:ℝ)*α)*
        ((bD:ℂ)⁻¹*
          if n % bD =residue % bD
          then (bD:ℂ)
          else 0):=by
    split<;>simp[acR]
  _ = c8 n * GoldbachChain.e ((n:ℝ)*α)*
        ((bD : ℂ)⁻¹*
          ∑ j ∈ZC bD,
           GoldbachChain.e
            (((n:ℝ) - (residue:ℝ))*j/bD)):=by
    rw[Kz]
  _ = ∑ j ∈ Finset.range bD,
        (bD : ℂ)⁻¹*
         (GoldbachChain.e (-((residue:ℝ)*j/bD))*
           (c8 n*
             GoldbachChain.e
              ((n:ℝ)*(α+(j:ℝ)/bD)))):=by
    rw[Zk,Zk]
    apply ZG rfl
    intro j _
    calc
       c8 n * GoldbachChain.e ((n:ℝ)*α)*
          ((bD :ℂ)⁻¹*
            GoldbachChain.e
             (((n:ℝ) - (residue:ℝ))*j/bD))=
          ((bD : ℂ)⁻¹*c8 n)*
            (GoldbachChain.e ((n:ℝ)*α)*
              GoldbachChain.e
               (((n:ℝ) - (residue:ℝ))*j/bD)):=by
        ring
       _ = ((bD : ℂ)⁻¹*c8 n)*
           (GoldbachChain.e (-((residue:ℝ)*j/bD))*
             GoldbachChain.e
              ((n:ℝ)*(α+(j:ℝ)/bD))):=by
        rw[← AN j]
       _ = (bD : ℂ)⁻¹*
           (GoldbachChain.e (-((residue:ℝ)*j/bD))*
             (c8 n*
               GoldbachChain.e
                ((n:ℝ)*(α+(j:ℝ)/bD)))):=by
        ring
lemma IE
  (iQ:Finset ℕ) (c8:ℕ→ℂ)
  (bD residue:ℕ) (f9:0<bD)
  (α bound:ℝ)
  (pU :∀ j∈ZC bD,
   ‖aO iQ c8 1
    (α+(j:ℝ)/bD)‖ ≤bound):
  ‖aO
   (iQ.filter fun n=>n % bD =residue % bD)
   c8 1 α‖ ≤bound:=by
 have ae0:(0:ℝ)< (bD:ℝ):=by
  exact_mod_cast f9
 have oX:0≤bound:=by
  have i6:0∈ZC bD:=ZI.mpr f9
  exact (norm_nonneg _).trans (pU 0 i6)
 rw [M5
  iQ c8 bD residue f9 α]
 calc
  ‖(bD : ℂ)⁻¹ *
    ∑ j ∈ ZC bD,
     GoldbachChain.e (-((residue:ℝ)*j/bD))*
      aO iQ c8 1
       (α+(j:ℝ)/bD)‖ =
    (bD : ℝ)⁻¹*
     ‖∑ j ∈ ZC bD,
      GoldbachChain.e (-((residue:ℝ)*j/bD))*
       aO iQ c8 1
        (α+(j:ℝ)/bD)‖ :=by
   rw[YN,norm_inv,UU]
  _ ≤ (bD : ℝ)⁻¹*
    ∑ j ∈ ZC bD,
     ‖GoldbachChain.e (-((residue:ℝ)*j/bD))*
      aO iQ c8 1
       (α+(j:ℝ)/bD)‖ :=by
   apply mul_le_mul_of_nonneg_left (norm_sum_le _ _)
   positivity
  _ ≤(bD :ℝ)⁻¹*
    ∑ _j∈ZC bD,bound:=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   apply ZP
   intro j hj
   rw[YN,GoldbachChain.Nv,one_mul]
   exact pU j hj
  _ =bound:=by
   rw[YQ,VE,XB]
   field_simp
lemma JP
  (left center right:Finset ℕ)
  (w7 sI u8:ℕ→ℂ)
  (jq jC oc:ℤ):
  (∫ α in (0 :ℝ)..1,
    aO left w7 jq α*
     aO center sI jC α*
      aO right u8 oc α)=
    ∑ x∈left,∑ y∈center,∑ z∈right,
     if jq *(x:ℤ)+jC*(y:ℤ)+
            oc*(z:ℤ)=0
     then w7 x*sI y *u8 z
     else 0:=by
 classical
 have E3 : ∀ x y z:ℕ,
   IntervalIntegrable
    (fun α : ℝ=>
     (w7 x *sI y *u8 z)*
       GoldbachChain.e
          (((jq*(x:ℤ)+jC*(y:ℤ)+
            oc*(z:ℤ):ℤ):ℝ)*α))
    volume 0 1:=by
  intro x y z
  apply XC
  unfold GoldbachChain.e
  fun_prop
 have L7 : ∀ x y :ℕ,
   IntervalIntegrable
    (fun α : ℝ =>
     ∑ z ∈ right,
      (w7 x *sI y *u8 z)*
          GoldbachChain.e
           (((jq*(x:ℤ)+jC*(y:ℤ)+
             oc*(z:ℤ):ℤ):ℝ)*α))
    volume 0 1:=by
  intro x y
  apply XC
  unfold GoldbachChain.e
  fun_prop
 have ab0 : ∀ x : ℕ,
   IntervalIntegrable
    (fun α : ℝ =>
     ∑ y ∈ center,∑ z∈right,
      (w7 x *sI y *u8 z)*
          GoldbachChain.e
           (((jq*(x:ℤ)+jC*(y:ℤ)+
             oc*(z:ℤ):ℤ):ℝ)*α))
    volume 0 1:=by
  intro x
  apply XC
  unfold GoldbachChain.e
  fun_prop
 have aaY : ∀ α ∈Set.uIcc (0:ℝ) 1,
   aO left w7 jq α*
    aO center sI jC α*
     aO right u8 oc α=
    ∑ x ∈ left,∑ y∈center,∑ z∈right,
     (w7 x *sI y *u8 z)*
       GoldbachChain.e
        (((jq*(x:ℤ)+jC*(y:ℤ)+
          oc*(z:ℤ):ℤ):ℝ)*α):=by
  intro α _
  unfold aO
  simp_rw[Z1,Zk]
  apply ZG rfl
  intro x _
  simp_rw[Z1]
  rw[YB]
  apply ZG rfl
  intro y _
  apply ZG rfl
  intro z _
  have AN :
    (((jq *(x:ℤ)+jC*(y:ℤ)+
        oc*(z:ℤ):ℤ):ℝ)*α)=
        ((jq :ℝ)*x)*α+
          ((jC:ℝ)*y)*α+
            ((oc:ℝ)*z)*α:=by
   push_cast
   ring
  rw[AN, ← GoldbachChain.LW, ← GoldbachChain.LW]
  ring
 rw[intervalIntegral.integral_congr aaY]
 rw[intervalIntegral.integral_finsetSum (fun x _=>ab0 x)]
 apply ZG rfl
 intro x _
 rw[intervalIntegral.integral_finsetSum (fun y _=>L7 x y)]
 apply ZG rfl
 intro y _
 rw[intervalIntegral.integral_finsetSum (fun z _=>E3 x y z)]
 apply ZG rfl
 intro z _
 rw [intervalIntegral.integral_const_mul,
  GoldbachChain.MinorArc.agJ]
 split<;>simp_all
def dQ
  (left center right:Finset ℕ) (og m_:ℕ):
  Finset (ℕ×(ℕ×ℕ)):=
 (left.product (center.product right)).filter fun bR=>
   og *bR.1+bR.2.2=
    m_ *bR.2.1
lemma E4
  (left center right:Finset ℕ)
  (w7 sI u8:ℕ→ℂ)
  (og m_:ℕ):
  (∫ α in (0:ℝ)..1,
    aO left w7 (og:ℤ) α*
     aO center sI
      (-(m_:ℤ)) α*
      aO right u8 1 α)=
    ∑ bR ∈
      dQ left center right
          og m_,
     w7 bR.1*sI bR.2.1*
      u8 bR.2.2:=by
 classical
 rw[JP]
 unfold dQ
 rw[Zp]
 change
  (∑ x ∈ left,∑ y∈center,∑ z∈right,
    if (og :ℤ)*(x:ℤ)+
     (-(m_:ℤ))*(y:ℤ)+
       (1:ℤ)*(z:ℤ)=0
    then w7 x*sI y *u8 z
    else 0)=
    ∑ bR ∈ left×ˢ (center×ˢ right),
     if og*bR.1+bR.2.2=
          m_ *bR.2.1
     then w7 bR.1*sI bR.2.1*
      u8 bR.2.2
     else 0
 rw[Yp]
 apply ZG rfl
 intro x _
 rw[Yp]
 apply ZG rfl
 intro y _
 apply ZG rfl
 intro z _
 have BX :
   (og : ℤ)*(x:ℤ)+
        (-(m_:ℤ))*(y:ℤ)+
          (1:ℤ)*(z:ℤ)=0↔
       og*x+z=m_ *y:=by
  constructor
  · intro h
    have o7:
        ((og*x+z:ℕ):ℤ)=
          ((m_ *y:ℕ):ℤ):=by
     push_cast
     nlinarith[h]
    exact_mod_cast o7
  · intro h
    have o7:
        ((og*x+z:ℕ):ℤ)=
          ((m_ *y:ℕ):ℤ):=by
     exact_mod_cast h
    push_cast at o7
    nlinarith[o7]
 split<;>rename_i h
 · rw[if_pos (BX.mp h)]
 · rw[if_neg (fun h'=>h (BX.mpr h'))]
lemma Oc
  (left center right:Finset ℕ)
  (og m_:ℕ):
  (∫ α in (0:ℝ)..1,
    aO left (fun _=>1) (og:ℤ) α*
     aO center (fun _=>1)
      (-(m_:ℤ)) α*
      aO right (fun _=>1) 1 α)=
    ((dQ left center right
      og m_).card:ℂ):=by
 rw[E4]
 simp
lemma RG
  (iQ:Finset ℕ) (c8:ℕ→ℂ)
  (b9:ℤ) (α:ℝ):
  (starRingEnd ℂ) (aO iQ c8 b9 α)=
    aO iQ
     (fun n=> (starRingEnd ℂ) (c8 n)) (-b9) α:=by
 unfold aO
 rw[map_sum]
 apply ZG rfl
 intro n _
 rw[map_mul,GoldbachChain.ak5]
 congr 1
 push_cast
 ring
lemma OH
  (iQ:Finset ℕ) (c8:ℕ→ℂ)
  (b9:ℤ) (lZ:b9≠0):
  (∫ α in (0:ℝ)..1,
    aO iQ c8 b9 α*
     (starRingEnd ℂ)
       (aO iQ c8 b9 α))=
    ∑ n∈iQ,
     c8 n*(starRingEnd ℂ) (c8 n):=by
 classical
 have afS:∀ α:ℝ,
   aO {0} (fun _=> (1:ℂ)) 0 α=1:=by
  intro α
  simp[aO,GoldbachChain.e]
 have acS:∀ x y:ℕ,
   b9*(x:ℤ)+(-b9)*(y:ℤ)=0↔x =y:=by
  intro x y
  have vG:
   b9 *(x:ℤ)+(-b9)*(y:ℤ)=
        b9*((x:ℤ) - (y:ℤ)):=by ring
  rw[vG]
  constructor
  · intro h
    have i6:(x:ℤ) - (y:ℤ)=0:=
     (mul_eq_zero.mp h).resolve_left lZ
    exact_mod_cast sub_eq_zero.mp i6
  · intro h
    subst y
    simp
 have S5:=JP
  iQ iQ {0}
  c8
  (fun n=> (starRingEnd ℂ) (c8 n))
  (fun _=> (1:ℂ))
  b9 (-b9) 0
 simp g7 [Finset.sum_singleton,zero_mul,add_zero,mul_one]at S5
 simp_rw[afS,mul_one, ← RG]at S5
 rw[S5]
 apply ZG rfl
 intro x hx
 rw[Xw x]
 · rw[if_pos ((acS x x).mpr rfl)]
 · intro y _ hy
   rw[if_neg]
   exact fun h=>hy ((acS x y).mp h).symm
 · intro h
   exact (h hx).elim
lemma zL
  (iQ:Finset ℕ) (c8:ℕ→ℂ)
  (b9:ℤ) (lZ:b9≠0):
  (∫ α in (0:ℝ)..1,
    ‖aO iQ c8 b9 α‖ ^2)=
    ∑ n∈iQ, ‖c8 n‖ ^2:=by
 have Fh:=
  OH iQ c8 b9 lZ
 have ajO:∀ z:ℂ,
   z*(starRingEnd ℂ) z=((‖z‖ ^2:ℝ):ℂ):=by
  intro z
  rw[Complex.mul_conj,Vw]
 have P9 :
   (∫ α in (0:ℝ)..1,
     aO iQ c8 b9 α*
      (starRingEnd ℂ)
        (aO iQ c8 b9 α))=
     ((∫ α in (0:ℝ)..1,
       ‖aO iQ c8 b9 α‖ ^2:ℝ):ℂ):=by
  rw[← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro α _
  exact ajO _
 have v7:
   (∑ n∈iQ,c8 n*(starRingEnd ℂ) (c8 n))=
     ((∑ n∈iQ, ‖c8 n‖ ^2:ℝ):ℂ):=by
  rw[Complex.ofReal_sum]
  exact ZG rfl (fun n _=>ajO (c8 n))
 rw[P9,v7]at Fh
 exact_mod_cast Fh
lemma nQ
  (iQ:Finset ℕ) (N:ℕ)
  (wP:iQ⊆ZC N)
  (b9:ℤ) (lZ:b9≠0):
  (∫ α in (0:ℝ)..1,
    ‖aO iQ
     (fun n=> ((ZA n:ℝ):ℂ))
     b9 α‖ ^2)≤
    (N:ℝ)*ZE N^2:=by
 rw[zL iQ _ b9 lZ]
 calc
  (∑ n ∈iQ,
     ‖((ZA n:ℝ):ℂ)‖ ^2)=
     ∑ n∈iQ,ZA n^2:=by
    apply ZG rfl
    intro n _
    rw[Yk,Yq,sq_abs]
  _ ≤ ∑ n∈ZC N,
     ZA n^2:=by
    apply Xc wP
    intro n _ _
    positivity
  _ ≤(N:ℝ)*ZE N^2:=
    GoldbachChain.MinorArc.Rj N
lemma q8
  (first jh jQ:ℝ→ℂ)
  (kB:Continuous first)
  (kD:Continuous jh)
  (L9:Continuous jQ)
  (l8:Set ℝ)
  (Gb:MeasurableSet l8)
  (q9:l8⊆ZR (0:ℝ) 1)
  (bound:ℝ)
  (oX:0≤bound)
  (adK:∀ α∈l8, ‖first α‖ ≤bound):
  ‖∫ α in l8,first α*jh α*jQ α‖ ≤
   bound/2*
    ((∫ α in (0:ℝ)..1, ‖jh α‖ ^2)+
      (∫ α in (0:ℝ)..1, ‖jQ α‖ ^2)):=by
 have acu:
   IntegrableOn (fun α=> ‖first α*jh α*jQ α‖)
    l8 volume:=
  (((kB.mul kD).mul L9).norm.integrableOn_Ioc).mono_set q9
 have RP:
   IntegrableOn (fun α=> ‖jh α‖ ^2) l8 volume:=
  ((kD.norm.pow 2).integrableOn_Ioc).mono_set q9
 have S6:
   IntegrableOn (fun α=> ‖jQ α‖ ^2) l8 volume:=
  ((L9.norm.pow 2).integrableOn_Ioc).mono_set q9
 have acv:
   IntegrableOn
    (fun α=>bound/2*(‖jh α‖ ^2+ ‖jQ α‖ ^2))
    l8 volume:=
  (RP.add S6).const_mul (bound/2)
 have aaY:∀ α∈l8,
   ‖first α*jh α*jQ α‖ ≤
    bound/2*(‖jh α‖ ^2+ ‖jQ α‖ ^2):=by
  intro α oK
  have jY:
    ‖jh α‖ * ‖jQ α‖ ≤
        (‖jh α‖ ^2+ ‖jQ α‖ ^2)/2:=by
   nlinarith[Yb (‖jh α‖ - ‖jQ α‖)]
  calc
   ‖first α*jh α*jQ α‖ =
        ‖first α‖ *(‖jh α‖ * ‖jQ α‖):=by
    rw[YN,YN]
    ring
   _ ≤ bound*(‖jh α‖ * ‖jQ α‖):=
    mul_le_mul_of_nonneg_right (adK α oK)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
   _ ≤ bound*
        ((‖jh α‖ ^2+ ‖jQ α‖ ^2)/2):=
    mul_le_mul_of_nonneg_left jY oX
   _=bound/2*(‖jh α‖ ^2+ ‖jQ α‖ ^2):=by ring
 calc
  ‖∫ α in l8,first α*jh α*jQ α‖ ≤
    ∫ α in l8, ‖first α*jh α*jQ α‖ :=
   Y8 _
  _ ≤ ∫ α in l8,
    bound/2*(‖jh α‖ ^2+ ‖jQ α‖ ^2):=
   Wf acu
    acv Gb aaY
  _ = bound/2*
    ((∫ α in l8, ‖jh α‖ ^2)+
          (∫ α in l8, ‖jQ α‖ ^2)):=by
   rw [Yd,
    W7 RP S6]
  _ ≤ bound/2*
    ((∫ α in (0:ℝ)..1, ‖jh α‖ ^2)+
          (∫ α in (0:ℝ)..1, ‖jQ α‖ ^2)):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   exact add_le_add
    (GoldbachChain.MinorArc.aaq
      jh kD l8 q9)
    (GoldbachChain.MinorArc.aaq
      jQ L9 l8 q9)
abbrev _root_.Oq:Prop:=
 ∀ (N P Q :ℕ)
  (hP:2≤P)
  (hPN:P^3≤N)
  (S7:P≤Q)
  (hPQ:P*Q≤N)
  (α:ℝ)
  (oK : α∈ZR (0:ℝ) 1 \ GoldbachChain.qX P Q), ‖∑ n∈ZS 0 N,
    ((ZA n:ℝ):ℂ)*
      GoldbachChain.e ((n:ℝ)*α)‖ ≤
   300*(N:ℝ)*(ZE N+2)^3/YL P
def rD (P Q:ℕ):Set ℝ:=
 ⋃ k :ℤ,
  (fun α:ℝ=>α - (k:ℝ)) ⁻¹'
   (ZR (0:ℝ) 1 \ GoldbachChain.qX P Q)
def gW (bD P Q:ℕ):Set ℝ:=
 Set.Ioc (0:ℝ) 1∩
  ⋂ j :Fin bD,
   (fun α:ℝ=>α+(j.val:ℝ)/bD) ⁻¹'
    rD P Q
def AO (P Q:ℕ):Set ℝ:=
 (rD P Q)ᶜ
lemma OI (P Q:ℕ):
  MeasurableSet (rD P Q):=by
 unfold rD
 apply Vt
 intro k
 exact
  (measurableSet_Ioc.diff
    (GoldbachChain.MinorArc.aao P Q)).preimage
    (continuous_id.sub continuous_const).measurable
lemma v9 (bD P Q:ℕ):
  MeasurableSet (gW bD P Q):=by
 unfold gW
 apply measurableSet_Ioc.inter
 apply MeasurableSet.iInter
 intro j
 exact
  (OI P Q).preimage
    (continuous_id.add continuous_const).measurable
lemma Ql
  (bD P Q:ℕ) (α:ℝ):
  α ∈ gW bD P Q↔
   α ∈ Set.Ioc (0:ℝ) 1∧
    ∀ j ∈ ZC bD,
     ∃ k :ℤ,
      α +(j:ℝ)/bD - (k:ℝ)∈
       ZR (0:ℝ) 1 \ GoldbachChain.qX P Q:=by
 simp g7 [gW,rD,
  WS,Set.mem_iInter,Vv,Zr]
 constructor
 · rintro ⟨oK,pU⟩
   refine ⟨oK,?_⟩
   intro j hj
   exact pU ⟨j,ZI.mp hj⟩
 · rintro ⟨oK,pU⟩
   refine ⟨oK,?_⟩
   intro j
   exact pU j.val (ZI.mpr j.isLt)
lemma LI
  (iQ:Finset ℕ)
  (c8:ℕ→ℂ)
  (b9:ℤ)
  (α:ℝ)
  (k:ℤ):
  aO iQ c8 b9 (α+(k:ℝ))=
   aO iQ c8 b9 α:=by
 unfold aO
 apply ZG rfl
 intro n hn
 have AN :
   ((b9 :ℝ)*(n:ℝ))*(α+(k:ℝ))=
       ((b9:ℝ)*(n:ℝ))*α+
         (((b9*(n:ℤ)*k:ℤ):ℝ)):=by
  push_cast
  ring
 rw [AN, ← GoldbachChain.LW,GoldbachChain.MinorArc.aaU,
  mul_one]
lemma Od
  (bD P Q:ℕ):
  Set.Ioc (0:ℝ) 1 \ gW bD P Q=
   Set.Ioc (0:ℝ) 1∩
    ⋃ j :Fin bD,
     (fun α:ℝ=>α+(j.val:ℝ)/bD) ⁻¹'
      AO P Q:=by
 classical
 ext α
 simp[gW,AO]
lemma NZ
  (lower upper :ℕ)
  (j5:lower≤upper)
  (c8:ℕ→ℂ)
  (b9:ℤ)
  (α:ℝ):
  aO (ZS lower upper) c8 b9 α=
   aO (ZS 0 upper) c8 b9 α -
    aO (ZS 0 lower) c8 b9 α:=by
 have BZ:
   Disjoint (ZS 0 lower) (ZS lower upper):=
  Finset.Ioc_disjoint_Ioc_of_le (le_refl lower)
 have ae1:
   ZS 0 lower∪ZS lower upper=
    ZS 0 upper :=
  Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le lower) j5
 have IG :
   aO (ZS 0 lower) c8 b9 α+
    aO (ZS lower upper) c8 b9 α=
     aO (ZS 0 upper) c8 b9 α:=by
  unfold aO
  rw[← WT BZ,ae1]
 apply (eq_sub_iff_add_eq).2
 simpa[add_comm] using IG
lemma JQ
  (lower upper P:ℕ)
  (gX:1≤lower)
  (j5:lower≤upper):
  300*(lower :ℝ)*(ZE lower+2)^3/YL P≤
   300*(upper :ℝ)*(ZE upper+2)^3/YL P:=by
 have agT:(lower :ℝ)≤(upper :ℝ):=by
  exact_mod_cast j5
 have aem:(0:ℝ)<lower :=by
  exact_mod_cast gX
 have anh:0≤ZE lower :=
  XP (by exact_mod_cast gX)
 have aaZ:ZE (lower :ℝ)≤ZE (upper :ℝ):=
  YP aem agT
 gcongr
lemma D6 (hOMAStop2:_root_.Oq)
  (lower N P Q bD residue:ℕ)
  (hP:2≤P)
  (ab1:P^3≤lower)
  (S7:P≤Q)
  (aa0:P*Q≤lower)
  (j5:lower≤N)
  (f9:0<bD)
  (α:ℝ)
  (oK:α∈gW bD P Q):
  ‖aO
   ((ZS lower N).filter
     fun n=>n % bD =residue % bD)
   (fun n=> ((ZA n:ℝ):ℂ))
   1 α‖ ≤
   600*(N:ℝ)*(ZE N+2)^3/YL P:=by
 have hPN:P^3≤N:=ab1.trans j5
 have hPQ:P*Q≤N:=aa0.trans j5
 have gX:1≤lower :=by
  have agU:1≤P:=by omega
  have:1≤P^3:= one_le_pow₀ agU
  omega
 apply IE
  (ZS lower N)
  (fun n=> ((ZA n:ℝ):ℂ))
  bD residue f9 α
  (600*(N:ℝ)*(ZE N+2)^3/YL P)
 intro j hj
 obtain ⟨k,hk⟩:=
  ((Ql bD P Q α).mp oK).2 j hj
 let β:ℝ:=α+(j:ℝ)/bD - (k:ℝ)
 have OJ :
   aO (ZS lower N)
        (fun n=> ((ZA n:ℝ):ℂ))
        1 (α+(j:ℝ)/bD)=
       aO (ZS lower N)
        (fun n=> ((ZA n:ℝ):ℂ))
        1 β:=by
  simpa[β] using
   LI (ZS lower N)
       (fun n=> ((ZA n:ℝ):ℂ))
       1 β k
 have afT :
   ‖aO (ZS 0 N)
        (fun n=> ((ZA n:ℝ):ℂ))
        1 β‖ ≤
       300*(N:ℝ)*(ZE N+2)^3/YL P:=by
  simpa[aO] using
   hOMAStop2
       N P Q hP hPN S7 hPQ β hk
 have afU :
   ‖aO (ZS 0 lower)
        (fun n=> ((ZA n:ℝ):ℂ))
        1 β‖ ≤
       300*(N:ℝ)*(ZE N+2)^3/YL P:=by
  calc
   ‖aO (ZS 0 lower)
        (fun n=> ((ZA n:ℝ):ℂ))
        1 β‖ ≤
        300*(lower :ℝ)*(ZE lower+2)^3/YL P:=by
       simpa[aO] using
        hOMAStop2
         lower P Q hP ab1 S7 aa0 β hk
   _ ≤300*(N:ℝ)*(ZE N+2)^3/YL P:=
       JQ lower N P gX j5
 rw [OJ,
  NZ lower N j5]
 calc
  ‖aO (ZS 0 N)
        (fun n=> ((ZA n:ℝ):ℂ)) 1 β -
       aO (ZS 0 lower)
        (fun n=> ((ZA n:ℝ):ℂ)) 1 β‖ ≤
       ‖aO (ZS 0 N)
        (fun n=> ((ZA n:ℝ):ℂ)) 1 β‖ +
       ‖aO (ZS 0 lower)
        (fun n=> ((ZA n:ℝ):ℂ)) 1 β‖ :=
   norm_sub_le _ _
  _ ≤(300*(N:ℝ)*(ZE N+2)^3/YL P)+
        (300*(N:ℝ)*(ZE N+2)^3/YL P):=
   add_le_add afT afU
  _ =600*(N:ℝ)*(ZE N+2)^3/YL P:=by
   ring
lemma Qm
  (first jh jQ l5 lJ oL:ℂ)
  (RW GU DG:ℝ)
  (kB: ‖first - l5‖ ≤RW)
  (kD: ‖jh - lJ‖ ≤GU)
  (L9: ‖jQ - oL‖ ≤DG):
  ‖first *jh*jQ - l5*lJ* oL‖ ≤
   RW * (‖lJ‖ +GU)*
     (‖oL‖ +DG)+
    ‖l5‖ *GU*(‖oL‖ +DG)+
    ‖l5‖ * ‖lJ‖ *DG:=by
 have al3:0≤RW:=(norm_nonneg _).trans kB
 have alm:0≤GU:=(norm_nonneg _).trans kD
 have al4:0≤DG:=(norm_nonneg _).trans L9
 have al5: ‖jh‖ ≤ ‖lJ‖ +GU:=by
  calc
   ‖jh‖ = ‖lJ+(jh - lJ)‖ :=by
    congr 1
    ring
   _ ≤ ‖lJ‖ + ‖jh - lJ‖ :=
    norm_add_le _ _
   _≤ ‖lJ‖ +GU:=by gcongr
 have amx: ‖jQ‖ ≤ ‖oL‖ +DG:=by
  calc
   ‖jQ‖ = ‖oL+(jQ - oL)‖ :=by
    congr 1
    ring
   _ ≤ ‖oL‖ + ‖jQ - oL‖ :=
    norm_add_le _ _
   _≤ ‖oL‖ +DG:=by gcongr
 have agV :
   first *jh*jQ - l5*lJ* oL=
    (first - l5)*jh*jQ+
      l5*(jh - lJ)*jQ+
      l5*lJ*(jQ - oL):=by
  ring
 rw[agV]
 calc
  ‖(first - l5)*jh*jQ+
    l5*(jh - lJ)*jQ+
    l5*lJ*(jQ - oL)‖ ≤
    ‖(first - l5)*jh*jQ‖ +
     ‖l5*(jh - lJ)*jQ‖ +
     ‖l5*lJ*(jQ - oL)‖ :=by
   calc
    ‖(first - l5)*jh*jQ+
          l5*(jh - lJ)*jQ+
          l5*lJ*(jQ - oL)‖ ≤
          ‖(first - l5)*jh*jQ+
           l5*(jh - lJ)*jQ‖ +
           ‖l5*lJ*(jQ - oL)‖ :=
     norm_add_le _ _
    _ ≤ ‖(first - l5)*jh*jQ‖ +
           ‖l5*(jh - lJ)*jQ‖ +
           ‖l5*lJ*(jQ - oL)‖ :=by
     gcongr
     exact norm_add_le _ _
  _ ≤ RW * (‖lJ‖ +GU)*
          (‖oL‖ +DG)+
    ‖l5‖ *GU*(‖oL‖ +DG)+
    ‖l5‖ * ‖lJ‖ *DG:=by
   simp g7 [YN]
   gcongr
lemma OL
  (iQ:Finset ℕ)
  (c8:ℕ→ℂ)
  (b9 aP:ℤ)
  (bD residue:ℕ)
  (f9:0<bD)
  (β:ℝ):
  aO
   (iQ.filter fun n=>n % bD =residue)
   c8 b9 ((aP:ℝ)/bD +β)=
     GoldbachChain.e
      (((b9:ℝ)*residue)*aP/bD)*
      aO
        (iQ.filter fun n=>n % bD =residue)
        c8 b9 β:=by
 unfold aO
 rw[Zk]
 apply ZG rfl
 intro n hn
 have jM:n % bD =residue:=
  (ZB.mp hn).2
 have aln:bD *(n/bD)+residue=n:=by
  rw[← jM]
  exact SY n bD
 have ajZ:
   (n :ℝ)=(bD:ℝ)*((n/bD:ℕ):ℝ)+
       (residue:ℝ):=by
  exact_mod_cast aln.symm
 have ae0:(bD:ℝ)≠0:=by
  exact_mod_cast f9.ne'
 have AN :
   ((b9 : ℝ)*n)*((aP:ℝ)/bD +β)=
       (((b9*aP*(n/bD:ℕ):ℤ):ℝ))+
         (((b9:ℝ)*residue)*aP/bD +
           ((b9:ℝ)*n)*β):=by
  rw[Xh,Xh,Zw,ajZ]
  field_simp
  ring
 rw [AN, ← GoldbachChain.LW,GoldbachChain.MinorArc.aaU,
  one_mul, ← GoldbachChain.LW]
 ring
def e6
  (c C:ℝ) (N:ℕ) (b9:ℤ) (β:ℝ):ℝ:=
 C *N*ZV (-c*ZE N^((1:ℝ)/10))*
  (1+2*ZW*N* |(b9:ℝ)*β|)
lemma Pd
  (lower upper :ℕ)
  (j5:lower≤upper)
  (c8:ℕ→ℂ)
  (b9:ℤ)
  (α:ℝ):
  aO (ZJ lower upper) c8 b9 α=
   aO (ZC upper) c8 b9 α -
    aO (ZC lower) c8 b9 α:=by
 unfold aO
 exact Xr _ j5
lemma Mb
  (lower upper :ℕ)
  (j5:lower≤upper)
  (bD residue:ℕ)
  (c8:ℕ→ℂ)
  (b9:ℤ)
  (α:ℝ):
  aO
   ((ZJ lower upper).filter
     fun n=>n % bD =residue)
   c8 b9 α=
   aO
      ((ZC upper).filter
        fun n=>n % bD =residue)
      c8 b9 α -
     aO
      ((ZC lower).filter
        fun n=>n % bD =residue)
      c8 b9 α:=by
 unfold aO
 simp_rw[Zp]
 exact Xr _ j5
def e7
  (lower upper bD residue:ℕ)
  (b9 aP:ℤ)
  (β:ℝ):ℂ:=
 GoldbachChain.e
   (((b9:ℝ)*residue)*aP/bD)*
  ((1 /(bD.totient:ℂ))*
    aO
     (ZJ lower upper) (fun _=>1) b9 β)
lemma GA (hOMAStop1 :_root_.v8)
  (B:ℝ) (hB:1≤B):
  ∃ c C : ℝ, 0 < c ∧ 0<C∧∃ N₀:ℕ,
   ∀ N : ℕ, N₀ ≤ N →
    ∀ lower upper :ℕ,lower≤upper→upper≤N→
      ∀ bD : ℕ, 0 <bD→
       (bD:ℝ)≤ZE N^B→
       ∀ residue :ℕ,residue<bD→
        ZQ residue bD =1→
        ∀ b9 aP :ℤ,∀ β:ℝ,
              ‖aO
                ((ZJ lower upper).filter
                  fun n=>n % bD =residue)
                (fun n=> ((ZA n:ℝ):ℂ))
                b9 ((aP:ℝ)/bD +β) -
               e7
                lower upper bD residue b9 aP β‖ ≤
               2*e6 c C N b9 β:=by
 obtain ⟨c,C,hc,hC,N₀,Qr⟩:=
  hOMAStop1 B hB
 refine ⟨c,C,hc,hC,N₀,?_⟩
 intro N hN lower upper j5 jR bD f9 RY
  residue jM qH b9 aP β
 let Rd:ℂ:=
  GoldbachChain.e
   (((b9:ℝ)*residue)*aP/bD)
 let κ:ℂ:=1/(bD.totient:ℂ)
 let error :ℝ:=
  C*N*ZV (-c*ZE N^((1:ℝ)/10))
 have KB:0≤error :=by
  dsimp[error]
  positivity
 have agt : ∀ T:ℕ,T≤N→
   ‖aO
         ((ZC T).filter
           fun n=>n % bD =residue)
         (fun n=> ((ZA n:ℝ):ℂ))
         b9 β -
        κ *aO
         (ZC T) (fun _=>1) b9 β‖ ≤
       e6 c C N b9 β:=by
  intro T hT
  have agK:=GoldbachChain.MinorArc.acr
    (fun n=> ((ZA n:ℝ):ℂ))
    κ bD residue T ((b9:ℝ)*β) error
    (fun t ht=>
       Qr N hN bD f9 RY residue jM qH
        t (ht.trans hT))
  have iJ :
       aO
         ((ZC T).filter
           fun n=>n % bD =residue)
         (fun n=> ((ZA n:ℝ):ℂ))
         b9 β=
        ∑ n ∈(ZC T).filter
          (fun n=>n % bD =residue),
         ((ZA n:ℝ):ℂ)*
           GoldbachChain.e ((n:ℝ)*((b9:ℝ)*β)):=by
   unfold aO
   apply ZG rfl
   intro n hn
   congr 2
   ring
  have Q6 :
       aO (ZC T) (fun _=>1)
         b9 β=
        ∑ n∈ZC T,
         GoldbachChain.e ((n:ℝ)*((b9:ℝ)*β)):=by
   unfold aO
   simp g7 [one_mul]
   apply ZG rfl
   intro n hn
   congr 1
   ring
  rw[iJ,Q6]
  calc
   ‖(∑ n ∈(ZC T).filter
         (fun n=>n % bD =residue),
        ((ZA n:ℝ):ℂ)*
          GoldbachChain.e ((n:ℝ)*((b9:ℝ)*β))) -
        κ *∑ n∈ZC T,
          GoldbachChain.e ((n:ℝ)*((b9:ℝ)*β))‖ ≤
        error*(1+2*ZW*T* |(b9:ℝ)*β|):=
       agK
   _ ≤error*(1+2*ZW*N* |(b9:ℝ)*β|):=by
       gcongr
   _=e6 c C N b9 β:=rfl
 have AN:= OL
  (ZJ lower upper)
  (fun n=> ((ZA n:ℝ):ℂ))
  b9 aP bD residue f9 β
 rw[AN]
 change
  ‖Rd * aO
        ((ZJ lower upper).filter
           fun n=>n % bD =residue)
        (fun n=> ((ZA n:ℝ):ℂ))
        b9 β -
       Rd *(κ*aO
        (ZJ lower upper) (fun _=>1) b9 β)‖ ≤
   2*e6 c C N b9 β
 rw [Mb
  lower upper j5 bD residue,
  Pd lower upper j5]
 have ae2:=agt upper jR
 have ae3:=agt lower (j5.trans jR)
 calc
  ‖Rd *
        (aO
           ((ZC upper).filter
             fun n=>n % bD =residue)
           (fun n=> ((ZA n:ℝ):ℂ))
           b9 β -
        aO
           ((ZC lower).filter
             fun n=>n % bD =residue)
           (fun n=> ((ZA n:ℝ):ℂ))
           b9 β) -
       Rd *
        (κ * (aO (ZC upper)
            (fun _=>1) b9 β -
           aO (ZC lower)
            (fun _=>1) b9 β))‖ =
       ‖Rd *
        ((aO
            ((ZC upper).filter
              fun n=>n % bD =residue)
            (fun n=> ((ZA n:ℝ):ℂ))
            b9 β -
           κ *aO (ZC upper)
            (fun _=>1) b9 β) -
        (aO
            ((ZC lower).filter
              fun n=>n % bD =residue)
            (fun n=> ((ZA n:ℝ):ℂ))
            b9 β -
           κ *aO (ZC lower)
            (fun _=>1) b9 β))‖ :=by
   congr 1
   ring
  _ = ‖(aO
            ((ZC upper).filter
              fun n=>n % bD =residue)
            (fun n=> ((ZA n:ℝ):ℂ))
            b9 β -
           κ *aO (ZC upper)
            (fun _=>1) b9 β) -
        (aO
            ((ZC lower).filter
              fun n=>n % bD =residue)
            (fun n=> ((ZA n:ℝ):ℂ))
            b9 β -
           κ *aO (ZC lower)
            (fun _=>1) b9 β)‖ :=by
   rw[YN]
   change ‖GoldbachChain.e _‖ *_=_
   rw[GoldbachChain.Nv,one_mul]
  _ ≤ ‖aO
            ((ZC upper).filter
              fun n=>n % bD =residue)
            (fun n=> ((ZA n:ℝ):ℂ))
            b9 β -
           κ *aO (ZC upper)
            (fun _=>1) b9 β‖ +
        ‖aO
            ((ZC lower).filter
              fun n=>n % bD =residue)
            (fun n=> ((ZA n:ℝ):ℂ))
            b9 β -
           κ *aO (ZC lower)
            (fun _=>1) b9 β‖ :=
   norm_sub_le _ _
  _ ≤ e6 c C N b9 β+
        e6 c C N b9 β:=
   add_le_add ae2 ae3
  _=2*e6 c C N b9 β:=by ring
lemma CJ (hOMAStop1 :_root_.v8)
  (B:ℝ) (hB:1≤B):
  ∃ c C : ℝ, 0 < c ∧ 0<C∧∃ N₀:ℕ,
   ∀ N : ℕ, N₀ ≤ N →
    ∀ eO eD g5 gI i9 g9:ℕ,
       eO≤eD→eD ≤N→
       g5≤gI→ gI≤N→
       i9≤g9→ g9≤N→
       ∀ bD : ℕ, 0 <bD→
        (bD:ℝ)≤ZE N^B→
        ∀ dW d9 dY :ℕ,
         dW<bD→
         d9<bD→
         dY<bD→
         ZQ dW bD =1→
         ZQ d9 bD =1→
         ZQ dY bD =1→
         ∀ a d : ℕ,∀ aP:ℤ,∀ β:ℝ,
              let jf:=aO
               ((ZJ eO eD).filter
                 fun n=>n % bD =dW)
               (fun n=> ((ZA n:ℝ):ℂ))
               1 ((aP:ℝ)/bD +β)
              let left:=aO
               ((ZJ g5 gI).filter
                 fun n=>n % bD =d9)
               (fun n=> ((ZA n:ℝ):ℂ))
               (a:ℤ) ((aP:ℝ)/bD +β)
              let right:=aO
               ((ZJ i9 g9).filter
                 fun n=>n % bD =dY)
               (fun n=> ((ZA n:ℝ):ℂ))
               (-2*(d:ℤ)) ((aP:ℝ)/bD +β)
              let OM:=e7
               eO eD bD dW 1 aP β
              let Qa:=e7
               g5 gI bD d9
               (a:ℤ) aP β
              let OO:=e7
               i9 g9 bD dY
               (-2*(d:ℤ)) aP β
              let aa1:=
               2*e6 c C N 1 β
              let Rm:=
               2*e6 c C N (a:ℤ) β
              let M6:=
               2 *e6
                 c C N (-2*(d:ℤ)) β
              ‖jf * left *right -
                 OM*Qa*OO‖ ≤
               aa1 *(‖Qa‖ +Rm)*
                  (‖OO‖ +M6)+
                 ‖OM‖ *Rm*
                  (‖OO‖ +M6)+
                 ‖OM‖ * ‖Qa‖ *M6:=by
 obtain ⟨c,C,hc,hC,N₀,yW⟩:=
  (GA (hOMAStop1:=hOMAStop1)) B hB
 refine ⟨c,C,hc,hC,N₀,?_⟩
 intro N hN eO eD g5 gI i9 g9
  K8 rJ aa2 tA aaz rO
  bD f9 RY dW d9 dY
  Kt Mc Ny
  oM m6 lV a d aP β
 apply Qm
 · exact yW N hN eO eD K8 rJ
    bD f9 RY dW Kt oM
    1 aP β
 · exact yW N hN g5 gI aa2 tA
    bD f9 RY d9 Mc m6
    (a:ℤ) aP β
 · exact yW N hN i9 g9 aaz rO
    bD f9 RY dY Ny lV
    (-2*(d:ℤ)) aP β
lemma O4
  (arc:Set ℝ)
  (anU:MeasurableSet arc)
  (uj KD:ℝ→ℂ)
  (error :ℝ→ℝ)
  (mL:IntegrableOn uj arc volume)
  (yW:IntegrableOn KD arc volume)
  (KB:IntegrableOn error arc volume)
  (Md:∀ α∈arc, ‖uj α - KD α‖ ≤error α):
  ‖(∫ α in arc,uj α) - (∫ α in arc,KD α)‖ ≤
   ∫ α in arc,error α:=by
 rw[← W8 mL yW]
 calc
  ‖∫ α in arc,uj α - KD α‖ ≤
       ∫ α in arc, ‖uj α - KD α‖ :=
   Y8 _
  _ ≤ ∫ α in arc,error α:=
   Wf
       (mL.sub yW).norm KB anU Md
lemma JS
  (eO eD g5 gI i9 g9:ℕ)
  (a d:ℕ):
  (∫ β in (0:ℝ)..1,
    aO (ZJ eO eD)
      (fun _=>1) 1 β *
     aO (ZJ g5 gI)
      (fun _=>1) (a:ℤ) β *
     aO (ZJ i9 g9)
      (fun _=>1) (-2*(d:ℤ)) β)=
    ((dQ
      (ZJ g5 gI)
      (ZJ i9 g9)
      (ZJ eO eD)
      a (2*d)).card:ℂ):=by
 have lZ:(-2*(d:ℤ))=(-(2*d:ℕ):ℤ):=by
  push_cast
  ring
 rw[lZ]
 calc
  (∫ β in (0:ℝ)..1,
    aO (ZJ eO eD)
      (fun _=>1) 1 β *
     aO (ZJ g5 gI)
      (fun _=>1) (a:ℤ) β *
     aO (ZJ i9 g9)
      (fun _=>1) (-(2*d:ℕ):ℤ) β)=
    (∫ β in (0:ℝ)..1,
      aO (ZJ g5 gI)
          (fun _=>1) (a:ℤ) β *
       aO (ZJ i9 g9)
          (fun _=>1) (-(2*d:ℕ):ℤ) β *
       aO (ZJ eO eD)
          (fun _=>1) 1 β):=by
    apply intervalIntegral.integral_congr
    intro β hβ
    ring
  _ =_:= Oc
    (ZJ g5 gI)
    (ZJ i9 g9)
    (ZJ eO eD)
    a (2*d)
end Erdos689
end
section
namespace Erdos689
abbrev OP:=ℕ×ℕ×ℕ
end Erdos689
end
section
open Filter
open scoped Topology
namespace Erdos689
def e8 (S:Finset ℕ) (b:ℕ→ℕ) (m:ℕ):ℕ:=
 (S.filter fun s=>b s ≡ m [MOD s]).card
def Me (S:Finset ℕ) (b:ℕ→ℕ)
  (n:ℕ) (τ ell:ℝ) (e:OP):Prop:=
 let W:=∏ s∈S,s
 e.2.2.Prime∧e.2.1=e.1+e.2.2∧
 2*e.1≤n∧2*e.2.1≤n∧
 e8 S b (2*e.1)=0∧e8 S b (2*e.2.1)=0∧
 τ*n< (e.2.2:ℝ)∧(e.2.2:ℝ)≤(τ+ell)*n∧
 (∃ d q:ℕ,d∣W∧q.Prime∧e.1=d*q)∧
 (∃ d q:ℕ,d∣W∧q.Prime∧e.2.1=2*d*q)
def q6 (S:Finset ℕ) (b:ℕ→ℕ) (J r :ℕ):Prop:=
 ZD r (∏ s∈S,s)∧
  ∀ j∈ZM 1 J,2≤e8 S b (j*r)
def fD (S:Finset ℕ) (b:ℕ→ℕ) (J:ℕ):
  Finset ℕ:=by
 classical
 exact (ZC (∏ s∈S,s)).filter (q6 S b J)
def yZ (S:Finset ℕ) (b:ℕ→ℕ)
  (n J:ℕ) (τ ell:ℝ):Finset OP:=by
 classical
 exact ((ZM 1 n).product
  ((ZM 1 n).product (ZM 1 n))).filter fun e=>
    Me S b n τ ell e∧q6 S b J e.2.2
def DB : Prop :=
 ∃ c : ℝ, 0 < c∧
  ∀ (S : Finset ℕ) (b:ℕ→ℕ) (J:ℕ) (τ ell:ℝ),
   (∀ s∈S,s.Prime∧3<s∧J<s∧b s % s≠0)→
   0 < τ → 0<ell→τ+ell<1/10→
     ∀ᶠ n : ℕ in Xn,
      c * (((fD S b J).card:ℝ)/
           (((∏ s∈S,s).totient:ℕ):ℝ))*ell*(n:ℝ)^2/
             (ZE n)^3≤
           ((yZ S b n J τ ell).card:ℝ)
end Erdos689
end
section
namespace Erdos689
lemma r7 {S:Finset ℕ} {p:ℕ}
  (iJ:p.Prime) (aV:∀ s∈S,s.Prime)
  (pJ:p∣∏ s∈S,s):
  p∈S:=by
 obtain ⟨s,hs,hps⟩:=
  (iJ.prime.dvd_finsetProd_iff (fun s:ℕ=>s)).mp pJ
 have nD:=(Z5 iJ (aV s hs)).mp hps
 simpa[nD] using hs
end Erdos689
end
section
open Filter
open scoped Topology
namespace Erdos689
lemma N4
  {S:Finset ℕ} {d p:ℕ}
  (aV:∀ s∈S,s.Prime)
  (hd:d∣∏ s∈S,s)
  (hp:p.Prime) (gd:p∉S):
  ¬ p∣d:=by
 intro pJ
 exact gd
  (r7 hp aV (dvd_trans pJ hd))
lemma AQ
  {S:Finset ℕ} {a a' q q':ℕ}
  (aV:∀ s∈S,s.Prime)
  (ha':a'∣∏ s∈S,s)
  (hq:q.Prime) (Ky:q'.Prime)
  (gd:q∉S)
  (nD:a*q=a'*q'):
  a=a'∧q=q':=by
 have pJ:q∣a'*q':=by
  rw[← nD]
  exact WD q a
 rcases hq.dvd_mul.mp pJ with lT | iJ
 · exact False.elim
    ((N4 aV ha' hq gd)
      lT)
 · have abw:=(Z5 hq Ky).mp iJ
   subst q'
   exact ⟨Nat.mul_right_cancel hq.pos nD,rfl⟩
lemma IL
  {S:Finset ℕ} {d d' q q':ℕ}
  (aV:∀ s∈S,s.Prime)
  (hd':d'∣∏ s∈S,s)
  (hq:q.Prime) (Ky:q'.Prime)
  (gd:q∉S)
  (nD:2*d*q=2*d'*q'):
  d=d'∧q=q':=by
 have P8:2*(d*q)=2*(d'*q'):=by
  simpa[X7] using nD
 have jY:d*q=d'*q':=by omega
 exact AQ
  aV hd' hq Ky gd jY
def M7 (a d q r :ℕ):OP:=
 (a*q,2*d*r,2*d*r - a*q)
lemma JT
  {S:Finset ℕ} {a a' d d' q q' r r':ℕ}
  (aV:∀ s∈S,s.Prime)
  (ha':a'∣∏ s∈S,s)
  (hd':d'∣∏ s∈S,s)
  (hq:q.Prime) (Ky:q'.Prime)
  (hr :r.Prime) (hr':r'.Prime)
  (Os:q∉S) (abz:r∉S)
  (KE:M7 a d q r=M7 a' d' q' r'):
  a=a'∧d=d'∧q=q'∧r=r':=by
 have i7:a*q=a'*q':=by
  exact congrArg (fun e:OP=>e.1) KE
 have jS:2*d*r=2*d'*r':=by
  exact congrArg (fun e:OP=>e.2.1) KE
 obtain ⟨acs,abw⟩:=AQ
  aV ha' hq Ky Os i7
 obtain ⟨aiW,aiX⟩:=IL
  aV hd' hr hr' abz jS
 exact ⟨acs,aiW,abw,aiX⟩
abbrev jO:=(ℕ×ℕ)×(ℕ×ℕ)
def Ju (S:Finset ℕ) (v:jO):Prop:=
 v.1.1∣∏ s∈S,s∧
 v.1.2∣∏ s∈S,s∧
 v.2.1.Prime∧v.2.1∉S∧
 v.2.2.Prime∧v.2.2∉S
def gR (v:jO):OP:=
 M7 v.1.1 v.1.2 v.2.1 v.2.2
lemma RH
  {S:Finset ℕ} (Fj:Finset jO)
  (aV:∀ s∈S,s.Prime)
  (Ao:∀ v∈Fj,Ju S v):
  Uq gR (↑Fj:Set jO):=by
 intro v hv w hw KE
 obtain ⟨_,_,hvq,agW,hvr,agX⟩:=
  Ao v (YD.mp hv)
 obtain ⟨hwa,hwd,hwq,_,hwr,_⟩:=
  Ao w (YD.mp hw)
 obtain ⟨acs,aiW,abw,aiX⟩:=
  JT
   aV hwa hwd hvq hwq hvr hwr agW agX KE
 exact XQ (XQ acs aiW) (XQ abw aiX)
lemma Qn
  {S:Finset ℕ} (Fj:Finset jO)
  (aV:∀ s∈S,s.Prime)
  (Ao:∀ v∈Fj,Ju S v):
  (Fj.image gR).card=Fj.card:=by
 exact Finset.card_image_iff.mpr
  (RH Fj aV Ao)
lemma K9
  {S:Finset ℕ} {b:ℕ→ℕ} {n J:ℕ} {τ ell:ℝ}
  (Fj:Finset jO)
  (aV:∀ s∈S,s.Prime)
  (Ao:∀ v∈Fj,Ju S v)
  (ahY:∀ v∈Fj,
    gR v∈yZ S b n J τ ell):
  Fj.card≤(yZ S b n J τ ell).card:=by
 rw[← Qn Fj aV Ao]
 apply YV
 intro e he
 obtain ⟨v,hv,rfl⟩:=Ze.mp he
 exact ahY v hv
def jZ
  (S:Finset ℕ) (b:ℕ→ℕ) (n J:ℕ) (τ ell:ℝ):
  Finset jO:=by
 classical
 let W:=∏ s∈S,s
 exact ((W.divisors.product W.divisors).product
  ((ZM 1 n).product (ZM 1 n))).filter fun v=>
    v.2.1.Prime∧v.2.1∉S∧
    v.2.2.Prime∧v.2.2∉S∧
    Me S b n τ ell (gR v)∧
    q6 S b J (gR v).2.2
lemma wc
  {S:Finset ℕ} {b:ℕ→ℕ} {n J:ℕ} {τ ell:ℝ}
  {v:jO}
  (hv:v∈jZ S b n J τ ell):
  Ju S v:=by
 classical
 obtain ⟨oq,hq,Os,hr,abz,_⟩:=
  ZB.mp hv
 obtain ⟨w8,_⟩:=ZH.mp oq
 obtain ⟨ha,hd⟩:=ZH.mp w8
 exact ⟨(Zi.mp ha).1,
  (Zi.mp hd).1,hq,Os,hr,abz⟩
lemma qy
  {S:Finset ℕ} {b:ℕ→ℕ} {n J:ℕ} {τ ell:ℝ}
  {v:jO}
  (hv:v∈jZ S b n J τ ell):
  gR v∈yZ S b n J τ ell:=by
 classical
 obtain ⟨oq,hq,_,hr,_,KE,y3⟩:=
  ZB.mp hv
 obtain ⟨w8,_⟩:=ZH.mp oq
 obtain ⟨ha,hd⟩:=ZH.mp w8
 have hW:0< ∏ s∈S,s:=
  WO (Zi.mp ha).2
 have amy:0<v.1.1:=
  Za (Zi.mp ha).1 hW
 have amz:0<v.1.2:=
  Za (Zi.mp hd).1 hW
 have anV:0< (gR v).1:=by
  exact YW amy hq.pos
 have ani:0< (gR v).2.1:=by
  exact YW (YW (by norm_num) amz) hr.pos
 have anj:0< (gR v).2.2:=KE.1.pos
 have acT:=KE.2.2.1
 have al6:=KE.2.2.2.1
 have ank:=KE.2.1
 apply ZB.mpr
 refine ⟨ZH.mpr ⟨ZK.mpr ?_,
  ZH.mpr ⟨ZK.mpr ?_,
   ZK.mpr ?_⟩⟩,KE,y3⟩
 · omega
 · omega
 · omega
lemma ED
  {S:Finset ℕ} {b:ℕ→ℕ} {n J:ℕ} {τ ell:ℝ}
  (aV:∀ s∈S,s.Prime):
  (jZ S b n J τ ell).card≤
    (yZ S b n J τ ell).card:=by
 apply K9
  (jZ S b n J τ ell) aV
 · intro v hv
   exact wc hv
 · intro v hv
   exact qy hv
def B5 : Prop :=
 ∃ c : ℝ, 0 < c∧
  ∀ (S : Finset ℕ) (b:ℕ→ℕ) (J:ℕ) (τ ell:ℝ),
   (∀ s∈S,s.Prime∧3<s∧J<s∧b s % s≠0)→
   0 < τ → 0<ell→τ+ell<1/10→
     ∀ᶠ n : ℕ in Xn,
      c * (((fD S b J).card:ℝ)/
           (((∏ s∈S,s).totient:ℕ):ℝ))*ell*(n:ℝ)^2/
             (ZE n)^3≤
           ((jZ S b n J τ ell).card:ℝ)
lemma y4
  (abA:B5):
  DB:=by
 obtain ⟨c,hc,abA⟩:=abA
 refine ⟨c,hc,?_⟩
 intro S b J τ ell aV lC j6 jL
 filter_upwards [abA S b J τ ell aV lC j6 jL] with n hn
 refine hn.trans ?_
 exact_mod_cast ED
  (S:=S) (b:=b) (n:=n) (J:=J) (τ:=τ) (ell:=ell)
  (fun s hs=> (aV s hs).1)
end Erdos689
end
section
open Filter
open scoped Topology
namespace Erdos689
lemma Mh
  {ι:Type*} (F:Finset ι) (u v w:ι→ℝ) (L:ℝ)
  (hL:0≤L)
  (aiY:∀ x∈F,
    (0≤u x∧u x≤L)∧
    (0≤v x∧v x≤L)∧
    (0≤w x∧w x≤L)):
  (∑ x∈F,u x*v x*w x)≤(F.card:ℝ)*L^3:=by
 calc
  (∑ x ∈F,u x*v x*w x)≤∑ _x∈F,L^3:=by
    apply ZP
    intro x hx
    obtain ⟨⟨hu0,hu⟩,⟨hv0,hv⟩,⟨hw0,hw⟩⟩:=aiY x hx
    calc
     u x*v x*w x≤L*L*L:=by gcongr
     _=L^3:=by ring
  _=(F.card:ℝ)*L^3:=by simp
end Erdos689
end
section
open Filter
open scoped Topology
namespace Erdos689
lemma OQ {S:Finset ℕ}
  {b:ℕ→ℕ} {J p:ℕ}
  (iJ:p.Prime) (y3:q6 S b J p):
  p∉S:=by
 intro hp
 have pJ:p∣∏ s∈S,s:=
  Z6 (fun s:ℕ=>s) hp
 exact (iJ.coprime_iff_not_dvd.mp y3.1) pJ
end Erdos689
end
section
open Filter
open scoped Topology
namespace Erdos689
lemma GW
  {S:Finset ℕ} {b:ℕ→ℕ} {m m':ℕ}
  (pL:m % (∏ s∈S,s)=m' % (∏ s∈S,s)):
  e8 S b m=e8 S b m':=by
 unfold e8
 congr 1
 ext s
 simp g7 [ZB]
 constructor
 · rintro ⟨hs,S8⟩
   refine ⟨hs,?_⟩
   have pJ:s∣∏ t∈S,t:=
    Z6 (fun t:ℕ=>t) hs
   have jM:m % s=m' % s:=by
    calc
     m % s=(m % (∏ t∈S,t)) % s:=
      (YI m pJ).symm
     _=(m' % (∏ t∈S,t)) % s:=by rw[pL]
     _=m' % s:=YI m' pJ
   change b s % s=m % s at S8
   change b s % s=m' % s
   exact S8.trans jM
 · rintro ⟨hs,S8⟩
   refine ⟨hs,?_⟩
   have pJ:s∣∏ t∈S,t:=
    Z6 (fun t:ℕ=>t) hs
   have jM:m % s=m' % s:=by
    calc
     m % s=(m % (∏ t∈S,t)) % s:=
      (YI m pJ).symm
     _=(m' % (∏ t∈S,t)) % s:=by rw[pL]
     _=m' % s:=YI m' pJ
   change b s % s=m' % s at S8
   change b s % s=m % s
   exact S8.trans jM.symm
lemma E5
  {S:Finset ℕ} {b:ℕ→ℕ} {J r r':ℕ}
  (pL:r % (∏ s∈S,s)=r' % (∏ s∈S,s)):
  q6 S b J r↔q6 S b J r':=by
 let W:=∏ s∈S,s
 have cP:ZD r W↔ZD r' W:=by
  change ZQ r W=1↔ZQ r' W=1
  have kB:ZQ r W=ZQ (r % W) W:=by
   rw[WG r W,Nat.gcd_rec]
  have kD:ZQ r' W=ZQ (r' % W) W:=by
   rw[WG r' W,Nat.gcd_rec]
  rw[kB,kD]
  change ZQ (r % (∏ s∈S,s)) W=1↔
   ZQ (r' % (∏ s∈S,s)) W=1
  rw[pL]
 constructor
 · rintro ⟨qH,agY⟩
   refine ⟨cP.mp qH,?_⟩
   intro j hj
   have jY : (j*r) % (∏ s∈S,s)=
     (j*r') % (∏ s∈S,s):=by
    calc
     (j * r) % (∏ s∈S,s)=
          (j % (∏ s∈S,s)*(r % (∏ s∈S,s))) %
            (∏ s∈S,s):=Yj j r _
     _ = (j % (∏ s∈S,s)*(r' % (∏ s∈S,s))) %
          (∏ s∈S,s):=by rw[pL]
     _=(j*r') % (∏ s∈S,s):=(Yj j r' _).symm
   rw[← GW jY]
   exact agY j hj
 · rintro ⟨qH,agY⟩
   refine ⟨cP.mpr qH,?_⟩
   intro j hj
   have jY : (j*r) % (∏ s∈S,s)=
     (j*r') % (∏ s∈S,s):=by
    calc
     (j * r) % (∏ s∈S,s)=
          (j % (∏ s∈S,s)*(r % (∏ s∈S,s))) %
            (∏ s∈S,s):=Yj j r _
     _ = (j % (∏ s∈S,s)*(r' % (∏ s∈S,s))) %
          (∏ s∈S,s):=by rw[pL]
     _=(j*r') % (∏ s∈S,s):=(Yj j r' _).symm
   rw[GW jY]
   exact agY j hj
lemma RI {S:Finset ℕ}
  {b:ℕ→ℕ} {J p:ℕ}
  (aV:∀ s∈S,0<s):
  p % (∏ s∈S,s)∈fD S b J↔
    q6 S b J p:=by
 classical
 have jY:0< ∏ s∈S,s:=
  ZL aV
 change p % (∏ s∈S,s)∈
  (ZC (∏ s∈S,s)).filter (q6 S b J)↔_
 rw[ZB,ZI]
 have ahZ:=E5
  (S:=S) (b:=b) (J:=J) (r :=p) (r':=p % (∏ s∈S,s))
  (by simp)
 constructor
 · exact fun h=>ahZ.mpr h.2
 · exact fun h=> ⟨Yh p jY,ahZ.mp h⟩
end Erdos689
end
section
namespace Erdos689
lemma Qt (n:ℕ):
  (∏ i∈ZC n,(1 - 1/((i+2:ℕ):ℝ)^2))=
    ((n+2:ℕ):ℝ)/(2*((n+1:ℕ):ℝ)):=by
 induction n with
 | zero=>norm_num
 | succ n ih=>
   rw[Finset.prod_range_succ,ih]
   push_cast
   have h₁:(0:ℝ)< (n:ℝ)+1:=by positivity
   have h₂:(0:ℝ)< (n:ℝ)+2:=by positivity
   have h₃:(0:ℝ)< (n:ℝ)+3:=by positivity
   field_simp
   ring
lemma Ot (n:ℕ):
  (1 /2:ℝ)≤
   ∏ i∈ZC n,(1 - 1/((i+2:ℕ):ℝ)^2):=by
 rw[Qt]
 have gX:(0:ℝ)<2*((n+1:ℕ):ℝ):=by positivity
 apply (Tn gX).mpr
 push_cast
 linarith
lemma wR {j:ℕ} (hj:2≤j):
  (0:ℝ)≤1 - 1/(j:ℝ)^2:=by
 have q5:(2:ℝ)≤j:=by exact_mod_cast hj
 have gX:(0:ℝ)< (j:ℝ)^2:=by positivity
 apply sub_nonneg.mpr
 apply (Y4 gX).mpr
 nlinarith
lemma E9 (T:Finset ℕ)
  (qJ:∀ j∈T,2≤j):
  (1/2:ℝ)≤∏ j∈T,(1 - 1/(j:ℝ)^2):=by
 let N:=T.sup id+1
 have q9:T⊆ZJ 2 N:=by
  intro j hj
  apply Zv.mpr
  refine ⟨qJ j hj,?_⟩
  have adK:j≤T.sup id:=Finset.le_sup (f:=id) hj
  dsimp[N]
  omega
 have M8:(1/2:ℝ)≤
   ∏ j∈ZJ 2 N,(1 - 1/(j:ℝ)^2):=by
  rw[Finset.prod_Ico_eq_prod_range]
  simpa[Vf] using Ot (N - 2)
 apply M8.trans
 apply Finset.prod_le_prod_of_subset_of_le_one q9
 · intro j hj
   exact wR (Zv.mp hj).1
 · intro j _ _
   exact sub_le_self _ (by positivity)
lemma qI {p:ℕ}
  (iJ:p.Prime) (qJ:3<p):
  p=2*(p/2)+1∧2≤p/2:=by
 have vF:=iJ.eq_two_or_odd.resolve_left (by omega)
 have GZ:=WB p 2
 omega
lemma y5 {p:ℕ}
  (iJ:p.Prime) (qJ:3<p):
  1 - 1/((p/2:ℕ):ℝ)^2≤
   1 - 3/((p:ℝ) - 1)^2:=by
 obtain ⟨B6,aoA⟩:=qI iJ qJ
 have q5:(p:ℝ) - 1=2*((p/2:ℕ):ℝ):=by
  have o7:(p:ℝ)=2*((p/2:ℕ):ℝ)+1:=by
   exact_mod_cast B6
  linarith
 rw[q5]
 have gX:(0:ℝ)< ((p/2:ℕ):ℝ):=by
  exact_mod_cast (by omega:0<p/2)
 field_simp
 nlinarith
lemma O5 (S:Finset ℕ)
  (aV:∀ s∈S,s.Prime∧3<s):
  (1 /2:ℝ)≤
   ∏ s∈S,(1 - 3/((s:ℝ) - 1)^2):=by
 classical
 let T:=S.image fun s=>s /2
 have aiZ:∀ j∈T,2≤j:=by
  intro j hj
  obtain ⟨s,hs,rfl⟩:=Ze.mp hj
  exact (qI (aV s hs).1 (aV s hs).2).2
 have Qu:Uq (fun s:ℕ=>s /2) ↑S:=by
  intro p hp q hq nD
  change p/2=q/2 at nD
  have aoB:=(qI
   (aV p hp).1 (aV p hp).2).1
  have aoC:=(qI
   (aV q hq).1 (aV q hq).2).1
  omega
 have Pe:
   (∏ s∈S,(1 - 1/((s /2:ℕ):ℝ)^2))≤
     ∏ s∈S,(1 - 3/((s:ℝ) - 1)^2):=by
  apply U6
  · intro s hs
    exact wR
     (qI (aV s hs).1 (aV s hs).2).2
  · intro s hs
    exact y5
     (aV s hs).1 (aV s hs).2
 calc
  (1 /2:ℝ)≤∏ j∈T,(1 - 1/(j:ℝ)^2):=
   E9 T aiZ
  _ =∏ s∈S,(1 - 1/((s /2:ℕ):ℝ)^2):=
   VG Qu
  _≤∏ s∈S,(1 - 3/((s:ℝ) - 1)^2):=Pe
def jG (s:ℕ) (l_:Bool):ℝ:=
 if l_ then
  1 - 2/((s:ℝ) - 1)^2
 else
  1 - 3/((s:ℝ) - 1)^2
lemma IQ (s:ℕ) (l_:Bool):
  1 - 3/((s:ℝ) - 1)^2≤
   jG s l_:=by
 cases l_ with
 | false=>simp[jG]
 | true=>
   change 1 - 3/((s:ℝ) - 1)^2≤
    1 - 2/((s:ℝ) - 1)^2
   have sK:(0:ℝ)≤1/((s:ℝ) - 1)^2:=by positivity
   calc
    1 - 3/((s:ℝ) - 1)^2=
     1 - 3*(1/((s:ℝ) - 1)^2):=by ring
    _≤1 - 2*(1/((s:ℝ) - 1)^2):=by nlinarith
    _=1 - 2/((s:ℝ) - 1)^2:=by ring
lemma Mj (S:Finset ℕ)
  (aV:∀ s∈S,s.Prime∧3<s)
  (l_:ℕ→Bool):
  (1 /2:ℝ)≤
   ∏ s∈S,jG s (l_ s):=by
 apply (O5 S aV).trans
 apply U6
 · intro s hs
   have Pe:=y5
    (aV s hs).1 (aV s hs).2
   exact (wR
    (qI (aV s hs).1 (aV s hs).2).2).trans
    Pe
 · intro s _
   exact IQ s (l_ s)
lemma Ou {ι:Type*}
  (R:Finset ι) (S:Finset ℕ)
  (aV:∀ s∈S,s.Prime∧3<s)
  (l_:ι→ℕ→Bool):
  (R.card:ℝ)/2≤
   ∑ r∈R,∏ s∈S,jG s (l_ r s):=by
 calc
  (R.card:ℝ)/2=∑ _r∈R,(1/2:ℝ):=by
   simp[div_eq_mul_inv]
  _ ≤∑ r∈R,∏ s∈S,jG s (l_ r s):=by
   apply ZP
   intro r _
   exact Mj S aV (l_ r)
lemma Oe {ι:Type*}
  (R:Finset ι) (S:Finset ℕ)
  (aV:∀ s∈S,s.Prime∧3<s)
  (l_:ι→ℕ→Bool):
  ((R.card:ℝ)/(∏ s∈S,((s:ℝ) - 1)))/2≤
    ∑ r∈R,∏ s∈S,
     jG s (l_ r s)/((s:ℝ) - 1):=by
 have bU:(0:ℝ)< ∏ s∈S,((s:ℝ) - 1):=by
  apply ZL
  intro s hs
  have qJ:(3:ℝ)<s:=by exact_mod_cast (aV s hs).2
  linarith
 have v7:= Ou R S aV l_
 calc
  ((R.card:ℝ)/(∏ s∈S,((s:ℝ) - 1)))/2=
    ((R.card:ℝ)/2)/(∏ s∈S,((s:ℝ) - 1)):=by ring
  _ ≤ (∑ r∈R,∏ s∈S,jG s (l_ r s))/
     (∏ s∈S,((s:ℝ) - 1)):=
    (div_le_div_iff_of_pos_right bU).mpr v7
  _ = ∑ r∈R,∏ s∈S,
     jG s (l_ r s)/((s:ℝ) - 1):=by
    simp_rw[UG]
    rw[Yt]
lemma QX (S:Finset ℕ)
  (aV:∀ s∈S,s.Prime):
  (∏ s∈S,s).totient=∏ s∈S,(s - 1):=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp
 | @insert p T adL ih=>
   have hp:p.Prime:=aV p (by simp)
   have aeR:∀ s∈T,s.Prime:=by
    intro s hs
    exact aV s (by simp[hs])
   have aj0:¬ p∣∏ s∈T,s:=by
    intro pJ
    obtain ⟨s,hs,Om⟩:=
     (hp.prime.dvd_finsetProd_iff (fun s:ℕ=>s)).mp pJ
    have nD:=(Z5 hp (aeR s hs)).mp Om
    exact adL (by simpa[nD] using hs)
   have cP:p.Coprime (∏ s∈T,s):=
    hp.coprime_iff_not_dvd.mpr aj0
   rw [TI adL,WA cP,
    Xq hp,TI adL,ih aeR]
lemma wA (S:Finset ℕ)
  (aV:∀ s∈S,s.Prime):
  (((∏ s∈S,s).totient:ℕ):ℝ)=
    ∏ s∈S,((s:ℝ) - 1):=by
 rw[QX S aV]
 push_cast
 apply YM rfl
 intro s hs
 simpa using Y0 (R:=ℝ) (aV s hs).one_le
lemma Oi {ι:Type*}
  (R:Finset ι) (S:Finset ℕ)
  (aV:∀ s∈S,s.Prime∧3<s)
  (l_:ι→ℕ→Bool):
  ((R.card:ℝ)/
    (((∏ s∈S,s).totient:ℕ):ℝ))/2≤
    ∑ r∈R,∏ s∈S,
      jG s (l_ r s)/((s:ℝ) - 1):=by
 rw[wA S (fun s hs=> (aV s hs).1)]
 exact Oe R S aV l_
end Erdos689
end
section
open Filter
open scoped Topology
namespace Erdos689
def g3
  (v:jO):ℝ:=
 ArithmeticFunction.vonMangoldt v.2.1*
  ZA v.2.2*
   ZA (gR v).2.2
def mO
  (S:Finset ℕ) (b:ℕ→ℕ) (n J:ℕ) (τ ell:ℝ):ℝ:=
 ∑ v∈jZ S b n J τ ell,
  g3 v
lemma sL
  {S:Finset ℕ} {b:ℕ→ℕ} {n J:ℕ} {τ ell:ℝ}
  {v:jO}
  (hv:v∈jZ S b n J τ ell):
  v.2.1.Prime∧v.2.1≤n∧
    v.2.2.Prime∧v.2.2≤n∧
    (gR v).2.2.Prime∧
      (gR v).2.2≤n:=by
 classical
 have Ao:=wc hv
 obtain ⟨_,_,hq,_,hr,_⟩:=Ao
 have oq:=(ZB.mp hv).1
 have Qv:=(ZH.mp oq).2
 obtain ⟨aj1,aj2⟩:=ZH.mp Qv
 have hqn:v.2.1≤n:=(ZK.mp aj1).2
 have hrn:v.2.2≤n:=(ZK.mp aj2).2
 have KE:=qy hv
 obtain ⟨ab9,acw⟩:=ZB.mp KE
 obtain ⟨_,o8⟩:=ZH.mp ab9
 obtain ⟨_,afV⟩:=ZH.mp o8
 have aj3:(gR v).2.2≤n:=
  (ZK.mp afV).2
 exact ⟨hq,hqn,hr,hrn,acw.1.1,aj3⟩
lemma Jw
  {S:Finset ℕ} {b:ℕ→ℕ} {n J:ℕ} {τ ell:ℝ}
  {v:jO}
  (hv:v∈jZ S b n J τ ell):
  g3 v =
    ZE (v.2.1:ℝ)*ZE (v.2.2:ℝ)*
     ZE ((gR v).2.2:ℝ):=by
 obtain ⟨hq,_,hr,_,hp,_⟩:=sL hv
 unfold g3
 rw [Y7 hq,
  Y7 hr,
  Y7 hp]
lemma M9
  {S:Finset ℕ} {b:ℕ→ℕ} {n J:ℕ} {τ ell:ℝ}
  {v:jO}
  (hv:v∈jZ S b n J τ ell):
  (0 ≤ZE (v.2.1:ℝ)∧
    ZE (v.2.1:ℝ)≤ZE (n:ℝ))∧
  (0 ≤ZE (v.2.2:ℝ)∧
    ZE (v.2.2:ℝ)≤ZE (n:ℝ))∧
  (0 ≤ZE ((gR v).2.2:ℝ)∧
    ZE ((gR v).2.2:ℝ)≤ZE (n:ℝ)):=by
 obtain ⟨hq,hqn,hr,hrn,hp,hpn⟩:=
  sL hv
 constructor
 · constructor
   · exact XP (by exact_mod_cast hq.one_le)
   · exact YP (by exact_mod_cast hq.pos)
      (by exact_mod_cast hqn)
 constructor
 · constructor
   · exact XP (by exact_mod_cast hr.one_le)
   · exact YP (by exact_mod_cast hr.pos)
      (by exact_mod_cast hrn)
 constructor
 · exact XP (by exact_mod_cast hp.one_le)
 · exact YP (by exact_mod_cast hp.pos)
    (by exact_mod_cast hpn)
lemma Dd
  (S:Finset ℕ) (b:ℕ→ℕ) (n J:ℕ) (τ ell:ℝ)
  (hn:2≤n):
  mO S b n J τ ell≤
   ((jZ S b n J τ ell).card:ℝ)*
     (ZE (n:ℝ))^3:=by
 let F:=jZ S b n J τ ell
 have JX:0≤ZE (n:ℝ):=
  XP (by exact_mod_cast (by omega:1≤n))
 have oX:=Mh F
  (fun v:jO=>ZE (v.2.1:ℝ))
  (fun v:jO=>ZE (v.2.2:ℝ))
  (fun v:jO=>
   ZE ((gR v).2.2:ℝ))
  (ZE (n:ℝ)) JX
  (fun v hv=>M9 hv)
 unfold mO
 change (∑ v∈F,g3 v)≤_
 calc
  (∑ v ∈ F,g3 v)=
     ∑ v ∈F,
      ZE (v.2.1:ℝ)*ZE (v.2.2:ℝ)*
       ZE ((gR v).2.2:ℝ):=by
    apply ZG rfl
    intro v hv
    exact Jw hv
  _≤_:= oX
def pN : Prop:=
 ∃ c : ℝ, 0 <c∧
  ∀ (S : Finset ℕ) (b:ℕ→ℕ) (J:ℕ) (τ ell:ℝ),
   (∀ s∈S,s.Prime∧3<s∧J<s∧b s % s≠0)→
   0 < τ →0<ell→τ+ell<1/10→
     ∀ᶠ n :ℕ in atTop,
      c *(((fD S b J).card:ℝ)/
           (((∏ s∈S,s).totient:ℕ):ℝ))*ell*(n:ℝ)^2≤
           mO S b n J τ ell
lemma Gd
  (Ro:pN):
  B5:=by
 obtain ⟨c,hc,Ro⟩:=Ro
 refine ⟨c,hc,?_⟩
 intro S b J τ ell aV lC j6 jL
 filter_upwards [Ro S b J τ ell aV lC j6 jL,
  eventually_ge_atTop 2] with n hn qJ
 have JX:0<ZE (n:ℝ):=
  Wg (by exact_mod_cast (by omega:1<n))
 apply (Y4 (pow_pos JX 3)).2
 exact hn.trans
  (Dd
    S b n J τ ell qJ)
lemma xT
  (Ro:pN):
  DB:=
 y4
  (Gd Ro)
end Erdos689
end
section
open Filter
open scoped Topology
namespace Erdos689
def jT
  (S:Finset ℕ) (b:ℕ→ℕ) (n J:ℕ) (τ ell:ℝ)
  (r :ℕ):ℝ:=
 ∑ v∈jZ S b n J τ ell,
  if (gR v).2.2 % (∏ s∈S,s)=r
  then g3 v
  else 0
lemma LJ
  (S:Finset ℕ) (b:ℕ→ℕ) (n J:ℕ) (τ ell:ℝ)
  (aV:∀ s∈S,s.Prime):
  (∑ r ∈fD S b J,
    jT S b n J τ ell r)=
     mO S b n J τ ell:=by
 classical
 unfold jT mO
 rw[YB]
 apply ZG rfl
 intro v hv
 have KE:=qy hv
 have y3:=(ZB.mp KE).2.2
 have nY:
   (gR v).2.2 % (∏ s∈S,s)∈
       fD S b J:=
  (RI
    (fun s hs=> (aV s hs).pos)).mpr y3
 rw[Finset.sum_ite_eq]
 simp[nY]
def pW
  (b:ℕ→ℕ) (r s:ℕ):Bool:=
 decide ((2*r) % s=b s % s∨(2*r+b s) % s=0)
def d8
  (S:Finset ℕ) (b:ℕ→ℕ) (r :ℕ):ℝ:=
 ∏ s ∈S,
  jG s (pW b r s)/
   ((s:ℝ) - 1)
lemma Oj
  {s:ℕ} (hs:3<s) (l_:Bool):
  0<jG s l_:=by
 have qJ:(4:ℝ)≤ s:=by exact_mod_cast (by omega:4≤ s)
 have oq:0< (s:ℝ) - 1:=by linarith
 have bU:0< ((s:ℝ) - 1)^2:=by positivity
 have ae4:(3:ℝ)< ((s:ℝ) - 1)^2:=by nlinarith
 have ai0:(0:ℝ)<1 - 3/((s:ℝ) - 1)^2:=by
  exact sub_pos.mpr ((Ve bU).mpr ae4)
 exact ai0.trans_le (IQ s l_)
lemma wS
  (S:Finset ℕ) (b:ℕ→ℕ) (r :ℕ)
  (aV:∀ s∈S,3<s):
  0<d8 S b r :=by
 unfold d8
 apply ZL
 intro s hs
 have qJ:(3:ℝ)<s:=by exact_mod_cast aV s hs
 exact div_pos
  (Oj
    (aV s hs) (pW b r s))
  (by linarith)
lemma N5
  (S:Finset ℕ) (b:ℕ→ℕ) (J:ℕ)
  (aV:∀ s∈S,s.Prime∧3<s):
  (((fD S b J).card:ℝ)/
    (((∏ s∈S,s).totient:ℕ):ℝ))/2≤
      ∑ r∈fD S b J,
       d8 S b r :=by
 exact Oi
  (fD S b J) S aV
    (fun r s=>pW b r s)
def qC : Prop :=
 ∃ c : ℝ, 0 < c∧
  ∀ (S : Finset ℕ) (b:ℕ→ℕ) (J:ℕ) (τ ell:ℝ),
   (∀ s∈S,s.Prime∧3<s∧J<s∧b s % s≠0)→
   0 < τ → 0<ell→τ+ell<1/10→
     ∀ᶠ n : ℕ in Xn,
      ∀ r ∈fD S b J,
           c *d8 S b r*ell*(n:ℝ)^2≤
            jT S b n J τ ell r
lemma z4
  (sO:qC):
  pN:=by
 obtain ⟨c,hc,sO⟩:=sO
 refine ⟨c /2,by positivity,?_⟩
 intro S b J τ ell aV lC j6 jL
 have aaL:∀ s∈S,s.Prime:= fun s hs=> (aV s hs).1
 have qJ:∀ s∈S,s.Prime∧3<s:=
  fun s hs=> ⟨(aV s hs).1,(aV s hs).2.1⟩
 filter_upwards [sO S b J τ ell aV lC j6 jL] with n hn
 have Ov:=N5 S b J qJ
 have v7 :
   (∑ r ∈ fD S b J,
       c * d8 S b r*ell*(n:ℝ)^2)≤
        ∑ r∈fD S b J,
         jT S b n J τ ell r :=by
  apply ZP
  intro r hr
  exact hn r hr
 calc
  c / 2 *(((fD S b J).card:ℝ)/
       (((∏ s∈S,s).totient:ℕ):ℝ))*ell*(n:ℝ)^2=
   c * ((((fD S b J).card:ℝ)/
       (((∏ s∈S,s).totient:ℕ):ℝ))/2)*ell*
         (n:ℝ)^2:=by ring
  _ ≤ c *(∑ r∈fD S b J,
        d8 S b r)*ell*(n:ℝ)^2:=by
   gcongr
  _ = ∑ r∈fD S b J,
        c*d8 S b r*ell*(n:ℝ)^2:=by
   rw[Zk,Z1,Z1]
  _ ≤ ∑ r∈fD S b J,
        jT S b n J τ ell r :=v7
  _ =mO S b n J τ ell:=
   LJ S b n J τ ell aaL
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def IT (n:ℕ):Finset ℕ:=
 (ZS 0 n).filter fun m=>
   ¬ m.Prime∧ZA m≠0
lemma PO (n:ℕ):
  ((IT n).card:ℝ)≤
    (YZ n:ℝ)*(Yo 2 n+1):=by
 exact GoldbachChain.MinorArc.aay n
def tB
  (v:ℕ×(ℕ×ℕ)):ℝ:=
 ArithmeticFunction.vonMangoldt v.1*
  ZA v.2.1*
   ZA v.2.2
def d5 (n:ℕ):ℝ:=
 3 *(n:ℝ)*(YZ n:ℝ)*
  ((Yo 2 n:ℝ)+1)*(ZE (n:ℝ))^3
lemma Gh :
  Tendsto (fun n:ℕ=>d5 n/(n:ℝ)^2)
   atTop (nhds 0):=by
 have adM:(0:ℝ)<ZE 2:=Wg (by norm_num)
 have amA :
   Tendsto
    (fun n:ℕ=>
     ZE (n:ℝ)^4/(n:ℝ)^(1/2:ℝ))
    atTop (nhds 0):=by
  have q5:=
   (isLittleO_log_rpow_rpow_atTop 4
     (by norm_num:0< (1/2:ℝ))).tendsto_div_nhds_zero
  have anW:=q5.comp (YA (R:=ℝ))
  simpa[U7,Yv] using anW
 have jR :
   Tendsto
    (fun n:ℕ=>
     (6 /ZE 2)*
       (ZE (n:ℝ)^4/(n:ℝ)^(1/2:ℝ)))
    atTop (nhds 0):=by
  simpa using amA.const_mul (6/ZE 2)
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
  tendsto_const_nhds jR ?_ ?_
 · filter_upwards [eventually_ge_atTop 2] with n hn
   unfold d5
   positivity
 · filter_upwards [eventually_ge_atTop 2] with n hn
   have Qw:(0:ℝ)< (n:ℝ):=by
    exact_mod_cast (by omega:0<n)
   have amB:(1:ℝ)≤(n:ℝ):=by
    exact_mod_cast (by omega:1≤n)
   have JX:(0:ℝ)<ZE (n:ℝ):=
    Wg (by exact_mod_cast (by omega:1<n))
   have aaZ:ZE (2:ℝ)≤ZE (n:ℝ):=
    YP (by norm_num) (by exact_mod_cast hn)
   have adN:=TQ n 2
   simp g7 [Real.logb,Nat.cast_ofNat]at adN
   have aj4:(1:ℝ)≤ZE (n:ℝ)/ZE 2:=
    (Tn adM).mpr (by simpa using aaZ)
   have aj5:
     (Yo 2 n:ℝ)+1≤
      2*(ZE (n:ℝ)/ZE 2):=by
    linarith
   have amC:(YZ n:ℝ)≤(n:ℝ)^(1/2:ℝ):=by
    rw[← T8]
    exact UB
   have acy:0< (n:ℝ)^(1/2:ℝ):=by positivity
   have ae5:
     (n:ℝ)^(1/2:ℝ)*(n:ℝ)^(1/2:ℝ)=n:=by
    rw[← Real.rpow_add Qw]
    norm_num
   have Qy:
     (n :ℝ)^(1/2:ℝ)/(n:ℝ)=
      1/(n:ℝ)^(1/2:ℝ):=by
    apply (Wj Qw.ne' acy.ne').mpr
    simpa using ae5
   unfold d5
   calc
    (3 * (n:ℝ)*(YZ n:ℝ)*
       ((Yo 2 n:ℝ)+1)*(ZE (n:ℝ))^3)/
       (n:ℝ)^2≤
      (3 * (n:ℝ)*(n:ℝ)^(1/2:ℝ)*
        (2 *(ZE (n:ℝ)/ZE 2))*
          (ZE (n:ℝ))^3)/(n:ℝ)^2:=by
        gcongr
    _ = (6/ZE 2)*(ZE (n:ℝ))^4*
      ((n:ℝ)^(1/2:ℝ)/(n:ℝ)):=by
      field_simp; ring
    _ = (6/ZE 2)*
      (ZE (n:ℝ)^4/(n:ℝ)^(1/2:ℝ)):=by
      rw[Qy]
      ring
def AR
  (bD dW d9 dY a d:ℕ)
  (eO eD g5 gI i9 g9:ℕ)
  (aP:ℤ) (β:ℝ):ℂ:=
 aO
   ((ZJ eO eD).filter
     fun n=>n % bD =dW)
   (fun n=> ((ZA n:ℝ):ℂ))
   1 ((aP:ℝ)/bD +β)*
  aO
   ((ZJ g5 gI).filter
     fun n=>n % bD =d9)
   (fun n=> ((ZA n:ℝ):ℂ))
   (a:ℤ) ((aP:ℝ)/bD +β)*
  aO
   ((ZJ i9 g9).filter
     fun n=>n % bD =dY)
   (fun n=> ((ZA n:ℝ):ℂ))
   (-2*(d:ℤ)) ((aP:ℝ)/bD +β)
def i8
  (c C:ℝ) (N bD dW d9 dY a d:ℕ)
  (eO eD g5 gI i9 g9:ℕ)
  (aP:ℤ) (β:ℝ):ℝ:=
 let OM:=e7
  eO eD bD dW 1 aP β
 let Qa:=e7
  g5 gI bD d9 (a:ℤ) aP β
 let OO:=e7
  i9 g9 bD dY
   (-2*(d:ℤ)) aP β
 let aa1:=2*e6 c C N 1 β
 let Rm:=2*e6 c C N (a:ℤ) β
 let M6:=
  2*e6 c C N (-2*(d:ℤ)) β
 aa1 *(‖Qa‖ +Rm)*
   (‖OO‖ +M6)+
  ‖OM‖ *Rm*(‖OO‖ +M6)+
  ‖OM‖ * ‖Qa‖ *M6
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
lemma rT
  (lower upper bD residue:ℕ)
  (b9 aP:ℤ) (β:ℝ)
  (f9:0<bD):
  ‖e7
   lower upper bD residue b9 aP β‖ ≤
   ((ZJ lower upper).card:ℝ):=by
 have Q7:0<bD.totient:=Y9.mpr f9
 have vG: ‖(1/(bD.totient:ℂ))‖ ≤(1:ℝ):=by
  rw[norm_div,norm_one,UU]
  exact (UQ (by exact_mod_cast Q7)).mpr (by
   exact_mod_cast Q7)
 unfold e7
 rw[YN,GoldbachChain.Nv,one_mul,YN]
 calc
  ‖(1 / (bD.totient:ℂ))‖ *
    ‖aO (ZJ lower upper)
     (fun _=>1) b9 β‖ ≤
   1 * ‖aO (ZJ lower upper)
    (fun _=>1) b9 β‖ :=by gcongr
  _= ‖aO (ZJ lower upper)
   (fun _=>1) b9 β‖ := one_mul _
  _ ≤∑ n∈ZJ lower upper,
   ‖(1:ℂ)*GoldbachChain.e ((b9:ℝ)*n*β)‖ :=
   norm_sum_le _ _
  _ =((ZJ lower upper).card:ℝ):=by
   simp[GoldbachChain.Nv]
lemma N6
  (c C:ℝ) (hC:0≤C)
  (n bD dW d9 dY a d:ℕ)
  (f9:0<bD)
  (eO eD g5 gI i9 g9:ℕ)
  (rJ:eD ≤n)
  (tA:gI≤n)
  (rO:g9≤n)
  (aP:ℤ) (β E:ℝ)
  (hE:0≤E)
  (nS:2*e6 c C n 1 β≤E)
  (i7:2*e6 c C n (a:ℤ) β≤E)
  (jS:
    2*e6 c C n (-2*(d:ℤ)) β≤E):
  i8
     c C n bD dW d9 dY a d
     eO eD g5 gI
     i9 g9 aP β≤
    3*E*((n:ℝ)+E)^2:=by
 have al7:
   ‖e7
    eO eD bD dW 1 aP β‖ ≤
    (n:ℝ):=by
  calc
   _ ≤ ((ZJ eO eD).card:ℝ):=
    rT
     eO eD bD dW 1 aP β f9
   _ ≤ (n:ℝ):=by
    exact_mod_cast (show (ZJ eO eD).card≤n by
     simpa using (UF eD eO).trans rJ)
 have amD:
   ‖e7
    g5 gI bD d9 (a:ℤ) aP β‖ ≤
    (n:ℝ):=by
  calc
   _ ≤ ((ZJ g5 gI).card:ℝ):=
    rT
     g5 gI bD d9 (a:ℤ) aP β f9
   _ ≤ (n:ℝ):=by
    exact_mod_cast (show (ZJ g5 gI).card≤n by
     simpa using (UF gI g5).trans tA)
 have al8 :
   ‖e7
    i9 g9 bD dY
     (-2*(d:ℤ)) aP β‖ ≤(n:ℝ):=by
  calc
   _ ≤ ((ZJ i9 g9).card:ℝ):=
    rT
     i9 g9 bD dY
     (-2*(d:ℤ)) aP β f9
   _ ≤ (n:ℝ):=by
    exact_mod_cast (show (ZJ i9 g9).card≤n by
     simpa using (UF g9 i9).trans rO)
 have adO (b9:ℤ):
   0≤2*e6 c C n b9 β:=by
  unfold e6
  positivity
 have alo:=adO 1
 have al9:=adO (a:ℤ)
 have alp:=adO (-2*(d:ℤ))
 have hnE:(n:ℝ)≤(n:ℝ)+E:=by linarith
 dsimp[i8]
 calc
  _ ≤ E*((n:ℝ)+E)*((n:ℝ)+E)+
    (n:ℝ)*E*((n:ℝ)+E)+
    (n:ℝ)*(n:ℝ)*E:=by
   gcongr
  _ ≤ E * ((n:ℝ)+E)*((n:ℝ)+E)+
    E*((n:ℝ)+E)*((n:ℝ)+E)+
    E*((n:ℝ)+E)*((n:ℝ)+E):=by
   have ab0:
     (n :ℝ)*E*((n:ℝ)+E)≤
      E*((n:ℝ)+E)*((n:ℝ)+E):=by
    calc
     (n :ℝ)*E*((n:ℝ)+E)=
      E*(n:ℝ)*((n:ℝ)+E):=by ring
     _≤E*((n:ℝ)+E)*((n:ℝ)+E):=by gcongr
   have ajP:
     (n :ℝ)*(n:ℝ)*E≤
      E*((n:ℝ)+E)*((n:ℝ)+E):=by
    calc
     (n:ℝ)*(n:ℝ)*E=E*(n:ℝ)*(n:ℝ):=by ring
     _≤E*((n:ℝ)+E)*((n:ℝ)+E):=by gcongr
   linarith
  _=3*E*((n:ℝ)+E)^2:=by ring
end Erdos689
end
section
open Finset MeasureTheory
namespace Erdos689
def sP (x b:ℕ):ℕ:=
 (b - x % b) % b
lemma QY
  (x b:ℕ) (hb:0<b):
  sP x b<b:=by
 exact Yh _ hb
lemma Qz
  (x b:ℕ) (hb:0<b):
  b∣x+sP x b:=by
 have anX:x % b<b:=Yh x hb
 by_cases i6:x % b=0
 · rw[XJ,XK]
   simp[sP,i6]
 · have adH:0<x % b:=WO i6
   have aaW:b - x % b<b:=Nat.sub_lt hb adH
   have v7:x % b+(b - x % b)=b:=by omega
   rw[XJ,XK]
   simp[sP,Zo aaW,v7]
lemma MU
  (a b g5 gI eO eD
    Aw Az:ℕ)
  (hb:0<b)
  (nS:eO≤eD)
  (dM : ∀ q∈ZJ g5 gI,
    ∀ p ∈ZJ eO eD,
     b ∣a*q+p→
      (a*q+p)/b∈ZJ Aw Az):
  (gI - g5)*((eD - eO)/b)≤
    (dQ
      (ZJ g5 gI)
      (ZJ Aw Az)
      (ZJ eO eD) a b).card:=by
 classical
 let L:ℕ:=eD - eO
 let ae6:ℕ→ℕ:= fun q=>
  sP (a*q+eO) b
 let jf:ℕ→ℕ→ℕ:= fun q k=>eO+ae6 q+b*k
 let center :ℕ→ℕ→ℕ:= fun q k=> (a*q+jf q k)/b
 let acU:ℕ×ℕ→ℕ×(ℕ×ℕ):= fun v=>
  (v.1,(center v.1 v.2,jf v.1 v.2))
 let ah0:Finset (ℕ×ℕ):=
  (ZJ g5 gI).product (ZC (L/b))
 have Qu:Ur acU:=by
  rintro ⟨q,k⟩ ⟨q',k'⟩ nD
  have kB:q=q':=by
   simpa[acU] using
    congrArg (fun z:ℕ×(ℕ×ℕ)=>z.1) nD
  subst q'
  have ajP:jf q k=jf q k':=by
   simpa[acU] using
    congrArg (fun z:ℕ×(ℕ×ℕ)=>z.2.2) nD
  have ah1:b*k=b*k':=by
   dsimp[jf]at ajP
   omega
  have kD:k=k':=Nat.mul_left_cancel hb ah1
  exact XQ rfl kD
 have q9:ah0.image acU⊆
   dQ
    (ZJ g5 gI)
    (ZJ Aw Az)
    (ZJ eO eD) a b:=by
  intro z hz
  obtain ⟨v,hv,rfl⟩:=Ze.mp hz
  have agu:=ZH.mp hv
  have i7:v.1∈ZJ g5 gI:=agu.1
  have hk:v.2<L/b:=ZI.mp agu.2
  have aoo:ae6 v.1<b:=
   QY (a*v.1+eO) b hb
  have RV:(v.2+1)*b≤L:=
   (Zt hb).mp (Nat.succ_le_of_lt hk)
  have ace:jf v.1 v.2∈
    ZJ eO eD:=by
   rw[Zv]
   constructor
   · dsimp[jf]
     omega
   · dsimp[jf,L]at RV⊢
     have aaM:eO+(eD - eO)=eD:=by
      omega
     nlinarith
  have oq:b∣a*v.1+eO+ae6 v.1:=
   Qz (a*v.1+eO) b hb
  have RZ:b∣a*v.1+jf v.1 v.2:=by
   simpa[jf,Nat.add_assoc] using
    dvd_add oq (dvd_mul_right b v.2)
  have S9:center v.1 v.2∈
    ZJ Aw Az:=
   dM v.1 i7 (jf v.1 v.2) ace RZ
  have BX:a*v.1+jf v.1 v.2=
    b*center v.1 v.2:=by
   dsimp[center]
   exact (Zb RZ).symm
  change (v.1,(center v.1 v.2,jf v.1 v.2))∈
   dQ
    (ZJ g5 gI)
    (ZJ Aw Az)
    (ZJ eO eD) a b
  apply ZB.mpr
  refine ⟨?_,BX⟩
  exact ZH.mpr
   ⟨i7,ZH.mpr ⟨S9,ace⟩⟩
 have vE:=YV q9
 rw[VY _ Qu]at vE
 simpa[ah0,L,Wq] using vE
lemma Ml
  (L b:ℕ) (hb:0<b) (hL:2*b≤L):
  (L:ℝ)/(2*b:ℝ)≤(L/b:ℕ):=by
 have anX:L % b<b:=Yh L hb
 have aaN:b*(L/b)+L % b=L:=
  SY L b
 have alq:L≤2*(b*(L/b)):=by
  omega
 have q5:(L:ℝ)≤2*((b:ℝ)*(L/b:ℕ)):=by
  exact_mod_cast alq
 have bU:(0:ℝ)<2*b:=by positivity
 apply (Y4 bU).mpr
 nlinarith
lemma JY
  (a b g5 gI eO eD
    Aw Az:ℕ)
  (hb:0<b)
  (nS:eO≤eD)
  (Rq:2*b≤eD - eO)
  (dM : ∀ q∈ZJ g5 gI,
    ∀ p ∈ZJ eO eD,
     b ∣a*q+p→
      (a*q+p)/b∈ZJ Aw Az):
  ((gI - g5:ℕ):ℝ)*
     (((eD - eO:ℕ):ℝ)/(2*b:ℝ))≤
    ((dQ
      (ZJ g5 gI)
      (ZJ Aw Az)
      (ZJ eO eD) a b).card:ℝ):=by
 have Nz:=Ml
  (eD - eO) b hb Rq
 have vE:=MU
  a b g5 gI eO eD
  Aw Az hb nS dM
 have Rr :
   ((gI - g5:ℕ):ℝ)*
     (((eD - eO)/b:ℕ):ℝ)≤
   ((dQ
     (ZJ g5 gI)
     (ZJ Aw Az)
     (ZJ eO eD) a b).card:ℝ):=by
  exact_mod_cast vE
 exact le_trans (mul_le_mul_of_nonneg_left Nz (by positivity)) Rr
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
lemma JZ
  (bD P Q:ℕ) (f:ℝ→ℂ) (hf:Continuous f):
  (∫ α in ZR (0:ℝ) 1,f α)=
    (∫ α in ZR (0:ℝ) 1 \
      gW bD P Q,f α)+
    (∫ α in gW bD P Q,f α):=by
 have Gb:MeasurableSet (gW bD P Q):=
  v9 bD P Q
 have q9:
   gW bD P Q⊆ZR (0:ℝ) 1:=
  Zu
 have Ph:IntegrableOn f (ZR (0:ℝ) 1) volume:=
  hf.integrableOn_Ioc
 have acV:=setIntegral_sdiff Gb Ph q9
 exact (eq_sub_iff_add_eq.mp acV).symm
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def c_ (n:ℕ):ℕ:=
 ZU (ZE (n:ℝ))
def aE (n:ℕ):ℕ:=
 c_ n^12
lemma ju:
  Tendsto c_ atTop atTop:=by
 unfold c_
 exact tendsto_nat_floor_atTop.comp
  (Ut.comp YA)
lemma iE:
  Tendsto aE atTop atTop:=by
 apply tendsto_atTop.2
 intro b
 filter_upwards [(tendsto_atTop.1 ju
  (max b 1))] with n hn
 have oq:b≤ c_ n:=le_trans (le_max_left _ _) hn
 have nF:1≤ c_ n:=le_trans (le_max_right _ _) hn
 unfold aE
 exact oq.trans (SZ (by norm_num) _)
lemma y6 (n:ℕ):
  (aE n:ℝ)≤ZE (n:ℝ)^12:=by
 have JX:0≤ZE (n:ℝ):=Zz n
 have Nz:(c_ n:ℝ)≤ZE (n:ℝ):=
  Vg JX
 unfold aE
 push_cast
 exact pow_le_pow_left₀ (Yc _) Nz 12
lemma B8
  (M:ℕ):
  ∀ᶠ n :ℕ in atTop,
   (M :ℝ)*(aE n:ℝ)≤
    ZE (n:ℝ)^13:=by
 have aj6:=
  Ut.comp
   (YA (R:=ℝ))
 filter_upwards [(tendsto_atTop.1 aj6 (M:ℝ))] with n hn
 calc
  (M : ℝ)*(aE n:ℝ)≤
   Real.log (n:ℝ)*ZE (n:ℝ)^12:=by
    exact mul_le_mul hn
     (y6 n)
     (Yc _)
     (Zz n)
  _=ZE (n:ℝ)^13:=by ring
lemma O6 (n:ℕ):
  YL (aE n:ℝ)=
   (c_ n:ℝ)^6:=by
 unfold aE
 push_cast
 rw [show (c_ n:ℝ)^12=
  ((c_ n:ℝ)^6)^2 by ring]
 exact Uj (by positivity)
lemma Fk :
  Tendsto
   (fun n:ℕ=>
    600*(ZE (n:ℝ)+2)^3*ZE (n:ℝ)^2/
     YL (aE n:ℝ))
   atTop (nhds 0):=by
 let K:ℝ:=600*4^(3:ℕ)*2^(2:ℕ)
 have aea:
   Tendsto (fun n:ℕ=> (c_ n:ℝ)) atTop atTop:=
  (YA (R:=ℝ)).comp
    ju
 have sO:
   Tendsto
    (fun n:ℕ=>K*(c_ n:ℝ)⁻¹)
    atTop (nhds 0):=by
  simpa using aea.inv_tendsto_atTop.const_mul K
 apply Zq
  (Eventually.of_forall (fun n=>by positivity)) _ sO
 filter_upwards
  [(tendsto_atTop.1 ju 1)] with n hL
 let L:= c_ n
 have acW:0< (L:ℝ):=by exact_mod_cast hL
 have Nz:ZE (n:ℝ)< (L:ℝ)+1:=
  W0 (ZE (n:ℝ))
 have JX:0≤ZE (n:ℝ):=Zz n
 have anl:ZE (n:ℝ)≤2*(L:ℝ):=by
  have amE:(1:ℝ)≤L:=by exact_mod_cast hL
  linarith
 have amF:ZE (n:ℝ)+2≤4*(L:ℝ):=by
  have amE:(1:ℝ)≤L:=by exact_mod_cast hL
  linarith
 rw[O6]
 change
  600 *(ZE (n:ℝ)+2)^3*ZE (n:ℝ)^2/
   (L:ℝ)^6≤K*(L:ℝ)⁻¹
 calc
  600 *(ZE (n:ℝ)+2)^3*ZE (n:ℝ)^2/
    (L:ℝ)^6≤
   600*(4*(L:ℝ))^3*(2*(L:ℝ))^2/
    (L:ℝ)^6:=by
   gcongr
  _ =K*(L:ℝ)⁻¹:=by
   dsimp[K]
   field_simp
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def b7 (lower :ℕ→ℕ) (n:ℕ):ℕ:=
 lower n/ aE n
lemma DE
  (lower :ℕ→ℕ) (n:ℕ):
  aE n*b7 lower n≤
   lower n:=by
 unfold b7
 exact Nat.mul_div_le _ _
lemma mK
  (lower :ℕ→ℕ) (κ:ℝ) (tD:0<κ)
  (Bw:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ))
  (K:ℕ) (hK:0<K):
  ∀ᶠ n:ℕ in atTop,
   K*aE n^3≤lower n:=by
 obtain ⟨N₀,amG⟩:=
  GoldbachChain.acO 36 ((K:ℝ)/κ) (by positivity)
 filter_upwards [eventually_ge_atTop N₀,Bw] with n hn nS
 let L:= c_ n
 have Nz:(L:ℝ)≤ZE (n:ℝ):=
  Vg (Zz n)
 have ae5:(L:ℝ)^36≤ZE (n:ℝ)^36:=
  pow_le_pow_left₀ (Yc _) Nz 36
 have alr :=amG n hn
 have KG:
   (K:ℝ)*ZE (n:ℝ)^36≤κ*(n:ℝ):=by
  have h:=mul_le_mul_of_nonneg_left alr tD.le
  field_simp at h
  nlinarith
 have oX:(K:ℝ)*(L:ℝ)^36≤(lower n:ℝ):=by
  exact (mul_le_mul_of_nonneg_left ae5 (Yc K)).trans
   (KG.trans nS)
 have o7:
   ((K*aE n^3:ℕ):ℝ)=
     (K:ℝ)*(L:ℝ)^36:=by
  dsimp[aE]
  push_cast
  ring
 exact_mod_cast o7.symm▸oX
lemma sw
  (lower :ℕ→ℕ) (κ:ℝ) (tD:0<κ)
  (Bw:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ))
  (M:ℕ):
  ∀ᶠ n :ℕ in atTop,
   2 *(M*aE n)^2<
    b7 lower n+1:=by
 filter_upwards
  [(tendsto_atTop.1 iE 1),
   mK
    lower κ tD Bw (2*(M+1)^2) (by positivity)]
  with n hP acX
 let P:=aE n
 have acY:0<P:=hP
 have hM:M^2≤(M+1)^2:=
  W5 (Nat.le_succ M) 2
 have e4:2*(M*P)^2*P≤lower n:=by
  have vG:2*(M*P)^2*P≤
    (2*(M+1)^2)*P^3:=by
   calc
    2*(M*P)^2*P=(2*M^2)*P^3:=by ring
    _ ≤(2*(M+1)^2)*P^3:=
     X4 (P^3) (W9 2 hM)
  exact vG.trans acX
 have pJ:2*(M*P)^2≤lower n/P:=
  (Zt acY).mpr e4
 change 2*(M*P)^2<lower n/P+1
 omega
lemma uq
  (lower :ℕ→ℕ) (κ:ℝ) (tD:0<κ)
  (Bw:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ)):
  ∀ᶠ n :ℕ in atTop,
   (n :ℝ)/(b7 lower n+1:ℕ)≤
    (aE n:ℝ)/κ:=by
 filter_upwards
  [(tendsto_atTop.1 iE 1),Bw]
  with n hP nS
 let P:=aE n
 let Q:=b7 lower n
 have acY:0<P:=hP
 have j5:lower n< (Q+1)*P:=by
  have h:=(Wk acY).mp
   (Nat.lt_succ_self (lower n/P))
  simpa[Q,b7,P] using h
 have amH:(lower n:ℝ)<
   ((Q+1:ℕ):ℝ)*(P:ℝ):=by
  exact_mod_cast j5
 have hQ:0< ((Q+1:ℕ):ℝ):=by positivity
 apply (div_le_div_iff₀ hQ tD).mpr
 nlinarith
lemma IU
  (lower :ℕ→ℕ) (κ:ℝ) (tD:0<κ)
  (Bw:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ)):
  ∀ᶠ n : ℕ in atTop,∀ q:ℕ,0<q→∀ β:ℝ,
   |β| ≤1/((q:ℝ)*
       (b7 lower n+1:ℕ))→
    (n :ℝ)* |β| ≤
       (aE n:ℝ)/(κ*(q:ℝ)):=by
 filter_upwards
  [uq
   lower κ tD Bw] with n KG
 intro q hq β hβ
 have Ow:(0:ℝ)<q:=by exact_mod_cast hq
 calc
  (n : ℝ)* |β| ≤
       (n :ℝ)*(1/
        ((q:ℝ)*(b7 lower n+1:ℕ))):=by
   gcongr
  _ =((n :ℝ)/
        (b7 lower n+1:ℕ))/(q:ℝ):=by
   ring
  _ ≤((aE n:ℝ)/κ)/(q:ℝ):=by
   exact div_le_div_of_nonneg_right KG Ow.le
  _ =(aE n:ℝ)/(κ*(q:ℝ)):=by
   ring
end Erdos689
end
section
open Filter
open scoped Topology
namespace Erdos689
def b6
  (M q:ℕ) (a j:ℤ):ℝ:=
 (a:ℝ)/q - (j:ℝ)/M
def dN
  (M Q q:ℕ) (a j:ℤ):Set ℝ:=
 ZO (b6 M q a j)
  (1/((q:ℝ)*(Q+1)))
lemma PS
  (a a':ℤ) (q q':ℕ) (hq:0<q) (Ky:0<q')
  (L6:(a:ℝ)/q≠(a':ℝ)/q'):
  1/((q:ℝ)*q')≤dist ((a:ℝ)/q) ((a':ℝ)/q'):=by
 have Ow:(0:ℝ)<q:=by exact_mod_cast hq
 have agv:(0:ℝ)<q':=by exact_mod_cast Ky
 have anY:a*(q':ℤ)≠a'*(q:ℤ):=by
  intro h
  apply L6
  apply (Wj Ow.ne' agv.ne').mpr
  exact_mod_cast h
 rw[Z8]
 have aaV:
   (a :ℝ)/q - (a':ℝ)/q'=
    ((a*q' - a'*q:ℤ):ℝ)/((q:ℝ)*q'):=by
  push_cast
  field_simp
 rw[aaV,abs_div,abs_of_pos (by positivity:0< (q:ℝ)*q')]
 apply div_le_div_of_nonneg_right _ (by positivity)
 have h1:(1:ℤ)≤ |a*q' - a'*q| :=
  Int.one_le_abs (sub_ne_zero_of_ne anY)
 exact_mod_cast
  (by exact_mod_cast h1:(1:ℝ)≤ |((a*q' - a'*q:ℤ):ℝ)|)
lemma qQ
  (M q:ℕ) (a j:ℤ) (hM:0<M) (hq:0<q):
  b6 M q a j=
   ((a*(M:ℤ) - j*(q:ℤ):ℤ):ℝ)/(q*M:ℕ):=by
 unfold b6
 have acZ:(0:ℝ)<M:=by exact_mod_cast hM
 have Ow:(0:ℝ)<q:=by exact_mod_cast hq
 push_cast
 field_simp
lemma GC
  (M P Q q q':ℕ) (a a' j j':ℤ)
  (hM:0<M) (hq:0<q) (Ky:0<q')
  (hqP:q≤P) (anZ:q'≤P)
  (hPQ:2*(M*P)^2<Q+1)
  (L6:b6 M q a j≠
   b6 M q' a' j'):
  Disjoint (dN M Q q a j)
   (dN M Q q' a' j'):=by
 have hP:0<P:=hq.trans_le hqP
 have acZ:(0:ℝ)<M:=by exact_mod_cast hM
 have aoD:(0:ℝ)<P:=by exact_mod_cast hP
 have Ow:(0:ℝ)<q:=by exact_mod_cast hq
 have agv:(0:ℝ)<q':=by exact_mod_cast Ky
 have ae7:(0:ℝ)< (Q:ℝ)+1:=by positivity
 let A:ℤ:=a*(M:ℤ) - j*(q:ℤ)
 let A':ℤ:=a'*(M:ℤ) - j'*(q':ℤ)
 have dM:=qQ M q a j hM hq
 have PV:=
  qQ M q' a' j' hM Ky
 have amI :
   1 / (((q*M:ℕ):ℝ)*(q'*M:ℕ))≤
    dist (b6 M q a j)
     (b6 M q' a' j'):=by
  rw[dM,PV]
  exact PS A A'
   (q*M) (q'*M) (YW hq hM) (YW Ky hM)
   (by simpa[A,A',dM,PV] using L6)
 unfold dN
 apply Metric.closedBall_disjoint_closedBall
 calc
  1 / ((q:ℝ)*(Q+1))+1/((q':ℝ)*(Q+1))≤
    1/((Q:ℝ)+1)+1/((Q:ℝ)+1):=by
   have aoT:(1:ℝ)≤q:=by exact_mod_cast hq
   have aoE:(1:ℝ)≤q':=by exact_mod_cast Ky
   apply add_le_add
   · apply YO ae7
     nlinarith
   · apply YO ae7
     nlinarith
  _=2/((Q:ℝ)+1):=by ring
  _ < 1/((M:ℝ)*P)^2:=by
   rw[div_lt_div_iff₀ ae7 (by positivity)]
   have q5:(2*(M*P)^2:ℝ)< (Q:ℝ)+1:=by
    exact_mod_cast hPQ
   nlinarith
  _ ≤ 1 /(((q*M:ℕ):ℝ)*(q'*M:ℕ)):=by
   apply YO (by positivity)
   push_cast
   have agZ:(q:ℝ)≤P:=by exact_mod_cast hqP
   have acL:(q':ℝ)≤P:=by exact_mod_cast anZ
   calc
    ((q:ℝ)*M)*((q':ℝ)*M)≤
      ((P:ℝ)*M)*((P:ℝ)*M):=by gcongr
    _=((M:ℝ)*P)^2:=by ring
  _ ≤dist (b6 M q a j)
   (b6 M q' a' j'):=amI
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
lemma y7 (hOMAStop2:_root_.Oq)
  (lower upper N P Q bD residue:ℕ)
  (hP:2≤P)
  (ab1:P^3≤lower)
  (S7:P≤Q)
  (aa0:P*Q≤lower)
  (j5:lower≤upper)
  (jR:upper≤N)
  (f9:0<bD)
  (left right:Finset ℕ)
  (i7:left⊆ZC N)
  (jS:right⊆ZC N)
  (jq oc:ℤ)
  (Dh:jq≠0)
  (QC:oc≠0):
  ‖∫ α in gW bD P Q,
   aO
    ((ZS lower upper).filter
      fun n=>n % bD =residue % bD)
    (fun n=> ((ZA n:ℝ):ℂ))
    1 α*
   aO left
    (fun n=> ((ZA n:ℝ):ℂ))
    jq α*
   aO right
    (fun n=> ((ZA n:ℝ):ℂ))
    oc α‖ ≤
   600*(N:ℝ)^2*(ZE N+2)^3*
    ZE N^2/YL P:=by
 let first:ℝ→ℂ:= fun α=>
  aO
   ((ZS lower upper).filter
     fun n=>n % bD =residue % bD)
   (fun n=> ((ZA n:ℝ):ℂ))
   1 α
 let jh:ℝ→ℂ:= fun α=>
  aO left
   (fun n=> ((ZA n:ℝ):ℂ))
   jq α
 let jQ:ℝ→ℂ:= fun α=>
  aO right
   (fun n=> ((ZA n:ℝ):ℂ))
   oc α
 let l8:Set ℝ:=gW bD P Q
 let bound:ℝ:=
  600*(N:ℝ)*(ZE N+2)^3/YL P
 have agU:1≤P:=by omega
 have aeb:1≤upper :=by
  have:1≤P^3:= one_le_pow₀ agU
  omega
 have amJ:1≤N:=aeb.trans jR
 have JX:0≤ZE N:=
  XP (by exact_mod_cast amJ)
 have oX:0≤bound:=by
  dsimp[bound]
  positivity
 have kB:Continuous first:=by
  dsimp[first]
  unfold aO GoldbachChain.e
  fun_prop
 have kD:Continuous jh:=by
  dsimp[jh]
  unfold aO GoldbachChain.e
  fun_prop
 have L9:Continuous jQ:=by
  dsimp[jQ]
  unfold aO GoldbachChain.e
  fun_prop
 have Gb:MeasurableSet l8:=
  v9 bD P Q
 have q9:l8⊆ZR (0:ℝ) 1:=Zu
 have adK :∀ α∈l8, ‖first α‖ ≤bound:=by
  intro α oK
  have als:=(D6 (hOMAStop2:=hOMAStop2))
   lower upper P Q bD residue hP ab1 S7 aa0
   j5 f9 α oK
  have aoU:=JQ upper N P aeb jR
  change ‖first α‖ ≤bound
  calc
   ‖first α‖ ≤
        600*(upper :ℝ)*(ZE upper+2)^3/
         YL P:=als
   _ = 2*(300*(upper :ℝ)*(ZE upper+2)^3/
        YL P):=by ring
   _ ≤ 2*(300*(N:ℝ)*(ZE N+2)^3/
        YL P):=by gcongr
   _=bound:=by dsimp[bound]; ring
 have OT:=q8
  first jh jQ kB kD L9 l8 Gb q9
  bound oX adK
 have Pk:
   (∫ α in (0:ℝ)..1, ‖jh α‖ ^2)≤
     (N:ℝ)*ZE N^2:=
  nQ
   left N i7 jq Dh
 have U_:
   (∫ α in (0:ℝ)..1, ‖jQ α‖ ^2)≤
     (N:ℝ)*ZE N^2:=
  nQ
   right N jS oc QC
 change
  ‖∫ α in l8,first α*jh α*jQ α‖ ≤
   600*(N:ℝ)^2*(ZE N+2)^3*
    ZE N^2/YL P
 calc
  ‖∫ α in l8,first α*jh α*jQ α‖ ≤
   bound/2*
    ((∫ α in (0:ℝ)..1, ‖jh α‖ ^2)+
          (∫ α in (0:ℝ)..1, ‖jQ α‖ ^2)):= OT
  _ ≤ bound/2*
    ((N:ℝ)*ZE N^2+
          (N:ℝ)*ZE N^2):=by
   apply mul_le_mul_of_nonneg_left
    (add_le_add Pk U_)
   positivity
  _ =600 *(N:ℝ)^2*(ZE N+2)^3*
    ZE N^2/YL P:=by
   dsimp[bound]
   ring
lemma y8 (hOMAStop2:_root_.Oq)
  (bD residue:ℕ) (f9:0<bD)
  (lower upper :ℕ→ℕ)
  (QD:∀ n,lower n≤upper n)
  (jR:∀ n,upper n≤n)
  (κ:ℝ) (tD:0<κ)
  (j5:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ))
  (left center :ℕ→Finset ℕ)
  (i7:∀ n,left n⊆ZC n)
  (dM:∀ n,center n⊆ZC n)
  (a d:ℕ) (ha:0<a) (hd:0<d):
  Tendsto
   (fun n : ℕ=>
    ‖∫ α in gW bD
         (aE n)
         (b7 lower n),
     aO
         ((ZS (lower n) (upper n)).filter
           fun m=>m % bD =residue % bD)
         (fun m=> ((ZA m:ℝ):ℂ))
         1 α*
     aO (left n)
         (fun m=> ((ZA m:ℝ):ℂ))
         (a:ℤ) α*
     aO (center n)
         (fun m=> ((ZA m:ℝ):ℂ))
         (-2*(d:ℤ)) α‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 apply Zq
  (Eventually.of_forall (fun n=>by positivity))
  _ Fk
 filter_upwards [eventually_ge_atTop 1,
  (tendsto_atTop.1 iE 2),
  mK
    lower κ tD j5 1 (by norm_num)] with n hn hP acX
 let P:=aE n
 let Q:=b7 lower n
 have acY:0<P:=by omega
 have ah2:P^3≤lower n:=by simpa[P] using acX
 have S7:P≤Q:=by
  apply (Zt acY).mpr
  have aj7:P*P≤P^3:=by
   nlinarith[Yb (P:ℤ)]
  exact aj7.trans ah2
 have jY:P*Q≤lower n:=
  DE lower n
 have Gb:=
  (y7 (hOMAStop2:=hOMAStop2))
    (lower n) (upper n) n P Q bD residue
    hP ah2 S7 jY (QD n) (jR n) f9
    (left n) (center n) (i7 n) (dM n)
    (a:ℤ) (-2*(d:ℤ))
    (by exact_mod_cast ha.ne') (by
      have:(d:ℤ)≠0:=by exact_mod_cast hd.ne'
      exact mul_ne_zero (by norm_num) this)
 have Ru:(n:ℝ)≠0:=by
  exact_mod_cast (show n≠0 by omega)
 calc
  _ ≤(600*(n:ℝ)^2*(ZE n+2)^3*
    ZE n^2/YL (P:ℝ))/(n:ℝ)^2:=by
   exact div_le_div_of_nonneg_right Gb (Yb _)
  _ =600 *(ZE n+2)^3*ZE n^2/
    YL (P:ℝ):=by
   field_simp
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def dS (τ:ℝ) (n:ℕ):ℕ:=
 ZU (τ*(n:ℝ))+1
def c9 (τ ell:ℝ) (n:ℕ):ℕ:=
 ZU ((τ+ell)*(n:ℝ))+1
def mo (a n:ℕ):ℕ:=n/(10*a)
lemma rP
  (τ ell:ℝ) (n p:ℕ) (lC:0≤τ) (j6:0≤ell):
  p ∈ ZJ (dS τ n)
    (c9 τ ell n)↔
   τ*(n:ℝ)< (p:ℝ)∧(p:ℝ)≤(τ+ell)*n:=by
 have agN:0≤τ*(n:ℝ):=by positivity
 have aeP:0≤(τ+ell)*(n:ℝ):=by positivity
 rw[Zv]
 constructor
 · intro h
   have i7:ZU (τ*(n:ℝ))<p:=by
    dsimp[dS]at h
    omega
   have jS:p≤ZU ((τ+ell)*(n:ℝ)):=by
    dsimp[c9]at h
    omega
   exact ⟨(U8 agN).mp i7,
    (SO aeP).mp jS⟩
 · rintro ⟨i7,jS⟩
   have amK:ZU (τ*(n:ℝ))<p:=
    (U8 agN).mpr i7
   have ama:p≤ZU ((τ+ell)*(n:ℝ)):=
    (SO aeP).mpr jS
   dsimp[dS,c9]
   omega
lemma JR
  (a n q:ℕ) (ha:0<a)
  (hq:q∈ZJ (mo a n+1)
   (2*mo a n+1)):
  (n :ℝ)/10< ((a*q:ℕ):ℝ)∧
   ((a*q:ℕ):ℝ)≤(n:ℝ)/5:=by
 let K:=mo a n
 have nY:=Zv.mp hq
 have bU:0<10*a:=by omega
 have j5:n<q*(10*a):=by
  apply (Wk bU).mp
  change mo a n<q
  omega
 have IZ:10*a*K≤n:=Nat.mul_div_le n (10*a)
 have jR:5*(a*q)≤n:=by
  have aj8:q≤2*K:=by omega
  have aj9:=W9 (5*a) aj8
  nlinarith
 constructor
 · have q5:(n:ℝ)<10*((a*q:ℕ):ℝ):=by
    exact_mod_cast (by nlinarith:n<10*(a*q))
   linarith
 · have q5:5*((a*q:ℕ):ℝ)≤(n:ℝ):=by
    exact_mod_cast jR
   linarith
lemma Mr
  (τ ell:ℝ) (lC:0≤τ) (j6:0<ell):
  ∀ᶠ n : ℕ in atTop,
   ell *(n:ℝ)/2≤
    ((c9 τ ell n -
      dS τ n:ℕ):ℝ):=by
 have KG:=(YA (R:=ℝ))
 filter_upwards [(tendsto_atTop.1 KG (2/ell))] with n hn
 let RQ:=dS τ n
 let O7:= c9 τ ell n
 have aj_:0≤τ*(n:ℝ):=by positivity
 have an0:0≤(τ+ell)*(n:ℝ):=by positivity
 have QD:RQ≤O7:=by
  dsimp[RQ,O7,dS,c9]
  have Nz:=W2
   (show τ*(n:ℝ)≤(τ+ell)*n by nlinarith)
  omega
 have anm:
  (ZU (τ*(n:ℝ)):ℝ)≤τ*n:=Vg aj_
 have amL:
   (τ +ell)*(n:ℝ)<
     (ZU ((τ+ell)*(n:ℝ)):ℝ)+1:=
  W0 _
 have Rq:((O7 - RQ:ℕ):ℝ)=
   (ZU ((τ+ell)*(n:ℝ)):ℝ) -
     (ZU (τ*(n:ℝ)):ℝ):=by
  rw[Y0 QD]
  dsimp[RQ,O7,dS,c9]
  push_cast
  ring
 rw[Rq]
 have qJ:2≤ell*(n:ℝ):=by
  have:=(Y4 j6).mp hn
  nlinarith
 nlinarith
lemma O8
  (a n:ℕ) (ha:0<a) (hn:20*a≤n):
  (n:ℝ)/(20*(a:ℝ))≤ mo a n:=by
 have bU:0<10*a:=by omega
 have Rq:2*(10*a)≤n:=by omega
 have h:=Ml n (10*a) bU Rq
 change (n:ℝ)/(20*(a:ℝ))≤((n/(10*a):ℕ):ℝ)
 convert h using 1
 · push_cast
   ring
lemma y9
  (a d:ℕ) (τ ell:ℝ)
  (ha:0<a) (hd:0<d)
  (lC:0<τ) (j6:0<ell)
  (jL:τ+ell< (1:ℝ)/10):
  ∀ᶠ n : ℕ in atTop,
   ell * (n:ℝ)^2/(160*(a:ℝ)*d)≤
    ((dQ
      (ZJ (mo a n+1)
        (2*mo a n+1))
      (ZJ 1 (n+1))
      (ZJ (dS τ n)
        (c9 τ ell n))
      a (2*d)).card:ℝ):=by
 have o7:=YA (R:=ℝ)
 filter_upwards
  [eventually_ge_atTop (20*a),
   Mr τ ell lC.le j6,
   (tendsto_atTop.1 o7 ((8*(d:ℝ))/ell))]
  with n hn afW qJ
 let K:=mo a n
 let RQ:=dS τ n
 let O7:= c9 τ ell n
 have hK:= O8 a n ha hn
 have QD:RQ≤O7:=by
  dsimp[RQ,O7,dS,c9]
  have Nz:=W2
   (show τ*(n:ℝ)≤(τ+ell)*n by nlinarith)
  omega
 have lT:0<2*d:=by omega
 have ag0:(4*d:ℝ)≤((O7 - RQ:ℕ):ℝ):=by
  have Bw:(8*(d:ℝ))≤ell*n:=by
   have:=(Y4 j6).mp qJ
   nlinarith
  dsimp[RQ,O7]
  nlinarith
 have Rq:2*(2*d)≤O7 - RQ:=by
  have h:4*d≤O7 - RQ:=by exact_mod_cast ag0
  omega
 have dM :∀ q∈ZJ (K+1) (2*K+1),
   ∀ p ∈ZJ RQ O7,
    2 *d∣a*q+p→
     (a*q+p)/(2*d)∈ZJ 1 (n+1):=by
  intro q hq p hp RZ
  have ai1:=JR a n q ha hq
  have ae8:=(rP
   τ ell n p lC.le j6.le).mp hp
  have gX:0<a*q+p:=by
   have alu:(0:ℝ)<p:=lt_of_le_of_lt
    (by positivity:(0:ℝ)≤τ*n) ae8.1
   have aoV:0<p:=by exact_mod_cast alu
   omega
  have ai2:((a*q+p:ℕ):ℝ)< (n:ℝ):=by
   push_cast
   have nS:(p:ℝ)< (n:ℝ)/10:=
    ae8.2.trans_lt (by
     nlinarith[show (0:ℝ)≤n by positivity])
   have Ow:=ai1.2
   push_cast at Ow
   nlinarith
  have v7:a*q+p≤n:=by
   have aop:(a*q+p:ℕ)<n:=by exact_mod_cast ai2
   omega
  have alv:0< (a*q+p)/(2*d):=
   Xl (YS gX RZ) lT
  have amb:=XT (a*q+p) (2*d)
  rw[Zv]
  omega
 have ac0:=JY
  a (2*d) (K+1) (2*K+1) RQ O7 1 (n+1)
   lT QD Rq dM
 have ag1:(2*K+1) - (K+1)=K:=by omega
 rw[ag1]at ac0
 have bU:(0:ℝ)<4*d:=by positivity
 have amM:ell*(n:ℝ)/2≤((O7 - RQ:ℕ):ℝ):=
  afW
 calc
  ell * (n:ℝ)^2/(160*(a:ℝ)*d)=
    ((n:ℝ)/(20*a))*
      ((ell*(n:ℝ)/2)/(4*d)):=by
   field_simp
   ring
  _ ≤(K:ℝ)*(((O7 - RQ:ℕ):ℝ)/(4*d)):=by
   gcongr
  _ ≤((dQ
    (ZJ (K+1) (2*K+1))
    (ZJ 1 (n+1))
    (ZJ RQ O7) a (2*d)).card:ℝ):=by
   convert ac0 using 1
   push_cast
   ring
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def f8
  (S:Finset ℕ) (b:ℕ→ℕ) (n a:ℕ):Finset ℕ:=
 (Finset.Icc 1 n).filter fun q=>
   q.Prime∧q∉S∧2*(a*q)≤n∧
    e8 S b (2*(a*q))=0
def fq
  (S:Finset ℕ) (b:ℕ→ℕ) (n d:ℕ):Finset ℕ:=
 (Finset.Icc 1 n).filter fun q=>
   q.Prime∧q∉S∧2*(2*d*q)≤n∧
    e8 S b (2*(2*d*q))=0
def e9
  (S:Finset ℕ) (b:ℕ→ℕ) (n J residue:ℕ)
  (τ ell:ℝ):Finset ℕ:=by
 classical
 exact (ZJ (dS τ n)
  (c9 τ ell n)).filter fun p=>
    p.Prime∧q6 S b J p∧
     p % (∏ s∈S,s)=residue
def oA
  (S:Finset ℕ) (b:ℕ→ℕ) (n J residue a d:ℕ)
  (τ ell:ℝ):Finset (ℕ×(ℕ×ℕ)):=
 dQ
  (f8 S b n a)
  (fq S b n d)
  (e9 S b n J residue τ ell)
  a (2*d)
def sW
  (S:Finset ℕ) (b:ℕ→ℕ) (n J residue a d:ℕ)
  (τ ell:ℝ):Finset jO:=
 (jZ S b n J τ ell).filter fun v=>
   v.1=(a,d)∧
    (gR v).2.2 % (∏ s∈S,s)=residue
lemma r3
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue:ℕ) (τ ell:ℝ)
  (jM:residue∈fD S b J):
  e9 S b n J residue τ ell=
   ((ZJ (dS τ n)
     (c9 τ ell n)).filter fun p=>
       p % (∏ s∈S,s)=residue).filter Z7:=by
 classical
 have aec:
   residue< (∏ s∈S,s)∧q6 S b J residue:=by
  obtain ⟨Pq,y3⟩:=ZB.mp jM
  exact ⟨ZI.mp Pq,y3⟩
 ext p
 unfold e9
 simp g7 [ZB]
 constructor
 · rintro ⟨lQ,iJ,_,ac1⟩
   exact ⟨⟨lQ,ac1⟩,iJ⟩
 · rintro ⟨⟨lQ,ac1⟩,iJ⟩
   refine ⟨lQ,iJ,?_,ac1⟩
   have pL:p % (∏ s∈S,s)=residue % (∏ s∈S,s):=by
    rw[ac1,Zo aec.1]
   exact (E5
    (S :=S) (b:=b) (J:=J) (r :=p) (r':=residue) pL).mpr
      aec.2
lemma Dj
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue:ℕ) (τ ell:ℝ)
  (jM:residue∈fD S b J):
  e9 S b n J residue τ ell=
   ((ZS (ZU (τ*(n:ℝ)))
     (ZU ((τ+ell)*(n:ℝ)))).filter fun p=>
       p % (∏ s∈S,s)=residue).filter Z7:=by
 rw [r3
  S b n J residue τ ell jM]
 congr 2
 ext p
 simp g7 [Zv,Z9,
  dS,c9]
 omega
lemma vT
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue a d q t:ℕ) (τ ell:ℝ)
  (ha:a∈(∏ s∈S,s).divisors)
  (hd:d∈(∏ s∈S,s).divisors)
  (lC:0≤τ) (j6:0≤ell):
  ((a, d),(q,t))∈
     sW S b n J residue a d τ ell↔
    (q,t,2*d*t - a*q)∈
      oA S b n J residue a d τ ell:=by
 classical
 constructor
 · intro nY
   obtain ⟨acz,_,jM⟩:=ZB.mp nY
   obtain ⟨_,_,Q8,Os,vH,abB⟩:=
    wc acz
   obtain ⟨_,hqn,_,htn,_,_⟩:=
    sL acz
   obtain ⟨_,KE,y3⟩:=
    ZB.mp (qy acz)
   change Me S b n τ ell
    (a*q,2*d*t,2*d*t - a*q) at KE
   obtain ⟨adP,BX,i7,dM,
    RJ,QE,akb,akc,_,_⟩:=KE
   unfold oA dQ
   apply ZB.mpr
   refine ⟨ZH.mpr ⟨?_,
    ZH.mpr ⟨?_,?_⟩⟩,?_⟩
   · unfold f8
     exact ZB.mpr
      ⟨ZK.mpr ⟨Q8.one_le,hqn⟩,
         Q8,Os,i7,RJ⟩
   · unfold fq
     exact ZB.mpr
      ⟨ZK.mpr ⟨vH.one_le,htn⟩,
         vH,abB,dM,QE⟩
   · unfold e9
     apply ZB.mpr
     refine ⟨(rP
      τ ell n (2*d*t - a*q) lC j6).mpr
         ⟨akb,akc⟩,adP,?_,?_⟩
     · exact y3
     · exact jM
   · simpa[VJ] using BX.symm
 · intro k8
   unfold oA dQ at k8
   obtain ⟨jY,BX⟩:=ZB.mp k8
   obtain ⟨i7,o8⟩:=ZH.mp jY
   obtain ⟨dM,nS⟩:=ZH.mp o8
   unfold f8 at i7
   unfold fq at dM
   unfold e9 at nS
   obtain ⟨ag2,Q8,Os,acT,RJ⟩:=
    ZB.mp i7
   obtain ⟨ag3,vH,abB,S9,
    QE⟩:=ZB.mp dM
   obtain ⟨ag4,adP,y3,jM⟩:=
    ZB.mp nS
   have jL:=(rP
    τ ell n (2*d*t - a*q) lC j6).mp ag4
   unfold sW
   apply ZB.mpr
   refine ⟨?_,rfl,jM⟩
   unfold jZ
   apply ZB.mpr
   refine ⟨ZH.mpr
    ⟨ZH.mpr ⟨ha,hd⟩,
     ZH.mpr ⟨ag2,ag3⟩⟩,
    Q8,Os,vH,abB,?_,y3⟩
   change Me S b n τ ell
    (a*q,2*d*t,2*d*t - a*q)
   refine ⟨adP,?_,acT,S9,
    RJ,QE,jL.1,jL.2,?_,?_⟩
   · simpa[VJ] using BX.symm
   · exact ⟨a,q,(Zi.mp ha).1,Q8,rfl⟩
   · exact ⟨d,t,(Zi.mp hd).1,vH,rfl⟩
lemma DH
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue a d:ℕ) (τ ell:ℝ)
  (ha:a∈(∏ s∈S,s).divisors)
  (hd:d∈(∏ s∈S,s).divisors)
  (lC:0≤τ) (j6:0≤ell):
  (∑ v ∈sW S b n J residue a d τ ell,
    g3 v)=
    ∑ v∈oA S b n J residue a d τ ell,
     tB v:=by
 classical
 apply Wi
  (fun v _=> (v.2.1,v.2.2,(gR v).2.2))
 · intro v hv
   obtain ⟨_,lT,_⟩:=ZB.mp hv
   have kB:v.1.1=a:= congrArg Sa lT
   have kD:v.1.2=d:= congrArg Prod.snd lT
   subst a
   subst d
   have h:=(vT
    S b n J residue v.1.1 v.1.2 v.2.1 v.2.2 τ ell
    ha hd lC j6).mp (by simpa using hv)
   simpa[gR,M7] using h
 · intro v hv w hw nD
   have aen:=(ZB.mp hv).2.1
   have aeo:=(ZB.mp hw).2.1
   have hq:v.2.1=w.2.1:=
    congrArg (fun x:ℕ×(ℕ×ℕ)=>x.1) nD
   have ht:v.2.2=w.2.2:=
    congrArg (fun x:ℕ×(ℕ×ℕ)=>x.2.1) nD
   exact XQ (aen.trans aeo.symm)
    (XQ hq ht)
 · intro v hv
   have BX:a*v.1+v.2.2=(2*d)*v.2.1:=by
    exact (ZB.mp hv).2
   have nS:v.2.2=2*d*v.2.1 - a*v.1:=by omega
   refine ⟨((a,d),(v.1,v.2.1)),?_,?_⟩
   · apply (vT
      S b n J residue a d v.1 v.2.1 τ ell ha hd lC j6).mpr
     simpa[← nS] using hv
   · change (v.1,v.2.1,2*d*v.2.1 - a*v.1)=v
     rw[← nS]
 · intro v hv
   rfl
lemma B9
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue:ℕ) (τ ell:ℝ):
  jT S b n J τ ell residue=
   ∑ a ∈ (∏ s∈S,s).divisors,
    ∑ d ∈ (∏ s∈S,s).divisors,
     ∑ v ∈sW
      S b n J residue a d τ ell,
       g3 v:=by
 classical
 let F:=jZ S b n J τ ell
 let W:=∏ s∈S,s
 calc
  jT S b n J τ ell residue=
    ∑ v ∈F,∑ a∈W.divisors,∑ d∈W.divisors,
     if v.1=(a,d)∧
      (gR v).2.2 % W=residue
     then g3 v else 0:=by
   unfold jT
   apply ZG rfl
   intro v hv
   obtain ⟨w8,_⟩:=
    ZH.mp (ZB.mp hv).1
   obtain ⟨ha,hd⟩:=ZH.mp w8
   change v.1.1∈W.divisors at ha
   change v.1.2∈W.divisors at hd
   have L7 :
     (∑ d ∈W.divisors,
         if v.1=(v.1.1,d)∧
          (gR v).2.2 % W=residue
         then g3 v else 0)=
          if (gR v).2.2 % W=residue
          then g3 v else 0:=by
    rw[Xw v.1.2]
    · simp
    · intro d hd' L6
      have LX:v.1≠(v.1.1,d):=by
       intro LX
       exact L6 (congrArg Prod.snd LX).symm
      simp[LX]
    · intro hnot
      exact (hnot hd).elim
   have ae9 :
     (∑ a ∈ W.divisors,∑ d∈W.divisors,
         if v.1=(a,d)∧
          (gR v).2.2 % W=residue
         then g3 v else 0)=
          ∑ d ∈W.divisors,
           if v.1=(v.1.1,d)∧
               (gR v).2.2 % W=residue
           then g3 v else 0:=by
    apply Xw v.1.1
    · intro a ha' L6
      apply Y1
      intro d hd'
      have LX:v.1≠(a,d):=by
       intro LX
       exact L6 (congrArg Sa LX).symm
      simp[LX]
    · intro hnot
      exact (hnot ha).elim
   exact (ae9.trans L7).symm
  _ = ∑ a ∈ W.divisors,∑ d∈W.divisors,
    ∑ v ∈F,
     if v.1=(a,d)∧
      (gR v).2.2 % W=residue
     then g3 v else 0:=by
   rw[YB]
   apply ZG rfl
   intro a ha
   rw[YB]
  _ =_:=by
   apply ZG rfl
   intro a ha
   apply ZG rfl
   intro d hd
   unfold sW
   rw[Zp]
lemma xW
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue:ℕ) (τ ell:ℝ)
  (lC:0≤τ) (j6:0≤ell):
  jT S b n J τ ell residue=
   ∑ a ∈ (∏ s∈S,s).divisors,
    ∑ d ∈ (∏ s∈S,s).divisors,
     ∑ v ∈oA
      S b n J residue a d τ ell,
       tB v:=by
 rw[B9]
 apply ZG rfl
 intro a ha
 apply ZG rfl
 intro d hd
 exact DH
  S b n J residue a d τ ell ha hd lC j6
def dV
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue a d:ℕ) (τ ell:ℝ) (α:ℝ):ℂ:=
 aO
  (e9 S b n J residue τ ell)
  (fun k=> ((ZA k:ℝ):ℂ)) 1 α*
 aO
  (f8 S b n a)
  (fun k=> ((ZA k:ℝ):ℂ))
  (a:ℤ) α*
 aO
  (fq S b n d)
  (fun k=> ((ZA k:ℝ):ℂ))
  (-2*(d:ℤ)) α
lemma Fn
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue a d:ℕ) (τ ell:ℝ):
  (∑ v ∈ oA S b n J residue a d τ ell,
    tB v)=
     (∫ α in (0:ℝ)..1,
       dV S b n J residue a d τ ell α).re:=by
 let left:= f8 S b n a
 let center := fq S b n d
 let kd:=e9 S b n J residue τ ell
 let c8:ℕ→ℂ:=
  fun k=> ((ZA k:ℝ):ℂ)
 have lZ:(-(2*d:ℕ):ℤ)= -2*(d:ℤ):=by
  push_cast
  ring
 have ae_:=E4
  left center kd c8 c8 c8 a (2*d)
 rw[lZ]at ae_
 have mL :
     (∫ α in (0:ℝ)..1,
       dV S b n J residue a d τ ell α)=
        ∑ v ∈oA
             S b n J residue a d τ ell,
           c8 v.1*c8 v.2.1*c8 v.2.2:=by
  change
    (∫ α in (0:ℝ)..1,
      dV S b n J residue a d τ ell α)=
       ∑ v∈dQ left center kd a (2*d),
           c8 v.1*c8 v.2.1*c8 v.2.2
  rw[← ae_]
  apply intervalIntegral.integral_congr
  intro α oK
  dsimp[dV,left,center,kd,c8]
  ring
 rw[mL]
 simp[tB,c8,Tz]
lemma AS
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue:ℕ) (τ ell:ℝ)
  (lC:0≤τ) (j6:0≤ell):
  jT S b n J τ ell residue=
   ∑ a ∈ (∏ s∈S,s).divisors,
    ∑ d ∈ (∏ s∈S,s).divisors,
     (∫ α in (0:ℝ)..1,
       dV
        S b n J residue a d τ ell α).re:=by
 rw [xW
  S b n J residue τ ell lC j6]
 apply ZG rfl
 intro a ha
 apply ZG rfl
 intro d hd
 exact Fn
  S b n J residue a d τ ell
lemma vI
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue a d:ℕ) (τ ell:ℝ):
  Continuous (dV
   S b n J residue a d τ ell):=by
 unfold dV aO GoldbachChain.e
 fun_prop
lemma xZ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue P Q:ℕ) (τ ell:ℝ)
  (lC:0≤τ) (j6:0≤ell):
  jT S b n J τ ell residue=
   (∑ a ∈ (∏ s∈S,s).divisors,
     ∑ d ∈ (∏ s∈S,s).divisors,
      (∫ α in ZR (0:ℝ) 1 \
         gW (∏ s∈S,s) P Q,
        dV
         S b n J residue a d τ ell α).re)+
   (∑ a ∈ (∏ s∈S,s).divisors,
     ∑ d ∈ (∏ s∈S,s).divisors,
      (∫ α in gW
         (∏ s∈S,s) P Q,
        dV
         S b n J residue a d τ ell α).re):=by
 rw [AS
  S b n J residue τ ell lC j6]
 simp_rw[intervalIntegral.integral_of_le
  (by norm_num:(0:ℝ)≤1)]
 calc
  (∑ a ∈ (∏ s∈S,s).divisors,
    ∑ d ∈ (∏ s∈S,s).divisors,
     (∫ α in ZR (0:ℝ) 1,
       dV
        S b n J residue a d τ ell α).re)=
    ∑ a ∈ (∏ s∈S,s).divisors,
     ∑ d ∈ (∏ s∈S,s).divisors,
      ((∫ α in ZR (0:ℝ) 1 \
         gW (∏ s∈S,s) P Q,
        dV
         S b n J residue a d τ ell α).re+
      (∫ α in gW
         (∏ s∈S,s) P Q,
        dV
         S b n J residue a d τ ell α).re):=by
     apply ZG rfl
     intro a ha
     apply ZG rfl
     intro d hd
     rw [JZ
      (∏ s∈S,s) P Q
      (dV S b n J residue a d τ ell)
      (vI
        S b n J residue a d τ ell)]
     exact Complex.add_re _ _
  _ =_:=by
    simp_rw[WX]
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
lemma j3
  (iQ:Finset ℕ) (n:ℕ)
  (wP:iQ⊆ZS 0 n)
  (b9:ℤ) (α:ℝ):
  ‖aO iQ
   (fun k=> ((ZA k:ℝ):ℂ))
   b9 α‖ ≤(n:ℝ)*ZE n:=by
 have JX:0≤ZE (n:ℝ):=Zz n
 unfold aO
 calc
  ‖∑ k ∈ iQ,
    ((ZA k:ℝ):ℂ)*
      GoldbachChain.e ((b9:ℝ)*k*α)‖ ≤
    ∑ k ∈iQ,
      ‖((ZA k:ℝ):ℂ)*
       GoldbachChain.e ((b9:ℝ)*k*α)‖ :=
   norm_sum_le _ _
  _ ≤ ∑ _k∈iQ,ZE (n:ℝ):=by
   apply ZP
   intro k hk
   have hkn:=Z9.mp (wP hk)
   rw [YN,GoldbachChain.Nv,mul_one,
    Yk,Yq,
    abs_of_nonneg XH]
   exact XI.trans
    (YP (by exact_mod_cast hkn.1)
      (by exact_mod_cast hkn.2))
  _ =(iQ.card:ℝ)*ZE (n:ℝ):=by
   rw[YQ,XB]
  _ ≤(n:ℝ)*ZE (n:ℝ):=by
   apply mul_le_mul_of_nonneg_right _ JX
   have vE:=YV wP
   have alw:iQ.card≤n:=by simpa using vE
   exact_mod_cast alw
lemma l6
  (iQ:Finset ℕ) (n:ℕ)
  (wP:iQ⊆ZS 0 n)
  (b9:ℤ) (α:ℝ):
  ‖aO iQ
     (fun k=> ((ZA k:ℝ):ℂ))
     b9 α -
    aO (iQ.filter Z7)
     (fun k=> ((ZA k:ℝ):ℂ))
     b9 α‖ ≤
   (YZ n:ℝ)*(Yo 2 n+1)*ZE n:=by
 let c8:ℕ→ℂ:= fun k=>
  ((ZA k:ℝ):ℂ)*
    GoldbachChain.e ((b9:ℝ)*k*α)
 let Pt:Finset ℕ:=
  (iQ.filter fun k=> ¬ k.Prime).filter
    fun k=>ZA k≠0
 have IG :
   aO iQ
     (fun k=> ((ZA k:ℝ):ℂ))
     b9 α -
    aO (iQ.filter Z7)
     (fun k=> ((ZA k:ℝ):ℂ))
     b9 α=
    ∑ k∈iQ.filter (fun k=> ¬ k.Prime),c8 k:=by
  unfold aO
  dsimp[c8]
  rw[← Wr iQ Z7]
  ring
 have akd:
   (∑ k∈iQ.filter (fun k=> ¬ k.Prime),c8 k)=
     ∑ k∈Pt,c8 k:=by
  dsimp[Pt]
  conv_rhs=>rw[Zp]
  apply ZG rfl
  intro k hk
  split<;>rename_i h
  · rfl
  · dsimp[c8]
    have i6:ZA k=0:=
     Vq h
    simp[i6]
 have alx:Pt⊆IT n:=by
  intro k hk
  obtain ⟨amN,ai3⟩:=ZB.mp hk
  obtain ⟨hkw,ake⟩:=ZB.mp amN
  apply ZB.mpr
  exact ⟨wP hkw,ake,ai3⟩
 have JX:0≤ZE (n:ℝ):=Zz n
 rw[IG,akd]
 calc
  ‖∑ k∈Pt,c8 k‖ ≤∑ k∈Pt, ‖c8 k‖ :=
   norm_sum_le _ _
  _ ≤ ∑ _k∈Pt,ZE (n:ℝ):=by
   apply ZP
   intro k hk
   have hkn:=Z9.mp
    (ZB.mp (alx hk)).1
   dsimp[c8]
   rw [YN,GoldbachChain.Nv,mul_one,
    Yk,Yq,
    abs_of_nonneg XH]
   exact XI.trans
    (YP (by exact_mod_cast hkn.1)
      (by exact_mod_cast hkn.2))
  _ =(Pt.card:ℝ)*ZE (n:ℝ):=by
   rw[YQ,XB]
  _ ≤((IT n).card:ℝ)*
    ZE (n:ℝ):=by
   apply mul_le_mul_of_nonneg_right _ JX
   exact_mod_cast YV alx
  _ ≤ (YZ n:ℝ)*(Yo 2 n+1)*ZE n:=
   mul_le_mul_of_nonneg_right
    (PO n) JX
lemma J4
  (kd left center :Finset ℕ) (n:ℕ)
  (NX:kd⊆ZS 0 n)
  (i7:left⊆ZS 0 n)
  (dM:center⊆ZS 0 n)
  (Ho jq jC:ℤ) (α:ℝ):
  ‖aO kd
     (fun k=> ((ZA k:ℝ):ℂ))
     Ho α*
    aO left
     (fun k=> ((ZA k:ℝ):ℂ))
     jq α*
    aO center
     (fun k=> ((ZA k:ℝ):ℂ))
     jC α -
   aO (kd.filter Z7)
     (fun k=> ((ZA k:ℝ):ℂ))
     Ho α*
    aO (left.filter Z7)
     (fun k=> ((ZA k:ℝ):ℂ))
     jq α*
    aO (center.filter Z7)
     (fun k=> ((ZA k:ℝ):ℂ))
     jC α‖ ≤
   3 *((n:ℝ)*ZE n)^2*
    ((YZ n:ℝ)*(Yo 2 n+1)*ZE n):=by
 let c8:ℕ→ℂ:=
  fun k=> ((ZA k:ℝ):ℂ)
 let X:=aO kd c8 Ho α
 let Y:=aO left c8 jq α
 let Z:=aO center c8 jC α
 let x:=aO (kd.filter Z7)
  c8 Ho α
 let y:=aO (left.filter Z7)
  c8 jq α
 let z:=aO (center.filter Z7)
  c8 jC α
 let B:ℝ:=(n:ℝ)*ZE n
 let E:ℝ:=
  (YZ n:ℝ)*(Yo 2 n+1)*ZE n
 have hB:0≤B:=by
  dsimp[B]
  exact mul_nonneg (Yc _) (Zz n)
 have hE:0≤E:=by
  dsimp[E]
  positivity
 have hX: ‖X - x‖ ≤E:=
  l6
   kd n NX Ho α
 have hY: ‖Y - y‖ ≤E:=
  l6
   left n i7 jq α
 have hZ: ‖Z - z‖ ≤E:=
  l6
   center n dM jC α
 have aoq: ‖Y‖ ≤B:=
  j3
   left n i7 jq α
 have aor : ‖Z‖ ≤B:=
  j3
   center n dM jC α
 have aos: ‖x‖ ≤B:=
  j3
   (kd.filter Z7) n
   (fun k hk=>NX (Yr k hk))
   Ho α
 have aot: ‖y‖ ≤B:=
  j3
   (left.filter Z7) n
   (fun k hk=>i7 (Yr k hk))
   jq α
 change ‖X*Y*Z - x*y *z‖ ≤3*B^2*E
 have an1:
   X *Y*Z - x*y *z=
    (X - x)*Y*Z+x*(Y - y)*Z+x*y *(Z - z):=by
  ring
 rw[an1]
 calc
  ‖(X - x) * Y*Z+x*(Y - y)*Z+x*y *(Z - z)‖ ≤
    ‖(X - x)*Y*Z‖ + ‖x*(Y - y)*Z‖ +
     ‖x*y *(Z - z)‖ :=by
   calc
    _≤ ‖(X - x)*Y*Z+x*(Y - y)*Z‖ +
     ‖x*y *(Z - z)‖ :=norm_add_le _ _
    _ ≤(‖(X - x)*Y*Z‖ + ‖x*(Y - y)*Z‖)+
      ‖x*y *(Z - z)‖ :=by
     gcongr
     exact norm_add_le _ _
  _ ≤E*B*B+B*E*B+B*B*E:=by
   simp g7 [YN]
   gcongr
  _=3*B^2*E:=by ring
lemma oN
  (iQ:Finset ℕ) (b9:ℤ) (α:ℝ):
  aO iQ
    (fun k=> ((ZA k:ℝ):ℂ))
    b9 α=
   aO (iQ.filter fun k=> 0<k)
    (fun k=> ((ZA k:ℝ):ℂ))
    b9 α:=by
 unfold aO
 conv_rhs=>rw[Zp]
 apply ZG rfl
 intro k hk
 split<;>rename_i h
 · rfl
 · have ah3:k=0:=by omega
   subst k
   simp
lemma uL
  (iQ:Finset ℕ):
  (iQ.filter fun k=> 0<k).filter Z7=
    iQ.filter Z7:=by
 ext k
 simp g7 [ZB]
 constructor
 · rintro ⟨⟨hk,adH⟩,iJ⟩
   exact ⟨hk,iJ⟩
 · rintro ⟨hk,iJ⟩
   exact ⟨⟨hk,iJ.pos⟩,iJ⟩
def nT
  (bD dW d9 dY a d:ℕ)
  (eO eD g5 gI i9 g9:ℕ)
  (aP:ℤ) (β:ℝ):ℂ:=
 aO
   (((ZJ eO eD).filter
     fun n=>n % bD =dW).filter Z7)
   (fun n=> ((ZA n:ℝ):ℂ))
   1 ((aP:ℝ)/bD +β)*
  aO
   (((ZJ g5 gI).filter
     fun n=>n % bD =d9).filter Z7)
   (fun n=> ((ZA n:ℝ):ℂ))
   (a:ℤ) ((aP:ℝ)/bD +β)*
  aO
   (((ZJ i9 g9).filter
     fun n=>n % bD =dY).filter Z7)
   (fun n=> ((ZA n:ℝ):ℂ))
   (-2*(d:ℤ)) ((aP:ℝ)/bD +β)
lemma K_
  (bD dW d9 dY a d n:ℕ)
  (eO eD g5 gI i9 g9:ℕ)
  (rJ:eD ≤n)
  (tA:gI≤n)
  (rO:g9≤n)
  (aP:ℤ) (β:ℝ):
  ‖AR
    bD dW d9 dY a d
    eO eD g5 gI
    i9 g9 aP β -
   nT
    bD dW d9 dY a d
    eO eD g5 gI
    i9 g9 aP β‖ ≤
   3 *((n:ℝ)*ZE n)^2*
    ((YZ n:ℝ)*(Yo 2 n+1)*ZE n):=by
 let kd:=(ZJ eO eD).filter
  fun k=>k % bD =dW
 let left:=(ZJ g5 gI).filter
  fun k=>k % bD =d9
 let center :=(ZJ i9 g9).filter
  fun k=>k % bD =dY
 let α:ℝ:=(aP:ℝ)/bD +β
 have NX:
   (kd.filter fun k=> 0<k)⊆ZS 0 n:=by
  intro k hk
  obtain ⟨ai4,QF⟩:=ZB.mp hk
  obtain ⟨QG,aed⟩:=ZB.mp ai4
  exact Z9.mpr
   ⟨QF,(Vh (Zv.mp QG).2).trans
    rJ⟩
 have i7:
   (left.filter fun k=> 0<k)⊆ZS 0 n:=by
  intro k hk
  obtain ⟨aly,QF⟩:=ZB.mp hk
  obtain ⟨QG,aed⟩:=ZB.mp aly
  exact Z9.mpr
   ⟨QF,(Vh (Zv.mp QG).2).trans
    tA⟩
 have dM:
   (center.filter fun k=> 0<k)⊆ZS 0 n:=by
  intro k hk
  obtain ⟨ai5,QF⟩:=ZB.mp hk
  obtain ⟨QG,aed⟩:=ZB.mp ai5
  exact Z9.mpr
   ⟨QF,(Vh (Zv.mp QG).2).trans
    rO⟩
 have S5:=J4
  (kd.filter fun k=> 0<k)
  (left.filter fun k=> 0<k)
  (center.filter fun k=> 0<k)
  n NX i7 dM 1 (a:ℤ) (-2*(d:ℤ)) α
 rw [uL,
  uL,
  uL]at S5
 rw [← oN kd 1 α,
  ← oN left (a:ℤ) α,
  ← oN
    center (-2*(d:ℤ)) α]at S5
 exact S5
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
lemma Fo
  (kd left center :Finset ℕ) (n:ℕ)
  (NX:kd⊆ZS 0 n)
  (i7:left⊆ZC n)
  (dM:center⊆ZC n)
  (jq jC:ℤ)
  (Dh:jq≠0)
  (PW:jC≠0)
  (l8:Set ℝ)
  (Gb:MeasurableSet l8)
  (q9:l8⊆ZR (0:ℝ) 1):
  ‖(∫ α in l8,
    aO kd
     (fun k=> ((ZA k:ℝ):ℂ))
     1 α*
    aO left
     (fun k=> ((ZA k:ℝ):ℂ))
     jq α*
    aO center
     (fun k=> ((ZA k:ℝ):ℂ))
     jC α) -
   (∫ α in l8,
     aO (kd.filter Z7)
      (fun k=> ((ZA k:ℝ):ℂ))
      1 α*
     aO left
      (fun k=> ((ZA k:ℝ):ℂ))
      jq α*
     aO center
      (fun k=> ((ZA k:ℝ):ℂ))
      jC α)‖ ≤
   d5 n:=by
 let c8:ℕ→ℂ:=
  fun k=> ((ZA k:ℝ):ℂ)
 let first:ℝ→ℂ:= fun α=>
  aO kd c8 1 α -
   aO (kd.filter Z7) c8 1 α
 let jh:ℝ→ℂ:= fun α=>
  aO left c8 jq α
 let jQ:ℝ→ℂ:= fun α=>
  aO center c8 jC α
 let bound:ℝ:=
  (YZ n:ℝ)*(Yo 2 n+1)*ZE n
 have kB:Continuous first:=by
  dsimp[first,aO,c8]
  unfold GoldbachChain.e
  fun_prop
 have kD:Continuous jh:=by
  dsimp[jh,aO,c8]
  unfold GoldbachChain.e
  fun_prop
 have L9:Continuous jQ:=by
  dsimp[jQ,aO,c8]
  unfold GoldbachChain.e
  fun_prop
 have oX:0≤bound:=by
  dsimp[bound]
  exact mul_nonneg
   (mul_nonneg (by positivity) (by positivity))
   (Zz n)
 have adK:∀ α∈l8, ‖first α‖ ≤bound:=by
  intro α oK
  exact l6
   kd n NX 1 α
 have OT:=q8
  first jh jQ kB kD L9 l8 Gb q9
  bound oX adK
 have Pk:
   (∫ α in (0:ℝ)..1, ‖jh α‖ ^2)≤
     (n:ℝ)*ZE n^2:=
  nQ
   left n i7 jq Dh
 have aep:
   (∫ α in (0:ℝ)..1, ‖jQ α‖ ^2)≤
     (n:ℝ)*ZE n^2:=
  nQ
   center n dM jC PW
 have M8:Continuous (fun α=>
   aO kd c8 1 α*
    jh α*jQ α):=by
  dsimp[jh,jQ,aO,c8]
  unfold GoldbachChain.e
  fun_prop
 have iJ:Continuous (fun α=>
   aO (kd.filter Z7) c8 1 α*
    jh α*jQ α):=by
  dsimp[jh,jQ,aO,c8]
  unfold GoldbachChain.e
  fun_prop
 have P9 :
   (∫ α in l8,
     aO kd c8 1 α*
      jh α*jQ α) -
   (∫ α in l8,
     aO (kd.filter Z7) c8 1 α*
      jh α*jQ α)=
     ∫ α in l8,first α*jh α*jQ α:=by
  rw [← W8
   (M8.integrableOn_Ioc.mono_set q9)
   (iJ.integrableOn_Ioc.mono_set q9)]
  apply setIntegral_congr_fun Gb
  intro α oK
  dsimp[first]
  ring
 change
  ‖(∫ α in l8,
    aO kd c8 1 α*
     jh α*jQ α) -
   (∫ α in l8,
     aO (kd.filter Z7) c8 1 α*
      jh α*jQ α)‖ ≤_
 rw[P9]
 calc
  ‖∫ α in l8,first α*jh α*jQ α‖ ≤
   bound/2*
    ((∫ α in (0:ℝ)..1, ‖jh α‖ ^2)+
          (∫ α in (0:ℝ)..1, ‖jQ α‖ ^2)):= OT
  _ ≤ bound/2*
    ((n:ℝ)*ZE n^2+
          (n:ℝ)*ZE n^2):=by
   exact mul_le_mul_of_nonneg_left
    (add_le_add Pk aep) (by positivity)
  _ ≤ d5 n :=by
   dsimp[bound,d5]
   have JX:0≤ZE (n:ℝ):=Zz n
   nlinarith[mul_nonneg (show (0:ℝ)≤(n:ℝ) by positivity)
    (mul_nonneg (show (0:ℝ)≤(YZ n:ℝ) by positivity)
      (mul_nonneg (show (0:ℝ)≤(Yo 2 n:ℝ)+1 by positivity)
          (show (0:ℝ)≤ZE (n:ℝ)^3 by positivity)))]
lemma x7
  (kd left center :ℕ→Finset ℕ)
  (NX:∀ n,kd n⊆ZS 0 n)
  (i7:∀ n,left n⊆ZC n)
  (dM:∀ n,center n⊆ZC n)
  (jq jC:ℤ)
  (Dh:jq≠0)
  (PW:jC≠0)
  (l8:ℕ→ Set ℝ)
  (Gb:∀ n,MeasurableSet (l8 n))
  (q9:∀ n,l8 n⊆ZR (0:ℝ) 1):
  Tendsto
   (fun n : ℕ=>
    ‖(∫ α in l8 n,
         aO (kd n)
          (fun k=> ((ZA k:ℝ):ℂ))
          1 α*
         aO (left n)
          (fun k=> ((ZA k:ℝ):ℂ))
          jq α*
         aO (center n)
          (fun k=> ((ZA k:ℝ):ℂ))
          jC α) -
     (∫ α in l8 n,
         aO ((kd n).filter Z7)
          (fun k=> ((ZA k:ℝ):ℂ))
          1 α*
         aO (left n)
          (fun k=> ((ZA k:ℝ):ℂ))
          jq α*
         aO (center n)
          (fun k=> ((ZA k:ℝ):ℂ))
          jC α)‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 apply Zq
  (Eventually.of_forall (fun n=>by positivity))
  _ Gh
 exact Eventually.of_forall fun n=>
  div_le_div_of_nonneg_right
   (Fo
     (kd n) (left n) (center n) n
     (NX n) (i7 n) (dM n)
     jq jC
     Dh PW
     (l8 n) (Gb n) (q9 n))
   (Yb _)
lemma tO (hOMAStop2:_root_.Oq)
  (bD residue:ℕ) (f9:0<bD)
  (lower upper :ℕ→ℕ)
  (QD:∀ n,lower n≤upper n)
  (jR:∀ n,upper n≤n)
  (κ:ℝ) (tD:0<κ)
  (j5:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ))
  (left center :ℕ→Finset ℕ)
  (i7:∀ n,left n⊆ZC n)
  (dM:∀ n,center n⊆ZC n)
  (a d:ℕ) (ha:0<a) (hd:0<d):
  Tendsto
   (fun n : ℕ=>
    ‖∫ α in gW bD
         (aE n)
         (b7 lower n),
     aO
         (((ZS (lower n) (upper n)).filter
           fun m=>m % bD =residue % bD).filter Z7)
         (fun m=> ((ZA m:ℝ):ℂ))
         1 α*
     aO (left n)
         (fun m=> ((ZA m:ℝ):ℂ))
         (a:ℤ) α*
     aO (center n)
         (fun m=> ((ZA m:ℝ):ℂ))
         (-2*(d:ℤ)) α‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 let kd:ℕ→Finset ℕ:= fun n=>
  (ZS (lower n) (upper n)).filter
    fun m=>m % bD =residue % bD
 let l8:ℕ→ Set ℝ:= fun n=>
  gW bD
   (aE n)
   (b7 lower n)
 let c8:ℕ→ℂ:=
  fun m=> ((ZA m:ℝ):ℂ)
 have NX:∀ n,kd n⊆ZS 0 n:=by
  intro n m hm
  obtain ⟨akf,_⟩:=ZB.mp hm
  obtain ⟨aou,akg⟩:=Z9.mp akf
  exact Z9.mpr ⟨by omega,akg.trans (jR n)⟩
 have akh:(a:ℤ)≠0:=by exact_mod_cast ha.ne'
 have aki:(-2*(d:ℤ))≠0:=by
  have:(d:ℤ)≠0:=by exact_mod_cast hd.ne'
  exact mul_ne_zero (by norm_num) this
 have M8:=
  (y8 (hOMAStop2:=hOMAStop2))
    bD residue f9 lower upper QD jR
    κ tD j5 left center i7 dM a d ha hd
 have KB :=
  x7
   kd left center NX i7 dM
   (a:ℤ) (-2*(d:ℤ)) akh aki l8
   (fun n=>v9
     bD (aE n)
      (b7 lower n))
   (fun n=>Zu)
 have v7 : Tendsto
   (fun n : ℕ =>
    ‖∫ α in l8 n,
         aO (kd n) c8 1 α*
          aO (left n) c8 (a:ℤ) α*
          aO (center n) c8
            (-2*(d:ℤ)) α‖ /(n:ℝ)^2+
    ‖(∫ α in l8 n,
         aO (kd n) c8 1 α*
          aO (left n) c8 (a:ℤ) α*
          aO (center n) c8
            (-2*(d:ℤ)) α) -
     (∫ α in l8 n,
         aO ((kd n).filter Z7)
          c8 1 α*
          aO (left n) c8 (a:ℤ) α*
          aO (center n) c8
            (-2*(d:ℤ)) α)‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
  simpa[kd,l8,c8] using M8.add KB
 apply Zq
  (Eventually.of_forall (fun n=>by positivity)) _ v7
 exact Eventually.of_forall fun n=>by
  let Q9:ℂ:= ∫ α in l8 n,
   aO (kd n) c8 1 α*
    aO (left n) c8 (a:ℤ) α*
    aO (center n) c8 (-2*(d:ℤ)) α
  let zK:ℂ:= ∫ α in l8 n,
   aO ((kd n).filter Z7) c8 1 α*
    aO (left n) c8 (a:ℤ) α*
    aO (center n) c8 (-2*(d:ℤ)) α
  have abC: ‖zK‖ ≤ ‖Q9‖ + ‖Q9 - zK‖ :=by
   calc
    ‖zK‖ = ‖Q9 - (Q9 - zK)‖ :=by ring_nf
    _≤ ‖Q9‖ + ‖Q9 - zK‖ :=norm_sub_le _ _
  change ‖zK‖ /(n:ℝ)^2≤
   ‖Q9‖ /(n:ℝ)^2+ ‖Q9 - zK‖ /(n:ℝ)^2
  rw[← add_div]
  exact div_le_div_of_nonneg_right abC (Yb _)
lemma Mt
  (S:Finset ℕ) (b:ℕ→ℕ) (n a:ℕ) (ha:0<a):
  f8 S b n a⊆ZC n:=by
 intro q hq
 obtain ⟨_,iJ,_,oX,_⟩:=ZB.mp hq
 have agZ:q≤a*q:=U9 q ha
 have jY:0<a*q:=YW ha iJ.pos
 exact ZI.mpr (by omega)
lemma La
  (S:Finset ℕ) (b:ℕ→ℕ) (n d:ℕ) (hd:0<d):
  fq S b n d⊆ZC n:=by
 intro q hq
 obtain ⟨_,iJ,_,oX,_⟩:=ZB.mp hq
 have lT:0<2*d:=YW (by norm_num) hd
 have agZ:q≤(2*d)*q:=
  U9 q lT
 have jY:0< (2*d)*q:=
  YW lT iJ.pos
 exact ZI.mpr (by omega)
lemma Nb
  (τ ell:ℝ) (n:ℕ)
  (lC:0≤τ) (j6:0≤ell)
  (jL:τ+ell< (1:ℝ)):
  ZU ((τ+ell)*(n:ℝ))≤n:=by
 have sK:0≤(τ+ell)*(n:ℝ):=by positivity
 have Nz:=Vg sK
 have jR:(τ+ell)*(n:ℝ)≤(n:ℝ):=by
  nlinarith[show (0:ℝ)≤(n:ℝ) by positivity]
 exact_mod_cast Nz.trans jR
lemma lD
  (τ:ℝ) (lC:0<τ):
  ∀ᶠ n:ℕ in atTop,
   (τ/2)*(n:ℝ)≤(ZU (τ*(n:ℝ)):ℝ):=by
 filter_upwards
  [(tendsto_atTop.1 (YA (R:=ℝ))
   (2/τ))] with n hn
 have qJ:2≤τ*(n:ℝ):=by
  have h:=(Y4 lC).mp hn
  nlinarith
 have Nz:=W0 (τ*(n:ℝ))
 nlinarith
lemma zO (hOMAStop2:_root_.Oq)
  (S:Finset ℕ) (b:ℕ→ℕ)
  (J residue a d:ℕ) (τ ell:ℝ)
  (jM:residue∈fD S b J)
  (ha:0<a) (hd:0<d)
  (lC:0<τ) (j6:0<ell)
  (jL:τ+ell< (1:ℝ)/10):
  Tendsto
   (fun n : ℕ =>
    ‖∫ α in gW (∏ s∈S,s)
         (aE n)
         (b7
            (fun m=>ZU (τ*(m:ℝ))) n),
     dV
         S b n J residue a d τ ell α‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 classical
 let W:=∏ s∈S,s
 let lower :ℕ→ℕ:= fun n=>ZU (τ*(n:ℝ))
 let upper :ℕ→ℕ:= fun n=>ZU ((τ+ell)*(n:ℝ))
 let left:ℕ→Finset ℕ:= fun n=>
  f8 S b n a
 let center :ℕ→Finset ℕ:= fun n=>
  fq S b n d
 have RK:residue<W:=
  ZI.mp (ZB.mp jM).1
 have hW:0<W:=by omega
 have QD:∀ n,lower n≤upper n:=by
  intro n
  apply W2
  nlinarith[show (0:ℝ)≤(n:ℝ) by positivity]
 have jR:∀ n,upper n≤n:=by
  intro n
  exact Nb
   τ ell n lC.le j6.le (by nlinarith)
 have i7:∀ n,left n⊆ZC n:=
  fun n=>Mt S b n a ha
 have dM:∀ n,center n⊆ZC n:=
  fun n=>La S b n d hd
 have Gb:=
  (tO (hOMAStop2:=hOMAStop2))
    W residue hW lower upper QD jR
    (τ/2) (by positivity)
    (lD τ lC)
    left center i7 dM a d ha hd
 have wP (n:ℕ):=
  Dj
   S b n J residue τ ell jM
 simpa g7 [W,lower,upper,left,center,
  Zo RK,
  dV,wP] using Gb
def w9
  (S:Finset ℕ) (τ:ℝ) (n:ℕ):Set ℝ:=
 gW (∏ s∈S,s)
  (aE n)
  (b7
    (fun m=>ZU (τ*(m:ℝ))) n)
def nU
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue:ℕ) (τ ell:ℝ):ℝ:=
 ∑ a ∈ (∏ s∈S,s).divisors,
  ∑ d ∈(∏ s∈S,s).divisors,
   (∫ α in w9 S τ n,
     dV S b n J residue a d τ ell α).re
lemma zP (hOMAStop2:_root_.Oq)
  (S:Finset ℕ) (b:ℕ→ℕ)
  (J residue:ℕ) (τ ell:ℝ)
  (jM:residue∈fD S b J)
  (lC:0<τ) (j6:0<ell)
  (jL:τ+ell< (1:ℝ)/10):
  Tendsto
   (fun n:ℕ=>
    |nU
     S b n J residue τ ell| /(n:ℝ)^2)
   atTop (nhds 0):=by
 classical
 let W:=∏ s∈S,s
 have hW:0<W:=by
  have Pq:=ZI.mp
   (ZB.mp jM).1
  omega
 have gX (a:ℕ) (ha:a∈W.divisors):0<a:=
  Za (Zi.mp ha).1 hW
 let I:ℕ→ℕ→ℕ→ℂ:= fun n a d=>
  ∫ α in w9 S τ n,
   dV S b n J residue a d τ ell α
 have E3 (a:ℕ) (ha:a∈W.divisors)
   (d:ℕ) (hd:d∈W.divisors):
   Tendsto (fun n:ℕ=> ‖I n a d‖ /(n:ℝ)^2)
    atTop (nhds 0):=by
  exact (zO (hOMAStop2:=hOMAStop2))
   S b J residue a d τ ell jM
   (gX a ha) (gX d hd) lC j6 jL
 have L7 (a:ℕ) (ha:a∈W.divisors):
   Tendsto
    (fun n:ℕ=>
     ∑ d∈W.divisors, ‖I n a d‖ /(n:ℝ)^2)
    atTop (nhds 0):=by
  simpa using tendsto_finsetSum
   (f:= fun d n=> ‖I n a d‖ /(n:ℝ)^2)
   (a:= fun _=> (0:ℝ)) W.divisors (E3 a ha)
 have v7 :
   Tendsto
    (fun n:ℕ=>
     ∑ a∈W.divisors,∑ d∈W.divisors,
      ‖I n a d‖ /(n:ℝ)^2)
    atTop (nhds 0):=by
  simpa using tendsto_finsetSum
   (f := fun a n=>
     ∑ d∈W.divisors, ‖I n a d‖ /(n:ℝ)^2)
   (a:= fun _=> (0:ℝ)) W.divisors L7
 apply Zq
  (Eventually.of_forall (fun n=>by positivity)) _ v7
 exact Eventually.of_forall fun n=>by
  have kB:
    |∑ a∈W.divisors,∑ d∈W.divisors,(I n a d).re| ≤
     ∑ a∈W.divisors, |∑ d∈W.divisors,(I n a d).re| :=
   YU
    (fun a=> ∑ d∈W.divisors,(I n a d).re) W.divisors
  have kD:
    (∑ a∈W.divisors, |∑ d∈W.divisors,(I n a d).re|)≤
      ∑ a∈W.divisors,∑ d∈W.divisors, |(I n a d).re| :=by
   apply ZP
   intro a ha
   exact YU
    (fun d=> (I n a d).re) W.divisors
  have L9:
    (∑ a∈W.divisors,∑ d∈W.divisors, |(I n a d).re|)≤
      ∑ a∈W.divisors,∑ d∈W.divisors, ‖I n a d‖ :=by
   apply ZP
   intro a ha
   apply ZP
   intro d hd
   exact Xk (I n a d)
  have aaM:=kB.trans (kD.trans L9)
  change
   |∑ a ∈W.divisors,∑ d∈W.divisors,(I n a d).re| /
     (n:ℝ)^2≤
    ∑ a∈W.divisors,∑ d∈W.divisors,
     ‖I n a d‖ /(n:ℝ)^2
  calc
   _ ≤ (∑ a∈W.divisors,∑ d∈W.divisors, ‖I n a d‖)/
     (n:ℝ)^2:=
    div_le_div_of_nonneg_right aaM (Yb _)
   _ =_:=by
    simp_rw[Yt]
def o9
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue:ℕ) (τ ell:ℝ):ℝ:=
 ∑ a ∈ (∏ s∈S,s).divisors,
  ∑ d ∈ (∏ s∈S,s).divisors,
   (∫ α in ZR (0:ℝ) 1 \
      w9 S τ n,
     dV S b n J residue a d τ ell α).re
lemma x8
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue:ℕ) (τ ell:ℝ)
  (lC:0≤τ) (j6:0≤ell):
  jT S b n J τ ell residue=
   o9
    S b n J residue τ ell+
   nU
    S b n J residue τ ell:=by
 exact xZ
  S b n J residue
  (aE n)
  (b7
    (fun m=>ZU (τ*(m:ℝ))) n)
  τ ell lC j6
def m7 : Prop :=
 ∃ c : ℝ, 0 < c ∧
  ∀ (S : Finset ℕ) (b:ℕ→ℕ) (J:ℕ) (τ ell:ℝ),
   (∀ s∈S,s.Prime∧3<s∧J<s∧b s % s≠0)→
   0 < τ → 0 <ell→τ+ell<1/10→
     ∀ᶠ n : ℕ in Xn,
      ∀ residue∈fD S b J,
           c * d8 S b residue *
             ell*(n:ℝ)^2≤
            o9
             S b n J residue τ ell
lemma s4 (hOMAStop2:_root_.Oq)
  (sO:m7):
  qC:=by
 classical
 obtain ⟨c,hc,sO⟩:=sO
 refine ⟨c /2,by positivity,?_⟩
 intro S b J τ ell aV lC j6 jL
 have Gb :
   ∀ᶠ n : ℕ in atTop,
       ∀ residue∈fD S b J,
        |nU
         S b n J residue τ ell| /(n:ℝ)^2<
         (c /2)*d8 S b residue *ell:=by
  apply (XL
   (fD S b J)).mpr
  intro residue jM
  apply (tendsto_order.1
   ((zP (hOMAStop2:=hOMAStop2))
       S b J residue τ ell jM lC j6 jL)).2
  have Ov:0<d8 S b residue:=
   wS S b residue
       (fun s hs=> (aV s hs).2.1)
  positivity
 filter_upwards
  [sO S b J τ ell aV lC j6 jL,
   Gb,eventually_ge_atTop 1] with n akj akk hn
 intro residue jM
 have Ru:0< (n:ℝ):=by exact_mod_cast hn
 have KB:=akk residue jM
 have aov :
   |nU
       S b n J residue τ ell| <
        ((c /2)*d8
          S b residue *ell)*(n:ℝ)^2:=
  (div_lt_iff₀ (UK Ru)).mp KB
 rw [x8
  S b n J residue τ ell lC.le j6.le]
 have aa3:=akj residue jM
 have Rw:=
  neg_abs_le (nU
   S b n J residue τ ell)
 nlinarith
end Erdos689
end
section
open Finset
namespace Erdos689
def jW (p:ℕ):ℝ:=
 (p:ℝ)*((p:ℝ) - 2)/((p:ℝ) - 1)^2
lemma qK
  (p:ℕ) (hp:1<p):
  jW p=
   1 - 1/((p:ℝ) - 1)^2:=by
 have q5:(1:ℝ)<p:=by exact_mod_cast hp
 have bU:(p:ℝ) - 1≠0:=by linarith
 unfold jW
 field_simp
 ring
lemma I7
  (T:Finset ℕ) (qJ:∀ p∈T,2<p):
  (1/2:ℝ)≤∏ p∈T,jW p:=by
 classical
 let ab2:=T.image fun p=>p - 1
 have ai6:∀ j∈ab2,2≤j:=by
  intro j hj
  obtain ⟨p,hp,rfl⟩:=Ze.mp hj
  have h:=qJ p hp
  omega
 have Pe:=E9 ab2 ai6
 have Qu:
   Uq (fun p:ℕ=>p - 1) (↑T:Set ℕ):=by
  intro p hp q hq nD
  change p - 1=q - 1 at nD
  have hp':=qJ p (YD.mp hp)
  have Ky:=qJ q (YD.mp hq)
  omega
 have jY:
   (∏ j∈ab2,(1 - 1/(j:ℝ)^2))=
     ∏ p∈T,jW p:=by
  dsimp[ab2]
  rw[VG Qu]
  apply YM rfl
  intro p hp
  rw [qK
   p (by have:=qJ p hp; omega)]
  have o7:((p - 1:ℕ):ℝ)=(p:ℝ) - 1:=by
   rw[Y0 (by have:=qJ p hp; omega)]
   norm_num
  rw[o7]
 exact jY▸Pe
end Erdos689
end
section
open Finset
namespace Erdos689
def jc
  (bD:ℕ) (b9:ℤ):ℂ:=
 ∑ r ∈(ZC bD).filter
   (fun r=>ZQ r bD =1),
  GoldbachChain.e ((b9:ℝ)*r/bD)
lemma kF
  (bD:ℕ) (b9:ℤ)
  (f9:0<bD)
  (qH:YK b9 bD =1):
  jc bD b9=
   (ZF bD:ℂ):=by
 exact GoldbachChain.MinorArc.P7
  b9 bD f9 qH
lemma mC
  (b9 bD:ℕ)
  (qH:ZD b9 bD):
  YK (b9:ℤ) bD =1:=by
 simpa[ZD] using qH
lemma Nc
  (b9 bD:ℕ)
  (qH:ZD b9 bD):
  YK (-(b9:ℤ)) bD =1:=by
 simpa using mC
  b9 bD qH
def d6
  (p a d h:ℕ):ℂ:=
 jc p (h:ℤ)*
  jc p ((a*h:ℕ):ℤ)*
  jc p (-(2*d*h:ℕ):ℤ)
end Erdos689
end
section
open Finset
namespace Erdos689
lemma wT
  (bD:ℕ):
  ((ZC bD).filter
    (fun h=>ZQ h bD =1)).card=
      ZT bD:=by
 rw[UA]
 congr 1
 ext h
 simp[ZD,WG]
lemma Gk
  (bD a d h:ℕ)
  (f9:0<bD)
  (s5:ZD bD (2*a*d))
  (qH:ZD h bD):
  d6 bD a d h=
   (ZF bD:ℂ)^3:=by
 have afa:ZD a bD:=by
  apply s5.symm.coprime_dvd_left
  refine ⟨2*d,?_⟩
  ring
 have afb:ZD (2*d) bD:=by
  apply s5.symm.coprime_dvd_left
  refine ⟨a,?_⟩
  ring
 have hah:ZD (a*h) bD:=afa.mul_left qH
 have hdh:ZD (2*d*h) bD:=
  afb.mul_left qH
 unfold d6
 rw [kF
   bD (h:ℤ) f9
    (mC h bD qH),
  kF
   bD ((a*h:ℕ):ℤ) f9
    (mC (a*h) bD hah),
  kF
   bD (-(2*d*h:ℕ):ℤ) f9
    (Nc
      (2*d*h) bD hdh)]
 ring
lemma N7
  (bD a d:ℕ)
  (f9:0<bD)
  (s5:ZD bD (2*a*d)):
  (∑ h ∈ (ZC bD).filter
     (fun h=>ZQ h bD =1),
    d6 bD a d h)=
     (ZT bD:ℂ)*
      (ZF bD:ℂ)^3:=by
 calc
  (∑ h ∈ (ZC bD).filter
     (fun h=>ZQ h bD =1),
    d6 bD a d h)=
     ∑ _h ∈(ZC bD).filter
       (fun h=>ZQ h bD =1),
      (ZF bD:ℂ)^3:=by
    apply ZG rfl
    intro h hh
    exact Gk
     bD a d h f9 s5 (ZB.mp hh).2
  _ = (ZT bD:ℂ)*
     (ZF bD:ℂ)^3:=by
    rw [YQ,XB,
     wT bD]
lemma D7
  (bD:ℕ):
  (ZF bD:ℂ)^3=
   (ZF bD:ℂ):=by
 obtain i6 | nF | Mv:=
  WU bD
 · rw[i6]
   norm_num
 · rw[nF]
   norm_num
 · rw[Mv]
   norm_num
lemma Jx
  (bD a d:ℕ)
  (f9:0<bD)
  (s5:ZD bD (2*a*d)):
  (∑ h ∈(ZC bD).filter
     (fun h=>ZQ h bD =1),
    d6 bD a d h)/
     (ZT bD:ℂ)^3=
    (ZF bD:ℂ)/
     (ZT bD:ℂ)^2:=by
 rw [N7
  bD a d f9 s5,
  D7 bD]
 have Q7:(ZT bD:ℂ)≠0:=by
  exact_mod_cast (Y9.mpr f9).ne'
 field_simp
def k4:
  ArithmeticFunction ℝ:=
 ⟨fun bD =>
  (ZF bD:ℝ)/
   (ZT bD:ℝ)^2,by simp⟩
lemma j7
 (bD:ℕ):
 k4 bD =
  (ZF bD:ℝ)/
   (ZT bD:ℝ)^2:=rfl
lemma DJ:
  k4.IsMultiplicative:=by
 refine ⟨?_,?_⟩
 · simp[j7]
 · intro left right cP
   simp g7 [j7]
   rw [Y5.2 cP,
    WA cP]
   push_cast
   rw[mul_pow,mul_div_mul_comm]
lemma Lb
  (p:ℕ) (hp:p.Prime):
  k4 p=
   -(1:ℝ)/((p:ℝ) - 1)^2:=by
 rw [j7,
  XE hp,
  Xq hp]
 push_cast[Y0 hp.one_le]
 ring
end Erdos689
end
section
open Filter Finset
open scoped Topology
namespace Erdos689
lemma Lc
  (bD:ℕ):
  GoldbachChain.MajorArcMainTerm.K7 bD 1=
   ZF bD:=by
 rcases WM bD with rfl | f9
 · simp[GoldbachChain.MajorArcMainTerm.K7]
 · have adI:
     jc bD (1:ℤ)=
      GoldbachChain.MajorArcMainTerm.Pa bD 1:=by
    unfold jc
     GoldbachChain.MajorArcMainTerm.Pa
    simp
   have AN:=kF
    bD 1 f9 (by simp)
   rw [adI,
    GoldbachChain.MajorArcMainTerm.OE
     bD 1 f9]at AN
   exact_mod_cast AN
lemma I8
  (bD:ℕ):
  k4 bD =
   GoldbachChain.MajorArcMainTerm.aeZ 1 bD:=by
 rw [j7,
  GoldbachChain.MajorArcMainTerm.aby,
  Lc bD]
 obtain i6 | nF | Mv:=
  WU bD
 · rw[i6]
   norm_num
 · rw[nF]
   norm_num
 · rw[Mv]
   norm_num
lemma Dk:
  Summable (fun bD:ℕ=>
   ‖k4 bD‖):=by
 simpa g7 [I8] using
  GoldbachChain.MajorArcMainTerm.acQ 1 (by norm_num)
def aY
  (cw:ℕ):ArithmeticFunction ℝ:=
 ⟨fun bD =>if ZD bD cw then
  k4 bD else 0,by
       simp⟩
lemma jA
 (cw bD:ℕ):
 aY cw bD =
  if ZD bD cw then
   k4 bD else 0:=rfl
lemma qL
  (cw:ℕ):
  (aY cw).IsMultiplicative:=by
 refine ⟨?_,?_⟩
 · simp[jA,
    j7]
 · intro left right cP
   simp g7 [jA,
    UZ]
   by_cases i7:ZD left cw<;>
    by_cases jS:ZD right cw
   · rw [if_pos ⟨i7,jS⟩,if_pos i7,if_pos jS]
     exact DJ.2
      cP
   · rw [if_neg (by tauto),if_pos i7,if_neg jS,
      mul_zero]
   · rw [if_neg (by tauto),if_neg i7,if_pos jS,
      zero_mul]
   · rw [if_neg (by tauto),if_neg i7,if_neg jS,
      zero_mul]
lemma jU
  (cw:ℕ):
  Summable (fun bD:ℕ=>
   ‖aY cw bD‖):=by
 apply V0
  (fun bD =>norm_nonneg
    (aY cw bD))
  _ Dk
 intro bD
 rw[jA]
 split<;>simp
lemma Cc
  (cw p exponent:ℕ)
  (hp:p.Prime) (ano:2≤exponent):
  aY cw
   (p^exponent)=0:=by
 rw[jA]
 split
 · rw [j7,
    Xj]
   · norm_num
   · rw[Nat.squarefree_pow_iff hp.ne_one (by omega)]
     rintro ⟨_,nF⟩
     omega
 · rfl
lemma Jy
  (cw p:ℕ) (hp:p.Prime):
  (∑' exponent:ℕ,
   aY cw
    (p^exponent))=
   1+aY cw p:=by
 have aV:∀ exponent∉({0,1}:Finset ℕ),
   aY cw
    (p^exponent)=0:=by
  intro exponent hnot
  simp g7 [XS,Finset.mem_singleton]at hnot
  push Not at hnot
  exact Cc
   cw p exponent hp (by omega)
 rw [tsum_eq_sum aV,Finset.sum_pair (by norm_num),
  pow_zero,pow_one,
  (qL cw).1]
lemma D8
  (cw p:ℕ) (hp:p.Prime):
  1 + aY cw p=
   if ZD p cw then
    jW p else 1:=by
 rw[jA]
 split
 · rw [Lb p hp,
    qK
     p hp.one_lt]
   ring
 · ring
lemma w_
  (cw:ℕ) (QH:2∣cw)
  (Z_:Finset Xy):
  (1 / 2 :ℝ)≤
   ∏ p ∈Z_,
    (1 +aY cw
      (p:ℕ)):=by
 classical
 let ac2:Finset Xy:=
  Z_.filter fun p=>ZD (p:ℕ) cw
 let abm:Finset ℕ:=
  ac2.image fun p:Xy=> (p:ℕ)
 have PX :
   (∏ p ∈Z_,
     (1 +aY cw
       (p:ℕ)))=
     ∏ p∈ac2,jW (p:ℕ):=by
  calc
   (∏ p ∈ Z_,
     (1 + aY cw
       (p:ℕ)))=
       ∏ p∈Z_,if ZD (p:ℕ) cw then
        jW (p:ℕ) else 1:=by
       apply YM rfl
       intro p hp
       exact D8
        cw (p:ℕ) p.2
   _ = ∏ p ∈ac2,
     jW (p:ℕ):=by
     exact (TJ
      (fun p:Xy=>ZD (p:ℕ) cw)
      (fun p:Xy=>jW
       (p:ℕ))).symm
 have Dl:
   (∏ p∈ac2,jW (p:ℕ))=
     ∏ p∈abm,jW p:=by
  dsimp[abm]
  rw[VG]
  intro p hp q hq n3
  exact Sb n3
 rw[PX,Dl]
 apply I7
 intro p hp
 obtain ⟨q,hq,n3⟩:=Ze.mp hp
 have Q8:=q.2
 have ah4:ZD (q:ℕ) cw:=
  (ZB.mp hq).2
 have aoW:(q:ℕ)≠2:=by
  intro oO
  have akl:ZD 2 cw:=by
   simpa[oO] using ah4
  have nF:cw.gcd 2=1:=akl.symm
  have aow:cw.gcd 2=2:=SP QH
  omega
 have aoX:=Q8.two_le
 omega
lemma D9
  (cw:ℕ) (QH:2∣cw):
  (1 / 2:ℝ)≤
   ∑' bD:ℕ,
    aY cw bD:=by
 have jY :
   HasProd (fun p:Xy=>
     1 +aY cw
      (p:ℕ))
    (∑' bD:ℕ,
     aY cw bD):=by
  have alz:=
   VR
    (qL cw)
    (jU cw)
  have Ov :
    (fun p :Xy=>
      ∑' exponent:ℕ,
       aY cw
          ((p:ℕ)^exponent))=
      (fun p:Xy=>
       1 +aY cw
          (p:ℕ)):=by
   funext p
   exact Jy
    cw (p:ℕ) p.2
  rwa[Ov]at alz
 exact ge_of_tendsto jY
  (Filter.Eventually.of_forall fun Z_=>
    w_
     cw QH Z_)
lemma lW
  (cw:ℕ):
  Tendsto
   (fun bF:ℕ=>
    ∑ bD∈ZM 1 bF,
     aY cw bD)
   atTop
   (nhds (∑' bD:ℕ,
     aY cw bD)):=by
 have Ea:
   Summable (fun bD:ℕ=>
    aY cw bD):=
  summable_norm_iff.mp
   (jU cw)
 have Pq:=
  Ea.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
 change Tendsto
  (fun bF:ℕ=>
   ∑ bD∈ZC (bF+1),
    aY cw bD)
  atTop
  (nhds (∑' bD:ℕ,
    aY cw bD)) at Pq
 have ag5 :
   (fun bF:ℕ=>
     ∑ bD∈ZC (bF+1),
      aY cw bD)=
     (fun bF:ℕ=>
      ∑ bD∈ZM 1 bF,
         aY cw bD):=by
  funext bF
  have akm:ZC (bF+1)=
    insert 0 (ZM 1 bF):=by
   ext bD
   simp g7 [ZI,XS,ZK]
   omega
  rw[akm,VF (by simp)]
  simp
 rw[ag5]at Pq
 exact Pq
lemma vV
  (cw:ℕ) (QH:2∣cw):
  ∀ᶠ bF :ℕ in atTop,
   (1 / 4:ℝ)≤
    ∑ bD∈ZM 1 bF,
     aY cw bD:=by
 have alA:=
  lW
   cw
 have gX :
   (1 / 4:ℝ)<
    ∑' bD:ℕ,
     aY cw bD:=
  lt_of_lt_of_le (by norm_num)
   (D9
     cw QH)
 filter_upwards [(tendsto_order.1 alA).1 _ gX]
  with bF dO
 exact dO.le
lemma vN
  (cw:ℕ) (QH:2∣cw):
  ∀ᶠ n : ℕ in atTop,
   (1 / 4:ℝ)≤
    ∑ bD∈ZM 1 (aE n),
     aY cw bD:=by
 exact iE.eventually
  (vV
    cw QH)
end Erdos689
end
section
open scoped Nat ArithmeticFunction Classical ArithmeticFunction.zeta
 ArithmeticFunction.omega
open BoundingSieve SelbergSieve
noncomputable section
namespace Sieve
lemma qM (s:Finset ℕ) (h:∀ p∈s,p.Prime):
  Squarefree (∏ p∈s,p):=by
 refine Iff.mpr VK ?_
 intro p hp; by_contra ag6
 by_cases hps:p∈s
 · rw [←Finset.mul_prod_erase (a:=p) (h:=hps),mul_dvd_mul_iff_left (Z7.ne_zero hp)]
    at ag6
   obtain ⟨q,hq⟩:=hp.prime.exists_mem_finset_dvd ag6
   rw[Tw]at hq
   exact hq.1.1<| symm<| (Z5 hp (h q hq.1.2)).mp hq.2
 · have:p∣∏ p∈s,p:=Trans.trans (dvd_mul_right p p) ag6
   obtain ⟨q,hq⟩:=hp.prime.exists_mem_finset_dvd this
   have nD:p=q:=by
    rw[←Z5 hp (h q hq.1)]
    exact hq.2
   rw[nD]at hps; exact hps hq.1
namespace CompletelyMultiplicative
open ArithmeticFunction
end CompletelyMultiplicative
open ArithmeticFunction
end Sieve
end
end
section
namespace Erdos689
lemma wW {s:ℝ}
  (nF:s≠1):
  s *(s - 3)/(s - 1)^2+1/(s - 1)=
   1 - 2/(s - 1)^2:=by
 have aaW:s - 1≠0:=sub_ne_zero.mpr nF
 field_simp
 ring
lemma oB
  {K:Type*} [Field K] (y b:K) (oO:(2:K)≠0):
  (2:K)*y=b↔y=b/2:=by
 rw[mul_comm]
 exact (eq_div_iff oO).symm
def wD
  {ι:Type*} [Fintype ι] (a:ι→ℕ)
  (cP:Pairwise fun i j=> (a i).Coprime (a j))
  (T:∀ i,Finset (ZMod (a i))):
  Finset (ZMod (∏ i,a i)):=by
 classical
 exact (TU T).image (Y3 a cP).symm
lemma OU
  {ι:Type*} [Fintype ι] (a:ι→ℕ)
  (cP:Pairwise fun i j=> (a i).Coprime (a j))
  (T:∀ i,Finset (ZMod (a i))) (y:ZMod (∏ i,a i)):
  y ∈wD a cP T↔
    ∀ i,(Y3 a cP y i)∈T i:=by
 classical
 change y∈(TU T).image
  (Y3 a cP).symm↔_
 rw[Ze]
 constructor
 · rintro ⟨f,hf,rfl⟩
   intro i
   rw[(Y3 a cP).apply_symm_apply]
   exact Ud.mp hf i
 · intro hy
   refine ⟨Y3 a cP y,
    Ud.mpr hy,?_⟩
   exact (Y3 a cP).symm_apply_apply y
lemma PY
  {ι:Type*} [Fintype ι] (a:ι→ℕ)
  (cP:Pairwise fun i j=> (a i).Coprime (a j))
  (T:∀ i,Finset (ZMod (a i))):
  (wD a cP T).card=
    ∏ i,(T i).card:=by
 classical
 unfold wD
 rw [VY _
  (Y3 a cP).symm.injective,
  Fintype.card_piFinset]
lemma Ld
  (S:Finset ℕ) (iJ:∀ p∈S,p.Prime):
  Pairwise fun (p q:S)=>
   (p:ℕ).Coprime (q:ℕ):=by
 intro p q L6
 have hp:(p:ℕ).Prime:=iJ p p.property
 have hq:(q:ℕ).Prime:=iJ q q.property
 apply hp.coprime_iff_not_dvd.mpr
 intro pJ
 exact L6 (Sb ((Z5 hp hq).mp pJ))
lemma Eb
  (S:Finset ℕ) (iJ:∀ p∈S,p.Prime):
  (∏ p∈S,p).divisors=
    S.powerset.image fun T=> ∏ p∈T,p:=by
 classical
 have ag7:Squarefree (∏ p∈S,p):=
  Sieve.qM S iJ
 have alB:(∏ p∈S,p)≠0:=ag7.ne_zero
 ext d
 rw[Zi,Ze]
 constructor
 · rintro ⟨hd,_⟩
   have an2:Squarefree d:=XG hd ag7
   refine ⟨d.primeFactors,XD.mpr ?_,?_⟩
   · rw[← YF iJ]
     exact Xx hd alB
   · exact VL an2
 · rintro ⟨T,hT,rfl⟩
   exact ⟨Finset.prod_dvd_prod_of_subset T S id
    (XD.mp hT),alB⟩
lemma Fp
  (S:Finset ℕ) (iJ:∀ p∈S,p.Prime):
  Uq (fun T:Finset ℕ=> ∏ p∈T,p)
   (↑S.powerset:Set (Finset ℕ)):=by
 intro T hT U hU nD
 have amO:T⊆S:=XD.mp (YD.mp hT)
 have amP:U⊆S:=XD.mp (YD.mp hU)
 have akn:∀ p∈T,p.Prime:=
  fun p hp=>iJ p (amO hp)
 have ako:∀ p∈U,p.Prime:=
  fun p hp=>iJ p (amP hp)
 have vG:= congrArg Nat.primeFactors nD
 rwa[YF akn,
  YF ako]at vG
lemma B7
  (S:Finset ℕ) (iJ:∀ p∈S,p.Prime) (f:ℕ→ℝ):
  (∑ d∈(∏ p∈S,p).divisors,f d)=
    ∑ T∈S.powerset,f (∏ p∈T,p):=by
 classical
 rw [Eb S iJ,
  Tx]
 intro T hT U hU nD
 exact Fp S iJ
  (YD.mpr hT) (YD.mpr hU) nD
end Erdos689
end
section
open Finset
open Filter
namespace Erdos689
lemma o_
  (S:Finset ℕ) (b:ℕ→ℕ) (c t r :ℕ)
  (jM:t % (∏ s∈S,s)=r):
  e8 S b (c*t)=e8 S b (c*r):=by
 unfold e8
 congr 1
 ext p
 simp g7 [ZB]
 constructor
 · rintro ⟨hp,S8⟩
   refine ⟨hp,?_⟩
   have pJ:p∣∏ s∈S,s:=
    Z6 (fun s:ℕ=>s) hp
   have pL:t % p=r % p:=by
    calc
     t % p=(t % (∏ s∈S,s)) % p:=
      (YI t pJ).symm
     _=r % p:=by rw[jM]
   have aa4:(c*t) % p=(c*r) % p:=by
    simp[Yj,pL]
   change b p % p=(c*t) % p at S8
   change b p % p=(c*r) % p
   exact S8.trans aa4
 · rintro ⟨hp,S8⟩
   refine ⟨hp,?_⟩
   have pJ:p∣∏ s∈S,s:=
    Z6 (fun s:ℕ=>s) hp
   have pL:t % p=r % p:=by
    calc
     t % p=(t % (∏ s∈S,s)) % p:=
      (YI t pJ).symm
     _=r % p:=by rw[jM]
   have aa4:(c*t) % p=(c*r) % p:=by
    simp[Yj,pL]
   change b p % p=(c*r) % p at S8
   change b p % p=(c*t) % p
   exact S8.trans aa4.symm
end Erdos689
end
section
open Finset
namespace Erdos689
lemma oF
  (a d z q₀ r₀ k:ℕ)
  (p7:2*d*r₀=a*q₀+z):
  a *(q₀+(2*d)*k)+z=
   (2*d)*(r₀+a*k):=by
 calc
  a * (q₀+(2*d)*k)+z=
   (a*q₀+z)+(2*d)*(a*k):=by ring
  _=(2*d)*r₀+(2*d)*(a*k):=by rw[← p7]
  _=(2*d)*(r₀+a*k):=by ring
def uO
  (S:Finset ℕ) (b:ℕ→ℕ) (z a d q₀ k:ℕ):Prop:=
 e8 S b (2*a*(q₀+2*d*k))=0∧
  e8 S b (2*(a*(q₀+2*d*k)+z))=0
def oY
  (S:Finset ℕ) (b:ℕ→ℕ) (z a d q₀:ℕ):Finset ℕ:=by
 classical
 exact (ZC (∏ s∈S,s)).filter fun k=>
  uO S b z a d q₀ k
lemma lH
  (S:Finset ℕ) (b:ℕ→ℕ) (x y:ℕ)
  (pL:x % (∏ s∈S,s)=y % (∏ s∈S,s)):
  e8 S b x =e8 S b y:=by
 have i7:= o_
  S b 1 x (x % (∏ s∈S,s)) rfl
 have jS:= o_
  S b 1 y (y % (∏ s∈S,s)) rfl
 calc
  e8 S b x =e8 S b (x % (∏ s∈S,s)):=by
   simpa using i7
  _=e8 S b (y % (∏ s∈S,s)):=by rw[pL]
  _=e8 S b y:=by simpa using jS.symm
end Erdos689
end
section
namespace Erdos689
def kV
  (K:Type*) [Field K] [Fintype K] (z b:K):Finset K:=by
 classical
 exact YJ.filter fun x =>
  x ≠0∧x+z≠0∧
   (2:K)*x≠b∧(2:K)*(x+z)≠b
lemma tP
  {K:Type*} [Field K] [Fintype K] [DecidableEq K]
  (z b:K) (oO:(2:K)≠0):
  kV K z b=
    (((YJ.erase 0).erase (-z)).erase
      (b/2)).erase (b/2 - z):=by
 classical
 ext x
 simp g7 [kV,ZB,
  YY,true_and,Tw]
 have kB:(2:K)*x≠b↔x≠b/2:=
  not_congr (oB x b oO)
 have kD:(2:K)*(x+z)≠b↔x≠b/2 - z:=by
  constructor
  · intro h nD
    apply h
    apply (oB (x+z) b oO).mpr
    linear_combination nD
  · intro h nD
    apply h
    have Pv:=
     (oB (x+z) b oO).mp nD
    linear_combination Pv
 have aac:x+z≠0↔x≠ -z:=by
  constructor
  · intro h nD
    apply h
    rw[nD]
    simp
  · intro h nD
    apply h
    linear_combination nD
 rw[kB,kD,aac]
 tauto
lemma Pw
  {K:Type*} [Field K] (x:K)
  (oO:(2:K)≠0) (hx:x≠0):
  -x≠x:=by
 intro nD
 have an3:x+x =0:=by
  linear_combination -nD
 have i6:(2:K)*x =0:=by
  simpa[two_mul] using an3
 exact (mul_ne_zero oO hx) i6
lemma Lg
  {K:Type*} [Field K] [Fintype K]
  (b:K) (oO:(2:K)≠0) (hb:b≠0):
  (kV K (b/2) b).card=
    UH K - 3:=by
 classical
 have hc:b/(2:K)≠0:=Tu hb oO
 have aeW: -(b/(2:K))≠b/2:=
  Pw (b/2) oO hc
 rw[tP (b/2) b oO]
 rw[sub_self,Finset.erase_eq_of_notMem (by simp)]
 have ac3:b/(2:K)∈
   (YJ.erase 0).erase (-(b/2)):=by
  simp[hc,Ne.symm aeW]
 have adQ: -(b/(2:K))∈YJ.erase 0:=by
  simp[hc]
 rw [Z4 ac3,
  Z4 adQ,
  Z4 (YY (0:K)),
  VZ]
 omega
lemma I9
  {K:Type*} [Field K] [Fintype K]
  (b:K) (oO:(2:K)≠0) (hb:b≠0):
  (kV K (-(b/2)) b).card=
    UH K - 3:=by
 classical
 have hc:b/(2:K)≠0:=Tu hb oO
 have aaO:b/2 - -(b/2)≠0:=by
  intro h
  have aa4:(2:K)*(b/2)=0:=by
   linear_combination h
  exact (mul_ne_zero oO hc) aa4
 have an4:b/2 - -(b/2)≠b/2:=by
  intro h
  apply hc
  linear_combination h
 rw[tP (-(b/2)) b oO]
 simp g7 [neg_neg,sub_neg_eq_add,Finset.erase_idem]
 have ai7:b/2+b/2≠(0:K):=by
  simpa[sub_neg_eq_add] using aaO
 have amQ:b/2+b/2≠b/2:=by
  simpa[sub_neg_eq_add] using an4
 have ag8:b/2+b/2∈
   (YJ.erase 0).erase (b/2):=by
  simp[ai7,amQ]
 have ac3:b/(2:K)∈YJ.erase 0:=by
  simp[hc]
 rw [Z4 ag8,
  Z4 ac3,
  Z4 (YY (0:K)),
  VZ]
 omega
lemma Lh
  {K:Type*} [Field K] [Fintype K]
  (z b:K) (oO:(2:K)≠0) (hb:b≠0)
  (hz:z≠0) (R4:z≠b/2)
  (Mv:z≠ -(b/2)):
  (kV K z b).card=
    UH K - 4:=by
 classical
 have hc:b/(2:K)≠0:=Tu hb oO
 have ai8: -z≠0:=neg_ne_zero.mpr hz
 have amR:b/(2:K)≠ -z:=by
  intro nD
  apply Mv
  linear_combination nD
 have ag9:b/2 - z≠(0:K):=by
  intro nD
  apply R4
  exact (sub_eq_zero.mp nD).symm
 have ah5:b/2 - z≠ -z:=by
  intro nD
  apply hc
  linear_combination nD
 have akp:b/2 - z≠b/2:=by
  intro nD
  apply hz
  exact sub_eq_self.mp nD
 rw[tP z b oO]
 have ah6:b/2 - z∈
   ((YJ.erase 0).erase (-z)).erase (b/2):=by
  simp[ag9,ah5,akp]
 have ac3:b/(2:K)∈
   (YJ.erase 0).erase (-z):=by
  simp[hc,amR]
 have adQ: -z∈YJ.erase (0:K):=by
  simp[ai8]
 rw [Z4 ah6,
  Z4 ac3,
  Z4 adQ,
  Z4 (YY (0:K)),
  VZ]
 omega
lemma N8
  (p:ℕ) [Fact p.Prime] (hp:p.Prime) (aa5:p≠2)
  (z b:ZMod p) (hz:z≠0) (hb:b≠0):
  (kV (ZMod p) z b).card=
    if z=b/2∨z= -(b/2) then p - 3 else p - 4:=by
 have oO:(2:ZMod p)≠0:=by
  intro i6
  have pJ:=(Zd 2 p).mp i6
  exact aa5 ((Z5 hp YG).mp pJ)
 split_ifs with aad
 · rcases aad with R4 | Mv
   · subst z
     simpa using Lg b oO hb
   · subst z
     simpa using I9 b oO hb
 · have R4:z≠b/2:= fun h=>aad (Or.inl h)
   have Mv:z≠ -(b/2):= fun h=>aad (Or.inr h)
   simpa using Lh
    z b oO hb hz R4 Mv
def m4
  (p z b:ℕ):Finset (ZMod p):=
 if hp:p.Prime then
  letI:Fact p.Prime:=⟨hp⟩
  kV (ZMod p)
   (z:ZMod p) (b:ZMod p)
 else ∅
lemma Nd
  (p z b:ℕ) (hp:p.Prime) (aa5:p≠2)
  (hz:(z:ZMod p)≠0) (hb:(b:ZMod p)≠0):
  (m4 p z b).card=
    if (2:ZMod p)*(z:ZMod p)=(b:ZMod p)∨
      (2:ZMod p)*(-(z:ZMod p))=(b:ZMod p)
     then p - 3 else p - 4:=by
 classical
 let _:Fact p.Prime:=⟨hp⟩
 have oO:(2:ZMod p)≠0:=by
  intro i6
  have pJ:=(Zd 2 p).mp i6
  exact aa5 ((Z5 hp YG).mp pJ)
 unfold m4
 simp g7 [hp, ↓reduceDIte]
 rw [N8
  p hp aa5 (z:ZMod p) (b:ZMod p) hz hb]
 congr 1
 rw [oB (z:ZMod p) (b:ZMod p) oO,
  oB (-(z:ZMod p)) (b:ZMod p) oO,
  neg_eq_iff_eq_neg]
def kq
  (p z b:ℕ):ℝ:=
 (p :ℝ)*((m4 p z b).card:ℝ)/
  ((p:ℝ) - 1)^2
def kR
  (p z b:ℕ):ℝ:=
 if (2:ZMod p)*(z:ZMod p)=(b:ZMod p)
  then 0 else 1/((p:ℝ) - 1)
def kJ
  (p z b:ℕ):ℝ:=
 if (2:ZMod p)*(-(z:ZMod p))=(b:ZMod p)
  then 0 else 1/((p:ℝ) - 1)
lemma J5
  {s:ℝ} (nF:s≠1):
  s * (s - 4)/(s - 1)^2+
    1 /(s - 1)+1/(s - 1)=
     1 - 3/(s - 1)^2:=by
 have aaW:s - 1≠0:=sub_ne_zero.mpr nF
 field_simp
 ring
lemma OV
  (p z b:ℕ) (hp:p.Prime) (qJ:3<p)
  (hz:(z:ZMod p)≠0) (hb:(b:ZMod p)≠0):
  kq p z b +
   kR p z b+
   kJ p z b=
    jG p
     (decide ((2:ZMod p)*(z:ZMod p)=(b:ZMod p)∨
       (2:ZMod p)*(-(z:ZMod p))=(b:ZMod p))):=by
 let _:Fact p.Prime:=⟨hp⟩
 have aa5:p≠2:=by omega
 have hp3:3≤p:=by omega
 have hp4:4≤p:=by omega
 have nF:(p:ℝ)≠1:=by
  exact_mod_cast (show p≠1 by omega)
 have oO:(2:ZMod p)≠0:=by
  intro i6
  have pJ:=(Zd 2 p).mp i6
  exact aa5 ((Z5 hp YG).mp pJ)
 have KI:(b:ZMod p)/2≠0:=Tu hb oO
 have abD: -((b:ZMod p)/2)≠(b:ZMod p)/2:=
  Pw ((b:ZMod p)/2) oO KI
 unfold kq kR
  kJ
 rw[Nd p z b hp aa5 hz hb]
 by_cases R4:(2:ZMod p)*(z:ZMod p)=(b:ZMod p)
 · have Mv:(2:ZMod p)*(-(z:ZMod p))≠(b:ZMod p):=by
    intro nD
    have alC:=
     (oB (z:ZMod p) (b:ZMod p) oO).mp R4
    have akq:=
     (oB (-(z:ZMod p)) (b:ZMod p) oO).mp nD
    exact abD
     (akq.symm.trans (congrArg Neg.neg alC)).symm
   simp g7 [R4,Mv,true_or, ↓reduceIte,decide_true,
    jG,add_zero]
   rw[Y0 hp3]
   norm_num
   simpa[one_div] using wW nF
 · by_cases Mv:(2:ZMod p)*(-(z:ZMod p))=(b:ZMod p)
   · simp g7 [R4,Mv,or_true, ↓reduceIte,decide_true,
      jG,add_zero]
     rw[Y0 hp3]
     norm_num
     simpa[one_div] using wW nF
   · simp g7 [R4,Mv,or_self, ↓reduceIte,decide_false,
      jG,Bool.false_eq]
     rw[Y0 hp4]
     norm_num
     simpa[one_div] using J5 nF
lemma Lj
  (S:Finset ℕ) (left right principal:ℕ→ℝ):
  (∑ A ∈ S.powerset,∑ D∈S.powerset,
    if Disjoint A D then
     (∏ p∈A,left p)*(∏ p∈D,right p)*
       ∏ p∈S \ (A∪D),principal p
    else 0)=
     ∏ p∈S,(left p+right p+principal p):=by
 classical
 calc
  (∑ A ∈ S.powerset,∑ D∈S.powerset,
    if Disjoint A D then
     (∏ p∈A,left p)*(∏ p∈D,right p)*
       ∏ p∈S \ (A∪D),principal p
    else 0) =
     ∑ A ∈ S.powerset,
      (∏ p ∈ A,left p)*
          ∑ D ∈(S \ A).powerset,
           (∏ p∈D,right p)*
             ∏ p∈(S \ A) \ D,principal p:=by
    apply ZG rfl
    intro A hA
    have Qb:
      S.powerset.filter (fun D =>Disjoint A D)=
          (S \ A).powerset:=by
     ext D
     simp[TA,disjoint_comm]
    rw[← Zp,Qb,Zk]
    apply ZG rfl
    intro D hD
    have acV:S \ (A∪D)=(S \ A) \ D:=by
     ext p
     simp g7 [Vc,WV]
     tauto
    rw[acV]
    ring
  _ = ∑ A ∈S.powerset,
     (∏ p∈A,left p)*
       ∏ p∈S \ A,(right p+principal p):=by
    apply ZG rfl
    intro A _
    rw[← T9 right principal (S \ A)]
  _ =∏ p∈S,(left p+(right p+principal p)):=
    (T9 left (fun p=>right p+principal p) S).symm
  _ =∏ p∈S,(left p+right p+principal p):=by
    apply YM rfl
    intro p _
    ring
lemma Ja
  (S:Finset ℕ) (iJ:∀ p∈S,p.Prime)
  (left right principal:ℕ→ℝ):
  (∑ a ∈ (∏ p∈S,p).divisors,
    ∑ d ∈ (∏ p∈S,p).divisors,
     if Nat.Coprime a d then
      (∏ p ∈a.primeFactors,left p)*
        (∏ p∈d.primeFactors,right p)*
          ∏ p∈S \ (a.primeFactors∪d.primeFactors),principal p
     else 0)=
    ∏ p∈S,(left p+right p+principal p):=by
 classical
 calc
  (∑ a ∈ (∏ p∈S,p).divisors,
    ∑ d ∈ (∏ p∈S,p).divisors,
     if Nat.Coprime a d then
      (∏ p ∈a.primeFactors,left p)*
        (∏ p∈d.primeFactors,right p)*
          ∏ p∈S \ (a.primeFactors∪d.primeFactors),principal p
     else 0)=
    ∑ A ∈ S.powerset,∑ D∈S.powerset,
     if Disjoint A D then
      (∏ p∈A,left p)*(∏ p∈D,right p)*
        ∏ p∈S \ (A∪D),principal p
     else 0:=by
    rw[B7 S iJ]
    apply ZG rfl
    intro A hA
    rw[B7 S iJ]
    apply ZG rfl
    intro D hD
    have ag_:A⊆S:=XD.mp hA
    have aha:D⊆S:=XD.mp hD
    have adR:∀ p∈A,p.Prime:=
     fun p hp=>iJ p (ag_ hp)
    have adS:∀ p∈D,p.Prime:=
     fun p hp=>iJ p (aha hp)
    have amS:0< ∏ p∈A,p:=
     ZL fun p hp=> (adR p hp).pos
    have amT:0< ∏ p∈D,p:=
     ZL fun p hp=> (adS p hp).pos
    have cP:
      ZD (∏ p∈A,p) (∏ p∈D,p)↔
          Disjoint A D:=by
     rw [← Nat.disjoint_primeFactors
      (Yf amS) (Yf amT),
      YF adR,
      YF adS]
    simp g7 [cP,
     YF adR,
     YF adS]
  _ =_:=Lj
    S left right principal
def cD
  (S:Finset ℕ) (z:ℕ) (b:ℕ→ℕ) (a d:ℕ):ℝ:=
 if ZD a d then
  (∏ p∈a.primeFactors,
    kR p z (b p))*
  (∏ p∈d.primeFactors,
    kJ p z (b p))*
  ∏ p∈S \ (a.primeFactors∪d.primeFactors),
    kq p z (b p)
 else 0
lemma Cd
  (S:Finset ℕ) (z:ℕ) (b:ℕ→ℕ)
  (aV:∀ p∈S,p.Prime∧3<p)
  (hz:∀ p∈S,(z:ZMod p)≠0)
  (hb:∀ p∈S,(b p:ZMod p)≠0):
  (∑ c ∈ ((∏ p∈S,p).divisors.product
     (∏ p∈S,p).divisors),
    cD S z b c.1 c.2)=
     ∏ p ∈ S,
      jG p
       (decide ((2:ZMod p)*(z:ZMod p)=(b p:ZMod p)∨
         (2:ZMod p)*(-(z:ZMod p))=(b p:ZMod p))):=by
 classical
 have v7 :
   (∑ c ∈ ((∏ p∈S,p).divisors.product
      (∏ p∈S,p).divisors),
     cD S z b c.1 c.2)=
     ∑ a ∈(∏ p∈S,p).divisors,
      ∑ d∈(∏ p∈S,p).divisors,
       cD S z b a d:=by
  exact Finset.sum_product'
   (∏ p∈S,p).divisors (∏ p∈S,p).divisors
   (cD S z b)
 rw[v7]
 unfold cD
 rw [Ja S
  (fun p hp=> (aV p hp).1)
  (fun p=>kR p z (b p))
  (fun p=>kJ p z (b p))
  (fun p=>kq p z (b p))]
 apply YM rfl
 intro p hp
 calc
  kR p z (b p)+
       kJ p z (b p)+
       kq p z (b p)=
   kq p z (b p)+
       kR p z (b p)+
       kJ p z (b p):=by ring
  _ =_:= OV p z (b p)
   (aV p hp).1 (aV p hp).2 (hz p hp) (hb p hp)
end Erdos689
end
section
open Finset
namespace Erdos689
def LY (S:Finset ℕ) (u v k:ℕ):Prop:=
 ∀ p∈S,¬ p∣u*k+v
def g4
  (S:Finset ℕ) (b:ℕ→ℕ) (z a d q₀ r₀:ℕ):Finset ℕ:=by
 classical
 exact (oY S b z a d q₀).filter fun k=>
  LY S (2*d) q₀ k∧
   LY S a r₀ k
end Erdos689
end
section
open Finset
namespace Erdos689
lemma po
  (S:Finset ℕ) (b:ℕ→ℕ) (x:ℕ):
  e8 S b x =0↔
   ∀ p∈S,¬ b p ≡ x [MOD p]:=by
 classical
 simp[e8,Ws]
lemma Nh
  (p a d q₀ r₀ z b k:ℕ)
  [Fact p.Prime]
  (ha:¬ p∣a)
  (hd:¬ p∣2*d)
  (p7:2*d*r₀=a*q₀+z):
  (¬ p ∣ (2*d)*k+q₀)∧
     (¬ p∣a*k+r₀)∧
     (¬ b ≡ 2*(a*((2*d)*k+q₀)) [MOD p])∧
     (¬ b ≡ 2*(a*((2*d)*k+q₀)+z) [MOD p])↔
    ((a *((2*d)*k+q₀):ℕ):ZMod p)∈
      kV (ZMod p)
       (z:ZMod p) (b:ZMod p):=by
 classical
 let q:=(2*d)*k+q₀
 let r :=a*k+r₀
 let x:=a*q
 have haZ:(a:ZMod p)≠0:=by
  intro i6
  exact ha ((Zd a p).mp i6)
 have hdZ:((2*d:ℕ):ZMod p)≠0:=by
  intro i6
  exact hd ((Zd (2*d) p).mp i6)
 have Pv:x+z=(2*d)*r :=by
  have h:= oF
   a d z q₀ r₀ k p7
  simpa[x,q,r,Vf] using h
 have hq:(¬ p∣q)↔(x:ZMod p)≠0:=by
  rw[← Zd q p]
  change ((q:ZMod p)≠0)↔
   (((a*q:ℕ):ZMod p)≠0)
  push_cast
  simp[haZ]
 have hr :(¬ p∣r)↔
   (x:ZMod p)+(z:ZMod p)≠0:=by
  rw[← Zd r p]
  have o7:(x:ZMod p)+(z:ZMod p)=
    ((2*d:ℕ):ZMod p)*(r :ZMod p):=by
   simpa g7 [Xt,WI] using
    congrArg (fun n:ℕ=> (n:ZMod p)) Pv
  constructor
  · intro afc i6
    rw[o7]at i6
    exact afc ((mul_eq_zero.mp i6).resolve_left hdZ)
  · intro i6 afc
    apply i6
    rw[o7,afc,mul_zero]
 have ahb:
   (¬ b ≡ 2*x [MOD p])↔
     (2:ZMod p)*(x:ZMod p)≠(b:ZMod p):=by
  constructor
  · intro h nD
    apply h
    apply (Z3 b (2*x) p).mp
    push_cast
    exact nD.symm
  · intro h pL
    apply h
    have nD:=
     (Z3 b (2*x) p).mpr pL
    push_cast at nD
    exact nD.symm
 have ahc :
   (¬ b ≡ 2*(x+z) [MOD p])↔
     (2 :ZMod p)*((x:ZMod p)+(z:ZMod p))≠
      (b:ZMod p):=by
  constructor
  · intro h nD
    apply h
    apply (Z3 b (2*(x+z)) p).mp
    push_cast
    exact nD.symm
  · intro h pL
    apply h
    have nD:=
     (Z3 b (2*(x+z)) p).mpr pL
    push_cast at nD
    exact nD.symm
 change
  (¬ p ∣ q)∧(¬ p∣r)∧
     (¬ b ≡ 2*x [MOD p])∧
     (¬ b ≡ 2*(x+z) [MOD p])↔
    (x : ZMod p)∈
     kV (ZMod p)
      (z:ZMod p) (b:ZMod p)
 simp g7 [kV,ZB,
  YY,true_and]
 rw[hq,hr,ahb,ahc]
lemma Fd
  (p a d q₀ r₀ z b k:ℕ)
  (ha:p∣a)
  (hz:¬ p∣z)
  (hb:¬ p∣b)
  (p7:2*d*r₀=a*q₀+z):
  (¬ p ∣(2*d)*k+q₀)∧
     (¬ p∣a*k+r₀)∧
     (¬ b ≡ 2*(a*((2*d)*k+q₀)) [MOD p])∧
     (¬ b ≡ 2*(a*((2*d)*k+q₀)+z) [MOD p])↔
    (¬ p∣(2*d)*k+q₀)∧(¬ b ≡ 2*z [MOD p]):=by
 let q:=(2*d)*k+q₀
 let r :=a*k+r₀
 let x:=a*q
 have Pv:x+z=(2*d)*r :=by
  have h:= oF
   a d z q₀ r₀ k p7
  simpa[x,q,r,Vf] using h
 have hx:p∣x:=XV ha q
 have hr :¬ p∣r :=by
  intro amU
  have v7:p∣x+z:=by
   rw[Pv]
   exact dvd_mul_of_dvd_right amU (2*d)
  exact hz ((Wl hx).mpr v7)
 have kB:¬ b ≡ 2*x [MOD p]:=by
  intro pL
  have e4:p∣2*x:=dvd_mul_of_dvd_right hx 2
  exact hb (Xv.mp
   (pL.trans (Xv.mpr e4)))
 have pL:2*(x+z) ≡ 2*z [MOD p]:=by
  change (2*(x+z)) % p=(2*z) % p
  simp[XK,Yj,XJ.mp hx]
 have kD:
   (¬ b ≡ 2*(x+z) [MOD p])↔
     (¬ b ≡ 2*z [MOD p]):=by
  constructor
  · intro h amV
    exact h (amV.trans pL.symm)
  · intro h amW
    exact h (amW.trans pL)
 change
  (¬ p ∣q)∧(¬ p∣r)∧
    (¬ b ≡ 2*x [MOD p])∧
    (¬ b ≡ 2*(x+z) [MOD p])↔
      (¬ p∣q)∧(¬ b ≡ 2*z [MOD p])
 rw[kD]
 tauto
lemma Ec
  (p a d q₀ r₀ z b k:ℕ)
  (hd:p∣d)
  (hz:¬ p∣z)
  (hb:¬ p∣b)
  (p7:2*d*r₀=a*q₀+z):
  (¬ p ∣(2*d)*k+q₀)∧
     (¬ p∣a*k+r₀)∧
     (¬ b ≡ 2*(a*((2*d)*k+q₀)) [MOD p])∧
     (¬ b ≡ 2*(a*((2*d)*k+q₀)+z) [MOD p])↔
    (¬ p∣a*k+r₀)∧
      (2:ZMod p)*(-(z:ZMod p))≠(b:ZMod p):=by
 let q:=(2*d)*k+q₀
 let r :=a*k+r₀
 let x:=a*q
 have Pv:x+z=(2*d)*r :=by
  have h:= oF
   a d z q₀ r₀ k p7
  simpa[x,q,r,Vf] using h
 have lT:p∣2*d:=dvd_mul_of_dvd_right hd 2
 have v7:p∣x+z:=by
  rw[Pv]
  exact XV lT r
 have hq:¬ p∣q:=by
  intro amX
  have hx:p∣x:=dvd_mul_of_dvd_right amX a
  exact hz ((Wl hx).mpr v7)
 have kD:¬ b ≡ 2*(x+z) [MOD p]:=by
  intro pL
  have e4:p∣2*(x+z):=
   dvd_mul_of_dvd_right v7 2
  exact hb (Xv.mp
   (pL.trans (Xv.mpr e4)))
 have alD:(x:ZMod p)+(z:ZMod p)=0:=by
  have h:=(Zd (x+z) p).mpr v7
  simpa g7 [Xt] using h
 have ajQ:(x:ZMod p)= -(z:ZMod p):=
  eq_neg_of_add_eq_zero_left alD
 have kB:
   (¬ b ≡ 2*x [MOD p])↔
     (2:ZMod p)*(-(z:ZMod p))≠(b:ZMod p):=by
  constructor
  · intro h nD
    apply h
    apply (Z3 b (2*x) p).mp
    push_cast
    rw[ajQ]
    exact nD.symm
  · intro h pL
    apply h
    have nD:=
     (Z3 b (2*x) p).mpr pL
    push_cast at nD
    rw[ajQ]at nD
    exact nD.symm
 change
  (¬ p ∣ q)∧(¬ p∣r)∧
    (¬ b ≡ 2*x [MOD p])∧
    (¬ b ≡ 2*(x+z) [MOD p])↔
      (¬ p∣r)∧
        (2:ZMod p)*(-(z:ZMod p))≠(b:ZMod p)
 rw[kB]
 tauto
end Erdos689
end
section
open Finset
namespace Erdos689
lemma Mw
  (m:ℕ) [NeZero m]
  (G7:ZMod m→Prop) [DecidablePred G7]:
  ((ZC m).filter fun r :ℕ=>G7 (r :ZMod m)).card=
    (YJ.filter G7).card:=by
 classical
 apply Vm
  (s:=(ZC m).filter fun r :ℕ=>G7 (r :ZMod m))
  (t:=YJ.filter G7)
  (fun r _=> (r :ZMod m))
 · intro r hr
   obtain ⟨_,aa6⟩:=ZB.mp hr
   exact ZB.mpr ⟨YY _,aa6⟩
 · intro r hr s hs nD
   have an5:r< m:=ZI.mp (ZB.mp hr).1
   have an6:s< m:=ZI.mp (ZB.mp hs).1
   have aaV:= congrArg ZMod.val nD
   simpa[Xo an5,
    Xo an6] using aaV
 · intro x hx
   have aa6:=(ZB.mp hx).2
   refine ⟨x.val,?_,YC x⟩
   apply ZB.mpr
   exact ⟨ZI.mpr x.val_lt,
    by simpa[YC] using aa6⟩
lemma OW
  (S:Finset ℕ)
  (iJ:∀ p∈S,p.Prime)
  (T:∀ p:S,Finset (ZMod (p:ℕ))):
  ((ZC (∏ p:S,(p:ℕ))).filter fun r :ℕ=>
    ∀ p:S,(r :ZMod (p:ℕ))∈T p).card=
     ∏ p:S,(T p).card:=by
 classical
 let W:=∏ p:S,(p:ℕ)
 have hW:0<W:=ZL fun p _=>
  (iJ p p.property).pos
 let _:NeZero W:=⟨Yf hW⟩
 let cP:=Ld S iJ
 let e:=Y3 (fun p:S=> (p:ℕ)) cP
 have afX:∀ (r :ℕ) (p:S),
   e (r :ZMod W) p=(r :ZMod (p:ℕ)):=by
  intro r p
  exact congrFun (map_natCast e r) p
 let G7:ZMod W→Prop:= fun x => ∀ p:S,e x p∈T p
 have Dl:=Mw W G7
 have i7 :
   ((ZC W).filter fun r :ℕ=>G7 (r :ZMod W))=
     (ZC W).filter fun r :ℕ=>
       ∀ p:S,(r :ZMod (p:ℕ))∈T p:=by
  ext r
  simp g7 [ZB,ZI]
  unfold G7
  simp g7 [afX]
 have jS :
   (YJ.filter G7)=
     wD
      (fun p:S=> (p:ℕ)) cP T:=by
  ext x
  simp g7 [ZB,YY,true_and]
  exact (OU
   (fun p:S=> (p:ℕ)) cP T x).symm
 rw[i7,jS]at Dl
 rw[PY]at Dl
 exact Dl
lemma s7
  (p u v k:ℕ):
  (u :ZMod p)*(k:ZMod p)+(v:ZMod p)≠0↔
   ¬ p∣u*k+v:=by
 have o7:
   ((u*k+v:ℕ):ZMod p)=
     (u:ZMod p)*(k:ZMod p)+(v:ZMod p):=by
  push_cast
  rfl
 rw[← o7]
 exact not_congr (Zd (u*k+v) p)
lemma p8
  (p b x:ℕ):
  (2 :ZMod p)*(x:ZMod p)≠(b:ZMod p)↔
   ¬ b ≡ 2*x [MOD p]:=by
 constructor
 · intro h pL
   apply h
   have nD:=
    (Z3 b (2*x) p).mpr pL
   push_cast at nD
   exact nD.symm
 · intro h nD
   apply h
   apply (Z3 b (2*x) p).mp
   push_cast
   exact nD.symm
def gY
  (p z bp a d q₀ r₀:ℕ):Finset (ZMod p):=by
 classical
 exact if hp : p.Prime then
  letI:Fact p.Prime:=⟨hp⟩
  Finset.univ.filter fun k:ZMod p=>
   (((2 * d : ℕ):ZMod p)*k+(q₀:ZMod p))≠0∧
     ((a:ZMod p)*k+(r₀:ZMod p))≠0∧
     (2 : ZMod p)*
        ((a:ZMod p)*
          (((2*d:ℕ):ZMod p)*k+(q₀:ZMod p)))≠
       (bp:ZMod p)∧
     (2 : ZMod p)*
        ((a :ZMod p)*
           (((2*d:ℕ):ZMod p)*k+(q₀:ZMod p))+
          (z:ZMod p))≠
       (bp:ZMod p)
 else ∅
lemma jz
  (p z bp a d q₀ r₀ k:ℕ) (hp:p.Prime):
  (k : ZMod p)∈gY
    p z bp a d q₀ r₀↔
   (¬ p∣(2*d)*k+q₀)∧
     (¬ p∣a*k+r₀)∧
     (¬ bp ≡ 2*(a*((2*d)*k+q₀)) [MOD p])∧
     (¬ bp ≡ 2*(a*((2*d)*k+q₀)+z) [MOD p]):=by
 classical
 unfold gY
 simp g7 [hp, ↓reduceDIte,ZB,
  YY,true_and]
 have hq:=s7 p (2*d) q₀ k
 have hr :=s7 p a r₀ k
 have hx :
   ((a :ZMod p)*
     (((2*d:ℕ):ZMod p)*(k:ZMod p)+(q₀:ZMod p)))=
       ((a*((2*d)*k+q₀):ℕ):ZMod p):=by
  push_cast
  rfl
 rw [hq,hr,hx,
  p8]
 have v7:
   ((a*((2*d)*k+q₀):ℕ):ZMod p)+(z:ZMod p)=
     ((a*((2*d)*k+q₀)+z:ℕ):ZMod p):=by
  push_cast
  rfl
 rw[v7,p8]
lemma Ed
  (S:Finset ℕ) (b:ℕ→ℕ)
  (z a d q₀ r₀ k:ℕ)
  (iJ:∀ p∈S,p.Prime):
  k ∈ g4 S b z a d q₀ r₀↔
   k < (∏ p∈S,p)∧
    ∀ p :S,(k:ZMod (p:ℕ))∈
     gY
      (p:ℕ) z (b p) a d q₀ r₀:=by
 classical
 have kB (p:ℕ):
  2 *a*(q₀+2*d*k)=
   2*(a*((2*d)*k+q₀)):=by ring
 have kD (p:ℕ):
  2 *(a*(q₀+2*d*k)+z)=
   2*(a*((2*d)*k+q₀)+z):=by ring
 constructor
 · intro nY
   unfold g4 at nY
   obtain ⟨ahd,ah7,ah8⟩:=ZB.mp nY
   unfold oY at ahd
   obtain ⟨AY,aa7⟩:=ZB.mp ahd
   refine ⟨ZI.mp AY,?_⟩
   unfold uO at aa7
   have ahe:=
    (po S b
      (2*a*(q₀+2*d*k))).mp aa7.1
   have afY:=
    (po S b
      (2*(a*(q₀+2*d*k)+z))).mp aa7.2
   unfold LY at ah7 ah8
   intro p
   apply (jz
    (p:ℕ) z (b p) a d q₀ r₀ k (iJ p p.property)).mpr
   refine ⟨ah7 p p.property,ah8 p p.property,?_,?_⟩
   · rw[← kB p]
     exact ahe p p.property
   · rw[← kD p]
     exact afY p p.property
 · rintro ⟨AY,Ov⟩
   have s8 (p:ℕ) (hp:p∈S):=
    (jz
      p z (b p) a d q₀ r₀ k (iJ p hp)).mp
         (Ov ⟨p,hp⟩)
   unfold g4
   apply ZB.mpr
   refine ⟨?_,?_,?_⟩
   · unfold oY
     apply ZB.mpr
     refine ⟨ZI.mpr AY,?_⟩
     unfold uO
     constructor
     · apply (po S b
         (2*a*(q₀+2*d*k))).mpr
       intro p hp
       rw[kB p]
       exact (s8 p hp).2.2.1
     · apply (po S b
         (2*(a*(q₀+2*d*k)+z))).mpr
       intro p hp
       rw[kD p]
       exact (s8 p hp).2.2.2
   · intro p hp
     exact (s8 p hp).1
   · intro p hp
     exact (s8 p hp).2.1
lemma Ci
  (S:Finset ℕ) (b:ℕ→ℕ)
  (z a d q₀ r₀:ℕ)
  (iJ:∀ p∈S,p.Prime):
  (g4 S b z a d q₀ r₀).card=
    ∏ p ∈S,
     (gY
       p z (b p) a d q₀ r₀).card:=by
 classical
 have afd :
   g4 S b z a d q₀ r₀=
    (Finset.range (∏ p∈S,p)).filter fun k:ℕ=>
      ∀ p :S,(k:ZMod (p:ℕ))∈
       gY
        (p:ℕ) z (b p) a d q₀ r₀:=by
  ext k
  rw [Ed
   S b z a d q₀ r₀ k iJ]
  simp g7 [ZB,ZI]
 rw[afd]
 have afe:= OW S iJ
  (fun p:S=>gY
   (p:ℕ) z (b p) a d q₀ r₀)
 rw[Uv S (fun p:ℕ=>p)]at afe
 rw [Uv S
  (fun p:ℕ=> (gY
   p z (b p) a d q₀ r₀).card)]at afe
 exact afe
end Erdos689
end
section
namespace Erdos689
def jK
  (p z b a d:ℕ):ℕ:=
 if p ∣a then
  if (2:ZMod p)*(z:ZMod p)=(b:ZMod p)
   then 0 else p - 1
 else if p∣d then
  if (2:ZMod p)*(-(z:ZMod p))=(b:ZMod p)
   then 0 else p - 1
 else (m4 p z b).card
def fF
  (p z b a d:ℕ):ℝ:=
 if p∣a then kR p z b
 else if p∣d then kJ p z b
 else kq p z b
lemma J6
  (p z b a d:ℕ) (hp:p.Prime)
  (BZ:¬ (p∣a∧p∣d)):
  fF p z b a d*
   (if p∣a then (p:ℝ) else 1)*
   (if p∣d then (p:ℝ) else 1)*
   ((p:ℝ) - 1)^2=
     (jK p z b a d:ℝ)*p:=by
 have aoY:(p:ℝ) - 1≠0:=by
  have o7:(1:ℝ)<p:=by exact_mod_cast hp.one_lt
  linarith
 by_cases ha:p∣a
 · have hd:¬ p∣d:= fun h=>BZ ⟨ha,h⟩
   by_cases e4:
    (2:ZMod p)*(z:ZMod p)=(b:ZMod p)
   · simp[fF,
      jK,kR,
      ha,hd,e4]
   · simp g7 [fF,
      jK,kR,
      ha,hd,e4, ↓reduceIte,mul_one]
     rw[Y0 hp.one_le]
     norm_num
     field_simp
 · by_cases hd:p∣d
   · by_cases e4:
      (2:ZMod p)*(-(z:ZMod p))=(b:ZMod p)
     · simp[fF,
        jK,kJ,
        ha,hd,e4]
     · simp g7 [fF,
        jK,kJ,
        ha,hd,e4, ↓reduceIte,mul_one]
       rw[Y0 hp.one_le]
       norm_num
       field_simp
   · simp g7 [fF,
      jK,kq,
      ha,hd, ↓reduceIte,mul_one]
     field_simp
lemma A3
  (S:Finset ℕ) (a:ℕ)
  (aV:∀ p∈S,p.Prime)
  (ha:a∣∏ p∈S,p):
  (∏ p∈S,if p∣a then (p:ℝ) else 1)=(a:ℝ):=by
 classical
 have A4:0< ∏ p∈S,p:=
  ZL fun p hp=> (aV p hp).pos
 have OX:0<a:=Za ha A4
 have ag7:Squarefree (∏ p∈S,p):=
  Sieve.qM S aV
 have an7:Squarefree a:=XG ha ag7
 have q9:a.primeFactors⊆S:=by
  rw[← YF aV]
  exact Xx ha (Yf A4)
 have Qb:S.filter (fun p=>p∣a)=a.primeFactors:=by
  ext p
  constructor
  · intro h
    obtain ⟨hpS,amY⟩:=ZB.mp h
    exact (XF
     (Yf OX)).mpr ⟨aV p hpS,amY⟩
  · intro hp
    apply ZB.mpr
    exact ⟨q9 hp,WJ hp⟩
 calc
  (∏ p ∈S,if p∣a then (p:ℝ) else 1)=
     ∏ p∈S.filter (fun p=>p∣a),(p:ℝ):=by
    rw[TJ]
  _=∏ p∈a.primeFactors,(p:ℝ):=by rw[Qb]
  _ =((∏ p∈a.primeFactors,p:ℕ):ℝ):=
    (Wt a.primeFactors (fun p:ℕ=>p)).symm
  _=(a:ℝ):=by rw[VL an7]
lemma Ee
  (S:Finset ℕ) (z a d:ℕ) (b:ℕ→ℕ)
  (aV:∀ p∈S,p.Prime)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (cP:ZD a d):
  (∏ p ∈ S, fF p z (b p) a d)*
    (a : ℝ) *(d:ℝ)*
     ((((∏ p∈S,p).totient:ℕ):ℝ))^2=
       ((∏ p∈S,
         jK p z (b p) a d:ℕ):ℝ)*
            ((∏ p∈S,p:ℕ):ℝ):=by
 rw [← A3 S a aV ha,
  ← A3 S d aV hd,
  wA S aV,
  ← Finset.prod_pow,
  Wt S
    (fun p=>jK p z (b p) a d),
  Wt S (fun p:ℕ=>p)]
 rw [← Xi,
  ← Xi,
  ← Xi,
  ← Xi]
 apply YM rfl
 intro p hp
 apply J6
  p z (b p) a d (aV p hp)
 rintro ⟨hpa,hpd⟩
 exact ((aV p hp).coprime_iff_not_dvd.mp
  (cP.coprime_dvd_left hpa)) hpd
lemma Dm
  (S:Finset ℕ) (z a d:ℕ) (b:ℕ→ℕ)
  (aV:∀ p∈S,p.Prime)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (cP:ZD a d):
  (∏ p∈S,fF p z (b p) a d)=
    cD S z b a d:=by
 classical
 have A4:0< ∏ p∈S,p:=
  ZL fun p hp=> (aV p hp).pos
 have OX:0<a:=Za ha A4
 have aa8:0<d:=Za hd A4
 have ag_:a.primeFactors⊆S:=by
  rw[← YF aV]
  exact Xx ha (Yf A4)
 have aha:d.primeFactors⊆S:=by
  rw[← YF aV]
  exact Xx hd (Yf A4)
 have BZ:= cP.disjoint_primeFactors
 have afZ:d.primeFactors⊆S \ a.primeFactors:=
  TA.mpr ⟨aha,BZ.symm⟩
 have alE:
   (∏ p∈a.primeFactors,
     fF p z (b p) a d)=
   ∏ p∈a.primeFactors,kR p z (b p):=by
  apply YM rfl
  intro p hp
  simp[fF,
   WJ hp]
 have alF:
   (∏ p∈d.primeFactors,
     fF p z (b p) a d)=
   ∏ p∈d.primeFactors,kJ p z (b p):=by
  apply YM rfl
  intro p hp
  have hpd:p∣d:=WJ hp
  have hpa:¬ p∣a:=by
   intro pJ
   have nY:=(XF
    (Yf OX)).mpr
      ⟨Nat.prime_of_mem_primeFactors hp,pJ⟩
   exact XX.mp BZ nY hp
  simp[fF,hpa,hpd]
 have acV:
   (S \ a.primeFactors) \ d.primeFactors=
     S \ (a.primeFactors∪d.primeFactors):=by
  ext p
  simp g7 [Vc,WV]
  tauto
 have o8:
   (∏ p∈(S \ a.primeFactors) \ d.primeFactors,
     fF p z (b p) a d)=
   ∏ p∈S \ (a.primeFactors∪d.primeFactors),
     kq p z (b p):=by
  rw[acV]
  apply YM rfl
  intro p hp
  obtain ⟨hpS,ajR⟩:=Vc.mp hp
  have alG:p∉a.primeFactors:=by
   intro h
   exact ajR (Ue _ h)
  have alH:p∉d.primeFactors:=by
   intro h
   exact ajR (UN _ h)
  have hpa:¬ p∣a:=by
   intro pJ
   exact alG ((XF
    (Yf OX)).mpr ⟨aV p hpS,pJ⟩)
  have hpd:¬ p∣d:=by
   intro pJ
   exact alH ((XF
    (Yf aa8)).mpr ⟨aV p hpS,pJ⟩)
  simp[fF,hpa,hpd]
 unfold cD
 calc
  (∏ p ∈ S,fF p z (b p) a d)=
    (∏ p∈S \ a.primeFactors,
      fF p z (b p) a d)*
    ∏ p ∈a.primeFactors,
      fF p z (b p) a d:=
       (TV ag_).symm
  _ = ((∏ p∈(S \ a.primeFactors) \ d.primeFactors,
      fF p z (b p) a d)*
     ∏ p∈d.primeFactors,
      fF p z (b p) a d)*
     ∏ p∈a.primeFactors,
      fF p z (b p) a d:=by
    rw[TV afZ]
  _ =_:=by
    rw[o8,alF,alE]
    split_ifs
    ring
lemma Fv
  (S:Finset ℕ) (z a d q₀ r₀:ℕ) (b:ℕ→ℕ)
  (aV:∀ p∈S,p.Prime)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (cP:ZD a d)
  (afe :
    (g4 S b z a d q₀ r₀).card=
      ∏ p∈S,jK p z (b p) a d):
  cD S z b a d=
    (((g4
      S b z a d q₀ r₀).card:ℕ):ℝ)*
      (((∏ p∈S,p):ℕ):ℝ)/
        ((a:ℝ)*(d:ℝ)*
          ((((∏ p∈S,p).totient:ℕ):ℝ))^2):=by
 have A4:0< ∏ p∈S,p:=
  ZL fun p hp=> (aV p hp).pos
 have OX:0<a:=Za ha A4
 have aa8:0<d:=Za hd A4
 have Q7:0< (∏ p∈S,p).totient:=
  Y9.mpr A4
 have bU:
   (0 :ℝ)< (a:ℝ)*(d:ℝ)*
    ((((∏ p∈S,p).totient:ℕ):ℝ))^2:=by
  exact mul_pos
   (mul_pos (by exact_mod_cast OX)
     (by exact_mod_cast aa8))
   (UK (by exact_mod_cast Q7))
 apply (eq_div_iff (ne_of_gt bU)).mpr
 have aaP:=
  Ee
   S z a d b aV ha hd cP
 rw [Dm
  S z a d b aV ha hd cP, ← afe]at aaP
 calc
  cD S z b a d*
    ((a:ℝ)*(d:ℝ)*
      ((((∏ p∈S,p).totient:ℕ):ℝ))^2)=
   cD S z b a d*
    (a :ℝ)*(d:ℝ)*
     ((((∏ p∈S,p).totient:ℕ):ℝ))^2:=by ring
  _=_:=aaP
end Erdos689
end
section
open Finset
namespace Erdos689
lemma G8
  (p u v:ℕ) [Fact p.Prime] (hu:¬ p∣u):
  (YJ.filter fun k:ZMod p=>
   (u:ZMod p)*k+(v:ZMod p)≠0).card=p - 1:=by
 classical
 have alI:(u:ZMod p)≠0:= fun h=>
  hu ((Zd u p).mp h)
 let e:ZMod p≃ZMod p:=
  (V7 (u:ZMod p) alI).trans
    (SU (v:ZMod p))
 have vE :
   (YJ.filter fun k:ZMod p=>
    (u :ZMod p)*k+(v:ZMod p)≠0).card=
     (YJ.erase (0:ZMod p)).card:=by
  apply TW e
  intro k
  simp[e]
 rw[Z4 (YY (0:ZMod p))]at vE
 simpa using vE
lemma Fw
  (p z b a d q₀ r₀:ℕ)
  (hp:p.Prime)
  (ha:¬ p∣a)
  (hd:¬ p∣2*d)
  (p7:2*d*r₀=a*q₀+z):
  (gY
    p z b a d q₀ r₀).card=
     (m4 p z b).card:=by
 classical
 let _:Fact p.Prime:=⟨hp⟩
 have afa:(a:ZMod p)≠0:= fun h=>
  ha ((Zd a p).mp h)
 have afb:((2*d:ℕ):ZMod p)≠0:= fun h=>
  hd ((Zd (2*d) p).mp h)
 have ah9:
   (a:ZMod p)*((2*d:ℕ):ZMod p)≠0:=
  mul_ne_zero afa afb
 let e :ZMod p≃ZMod p:=
  (V7
    ((a:ZMod p)*((2*d:ℕ):ZMod p)) ah9).trans
      (SU ((a*q₀:ℕ):ZMod p))
 apply TW e
 intro k
 rw[← YC k]
 rw [jz
  p z b a d q₀ r₀ k.val hp]
 rw [Nh
  p a d q₀ r₀ z b k.val ha hd p7]
 unfold m4
 simp g7 [hp, ↓reduceDIte]
 have adT:
   e (k.val:ZMod p)=
       ((a*((2*d)*k.val+q₀):ℕ):ZMod p):=by
  dsimp[e]
  rw [show
   (V7
      ((a:ZMod p)*((2*d:ℕ):ZMod p)) ah9)
        (k.val:ZMod p)=
      ((a:ZMod p)*((2*d:ℕ):ZMod p))*
        (k.val:ZMod p) from
      congrFun (Equiv.ai9 _ _) _]
  push_cast
  ring
 rw[adT]
lemma JE
  (p z b a d q₀ r₀:ℕ)
  (hp:p.Prime)
  (ha:p∣a)
  (hd:¬ p∣2*d)
  (hz:¬ p∣z)
  (hb:¬ p∣b)
  (p7:2*d*r₀=a*q₀+z):
  (gY
    p z b a d q₀ r₀).card=
     if (2:ZMod p)*(z:ZMod p)=(b:ZMod p)
      then 0 else p - 1:=by
 classical
 let _:Fact p.Prime:=⟨hp⟩
 by_cases e4:(2:ZMod p)*(z:ZMod p)=(b:ZMod p)
 · simp g7 [e4, ↓reduceIte]
   apply Ws.mpr
   ext k
   simp
   intro nY
   have Dl:
     (k.val:ZMod p)∈
         gY p z b a d q₀ r₀:=by
    simpa g7 [YC] using nY
   have s8:=
    (jz
      p z b a d q₀ r₀ k.val hp).mp Dl
   have adU:=
    (Fd
      p a d q₀ r₀ z b k.val ha hz hb p7).mp s8
   exact ((p8 p b z).mpr
    adU.2) e4
 · simp g7 [e4, ↓reduceIte]
   have ahf:¬ b ≡ 2*z [MOD p]:=
    (p8 p b z).mp e4
   have afd :
     gY p z b a d q₀ r₀=
      YJ.filter fun k:ZMod p=>
       ((2*d:ℕ):ZMod p)*k+(q₀:ZMod p)≠0:=by
    ext k
    rw[← YC k]
    rw [jz
     p z b a d q₀ r₀ k.val hp]
    rw [Fd
     p a d q₀ r₀ z b k.val ha hz hb p7]
    simp g7 [ZB,YY,true_and]
    rw[s7 p (2*d) q₀ k.val]
    simp[ahf]
   rw[afd]
   exact G8 p (2*d) q₀ hd
lemma Jb
  (p z b a d q₀ r₀:ℕ)
  (hp:p.Prime)
  (ha:¬ p∣a)
  (hd:p∣d)
  (hz:¬ p∣z)
  (hb:¬ p∣b)
  (p7:2*d*r₀=a*q₀+z):
  (gY
    p z b a d q₀ r₀).card=
     if (2:ZMod p)*(-(z:ZMod p))=(b:ZMod p)
      then 0 else p - 1:=by
 classical
 let _:Fact p.Prime:=⟨hp⟩
 by_cases e4:
  (2:ZMod p)*(-(z:ZMod p))=(b:ZMod p)
 · simp g7 [e4, ↓reduceIte]
   apply Ws.mpr
   ext k
   simp
   intro nY
   have Dl:
     (k.val:ZMod p)∈
         gY p z b a d q₀ r₀:=by
    simpa g7 [YC] using nY
   have s8:=
    (jz
      p z b a d q₀ r₀ k.val hp).mp Dl
   have adU:=
    (Ec
      p a d q₀ r₀ z b k.val hd hz hb p7).mp s8
   exact adU.2 e4
 · simp g7 [e4, ↓reduceIte]
   have afd :
     gY p z b a d q₀ r₀=
      YJ.filter fun k:ZMod p=>
       (a:ZMod p)*k+(r₀:ZMod p)≠0:=by
    ext k
    rw[← YC k]
    rw [jz
     p z b a d q₀ r₀ k.val hp]
    rw [Ec
     p a d q₀ r₀ z b k.val hd hz hb p7]
    simp g7 [ZB,YY,true_and]
    rw[s7 p a r₀ k.val]
    exact and_iff_left e4
   rw[afd]
   exact G8 p a r₀ ha
lemma Gm
  (p z b a d q₀ r₀:ℕ)
  (hp:p.Prime)
  (vF:p≠2)
  (hz:¬ p∣z)
  (hb:¬ p∣b)
  (p7:2*d*r₀=a*q₀+z):
  (gY
    p z b a d q₀ r₀).card=
     jK p z b a d:=by
 classical
 by_cases ha:p∣a
 · have hd:¬ p∣2*d:=by
    intro pJ
    have v7:p∣a*q₀+z:=by
     rw[← p7]
     exact XV pJ r₀
    have i7:p∣a*q₀:=XV ha q₀
    exact hz ((Wl i7).mpr v7)
   simp g7 [jK,ha, ↓reduceIte]
   exact JE
    p z b a d q₀ r₀ hp ha hd hz hb p7
 · by_cases hd:p∣d
   · simp g7 [jK,ha,hd, ↓reduceIte]
     exact Jb
      p z b a d q₀ r₀ hp ha hd hz hb p7
   · have aae:¬ p∣2*d:=by
      intro pJ
      rcases (hp.dvd_mul).mp pJ with oO | hd'
      · exact vF
         ((Z5 hp YG).mp oO)
      · exact hd hd'
     simp g7 [jK,ha,hd, ↓reduceIte]
     exact Fw
      p z b a d q₀ r₀ hp ha aae p7
lemma Cj
  (S:Finset ℕ) (b:ℕ→ℕ)
  (z a d q₀ r₀:ℕ)
  (aV:∀ p∈S,p.Prime)
  (vF:∀ p∈S,p≠2)
  (hz:∀ p∈S,¬ p∣z)
  (hb:∀ p∈S,¬ p∣b p)
  (p7:2*d*r₀=a*q₀+z):
  (g4 S b z a d q₀ r₀).card=
    ∏ p∈S,jK p z (b p) a d:=by
 rw [Ci
  S b z a d q₀ r₀ aV]
 apply YM rfl
 intro p hp
 exact Gm
  p z (b p) a d q₀ r₀
  (aV p hp) (vF p hp) (hz p hp) (hb p hp) p7
lemma A5
  (S:Finset ℕ) (z a d q₀ r₀:ℕ) (b:ℕ→ℕ)
  (aV:∀ p∈S,p.Prime)
  (vF:∀ p∈S,p≠2)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (cP:ZD a d)
  (hz:∀ p∈S,¬ p∣z)
  (hb:∀ p∈S,¬ p∣b p)
  (p7:2*d*r₀=a*q₀+z):
  cD S z b a d=
   (((g4
     S b z a d q₀ r₀).card:ℕ):ℝ)*
     (((∏ p∈S,p):ℕ):ℝ)/
       ((a:ℝ)*(d:ℝ)*
         ((((∏ p∈S,p).totient:ℕ):ℝ))^2):=by
 apply Fv
  S z a d q₀ r₀ b aV ha hd cP
 exact Cj
  S b z a d q₀ r₀ aV vF hz hb p7
end Erdos689
end
section
namespace Erdos689
lemma t8
  (S:Finset ℕ) (a:ℕ)
  (aV:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p):
  ZD a 2:=by
 have aaA:ZD 2 (∏ p∈S,p):=by
  apply WP
  intro p hp
  exact (Nat.coprime_primes YG (aV p hp).1).mpr
   (by have h:=(aV p hp).2; omega)
 exact (aaA.coprime_dvd_right ha).symm
lemma CQ
  (S:Finset ℕ) (a d:ℕ)
  (aV:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p)
  (cP:ZD a d):
  ZD a (2*d):=by
 exact (Zj).mpr
  ⟨t8 S a aV ha,cP⟩
def kH (z a d:ℕ):ℕ:=
 ((-(z:ZMod (2*d)))*(a:ZMod (2*d))⁻¹).val
def tJ (z a d:ℕ):ℕ:=
 (a*kH z a d+z)/(2*d)
lemma QI
  (z a d:ℕ) (hd:0<d)
  (cP:ZD a (2*d)):
  kH z a d<2*d∧
   2 *d*tJ z a d=
    a*kH z a d+z:=by
 let _:NeZero (2*d):=⟨by omega⟩
 have AY:
   ((kH z a d:ℕ):ZMod (2*d))=
     (-(z:ZMod (2*d)))*(a:ZMod (2*d))⁻¹:=by
  exact YC _
 have i6 :
   ((a*kH z a d+z:ℕ):
     ZMod (2*d))=0:=by
  push_cast
  rw[AY]
  have ai_:=ZMod.coe_mul_inv_eq_one a cP
  calc
   (a : ZMod (2*d))*
     (-(z:ZMod (2*d))*(a:ZMod (2*d))⁻¹)+
     (z:ZMod (2*d))=
    -(z:ZMod (2*d))*
     ((a:ZMod (2*d))*(a:ZMod (2*d))⁻¹)+
     (z:ZMod (2*d)):=by ring
   _=0:=by rw[ai_]; ring
 have Je:
   2*d∣a*kH z a d+z:=
  (Zd
    (a*kH z a d+z) (2*d)).mp i6
 constructor
 · exact ZMod.val_lt _
 · exact Zb Je
lemma uW
  (S:Finset ℕ) (z a d:ℕ)
  (aV:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (cP:ZD a d):
  kH z a d<2*d∧
   2 *d*tJ z a d=
    a*kH z a d+z:=by
 have hW:0< ∏ p∈S,p:=
  ZL fun p hp=> (aV p hp).1.pos
 exact QI z a d
  (Za hd hW)
  (CQ S a d aV ha cP)
end Erdos689
end
section
open Finset
namespace Erdos689
lemma J7
  (p z bp:ℕ):
  ((2 *z) % p=bp % p∨(2*z+bp) % p=0)↔
    ((2:ZMod p)*(z:ZMod p)=(bp:ZMod p)∨
      (2:ZMod p)*(-(z:ZMod p))=(bp:ZMod p)):=by
 have gX:
   (2 *z) % p=bp % p↔
     (2:ZMod p)*(z:ZMod p)=(bp:ZMod p):=by
  constructor
  · intro pL
    have o7:=
     (Z3 (2*z) bp p).mpr pL
    simpa using o7
  · intro o7
    apply (Z3 (2*z) bp p).mp
    simpa using o7
 have Rw :
   (2 *z+bp) % p=0↔
     (2:ZMod p)*(-(z:ZMod p))=(bp:ZMod p):=by
  constructor
  · intro pL
    have i6:((2*z+bp:ℕ):ZMod p)=0:=
     (Zd (2*z+bp) p).mpr
       (XJ.mpr pL)
    push_cast at i6
    linear_combination -i6
  · intro nD
    apply XJ.mp
    apply (Zd (2*z+bp) p).mp
    push_cast
    linear_combination -nD
 rw[gX,Rw]
lemma KJ
  (b:ℕ→ℕ) (z p:ℕ):
  pW b z p=
   decide ((2:ZMod p)*(z:ZMod p)=(b p:ZMod p)∨
    (2:ZMod p)*(-(z:ZMod p))=(b p:ZMod p)):=by
 unfold pW
 congr 1
 exact propext (J7 p z (b p))
lemma MW
  (S:Finset ℕ) (b:ℕ→ℕ) (J z p:ℕ)
  (jM:z∈fD S b J)
  (hp:p∈S) (iJ:p.Prime):
  (z:ZMod p)≠0:=by
 classical
 have y3:=(ZB.mp jM).2
 have Je:p∣∏ s∈S,s:=
  Z6 (fun s:ℕ=>s) hp
 have cP:ZD z p:=
  y3.1.coprime_dvd_right Je
 intro i6
 have pH:=(Zd z p).mp i6
 exact (iJ.coprime_iff_not_dvd.mp cP.symm) pH
lemma xd
  (S:Finset ℕ) (b:ℕ→ℕ) (J z:ℕ)
  (aV:∀ p∈S,p.Prime∧3<p)
  (hb:∀ p∈S,¬ p∣b p)
  (jM:z∈fD S b J):
  (∑ c ∈((∏ p∈S,p).divisors.product
     (∏ p∈S,p).divisors),
    cD S z b c.1 c.2)/
     ((((∏ p∈S,p).totient:ℕ):ℝ))=
    d8 S b z:=by
 have Qc:=Cd
  S z b aV
   (fun p hp=>MW
     S b J z p jM hp (aV p hp).1)
   (fun p hp i6=>
     hb p hp ((Zd (b p) p).mp i6))
 rw [Qc,
  wA S (fun p hp=> (aV p hp).1)]
 unfold d8
 rw[← UG]
 apply YM rfl
 intro p hp
 rw[KJ]
end Erdos689
end
section
open Filter Finset
open scoped Topology
namespace Erdos689
def aF
  (S:Finset ℕ) (aD:ℕ):ℕ:=
 XZ aD (∏ p∈S,p)
lemma d7
  (S:Finset ℕ) (aD:ℕ):
  aD ∣aF S aD ∧
   (∏ p∈S,p)∣aF S aD:=by
 exact ⟨Wa aD (∏ p∈S,p),
  SK aD (∏ p∈S,p)⟩
lemma lN
  (S:Finset ℕ) (aD:ℕ)
  (bU:0<aD)
  (aV:∀ p∈S,p.Prime):
  0<aF S aD:=by
 have hW:0< ∏ p∈S,p:=
  ZL fun p hp=> (aV p hp).pos
 unfold aF
 exact Nat.lcm_pos bU hW
lemma zj
  (S:Finset ℕ)
  (aV:∀ p∈S,p.Prime):
  ∀ᶠ n : ℕ in Xn,
   ∀ aD : ℕ,
    0 < aD→aD ≤aE n→
     (aF S aD:ℝ)≤
      ZE (n:ℝ)^13:=by
 let W:ℕ:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aV p hp).pos
 filter_upwards
  [B8 W]
   with n JX
 intro aD bU dO
 have Je:XZ aD W∣aD *W:=by
  apply TY
  · exact dvd_mul_right aD W
  · exact WD W aD
 have jR:XZ aD W≤aD *W:=
  YS (YW bU hW) Je
 have o7:(XZ aD W:ℝ)≤
   (aD:ℝ)*W:=by
  exact_mod_cast jR
 change (XZ aD W:ℝ)≤_
 calc
  (XZ aD W:ℝ)≤(aD:ℝ)*W:= o7
  _ ≤(aE n:ℝ)*W:=by
   exact mul_le_mul_of_nonneg_right (by exact_mod_cast dO) (by positivity)
  _=(W:ℝ)*(aE n:ℝ):=by ring
  _≤_:=JX
lemma oR
  (iQ:Finset ℕ) (c8:ℕ→ℂ)
  (b9:ℤ) (bD:ℕ) (α:ℝ)
  (f9:0<bD):
  aO iQ c8 b9 α=
   ∑ residue∈ZC bD,
    aO
     (iQ.filter fun t=>t % bD =residue)
     c8 b9 α:=by
 classical
 unfold aO
 simp_rw[Zp]
 rw[YB]
 apply ZG rfl
 intro t ht
 simp[Yh t f9]
lemma oG
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aD OY t:ℕ):
  e8 S b (OY*t)=
   e8 S b
    (OY*(t % aF S aD)):=by
 let W:ℕ:=∏ p∈S,p
 let L:=aF S aD
 have aa9:W∣L:=
  (d7 S aD).2
 have k_:(t % L) % W=t % W:=
  YI t aa9
 have kB:= o_
  S b OY t (t % W) rfl
 have kD:= o_
  S b OY (t % L) ((t % L) % W) rfl
 change e8 S b (OY*t)=
  e8 S b (OY*(t % L))
 rw[kB,kD,k_]
lemma Mx
  (S:Finset ℕ) (aD p:ℕ)
  (aV:∀ s∈S,s.Prime)
  (hp:p.Prime) (gd:p∉S):
  ZD p (aF S aD)↔
   ¬ p∣aD:=by
 let W:ℕ:=∏ s∈S,s
 have QZ:¬ p∣W:=by
  intro pH
  exact gd
   (r7 hp aV pH)
 have ahg:ZD p W:=
  (hp.coprime_iff_not_dvd).mpr QZ
 constructor
 · intro cP pH
   have aja:p∣aF S aD:=
    dvd_trans pH
     (d7 S aD).1
   exact (hp.coprime_iff_not_dvd.mp cP) aja
 · intro aer
   have ah_:ZD p aD:=
    (hp.coprime_iff_not_dvd).mpr aer
   have jY:ZD p (aD *W):=
    ZD.mul_right ah_ ahg
   apply jY.coprime_dvd_right
   apply TY
   · exact dvd_mul_right aD W
   · exact WD W aD
lemma Fy
  (S iQ:Finset ℕ) (aD:ℕ)
  (bU:0<aD)
  (aV:∀ s∈S,s.Prime)
  (aaL:∀ p∈iQ,p.Prime)
  (gd:∀ p∈iQ,p∉S):
  (iQ.filter fun p=>
    ¬ ZD p (aF S aD)).card≤
     aD.primeFactors.card:=by
 apply YV
 intro p hp
 obtain ⟨aa_,aia⟩:=ZB.mp hp
 have agw:=aaL p aa_
 have ajb:p∣aD:=by
  by_contra hnot
  exact aia
   ((Mx
     S aD p aV agw (gd p aa_)).mpr hnot)
 exact X5.mpr
  ⟨agw,ajb,Yf bU⟩
lemma J8
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n a aD residue t:ℕ):
  t ∈ (f8 S b n a).filter
    (fun u=>u % aF S aD =residue)↔
   t ∈ ZM 1 n∧t.Prime∧t∉S∧
    2 *(a*t)≤n∧e8 S b (2*(a*t))=0∧
     t % aF S aD =residue:=by
 simp[f8,and_assoc]
lemma Jg
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n d aD residue t:ℕ):
  t ∈ (fq S b n d).filter
    (fun u=>u % aF S aD =residue)↔
   t ∈ ZM 1 n∧t.Prime∧t∉S∧
    2 *(2*d*t)≤n∧e8 S b (2*(2*d*t))=0∧
     t % aF S aD =residue:=by
 simp[fq,and_assoc]
lemma JG
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J aR aD residue t:ℕ) (τ ell:ℝ):
  t ∈ (e9 S b n J aR τ ell).filter
    (fun u=>u % aF S aD =residue)↔
   t ∈ ZJ (dS τ n)
     (c9 τ ell n)∧
    t.Prime∧q6 S b J t∧
     t % (∏ p∈S,p)=aR∧
      t % aF S aD =residue:=by
 classical
 simp[e9,and_assoc]
lemma DK
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J aR a d aD:ℕ) (τ ell:ℝ) (α:ℝ)
  (bU:0<aD)
  (aV:∀ p∈S,p.Prime):
  dV S b n J aR a d τ ell α=
   ∑ dW ∈
     ZC (aF S aD),
    ∑ d9 ∈
      ZC (aF S aD),
     ∑ dY ∈
       ZC (aF S aD),
      aO
       ((e9 S b n J aR τ ell).filter
         (fun t=>
           t % aF S aD =
            dW))
       (fun k=> ((ZA k:ℝ):ℂ)) 1 α*
      aO
       ((f8 S b n a).filter
         (fun t=>
           t % aF S aD =
            d9))
       (fun k=> ((ZA k:ℝ):ℂ))
         (a:ℤ) α*
      aO
       ((fq S b n d).filter
         (fun t=>
           t % aF S aD =
            dY))
       (fun k=> ((ZA k:ℝ):ℂ))
         (-2*(d:ℤ)) α:=by
 let L:=aF S aD
 have hL:0<L:=lN
  S aD bU aV
 unfold dV
 rw [oR
   (e9 S b n J aR τ ell)
     (fun k=> ((ZA k:ℝ):ℂ))
       1 L α hL,
  oR
   (f8 S b n a)
     (fun k=> ((ZA k:ℝ):ℂ))
       (a:ℤ) L α hL,
  oR
   (fq S b n d)
     (fun k=> ((ZA k:ℝ):ℂ))
       (-2*(d:ℤ)) L α hL]
 dsimp[L]
 rw[Z1,Z1]
 apply ZG rfl
 intro dW Kt
 rw[X7,Z1,Zk]
 apply ZG rfl
 intro d9 Mc
 rw[← X7,Zk]
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
lemma t9
  (P Q:ℕ) (α:ℝ) (k:ℤ):
  α +(k:ℝ)∈GoldbachChain.qX P Q↔
   α∈GoldbachChain.qX P Q:=by
 unfold GoldbachChain.qX
 simp g7 [Zr,TZ,Zm]
 constructor
 · rintro ⟨q,hq,a,pC⟩
   have Ow:(0:ℝ)<q:=by exact_mod_cast hq.1
   refine ⟨q,hq,a - k*(q:ℤ),?_⟩
   have dM:
     (((a - k*(q:ℤ):ℤ):ℝ)/q)=
       (a:ℝ)/q - k:=by
    push_cast
    field_simp
   rw[dM,Z8]
   rw[Z8]at pC
   convert pC using 1
   congr 1
   ring
 · rintro ⟨q,hq,a,pC⟩
   have Ow:(0:ℝ)<q:=by exact_mod_cast hq.1
   refine ⟨q,hq,a+k*(q:ℤ),?_⟩
   have dM:
     (((a+k*(q:ℤ):ℤ):ℝ)/q)=
       (a:ℝ)/q+k:=by
    push_cast
    field_simp
   rw[dM,Z8]
   rw[Z8]at pC
   convert pC using 1
   congr 1
   ring
lemma KM
  (P Q:ℕ):
  AO P Q=GoldbachChain.qX P Q:=by
 classical
 ext α
 simp g7 [AO,rD,
  Set.mem_compl_iff,Zr,Vv,
  Set.mem_sdiff,Te,not_exists,not_and]
 constructor
 · intro h
   let k:ℤ:= ⌈α⌉ - 1
   have amZ:α≤(⌈α⌉ :ℝ):=Int.le_ceil α
   have adV:(⌈α⌉ :ℝ)<α+1:=Ty α
   have wP:0<α - (k:ℝ)∧α - (k:ℝ)≤1:=by
    dsimp[k]
    push_cast
    constructor<;>linarith
   have pU:α - (k:ℝ)∈GoldbachChain.qX P Q:=
    Vq (h k wP)
   have QJ:=
    (t9 P Q (α - (k:ℝ)) k).mpr pU
   simpa using QJ
 · intro h k an8 hnot
   apply hnot
   have QJ:=
    (t9 P Q (α - (k:ℝ)) k).mp
      (by simpa using h)
   exact QJ
lemma CR
  (M P Q:ℕ):
  Set.Ioc (0:ℝ) 1 \ gW M P Q=
   Set.Ioc (0:ℝ) 1∩
    ⋃ j :Fin M,
     (fun α:ℝ=>α+(j.val:ℝ)/M) ⁻¹'
      GoldbachChain.qX P Q:=by
 rw [Od,
  KM]
abbrev f5:=ℕ×ℤ×ℤ
def aZ
  (M P:ℕ):Finset f5:=
 (((GoldbachChain.nP P).product (ZC M)).product
   (Finset.Icc (0:ℤ) 1)).image fun t=>
     (t.1.1.1,
       t.1.1.2+t.2*(t.1.1.1:ℤ),
       (t.1.2:ℤ))
lemma dK
  (M P:ℕ) (t:f5)
  (ht:t∈aZ M P):
  0<t.1∧t.1≤P:=by
 classical
 obtain ⟨u,hu,rfl⟩:=Ze.mp ht
 obtain ⟨hu,_⟩:=ZH.mp hu
 obtain ⟨iW,_⟩:=ZH.mp hu
 obtain ⟨oq,_⟩:=ZB.mp iW
 obtain ⟨hq,_⟩:=ZH.mp oq
 exact ZK.mp hq
lemma wI
  (M Q q:ℕ) (a k:ℤ) (j:ℕ) (α:ℝ)
  (hM:0<M) (hq:0<q):
  α ∈ dN M Q q
    (a+k*(q:ℤ)) (j:ℤ)↔
   α + (j:ℝ)/M - (k:ℝ)∈
    ZO ((a:ℝ)/q)
     (1/((q:ℝ)*(Q+1))):=by
 have Ow:(0:ℝ)<q:=by exact_mod_cast hq
 have acZ:(0:ℝ)<M:=by exact_mod_cast hM
 unfold dN b6
 rw [Zm,Zm,
  Z8,Z8]
 have dM:
   ((((a+k*(q:ℤ):ℤ):ℝ)/q) - (j:ℝ)/M)=
     (a:ℝ)/q+k - (j:ℝ)/M:=by
  push_cast
  field_simp
 simp g7 [Zw]
 rw[dM]
 ring_nf
lemma CX
  (M P Q:ℕ) (hM:0<M) (hP:0<P):
  Set.Ioc (0:ℝ) 1 \ gW M P Q=
   Set.Ioc (0:ℝ) 1∩
    ⋃ t∈aZ M P,
     dN M Q t.1 t.2.1 t.2.2:=by
 classical
 rw[CR]
 ext α
 simp g7 [WS,Zr,Vv]
 constructor
 · rintro ⟨oK,j,sO⟩
   let β:ℝ:=α+(j.val:ℝ)/M
   let k:ℤ:= ⌈β⌉ - 1
   have acZ:(0:ℝ)<M:=by exact_mod_cast hM
   have an9:(0:ℝ)≤(j.val:ℝ)/M:=by positivity
   have alJ:(j.val:ℝ)/M<1:=by
    apply (Ve acZ).mpr
    exact_mod_cast j.isLt
   have alK:0<β:=by
    dsimp[β]
    linarith[oK.1]
   have am0:β<2:=by
    dsimp[β]
    linarith[oK.2]
   have amZ:β≤(⌈β⌉ :ℝ):=Int.le_ceil β
   have adV:(⌈β⌉ :ℝ)<β+1:=Ty β
   have am1:β - (k:ℝ)∈ZR (0:ℝ) 1:=by
    dsimp[k]
    push_cast
    constructor<;>linarith
   have ah3:0≤k:=by
    have an_:(0:ℤ)< ⌈β⌉ :=
     (Int.ceil_pos).mpr alK
    dsimp[k]
    omega
   have am2:k≤1:=by
    have aox: ⌈β⌉ ≤(2:ℤ):=
     (Int.ceil_le).mpr am0.le
    dsimp[k]
    omega
   have af0:β - (k:ℝ)∈GoldbachChain.qX P Q:=
    (t9 P Q (β - (k:ℝ)) k).mp
      (by simpa[β] using sO)
   have Lk :β - (k:ℝ)∈
     (⋃ pq∈GoldbachChain.nP P,
       ZO ((pq.2:ℝ)/pq.1)
        (1/((pq.1:ℝ)*(Q+1)))):=by
    have abn:β - (k:ℝ)∈
      GoldbachChain.qX P Q∩ZR (0:ℝ) 1:=
     ⟨af0,am1⟩
    rw[GoldbachChain.RD P Q hP]at abn
    exact abn.1
   simp g7 [Zr]at Lk
   obtain ⟨pq,hpq,pC⟩:=Lk
   have hq:0<pq.1:=by
    obtain ⟨oq,_⟩:=ZB.mp hpq
    obtain ⟨hq,_⟩:=ZH.mp oq
    exact (ZK.mp hq).1
   refine ⟨oK,(pq.1,pq.2+k*(pq.1:ℤ),(j.val:ℤ)),?_,?_⟩
   · apply Ze.mpr
     refine ⟨((pq,j.val),k),?_,rfl⟩
     exact ZH.mpr
      ⟨ZH.mpr ⟨hpq,ZI.mpr j.isLt⟩,
       ZK.mpr ⟨ah3,am2⟩⟩
   · exact (wI
      M Q pq.1 pq.2 k j.val α hM hq).mpr (by simpa[β] using pC)
 · rintro ⟨oK,t,ht,pC⟩
   obtain ⟨u,hu,rfl⟩:=Ze.mp ht
   obtain ⟨LX,_hk⟩:=ZH.mp hu
   obtain ⟨hpq,hj⟩:=ZH.mp LX
   have alJ:u.1.2<M:=ZI.mp hj
   have hq:0<u.1.1.1:=by
    obtain ⟨oq,_⟩:=ZB.mp hpq
    obtain ⟨hq,_⟩:=ZH.mp oq
    exact (ZK.mp hq).1
   have aoa:=(wI
    M Q u.1.1.1 u.1.1.2 u.2 u.1.2 α hM hq).mp pC
   have aes:
     α +(u.1.2:ℝ)/M - (u.2:ℝ)∈
      GoldbachChain.qX P Q:=by
    apply GoldbachChain.Oo P Q
    simp g7 [Zr]
    exact ⟨u.1.1,hpq,aoa⟩
   have sO:=(t9
    P Q (α+(u.1.2:ℝ)/M - (u.2:ℝ)) u.2).mpr
     aes
   refine ⟨oK,⟨u.1.2,alJ⟩,?_⟩
   simpa using sO
def cZ
  (M:ℕ) (A:Finset f5):Finset ℝ:=
 A.image fun t=>b6 M t.1 t.2.1 t.2.2
def cI
  (M Q:ℕ) (A:Finset f5) (c:ℝ):Set ℝ:=
 ⋃ t ∈A.filter (fun t=>
   b6 M t.1 t.2.1 t.2.2= c),
  dN M Q t.1 t.2.1 t.2.2
lemma NA
  (M Q:ℕ) (A:Finset f5):
  (⋃ t ∈A,dN M Q t.1 t.2.1 t.2.2)=
    ⋃ c∈cZ M A,
     cI M Q A c:=by
 classical
 ext α
 simp g7 [Zr]
 constructor
 · rintro ⟨t,ht,oK⟩
   refine ⟨b6 M t.1 t.2.1 t.2.2,?_,?_⟩
   · exact Ze.mpr ⟨t,ht,rfl⟩
   · simp g7 [cI,Zr]
     exact ⟨t,ZB.mpr ⟨ht,rfl⟩,oK⟩
 · rintro ⟨c,_hc,oK⟩
   change α∈cI M Q A c at oK
   simp g7 [cI,Zr]at oK
   obtain ⟨t,ht,oK⟩:= oK
   exact ⟨t,(ZB.mp ht).1,oK⟩
lemma Fe
  (M Q:ℕ) (A:Finset f5) (c:ℝ):
  MeasurableSet (cI M Q A c):=by
 classical
 unfold cI
 apply Finset.measurableSet_biUnion
 intro t _
 exact Ym.measurableSet
lemma zY
  (M Q:ℕ) (A:Finset f5) (c:ℝ)
  (hc:c∈cZ M A)
  (gX:∀ t∈A,0<t.1):
  ∃ t ∈ A,
   b6 M t.1 t.2.1 t.2.2= c∧
    cI M Q A c=
     dN M Q t.1 t.2.1 t.2.2:=by
 classical
 let group:=A.filter fun t=>
  b6 M t.1 t.2.1 t.2.2= c
 obtain ⟨u,huA,huc⟩:=Ze.mp hc
 have akr :u∈group:=ZB.mpr ⟨huA,huc⟩
 let My:=group.image fun t=>t.1
 have abo:My.Nonempty:=
  ⟨u.1,Ze.mpr ⟨u,akr,rfl⟩⟩
 let q:=My.min' abo
 have agM:q∈My:=Finset.min'_mem My abo
 obtain ⟨t,aks,htq⟩:=Ze.mp agM
 obtain ⟨htA,htc⟩:=ZB.mp aks
 refine ⟨t,htA,htc,Wd ?_ ?_⟩
 · intro α oK
   simp g7 [cI,Zr]at oK
   obtain ⟨v,agx,ajc⟩:= oK
   obtain ⟨hvA,hvc⟩:=ZB.mp agx
   have am3:v.1∈My:=
    Ze.mpr ⟨v,agx,rfl⟩
   have agZ:t.1≤v.1:=by
    rw[htq]
    exact Finset.min'_le My v.1 am3
   have ajS:(0:ℝ)<t.1:=by
    exact_mod_cast gX t htA
   have dM:
     b6 M v.1 v.2.1 v.2.2=
         b6 M t.1 t.2.1 t.2.2:=
    hvc.trans htc.symm
   unfold dN at ajc⊢
   rw[dM]at ajc
   apply (Yz ?_) ajc
   apply YO (by positivity)
   exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast agZ) (by positivity)
 · intro α oK
   simp g7 [cI,Zr]
   exact ⟨t,ZB.mpr ⟨htA,htc⟩,oK⟩
lemma qU
  (M P Q:ℕ) (A:Finset f5)
  (hM:0<M)
  (abb:∀ t∈A,0<t.1∧t.1≤P)
  (hPQ:2*(M*P)^2<Q+1):
  Set.Pairwise (↑(cZ M A):Set ℝ)
   (fun c c'=>Disjoint
     (cI M Q A c)
     (cI M Q A c')):=by
 classical
 intro c _hc c' ao5 L6
 rw[Xb]
 intro α oK ahh
 simp g7 [cI,Zr]at oK ahh
 obtain ⟨t,ht,oK⟩:= oK
 obtain ⟨u,hu,ahh⟩:=ahh
 obtain ⟨htA,ajd⟩:=ZB.mp ht
 obtain ⟨huA,aje⟩:=ZB.mp hu
 obtain ⟨ajS,akt⟩:=abb t htA
 obtain ⟨am4,aku⟩:=abb u huA
 have abD:
   b6 M t.1 t.2.1 t.2.2≠
       b6 M u.1 u.2.1 u.2.2:=by
  intro nD
  exact L6 (ajd.symm.trans (nD.trans aje))
 exact Xb.mp
  (GC
    M P Q t.1 u.1 t.2.1 u.2.1 t.2.2 u.2.2
    hM ajS am4 akt aku hPQ abD) oK ahh
lemma J9
  (M P Q:ℕ) (A:Finset f5)
  (hM:0<M)
  (abb:∀ t∈A,0<t.1∧t.1≤P)
  (hPQ:2*(M*P)^2<Q+1)
  (f:ℝ→ℂ) (hf:Continuous f):
  (∫ α in ZR (0:ℝ) 1∩
     (⋃ t∈A,dN M Q t.1 t.2.1 t.2.2),f α)=
    ∑ c ∈cZ M A,
     ∫ α in ZR (0:ℝ) 1∩
      cI M Q A c,f α:=by
 classical
 let lO:= cZ M A
 let R9:ℝ→ Set ℝ:= fun c=>
  ZR (0:ℝ) 1∩cI M Q A c
 have Ra:=qU
  M P Q A hM abb hPQ
 have am5:∀ c∈lO,MeasurableSet (R9 c):=by
  intro c _
  exact measurableSet_Ioc.inter
   (Fe M Q A c)
 have aib:Set.Pairwise (↑lO:Set ℝ)
   (fun c c'=>Disjoint (R9 c) (R9 c')):=by
  intro c hc c' hc' L6
  exact Set.disjoint_of_subset TB
   TB (Ra hc hc' L6)
 have aiU:∀ c∈lO,IntegrableOn f (R9 c):=by
  intro c _
  exact (hf.integrableOn_Ioc).mono_set Zu
 have ae1 :
   Set.Ioc (0:ℝ) 1∩
     (⋃ t∈A,dN M Q t.1 t.2.1 t.2.2)=
    ⋃ c∈lO,R9 c:=by
  rw[NA]
  ext α
  simp[R9,lO]
 rw[ae1]
 exact integral_biUnion_finset lO am5 aib aiU
lemma DM
  (M P Q:ℕ) (hM:0<M) (hP:0<P)
  (hPQ:2*(M*P)^2<Q+1)
  (f:ℝ→ℂ) (hf:Continuous f):
  (∫ α in ZR (0:ℝ) 1 \ gW M P Q,f α)=
    ∑ c ∈ cZ M (aZ M P),
     ∫ α in ZR (0:ℝ) 1∩
      cI M Q (aZ M P) c,
          f α:=by
 rw[CX M P Q hM hP]
 exact J9
  M P Q (aZ M P) hM
  (dK M P) hPQ f hf
end Erdos689
end
section
open Filter Finset
open scoped Topology
namespace Erdos689
lemma J_
  (c:ℝ) (hc:0<c) (uh:ℕ):
  Tendsto
   (fun n:ℕ=>
    ZE (n:ℝ)^uh*
     ZV (-c*ZE (n:ℝ)^((1:ℝ)/10)))
   atTop (nhds 0):=by
 apply tendsto_order.2
 constructor
 · intro lower j5
   exact Zl fun n=>by
    have sK:
         0 ≤ZE (n:ℝ)^uh*
          ZV (-c*ZE (n:ℝ)^((1:ℝ)/10)):=by
     positivity
    linarith
 · intro upper jR
   obtain ⟨N,hN⟩:=GoldbachChain.aaJ
    c hc uh (upper/2) (by linarith)
   filter_upwards [eventually_ge_atTop N] with n hn
   have oX:=hN n hn
   linarith
lemma wJ
  (n uh:ℕ):
  (aE n:ℝ)^uh≤
   ZE (n:ℝ)^(12*uh):=by
 calc
  (aE n:ℝ)^uh≤
    (ZE (n:ℝ)^12)^uh:=
   pow_le_pow_left₀ (by positivity)
    (y6 n) uh
  _ =ZE (n:ℝ)^(12*uh):=by
   rw[← pow_mul]
lemma HW
  (c:ℝ) (hc:0<c) (uh:ℕ):
  Tendsto
   (fun n:ℕ=>
    (aE n:ℝ)^uh*
     ZV (-c*ZE (n:ℝ)^((1:ℝ)/10)))
   atTop (nhds 0):=by
 apply Zq
  (Zl fun n=>by positivity)
  _ (J_
    c hc (12*uh))
 exact Zl fun n=>
  mul_le_mul_of_nonneg_right
   (wJ n uh)
   (Xf _).le
lemma Gp
  (uh:ℕ):
  Tendsto
   (fun n:ℕ=>
    ZE (n:ℝ)^uh/
     (n:ℝ)^((1:ℝ)/2))
   atTop (nhds 0):=by
 have q5:=
  (isLittleO_log_rpow_rpow_atTop (uh:ℝ)
    (by norm_num:(0:ℝ)<1/2)).tendsto_div_nhds_zero
 have Dl:=
  q5.comp (YA (R:=ℝ))
 simpa[U7,Yv] using Dl
lemma KO
  (n:ℕ) (hn:2≤n):
  d5 n / (n:ℝ)^2≤
   (6 / ZE 2)*
     (ZE (n:ℝ)^4/
       (n:ℝ)^((1:ℝ)/2)):=by
 have adM:(0:ℝ)<ZE 2:=Wg (by norm_num)
 have Qw:(0:ℝ)< (n:ℝ):=by
  exact_mod_cast (by omega:0<n)
 have amB:(1:ℝ)≤(n:ℝ):=by
  exact_mod_cast (by omega:1≤n)
 have JX:(0:ℝ)<ZE (n:ℝ):=
  Wg (by exact_mod_cast (by omega:1<n))
 have aaZ:ZE (2:ℝ)≤ZE (n:ℝ):=
  YP (by norm_num) (by exact_mod_cast hn)
 have adN:=TQ n 2
 simp g7 [Real.logb,Nat.cast_ofNat]at adN
 have aj4:(1:ℝ)≤ZE (n:ℝ)/ZE 2:=
  (Tn adM).mpr (by simpa using aaZ)
 have aj5:
   (Yo 2 n:ℝ)+1≤
    2*(ZE (n:ℝ)/ZE 2):=by
  linarith
 have amC:(YZ n:ℝ)≤(n:ℝ)^(1/2:ℝ):=by
  rw[← T8]
  exact UB
 have acy:0< (n:ℝ)^(1/2:ℝ):=by positivity
 have ae5:
   (n:ℝ)^(1/2:ℝ)*(n:ℝ)^(1/2:ℝ)=n:=by
  rw[← Real.rpow_add Qw]
  norm_num
 have Qy:
   (n :ℝ)^(1/2:ℝ)/(n:ℝ)=
    1/(n:ℝ)^(1/2:ℝ):=by
  apply (Wj Qw.ne' acy.ne').mpr
  simpa using ae5
 unfold d5
 calc
  (3 * (n:ℝ)*(YZ n:ℝ)*
     ((Yo 2 n:ℝ)+1)*(ZE (n:ℝ))^3)/
     (n:ℝ)^2≤
    (3 * (n:ℝ)*(n:ℝ)^(1/2:ℝ)*
      (2 *(ZE (n:ℝ)/ZE 2))*
        (ZE (n:ℝ))^3)/(n:ℝ)^2:=by
      gcongr
  _ = (6/ZE 2)*(ZE (n:ℝ))^4*
    ((n:ℝ)^(1/2:ℝ)/(n:ℝ)):=by
    field_simp
    ring
  _ = (6/ZE 2)*
    (ZE (n:ℝ)^4/(n:ℝ)^(1/2:ℝ)):=by
    rw[Qy]
    ring
lemma oH
  (uh:ℕ):
  Tendsto
   (fun n:ℕ=>
    (aE n:ℝ)^uh*
     (d5 n/(n:ℝ)^2))
   atTop (nhds 0):=by
 have abE:=
  (Gp
    (12*uh+4)).const_mul (6/ZE 2)
 apply Zq
  (Zl fun n=>by
    unfold d5
    positivity)
  _ (by simpa using abE)
 filter_upwards [eventually_ge_atTop 2] with n hn
 have Ry:=wJ n uh
 have iJ:=KO n hn
 calc
  (aE n : ℝ)^uh*
    (d5 n/(n:ℝ)^2)≤
   Real.log (n:ℝ)^(12*uh)*
    ((6 /ZE 2)*
      (ZE (n:ℝ)^4/
        (n:ℝ)^((1:ℝ)/2))):=by
   apply mul_le_mul Ry iJ
   · unfold d5
     positivity
   · positivity
  _ = (6 / ZE 2)*
    (ZE (n:ℝ)^(12*uh+4)/
      (n:ℝ)^((1:ℝ)/2)):=by
   rw[pow_add]
   ring
  _ = (6 / ZE 2)*
    (ZE (n:ℝ)^(12*uh+4)/
      (n:ℝ)^((2:ℝ)⁻¹)):=by
   norm_num
lemma LL
  (bF:ℕ) (dO:0<bF):
  (GoldbachChain.nP bF).card≤4*bF^2:=by
 have kB :
   (GoldbachChain.nP bF).card≤
     bF*(3*bF+1):=by
  calc
   (GoldbachChain.nP bF).card≤
      (ZM 1 bF×ˢ
        ZM (-(bF:ℤ)) (2*bF)).card:=
     YV (Uw _ _)
   _ =(ZM 1 bF).card*
      (ZM (-(bF:ℤ)) (2*bF)).card:=
     Wq _ _
   _ =bF*(3*bF+1):=by
     rw[Nat.card_Icc,Int.card_Icc]
     congr 1
     omega
 calc
  (GoldbachChain.nP bF).card≤
    bF*(3*bF+1):=kB
  _≤4*bF^2:=by nlinarith
lemma Mz
  (cE bF:ℕ) (dO:0<bF):
  (aZ cE bF).card≤
    8*cE*bF^2:=by
 have iW:=
  LL bF dO
 unfold aZ
 calc
  ((((GoldbachChain.nP bF).product
     (Finset.range cE)).product
       (Finset.Icc (0:ℤ) 1)).image fun t=>
         (t.1.1.1,
           t.1.1.2+t.2*(t.1.1.1:ℤ),
           (t.1.2:ℤ))).card≤
     (((GoldbachChain.nP bF).product
       (ZC cE)).product
         (ZM (0:ℤ) 1)).card:=
    Uz
  _ =(GoldbachChain.nP bF).card*cE*2:=by
    simp
  _ ≤ (4*bF^2)*cE*2:=by
    exact X4 2
     (X4 cE iW)
  _=8*cE*bF^2:=by ring
lemma rE
  (cE bF:ℕ) (dO:0<bF):
  (cZ cE
    (aZ cE bF)).card≤
      8*cE*bF^2:=by
 exact Uz.trans
  (Mz
    cE bF dO)
lemma xQ
  (S:Finset ℕ) (aD bF:ℕ)
  (bU:0<aD)
  (dO:aD ≤bF)
  (aV:∀ p∈S,p.Prime):
  (aF S aD)^3≤
    ((∏ p∈S,p)*bF)^3:=by
 let W:ℕ:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aV p hp).pos
 have Je:XZ aD W∣aD *W:=by
  apply TY
  · exact dvd_mul_right aD W
  · exact WD W aD
 have kB:XZ aD W≤aD *W:=
  YS (YW bU hW) Je
 have kD:aD *W≤W*bF:=by
  nlinarith[X4 W dO]
 apply W5
 exact kB.trans kD
lemma x9
  (cE:ℕ) (c:ℝ) (hc:0<c)
  (GD:ℕ):
  Tendsto
   (fun n :ℕ=>
    ((cZ cE
      (aZ cE
         (aE n))).card:ℝ)*
      ((cE*aE n:ℕ):ℝ)^3*
      (aE n:ℝ)^GD *
      ZV (-c*ZE (n:ℝ)^((1:ℝ)/10)))
   atTop (nhds 0):=by
 have abE:=
  (HW
    c hc (GD +5)).const_mul
     (8*(cE:ℝ)^4)
 apply Zq
  (Zl fun n=>by positivity)
  _ (by simpa using abE)
 filter_upwards
  [(tendsto_atTop.1 iE 1)]
   with n dO
 let P:=aE n
 have vE:=rE
  cE P dO
 calc
  ((cZ cE
     (aZ cE P)).card:ℝ)*
     ((cE*P:ℕ):ℝ)^3*
     (P:ℝ)^GD *
     ZV (-c*ZE (n:ℝ)^((1:ℝ)/10))≤
    ((8 *cE*P^2:ℕ):ℝ)*
      ((cE*P:ℕ):ℝ)^3*
      (P:ℝ)^GD *
      ZV (-c*ZE (n:ℝ)^((1:ℝ)/10)):=by
        gcongr
  _ = (8 * (cE:ℝ)^4)*
     ((P:ℝ)^(GD +5)*
       ZV (-c*ZE (n:ℝ)^((1:ℝ)/10))):=by
    push_cast
    ring
  _ = (8 * (cE:ℝ)^4)*
     ((aE n:ℝ)^(GD +5)*
       ZV (-(c*ZE (n:ℝ)^((10:ℝ)⁻¹)))):=by
    simp[P,neg_mul]
end Erdos689
end
section
open Filter Finset
open scoped Topology
namespace Erdos689
lemma t6
  (S:Finset ℕ) (aD residue p:ℕ)
  (aee:∀ s∈S,s.Prime)
  (hp:p.Prime)
  (jM:p % aF S aD =residue)
  (qH:ZD residue
   (aF S aD)):
  p∉S:=by
 let L:=aF S aD
 have alL:ZD p L:=by
  apply (Zn p L).mp
  simpa[L,jM] using qH
 intro hpS
 have QZ:p∣∏ s∈S,s:=
  Z6 (fun s:ℕ=>s) hpS
 have hpL:p∣L:=dvd_trans QZ
  (d7 S aD).2
 exact (hp.coprime_iff_not_dvd.mp alL) hpL
lemma KQ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n a aD residue:ℕ)
  (aV:∀ p∈S,p.Prime)
  (ha:0<a)
  (qH:ZD residue
   (aF S aD))
  (abF:e8 S b (2*(a*residue))=0):
  (f8 S b n a).filter
    (fun t=>t % aF S aD =residue)=
    ((ZJ 1 (n/(2*a)+1)).filter
      (fun t=>t % aF S aD =residue)).filter
        Z7:=by
 classical
 let L:=aF S aD
 have lT:0<2*a:=by omega
 ext t
 constructor
 · intro ht
   obtain ⟨wP,Jv⟩:=ZB.mp ht
   obtain ⟨lQ,vH,_,oX,_⟩:=
    ZB.mp wP
   have pJ:t≤n/(2*a):=by
    apply (Zt lT).mpr
    convert oX using 1
    ring
   apply ZB.mpr
   refine ⟨ZB.mpr
    ⟨Zv.mpr ⟨(ZK.mp lQ).1,
     by omega⟩,Jv⟩,vH⟩
 · intro ht
   obtain ⟨Ox,vH⟩:=ZB.mp ht
   obtain ⟨lQ,Jv⟩:=ZB.mp Ox
   obtain ⟨adW,akv⟩:=Zv.mp lQ
   have pJ:t≤n/(2*a):=by omega
   have aa4:t *(2*a)≤n:=
    (Zt lT).mp pJ
   have oX:2*(a*t)≤n:=by
    convert aa4 using 1
    ring
   have htn:t≤n:=by nlinarith
   have gd:=t6
    S aD residue t aV vH Jv qH
   have e4:e8 S b (2*(a*t))=0:=by
    have OJ:= oG
     S b aD (2*a) t
    have i7:2*(a*t)=(2*a)*t:=by ring
    have jS:2*(a*residue)=(2*a)*residue:=by ring
    rw[i7,OJ,Jv, ← jS]
    exact abF
   apply ZB.mpr
   refine ⟨?_,Jv⟩
   apply ZB.mpr
   exact ⟨ZK.mpr ⟨adW,htn⟩,
    vH,gd,oX,e4⟩
lemma JH
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n d aD residue:ℕ)
  (aV:∀ p∈S,p.Prime)
  (hd:0<d)
  (qH:ZD residue
   (aF S aD))
  (abF:e8 S b (2*(2*d*residue))=0):
  (fq S b n d).filter
    (fun t=>t % aF S aD =residue)=
    ((ZJ 1 (n/(4*d)+1)).filter
      (fun t=>t % aF S aD =residue)).filter
        Z7:=by
 classical
 let L:=aF S aD
 have lT:0<4*d:=by omega
 ext t
 constructor
 · intro ht
   obtain ⟨wP,Jv⟩:=ZB.mp ht
   obtain ⟨lQ,vH,_,oX,_⟩:=
    ZB.mp wP
   have pJ:t≤n/(4*d):=by
    apply (Zt lT).mpr
    convert oX using 1
    ring
   apply ZB.mpr
   refine ⟨ZB.mpr
    ⟨Zv.mpr ⟨(ZK.mp lQ).1,
     by omega⟩,Jv⟩,vH⟩
 · intro ht
   obtain ⟨Ox,vH⟩:=ZB.mp ht
   obtain ⟨lQ,Jv⟩:=ZB.mp Ox
   obtain ⟨adW,akv⟩:=Zv.mp lQ
   have pJ:t≤n/(4*d):=by omega
   have aa4:t *(4*d)≤n:=
    (Zt lT).mp pJ
   have oX:2*(2*d*t)≤n:=by
    convert aa4 using 1
    ring
   have htn:t≤n:=by nlinarith
   have gd:=t6
    S aD residue t aV vH Jv qH
   have e4:e8 S b (2*(2*d*t))=0:=by
    have OJ:= oG
     S b aD (4*d) t
    have i7:2*(2*d*t)=(4*d)*t:=by ring
    have jS:2*(2*d*residue)=(4*d)*residue:=by ring
    rw[i7,OJ,Jv, ← jS]
    exact abF
   apply ZB.mpr
   refine ⟨?_,Jv⟩
   apply ZB.mpr
   exact ⟨ZK.mpr ⟨adW,htn⟩,
    vH,gd,oX,e4⟩
lemma Fz
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J aR aD residue:ℕ) (τ ell:ℝ)
  (e4:aR∈fD S b J)
  (k_:residue % (∏ p∈S,p)=aR):
  (e9 S b n J aR τ ell).filter
    (fun t=>t % aF S aD =residue)=
    ((ZJ (dS τ n)
       (c9 τ ell n)).filter
      (fun t=>t % aF S aD =residue)).filter
        Z7:=by
 classical
 rw [r3
  S b n J aR τ ell e4]
 let W:=∏ p∈S,p
 let L:=aF S aD
 have aa9:W∣L:=
  (d7 S aD).2
 ext t
 simp g7 [ZB]
 constructor
 · rintro ⟨⟨⟨ht,_⟩,vH⟩,Jv⟩
   exact ⟨⟨ht,Jv⟩,vH⟩
 · rintro ⟨⟨ht,Jv⟩,vH⟩
   have aeu:t % W=aR:=by
    calc
     t % W=(t % L) % W:=(YI t aa9).symm
     _=residue % W:=by rw[Jv]
     _=aR:=k_
   exact ⟨⟨⟨ht,aeu⟩,vH⟩,Jv⟩
lemma MA
  (S:Finset ℕ) (aD:ℕ) (aP:ℤ)
  (bU:0<aD)
  (aV:∀ p∈S,p.Prime):
  (aP : ℝ)/ aD =
   ((aP *
     ((aF S aD / aD:ℕ):ℤ)
       :ℤ):ℝ)/
     (aF S aD:ℝ):=by
 let L:=aF S aD
 have hL:0<L:=
  lN S aD bU aV
 have pH:aD ∣L:=
  (d7 S aD).1
 have vG:aD *(L/ aD)=L:=
  Zb pH
 have acf:= congrArg (fun k:ℕ=> (k:ℝ)) vG
 push_cast at acf
 have afg:(aD:ℝ)≠0:=by exact_mod_cast bU.ne'
 have acW:(L:ℝ)≠0:=by exact_mod_cast hL.ne'
 change
  (aP:ℝ)/ aD =
   ((aP*((L/ aD:ℕ):ℤ):ℤ):ℝ)/L
 norm_num g7 [Xh,Zw]
 apply (Wj afg acW).mpr
 rw[← acf]
 ring
lemma tK
  (S:Finset ℕ) (aD:ℕ)
  (aP dH lift:ℤ)
  (bU:0<aD)
  (aV:∀ p∈S,p.Prime):
  (aP : ℝ) / aD -
    (dH:ℝ)/(((∏ p∈S,p):ℕ):ℝ)+(lift:ℝ)=
   ((aP *
      ((aF S aD / aD:ℕ):ℤ) -
     dH *
      ((aF S aD /
        (∏ p∈S,p):ℕ):ℤ)+
     lift *(aF S aD:ℤ):ℤ):ℝ)/
      (aF S aD:ℝ):=by
 let W:ℕ:=∏ p∈S,p
 let L:=aF S aD
 have hW:0<W:=ZL fun p hp=> (aV p hp).pos
 have hL:0<L:=lN
  S aD bU aV
 have aa9:W∣L:=
  (d7 S aD).2
 have ajf:W*(L/W)=L:=Zb aa9
 have abG:= congrArg (fun k:ℕ=> (k:ℝ)) ajf
 push_cast at abG
 have alM:(W:ℝ)≠0:=by exact_mod_cast hW.ne'
 have acW:(L:ℝ)≠0:=by exact_mod_cast hL.ne'
 have kB:=MA
  S aD aP bU aV
 have kD:
   (dH:ℝ)/W=
    ((dH*((L/W:ℕ):ℤ):ℤ):ℝ)/L:=by
  norm_num g7 [Xh,Zw]
  apply (Wj alM acW).mpr
  rw[← abG]
  ring
 have aeS:
   (lift:ℝ)=((lift *(L:ℤ):ℤ):ℝ)/L:=by
  norm_num g7 [Xh,Zw]
  field_simp
 change
  (aP : ℝ)/ aD - (dH:ℝ)/W+(lift:ℝ)=
   ((aP *((L/ aD:ℕ):ℤ) -
     dH*((L/W:ℕ):ℤ)+lift *(L:ℤ):ℤ):ℝ)/L
 rw[kB,kD,aeS]
 norm_num g7 [Int.cast_add,Int.cast_sub,Xh,Zw]
 ring
end Erdos689
end
section
open Filter Finset
open scoped Topology
namespace Erdos689
def gJ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J aR a d aD dW d9 dY:ℕ)
  (τ ell:ℝ) (α:ℝ):ℂ:=
 aO
   ((e9 S b n J aR τ ell).filter
     (fun t=>t % aF S aD =
       dW))
   (fun k=> ((ZA k:ℝ):ℂ))
   1 α*
  aO
   ((f8 S b n a).filter
     (fun t=>t % aF S aD =
       d9))
   (fun k=> ((ZA k:ℝ):ℂ))
   (a:ℤ) α*
  aO
   ((fq S b n d).filter
     (fun t=>t % aF S aD =
       dY))
   (fun k=> ((ZA k:ℝ):ℂ))
   (-2*(d:ℤ)) α
def j8
  (S:Finset ℕ)
  (n a d aD dW d9 dY:ℕ)
  (τ ell:ℝ) (kL:ℤ) (β:ℝ):ℂ:=
 e7
   (dS τ n)
   (c9 τ ell n)
   (aF S aD)
   dW 1 kL β *
  e7
   1 (n/(2*a)+1)
   (aF S aD)
   d9 (a:ℤ) kL β *
  e7
   1 (n/(4*d)+1)
   (aF S aD)
   dY (-2*(d:ℤ)) kL β
lemma DN
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J aR a d aD dW d9 dY:ℕ)
  (τ ell:ℝ) (aP dH lift:ℤ) (β:ℝ)
  (aV:∀ p∈S,p.Prime)
  (bU:0<aD)
  (ha:0<a) (hd:0<d)
  (e4:aR∈fD S b J)
  (yA:dW % (∏ p∈S,p)=aR)
  (m6:ZD d9
   (aF S aD))
  (lV:ZD dY
   (aF S aD))
  (NC:e8 S b (2*(a*d9))=0)
  (ME:e8 S b (2*(2*d*dY))=0):
  gJ S b n J aR a d aD
   dW d9 dY τ ell
    ((aP:ℝ)/ aD -
      (dH:ℝ)/(((∏ p∈S,p):ℕ):ℝ)+
      (lift:ℝ)+β)=
   nT
    (aF S aD)
    dW d9 dY a d
    (dS τ n)
    (c9 τ ell n)
    1 (n/(2*a)+1)
    1 (n/(4*d)+1)
    (aP *
       ((aF S aD /
         aD:ℕ):ℤ) -
      dH *
       ((aF S aD /
         (∏ p∈S,p):ℕ):ℤ)+
      lift *(aF S aD:ℤ))
    β:=by
 unfold gJ
  nT
 rw [Fz
   S b n J aR aD dW τ ell
    e4 yA,
  KQ
   S b n a aD d9 aV ha m6 NC,
  JH
   S b n d aD dY aV hd lV ME,
  tK
   S aD aP dH lift bU aV]
def f6
  (n:ℕ):ℝ:=
 3 *((n:ℝ)*ZE n)^2*
  ((YZ n:ℝ)*(Yo 2 n+1)*ZE n)
lemma Lm (hOMAStop1 : _root_.v8)
  (B:ℝ) (hB:1≤B):
  ∃ c C : ℝ, 0 < c ∧ 0 <C∧∃ N₀:ℕ,
   ∀ N : ℕ, N₀ ≤ N →
    ∀ eO eD g5 gI i9 g9:ℕ,
       eO≤eD→eD ≤N→
       g5≤gI→ gI≤N→
       i9≤g9→ g9≤N→
       ∀ bD : ℕ, 0 < bD→
        (bD:ℝ)≤ZE N^B→
        ∀ dW d9 dY : ℕ,
         dW<bD→
         d9<bD→
         dY<bD→
         ZQ dW bD =1→
         ZQ d9 bD =1→
         ZQ dY bD =1→
         ∀ a d : ℕ, ∀ aP:ℤ,∀ β:ℝ,
              ‖nT
                 bD dW d9 dY a d
                 eO eD g5 gI
                 i9 g9 aP β -
               (e7
                  eO eD bD dW 1 aP β *
                 e7
                  g5 gI bD d9
                   (a:ℤ) aP β *
                 e7
                  i9 g9 bD dY
                   (-2*(d:ℤ)) aP β)‖ ≤
               i8
                 c C N bD dW d9 dY a d
                 eO eD g5 gI
                 i9 g9 aP β+
               f6 N:=by
 obtain ⟨c,C,hc,hC,N₀,yW⟩:=
  (CJ (hOMAStop1:=hOMAStop1)) B hB
 refine ⟨c,C,hc,hC,N₀,?_⟩
 intro N hN eO eD g5 gI i9 g9
  K8 rJ aa2 tA aaz rO
  bD f9 RY dW d9 dY
  Kt Mc Ny
  oM m6 lV a d aP β
 let zK:=nT
  bD dW d9 dY a d
  eO eD g5 gI
  i9 g9 aP β
 let von:=AR
  bD dW d9 dY a d
  eO eD g5 gI
  i9 g9 aP β
 let smooth:=
  e7
       eO eD bD dW 1 aP β *
   e7
       g5 gI bD d9 (a:ℤ) aP β *
   e7
       i9 g9 bD dY
        (-2*(d:ℤ)) aP β
 have aob:=yW N hN
  eO eD g5 gI i9 g9
  K8 rJ aa2 tA
  aaz rO bD f9 RY
  dW d9 dY
  Kt Mc Ny
  oM m6 lV a d aP β
 have aoZ :
   ‖von - smooth‖ ≤
       i8
        c C N bD dW d9 dY a d
        eO eD g5 gI
        i9 g9 aP β:=by
  exact aob
 have akw:=K_
  bD dW d9 dY a d N
   eO eD g5 gI i9 g9
       rJ tA rO aP β
 have aoc:
   ‖zK - von‖ ≤f6 N:=by
  rw[norm_sub_rev]
  exact akw
 change ‖zK - smooth‖ ≤_
 calc
  ‖zK - smooth‖ = ‖(zK - von)+(von - smooth)‖ :=by
   congr 1
   ring
  _≤ ‖zK - von‖ + ‖von - smooth‖ :=norm_add_le _ _
  _≤_:=by linarith
lemma DQ (hOMAStop1 :_root_.v8)
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aV:∀ p∈S,p.Prime):
  ∃ c C : ℝ, 0 < c ∧ 0<C∧
   ∀ᶠ n : ℕ in Xn,
    ∀ (J aR a d aD dW d9 dY:ℕ)
     (τ ell:ℝ),
     0<aD→aD ≤aE n→
     0<a→0<d→
     aR∈fD S b J→
     dW % (∏ p∈S,p)=aR→
     dW<aF S aD→
     d9<aF S aD→
     dY<aF S aD→
     ZD dW
      (aF S aD)→
     ZD d9
      (aF S aD)→
     ZD dY
      (aF S aD)→
     e8 S b (2*(a*d9))=0→
     e8 S b (2*(2*d*dY))=0→
     dS τ n≤ c9 τ ell n→
     c9 τ ell n≤n→
     n/(2*a)+1≤n→
     n/(4*d)+1≤n→
     ∀ aP dH lift :ℤ,∀ β:ℝ,
      let L:=aF S aD
      let kL:ℤ:=aP*((L/ aD:ℕ):ℤ) -
       dH*((L/(∏ p∈S,p):ℕ):ℤ)+lift *(L:ℤ)
      ‖gJ
               S b n J aR a d aD
               dW d9 dY τ ell
                ((aP:ℝ)/ aD -
                  (dH:ℝ)/(((∏ p∈S,p):ℕ):ℝ)+
                  (lift:ℝ)+β) -
              j8
               S n a d aD dW d9 dY
                τ ell kL β‖ ≤
       i8
              c C n L dW d9 dY a d
              (dS τ n)
              (c9 τ ell n)
              1 (n/(2*a)+1)
              1 (n/(4*d)+1)
              kL β+
       f6 n:=by
 obtain ⟨c,C,hc,hC,N₀,yW⟩:=
  (Lm (hOMAStop1:=hOMAStop1))
    (13:ℝ) (by norm_num)
 refine ⟨c,C,hc,hC,?_⟩
 filter_upwards
  [eventually_ge_atTop N₀,
   zj
    S aV] with n hn OZ
 intro J aR a d aD dW d9 dY
  τ ell bU dO ha hd e4 k_
  Kt Mc Ny
  oM m6 lV NC ME
  K8 rJ tA rO
  aP dH lift β
 let L:=aF S aD
 let kL:ℤ:=aP*((L/ aD:ℕ):ℤ) -
  dH*((L/(∏ p∈S,p):ℕ):ℤ)+lift *(L:ℤ)
 have hL:0<L:=lN
  S aD bU aV
 have RY:(L:ℝ)≤ZE (n:ℝ)^(13:ℝ):=by
  rw [show (13:ℝ)=((13:ℕ):ℝ) by norm_num,
   Yv]
  exact OZ aD bU dO
 have ahi:1≤n/(2*a)+1:=Sd 1 _
 have af2:1≤n/(4*d)+1:=Sd 1 _
 have mL:=DN
  S b n J aR a d aD dW d9 dY
   τ ell aP dH lift β aV bU ha hd
   e4 k_ m6 lV
       NC ME
 have Md:=yW n hn
  (dS τ n)
  (c9 τ ell n)
  1 (n/(2*a)+1)
  1 (n/(4*d)+1)
  K8 rJ ahi tA
    af2 rO L hL RY
  dW d9 dY
    Kt Mc Ny
    oM m6 lV a d kL β
 change
  ‖gJ S b n J aR a d aD
   dW d9 dY τ ell
       ((aP:ℝ)/ aD -
         (dH:ℝ)/(((∏ p∈S,p):ℕ):ℝ)+
         (lift:ℝ)+β) -
   j8
       S n a d aD dW d9 dY
        τ ell kL β‖ ≤_
 rw[mL]
 exact Md
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def c5 (a n:ℕ):Finset ℕ:=
 ZJ 1 (n/(2*a)+1)
def cT (d n:ℕ):Finset ℕ:=
 ZJ 1 (n/(4*d)+1)
def dG
  (τ ell:ℝ) (n:ℕ):Finset ℕ:=
 ZJ (dS τ n)
  (c9 τ ell n)
lemma CY
  (a d n:ℕ) (τ ell:ℝ)
  (ha:0<a) (hd:0<d)
  (lC:0<τ) (j6:0<ell)
  (jL:τ+ell< (1:ℝ)/10):
  dQ
    (ZJ (mo a n+1)
      (2*mo a n+1))
    (ZJ 1 (n+1))
    (dG τ ell n)
    a (2*d)⊆
   dQ
    (c5 a n)
    (cT d n)
    (dG τ ell n)
    a (2*d):=by
 intro v hv
 obtain ⟨jY,BX⟩:=ZB.mp hv
 obtain ⟨i7,o8⟩:=ZH.mp jY
 obtain ⟨dM,nS⟩:=ZH.mp o8
 have af3:=JR
  a n v.1 ha i7
 have afh:=
  (rP
    τ ell n v.2.2 lC.le j6.le).mp nS
 have anp:5*(a*v.1)≤n:=by
  have q5:(5:ℝ)*(a*v.1:ℕ)≤n:=by
   nlinarith[af3.2]
  exact_mod_cast q5
 have anq:10*v.2.2≤n:=by
  have q5:(10:ℝ)*v.2.2≤n:=by
   have aj9:=
    mul_le_mul_of_nonneg_right jL.le
       (show (0:ℝ)≤n by positivity)
   nlinarith[afh.2]
  exact_mod_cast q5
 have aic:2*(a*v.1)≤n:=by omega
 have af4:4*d*v.2.1≤n:=by
  nlinarith[BX]
 have aev:0<v.1:=by
  have h:=(Zv.mp i7).1
  omega
 have ac4:0<v.2.1:=
  (Zv.mp dM).1
 unfold dQ
 apply ZB.mpr
 refine ⟨ZH.mpr ⟨?_,
  ZH.mpr ⟨?_,nS⟩⟩,BX⟩
 · unfold c5
   apply Zv.mpr
   refine ⟨aev,?_⟩
   have pJ:v.1≤n/(2*a):=by
    apply (Zt (by omega)).mpr
    nlinarith[aic]
   omega
 · unfold cT
   apply Zv.mpr
   refine ⟨ac4,?_⟩
   have pJ:v.2.1≤n/(4*d):=by
    apply (Zt (by omega)).mpr
    nlinarith[af4]
   omega
lemma Bz
  (a d:ℕ) (τ ell:ℝ)
  (ha:0<a) (hd:0<d)
  (lC:0<τ) (j6:0<ell)
  (jL:τ+ell< (1:ℝ)/10):
  ∀ᶠ n : ℕ in atTop,
   ell *(n:ℝ)^2/(160*(a:ℝ)*d)≤
    ((dQ
      (c5 a n)
      (cT d n)
      (dG τ ell n)
      a (2*d)).card:ℝ):=by
 filter_upwards
  [y9
   a d τ ell ha hd lC j6 jL] with n IZ
 apply IZ.trans
 exact_mod_cast YV
  (CY
    a d n τ ell ha hd lC j6 jL)
def b8
  (a d n:ℕ) (τ ell β:ℝ):ℂ:=
 aO
   (dG τ ell n)
   (fun _=>1) 1 β *
  aO
   (c5 a n)
   (fun _=>1) (a:ℤ) β *
  aO
   (cT d n)
   (fun _=>1) (-2*(d:ℤ)) β
lemma FH
  (a d n:ℕ) (τ ell:ℝ):
  (∫ β in (0:ℝ)..1,
    b8 a d n τ ell β)=
     ((dQ
       (c5 a n)
       (cT d n)
       (dG τ ell n)
       a (2*d)).card:ℂ):=by
 exact JS
  (dS τ n)
  (c9 τ ell n)
  1 (n/(2*a)+1)
  1 (n/(4*d)+1)
  a d
def jr
  (bD dW d9 dY a d:ℕ)
  (kL:ℤ):ℂ:=
 GoldbachChain.e
   ((dW:ℝ)*kL/bD)*
  GoldbachChain.e
   (((a:ℝ)*d9)*kL/bD)*
  GoldbachChain.e
   ((((-2*(d:ℤ):ℤ):ℝ)*dY)*
     kL/bD)
lemma FI
  (S:Finset ℕ)
  (n a d aD dW d9 dY:ℕ)
  (τ ell:ℝ) (kL:ℤ) (β:ℝ):
  j8
    S n a d aD dW d9 dY
    τ ell kL β=
   jr
     (aF S aD)
     dW d9 dY a d kL*
    (1 /((aF S aD).totient:ℂ))^3*
      b8 a d n τ ell β:=by
 unfold j8
  e7
  jr
  b8
  dG
  c5
  cT
 simp g7 [U5,one_mul,Zw]
 ring
lemma JI
  (cE bF aD:ℕ)
  (aP dH:ℤ):
  (volume (dN cE bF aD
    aP dH)).toReal=
     2/((aD:ℝ)*(bF+1)):=by
 unfold dN
 rw[U3,ENNReal.toReal_ofReal (by positivity)]
 ring
lemma CZ
  (cE bF aD:ℕ)
  (aP dH:ℤ):
  (volume (dN cE bF aD
    aP dH∩ZR (0:ℝ) 1)).toReal≤
     2/((aD:ℝ)*(bF+1)):=by
 have ajg :
   volume (dN cE bF aD
    aP dH∩ZR (0:ℝ) 1)≤
    volume (dN cE bF aD
     aP dH):=
  measure_mono Zu
 calc
  (volume (dN cE bF aD
    aP dH∩ZR (0:ℝ) 1)).toReal≤
     (volume (dN cE bF aD
       aP dH)).toReal:=by
    apply ENNReal.toReal_mono _ ajg
    unfold dN
    rw[U3]
    exact ENNReal.ofReal_ne_top
  _ =_:=JI
    cE bF aD aP dH
lemma oW
  (lower :ℕ→ℕ) (κ:ℝ) (tD:0<κ)
  (j5:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ))
  (cE:ℕ):
  ∀ᶠ n : ℕ in atTop,
    ∀ aD : ℕ, 0<aD→
     ∀ aP dH :ℤ,
      (volume (dN cE
        (b7 lower n) aD
        aP dH∩ZR (0:ℝ) 1)).toReal*n≤
          2 *(aE n:ℝ)/
              (κ*aD):=by
 filter_upwards
  [uq
   lower κ tD j5] with n KG
 intro aD bU aP dH
 have Dp:(0:ℝ)<aD:=by
  exact_mod_cast bU
 have DS:
   (0:ℝ)< (b7 lower n:ℝ)+1:=by
  positivity
 have ahj:
   (n :ℝ)/((b7 lower n:ℝ)+1)≤
       (aE n:ℝ)/κ:=by
  exact_mod_cast KG
 have aaQ:=
  CZ
   cE (b7 lower n)
   aD aP dH
 calc
  (volume (dN cE
       (b7 lower n) aD
       aP dH∩ZR (0:ℝ) 1)).toReal*n≤
    (2 /((aD:ℝ)*
       (b7 lower n+1)))*n:=by
       exact mul_le_mul_of_nonneg_right aaQ (by positivity)
  _ = (2 /(aD:ℝ))*
        ((n:ℝ)/(b7 lower n+1)):=by
    field_simp[ne_of_gt Dp,ne_of_gt DS]
  _ ≤ (2 /(aD:ℝ))*
        ((aE n:ℝ)/κ):=by
    exact mul_le_mul_of_nonneg_left ahj (by positivity)
  _ = 2 *(aE n:ℝ)/
        (κ*aD):=by ring
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def Ck
  (length:ℕ) (b9:ℝ):ℝ:=
 if b9 - (round b9:ℝ)=0 then (length:ℝ)
 else min (length:ℝ)
  (1/(2* |b9 - (round b9:ℝ)|))
lemma LO
  (lower upper :ℕ) (b9:ℤ) (β:ℝ):
  ‖aO (ZJ lower upper)
   (fun _=>1) b9 β‖ ≤
     Ck (upper - lower)
      ((b9:ℝ)*β):=by
 have ahk:=GoldbachChain.MinSum.aaH
  ((b9:ℝ)*β) lower upper
 unfold aO Ck
 simpa g7 [one_mul,mul_one,X7,mul_comm,Sh] using ahk
lemma Ni
  (δ β:ℝ) (hδ:0<δ)
  (j5:δ≤β) (jR:β≤1 - δ):
  δ≤ |β - (round β:ℝ)| :=by
 by_cases alN:round β≤(0:ℤ)
 · have o7:(round β:ℝ)≤ 0:=by exact_mod_cast alN
   rw[abs_of_nonneg (by linarith)]
   linarith
 · have akx:(1:ℤ)≤ round β:=by omega
   have o7:(1:ℝ)≤(round β:ℝ):=by
    exact_mod_cast akx
   rw[abs_of_nonpos (by linarith)]
   linarith
lemma O0
  (n:ℕ) (τ ell δ β:ℝ) (hδ:0<δ)
  (hβ:β∈Zy δ (1 - δ)):
  ‖aO
   (dG τ ell n)
   (fun _=>1) 1 β‖ ≤1/(2*δ):=by
 have aie:=Ni
  δ β hδ hβ.1 hβ.2
 have aac:β - (round β:ℝ)≠0:=by
  intro i6
  rw[i6,abs_zero]at aie
  linarith
 have ahk:=LO
  (dS τ n)
  (c9 τ ell n) 1 β
 change
  ‖aO
   (ZJ (dS τ n)
     (c9 τ ell n))
   (fun _=>1) 1 β‖ ≤_
 rw [Ck,U5,one_mul,
  if_neg aac]at ahk
 calc
  _ ≤1/(2* |β - (round β:ℝ)|):=
   ahk.trans (min_le_right _ _)
  _ ≤1/(2*δ):=by
   gcongr
lemma Ln
  (a d n:ℕ) (τ ell δ:ℝ)
  (ha:0<a) (hd:0<d) (hδ:0<δ):
  ‖∫ β in Zy δ (1 - δ),
   b8 a d n τ ell β‖ ≤
    (1 / (2*δ))/2*
      (((c5 a n).card:ℝ)+
          ((cT d n).card:ℝ)):=by
 let first:ℝ→ℂ:= fun β=>
  aO
   (dG τ ell n)
   (fun _=>1) 1 β
 let jh:ℝ→ℂ:= fun β=>
  aO
   (c5 a n)
   (fun _=>1) (a:ℤ) β
 let jQ:ℝ→ℂ:= fun β=>
  aO
   (cT d n)
   (fun _=>1) (-2*(d:ℤ)) β
 have kB:Continuous first:=by
  dsimp[first]
  unfold aO GoldbachChain.e
  fun_prop
 have kD:Continuous jh:=by
  dsimp[jh]
  unfold aO GoldbachChain.e
  fun_prop
 have L9:Continuous jQ:=by
  dsimp[jQ]
  unfold aO GoldbachChain.e
  fun_prop
 have q9:Zy δ (1 - δ)⊆ZR (0:ℝ) 1:=by
  intro β hβ
  constructor<;>linarith[hβ.1,hβ.2]
 have OT:=q8
  first jh jQ kB kD L9
  (Zy δ (1 - δ)) measurableSet_Icc q9
  (1/(2*δ)) (by positivity)
  (fun β hβ=>O0
    n τ ell δ β hδ hβ)
 have Dh:(a:ℤ)≠0:=by
  exact_mod_cast (Yf ha)
 have QC:(-2*(d:ℤ))≠0:=by
  exact mul_ne_zero (by norm_num) (by
   exact_mod_cast (Yf hd))
 have Pk:
   (∫ β in (0:ℝ)..1, ‖jh β‖ ^2)=
     ((c5 a n).card:ℝ):=by
  dsimp[jh]
  rw[zL _ _ _ Dh]
  simp
 have U_:
   (∫ β in (0:ℝ)..1, ‖jQ β‖ ^2)=
     ((cT d n).card:ℝ):=by
  dsimp[jQ]
  rw[zL _ _ _ QC]
  simp
 rw[Pk,U_]at OT
 exact OT
lemma GF
  (a d n:ℕ) (τ ell δ:ℝ)
  (ha:0<a) (hd:0<d) (hδ:0<δ):
  ‖∫ β in Zy δ (1 - δ),
   b8 a d n τ ell β‖ ≤
    (n:ℝ)/(2*δ):=by
 have O1:=Ln
  a d n τ ell δ ha hd hδ
 have i7:(c5 a n).card≤n:=by
  simpa[c5] using
   (XT n (2*a))
 have jS:
   (cT d n).card≤n:=by
  simpa[cT] using
   (XT n (4*d))
 have anr :
   ((c5 a n).card:ℝ)≤n:=by
  exact_mod_cast i7
 have am6:
   ((cT d n).card:ℝ)≤n:=by
  exact_mod_cast jS
 calc
  _ ≤ (1 /(2*δ))/2*
   (((c5 a n).card:ℝ)+
     ((cT d n).card:ℝ)):= O1
  _≤(1/(2*δ))/2*((n:ℝ)+n):=by gcongr
  _=(n:ℝ)/(2*δ):=by ring
def cQ
  (lower :ℕ→ℕ) (n aD:ℕ):ℝ:=
 1 /((aD:ℝ)*
  ((b7 lower n:ℝ)+1))
lemma FJ
  (lower :ℕ→ℕ) (n:ℕ)
  (kP:lower n≤n)
  (dO:aE n≤n):
  aE n *
   (b7 lower n+1)≤2*n:=by
 calc
  aE n *
    (b7 lower n+1)=
   aE n*b7 lower n+
    aE n:=by ring
  _ ≤ lower n+aE n:=
   X6
    (DE lower n) _
  _≤n+n:=Nat.add_le_add kP dO
  _=2*n:=by ring
lemma qV
  (lower :ℕ→ℕ) (a d n aD:ℕ) (τ ell:ℝ)
  (ha:0<a) (hd:0<d)
  (hn:0<n) (bU:0<aD)
  (ac5:0<aE n)
  (afi:aE n≤n)
  (kP:lower n≤n):
  ‖∫ β in Zy
    (cQ lower n aD)
    (1 - cQ lower n aD),
   b8 a d n τ ell β‖ /
    (n:ℝ)^2≤
   (aD:ℝ)/(aE n:ℝ):=by
 let δ:= cQ lower n aD
 have Ru:(0:ℝ)<n:=by exact_mod_cast hn
 have Dp:(0:ℝ)<aD:=by
  exact_mod_cast bU
 have DS:(0:ℝ)<aE n:=by
  exact_mod_cast ac5
 have ac6:
   (0:ℝ)< (b7 lower n:ℝ)+1:=by
  positivity
 have hδ:0<δ:=by
  dsimp[δ,cQ]
  positivity
 have O1:=GF
  a d n τ ell δ ha hd hδ
 have ahl:=FJ
  lower n kP afi
 have afj :
   (aE n:ℝ)*
         ((b7 lower n:ℝ)+1)≤
    2*(n:ℝ):=by
  exact_mod_cast ahl
 change
  ‖∫ β in Zy δ (1 - δ),
   b8 a d n τ ell β‖ /
    (n:ℝ)^2≤_
 calc
  _ ≤((n:ℝ)/(2*δ))/(n:ℝ)^2:=by
   exact div_le_div_of_nonneg_right O1 (by positivity)
  _ = ((aD:ℝ)*
    ((b7 lower n:ℝ)+1))/
         (2*n):=by
   dsimp[δ,cQ]
   field_simp
  _ ≤ (aD:ℝ)/(aE n:ℝ):=by
   apply (div_le_div_iff₀ (by positivity) DS).mpr
   nlinarith[mul_le_mul_of_nonneg_left afj
    (le_of_lt Dp)]
lemma oT:
  ∀ᶠ n:ℕ in atTop,aE n≤n:=by
 have Bw:
   ∀ᶠ n:ℕ in atTop,(1:ℝ)*n≤((fun m:ℕ=>m) n:ℝ):=
  Eventually.of_forall (fun _=>by simp)
 have acX:=
  mK
   (fun n:ℕ=>n) 1 (by norm_num) Bw 1 (by norm_num)
 filter_upwards [acX] with n hn
 have Ry:aE n≤
   aE n^3:=
  SZ (by norm_num) _
 exact Ry.trans (by simpa using hn)
lemma qN
  (lower :ℕ→ℕ)
  (kP:∀ᶠ n:ℕ in atTop,lower n≤n)
  (a d:ℕ) (ha:0<a) (hd:0<d)
  (τ ell:ℝ):
  ∀ᶠ n : ℕ in atTop,
   ∀ aD : ℕ,
    0 < aD →aD ≤ c_ n^6→
     ‖∫ β in Zy
       (cQ lower n aD)
       (1 - cQ lower n aD),
      b8 a d n τ ell β‖ /
       (n:ℝ)^2≤
      1/(c_ n:ℝ)^6:=by
 filter_upwards
  [eventually_gt_atTop (0:ℕ),
   (tendsto_atTop.1 ju 1),
   oT,
   kP] with n hn oq KG jR
 intro aD bU MG
 have aea:(0:ℝ)<c_ n:=by
  exact_mod_cast oq
 have dO:0<aE n:=by
  unfold aE
  positivity
 have aa3:=qV
  lower a d n aD τ ell ha hd hn bU
  dO KG jR
 have ahm:(aD:ℝ)≤
   (c_ n:ℝ)^6:=by
  exact_mod_cast MG
 calc
  _≤(aD:ℝ)/(aE n:ℝ):=aa3
  _ ≤ (c_ n:ℝ)^6/
       (aE n:ℝ):=by
   exact div_le_div_of_nonneg_right ahm (by positivity)
  _ =1/(c_ n:ℝ)^6:=by
   unfold aE
   push_cast
   field_simp
lemma r4:
  Tendsto (fun n:ℕ=>1/(c_ n:ℝ)^6)
   atTop (nhds 0):=by
 have oq:
   Tendsto (fun n:ℕ=> (c_ n:ℝ)) atTop atTop:=
  (YA (R:=ℝ)).comp
    ju
 simpa[one_div,inv_pow] using oq.inv_tendsto_atTop.pow 6
def l7
  (cw:ℕ) (lower :ℕ→ℕ)
  (a d n:ℕ) (τ ell:ℝ):ℂ:=
 ∑ aD ∈ ZM 1 (c_ n^6),
  ((aY cw aD:ℝ):ℂ)*
    ∫ β in Zy
      (cQ lower n aD)
      (1 - cQ lower n aD),
     b8 a d n τ ell β
lemma EH
  (cw:ℕ) (lower :ℕ→ℕ)
  (kP:∀ᶠ n:ℕ in atTop,lower n≤n)
  (a d:ℕ) (ha:0<a) (hd:0<d)
  (τ ell:ℝ):
  ∀ᶠ n : ℕ in atTop,
   ‖l7
    cw lower a d n τ ell‖ /(n:ℝ)^2≤
    (1 / (c_ n:ℝ)^6)*
      ∑' aD:ℕ,
       ‖aY
        cw aD‖ :=by
 have Ea:=
  jU cw
 filter_upwards
  [qN
   lower kP a d ha hd τ ell] with n MG
 let F:=ZM 1 (c_ n^6)
 let FK:ℝ:=1/(c_ n:ℝ)^6
 let term :ℕ→ℂ:= fun aD =>
  ((aY cw aD:ℝ):ℂ)*
    ∫ β in Zy
      (cQ lower n aD)
      (1 - cQ lower n aD),
     b8 a d n τ ell β
 have E3 : ∀ aD∈F,
   ‖term aD‖ /(n:ℝ)^2≤
    FK * ‖aY
     cw aD‖ :=by
  intro aD bU
  have aod:1≤aD ∧
    aD ≤ c_ n^6:=
   ZK.mp bU
  have O1:=MG aD (by omega) aod.2
  dsimp[term,FK]
  rw[YN,Yk]
  calc
   ‖aY
        cw aD‖ *
        ‖∫ β in Zy
          (cQ lower n aD)
          (1 - cQ lower n aD),
         b8
          a d n τ ell β‖ /(n:ℝ)^2=
    ‖aY
        cw aD‖ *
        (‖∫ β in Zy
           (cQ lower n aD)
           (1 - cQ lower n aD),
          b8
           a d n τ ell β‖ /(n:ℝ)^2):=by ring
   _ ≤ ‖aY
        cw aD‖ *
         (1/(c_ n:ℝ)^6):=
    mul_le_mul_of_nonneg_left O1 (norm_nonneg _)
   _ =_:=by
    rw[Yq]
    ring
 have R5 :
   (∑ aD ∈F,
     ‖aY cw aD‖)≤
     ∑' aD:ℕ,
      ‖aY
       cw aD‖ :=
  Ea.sum_le_tsum F (fun _ _=>norm_nonneg _)
 change ‖∑ aD∈F,term aD‖ /(n:ℝ)^2≤
  FK*_
 calc
  _ ≤(∑ aD∈F, ‖term aD‖)/(n:ℝ)^2:=
   div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
  _ = ∑ aD∈F,
    (‖term aD‖ /(n:ℝ)^2):=by
   rw[Yt]
  _ ≤ ∑ aD∈F,
   FK * ‖aY
    cw aD‖ :=ZP E3
  _ = FK *∑ aD∈F,
    ‖aY
     cw aD‖ :=by
   rw[Zk]
  _ ≤ FK *∑' aD:ℕ,
    ‖aY
     cw aD‖ :=
   mul_le_mul_of_nonneg_left R5 (by dsimp[FK]; positivity)
lemma DU
  (cw:ℕ) (lower :ℕ→ℕ)
  (kP:∀ᶠ n:ℕ in atTop,lower n≤n)
  (a d:ℕ) (ha:0<a) (hd:0<d)
  (τ ell:ℝ):
  Tendsto
   (fun n:ℕ=>
    ‖l7
     cw lower a d n τ ell‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 have sO :
   Tendsto
    (fun n : ℕ=>
     (1 / (c_ n:ℝ)^6)*
       ∑' aD:ℕ,
          ‖aY
           cw aD‖)
    atTop (nhds 0):=by
  simpa using
   r4.mul_const
    (∑' aD:ℕ,
     ‖aY
      cw aD‖)
 exact Zq
  (Eventually.of_forall (fun n=>by positivity))
  (EH
    cw lower kP a d ha hd τ ell)
  sO
end Erdos689
end
section
open Finset
namespace Erdos689
lemma Dq
  (bD:ℕ) (b9:ℤ)
  (f9:0<bD)
  (lZ:¬ (bD:ℤ)∣b9):
  (∑ t∈ZC bD,
    GoldbachChain.e (((b9:ℝ)*t)/bD))=0:=by
 simpa[lZ] using
  (GoldbachChain.MinorArc.D5
    b9 bD f9.ne')
lemma rF
  (aW aD:ℕ)
  (AG:Squarefree aW)
  (bU:0<aD):
  ZD
   (XZ aD aW/ aD) aD:=by
 let G:=ZQ aW aD
 let L:=XZ aD aW
 have hG:0<G:=Nat.gcd_pos_of_pos_right aW bU
 have tw:aD ∣L:=
  Wa aD aW
 have aif:G∣aW:=Xz aW aD
 have ajh:aD *(L/ aD)=L:=
  Zb tw
 have aji:G*(aW/G)=aW:=
  Zb aif
 have jY:G*L=aD *aW:=by
  simpa[G,L,WG] using
   (Nat.gcd_mul_lcm aD aW)
 have n3 :
   (aD *G)*(L/ aD)=
     (aD *G)*(aW/G):=by
  calc
   (aD *G)*(L/ aD)=
     G*(aD *(L/ aD)):=by ring
   _=G*L:=by rw[ajh]
   _=aD *aW:=jY
   _=aD *(G*(aW/G)):=by rw[aji]
   _=(aD *G)*(aW/G):=by ring
 have abH:L/ aD =aW/G:=
  UO (YW bU hG) n3
 change ZD (L/ aD) aD
 rw[abH]
 exact Vd AG bU.ne'
lemma pI
  (aW aD p:ℕ)
  (hp:p.Prime)
  (AG:Squarefree aW)
  (oE:p∣aW)
  (qE:p^2∣aD):
  p∣XZ aD aW/ aW:=by
 let L:=XZ aD aW
 have aas:aW∣L:=
  SK aD aW
 have aat:p^2∣L:=dvd_trans qE
  (Wa aD aW)
 have ahn:aW/p∣L:=
  dvd_trans (VQ oE) aas
 have cP:ZD (aW/p) p:=by
  have h:=Vd
   AG hp.ne_zero
  simpa[SP oE] using h
 have aew:ZD (p^2) (aW/p):=
  (cP.pow_right 2).symm
 have jY:p^2*(aW/p)∣L:=
  aew.mul_dvd_of_dvd_of_dvd aat ahn
 have O2:p*(aW/p)=aW:=
  Zb oE
 have PX:p^2*(aW/p)=p*aW:=by
  rw[pow_two,X7,O2]
 apply (Yw aas).mpr
 simpa[PX,XN] using jY
lemma Eh
  (aW aD p aP:ℕ)
  (dH lift:ℤ)
  (hp:p.Prime)
  (AG:Squarefree aW)
  (bU:0<aD)
  (oE:p∣aW)
  (qE:p^2∣aD)
  (f4:ZD aP aD):
  ¬ (p : ℤ)∣
   (aP :ℤ)*
     ((XZ aD aW/ aD:ℕ):ℤ) -
    dH *
     ((XZ aD aW/ aW:ℕ):ℤ)+
    lift *(XZ aD aW:ℤ):=by
 let L:=XZ aD aW
 have ND:p∣aD:=
  dvd_trans (by simp:p∣p^2) qE
 have af5:¬ p∣aP:=by
  have cP:= f4.coprime_dvd_right ND
  exact hp.coprime_iff_not_dvd.mp cP.symm
 have aex:ZD (L/ aD) aD:=
  rF
   aW aD AG bU
 have aky:¬ p∣L/ aD:=by
  have cP:=aex.coprime_dvd_right ND
  exact hp.coprime_iff_not_dvd.mp cP.symm
 have aey:p∣L/ aW:=
  pI
   aW aD p hp AG oE qE
 have ajj:p∣L:=dvd_trans ND
  (Wa aD aW)
 have acA:(p:ℤ)∣((L/ aW:ℕ):ℤ):=
  Xm.mpr aey
 have af6:(p:ℤ)∣(L:ℤ):=
  Xm.mpr ajj
 have pU:(p:ℤ)∣dH*((L/ aW:ℕ):ℤ):=
  dvd_mul_of_dvd_right acA dH
 have aeS:(p:ℤ)∣lift *(L:ℤ):=
  dvd_mul_of_dvd_right af6 lift
 intro lZ
 have kB : (p:ℤ)∣
   (aP:ℤ)*((L/ aD:ℕ):ℤ):=by
  have aii :
    (aP : ℤ)*((L/ aD:ℕ):ℤ)=
        ((aP :ℤ)*((L/ aD:ℕ):ℤ) -
           dH*((L/ aW:ℕ):ℤ)+
           lift *(L:ℤ))+
          dH*((L/ aW:ℕ):ℤ) - lift *(L:ℤ):=by
   ring
  rw[aii]
  exact dvd_sub (dvd_add lZ pU) aeS
 have Dl:p∣aP*(L/ aD):=by
  exact_mod_cast kB
 rcases hp.dvd_mul.mp Dl with kB | kD
 · exact af5 kB
 · exact aky kD
end Erdos689
end
section
open Filter Finset
open scoped Topology
namespace Erdos689
def iF
  (S:Finset ℕ) (aD:ℕ):Finset (ℕ×ℕ×ℕ):=
 (Finset.range (aF S aD)).product
   ((ZC (aF S aD)).product
     (ZC (aF S aD)))
def kA
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d aD:ℕ) (bR:ℕ×ℕ×ℕ):Prop:=
 bR.1 % (∏ p∈S,p)=aR∧
  ZD bR.1 (aF S aD)∧
  ZD bR.2.1 (aF S aD)∧
  ZD bR.2.2 (aF S aD)∧
  e8 S b (2*(a*bR.2.1))=0∧
  e8 S b (2*(2*d*bR.2.2))=0
def cO
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d aD:ℕ):Finset (ℕ×ℕ×ℕ):=by
 classical
 exact (iF S aD).filter
  (kA S b aR a d aD)
def jw
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d aD:ℕ):Finset (ℕ×ℕ×ℕ):=by
 classical
 exact (iF S aD).filter
  (fun bR=>
    ¬ kA S b aR a d aD bR)
lemma Ej
  (S:Finset ℕ) (aD:ℕ):
  (iF S aD).card=
    (aF S aD)^3:=by
 simp[iF,pow_succ,X7]
lemma Ka
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d aD bF:ℕ)
  (bU:0<aD)
  (dO:aD ≤bF)
  (aV:∀ p∈S,p.Prime):
  (cO
    S b aR a d aD).card≤
     ((∏ p∈S,p)*bF)^3:=by
 have Qb :
   (cO
     S b aR a d aD).card≤
     (iF S aD).card:=by
  classical
  change
   ((iF S aD).filter
     (kA
       S b aR a d aD)).card≤_
  exact Uh _ _
 rw[Ej]at Qb
 exact Qb.trans
  (xQ
    S aD bF bU dO aV)
lemma A6
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J aR a d aD:ℕ) (τ ell:ℝ) (α:ℝ)
  (bU:0<aD)
  (aV:∀ p∈S,p.Prime):
  dV S b n J aR a d τ ell α=
   (∑ bR∈cO
      S b aR a d aD,
     gJ
      S b n J aR a d aD
      bR.1 bR.2.1 bR.2.2 τ ell α)+
   ∑ bR ∈jw
      S b aR a d aD,
     gJ
      S b n J aR a d aD
      bR.1 bR.2.1 bR.2.2 τ ell α:=by
 classical
 have M8:=DK
  S b n J aR a d aD τ ell α bU aV
 have am7 :
   dV S b n J aR a d τ ell α=
    ∑ bR ∈iF S aD,
     gJ
      S b n J aR a d aD
      bR.1 bR.2.1 bR.2.2 τ ell α:=by
  simpa[iF,
   gJ,Yp] using M8
 rw[am7]
 simpa[cO,
  jw] using
  (Wr
  (iF S aD)
  (kA S b aR a d aD)
  (fun bR=>gJ
    S b n J aR a d aD
    bR.1 bR.2.1 bR.2.2 τ ell α)).symm
lemma vh
  (n:ℕ):
  f6 n=
   (n:ℝ)*d5 n:=by
 unfold f6
  d5
 ring
lemma Jh (hOMAStop1 :_root_.v8)
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aV:∀ p∈S,p.Prime):
  ∃ c C : ℝ, 0 < c ∧ 0<C∧
   ∀ᶠ n : ℕ in Xn,
    ∀ (J aR a d aD :ℕ) (τ ell:ℝ),
     0<aD→aD ≤aE n→
     0<a→0<d→
     aR∈fD S b J→
     dS τ n≤ c9 τ ell n→
     c9 τ ell n≤n→
     n/(2*a)+1≤n→
     n/(4*d)+1≤n→
     ∀ aP dH lift :ℤ,∀ β:ℝ,
      let L:=aF S aD
      let kL:ℤ:=aP*((L/ aD:ℕ):ℤ) -
       dH*((L/(∏ p∈S,p):ℕ):ℤ)+lift *(L:ℤ)
      let α:ℝ:=(aP:ℝ)/ aD -
       (dH:ℝ)/(((∏ p∈S,p):ℕ):ℝ)+
       (lift:ℝ)+β
      ‖dV S b n J aR a d τ ell α -
       ((∑ bR ∈ cO
               S b aR a d aD,
              j8
               S n a d aD bR.1 bR.2.1 bR.2.2
                τ ell kL β)+
              ∑ bR ∈ jw
               S b aR a d aD,
               gJ
                S b n J aR a d aD
                 bR.1 bR.2.1 bR.2.2 τ ell α)‖ ≤
       ∑ bR ∈ cO
              S b aR a d aD,
               (i8
                 c C n L bR.1 bR.2.1 bR.2.2 a d
                 (dS τ n)
                 (c9 τ ell n)
                 1 (n/(2*a)+1)
                 1 (n/(4*d)+1)
                 kL β+
                 f6 n):=by
 classical
 obtain ⟨c,C,hc,hC,yW⟩:=
  (DQ (hOMAStop1:=hOMAStop1))
    S b aV
 refine ⟨c,C,hc,hC,?_⟩
 filter_upwards [yW] with n hn
 intro J aR a d aD τ ell bU dO
  ha hd e4 K8 rJ tA rO
  aP dH lift β
 let L:=aF S aD
 let kL:ℤ:=aP*((L/ aD:ℕ):ℤ) -
  dH*((L/(∏ p∈S,p):ℕ):ℤ)+lift *(L:ℤ)
 let α:ℝ:=(aP:ℝ)/ aD -
  (dH:ℝ)/(((∏ p∈S,p):ℕ):ℝ)+
  (lift:ℝ)+β
 let RM:= cO
  S b aR a d aD
 let Pt:=jw
  S b aR a d aD
 let zK:ℕ×ℕ×ℕ→ℂ:= fun bR=>
  gJ S b n J aR a d aD
   bR.1 bR.2.1 bR.2.2 τ ell α
 let smooth:ℕ×ℕ×ℕ→ℂ:= fun bR=>
  j8 S n a d aD
   bR.1 bR.2.1 bR.2.2 τ ell kL β
 let error :ℕ×ℕ×ℕ→ℝ:= fun bR=>
  i8
   c C n L bR.1 bR.2.1 bR.2.2 a d
   (dS τ n)
   (c9 τ ell n)
   1 (n/(2*a)+1)
   1 (n/(4*d)+1)
   kL β+f6 n
 have IG:=A6
  S b n J aR a d aD τ ell α bU aV
 change
  ‖dV S b n J aR a d τ ell α -
   ((∑ bR∈RM,smooth bR)+
       ∑ bR∈Pt,zK bR)‖ ≤
   ∑ bR∈RM,error bR
 rw[IG]
 change
  ‖((∑ bR∈RM,zK bR)+
       ∑ bR∈Pt,zK bR) -
   ((∑ bR∈RM,smooth bR)+
       ∑ bR∈Pt,zK bR)‖ ≤
   ∑ bR∈RM,error bR
 have P8:
   ((∑ bR∈RM,zK bR)+
       ∑ bR∈Pt,zK bR) -
   ((∑ bR∈RM,smooth bR)+
       ∑ bR∈Pt,zK bR)=
       ∑ bR∈RM,(zK bR - smooth bR):=by
  rw[Yl]
  ring
 rw[P8]
 calc
  ‖∑ bR∈RM,(zK bR - smooth bR)‖ ≤
       ∑ bR∈RM, ‖zK bR - smooth bR‖ :=
   norm_sum_le _ _
  _ ≤ ∑ bR ∈ RM,error bR:=by
     apply ZP
     intro bR k8
     have acB :
        bR ∈ (iF S aD).filter
           (kA
             S b aR a d aD):=by
      simpa[RM,cO] using k8
     have nY:=(ZB.mp acB)
     have Qv:=ZH.mp nY.1
     have L7:=ZH.mp Qv.2
     have nS:bR.1<L:=ZI.mp Qv.1
     have i7:bR.2.1<L:=ZI.mp L7.1
     have jS:bR.2.2<L:=ZI.mp L7.2
     have Ao:
        bR.1 % (∏ p∈S,p)=aR∧
           ZD bR.1 L∧
           ZD bR.2.1 L∧
           ZD bR.2.2 L∧
           e8 S b (2*(a*bR.2.1))=0∧
           e8 S b (2*(2*d*bR.2.2))=0:=by
      exact nY.2
     rcases Ao with
       ⟨k_,oM,m6,lV,
        NC,ME⟩
     exact hn J aR a d aD
       bR.1 bR.2.1 bR.2.2 τ ell
       bU dO ha hd e4 k_
       nS i7 jS oM m6 lV
       NC ME K8 rJ
       tA rO aP dH lift β
end Erdos689
end
section
open Finset Filter
open scoped Topology
namespace Erdos689
def iw
  (jf left right a d:ℕ):ℤ:=
 (jf:ℤ)+(a:ℤ)*left - 2*(d:ℤ)*right
def dL
  (jf left right a d:ℕ) (center :ℝ):ℂ:=
 GoldbachChain.e ((jf:ℝ)*center)*
  GoldbachChain.e (((a:ℝ)*left)*center)*
  GoldbachChain.e
   ((((-2*(d:ℤ):ℤ):ℝ)*right)*center)
lemma kZ
  (jf left right a d:ℕ) (center :ℝ):
  dL jf left right a d center=
   GoldbachChain.e
    ((iw
      jf left right a d:ℝ)*center):=by
 unfold dL
  iw
 rw[GoldbachChain.LW,GoldbachChain.LW]
 congr 1
 push_cast
 ring
lemma wX
  (bD jf left right a d:ℕ):
  (bD :ℤ)∣
    iw jf left right a d↔
   (a*left+jf) % bD =(2*d*right) % bD:=by
 have akz :
   iw jf left right a d=
    ((a*left+jf:ℕ):ℤ) -
      ((2*d*right:ℕ):ℤ):=by
  unfold iw
  push_cast
  ring
 rw[akz]
 constructor
 · intro pH
   exact (WR.mpr pH).symm
 · intro NY
   exact WR.mp NY.symm
lemma DX
  (aW aD jf left right a d:ℕ)
  (aP Nj:ℤ)
  (aV:0<aW):
  (∑ dH ∈ ZC aW,
    dL jf left right a d
     ((aP:ℝ)/ aD -
       (dH:ℝ)/ aW+(Nj:ℝ)))=
    GoldbachChain.e
     (((iw
       jf left right a d:ℝ)*aP)/ aD)*
     if (a*left+jf) % aW=
        (2*d*right) % aW
       then (aW:ℂ) else 0:=by
 let Ek:=iw
  jf left right a d
 have AN (dH :ℕ):
   dL jf left right a d
    ((aP:ℝ)/ aD -
      (dH:ℝ)/ aW+(Nj:ℝ))=
    GoldbachChain.e (((Ek:ℝ)*aP)/ aD)*
      GoldbachChain.e ((((-Ek:ℤ):ℝ)*dH)/ aW):=by
  rw[kZ]
  have IG :
    (Ek : ℝ)*
      ((aP:ℝ)/ aD -
        (dH:ℝ)/ aW+(Nj:ℝ))=
     (((Ek:ℝ)*aP)/ aD +
       (((-Ek:ℤ):ℝ)*dH)/ aW)+
         (((Ek*Nj:ℤ):ℝ)):=by
   push_cast
   ring
  rw [IG, ← GoldbachChain.LW,
   GoldbachChain.MinorArc.aaU,mul_one,
   ← GoldbachChain.LW]
 calc
  (∑ dH ∈ ZC aW,
    dL jf left right a d
     ((aP:ℝ)/ aD -
       (dH:ℝ)/ aW+(Nj:ℝ)))=
     ∑ dH ∈ ZC aW,
       GoldbachChain.e (((Ek:ℝ)*aP)/ aD)*
        GoldbachChain.e
         ((((-Ek:ℤ):ℝ)*dH)/ aW):=by
       apply ZG rfl
       intro dH pU
       exact AN dH
  _=GoldbachChain.e (((Ek:ℝ)*aP)/ aD)*
    ∑ dH ∈ZC aW,
     GoldbachChain.e
      ((((-Ek:ℤ):ℝ)*dH)/ aW):=by
    rw[Zk]
  _=GoldbachChain.e (((Ek:ℝ)*aP)/ aD)*
    (if (aW:ℤ)∣ -Ek then (aW:ℂ) else 0):=by
    rw [GoldbachChain.MinorArc.D5
      (-Ek) aW aV.ne']
  _ = _ := by
    by_cases NY:
     (a *left+jf) % aW=
       (2*d*right) % aW
    · have pH:(aW:ℤ)∣Ek:=
       (wX
         aW jf left right a d).mpr NY
      simp[Ek,NY,pH]
    · have hnot:¬ (aW:ℤ)∣Ek:=by
       intro pH
       exact NY
        ((wX
            aW jf left right a d).mp pH)
      simp[Ek,NY,hnot]
lemma qB
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d aD:ℕ)
  (aP Nj:ℤ)
  (c8:(ℕ×ℕ×ℕ)→ℂ)
  (aV:∀ p∈S,p.Prime):
  (∑ dH ∈ Finset.range (∏ p∈S,p),
    ∑ bR ∈ cO
      S b aR a d aD,
     c8 bR *
      dL
       bR.1 bR.2.1 bR.2.2 a d
       ((aP :ℝ)/ aD -
         (dH:ℝ)/(((∏ p∈S,p):ℕ):ℝ)+
          (Nj:ℝ)))=
    (((∏ p ∈ S, p) :ℕ):ℂ)*
      ∑ bR ∈
        (cO
            S b aR a d aD).filter
            (fun bR=>
              (a *bR.2.1+bR.1) % (∏ p∈S,p)=
                (2*d*bR.2.2) % (∏ p∈S,p)),
       c8 bR*
        GoldbachChain.e
         (((iw
                bR.1 bR.2.1 bR.2.2 a d:ℝ)*
                 aP)/ aD):=by
 classical
 let W:=∏ p∈S,p
 let aau:= cO
  S b aR a d aD
 have hW:0<W:=ZL fun p hp=> (aV p hp).pos
 change
  (∑ dH ∈ Finset.range W,
    ∑ bR ∈ aau,
     c8 bR *
      dL
           bR.1 bR.2.1 bR.2.2 a d
           ((aP:ℝ)/ aD -
             (dH:ℝ)/W+(Nj:ℝ)))=
    (W : ℂ) *
     ∑ bR ∈ aau.filter
         (fun bR=>
           (a *bR.2.1+bR.1) % W=
             (2*d*bR.2.2) % W),
         c8 bR *
           GoldbachChain.e
            (((iw
               bR.1 bR.2.1 bR.2.2 a d:ℝ)*
                aP)/ aD)
 rw[YB]
 simp_rw[← Zk]
 simp_rw[DX
  W aD _ _ _ a d aP Nj hW]
 rw[Zp,Zk]
 apply ZG rfl
 intro bR k8
 by_cases s9:
  (a *bR.2.1+bR.1) % W=
       (2*d*bR.2.2) % W
 · simp[s9]
   ring
 · simp[s9]
end Erdos689
end
section
open Finset
namespace Erdos689
lemma Ol
  (kC count:ℕ) (IZ:0<kC) (f:ℕ→ℂ):
  (∑ t ∈ZC (kC*count),f t)=
    ∑ u∈ZC kC,∑ j∈ZC count,
     f (u+kC*j):=by
 classical
 have ajl:
   (∑ u∈ZC kC,∑ j∈ZC count,
     f (u+kC*j))=
   ∑ pair∈(ZC kC).product (ZC count),
     f (pair.1+kC*pair.2):=by
  simp[Yp]
 rw[ajl]
 symm
 apply Wi
  (fun pair _=>pair.1+kC*pair.2)
 · intro pair LX
   obtain ⟨hu,hj⟩:=ZH.mp LX
   have aoF:=ZI.mp hu
   have aij:=ZI.mp hj
   apply ZI.mpr
   calc
    pair.1+kC*pair.2<kC+kC*pair.2:=by omega
    _=kC*(pair.2+1):=by ring
    _≤kC*count:=W9 kC (by omega)
 · intro x hx y hy n3
   have akA:x.1<kC:=
    ZI.mp (ZH.mp hx).1
   have akB:y.1<kC:=
    ZI.mp (ZH.mp hy).1
   have pL:= congrArg (fun t:ℕ=>t % kC) n3
   have kB:x.1=y.1:=by
    simpa[XK,Zo akA,
     Zo akB] using pL
   have kD:x.2=y.2:=by
    apply UO IZ
    apply Nat.add_left_cancel (n:=x.1)
    simpa[kB] using n3
   exact XQ kB kD
 · intro t ht
   have alO:=ZI.mp ht
   have kB:t % kC<kC:=Yh t IZ
   have kD:t/kC<count:=by
    apply (Wk IZ).mpr
    simpa[XN] using alO
   refine ⟨(t % kC,t/kC),
    ZH.mpr
     ⟨ZI.mpr kB,
         ZI.mpr kD⟩,?_⟩
   exact WB t kC
 · intro pair LX
   rfl
lemma H7
  (aW kC u j:ℕ) (pH:aW∣kC):
  (u+kC*j) % aW=u % aW:=by
 simp[XK,Yj,XO pH]
lemma KR
  (p kC u j:ℕ) (pH:p∣kC):
  ZD (u+kC*j) (p*kC)↔
   ZD u (p*kC):=by
 obtain ⟨m,hm⟩:=pH
 rw[Zj,Zj]
 constructor
 · rintro ⟨hp,IZ⟩
   refine ⟨?_,?_⟩
   · have Iz:u+kC*j=u+p*(m*j):=by
      rw[hm]
      ring
     rw[Iz]at hp
     exact (XM u p (m*j)).mp hp
   · exact (XM u kC j).mp IZ
 · rintro ⟨hp,IZ⟩
   refine ⟨?_,?_⟩
   · have Iz:u+kC*j=u+p*(m*j):=by
      rw[hm]
      ring
     rw[Iz]
     exact (XM u p (m*j)).mpr hp
   · exact (XM u kC j).mpr IZ
lemma NG
  (kC p u j:ℕ) (b9:ℤ)
  (IZ:0<kC) (hp:0<p):
  GoldbachChain.e
    (((b9:ℝ)*(u+kC*j))/(kC*p))=
   GoldbachChain.e (((b9:ℝ)*u)/(kC*p))*
    GoldbachChain.e (((b9:ℝ)*j)/p):=by
 have aoG:(kC:ℝ)≠0:=by exact_mod_cast IZ.ne'
 have aoH:(p:ℝ)≠0:=by exact_mod_cast hp.ne'
 rw[GoldbachChain.LW]
 congr 1
 field_simp
lemma qz
  (aW bD p residue:ℕ)
  (b9:ℤ) (c8:ℕ→ℂ)
  (hp:p.Prime) (f9:0<bD)
  (qE:p^2∣bD)
  (aV:aW∣bD /p)
  (lZ:¬ (p:ℤ)∣b9)
  (Qc :
    ∀ u<bD /p,∀ j<p,
     c8 (u+(bD /p)*j)= c8 u):
  (∑ t ∈(ZC bD).filter
     (fun t=>t % aW=residue∧ZD t bD),
    c8 t *
     GoldbachChain.e (((b9:ℝ)*t)/bD))=0:=by
 classical
 let kC:=bD /p
 have abI:p∣bD:=
  dvd_trans (by simp:p∣p^2) qE
 have vG:kC*p=bD:=by
  simpa[kC,XN] using
   (Zb abI)
 have IZ:0<kC:=by
  apply Xl
  · exact YS f9 abI
  · exact hp.pos
 have akC:p∣kC:=by
  apply (Yw abI).mpr
  simpa[pow_two] using qE
 have Kz:
   (∑ j∈ZC p,
     GoldbachChain.e (((b9:ℝ)*j)/p))=0:=
  Dq
   p b9 hp.pos lZ
 rw[Zp]
 conv_lhs=>
  rw[← vG]
 rw[Ol kC p IZ]
 apply Y1
 intro u hu
 have akD:u<kC:=ZI.mp hu
 have ac7 (j:ℕ):
   (u+kC*j) % aW=u % aW:=
  H7
   aW kC u j aV
 have qH (j:ℕ):
   ZD (u+kC*j) (kC*p)↔
       ZD u (kC*p):=by
  simpa[XN] using
   (KR
     p kC u j akC)
 by_cases oq:u % aW=residue∧
  ZD u (kC*p)
 · have E3 (j : ℕ) (hj:j∈ZC p):
       (if (u + kC*j) % aW=residue∧
          ZD (u+kC*j) (kC*p) then
         c8 (u +kC*j)*
          GoldbachChain.e
           (((b9:ℝ)*(u+kC*j))/
             (kC*p)) else 0)=
         (c8 u*
           GoldbachChain.e
            (((b9:ℝ)*u)/(kC*p)))*
           GoldbachChain.e (((b9:ℝ)*j)/p):=by
    have aij:=ZI.mp hj
    rw[if_pos (by simpa[ac7 j,qH j] using oq)]
    rw [Qc u akD j aij,
       NG
        kC p u j b9 IZ hp.pos]
    ring
   calc
    _ = ∑ j ∈ ZC p,
        (c8 u*
          GoldbachChain.e
           (((b9:ℝ)*u)/(kC*p)))*
          GoldbachChain.e (((b9:ℝ)*j)/p):=by
        apply ZG rfl
        intro j hj
        simpa[Xt,WI] using E3 j hj
    _ = (c8 u*
        GoldbachChain.e
         (((b9:ℝ)*u)/(kC*p)))*
        ∑ j∈ZC p,
         GoldbachChain.e (((b9:ℝ)*j)/p):=by
        rw[Zk]
    _=0:=by rw[Kz,mul_zero]
 · apply Y1
   intro j hj
   rw[if_neg]
   simpa[ac7 j,qH j] using oq
lemma wN
  (S:Finset ℕ)
  (aD p aP aR:ℕ)
  (dH lift:ℤ) (c8:ℕ→ℂ)
  (aV:∀ s∈S,s.Prime)
  (bU:0<aD)
  (oE:p∈S)
  (qE:p^2∣aD)
  (f4:ZD aP aD)
  (Qc :
    ∀ u<aF S aD /p,
    ∀ j < p,
     c8
       (u+(aF S aD /p)*j)=
      c8 u):
  (∑ t ∈ (ZC
     (aF S aD)).filter
       (fun t=>t % (∏ s∈S,s)=aR∧
         ZD t (aF S aD)),
    c8 t *
     GoldbachChain.e
      (((((aP : ℤ)*
          ((aF S aD /
            aD:ℕ):ℤ) -
         dH *
          ((aF S aD /
            (∏ s∈S,s):ℕ):ℤ)+
         lift *
          (aF S aD:ℤ):
           ℤ):ℝ)*t)/
        (aF S aD)))=0:=by
 let W:=∏ s∈S,s
 let L:=aF S aD
 have hp:p.Prime:=aV p oE
 have hL:0<L:=lN
  S aD bU aV
 have afk:Squarefree W:=
  Sieve.qM S aV
 have QZ:p∣W:=
  Z6 (fun s:ℕ=>s) oE
 have tw:aD ∣L:=
  (d7 S aD).1
 have aa9:W∣L:=
  (d7 S aD).2
 have aat:p^2∣L:=dvd_trans qE tw
 have hpL:p∣L:=
  dvd_trans (by simp:p∣p^2) aat
 have alP:p∣L/W:=
  pI
   W aD p hp afk QZ qE
 have jY:W*p∣L:=
  (Yw aa9).mp alP
 have akE:W∣L/p:=by
  apply (Yw hpL).mpr
  simpa[XN] using jY
 have hnot:¬ (p:ℤ)∣
   (aP:ℤ)*((L/ aD:ℕ):ℤ) -
    dH*((L/W:ℕ):ℤ)+lift *(L:ℤ):=
  Eh
   W aD p aP dH lift hp afk
    bU QZ qE f4
 exact qz
  W L p aR
   ((aP:ℤ)*((L/ aD:ℕ):ℤ) -
     dH*((L/W:ℕ):ℤ)+lift *(L:ℤ))
   c8 hp hL aat akE hnot Qc
lemma Cm
  (S:Finset ℕ)
  (aD p aP aR:ℕ)
  (dH lift:ℤ)
  (aV:∀ s∈S,s.Prime)
  (bU:0<aD)
  (oE:p∈S)
  (qE:p^2∣aD)
  (f4:ZD aP aD):
  (∑ t ∈ (ZC
     (aF S aD)).filter
       (fun t=>t % (∏ s∈S,s)=aR∧
         ZD t (aF S aD)),
    GoldbachChain.e
     (((((aP : ℤ)*
         ((aF S aD /
           aD:ℕ):ℤ) -
        dH *
         ((aF S aD /
           (∏ s∈S,s):ℕ):ℤ)+
        lift *
         (aF S aD:ℤ):
          ℤ):ℝ)*t)/
       (aF S aD)))=0:=by
 simpa using
  (wN
    S aD p aP aR dH lift (fun _=> (1:ℂ))
    aV bU oE qE f4
    (by intros; rfl))
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
lemma Jj
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J aR aD residue:ℕ)
  (τ ell α:ℝ)
  (NR:residue % (∏ p∈S,p)≠aR):
  aO
   ((e9 S b n J aR τ ell).filter
     (fun t=>t % aF S aD =
       residue))
   (fun k=> ((ZA k:ℝ):ℂ))
   1 α=0:=by
 classical
 have aaf :
   ((e9 S b n J aR τ ell).filter
     (fun t=>t % aF S aD =
       residue))= ∅ :=by
  apply Yn.mp
  rintro ⟨t,ht⟩
  obtain ⟨_,_,_,e4,jM⟩:=
   (JG
     S b n J aR aD residue t τ ell).mp ht
  have k_:=YI t
   (d7 S aD).2
  exact NR (by simpa[jM,e4] using k_)
 simp[aaf,aO]
lemma KS
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n a aD residue:ℕ) (α:ℝ)
  (NR:e8 S b (2*(a*residue))≠0):
  aO
   ((f8 S b n a).filter
     (fun t=>t % aF S aD =
       residue))
   (fun k=> ((ZA k:ℝ):ℂ))
   (a:ℤ) α=0:=by
 classical
 have aaf :
   ((f8 S b n a).filter
     (fun t=>t % aF S aD =
       residue))= ∅ :=by
  apply Yn.mp
  rintro ⟨t,ht⟩
  obtain ⟨_,_,_,_,aho,jM⟩:=
   (J8
     S b n a aD residue t).mp ht
  have ahp:= oG
   S b aD (2*a) t
  have afl:
    e8 S b (2*(a*t))=
     e8 S b (2*(a*residue)):=by
   simpa[VJ,jM] using ahp
  exact NR (afl▸aho)
 simp[aaf,aO]
lemma JJ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n d aD residue:ℕ) (α:ℝ)
  (NR:e8 S b (2*(2*d*residue))≠0):
  aO
   ((fq S b n d).filter
     (fun t=>t % aF S aD =
       residue))
   (fun k=> ((ZA k:ℝ):ℂ))
   (-2*(d:ℤ)) α=0:=by
 classical
 have aaf :
   ((fq S b n d).filter
     (fun t=>t % aF S aD =
       residue))= ∅ :=by
  apply Yn.mp
  rintro ⟨t,ht⟩
  obtain ⟨_,_,_,_,aho,jM⟩:=
   (Jg
     S b n d aD residue t).mp ht
  have ahp:= oG
   S b aD (2*(2*d)) t
  have afl:
    e8 S b (2*(2*d*t))=
     e8 S b (2*(2*d*residue)):=by
   simpa[VJ,jM] using ahp
  exact NR (afl▸aho)
 simp[aaf,aO]
lemma nI
  (S iQ:Finset ℕ) (aD residue n:ℕ)
  (b9:ℤ) (α:ℝ)
  (bU:0<aD)
  (aV:∀ p∈S,p.Prime)
  (wP:iQ⊆ZS 0 n)
  (aaL:∀ p∈iQ,p.Prime)
  (gd:∀ p∈iQ,p∉S)
  (acC:¬ ZD residue
   (aF S aD)):
  ‖aO
   (iQ.filter fun t=>
     t % aF S aD =residue)
   (fun k=> ((ZA k:ℝ):ℂ))
   b9 α‖ ≤
     (aD.primeFactors.card:ℝ)*ZE n:=by
 classical
 let L:=aF S aD
 let cell:=iQ.filter fun t=>t % L=residue
 have aaW:
   cell⊆iQ.filter fun p=> ¬ ZD p L:=by
  intro p hp
  obtain ⟨aa_,aik⟩:=ZB.mp hp
  apply ZB.mpr
  refine ⟨aa_,?_⟩
  intro qH
  have pL:=(Zn p L).mpr qH
  exact acC (by simpa[L,aik] using pL)
 have vE:cell.card≤aD.primeFactors.card:=
  (Finset.card_le_card aaW).trans
    (Fy
      S iQ aD bU aV aaL gd)
 have JX:0≤ZE (n:ℝ):=Zz n
 change ‖aO cell
  (fun k=> ((ZA k:ℝ):ℂ))
  b9 α‖ ≤_
 unfold aO
 calc
  ‖∑ k ∈ cell,
    ((ZA k:ℝ):ℂ)*
      GoldbachChain.e ((b9:ℝ)*k*α)‖ ≤
    ∑ k ∈cell,
      ‖((ZA k:ℝ):ℂ)*
       GoldbachChain.e ((b9:ℝ)*k*α)‖ :=
   norm_sum_le _ _
  _ ≤ ∑ _k∈cell,ZE (n:ℝ):=by
   apply ZP
   intro k hk
   have Sj:=Z9.mp
    (wP (Yr k hk))
   rw [YN,GoldbachChain.Nv,mul_one,
    Yk,Yq,
    abs_of_nonneg XH]
   exact XI.trans
    (YP (by exact_mod_cast Sj.1)
      (by exact_mod_cast Sj.2))
  _ =(cell.card:ℝ)*ZE (n:ℝ):=by
   rw[YQ,XB]
  _ ≤_:=by
   apply mul_le_mul_of_nonneg_right _ JX
   exact_mod_cast vE
lemma Kd
  (aD:ℕ) (bU:0<aD):
  aD.primeFactors.card≤aD:=by
 have aaW:aD.primeFactors⊆ZM 1 aD:=by
  intro p hp
  obtain ⟨iJ,Je,_⟩:=X5.mp hp
  exact ZK.mpr
   ⟨iJ.pos,YS bU Je⟩
 simpa using YV aaW
lemma FL
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J aR:ℕ) (τ ell:ℝ)
  (jR:c9 τ ell n≤n):
  (e9 S b n J aR τ ell⊆
    ZS 0 n)∧
    (∀ p∈e9 S b n J aR τ ell,
      p.Prime)∧
    (∀ p∈e9 S b n J aR τ ell,
      p∉S):=by
 classical
 refine ⟨?_,?_,?_⟩
 · intro p hp
   obtain ⟨lQ,iJ,_,_⟩:=ZB.mp hp
   exact Z9.mpr
    ⟨iJ.pos,(Vh (Zv.mp lQ).2).trans
     jR⟩
 · intro p hp
   exact (ZB.mp hp).2.1
 · intro p hp
   obtain ⟨_,iJ,y3,_⟩:=ZB.mp hp
   exact OQ iJ y3
lemma FN
  (S:Finset ℕ) (b:ℕ→ℕ) (n a d:ℕ):
  (f8 S b n a⊆ZS 0 n)∧
    (∀ p∈f8 S b n a,p.Prime)∧
    (∀ p∈f8 S b n a,p∉S)∧
    (fq S b n d⊆ZS 0 n)∧
    (∀ p∈fq S b n d,p.Prime)∧
    (∀ p∈fq S b n d,p∉S):=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 · intro p hp
   have lQ:=(ZB.mp hp).1
   have hb:=ZK.mp lQ
   exact Z9.mpr ⟨by omega,hb.2⟩
 · intro p hp
   exact (ZB.mp hp).2.1
 · intro p hp
   exact (ZB.mp hp).2.2.1
 · intro p hp
   have lQ:=(ZB.mp hp).1
   have hb:=ZK.mp lQ
   exact Z9.mpr ⟨by omega,hb.2⟩
 · intro p hp
   exact (ZB.mp hp).2.1
 · intro p hp
   exact (ZB.mp hp).2.2.1
lemma MH
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J aR a d aD:ℕ)
  (τ ell α:ℝ) (bR:ℕ×ℕ×ℕ)
  (bU:0<aD)
  (aV:∀ p∈S,p.Prime)
  (jR:c9 τ ell n≤n)
  (k8:bR∈jw
   S b aR a d aD):
  ‖gJ
   S b n J aR a d aD
    bR.1 bR.2.1 bR.2.2 τ ell α‖ ≤
   (aD.primeFactors.card:ℝ)*ZE n*
    ((n:ℝ)*ZE n)^2:=by
 classical
 let L:=aF S aD
 let jf:=aO
  ((e9 S b n J aR τ ell).filter
    (fun t=>t % L=bR.1))
  (fun k=> ((ZA k:ℝ):ℂ)) 1 α
 let left:=aO
  ((f8 S b n a).filter
    (fun t=>t % L=bR.2.1))
  (fun k=> ((ZA k:ℝ):ℂ))
    (a:ℤ) α
 let right:=aO
  ((fq S b n d).filter
    (fun t=>t % L=bR.2.2))
  (fun k=> ((ZA k:ℝ):ℂ))
    (-2*(d:ℤ)) α
 change ‖jf*left *right‖ ≤_
 by_cases i6:jf*left *right=0
 · rw[i6,norm_zero]
   positivity
 have ail:=(mul_ne_zero_iff.mp i6)
 have kB:=(mul_ne_zero_iff.mp ail.1)
 have ajm:jf≠0:=kB.1
 have akF:left≠0:=kB.2
 have ajn:right≠0:=ail.2
 have k_:bR.1 % (∏ p∈S,p)=aR:=by
  by_contra L6
  exact ajm
    (Jj
      S b n J aR aD bR.1 τ ell α L6)
 have aio:e8 S b (2*(a*bR.2.1))=0:=by
  by_contra L6
  exact akF
    (KS
      S b n a aD bR.2.1 α L6)
 have ahq:
    e8 S b (2*(2*d*bR.2.2))=0:=by
  by_contra L6
  exact ajn
    (JJ
      S b n d aD bR.2.2 α L6)
 have acB :
    bR ∈ (iF S aD).filter
     (fun t=>
       ¬ kA S b aR a d aD t):=by
   simpa[jw] using k8
 have hnot:=(ZB.mp acB).2
 have acC:
    ¬ (ZD bR.1 L∧
     ZD bR.2.1 L∧ZD bR.2.2 L):=by
  intro afm
  apply hnot
  exact ⟨k_,afm.1,afm.2.1,afm.2.2,
    aio,ahq⟩
 obtain ⟨abJ,af7,aez⟩:=
   FL
    S b n J aR τ ell jR
 obtain ⟨acg,ahr,afn,
   abK, af8,aeA⟩:=
    FN
     S b n a d
 have ach: ‖jf‖ ≤(n:ℝ)*ZE n:=
   j3
    ((e9 S b n J aR τ ell).filter
      (fun t=>t % L=bR.1)) n
      (fun t ht=>abJ (Yr t ht)) 1 α
 have ac8 : ‖left‖ ≤(n:ℝ)*ZE n:=
   j3
    ((f8 S b n a).filter
      (fun t=>t % L=bR.2.1)) n
      (fun t ht=>acg (Yr t ht))
        (a:ℤ) α
 have aci : ‖right‖ ≤(n:ℝ)*ZE n:=
   j3
    ((fq S b n d).filter
      (fun t=>t % L=bR.2.2)) n
      (fun t ht=>abK (Yr t ht))
        (-2*(d:ℤ)) α
 rcases not_and_or.mp acC with oM | o8
 · have KT :
     ‖jf‖ ≤(aD.primeFactors.card:ℝ)*ZE n:=
    nI
     S (e9 S b n J aR τ ell)
      aD bR.1 n 1 α bU aV
      abJ af7 aez oM
   rw[YN,YN]
   calc
    ‖jf‖ * ‖left‖ * ‖right‖ ≤
      ((aD.primeFactors.card:ℝ)*ZE n)*
        ((n:ℝ)*ZE n)*((n:ℝ)*ZE n):=by
     gcongr
    _=_:=by ring
 · rcases not_and_or.mp o8 with m6 | lV
   · have KT :
       ‖left‖ ≤(aD.primeFactors.card:ℝ)*ZE n:=
      nI
       S (f8 S b n a)
        aD bR.2.1 n (a:ℤ) α bU aV
        acg ahr afn m6
     rw[YN,YN]
     calc
      ‖jf‖ * ‖left‖ * ‖right‖ ≤
        ((n:ℝ)*ZE n)*
          ((aD.primeFactors.card:ℝ)*ZE n)*
          ((n:ℝ)*ZE n):=by
       gcongr
      _=_:=by ring
   · have KT :
       ‖right‖ ≤(aD.primeFactors.card:ℝ)*ZE n:=
      nI
       S (fq S b n d)
        aD bR.2.2 n (-2*(d:ℤ)) α
        bU aV abK af8
        aeA lV
     rw[YN,YN]
     calc
      ‖jf‖ * ‖left‖ * ‖right‖ ≤
        ((n:ℝ)*ZE n)*
          ((n:ℝ)*ZE n)*
          ((aD.primeFactors.card:ℝ)*ZE n):=by
       gcongr
      _=_:=by ring
lemma Nk
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J aR a d aD:ℕ) (τ ell α:ℝ)
  (bU:0<aD)
  (aV:∀ p∈S,p.Prime)
  (jR:c9 τ ell n≤n):
  ‖∑ bR ∈jw
    S b aR a d aD,
   gJ
    S b n J aR a d aD
     bR.1 bR.2.1 bR.2.2 τ ell α‖ ≤
   ((aF S aD)^3:ℕ)*
     ((aD.primeFactors.card:ℝ)*ZE n*
       ((n:ℝ)*ZE n)^2):=by
 classical
 let Pt:=jw
  S b aR a d aD
 let E:ℝ:=(aD.primeFactors.card:ℝ)*ZE n*
  ((n:ℝ)*ZE n)^2
 have hE:0≤E:=by
  dsimp[E]
  positivity
 have vE :Pt.card≤
   (aF S aD)^3:=by
  have Qb :Pt.card≤
    (iF S aD).card:=by
   change
    ((iF S aD).filter
      (fun t=> ¬ kA
        S b aR a d aD t)).card≤_
   exact Uh _ _
  simpa[Ej] using Qb
 change
  ‖∑ bR∈Pt,gJ
   S b n J aR a d aD
   bR.1 bR.2.1 bR.2.2 τ ell α‖ ≤_
 calc
  ‖∑ bR ∈Pt,gJ
   S b n J aR a d aD
   bR.1 bR.2.1 bR.2.2 τ ell α‖ ≤
    ∑ bR∈Pt, ‖gJ
     S b n J aR a d aD
     bR.1 bR.2.1 bR.2.2 τ ell α‖ :=norm_sum_le _ _
  _ ≤ ∑ akG∈Pt,E:=by
   apply ZP
   intro bR k8
   exact MH
    S b n J aR a d aD τ ell α bR
    bU aV jR k8
  _ =(Pt.card:ℝ)*E:=by
   rw[YQ,XB]
  _ ≤_:=by
   apply mul_le_mul_of_nonneg_right _ hE
   exact_mod_cast vE
lemma JK
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J aR a d aD bF:ℕ) (τ ell α:ℝ)
  (bU:0<aD)
  (dO:aD ≤bF)
  (aV:∀ p∈S,p.Prime)
  (jR:c9 τ ell n≤n):
  ‖∑ bR ∈jw
    S b aR a d aD,
   gJ
    S b n J aR a d aD
     bR.1 bR.2.1 bR.2.2 τ ell α‖ ≤
   (((∏ p∈S,p)*bF)^3:ℕ)*
     ((bF:ℝ)*ZE n*
       ((n:ℝ)*ZE n)^2):=by
 have Jv:=Nk
  S b n J aR a d aD τ ell α
   bU aV jR
 have f9:=xQ
  S aD bF bU dO aV
 have iJ:=(Kd
  aD bU).trans dO
 calc
  _ ≤ ((aF S aD)^3:ℕ)*
   ((aD.primeFactors.card:ℝ)*ZE n*
     ((n:ℝ)*ZE n)^2):=Jv
  _ ≤_:=by
   gcongr
lemma C4
  (uh:ℕ):
  Tendsto
   (fun n:ℕ=>
    (aE n:ℝ)^uh*
     (((n:ℝ)*ZE (n:ℝ)^3)/(n:ℝ)^2))
   atTop (nhds 0):=by
 have oq:=
  oH
   uh
 apply Zq
  (Zl fun n=>by positivity) _ oq
 filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
 have ajo:1≤YZ n:=Nat.sqrt_pos.mpr (by omega)
 have ao0:(1:ℝ)≤(YZ n:ℝ):=by exact_mod_cast ajo
 have aoI:(1:ℝ)≤(Yo 2 n:ℝ)+1:=by
  nlinarith[Yc (α:=ℝ) (Yo 2 n)]
 have JX:0≤ZE (n:ℝ):=Zz n
 have aoe:
   (n :ℝ)*ZE (n:ℝ)^3≤
    d5 n:=by
  unfold d5
  calc
   (n : ℝ)*ZE (n:ℝ)^3≤
     3*(n:ℝ)*1*1*ZE (n:ℝ)^3:=by
    nlinarith[mul_nonneg (Yc n)
     (pow_nonneg JX 3)]
   _ ≤ 3*(n:ℝ)*(YZ n:ℝ)*
     ((Yo 2 n:ℝ)+1)*ZE (n:ℝ)^3:=by
    gcongr
 exact mul_le_mul_of_nonneg_left
  (div_le_div_of_nonneg_right aoe (Yb (n:ℝ)))
    (by positivity)
lemma vW
  (S:Finset ℕ) (κ:ℝ) (tD:0<κ):
  Tendsto
   (fun n :ℕ=>
    ((cZ (∏ p∈S,p)
      (aZ (∏ p∈S,p)
         (aE n))).card:ℝ)*
      ((2/κ)*(((∏ p∈S,p):ℕ):ℝ)^3*
         (aE n:ℝ)^5*
         (((n:ℝ)*ZE (n:ℝ)^3)/(n:ℝ)^2)))
   atTop (nhds 0):=by
 let W:ℕ:=∏ p∈S,p
 have oq:=
  (C4 7).const_mul
    (8*(W:ℝ)*((2/κ)*(W:ℝ)^3))
 apply Zq
  (Zl fun n=>by positivity) _
    (by simpa using oq)
 filter_upwards
  [iE.eventually
   (eventually_ge_atTop (1:ℕ))] with n hn
 let P:ℕ:=aE n
 have vE:=rE W P hn
 have Rr :
   ((cZ W
     (aZ W P)).card:ℝ)≤
     8*(W:ℝ)*(P:ℝ)^2:=by
  exact_mod_cast vE
 calc
  ((cZ W
    (aZ W P)).card:ℝ)*
      ((2/κ)*(W:ℝ)^3*(P:ℝ)^5*
        (((n:ℝ)*ZE (n:ℝ)^3)/(n:ℝ)^2))≤
    (8 * (W:ℝ)*(P:ℝ)^2)*
      ((2/κ)*(W:ℝ)^3*(P:ℝ)^5*
        (((n:ℝ)*ZE (n:ℝ)^3)/(n:ℝ)^2)):=by
      gcongr
  _ = (8 *(W:ℝ)*((2/κ)*(W:ℝ)^3))*
    ((P:ℝ)^7*
      (((n:ℝ)*ZE (n:ℝ)^3)/(n:ℝ)^2)):=by ring
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def gC
  (S:Finset ℕ) (bY:f5):ℤ:=
 bY.2.1*
  ((aF S bY.1/bY.1:ℕ):ℤ) -
 bY.2.2*
  ((aF S bY.1/
    (∏ p∈S,p):ℕ):ℤ)
def cV
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d:ℕ) (τ ell:ℝ)
  (bY:f5) (α:ℝ):ℂ:=
 ∑ bR ∈ cO
   S b aR a d bY.1,
  j8
   S n a d bY.1 bR.1 bR.2.1 bR.2.2 τ ell
   (gC S bY)
   (α - b6 (∏ p∈S,p)
     bY.1 bY.2.1 bY.2.2)
def eW
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J aR a d:ℕ) (τ ell:ℝ)
  (bY:f5) (α:ℝ):ℂ:=
 ∑ bR ∈ jw
   S b aR a d bY.1,
  gJ
   S b n J aR a d bY.1
    bR.1 bR.2.1 bR.2.2 τ ell α
def jo
  (S:Finset ℕ) (b:ℕ→ℕ) (c C:ℝ)
  (n aR a d:ℕ) (τ ell:ℝ)
  (bY:f5) (α:ℝ):ℝ:=
 ∑ bR ∈ cO
   S b aR a d bY.1,
  (i8
    c C n (aF S bY.1)
    bR.1 bR.2.1 bR.2.2 a d
    (dS τ n)
    (c9 τ ell n)
    1 (n/(2*a)+1)
    1 (n/(4*d)+1)
    (gC S bY)
    (α - b6 (∏ p∈S,p)
      bY.1 bY.2.1 bY.2.2)+
    f6 n)
lemma vk
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d:ℕ) (τ ell:ℝ)
  (bY:f5):
  Continuous (cV
   S b n aR a d τ ell bY):=by
 unfold cV
  j8 e7
  aO GoldbachChain.e
 fun_prop
lemma oC
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J aR a d:ℕ) (τ ell:ℝ)
  (bY:f5):
  Continuous (eW
   S b n J aR a d τ ell bY):=by
 unfold eW
  gJ aO GoldbachChain.e
 fun_prop
lemma vX
  (S:Finset ℕ) (b:ℕ→ℕ) (c C:ℝ)
  (n aR a d:ℕ) (τ ell:ℝ)
  (bY:f5):
  Continuous (jo
   S b c C n aR a d τ ell bY):=by
 unfold jo
  i8 e6
  e7 aO GoldbachChain.e
 fun_prop
lemma Gq (hOMAStop1:_root_.v8)
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aV:∀ p∈S,p.Prime):
  ∃ c C : ℝ, 0 <c∧0<C∧
   ∀ᶠ n : ℕ in atTop,
    ∀ (J aR a d:ℕ) (τ ell:ℝ)
     (bY:f5),
     0<bY.1→ bY.1≤aE n→
     0<a→0<d→
     aR∈fD S b J→
     dS τ n≤ c9 τ ell n→
     c9 τ ell n≤n→
     n/(2*a)+1≤n→
     n/(4*d)+1≤n→
     ∀ α : ℝ,
      ‖dV S b n J aR a d τ ell α -
            (cV
              S b n aR a d τ ell bY α+
             eW
              S b n J aR a d τ ell bY α)‖ ≤
            jo
              S b c C n aR a d τ ell bY α:=by
 obtain ⟨c,C,hc,hC,yW⟩:=
  (Jh (hOMAStop1:=hOMAStop1)) S b aV
 refine ⟨c,C,hc,hC,?_⟩
 filter_upwards [yW] with n hn
 intro J aR a d τ ell bY iW dO ha hd e4
  j5 jR i7 jS α
 have mL:=hn J aR a d bY.1 τ ell iW dO
  ha hd e4 j5 jR i7 jS bY.2.1 bY.2.2 0
   (α - b6 (∏ p∈S,p)
       bY.1 bY.2.1 bY.2.2)
 dsimp g7 at mL
 simp g7 [X0,zero_mul,add_zero]at mL
 have lZ :
   (bY.2.1:ℝ)/bY.1 -
       (bY.2.2:ℝ)/(((∏ p∈S,p):ℕ):ℝ)+
       (α - b6 (∏ p∈S,p)
         bY.1 bY.2.1 bY.2.2)=α:=by
  unfold b6
  ring
 rw[lZ]at mL
 simpa[cV,
  eW,
  jo,
  gC] using mL
lemma wY
  (S:Finset ℕ) (κ:ℝ) (tD:0<κ):
  Tendsto
   (fun n : ℕ=>
    ((((∏ p∈S,p).divisors).card:ℝ)^2)*
      ((cZ (∏ p∈S,p)
         (aZ (∏ p∈S,p)
           (aE n))).card:ℝ)*
      (((∏ p∈S,p)*aE n:ℕ):ℝ)^3*
      ((2/κ)*(aE n:ℝ))*
      (d5 n/(n:ℝ)^2))
   atTop (nhds 0):=by
 let W:ℕ:=∏ p∈S,p
 have oq:=
  (oH
    6).const_mul
     (((W.divisors.card:ℝ)^2)*(8*(W:ℝ)^4)*(2/κ))
 apply Zq
  (Zl fun n=>by
    unfold d5
    positivity)
  _ (by simpa using oq)
 filter_upwards
  [iE.eventually
   (eventually_ge_atTop (1:ℕ))] with n hn
 let P:ℕ:=aE n
 have vE:=rE W P hn
 have Rr :
   ((cZ W
     (aZ W P)).card:ℝ)≤
     8*(W:ℝ)*(P:ℝ)^2:=by
  exact_mod_cast vE
 have iJ:0≤d5 n/(n:ℝ)^2:=by
  unfold d5
  positivity
 calc
  ((W.divisors.card:ℝ)^2)*
     ((cZ W
       (aZ W P)).card:ℝ)*
     ((W*P:ℕ):ℝ)^3*((2/κ)*(P:ℝ))*
     (d5 n/(n:ℝ)^2)≤
    ((W.divisors.card:ℝ)^2)*
      (8*(W:ℝ)*(P:ℝ)^2)*
      ((W*P:ℕ):ℝ)^3*((2/κ)*(P:ℝ))*
      (d5 n/(n:ℝ)^2):=by
        gcongr
  _=(((W.divisors.card:ℝ)^2)*
    (8*(W:ℝ)^4)*(2/κ))*
    ((P:ℝ)^6*
      (d5 n/(n:ℝ)^2)):=by
    push_cast
    ring
lemma wZ
  (S:Finset ℕ) (κ:ℝ) (tD:0<κ):
  Tendsto
   (fun n : ℕ=>
    ((((∏ p∈S,p).divisors).card:ℝ)^2)*
      (((cZ (∏ p∈S,p)
         (aZ (∏ p∈S,p)
           (aE n))).card:ℝ)*
         ((2/κ)*(((∏ p∈S,p):ℕ):ℝ)^3*
           (aE n:ℝ)^5*
           (((n:ℝ)*ZE (n:ℝ)^3)/(n:ℝ)^2))))
   atTop (nhds 0):=by
 simpa using
  (vW
    S κ tD).const_mul ((((∏ p∈S,p).divisors).card:ℝ)^2)
lemma wO
  (S:Finset ℕ) (c:ℝ) (hc:0<c)
  (GD:ℕ):
  Tendsto
   (fun n : ℕ=>
    ((((∏ p∈S,p).divisors).card:ℝ)^2)*
      (((cZ (∏ p∈S,p)
         (aZ (∏ p∈S,p)
           (aE n))).card:ℝ)*
         (((∏ p∈S,p)*aE n:ℕ):ℝ)^3*
         (aE n:ℝ)^GD *
         ZV (-c*ZE (n:ℝ)^((1:ℝ)/10))))
   atTop (nhds 0):=by
 simpa using
  (x9
    (∏ p∈S,p) c hc GD).const_mul
      ((((∏ p∈S,p).divisors).card:ℝ)^2)
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def gP
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue P Q:ℕ) (τ ell:ℝ):ℝ:=
 ∑ a ∈ (∏ s ∈ S,s).divisors,
  ∑ d ∈ (∏ s ∈S,s).divisors,
   ∑ c ∈ cZ (∏ s∈S,s)
     (aZ (∏ s∈S,s) P),
    (∫ α in ZR (0:ℝ) 1∩
       cI (∏ s∈S,s) Q
        (aZ (∏ s∈S,s) P) c,
      dV
       S b n J residue a d τ ell α).re
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
lemma oZ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (J:ℕ) (τ ell:ℝ)
  (aV:∀ s∈S,s.Prime)
  (lC:0<τ):
  ∀ᶠ n : ℕ in atTop,
   ∀ residue:ℕ,
    o9
     S b n J residue τ ell=
    gP S b n J residue
     (aE n)
     (b7
       (fun m=>ZU (τ*(m:ℝ))) n)
     τ ell:=by
 have hW:0< ∏ s∈S,s:=
  ZL fun s hs=> (aV s hs).pos
 have Bw:=lD τ lC
 filter_upwards
  [sw
   (fun m=>ZU (τ*(m:ℝ)))
   (τ/2) (by positivity) Bw (∏ s∈S,s),
   (tendsto_atTop.1 iE 1)]
   with n lA dO
 intro residue
 unfold o9
  gP w9
 apply ZG rfl
 intro a ha
 apply ZG rfl
 intro d hd
 rw [DM
  (∏ s∈S,s) (aE n)
  (b7
    (fun m=>ZU (τ*(m:ℝ))) n)
  hW dO lA
  (dV S b n J residue a d τ ell)
  (vI S b n J residue a d τ ell)]
 simp
def Kh : Prop :=
 ∃ c : ℝ, 0 < c ∧
  ∀ (S : Finset ℕ) (b:ℕ→ℕ) (J:ℕ) (τ ell:ℝ),
   (∀ s∈S,s.Prime∧3<s∧J<s∧b s % s≠0)→
   0 < τ → 0 < ell→τ+ell<1/10→
     ∀ᶠ n : ℕ in atTop,
      ∀ residue∈fD S b J,
           c * d8 S b residue *
             ell*(n:ℝ)^2≤
            gP S b n J residue
             (aE n)
             (b7
               (fun m=>ZU (τ*(m:ℝ))) n)
             τ ell
lemma Cn:
  m7 ↔
   Kh:=by
 constructor
 · rintro ⟨c,hc,sO⟩
   refine ⟨c,hc,?_⟩
   intro S b J τ ell aV lC j6 jL
   filter_upwards
    [sO S b J τ ell aV lC j6 jL,
     oZ
         S b J τ ell (fun s hs=> (aV s hs).1) lC]
     with n gX abL
   intro residue jM
   rw[← abL residue]
   exact gX residue jM
 · rintro ⟨c,hc,sO⟩
   refine ⟨c,hc,?_⟩
   intro S b J τ ell aV lC j6 jL
   filter_upwards
    [sO S b J τ ell aV lC j6 jL,
     oZ
         S b J τ ell (fun s hs=> (aV s hs).1) lC]
     with n gX abL
   intro residue jM
   rw[abL residue]
   exact gX residue jM
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
lemma oD
  (S:Finset ℕ) (aR:ℕ) (b:ℕ→ℕ)
  (a d:ℕ):
  0 ≤ cD
   S aR b a d:=by
 unfold cD
 split
 · apply mul_nonneg
   · apply mul_nonneg
     · apply W3
       intro p hp
       have iJ:p.Prime:=(X5.mp hp).1
       have qJ:(1:ℝ)<p:=by
        exact_mod_cast iJ.one_lt
       unfold kR
       split<;>positivity
     · apply W3
       intro p hp
       have iJ:p.Prime:=(X5.mp hp).1
       have qJ:(1:ℝ)<p:=by
        exact_mod_cast iJ.one_lt
       unfold kJ
       split<;>positivity
   · apply W3
     intro p hp
     unfold kq
     positivity
 · exact le_rfl
def fO
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR:ℕ) (τ ell:ℝ):ℝ:=
 ∑ a ∈ (∏ p ∈S,p).divisors,
  ∑ d ∈ (∏ p∈S,p).divisors,
   cD S aR b a d*
    (a : ℝ)*d*
     ((dQ
       (c5 a n)
       (cT d n)
       (dG τ ell n)
       a (2*d)).card:ℝ)
def m8
  (S:Finset ℕ) (n:ℕ):ℝ:=
 ∑ aD ∈ZM 1 (aE n),
  aY
   (2*(∏ p∈S,p)) aD
def jE
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR:ℕ) (τ ell:ℝ):ℝ:=
 2 * m8 S n*
  (fO
    S b n aR τ ell/
    (((∏ p∈S,p).totient:ℕ):ℝ))
lemma KV
  (a d:ℕ) (τ ell:ℝ)
  (ha:0<a) (hd:0<d)
  (lC:0<τ) (j6:0<ell)
  (jL:τ+ell< (1:ℝ)/10):
  ∀ᶠ n : ℕ in atTop,
   ell * (n:ℝ)^2/160≤
    (a : ℝ)*d*
     ((dQ
       (c5 a n)
       (cT d n)
       (dG τ ell n)
       a (2*d)).card:ℝ):=by
 filter_upwards
  [Bz
   a d τ ell ha hd lC j6 jL] with n hn
 have alQ:(0:ℝ)<a:=by exact_mod_cast ha
 have alR:(0:ℝ)<d:=by exact_mod_cast hd
 calc
  ell * (n:ℝ)^2/160=
    ((a:ℝ)*d)*
      (ell*(n:ℝ)^2/(160*(a:ℝ)*d)):=by
   field_simp
  _ ≤ ((a :ℝ)*d)*
    ((dQ
      (c5 a n)
      (cT d n)
      (dG τ ell n)
      a (2*d)).card:ℝ):=
   mul_le_mul_of_nonneg_left hn (by positivity)
  _=_:=by ring
lemma KW
  (S:Finset ℕ) (b:ℕ→ℕ) (J:ℕ) (τ ell:ℝ)
  (aV:
    ∀ p∈S,p.Prime∧3<p∧J<p∧b p % p≠0)
  (lC:0<τ) (j6:0<ell)
  (jL:τ+ell< (1:ℝ)/10):
  ∀ᶠ n : ℕ in atTop,
    ∀ aR ∈ fD S b J,
     d8 S b aR*
       ell*(n:ℝ)^2/160≤
      fO
        S b n aR τ ell/
       (((∏ p∈S,p).totient:ℕ):ℝ):=by
 classical
 let W:=∏ p∈S,p
 have hW:0<W:=
  ZL fun p hp=> (aV p hp).1.pos
 have gX (a:ℕ) (ha:a∈W.divisors):0<a:=
  Za (Zi.mp ha).1 hW
 have ahs :
   ∀ᶠ n : ℕ in atTop,
    ∀ a ∈ W.divisors,∀ d∈W.divisors,
     ell * (n:ℝ)^2/160≤
      (a : ℝ)*d*
       ((dQ
         (c5 a n)
         (cT d n)
         (dG τ ell n)
         a (2*d)).card:ℝ):=by
  apply (XL W.divisors).mpr
  intro a ha
  apply (XL W.divisors).mpr
  intro d hd
  exact KV
   a d τ ell (gX a ha) (gX d hd) lC j6 jL
 filter_upwards [ahs] with n hn
 intro aR e4
 have Qc (a d:ℕ):
   0 ≤ cD
       S aR b a d:=
  oD
   S aR b a d
 have R5 :
   (ell * (n:ℝ)^2/160)*
       (∑ a ∈W.divisors,∑ d∈W.divisors,
         cD
          S aR b a d)≤
       fO
         S b n aR τ ell:=by
  calc
   _ = ∑ a ∈ W.divisors,∑ d∈W.divisors,
         (ell *(n:ℝ)^2/160)*
           cD
            S aR b a d:=by
        simp_rw[Zk]
   _ ≤ ∑ a ∈ W.divisors,∑ d∈W.divisors,
         cD
           S aR b a d*(a:ℝ)*d*
          ((dQ
            (c5 a n)
            (cT d n)
            (dG τ ell n)
            a (2*d)).card:ℝ):=by
        apply ZP
        intro a ha
        apply ZP
        intro d hd
        have E3:=mul_le_mul_of_nonneg_left
         (hn a ha d hd) (Qc a d)
        nlinarith
   _=_:=rfl
 have hb:∀ p∈S,¬ p∣b p:=by
  intro p hp pH
  exact (aV p hp).2.2.2
   (XO pH)
 have Ov:=
  xd
   S b J aR
   (fun p hp=> ⟨(aV p hp).1,(aV p hp).2.1⟩)
   hb e4
 have afo :
   (∑ a ∈W.divisors,∑ d∈W.divisors,
       cD S aR b a d)/
        (W.totient:ℝ)=
       d8 S b aR:=by
  simpa[W,Yp] using Ov
 change
  d8 S b aR*
   ell *(n:ℝ)^2/160≤
       fO
        S b n aR τ ell/(W.totient:ℝ)
 calc
  _=(ell *(n:ℝ)^2/160)*
        d8 S b aR:=by ring
  _ = (ell * (n:ℝ)^2/160)*
        ((∑ a∈W.divisors,∑ d∈W.divisors,
          cD
           S aR b a d)/(W.totient:ℝ)):=by
        rw[afo]
  _ = ((ell *(n:ℝ)^2/160)*
        (∑ a ∈W.divisors,∑ d∈W.divisors,
          cD
           S aR b a d))/(W.totient:ℝ):=by ring
  _≤_:=div_le_div_of_nonneg_right R5 (by positivity)
lemma H_
  (S:Finset ℕ):
  ∀ᶠ n:ℕ in atTop,
   (1/4:ℝ)≤ m8 S n:=by
 simpa[m8] using
  (vN
    (2*(∏ p∈S,p)) (dvd_mul_right 2 _))
lemma GI
  (S:Finset ℕ) (b:ℕ→ℕ) (J:ℕ) (τ ell:ℝ)
  (aV:
    ∀ p∈S,p.Prime∧3<p∧J<p∧b p % p≠0)
  (lC:0<τ) (j6:0<ell)
  (jL:τ+ell< (1:ℝ)/10):
  ∀ᶠ n : ℕ in atTop,
    ∀ aR ∈ fD S b J,
     d8 S b aR*
       ell*(n:ℝ)^2/320≤
      jE
       S b n aR τ ell:=by
 filter_upwards
  [KW
   S b J τ ell aV lC j6 jL,
   H_ S]
  with n ajp aoy
 intro aR e4
 have Ov:0<d8 S b aR:=
  wS S b aR
   (fun p hp=> (aV p hp).2.1)
 have aa3:=ajp aR e4
 have R5 :
   0 ≤ fO
        S b n aR τ ell/
       (((∏ p∈S,p).totient:ℕ):ℝ):=by
  exact (by positivity:
   0 ≤d8 S b aR*
    ell*(n:ℝ)^2/160).trans aa3
 unfold jE
 calc
  d8 S b aR*
       ell*(n:ℝ)^2/320=
   (1 / 2:ℝ)*
       (d8 S b aR*
         ell*(n:ℝ)^2/160):=by ring
  _ ≤ (1 / 2:ℝ)*
        (fO
          S b n aR τ ell/
          (((∏ p∈S,p).totient:ℕ):ℝ)):=
   mul_le_mul_of_nonneg_left aa3 (by norm_num)
  _ ≤ (2 * m8 S n)*
        (fO
          S b n aR τ ell/
          (((∏ p∈S,p).totient:ℕ):ℝ)):=by
   apply mul_le_mul_of_nonneg_right _ R5
   linarith
  _=_:=by ring
def qg : Prop :=
 ∀ (S : Finset ℕ) (b:ℕ→ℕ) (J:ℕ) (τ ell:ℝ),
  (∀ p∈S,p.Prime∧3<p∧J<p∧b p % p≠0)→
  0 < τ → 0 < ell→τ+ell< (1:ℝ)/10→
    ∀ aR ∈ fD S b J,
     Tendsto
      (fun n : ℕ=>
       |gP S b n J aR
            (aE n)
            (b7
              (fun m=>ZU (τ*(m:ℝ))) n)
            τ ell -
        jE
            S b n aR τ ell| /(n:ℝ)^2)
      atTop (nhds 0)
lemma tL
  (aip:qg):
  m7:=by
 apply Cn.mpr
 refine ⟨(1/640:ℝ),by norm_num,?_⟩
 intro S b J τ ell aV lC j6 jL
 have KB :
   ∀ᶠ n : ℕ in atTop,
       ∀ aR ∈ fD S b J,
        |gP S b n J aR
          (aE n)
          (b7
            (fun m=>ZU (τ*(m:ℝ))) n)
          τ ell -
         jE
          S b n aR τ ell| /(n:ℝ)^2<
         d8 S b aR*ell/640:=by
  apply (XL
   (fD S b J)).mpr
  intro aR e4
  apply (tendsto_order.1
   (aip S b J τ ell aV lC j6 jL
       aR e4)).2
  have Ov:0<d8 S b aR:=
   wS S b aR
       (fun p hp=> (aV p hp).2.1)
  positivity
 filter_upwards
  [GI
   S b J τ ell aV lC j6 jL,
   KB,eventually_gt_atTop (0:ℕ)]
  with n aa3 akH hn
 intro aR e4
 have Ru:(0:ℝ)<n:=by exact_mod_cast hn
 have amc:=aa3 aR e4
 have afq:=akH aR e4
 have ak1 :
   |gP S b n J aR
        (aE n)
        (b7
          (fun m=>ZU (τ*(m:ℝ))) n)
        τ ell -
       jE
        S b n aR τ ell| <
       (d8 S b aR*ell/640)*
         (n:ℝ)^2:=
  (div_lt_iff₀ (UK Ru)).mp afq
 have ajT:=neg_abs_le
  (gP S b n J aR
    (aE n)
    (b7
       (fun m=>ZU (τ*(m:ℝ))) n)
    τ ell -
    jE
       S b n aR τ ell)
 nlinarith
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
lemma qW
  (iQ:Finset ℕ) (c8:ℕ→ℂ) (b9:ℤ):
  WK (aO iQ c8 b9) 1:=by
 intro α
 simpa using LI iQ c8 b9 α 1
lemma qG
  (a d n:ℕ) (τ ell:ℝ):
  WK
   (b8 a d n τ ell) 1:=by
 intro α
 unfold b8
 rw [(qW _ _ _) α,
  (qW _ _ _) α,
  (qW _ _ _) α]
lemma NU
  (eo:ℝ) (wQ:eo<1):
  ZR (0:ℝ) 1∩ZO (0:ℝ) eo=
   ZR (0:ℝ) eo:=by
 ext x
 simp g7 [WS,Te,Zm,
  Z8,sub_zero]
 constructor
 · rintro ⟨⟨hx,_⟩,pC⟩
   exact ⟨hx,(abs_of_pos hx).symm▸pC⟩
 · rintro ⟨hx,jR⟩
   refine ⟨⟨hx,le_of_lt (jR.trans_lt wQ)⟩,?_⟩
   simpa[abs_of_pos hx] using jR
lemma N9
  (eo:ℝ) (wQ:eo<1):
  ZR (0:ℝ) 1∩ZO (1:ℝ) eo=
   Zy (1 - eo) 1:=by
 ext x
 simp g7 [WS,Te,Zm,
  Z8,TZ]
 constructor
 · rintro ⟨⟨_,hx⟩,pC⟩
   rw[abs_of_nonpos (sub_nonpos.mpr hx)]at pC
   constructor<;>linarith
 · rintro ⟨j5,jR⟩
   have gX:0<x:=by linarith
   refine ⟨⟨gX,jR⟩,?_⟩
   rw[abs_of_nonpos (sub_nonpos.mpr jR)]
   linarith
lemma El
  (f:ℝ→ℂ) (hf:Continuous f)
  (Rz:WK f 1)
  (eo:ℝ) (i6:0≤eo) (nF:eo<1):
  (∫ α in ZR (0:ℝ) 1∩
    ZO (0:ℝ) eo,f α)+
  (∫ α in ZR (0:ℝ) 1∩
    ZO (1:ℝ) eo,f α)=
    ∫ α in Zy (-eo) eo,f α:=by
 rw [NU eo nF,
  N9 eo nF,
  integral_Icc_eq_integral_Ioc,
  integral_Icc_eq_integral_Ioc]
 rw [← intervalIntegral.integral_of_le i6,
  ← intervalIntegral.integral_of_le (by linarith:1 - eo≤1),
  ← intervalIntegral.integral_of_le (by linarith: -eo≤eo)]
 have QJ :
   (∫ α in (1 - eo)..1,f α)=
       ∫ α in (-eo)..0,f α:=by
  calc
   (∫ α in (1 - eo)..1,f α)=
        ∫ α in (-eo+1)..(0+1),f α:=by
         congr 1<;>ring
   _ = ∫ α in (-eo)..0,f (α+1):=
       (intervalIntegral.integral_comp_add_right f 1).symm
   _ = ∫ α in (-eo)..0,f α:=by
       apply intervalIntegral.integral_congr
       intro α _
       exact Rz α
 rw[QJ,add_comm]
 exact intervalIntegral.integral_add_adjacent_intervals
  (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
lemma BG
  (a d n:ℕ) (τ ell eo:ℝ)
  (i6:0≤eo) (nF:eo<1):
  (∫ α in ZR (0:ℝ) 1∩
    ZO (0:ℝ) eo,
    b8 a d n τ ell α)+
  (∫ α in ZR (0:ℝ) 1∩
    ZO (1:ℝ) eo,
    b8 a d n τ ell α)=
  ∫ α in Zy (-eo) eo,
    b8 a d n τ ell α:=by
 apply El _
  ?_ (qG a d n τ ell)
  eo i6 nF
 unfold b8
  aO GoldbachChain.e
 fun_prop
lemma uY
  (bF:ℕ) (dO:0<bF):
  (1,(0:ℤ))∈GoldbachChain.nP bF:=by
 unfold GoldbachChain.nP
 apply ZB.mpr
 refine ⟨ZH.mpr ⟨?_,?_⟩,?_⟩
 · exact ZK.mpr ⟨by omega,by omega⟩
 · apply ZK.mpr
   constructor<;>omega
 · norm_num
lemma nV
  (cE bF:ℕ)
  (aV:0<cE) (dO:0<bF):
  (1,(0:ℤ),(0:ℤ))∈
    aZ cE bF:=by
 unfold aZ
 apply Ze.mpr
 refine ⟨(((1,(0:ℤ)),(0:ℕ)),(0:ℤ)),?_,?_⟩
 · apply ZH.mpr
   refine ⟨ZH.mpr ⟨?_,?_⟩,?_⟩
   · exact uY bF dO
   · exact ZI.mpr aV
   · exact ZK.mpr ⟨by omega,by omega⟩
 · norm_num
lemma tQ
  (cE bF:ℕ)
  (aV:0<cE) (dO:0<bF):
  (1,(1:ℤ),(0:ℤ))∈
    aZ cE bF:=by
 unfold aZ
 apply Ze.mpr
 refine ⟨(((1,(0:ℤ)),(0:ℕ)),(1:ℤ)),?_,?_⟩
 · apply ZH.mpr
   refine ⟨ZH.mpr ⟨?_,?_⟩,?_⟩
   · exact uY bF dO
   · exact ZI.mpr aV
   · exact ZK.mpr ⟨by omega,by omega⟩
 · norm_num
lemma tq
  (cE bC:ℕ)
  (nP:Finset f5) (center :ℝ)
  (gX:∀ bY∈nP,0<bY.1)
  (qH :∃ aP dH:ℤ,
   (1,aP,dH)∈nP∧
     b6 cE 1 aP dH= center):
  cI cE bC nP center=
   ZO center (1/((bC:ℝ)+1)):=by
 obtain ⟨aP,dH,nY,dM⟩:=qH
 apply Wd
 · intro α oK
   simp g7 [cI,Zr]at oK
   obtain ⟨bY,alS,pC⟩:= oK
   obtain ⟨iW,q7⟩:=ZB.mp alS
   have bU:(1:ℝ)≤(bY.1:ℝ):=by
    exact_mod_cast gX bY iW
   have k9:(0:ℝ)< (bC:ℝ)+1:=by positivity
   have wQ:
     1 /((bY.1:ℝ)*(bC+1))≤
         1/((bC:ℝ)+1):=by
    apply YO k9
    nlinarith
   unfold dN at pC
   rw[q7]at pC
   exact (Yz wQ) pC
 · intro α oK
   simp g7 [cI,Zr]
   refine ⟨(1,aP,dH),
    ZB.mpr ⟨nY,dM⟩,?_⟩
   unfold dN
   rw[dM]
   simpa using oK
lemma o3
  (cE bF bC:ℕ)
  (aV:0<cE) (dO:0<bF):
  cI cE bC
   (aZ cE bF) 0=
     ZO (0:ℝ) (1/((bC:ℝ)+1)):=by
 apply tq
 · intro bY iW
   exact (dK
    cE bF bY iW).1
 · refine ⟨0,0,
    nV
     cE bF aV dO,?_⟩
   simp[b6]
lemma pO
  (cE bF bC:ℕ)
  (aV:0<cE) (dO:0<bF):
  cI cE bC
   (aZ cE bF) 1=
     ZO (1:ℝ) (1/((bC:ℝ)+1)):=by
 apply tq
 · intro bY iW
   exact (dK
    cE bF bY iW).1
 · refine ⟨1,0,
    tQ
     cE bF aV dO,?_⟩
   simp[b6]
lemma pD
  (cE bF:ℕ)
  (aV:0<cE) (dO:0<bF):
  (0 :ℝ)∈cZ cE
   (aZ cE bF):=by
 apply Ze.mpr
 refine ⟨(1,(0:ℤ),(0:ℤ)),
  nV
   cE bF aV dO,?_⟩
 simp[b6]
lemma p9
  (cE bF:ℕ)
  (aV:0<cE) (dO:0<bF):
  (1 :ℝ)∈cZ cE
   (aZ cE bF):=by
 apply Ze.mpr
 refine ⟨(1,(1:ℤ),(0:ℤ)),
  tQ
   cE bF aV dO,?_⟩
 simp[b6]
lemma EI
  (center eo:ℝ) (dM:center<0):
  ZR (0:ℝ) 1∩ZO center eo⊆
   ZO (0:ℝ) eo:=by
 intro α oK
 obtain ⟨⟨gX,_⟩,pC⟩:= oK
 rw[Zm,Z8]at pC⊢
 rw[abs_of_pos (by linarith:0<α - center)]at pC
 rw[sub_zero,abs_of_pos gX]
 linarith
lemma EK
  (center eo:ℝ) (dM:1<center):
  ZR (0:ℝ) 1∩ZO center eo⊆
   ZO (1:ℝ) eo:=by
 intro α oK
 obtain ⟨⟨_,jR⟩,pC⟩:= oK
 rw[Zm,Z8]at pC⊢
 rw[abs_of_neg (by linarith:α - center<0)]at pC
 rw[abs_of_nonpos (sub_nonpos.mpr jR)]
 linarith
lemma Gt
  (cE bF bC:ℕ)
  (center :ℝ)
  (aV:0<cE)
  (dO:0<bF)
  (lA:
    2*(cE*bF)^2<bC+1)
  (dM:center∈cZ cE
    (aZ cE bF))
  (Oy:center<0∨1<center):
  Set.Ioc (0:ℝ) 1∩
    cI cE bC
     (aZ cE bF) center= ∅ :=by
 let nP:=aZ cE bF
 have Ra:=qU
  cE bF bC nP aV
   (dK cE bF)
   lA
 apply Set.eq_empty_iff_forall_notMem.mpr
 intro α oK
 obtain ⟨agy,Ku⟩:= oK
 have PL:=Ku
 simp g7 [cI,Zr]at PL
 obtain ⟨bY,Ox,pC⟩:=PL
 obtain ⟨iW,nD⟩:=ZB.mp Ox
 have bU:(1:ℝ)≤(bY.1:ℝ):=by
  exact_mod_cast (dK
   cE bF bY iW).1
 have k9:(0:ℝ)< (bC:ℝ)+1:=by positivity
 have wQ:
   1 /((bY.1:ℝ)*(bC+1))≤
       1/((bC:ℝ)+1):=by
  apply YO k9
  nlinarith
 unfold dN at pC
 rw[nD]at pC
 rcases Oy with Rw | afr
 · have aht:=EI
    center _ Rw ⟨agy,pC⟩
   have i6:α∈cI
       cE bC nP 0:=by
    rw [o3
     cE bF bC aV dO]
    exact (Yz wQ) aht
   exact Xb.mp
    (Ra dM
       (pD
         cE bF aV dO)
       (ne_of_lt Rw)) Ku i6
 · have aht:=EK
    center _ afr ⟨agy,pC⟩
   have nF:α∈cI
       cE bC nP 1:=by
    rw [pO
     cE bF bC aV dO]
    exact (Yz wQ) aht
   exact Xb.mp
    (Ra dM
       (p9
         cE bF aV dO)
       (ne_of_gt afr)) Ku nF
lemma nW
  (center eo:ℝ):
  ZO center eo=
   Zy (center - eo) (center+eo):=by
 ext α
 simp g7 [Zm,Z8,TZ,abs_le]
 constructor
 · intro h
   constructor<;>linarith[h.1,h.2]
 · intro h
   constructor<;>linarith[h.1,h.2]
lemma vq
  (f:ℝ→ℂ) (center eo:ℝ)
  (wQ:0≤eo):
  (∫ α in ZO center eo,f (α - center))=
    ∫ β in ZO (0:ℝ) eo,f β:=by
 rw [nW,
  nW,
  zero_sub,zero_add,integral_Icc_eq_integral_Ioc,
  integral_Icc_eq_integral_Ioc,
  ← intervalIntegral.integral_of_le (by linarith:center - eo≤ center+eo),
  ← intervalIntegral.integral_of_le (by linarith: -eo≤eo)]
 calc
  (∫ α in (center - eo)..(center+eo),f (α - center))=
    ∫ α in (-eo+ center)..(eo+ center),f (α - center):=by
     congr 1<;>ring
  _ = ∫ β in (-eo)..radius,f ((β+ center) - center):=
    (intervalIntegral.integral_comp_add_right
      (fun α=>f (α - center)) center).symm
  _=_:=by simp
lemma z5
  (f:ℝ→ℂ) (hf:Continuous f)
  (Rz:WK f 1)
  (eo:ℝ) (wQ:0≤eo)
  (KI:2*eo≤1):
  (∫ α in Zy (-eo) eo,f α)=
    (∫ α in (0:ℝ)..1,f α) -
      ∫ α in Zy eo (1 - eo),f α:=by
 rw [integral_Icc_eq_integral_Ioc,
  integral_Icc_eq_integral_Ioc,
  ← intervalIntegral.integral_of_le
    (by linarith: -eo≤eo),
  ← intervalIntegral.integral_of_le
    (by linarith:eo≤1 - eo)]
 have af9 :
   (∫ α in (-eo)..0,f α)=
     ∫ α in (1 - eo)..1,f α:=by
  calc
   (∫ α in (-eo)..0,f α)=
     ∫ α in (-eo)..0,f (α+1):=by
      apply intervalIntegral.integral_congr
      intro α _
      exact (Rz α).symm
   _ = ∫ α in (-eo+1)..(0+1),f α:=
     intervalIntegral.integral_comp_add_right f 1
   _=_:=by congr 1<;>ring
 have ahu :
   (∫ α in (-eo)..radius,f α)=
     (∫ α in (-eo)..0,f α)+
       ∫ α in (0:ℝ)..radius,f α:=
  (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
 have kB :
   (∫ α in (0:ℝ)..(1 - eo),f α)=
     (∫ α in (0:ℝ)..radius,f α)+
       ∫ α in eo..(1 - eo),f α:=
  (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
 have M8 :
   (∫ α in (0:ℝ)..1,f α)=
     ((∫ α in (0:ℝ)..radius,f α)+
       ∫ α in eo..(1 - eo),f α)+
        ∫ α in (1 - eo)..1,f α:=by
  rw[← kB]
  exact (intervalIntegral.integral_add_adjacent_intervals
   (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
 rw[ahu,af9,M8]
 ring
lemma k3
  (a d n:ℕ) (τ ell eo:ℝ)
  (wQ:0≤eo) (KI:2*eo≤1):
  (∫ β in Zy (-eo) eo,
    b8 a d n τ ell β)=
     ((dQ
       (c5 a n)
       (cT d n)
       (dG τ ell n)
       a (2*d)).card:ℂ) -
     ∫ β in Zy eo (1 - eo),
       b8 a d n τ ell β:=by
 have aaB:
   Continuous (b8 a d n τ ell):=by
  unfold b8
   aO GoldbachChain.e
  fun_prop
 rw [z5
  _ aaB
  (qG a d n τ ell)
  eo wQ KI,
  FH]
end Erdos689
end
section
open Finset
namespace Erdos689
def lP
  (S:Finset ℕ) (aR aD:ℕ):Finset ℕ:=by
 classical
 exact (ZC (aF S aD)).filter
  fun residue=>residue % (∏ p∈S,p)=aR∧
   ZD residue (aF S aD)
def wB
  (S:Finset ℕ) (b:ℕ→ℕ) (a aD:ℕ):Finset ℕ:=by
 classical
 exact (ZC (aF S aD)).filter
  fun residue=>
   ZD residue (aF S aD)∧
      e8 S b (2*(a*residue))=0
def vO
  (S:Finset ℕ) (b:ℕ→ℕ) (d aD:ℕ):Finset ℕ:=by
 classical
 exact (ZC (aF S aD)).filter
  fun residue=>
   ZD residue (aF S aD)∧
      e8 S b (2*(2*d*residue))=0
lemma z6
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d aD:ℕ):
  cO
    S b aR a d aD =
   (lP S aR aD).product
     ((wB S b a aD).product
       (vO S b d aD)):=by
 classical
 ext bR
 rcases bR with ⟨jf,left,right⟩
 constructor
 · intro k8
   unfold cO at k8
   obtain ⟨ahs,s8⟩:=ZB.mp k8
   unfold iF at ahs
   obtain ⟨DY,o8⟩:=ZH.mp ahs
   obtain ⟨Nl,Lq⟩:=ZH.mp o8
   unfold kA at s8
   obtain ⟨Jk,oM,m6,
    lV,abM,abd⟩:=s8
   apply ZH.mpr
   refine ⟨?_,ZH.mpr ⟨?_,?_⟩⟩
   · exact ZB.mpr
      ⟨DY,Jk,oM⟩
   · exact ZB.mpr
      ⟨Nl,m6,abM⟩
   · exact ZB.mpr
      ⟨Lq,lV,abd⟩
 · intro k8
   obtain ⟨nS,o8⟩:=ZH.mp k8
   obtain ⟨i7,jS⟩:=ZH.mp o8
   obtain ⟨DY,Jk,oM⟩:=
    ZB.mp nS
   obtain ⟨Nl,m6,abM⟩:=
    ZB.mp i7
   obtain ⟨Lq,lV,abd⟩:=
    ZB.mp jS
   apply ZB.mpr
   refine ⟨ZH.mpr
    ⟨DY,ZH.mpr
     ⟨Nl,Lq⟩⟩,?_⟩
   exact ⟨Jk,oM,m6,
    lV,abM,abd⟩
lemma qO
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d aD:ℕ) (kL:ℤ):
  (∑ bR ∈ cO
     S b aR a d aD,
    jr
     (aF S aD)
     bR.1 bR.2.1 bR.2.2 a d kL)=
    (∑ jf ∈lP
       S aR aD,
      GoldbachChain.e
       (((jf:ℝ)*kL)/
         aF S aD))*
    (∑ left∈wB
       S b a aD,
      GoldbachChain.e
       ((((a:ℝ)*left)*kL)/
         aF S aD))*
    (∑ right∈vO
       S b d aD,
      GoldbachChain.e
       (((((-2*(d:ℤ):ℤ):ℝ)*right)*kL)/
         aF S aD)):=by
 classical
 rw[z6]
 let kd:=lP S aR aD
 let QK:=wB S b a aD
 let Oz:=vO S b d aD
 let L:=aF S aD
 let F:ℕ→ℂ:= fun jf=>
  GoldbachChain.e (((jf:ℝ)*kL)/L)
 let G:ℕ→ℂ:= fun left=>
  GoldbachChain.e ((((a:ℝ)*left)*kL)/L)
 let H:ℕ→ℂ:= fun right=>
  GoldbachChain.e (((((-2*(d:ℤ):ℤ):ℝ)*right)*kL)/L)
 change
  (∑ bR∈kd.product (QK.product Oz),
    F bR.1*G bR.2.1*H bR.2.2)=
    (∑ jf∈kd,F jf)*
      (∑ left∈QK,G left)*
      (∑ right∈Oz,H right)
 simp[Yp,Zk,Z1]
 calc
  _ = ∑ jf∈kd,∑ right∈Oz,∑ left∈QK,
    F jf*G left *H right:=by
   apply ZG rfl
   intro jf nS
   exact YB
  _ = ∑ right∈Oz,∑ jf∈kd,∑ left∈QK,
    F jf*G left *H right:=by
   exact YB
  _ =_:=by
   apply ZG rfl
   intro right jS
   exact YB
def gQ
  (S:Finset ℕ) (aD aP:ℕ)
  (dH lift:ℤ):ℤ:=
 (aP : ℤ)*
   ((aF S aD /
     aD:ℕ):ℤ) -
  dH *
   ((aF S aD /
     (∏ p∈S,p):ℕ):ℤ)+
  lift *(aF S aD:ℤ)
lemma xg
  (S:Finset ℕ)
  (aD p aP aR:ℕ)
  (dH lift:ℤ)
  (aV:∀ s∈S,s.Prime)
  (bU:0<aD)
  (oE:p∈S)
  (qE:p^2∣aD)
  (f4:ZD aP aD):
  (∑ jf ∈ lP
     S aR aD,
    GoldbachChain.e
     (((jf :ℝ)*
       gQ
        S aD aP dH lift)/
         aF S aD))=0:=by
 simpa [lP,
  gQ, mul_comm] using
   (Cm
      S aD p aP aR dH lift
      aV bU oE qE f4)
lemma zQ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aD p aP aR a d:ℕ)
  (dH lift:ℤ)
  (aV:∀ s∈S,s.Prime)
  (bU:0<aD)
  (oE:p∈S)
  (qE:p^2∣aD)
  (f4:ZD aP aD):
  (∑ bR ∈cO
     S b aR a d aD,
    jr
     (aF S aD)
     bR.1 bR.2.1 bR.2.2 a d
     (gQ
       S aD aP dH lift))=0:=by
 rw[qO]
 rw [xg
  S aD p aP aR dH lift
  aV bU oE qE f4]
 ring
lemma n5
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d aD:ℕ)
  (τ ell:ℝ) (kL:ℤ) (β:ℝ):
  (∑ bR ∈cO
     S b aR a d aD,
    j8
     S n a d aD bR.1 bR.2.1 bR.2.2
     τ ell kL β)=
    (∑ bR∈cO
       S b aR a d aD,
      jr
       (aF S aD)
       bR.1 bR.2.1 bR.2.2 a d kL)*
      (1 /((aF S aD).totient:ℂ))^3*
        b8 a d n τ ell β:=by
 classical
 calc
  _ = ∑ bR ∈ cO
     S b aR a d aD,
    (jr
      (aF S aD)
      bR.1 bR.2.1 bR.2.2 a d kL*
        (1 /((aF
          S aD).totient:ℂ))^3)*
          b8 a d n τ ell β:=by
   apply ZG rfl
   intro bR k8
   exact FI
    S n a d aD bR.1 bR.2.1 bR.2.2
     τ ell kL β
  _ =_:=by
   rw[Z1,Z1]
lemma zo
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aD p aP aR a d:ℕ)
  (dH lift:ℤ) (τ ell β:ℝ)
  (aV:∀ s∈S,s.Prime)
  (bU:0<aD)
  (oE:p∈S)
  (qE:p^2∣aD)
  (f4:ZD aP aD):
  (∑ bR ∈cO
     S b aR a d aD,
    j8
     S n a d aD bR.1 bR.2.1 bR.2.2
     τ ell
     (gQ
       S aD aP dH lift) β)=0:=by
 rw[n5]
 rw [zQ
  S b aD p aP aR a d dH lift
  aV bU oE qE f4]
 ring
lemma yD
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d q₀ r₀:ℕ)
  (aV:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (cP:ZD a d)
  (e4:∀ p∈S,¬ p∣aR)
  (hb:∀ p∈S,¬ p∣b p)
  (p7:2*d*r₀=a*q₀+aR):
  (((g4
    S b aR a d q₀ r₀).card:ℕ):ℝ)*
    (((∏ p∈S,p):ℕ):ℝ)/
      ((((∏ p∈S,p).totient:ℕ):ℝ))^3=
    ((a :ℝ)*d*
      cD S aR b a d)/
       ((((∏ p∈S,p).totient:ℕ):ℝ)):=by
 have hW:0< ∏ p∈S,p:=
  ZL fun p hp=> (aV p hp).1.pos
 have R6:0<a:=Za ha hW
 have R7:0<d:=Za hd hW
 have aof:0< (∏ p∈S,p).totient:=Y9.mpr hW
 have alQ:(a:ℝ)≠0:=by exact_mod_cast R6.ne'
 have alR:(d:ℝ)≠0:=by exact_mod_cast R7.ne'
 have aog:((((∏ p∈S,p).totient:ℕ):ℝ))≠0:=by
  exact_mod_cast aof.ne'
 rw [A5
  S aR a d q₀ r₀ b
  (fun p hp=> (aV p hp).1)
  (fun p hp=>by have h:=(aV p hp).2; omega)
  ha hd cP e4 hb p7]
 field_simp
end Erdos689
end
section
open Finset
namespace Erdos689
def e5
  (S:Finset ℕ) (b:ℕ→ℕ) (aR a d:ℕ):
  Finset (ℕ×ℕ×ℕ):=
 (cO S b aR a d 1).filter
   fun bR=>
    (a *bR.2.1+bR.1) % (∏ p∈S,p)=
       (2*d*bR.2.2) % (∏ p∈S,p)
def m5
  (S:Finset ℕ) (aR a d q₀ r₀ k:ℕ):ℕ×ℕ×ℕ:=
 (aR,
   (((2*d)*k+q₀) % (∏ p∈S,p),
     (a*k+r₀) % (∏ p∈S,p)))
lemma jN
  (S:Finset ℕ) (b:ℕ→ℕ) (aR a d:ℕ)
  (bR:ℕ×ℕ×ℕ):
  bR ∈ e5 S b aR a d↔
   bR.1 < (∏ p∈S,p)∧
    bR.2.1< (∏ p∈S,p)∧
    bR.2.2< (∏ p∈S,p)∧
    bR.1 % (∏ p∈S,p)=aR∧
    ZD bR.1 (∏ p∈S,p)∧
    ZD bR.2.1 (∏ p∈S,p)∧
    ZD bR.2.2 (∏ p∈S,p)∧
    e8 S b (2*(a*bR.2.1))=0∧
    e8 S b (2*(2*d*bR.2.2))=0∧
    (a *bR.2.1+bR.1) % (∏ p∈S,p)=
      (2*d*bR.2.2) % (∏ p∈S,p):=by
 simp[e5,
  cO,
  iF,
  kA,
  aF,and_assoc]
lemma l9
  (S:Finset ℕ) (u v k:ℕ)
  (aV:∀ p∈S,p.Prime):
  LY S u v k↔
   ZD (u*k+v) (∏ p∈S,p):=by
 constructor
 · intro qH
   apply WP
   intro p hp
   exact ((aV p hp).coprime_iff_not_dvd.mpr
    (qH p hp)).symm
 · intro cP p hp
   have QZ:p∣∏ q∈S,q:=
    Z6 (fun q:ℕ=>q) hp
   have Ov:= cP.coprime_dvd_right QZ
   exact (aV p hp).coprime_iff_not_dvd.mp Ov.symm
lemma G9
  (W a d:ℕ) (cP:ZD a (2*d)):
  (a : ZMod W)*(Tf a (2*d):ZMod W)+
   ((2*d:ℕ):ZMod W)*
     (Tj a (2*d):ZMod W)=1:=by
 have B6:=SM a (2*d)
 have o7:= congrArg (fun x:ℤ=> (x:ZMod W)) B6
 simpa[cP] using o7.symm
lemma FO
  (W aR a d q₀ r₀:ℕ)
  (cP:ZD a (2*d))
  (p7:2*d*r₀=a*q₀+aR)
  (left right:ZMod W)
  (s9 :
    (a :ZMod W)*left+(aR:ZMod W)=
     ((2*d:ℕ):ZMod W)*right):
  ∃! k :ZMod W,
    left=((2*d:ℕ):ZMod W)*k+(q₀:ZMod W)∧
     right=(a:ZMod W)*k+(r₀:ZMod W):=by
 let A:ZMod W:=a
 let B:ZMod W:=(2*d:ℕ)
 let U:ZMod W:=Tf a (2*d)
 let V:ZMod W:=Tj a (2*d)
 have MJ:A*U+B*V=1:=
  G9 W a d cP
 have aef:
   B*(r₀:ZMod W)=A*(q₀:ZMod W)+(aR:ZMod W):=by
  simpa[A,B] using
   congrArg (fun n7:ℕ=> (n7:ZMod W)) p7
 have aiq:
   A *(left - (q₀:ZMod W))=
    B*(right - (r₀:ZMod W)):=by
  dsimp[A,B]at s9 aef⊢
  linear_combination s9+aef
 let k:ZMod W:=
  U*(right - (r₀:ZMod W))+V*(left - (q₀:ZMod W))
 have i7 :B*k=left - (q₀:ZMod W):=by
  dsimp[k]
  calc
   B * (U*(right - (r₀:ZMod W))+
     V*(left - (q₀:ZMod W)))=
    U *(B*(right - (r₀:ZMod W)))+
     B*V*(left - (q₀:ZMod W)):=by ring
   _ = U*(A*(left - (q₀:ZMod W)))+
    B*V*(left - (q₀:ZMod W)):=by rw[← aiq]
   _=(A*U+B*V)*(left - (q₀:ZMod W)):=by ring
   _=_:=by rw[MJ,one_mul]
 have jS :A*k=right - (r₀:ZMod W):=by
  dsimp[k]
  calc
   A * (U*(right - (r₀:ZMod W))+
     V*(left - (q₀:ZMod W)))=
    A *U*(right - (r₀:ZMod W))+
     V*(A*(left - (q₀:ZMod W))):=by ring
   _ = A*U*(right - (r₀:ZMod W))+
    V*(B*(right - (r₀:ZMod W))):=by rw[aiq]
   _=(A*U+B*V)*(right - (r₀:ZMod W)):=by ring
   _=_:=by rw[MJ,one_mul]
 refine ⟨k,⟨?_,?_⟩,?_⟩
 · change left=B*k+(q₀:ZMod W)
   calc
    left=(left - (q₀:ZMod W))+q₀:=by ring
    _=B*k+q₀:=by rw[← i7]
 · change right=A*k+(r₀:ZMod W)
   calc
    right=(right - (r₀:ZMod W))+r₀:=by ring
    _=A*k+r₀:=by rw[← jS]
 · intro k' hk'
   have hB :B*k'=B*k:=by
    calc
     B * k'=left - (q₀:ZMod W):=by
      change ((2*d:ℕ):ZMod W)*k'=
          left - (q₀:ZMod W)
      rw[hk'.1]
      ring
     _=B*k:=i7.symm
   have hA:A*k'=A*k:=by
    calc
     A *k'=right - (r₀:ZMod W):=by
      change (a:ZMod W)*k'=right - (r₀:ZMod W)
      rw[hk'.2]
      ring
     _=A*k:=jS.symm
   calc
    k'=(A*U+B*V)*k':=by rw[MJ,one_mul]
    _=U*(A*k')+V*(B*k'):=by ring
    _=U*(A*k)+V*(B*k):=by rw[hA,hB]
    _=(A*U+B*V)*k:=by ring
    _=k:=by rw[MJ,one_mul]
lemma n8
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d q₀ r₀ k:ℕ)
  (aV:∀ p∈S,p.Prime)
  (jP:aR< ∏ p∈S,p)
  (u9:ZD aR (∏ p∈S,p))
  (p7:2*d*r₀=a*q₀+aR):
  k ∈ g4
    S b aR a d q₀ r₀↔
   k < (∏ p∈S,p)∧
    m5
      S aR a d q₀ r₀ k∈
     e5
      S b aR a d:=by
 classical
 let W:ℕ:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aV p hp).pos
 have Qr := oF
  a d aR q₀ r₀ k p7
 have aeg :
   e8 S b
     (2*(a*(((2*d)*k+q₀) % W)))=
    e8 S b (2*a*(q₀+2*d*k)):=by
  apply lH
  simp[W,Yj,XK,add_comm,
   mul_comm,Sh,X7]
 have ac9 :
   e8 S b
     (2*(2*d*((a*k+r₀) % W)))=
    e8 S b
     (2*(a*(q₀+2*d*k)+aR)):=by
  apply lH
  rw[Qr]
  have QN:
    Yx W ((a*k+r₀) % W) (r₀+a*k):=by
   simp[Yx,add_comm]
  change Yx W
   (2*(2*d*((a*k+r₀) % W)))
   (2*((2*d)*(r₀+a*k)))
  simpa[X7] using QN.mul_left (2*(2*d))
 have s9 :
   (a *(((2*d)*k+q₀) % W)+aR) % W=
     (2*d*((a*k+r₀) % W)) % W:=by
  have adX:
    Yx W (((2*d)*k+q₀) % W)
     (q₀+2*d*k):=by
   simp[Yx,add_comm]
  have ac_:
    Yx W ((a*k+r₀) % W) (r₀+a*k):=by
   simp[Yx,add_comm]
  change Yx W
   (a*(((2*d)*k+q₀) % W)+aR)
   (2*d*((a*k+r₀) % W))
  exact ((adX.mul_left a).add_right aR).trans
   (Qr▸(ac_.mul_left (2*d)).symm)
 constructor
 · intro nY
   unfold g4 at nY
   obtain ⟨aeh,m6,lV⟩:=
    ZB.mp nY
   unfold oY at aeh
   obtain ⟨Pq,aei⟩:=ZB.mp aeh
   have hk:k<W:=ZI.mp Pq
   refine ⟨hk,?_⟩
   rw[jN]
   dsimp[m5]
   refine ⟨jP,
    Yh _ hW,Yh _ hW,
    Zo jP,u9,?_,?_,?_,?_,
    s9⟩
   · apply (Zn _ W).mpr
     exact (l9
      S (2*d) q₀ k aV).mp m6
   · apply (Zn _ W).mpr
     exact (l9
      S a r₀ k aV).mp lV
   · rw[aeg]
     exact aei.1
   · rw[ac9]
     exact aei.2
 · rintro ⟨hk,k8⟩
   rw[jN]at k8
   dsimp[m5]at k8
   obtain ⟨_,_,_,_,_,m6,lV,
    aeB,adY,_⟩:=k8
   unfold g4
   apply ZB.mpr
   refine ⟨?_,?_,?_⟩
   · unfold oY
     apply ZB.mpr
     refine ⟨ZI.mpr hk,?_⟩
     constructor
     · rw[← aeg]
       exact aeB
     · rw[← ac9]
       exact adY
   · apply (l9
      S (2*d) q₀ k aV).mpr
     exact (Zn _ W).mp m6
   · apply (l9
      S a r₀ k aV).mpr
     exact (Zn _ W).mp lV
lemma BH
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d q₀ r₀:ℕ)
  (aV:∀ p∈S,p.Prime)
  (jP:aR< ∏ p∈S,p)
  (u9:ZD aR (∏ p∈S,p))
  (cP:ZD a (2*d))
  (p7:2*d*r₀=a*q₀+aR):
  (e5
    S b aR a d).card=
    (g4
      S b aR a d q₀ r₀).card:=by
 classical
 let W:ℕ:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aV p hp).pos
 let _:NeZero W:=⟨Yf hW⟩
 symm
 apply Vm
  (fun k _=>m5
    S aR a d q₀ r₀ k)
 · intro k hk
   exact (n8
    S b aR a d q₀ r₀ k aV
     jP u9 p7).mp hk |>.2
 · intro k hk l hl n3
   have Sj:=(n8
    S b aR a d q₀ r₀ k aV
     jP u9 p7).mp hk |>.1
   have akI:=(n8
    S b aR a d q₀ r₀ l aV
     jP u9 p7).mp hl |>.1
   have OC:= congrArg
    (fun bR:ℕ×ℕ×ℕ=>bR.2.1) n3
   have NV:= congrArg
    (fun bR:ℕ×ℕ×ℕ=>bR.2.2) n3
   change ((2*d)*k+q₀) % W=
    ((2*d)*l+q₀) % W at OC
   change (a*k+r₀) % W=
    (a*l+r₀) % W at NV
   have abN:
     (((2*d)*k+q₀:ℕ):ZMod W)=
         (((2*d)*l+q₀:ℕ):ZMod W):=
    (Yy
      ((2*d)*k+q₀) ((2*d)*l+q₀) W).mpr OC
   have abe:
     ((a*k+r₀:ℕ):ZMod W)=
         ((a*l+r₀:ℕ):ZMod W):=
    (Yy
      (a*k+r₀) (a*l+r₀) W).mpr NV
   have hB :
     ((2*d:ℕ):ZMod W)*(k:ZMod W)=
         ((2*d:ℕ):ZMod W)*(l:ZMod W):=by
    have P8:
      (((2*d)*k:ℕ):ZMod W)=
          (((2*d)*l:ℕ):ZMod W):=by
     apply add_right_cancel (b:=(q₀:ZMod W))
     simpa g7 [Xt] using abN
    simpa g7 [WI] using P8
   have hA :
     (a :ZMod W)*(k:ZMod W)=
         (a:ZMod W)*(l:ZMod W):=by
    have P8:
      ((a*k:ℕ):ZMod W)=
          ((a*l:ℕ):ZMod W):=by
     apply add_right_cancel (b:=(r₀:ZMod W))
     simpa g7 [Xt] using abe
    simpa g7 [WI] using P8
   let U:ZMod W:=Tf a (2*d)
   let V:ZMod W:=Tj a (2*d)
   have MJ:
     (a:ZMod W)*U+((2*d:ℕ):ZMod W)*V=1:=
    G9 W a d cP
   have QN :(k:ZMod W)=(l:ZMod W):=by
    calc
     (k : ZMod W)=
      ((a:ZMod W)*U+((2*d:ℕ):ZMod W)*V)*
          (k:ZMod W):=by rw[MJ,one_mul]
     _ =U*((a:ZMod W)*(k:ZMod W))+
      V*(((2*d:ℕ):ZMod W)*(k:ZMod W)):=by ring
     _ = U*((a:ZMod W)*(l:ZMod W))+
      V *(((2*d:ℕ):ZMod W)*(l:ZMod W)):=by
          rw[hA,hB]
     _ =((a:ZMod W)*U+
      ((2*d:ℕ):ZMod W)*V)*(l:ZMod W):=by ring
     _=(l:ZMod W):=by rw[MJ,one_mul]
   have aaV:= congrArg ZMod.val QN
   simpa[Xo Sj,
    Xo akI] using aaV
 · intro bR k8
   have s8:=
    (jN
      S b aR a d bR).mp k8
   obtain ⟨DY,Nl,Lq,
    Jk,_,_,_,_,_,s9⟩:=s8
   have nS:bR.1=aR:=by
    simpa[Zo DY] using Jk
   have ada :
     (a : ZMod W)*(bR.2.1:ZMod W)+
          (aR:ZMod W)=
         ((2*d:ℕ):ZMod W)*(bR.2.2:ZMod W):=by
    have o7:=
     (Yy
       (a*bR.2.1+bR.1)
       (2*d*bR.2.2) W).mpr s9
    simpa[nS] using o7
   obtain ⟨k,hk,_⟩:=
    FO
     W aR a d q₀ r₀ cP p7
         (bR.2.1:ZMod W) (bR.2.2:ZMod W)
          ada
   have Sj:k.val<W:=ZMod.val_lt k
   have abN:
     (bR.2.1:ZMod W)=
         (((2*d)*k.val+q₀:ℕ):ZMod W):=by
    simpa g7 [Xt,WI,
     YC] using hk.1
   have abe:
     (bR.2.2:ZMod W)=
         ((a*k.val+r₀:ℕ):ZMod W):=by
    simpa g7 [Xt,WI,
     YC] using hk.2
   have OC:=
    (Yy
      bR.2.1 ((2*d)*k.val+q₀) W).mp abN
   have NV:=
    (Yy
      bR.2.2 (a*k.val+r₀) W).mp abe
   rw[Zo Nl]at OC
   rw[Zo Lq]at NV
   have adT:
     m5
         S aR a d q₀ r₀ k.val=bR:=by
    apply XQ
    · exact nS.symm
    · apply XQ
      · exact OC.symm
      · exact NV.symm
   have ahv :
     m5
         S aR a d q₀ r₀ k.val∈
          e5
           S b aR a d:=by
    rw[adT]
    exact k8
   refine ⟨k.val,?_,adT⟩
   exact (n8
    S b aR a d q₀ r₀ k.val aV
     jP u9 p7).mpr ⟨Sj,ahv⟩
lemma vY
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d:ℕ)
  (aV:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (cP:ZD a d)
  (jP:aR< ∏ p∈S,p)
  (u9:ZD aR (∏ p∈S,p)):
  (e5
    S b aR a d).card=
    (g4
      S b aR a d
      (kH aR a d)
      (tJ aR a d)).card:=by
 apply BH
  S b aR a d
  (kH aR a d)
  (tJ aR a d)
  (fun p hp=> (aV p hp).1)
  jP u9
  (CQ
    S a d aV ha cP)
 exact (uW
  S aR a d aV ha hd cP).2
lemma oI
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d:ℕ)
  (aV:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (cP:ZD a d)
  (jP:aR< ∏ p∈S,p)
  (e4:∀ p∈S,¬ p∣aR)
  (hb:∀ p∈S,¬ p∣b p):
  (((e5
    S b aR a d).card:ℕ):ℝ)*
    (((∏ p∈S,p):ℕ):ℝ)/
      ((((∏ p∈S,p).totient:ℕ):ℝ))^3=
    ((a :ℝ)*d*
      cD S aR b a d)/
       ((((∏ p∈S,p).totient:ℕ):ℝ)):=by
 have u9:ZD aR (∏ p∈S,p):=by
  apply WP
  intro p hp
  exact ((aV p hp).1.coprime_iff_not_dvd.mpr
   (e4 p hp)).symm
 rw [vY
  S b aR a d aV ha hd cP jP u9]
 apply yD
  S b aR a d
  (kH aR a d)
  (tJ aR a d)
  aV ha hd cP e4 hb
 exact (uW
  S aR a d aV ha hd cP).2
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def lX
  (C κ:ℝ) (cE:ℕ):ℝ:=
 2*C*(1+4*ZW*cE/κ)
def kM
  (C κ:ℝ) (cE:ℕ):ℝ:=
 3 *lX C κ cE*
  (1+lX C κ cE)^2
lemma tW
  (c C κ:ℝ) (hC:0≤C) (aoh:0<κ)
  (n cE bF:ℕ)
  (b9:ℤ) (β:ℝ)
  (dO:1≤bF)
  (lZ: |(b9:ℝ)| ≤2*(cE:ℝ))
  (adb:(n:ℝ)* |β| ≤(bF:ℝ)/κ):
  2 * e6 c C n b9 β≤
   lX C κ cE*
    (n:ℝ)*bF*
    ZV (-c*ZE (n:ℝ)^((1:ℝ)/10)):=by
 have DS:(1:ℝ)≤(bF:ℝ):=by
  exact_mod_cast dO
 have ahV :
   (n :ℝ)* |(b9:ℝ)*β| ≤
    (2*(cE:ℝ))*((bF:ℝ)/κ):=by
  rw[abs_mul]
  calc
   (n : ℝ)*(|(b9:ℝ)| * |β|)=
    |(b9:ℝ)| *((n:ℝ)* |β|):=by ring
   _ ≤(2*(cE:ℝ))*((bF:ℝ)/κ):=by
    exact mul_le_mul lZ adb (by positivity) (by positivity)
 have AN :
   1 + 2*ZW*(n:ℝ)* |(b9:ℝ)*β| ≤
    (bF:ℝ)*
     (1+4*ZW*(cE:ℝ)/κ):=by
  have hpi:=Wn
  calc
   1 + 2 *ZW*(n:ℝ)* |(b9:ℝ)*β| ≤
     1 +2*ZW*
      ((2*(cE:ℝ))*((bF:ℝ)/κ)):=by
    nlinarith
   _ ≤ (bF:ℝ)+
     2 *ZW*
      ((2*(cE:ℝ))*((bF:ℝ)/κ)):=by
    linarith
   _=_:=by ring
 unfold e6
  lX
 calc
  2 * (C *n*ZV (-c*ZE n^((1:ℝ)/10))*
   (1+2*ZW*n* |(b9:ℝ)*β|))≤
   2 * (C*n*ZV (-c*ZE n^((1:ℝ)/10))*
     ((bF:ℝ)*
       (1+4*ZW*(cE:ℝ)/κ))):=by
     gcongr
  _=_:=by ring
lemma ML
  (c C κ:ℝ) (hc:0<c) (hC:0≤C) (tD:0<κ)
  (n cE bF bD
    dW d9 dY a d:ℕ)
  (eO eD g5 gI i9 g9:ℕ)
  (aP:ℤ) (β:ℝ)
  (ade:0<cE)
  (dO:1≤bF)
  (f9:0<bD)
  (ha:a≤ cE)
  (hd:d≤ cE)
  (rJ:eD ≤n)
  (tA:gI≤n)
  (rO:g9≤n)
  (adb:(n:ℝ)* |β| ≤(bF:ℝ)/κ):
  i8
    c C n bD dW d9 dY a d
    eO eD g5 gI i9 g9
    aP β≤
    kM C κ cE*
     (n:ℝ)^3*(bF:ℝ)^3*
     ZV (-c*ZE (n:ℝ)^((1:ℝ)/10)):=by
 let A:=lX C κ cE
 let decay:=ZV (-c*ZE (n:ℝ)^((1:ℝ)/10))
 let E:=A*(n:ℝ)*(bF:ℝ)*decay
 have hA:0≤A:=by
  dsimp[A,lX]
  positivity
 have aoJ:0≤decay:=(Xf _).le
 have ant:decay≤1:=by
  apply Real.exp_le_one_iff.mpr
  have JX:0≤ZE (n:ℝ):=Zz n
  have Ry:0≤ZE (n:ℝ)^((1:ℝ)/10):=by
   positivity
  nlinarith
 have hE:0≤E:=by
  dsimp[E]
  positivity
 have hW:(1:ℝ)≤(cE:ℝ):=by
  exact_mod_cast ade
 have ahw: |((1:ℤ):ℝ)| ≤
   2*(cE:ℝ):=by
  norm_num
  linarith
 have air : |((a:ℤ):ℝ)| ≤
   2*(cE:ℝ):=by
  norm_num
  have ha':(a:ℝ)≤ cE:=by exact_mod_cast ha
  nlinarith
 have ahx: |((-2*(d:ℤ):ℤ):ℝ)| ≤
   2*(cE:ℝ):=by
  push_cast
  have hd':(d:ℝ)≤ cE:=by exact_mod_cast hd
  rw [abs_of_nonpos (by
   nlinarith[Yc (α:=ℝ) d])]
  nlinarith
 have nS:=tW
  c C κ hC tD n cE bF 1 β
   dO ahw adb
 have i7:=tW
  c C κ hC tD n cE bF (a:ℤ) β
   dO air adb
 have jS:=tW
  c C κ hC tD n cE bF (-2*(d:ℤ)) β
   dO ahx adb
 have ae4:=N6
  c C hC n bD dW d9 dY a d
   f9 eO eD g5 gI
   i9 g9 rJ tA rO
   aP β E hE nS i7 jS
 have ao1:E≤A*(n:ℝ)*(bF:ℝ):=by
  dsimp[E]
  calc
   A *(n:ℝ)*(bF:ℝ)*decay≤
    A*(n:ℝ)*(bF:ℝ)*1:=by gcongr
   _=_:=by ring
 have DS:(1:ℝ)≤(bF:ℝ):=by
  exact_mod_cast dO
 have aoi:(n:ℝ)≤(n:ℝ)*bF:=by
  nlinarith[Yc (α:=ℝ) n]
 have v7:
   (n:ℝ)+E≤(1+A)*(n:ℝ)*bF:=by
  nlinarith
 calc
  _≤3*E*((n:ℝ)+E)^2:=ae4
  _ ≤3*E*((1+A)*(n:ℝ)*bF)^2:=by
   gcongr
  _ = kM C κ cE*
   (n :ℝ)^3*(bF:ℝ)^3*decay:=by
    dsimp[E,A,kM]
    ring
lemma Ls
  (lower :ℕ→ℕ) (κ:ℝ) (tD:0<κ)
  (j5:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ))
  (cE:ℕ):
  ∀ᶠ n : ℕ in atTop,
   ∀ bY ∈ aZ cE
     (aE n),
    ∀ α ∈ dN cE
      (b7 lower n)
      bY.1 bY.2.1 bY.2.2,
     (n : ℝ)*
      |α - b6 cE
       bY.1 bY.2.1 bY.2.2| ≤
      (aE n:ℝ)/κ:=by
 filter_upwards
  [IU
   lower κ tD j5] with n hn
 intro bY iW α oK
 have gX:=(dK
  cE (aE n) bY iW).1
 have pC :
   |α - b6 cE
       bY.1 bY.2.1 bY.2.2| ≤
        1 /((bY.1:ℝ)*
         (b7 lower n+1:ℕ)):=by
  simpa[dN,Z8] using oK
 have kB:=hn bY.1 gX
  (α - b6 cE
    bY.1 bY.2.1 bY.2.2) pC
 have hq:(1:ℝ)≤(bY.1:ℝ):=by
  exact_mod_cast gX
 have aoj:κ≤κ*(bY.1:ℝ):=by nlinarith
 exact kB.trans
  (Ww (by positivity) tD aoj)
lemma Gv
  (S:Finset ℕ) (aV:∀ p∈S,p.Prime)
  (lower :ℕ→ℕ) (κ:ℝ) (tD:0<κ)
  (j5:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ))
  (c C:ℝ) (hc:0<c) (hC:0≤C):
  ∀ᶠ n : ℕ in atTop,
   ∀ a ∈ (∏ p ∈ S, p).divisors,
    ∀ d ∈ (∏ p ∈ S, p).divisors,
     ∀ bY ∈ aZ (∏ p ∈S,p)
       (aE n),
      ∀ dW d9 dY
       eO eD g5 gI
       i9 g9:ℕ,
       eD ≤n→ gI≤n→ g9≤n→
       ∀ aP : ℤ,
              ∀ α ∈ dN (∏ p∈S,p)
                 (b7 lower n)
                 bY.1 bY.2.1 bY.2.2,
                i8
                 c C n (aF S bY.1)
                 dW d9 dY a d
                 eO eD g5 gI
                 i9 g9 aP
                 (α - b6 (∏ p∈S,p)
                   bY.1 bY.2.1 bY.2.2)≤
                 kM C κ (∏ p∈S,p)*
                   (n:ℝ)^3*
                   (aE n:ℝ)^3*
                   ZV (-c*ZE (n:ℝ)^
                    ((1:ℝ)/10)):=by
 have hW:0< ∏ p∈S,p:=
  ZL fun p hp=> (aV p hp).pos
 filter_upwards
  [Ls
   lower κ tD j5 (∏ p∈S,p),
   iE.eventually
    (eventually_ge_atTop (1:ℕ))] with n hn hP
 intro a ha d hd bY iW dW d9 dY
  eO eD g5 gI i9 g9
  nS i7 jS aP α oK
 have am8:=(Zi.mp ha).1
 have am9:=(Zi.mp hd).1
 have haW:a≤∏ p∈S,p:=YS hW am8
 have hdW:d≤∏ p∈S,p:=YS hW am9
 have ahy:=(dK
  (∏ p∈S,p) (aE n) bY iW).1
 have hL:=lN
  S bY.1 ahy aV
 exact ML
  c C κ hc hC tD n (∏ p∈S,p)
   (aE n)
   (aF S bY.1)
   dW d9 dY a d
   eO eD g5 gI
   i9 g9 aP
   (α - b6 (∏ p∈S,p)
       bY.1 bY.2.1 bY.2.2)
   hW hP hL haW hdW nS i7 jS
   (hn bY iW α oK)
lemma A7
  (S:Finset ℕ) (κ:ℝ) (aoh:0<κ)
  (c C:ℝ) (hc:0<c) (_hC:0≤C):
  Tendsto
   (fun n : ℕ=>
    ((((∏ p∈S,p).divisors).card:ℝ)^2)*
      ((cZ (∏ p∈S,p)
         (aZ (∏ p∈S,p)
           (aE n))).card:ℝ)*
      (((∏ p∈S,p)*aE n:ℕ):ℝ)^3*
      ((2/κ)*
         kM C κ (∏ p∈S,p)*
         (aE n:ℝ)^4*
         ZV (-c*ZE (n:ℝ)^((1:ℝ)/10))))
   atTop (nhds 0):=by
 have oq:=
  (wO
    S c hc 4).const_mul
     ((2/κ)*kM C κ (∏ p∈S,p))
 convert oq using 1
 · ext n
   ring
 · norm_num
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
abbrev jg (W P:ℕ):=
 {center :ℝ//center∈cZ W
   (aZ W P)}
def bZ
  (W P Q:ℕ) (center :jg W P):
  f5:=
 Classical.choose
  (zY
    W Q (aZ W P) center.val center.property
    (fun bY iW=>
      (dK
        W P bY iW).1))
lemma f7
  (W P Q:ℕ) (center :jg W P):
  bZ W P Q center∈
    aZ W P∧
   b6 W
    (bZ W P Q center).1
    (bZ W P Q center).2.1
    (bZ W P Q center).2.2=
      center.val∧
   cI W Q
     (aZ W P) center.val=
    dN W Q
     (bZ W P Q center).1
     (bZ W P Q center).2.1
     (bZ W P Q center).2.2:=by
 exact Classical.choose_spec
  (zY
    W Q (aZ W P) center.val center.property
    (fun bY iW=>
      (dK
        W P bY iW).1))
def tZ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J aR P Q:ℕ) (τ ell:ℝ):ℝ:=
 ∑ a ∈ (∏ p ∈ S,p).divisors,
  ∑ d ∈ (∏ p ∈S,p).divisors,
   ∑ center ∈
    (cZ (∏ p∈S,p)
      (aZ (∏ p∈S,p) P)).attach,
    (∫ α in ZR (0:ℝ) 1∩
       cI (∏ p∈S,p) Q
        (aZ (∏ p∈S,p) P) center.val,
      dV
       S b n J aR a d τ ell α).re
lemma Ie
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J aR P Q:ℕ) (τ ell:ℝ):
  tZ
   S b n J aR P Q τ ell=
   gP
    S b n J aR P Q τ ell:=by
 unfold tZ
  gP
 apply ZG rfl
 intro a ha
 apply ZG rfl
 intro d hd
 exact Tk
   (cZ (∏ p∈S,p)
     (aZ (∏ p∈S,p) P))
   (fun center :ℝ=>
     (∫ α in ZR (0:ℝ) 1∩
         cI (∏ p∈S,p) Q
          (aZ (∏ p∈S,p) P) center,
       dV S b n J aR a d τ ell α).re)
def k5
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J aR P Q:ℕ) (τ ell:ℝ):ℝ:=
 ∑ a ∈ (∏ p ∈ S,p).divisors,
  ∑ d ∈ (∏ p ∈S,p).divisors,
   ∑ center ∈
    (cZ (∏ p∈S,p)
      (aZ (∏ p∈S,p) P)).attach,
    (∫ α in ZR (0:ℝ) 1∩
       cI (∏ p∈S,p) Q
        (aZ (∏ p∈S,p) P) center.val,
      cV
       S b n aR a d τ ell
       (bZ
         (∏ p∈S,p) P Q center) α+
      eW
       S b n J aR a d τ ell
       (bZ
         (∏ p∈S,p) P Q center) α).re
def jd
  (S:Finset ℕ) (b:ℕ→ℕ) (c C:ℝ)
  (n aR P Q:ℕ) (τ ell:ℝ):ℝ:=
 ∑ a ∈ (∏ p ∈ S,p).divisors,
  ∑ d ∈ (∏ p ∈S,p).divisors,
   ∑ center ∈
    (cZ (∏ p∈S,p)
      (aZ (∏ p∈S,p) P)).attach,
    ∫ α in ZR (0:ℝ) 1∩
       cI (∏ p∈S,p) Q
        (aZ (∏ p∈S,p) P) center.val,
      jo
       S b c C n aR a d τ ell
       (bZ
         (∏ p∈S,p) P Q center) α
def qw
  (S:Finset ℕ) (κ c C:ℝ) (n:ℕ):ℝ:=
 (2 /κ)*kM C κ (∏ p∈S,p)*
   (aE n:ℝ)^4*
   ZV (-c*ZE (n:ℝ)^((1:ℝ)/10))
def nC
  (κ:ℝ) (n:ℕ):ℝ:=
 ((2/κ)*(aE n:ℝ))*
   (d5 n/(n:ℝ)^2)
def mD
  (S:Finset ℕ) (κ c C:ℝ) (n:ℕ):ℝ:=
 ((((∏ p∈S,p).divisors).card:ℝ)^2)*
   ((cZ (∏ p∈S,p)
     (aZ (∏ p∈S,p)
       (aE n))).card:ℝ)*
   (((∏ p∈S,p)*aE n:ℕ):ℝ)^3*
   (qw S κ c C n+
     nC κ n)
lemma DZ
  (S:Finset ℕ) (κ c C:ℝ)
  (tD:0<κ) (hc:0<c) (hC:0≤C):
  Tendsto
   (fun n:ℕ=>mD
    S κ c C n)
   atTop (nhds 0):=by
 have hsw:=A7
  S κ tD c C hc hC
 have iJ:=
  wY
   S κ tD
 convert hsw.add iJ using 1
 · ext n
   unfold mD
    qw nC
   ring
 · norm_num
lemma JL
  (S:Finset ℕ) (b:ℕ→ℕ)
  (c C:ℝ) (hC:0≤C)
  (n aR P Q:ℕ) (τ ell:ℝ):
  0 ≤jd
   S b c C n aR P Q τ ell:=by
 unfold jd
 apply XU
 intro a ha
 apply XU
 intro d hd
 apply XU
 intro center dM
 apply integral_nonneg
 intro α
 unfold jo
 apply XU
 intro bR k8
 unfold i8
  e6
  f6
 positivity
lemma MY (hOMAStop1:_root_.v8)
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aV:∀ p∈S,p.Prime):
  ∃ c C : ℝ, 0 < c ∧0<C∧
   ∀ᶠ n : ℕ in atTop,
    ∀ (J aR a d Q:ℕ) (τ ell:ℝ),
     0<a→0<d→
     aR∈fD S b J→
     dS τ n≤ c9 τ ell n→
     c9 τ ell n≤n→
     n/(2*a)+1≤n→
     n/(4*d)+1≤n→
     ∀ center : jg
          (∏ p∈S,p) (aE n),
         ‖(∫ α in ZR (0:ℝ) 1∩
              cI (∏ p∈S,p) Q
               (aZ (∏ p∈S,p)
                 (aE n)) center.val,
              dV
               S b n J aR a d τ ell α) -
           (∫ α in ZR (0:ℝ) 1∩
              cI (∏ p∈S,p) Q
               (aZ (∏ p∈S,p)
                 (aE n)) center.val,
              cV
               S b n aR a d τ ell
               (bZ
                 (∏ p∈S,p) (aE n) Q center) α+
              eW
               S b n J aR a d τ ell
               (bZ
                 (∏ p∈S,p) (aE n) Q center) α)‖ ≤
           ∫ α in ZR (0:ℝ) 1∩
              cI (∏ p∈S,p) Q
               (aZ (∏ p∈S,p)
                 (aE n)) center.val,
              jo
               S b c C n aR a d τ ell
               (bZ
                 (∏ p∈S,p) (aE n) Q center) α:=by
 classical
 obtain ⟨c,C,hc,hC,Md⟩:=
  (Gq (hOMAStop1:=hOMAStop1)) S b aV
 refine ⟨c,C,hc,hC,?_⟩
 filter_upwards [Md] with n hn
 intro J aR a d Q τ ell ha hd e4
  j5 jR i7 jS center
 let W:ℕ:=∏ p∈S,p
 let P:ℕ:=aE n
 let bY:=bZ W P Q center
 let nL:=ZR (0:ℝ) 1∩
  cI W Q
   (aZ W P) center.val
 have iW:=
  (f7 W P Q center).1
 have Dr :=dK
  W P bY iW
 have Ku:MeasurableSet nL:=
  measurableSet_Ioc.inter
   (Fe W Q
       (aZ W P) center.val)
 have mL:IntegrableOn
   (dV S b n J aR a d τ ell)
   nL volume:=
  (vI
    S b n J aR a d τ ell).integrableOn_Ioc.mono_set
       Zu
 have Q6:=vk
  S b n aR a d τ ell bY
 have KT:= oC
  S b n J aR a d τ ell bY
 have yW :IntegrableOn
    (fun α=>cV
       S b n aR a d τ ell bY α+
       eW
        S b n J aR a d τ ell bY α)
    nL volume:=
  (Q6.add KT).integrableOn_Ioc.mono_set
    Zu
 have KB:IntegrableOn
   (jo
       S b c C n aR a d τ ell bY)
   nL volume:=
  (vX
    S b c C n aR a d τ ell bY).integrableOn_Ioc.mono_set
       Zu
 apply O4 nL Ku
   (dV S b n J aR a d τ ell)
   (fun α=>cV
     S b n aR a d τ ell bY α+
     eW
       S b n J aR a d τ ell bY α)
   (jo
     S b c C n aR a d τ ell bY)
   mL yW KB
 intro α _
 exact hn J aR a d τ ell bY Dr.1 Dr.2
  ha hd e4 j5 jR i7 jS α
lemma rG
  {ι:Type*} (F:Finset ι)
  (uj KD error :ι→ℝ)
  (KB:∀ i∈F, |uj i - KD i| ≤error i):
  |(∑ i∈F,uj i) - (∑ i∈F,KD i)| ≤
    ∑ i∈F,error i:=by
 calc
  |(∑ i ∈F,uj i) - (∑ i∈F,KD i)| =
   |∑ i∈F,(uj i - KD i)| :=by
    rw[Yl]
  _ ≤∑ i∈F, |uj i - KD i| :=
   YU _ _
  _≤∑ i∈F,error i:=ZP KB
lemma NW (hOMAStop1:_root_.v8)
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aV:∀ p∈S,p.Prime):
  ∃ c C : ℝ, 0<c∧0<C∧
   ∀ᶠ n : ℕ in atTop,
    ∀ (J aR Q:ℕ) (τ ell:ℝ),
     aR∈fD S b J→
     dS τ n≤ c9 τ ell n→
     c9 τ ell n≤n→
     (∀ a∈(∏ p∈S,p).divisors,
       n/(2*a)+1≤n)→
     (∀ d∈(∏ p∈S,p).divisors,
       n/(4*d)+1≤n)→
     |gP
        S b n J aR (aE n) Q τ ell -
       k5
        S b n J aR (aE n) Q τ ell| ≤
       jd
        S b c C n aR (aE n) Q τ ell:=by
 classical
 obtain ⟨c,C,hc,hC,ajq⟩:=
  (MY (hOMAStop1:=hOMAStop1)) S b aV
 refine ⟨c,C,hc,hC,?_⟩
 have hW:0< ∏ p∈S,p:=
  ZL fun p hp=> (aV p hp).pos
 filter_upwards [ajq] with n hn
 intro J aR Q τ ell e4 j5 jR i7 jS
 rw[← Ie]
 unfold tZ
  k5
  jd
 apply rG
 intro a ha
 apply rG
 intro d hd
 apply rG
 intro center dM
 have R6:0<a:=
  Za (Zi.mp ha).1 hW
 have R7:0<d:=
  Za (Zi.mp hd).1 hW
 have oX:=hn J aR a d Q τ ell R6 R7
  e4 j5 jR (i7 a ha) (jS d hd) center
 calc
  |(∫ α in ZR (0:ℝ) 1∩
       cI (∏ p∈S,p) Q
        (aZ (∏ p∈S,p)
          (aE n)) center.val,
       dV S b n J aR a d τ ell α).re -
    (∫ α in ZR (0:ℝ) 1∩
       cI (∏ p∈S,p) Q
        (aZ (∏ p∈S,p)
          (aE n)) center.val,
       cV
        S b n aR a d τ ell
        (bZ
          (∏ p∈S,p) (aE n) Q center) α+
       eW
        S b n J aR a d τ ell
        (bZ
          (∏ p∈S,p) (aE n) Q center) α).re| =
    |((∫ α in ZR (0:ℝ) 1∩
        cI (∏ p∈S,p) Q
         (aZ (∏ p∈S,p)
            (aE n)) center.val,
        dV S b n J aR a d τ ell α) -
       (∫ α in ZR (0:ℝ) 1∩
         cI (∏ p∈S,p) Q
          (aZ (∏ p∈S,p)
            (aE n)) center.val,
         cV
          S b n aR a d τ ell
          (bZ
            (∏ p∈S,p) (aE n) Q center) α+
         eW
          S b n J aR a d τ ell
          (bZ
            (∏ p∈S,p) (aE n) Q center) α)).re| :=by
       rw[Vr]
  _ ≤ ‖(∫ α in ZR (0:ℝ) 1∩
        cI (∏ p∈S,p) Q
         (aZ (∏ p∈S,p)
            (aE n)) center.val,
        dV S b n J aR a d τ ell α) -
       (∫ α in ZR (0:ℝ) 1∩
         cI (∏ p∈S,p) Q
          (aZ (∏ p∈S,p)
            (aE n)) center.val,
         cV
          S b n aR a d τ ell
          (bZ
            (∏ p∈S,p) (aE n) Q center) α+
         eW
          S b n J aR a d τ ell
          (bZ
            (∏ p∈S,p) (aE n) Q center) α)‖ :=
   Xk _
  _≤_:= oX
lemma ow
  (S:Finset ℕ) (τ ell:ℝ) (n:ℕ)
  (aV:∀ p∈S,p.Prime)
  (hn:0<n)
  (lC:0≤τ) (j6:0≤ell)
  (jL:τ+ell<1):
  dS τ n≤ c9 τ ell n∧
   c9 τ ell n≤n∧
   (∀ a∈(∏ p∈S,p).divisors,
     n/(2*a)+1≤n)∧
   (∀ d∈(∏ p∈S,p).divisors,
     n/(4*d)+1≤n):=by
 have hW:0< ∏ p∈S,p:=
  ZL fun p hp=> (aV p hp).pos
 have aoK:(0:ℝ)<n:=by exact_mod_cast hn
 constructor
 · unfold dS c9
   apply X6
   apply W2
   nlinarith
 constructor
 · unfold c9
   have sK:0≤(τ+ell)*(n:ℝ):=by positivity
   have adV:(τ+ell)*(n:ℝ)<n:=by nlinarith
   have Nz:ZU ((τ+ell)*(n:ℝ))<n:=
    (U8 sK).mpr adV
   omega
 constructor
 · intro a ha
   have R6:=Za
    (Zi.mp ha).1 hW
   have bU:1<2*a:=by omega
   have GZ:=Se hn bU
   omega
 · intro d hd
   have R7:=Za
    (Zi.mp hd).1 hW
   have bU:1<4*d:=by omega
   have GZ:=Se hn bU
   omega
lemma Jm (hOMAStop1:_root_.v8)
  (S:Finset ℕ) (b:ℕ→ℕ)
  (τ ell:ℝ)
  (aV:∀ p∈S,p.Prime)
  (lC:0<τ) (j6:0<ell)
  (jL:τ+ell< (1:ℝ)/10):
  ∃ c C : ℝ, 0 <c∧0<C∧
   ∀ᶠ n : ℕ in atTop,
    ∀ (J aR :ℕ),aR∈fD S b J→
     |gP
       S b n J aR (aE n)
       (b7
              (fun m=>ZU (τ*(m:ℝ))) n) τ ell -
      k5
       S b n J aR (aE n)
       (b7
              (fun m=>ZU (τ*(m:ℝ))) n) τ ell| ≤
      jd
       S b c C n aR (aE n)
       (b7
              (fun m=>ZU (τ*(m:ℝ))) n) τ ell:=by
 obtain ⟨c,C,hc,hC,akJ⟩:=
  (NW (hOMAStop1:=hOMAStop1)) S b aV
 refine ⟨c,C,hc,hC,?_⟩
 filter_upwards [akJ,eventually_gt_atTop (0:ℕ)] with n hn gX
 intro J aR e4
 obtain ⟨j5,jR,i7,jS⟩:=
  ow
   S τ ell n aV gX lC.le j6.le
   (by nlinarith)
 exact hn J aR
  (b7
    (fun m=>ZU (τ*(m:ℝ))) n)
  τ ell e4 j5 jR i7 jS
lemma zR
  (S:Finset ℕ) (b:ℕ→ℕ)
  (lower :ℕ→ℕ) (κ c C:ℝ)
  (aV:∀ p∈S,p.Prime)
  (tD:0<κ)
  (j5:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ))
  (hc:0<c) (hC:0≤C):
  ∀ᶠ n : ℕ in atTop,
   ∀ a ∈ (∏ p ∈ S,p).divisors,
    ∀ d ∈ (∏ p ∈ S,p).divisors,
     ∀ (aR : ℕ) (τ ell:ℝ),
      c9 τ ell n≤n→
      n/(2*a)+1≤n→
      n/(4*d)+1≤n→
      ∀ center :jg
              (∏ p∈S,p) (aE n),
           (∫ α in ZR (0:ℝ) 1∩
              cI (∏ p∈S,p)
                (b7 lower n)
                (aZ (∏ p∈S,p)
                  (aE n)) center.val,
              jo
                S b c C n aR a d τ ell
                (bZ
                  (∏ p∈S,p) (aE n)
                  (b7 lower n) center) α)/
                  (n:ℝ)^2≤
              (((∏ p∈S,p)*aE n:ℕ):ℝ)^3*
                (qw S κ c C n+
                  nC κ n):=by
 classical
 filter_upwards
  [Gv
   S aV lower κ tD j5 c C hc hC,
   oW
    lower κ tD j5 (∏ p∈S,p),
   eventually_gt_atTop (0:ℕ)]
   with n hsw aaQ hn
 intro a ha d hd aR τ ell jR i7 jS center
 let W:ℕ:=∏ p∈S,p
 let P:ℕ:=aE n
 let Q:ℕ:=b7 lower n
 let bY:=bZ W P Q center
 let aau:= cO
  S b aR a d bY.1
 let B:=kM C κ W
 let decay:=ZV (-c*ZE (n:ℝ)^((1:ℝ)/10))
 let M:ℝ:=(((W*P:ℕ):ℝ))^3
 let bound:ℝ:=
  M *(B*(n:ℝ)^3*(P:ℝ)^3*decay+
   f6 n)
 have adf:= f7
  W P Q center
 have iW:=adf.1
 have Dr :=dK
  W P bY iW
 have vE:=Ka
  S b aR a d bY.1 P Dr.1 Dr.2 aV
 have Rr :(aau.card:ℝ)≤M:=by
  dsimp[aau,M,W]
  exact_mod_cast vE
 have hB:0≤B:=by
  dsimp[B,kM,
   lX]
  positivity
 have iJ:0≤f6 n:=by
  rw[vh]
  unfold d5
  positivity
 have E3:
   0 ≤B*(n:ℝ)^3*(P:ℝ)^3*decay+
       f6 n:=by
  dsimp[decay]
  positivity
 rw[adf.2.2]
 let nL:=ZR (0:ℝ) 1∩
  dN W Q bY.1 bY.2.1 bY.2.2
 let error :ℝ→ℝ:=jo
  S b c C n aR a d τ ell bY
 have Md : ∀ α∈nL,error α≤bound:=by
  intro α oK
  dsimp[error]
  unfold jo
  change
   (∑ bR ∈aau,
     (i8
        c C n (aF S bY.1)
        bR.1 bR.2.1 bR.2.2 a d
        (dS τ n)
        (c9 τ ell n)
        1 (n/(2*a)+1)
        1 (n/(4*d)+1)
        (gC S bY)
        (α - b6 W
          bY.1 bY.2.1 bY.2.2)+
        f6 n))≤bound
  calc
   _ ≤ ∑ akG∈aau,
        (B *(n:ℝ)^3*(P:ℝ)^3*decay+
          f6 n):=by
    apply ZP
    intro bR k8
    exact add_le_add (hsw a ha d hd bY iW
        bR.1 bR.2.1 bR.2.2
        (dS τ n)
        (c9 τ ell n)
        1 (n/(2*a)+1)
        1 (n/(4*d)+1)
        jR i7 jS
        (gC S bY)
        α oK.2) (le_refl _)
   _ = (aau.card:ℝ)*
        (B *(n:ℝ)^3*(P:ℝ)^3*decay+
          f6 n):=by
    simp[mul_add]
   _ ≤ M *
        (B *(n:ℝ)^3*(P:ℝ)^3*decay+
          f6 n):=
    mul_le_mul_of_nonneg_right Rr E3
   _=bound:=rfl
 have aaB:=vX
  S b c C n aR a d τ ell bY
 have aaC:MeasurableSet nL:=
  measurableSet_Ioc.inter Ym.measurableSet
 have adZ:volume nL< ⊤:=
  (measure_mono Zu).trans_lt measure_Ioc_lt_top
 have Ph:IntegrableOn error nL volume:=
  aaB.integrableOn_Ioc.mono_set Zu
 have P9 :(∫ α in nL,error α)≤
   (volume nL).toReal*bound:=by
  calc
   (∫ α in nL,error α)≤ ∫ _α in nL,bound:=by
       apply setIntegral_mono_on Ph
        (integrableOn_const adZ.ne) aaC
       exact Md
   _ =_:=by
       rw[setIntegral_const,smul_eq_mul]
       rfl
 have aoL:(1:ℝ)≤(bY.1:ℝ):=by
  exact_mod_cast Dr.1
 have bU:κ≤κ*(bY.1:ℝ):=by nlinarith
 have agz:=aaQ bY.1 Dr.1
  bY.2.1 bY.2.2
 rw[Set.inter_comm]at agz
 have KG:(volume nL).toReal*n≤
   2*(P:ℝ)/κ:=
  agz.trans
   (Ww (by positivity) tD bU)
 have Ru:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
 have ajr :
   0≤d5 n/(n:ℝ)^2:=by
  unfold d5
  positivity
 have L7:
   0 ≤B*(P:ℝ)^3*decay+
       d5 n/(n:ℝ)^2:=by
  dsimp[decay]
  positivity
 change (∫ α in nL,error α)/(n:ℝ)^2≤_
 calc
   (∫ α in nL,error α)/(n:ℝ)^2≤
       ((volume nL).toReal*bound)/(n:ℝ)^2:=by
         gcongr
   _ = M * ((volume nL).toReal*n)*
        (B *(P:ℝ)^3*decay+
           d5 n/(n:ℝ)^2):=by
        dsimp[bound]
        rw[vh]
        field_simp
   _ ≤ M * (2*(P:ℝ)/κ)*
        (B *(P:ℝ)^3*decay+
           d5 n/(n:ℝ)^2):=by
        gcongr
   _ = M *
        (qw S κ c C n+
           nC κ n):=by
        dsimp[M,W,P,B,decay]
        unfold qw
           nC
        ring
lemma t5
  (S:Finset ℕ) (b:ℕ→ℕ)
  (lower :ℕ→ℕ) (κ c C:ℝ)
  (aV:∀ p∈S,p.Prime)
  (tD:0<κ)
  (j5:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ))
  (hc:0<c) (hC:0≤C)
  (τ ell:ℝ)
  (lC:0≤τ) (j6:0≤ell)
  (jL:τ+ell<1):
  ∀ᶠ n : ℕ in atTop,∀ aR:ℕ,
   jd
     S b c C n aR (aE n)
     (b7 lower n) τ ell/
    (n :ℝ)^2≤
     mD S κ c C n:=by
 classical
 filter_upwards
  [zR
   S b lower κ c C aV tD j5 hc hC,
   eventually_gt_atTop (0:ℕ)] with n iW hn
 intro aR
 obtain ⟨_,jR,i7,jS⟩:=
  ow
   S τ ell n aV hn lC j6 jL
 let W:ℕ:=∏ p∈S,p
 let P:ℕ:=aE n
 let lO:= cZ W
  (aZ W P)
 let bound:ℝ:=(((W*P:ℕ):ℝ))^3*
  (qw S κ c C n+
    nC κ n)
 have aaM :
   jd
        S b c C n aR P
        (b7 lower n) τ ell/
       (n:ℝ)^2≤
       ∑ a ∈W.divisors,
        ∑ d∈W.divisors,
           ∑ Qd∈lO.attach,bound:=by
  unfold jd
  simp_rw[Yt]
  apply ZP
  intro a ha
  apply ZP
  intro d hd
  apply ZP
  intro center dM
  exact iW a ha d hd aR τ ell jR
   (i7 a ha) (jS d hd) center
 calc
  jd
        S b c C n aR P
        (b7 lower n) τ ell/
       (n:ℝ)^2≤
       ∑ a ∈W.divisors,
        ∑ d∈W.divisors,
           ∑ Qd∈lO.attach,bound:=aaM
  _ =mD S κ c C n:=by
   unfold mD
   dsimp[W,P,lO,bound]
   simp
   ring
lemma yF
  (S:Finset ℕ) (b:ℕ→ℕ)
  (lower :ℕ→ℕ) (κ c C:ℝ)
  (aV:∀ p∈S,p.Prime)
  (tD:0<κ)
  (j5:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ))
  (hc:0<c) (hC:0≤C)
  (aR:ℕ) (τ ell:ℝ)
  (lC:0≤τ) (j6:0≤ell)
  (jL:τ+ell<1):
  Tendsto
   (fun n :ℕ=>
    jd
     S b c C n aR (aE n)
     (b7 lower n) τ ell/
         (n:ℝ)^2)
   atTop (nhds 0):=by
 apply Zq
 · exact Eventually.of_forall fun n=>
    div_nonneg
     (JL
       S b c C hC n aR (aE n)
       (b7 lower n) τ ell)
     (Yb _)
 · filter_upwards
    [t5
     S b lower κ c C aV tD j5 hc hC
     τ ell lC j6 jL] with n hn
   exact hn aR
 · exact DZ
    S κ c C tD hc hC
lemma zS
  (S:Finset ℕ) (b:ℕ→ℕ)
  (c C:ℝ) (aR:ℕ) (τ ell:ℝ)
  (aV:∀ p∈S,p.Prime)
  (hc:0<c) (hC:0≤C)
  (lC:0<τ) (j6:0<ell)
  (jL:τ+ell< (1:ℝ)/10):
  Tendsto
   (fun n : ℕ=>
    jd
     S b c C n aR (aE n)
     (b7
         (fun m=>ZU (τ*(m:ℝ))) n) τ ell/
           (n:ℝ)^2)
   atTop (nhds 0):=by
 exact yF
  S b (fun m=>ZU (τ*(m:ℝ))) (τ/2) c C
  aV (by positivity)
  (lD τ lC)
  hc hC aR τ ell lC.le j6.le (by nlinarith)
lemma zv (hOMAStop1:_root_.v8)
  (S:Finset ℕ) (b:ℕ→ℕ)
  (J aR:ℕ) (τ ell:ℝ)
  (aV:∀ p∈S,p.Prime)
  (e4:aR∈fD S b J)
  (lC:0<τ) (j6:0<ell)
  (jL:τ+ell< (1:ℝ)/10):
  Tendsto
   (fun n : ℕ=>
    |gP
         S b n J aR (aE n)
         (b7
           (fun m=>ZU (τ*(m:ℝ))) n) τ ell -
     k5
         S b n J aR (aE n)
         (b7
           (fun m=>ZU (τ*(m:ℝ))) n) τ ell| /
           (n:ℝ)^2)
   atTop (nhds 0):=by
 obtain ⟨c,C,hc,hC,KB⟩:=
  (Jm (hOMAStop1:=hOMAStop1))
    S b τ ell aV lC j6 jL
 apply Zq
 · exact Eventually.of_forall fun n=>
    div_nonneg (abs_nonneg _) (Yb _)
 · filter_upwards [KB] with n hn
   exact div_le_div_of_nonneg_right
    (hn J aR e4) (Yb _)
 · exact zS
    S b c C aR τ ell aV hc hC.le lC j6 jL
end Erdos689
end
section
open Finset
namespace Erdos689
lemma j4
  (aW bF:ℕ) (bY:f5)
  (iW:bY∈aZ aW bF):
  YK bY.2.1 bY.1=1:=by
 classical
 obtain ⟨u,hu,rfl⟩:=Ze.mp iW
 obtain ⟨LX,aeS⟩:=ZH.mp hu
 obtain ⟨k9,pU⟩:=ZH.mp LX
 have Lk:=(ZB.mp k9).2
 simpa[WQ,mul_comm] using Lk
lemma r5
  (aD:ℕ) (aP:ℤ)
  (bU:0<aD)
  (f4:YK aP aD =1):
  ∃ Ih :ℕ,∃ lift:ℤ,
   Ih <aD ∧ZD Ih aD ∧
    aP=(Ih:ℤ)+lift *(aD:ℤ):=by
 have agA:(0:ℤ)<aD:=by exact_mod_cast bU
 have sK:0≤aP % (aD:ℤ):=
  V8 aP agA.ne'
 have adg:aP % (aD:ℤ)<aD:=
  VS aP agA
 let Ih:=(aP % (aD:ℤ)).toNat
 have o7:(Ih:ℤ)=aP % (aD:ℤ):=by
  exact VA sK
 have Lk:Ih<aD:=by
  have ais:(Ih:ℤ)<aD:=by
   rwa[o7]
  exact_mod_cast ais
 have cP:ZD Ih aD:=by
  change ZQ Ih aD =1
  have aeV:YK (aP % (aD:ℤ))
    (aD:ℤ)=1:=by
   rw[Int.gcd_emod]
   exact f4
  rw[← o7,WZ]at aeV
  exact aeV
 refine ⟨Ih,aP/(aD:ℤ),
  Lk,cP,?_⟩
 rw[o7]
 have GZ:=Wm aP (aD:ℤ)
 calc
  aP = aP % (aD:ℤ)+
   (aD:ℤ)*(aP/(aD:ℤ)):=GZ.symm
  _=_:=by ring
lemma FQ
  (S:Finset ℕ) (aD:ℕ)
  (aV:∀ p∈S,p.Prime):
  ZD
    (aD /ZQ aD (∏ p∈S,p))
    (∏ p∈S,p)↔
   ∀ p∈S,¬ p^2∣aD:=by
 let W:=∏ p∈S,p
 let G:=ZQ aD W
 have pH:G∣aD:=Xz aD W
 have vG:G*(aD /G)=aD:=
  Zb pH
 have AG:Squarefree G:=
  XG
   (Vi aD W)
   (Sieve.qM S aV)
 constructor
 · intro cP p hp abf
   have iJ:=aV p hp
   have QZ:p∣W:=
    Z6 (fun s:ℕ=>s) hp
   have abH:¬ p∣aD /G:=by
    have MG:= cP.coprime_dvd_right QZ
    exact iJ.coprime_iff_not_dvd.mp MG.symm
   have aeC:ZD p (aD /G):=
    iJ.coprime_iff_not_dvd.mpr abH
   have aeD:ZD (p^2) (aD /G):=
    aeC.pow_left 2
   have akK:p^2∣G:=by
    apply aeD.dvd_of_dvd_mul_right
    simpa[vG] using abf
   apply (VK.mp AG) p iJ
   simpa[pow_two] using akK
 · intro hno
   by_contra hnot
   obtain ⟨p,hp,abg,QZ⟩:=
    VN.mp hnot
   change p∣aD /G at abg
   have oE:p∈S:=
    r7 hp aV QZ
   have ND:p∣aD:=
    dvd_trans abg (VQ pH)
   have hpG:p∣G:=TN ND QZ
   apply hno p oE
   have jY:=mul_dvd_mul hpG abg
   simpa[pow_two,vG] using jY
lemma yI
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d bF p:ℕ)
  (τ ell α:ℝ) (bY:f5)
  (aV:∀ s∈S,s.Prime)
  (iW:bY∈aZ
   (∏ s∈S,s) bF)
  (oE:p∈S)
  (qE:p^2∣bY.1):
  cV
   S b n aR a d τ ell bY α=0:=by
 have bU:=
  (dK
    (∏ s∈S,s) bF bY iW).1
 have cP:=j4
  (∏ s∈S,s) bF bY iW
 obtain ⟨Ih,lift,adg,Lk,A8⟩:=
  r5
   bY.1 bY.2.1 bU cP
 let L:=aF S bY.1
 have pH:bY.1∣L:=
  (d7 S bY.1).1
 have vG:bY.1*(L/bY.1)=L:=
  Zb pH
 have ahz:
   (bY.1:ℤ)*((L/bY.1:ℕ):ℤ)=(L:ℤ):=by
  exact_mod_cast vG
 have lZ :
   gC S bY=
    gQ
     S bY.1 Ih bY.2.2 lift:=by
  unfold gC
   gQ
  rw[A8, ← ahz]
  ring
 unfold cV
 rw[lZ]
 exact zo
  S b n bY.1 p Ih aR a d bY.2.2 lift
   τ ell
   (α - b6 (∏ s∈S,s)
     bY.1 bY.2.1 bY.2.2)
   aV bU oE qE Lk
def jt
  (aW aD aP eJ:ℕ):ℕ:=
 (aP*aW+eJ*aD) %
   (aD *aW)
lemma Kk
  (aW aD aP oP eJ pG:ℕ)
  (cP:ZD aD aW)
  (f4:aP<aD)
  (Ly:oP<aD)
  (Kz:eJ<aW)
  (af_:pG<aW)
  (n3 :
    jt
      aW aD aP eJ=
     jt
      aW aD oP pG):
  aP= oP∧eJ=pG:=by
 have abO:aD ∣aD *aW:=
  dvd_mul_right aD aW
 have ad0:aW∣aD *aW:=by
  exact WD aW aD
 have aeE:
   (aP*aW) % aD =
     (oP*aW) % aD:=by
  have h:= congrArg (fun k:ℕ=>k % aD) n3
  simpa[jt,
   YI _ abO,
   XK,Yj] using h
 have aeF:
   (eJ*aD) % aW=
     (pG*aD) % aW:=by
  have h:= congrArg (fun k:ℕ=>k % aW) n3
  simpa[jt,
   YI _ ad0,
   XK,Yj] using h
 have afs:aP= oP:=by
  have afu:aP*aW ≡
   oP*aW [MOD aD]:=aeE
  exact (Wv
   cP.gcd_eq_one afu).eq_of_lt_of_lt
    f4 Ly
 have afv:eJ=pG:=by
  have afu:eJ*aD ≡
   pG*aD [MOD aW]:=aeF
  exact (Wv
   cP.symm.gcd_eq_one afu).eq_of_lt_of_lt
    Kz af_
 exact ⟨afs,afv⟩
lemma Lz
  (aW aD:ℕ) (aP eJ:ℤ)
  (aV:0<aW) (bU:0<aD)
  (f4:YK aP aD =1)
  (cP:ZD
   (aD /ZQ aD aW) aW):
  ∃ nZ Jp :ℤ,
   Int.gcd nZ
     (aD /ZQ aD aW)=1∧
    b6 aW aD aP eJ=
     b6 aW
      (aD /ZQ aD aW)
      nZ Jp:=by
 let G:=ZQ aD aW
 let r :=aD /G
 let s:=aW/G
 have adh:0<G:=U4 aW bU
 have am_:0< r :=
  Xl (YS bU
   (Xz aD aW)) adh
 have ana:0<s:=
  Xl (YS aV
   (Vi aD aW)) adh
 have adi:G*r=aD:=
  Zb (Xz aD aW)
 have O2:G*s=aW:=
  Zb (Vi aD aW)
 let x:=Tf r aW
 let y:=Tj r aW
 have MJ:(r :ℤ)*x+(aW:ℤ)*y=1:=by
  have B6:=SM r aW
  rw[cP.gcd_eq_one]at B6
  simpa[x,y] using B6.symm
 let nZ:ℤ:=aP*(s:ℤ)*y
 let Jp:ℤ:=eJ - aP*(s:ℤ)*x
 have LD:(aW:ℤ)=(G:ℤ)*(s:ℤ):=by
  exact_mod_cast O2.symm
 have Bw:aP=
   (G :ℤ)*nZ+
    (r :ℤ)*(aP*x):=by
  rw[LD]at MJ
  calc
   aP=aP*1:=by ring
   _ =aP*
    ((r :ℤ)*x+(G:ℤ)*(s:ℤ)*y):=by rw[MJ]
   _=_:=by dsimp[nZ]; ring
 have wC:YK aP (r :ℤ)=1:=by
  have M8:YK aP ((G*r :ℕ):ℤ)=1:=by
   rw[adi]
   exact f4
  exact Int.gcd_eq_one_of_gcd_mul_right_eq_one_right M8
 have aga:YK nZ (r :ℤ)=1:=by
  let K:=YK nZ (r :ℤ)
  have akL:(K:ℤ)∣nZ:=
   SN nZ (r :ℤ)
  have afw:(K:ℤ)∣(r :ℤ):=
   SH nZ (r :ℤ)
  have agb:(K:ℤ)∣aP:=by
   rw[Bw]
   exact dvd_add (dvd_mul_of_dvd_right akL (G:ℤ))
    (XV afw (aP*x))
  have anc:(K:ℤ)∣(1:ℤ):=by
   simpa[wC] using
    (Int.dvd_coe_gcd agb afw)
  have ajs:K∣1:=by
   exact_mod_cast anc
  exact Nat.dvd_one.mp ajs
 refine ⟨nZ,Jp,aga,?_⟩
 have ajt:(aD:ℝ)=(G:ℝ)*(r :ℝ):=by
  exact_mod_cast adi.symm
 have MO:(aW:ℝ)=(G:ℝ)*(s:ℝ):=by
  exact_mod_cast O2.symm
 have acj:
   (r :ℝ)*(x:ℝ)+(aW:ℝ)*(y:ℝ)=1:=by
  exact_mod_cast MJ
 rw[MO]at acj
 change b6 aW aD aP eJ=
  b6 aW r nZ Jp
 unfold b6
 dsimp[nZ,Jp]
 push_cast
 rw[ajt,MO]
 field_simp
 linear_combination -(aP:ℝ)*(s:ℝ)*acj
lemma tM
  (aW aD:ℕ) (aP eJ:ℤ)
  (aV:0<aW) (bU:0<aD)
  (f4:YK aP aD =1):
  ∃ lK : ℤ,∃ ko:ℕ,
   ko < aW∧
    YK lK aD =1∧
    b6 aW aD aP eJ=
     b6 aW aD
      lK (ko:ℤ):=by
 have LD:(0:ℤ)<aW:=by exact_mod_cast aV
 let ko:=(eJ % (aW:ℤ)).toNat
 let pZ:=eJ/(aW:ℤ)
 have sK:0≤eJ % (aW:ℤ):=
  V8 eJ LD.ne'
 have MQ:(ko:ℤ)=
   eJ % (aW:ℤ):=
  VA sK
 have KX:ko<aW:=by
  have oX:(ko:ℤ)<aW:=by
   rw[MQ]
   exact VS eJ LD
  exact_mod_cast oX
 have Jq:eJ=
   (ko:ℤ)+(aW:ℤ)*pZ:=by
  rw[MQ]
  exact (Wm eJ (aW:ℤ)).symm
 let lK:=aP - pZ*(aD:ℤ)
 have En:
   YK lK aD =1:=by
  change YK (aP - pZ*(aD:ℤ))
   (aD:ℤ)=1
  rw [show aP - pZ*(aD:ℤ)=
   aP+(aD:ℤ)*(-pZ) by ring,
   WQ]
  exact f4
 refine ⟨lK,ko,
  KX,En,?_⟩
 have Rb:(eJ:ℝ)=
   (ko:ℝ)+
    (aW:ℝ)*(pZ:ℝ):=by
  exact_mod_cast Jq
 unfold b6
 dsimp[lK]
 push_cast
 rw[Rb]
 field_simp
 ring
lemma t7
  (aW bF aD:ℕ)
  (aP:ℤ) (eJ:ℕ)
  (aV:0<aW) (bU:0<aD)
  (dO:aD ≤bF) (Kz:eJ<aW)
  (f4:YK aP aD =1)
  (tj:0≤b6
   aW aD aP (eJ:ℤ))
  (vP:b6
   aW aD aP (eJ:ℤ)≤1):
  (aD,aP,(eJ:ℤ))∈
    aZ aW bF:=by
 have MO:(0:ℝ)<aW:=by exact_mod_cast aV
 have Dp:(0:ℝ)<aD:=by
  exact_mod_cast bU
 have Rb:(eJ:ℝ)<aW:=by
  exact_mod_cast Kz
 have Qe:
   0≤(eJ:ℝ)/ aW:=
  div_nonneg (Yc eJ) MO.le
 have akM:(eJ:ℝ)/ aW<1:=
  (Ve MO).mpr Rb
 change 0≤(aP:ℝ)/ aD -
  (eJ:ℝ)/ aW at tj
 change (aP:ℝ)/ aD -
  (eJ:ℝ)/ aW≤1 at vP
 have adB:
  0≤(aP:ℝ)/ aD:=by linarith
 have agc:
  (aP:ℝ)/ aD <2:=by linarith
 have aoM:((aP:ℝ)/ aD)*
   (aD:ℝ)=aP:=
  div_mul_cancel₀ (aP:ℝ) Dp.ne'
 have R8:(0:ℝ)≤aP:=by
  nlinarith
 have abP:
   (aP:ℝ)<2*(aD:ℝ):=by
  nlinarith
 have agB:(0:ℤ)≤aP:=by
  exact_mod_cast R8
 have akN:aP<2*(aD:ℤ):=by
  exact_mod_cast abP
 have k9:(aD,aP)∈
   GoldbachChain.nP bF:=by
  unfold GoldbachChain.nP
  apply ZB.mpr
  refine ⟨ZH.mpr ⟨?_,?_⟩,f4⟩
  · exact ZK.mpr ⟨bU,dO⟩
  · apply ZK.mpr
    constructor
    · omega
    · omega
 unfold aZ
 apply Ze.mpr
 refine ⟨(((aD,aP),eJ),(0:ℤ)),?_,?_⟩
 · apply ZH.mpr
   refine ⟨ZH.mpr
    ⟨k9,ZI.mpr Kz⟩,?_⟩
   exact ZK.mpr ⟨by omega,by omega⟩
 · simp
lemma Ds
  (aW bF:ℕ) (bY:f5)
  (aV:0<aW)
  (iW:bY∈aZ aW bF)
  (cP:ZD
   (bY.1/ZQ bY.1 aW) aW)
  (tj:0≤b6
   aW bY.1 bY.2.1 bY.2.2)
  (vP:b6
   aW bY.1 bY.2.1 bY.2.2≤1):
  ∃ pQ ∈ aZ aW bF,
   pQ.1 = bY.1/ZQ bY.1 aW∧
    ZD pQ.1 aW∧
    b6 aW
      pQ.1 pQ.2.1 pQ.2.2=
     b6 aW
      bY.1 bY.2.1 bY.2.2:=by
 obtain ⟨bU,dO⟩:=
  dK
   aW bF bY iW
 have f4:=j4
  aW bF bY iW
 let zA:=bY.1/ZQ bY.1 aW
 have aag:0<zA:=by
  apply Xl
  · exact YS bU
     (Xz bY.1 aW)
  · exact U4 aW bU
 have ad1:zA≤bF:=
  le_trans (XT bY.1
   (ZQ bY.1 aW)) dO
 obtain ⟨aP,eJ,Ly,PV⟩:=
  Lz
   aW bY.1 bY.2.1 bY.2.2
   aV bU f4 cP
 obtain ⟨lK,ko,
   PZ,En,O9⟩:=
  tM
   aW zA aP eJ
   aV aag Ly
 have aah :
   b6 aW zA
    lK (ko:ℤ)=
    b6 aW
     bY.1 bY.2.1 bY.2.2:=by
  exact (PV.trans O9).symm
 refine ⟨(zA,lK,
  (ko:ℤ)),?_,rfl,cP,aah⟩
 apply t7
  aW bF zA lK
  ko aV aag ad1
  PZ En
 · rw[aah]
   exact tj
 · rw[aah]
   exact vP
end Erdos689
end
section
open Finset
namespace Erdos689
lemma C5
  (aW aD kS:ℕ)
  (aP eJ oP pG:ℤ)
  (aV:0<aW)
  (bU:0<aD)
  (Kw:0<kS)
  (f4:YK aP aD =1)
  (dM : b6 aW
   aD aP eJ=
    b6 aW
     kS oP pG):
  aD ∣aW*kS:=by
 have MO:(0:ℝ)<aW:=by exact_mod_cast aV
 have Dp:(0:ℝ)<aD:=by
  exact_mod_cast bU
 have aiM:(0:ℝ)<kS:=by
  exact_mod_cast Kw
 have aeG:
   (aP:ℝ)*aW*kS -
    (oP:ℝ)*aW*aD =
   ((eJ - pG:ℤ):ℝ)*
     aD *kS:=by
  unfold b6 at dM
  push_cast
  field_simp at dM
  linear_combination dM
 have B6:
   aP *(aW:ℤ)*(kS:ℤ) -
    oP*(aW:ℤ)*(aD:ℤ)=
   (eJ - pG)*
     (aD:ℤ)*(kS:ℤ):=by
  exact_mod_cast aeG
 have adk:
   (aD:ℤ)∣
    aP*(aW:ℤ)*(kS:ℤ):=by
  refine ⟨oP*(aW:ℤ)+
   (eJ - pG)*(kS:ℤ),?_⟩
  linear_combination B6
 have LZ:
   YK (aD:ℤ) aP=1:=by
  rw[Int.gcd_comm]
  exact f4
 have adl:
   (aD:ℤ)∣
    (aW:ℤ)*(kS:ℤ):=by
  apply Int.dvd_of_dvd_mul_left_of_gcd_one
   (a:=(aD:ℤ))
   (b:=(aW:ℤ)*(kS:ℤ))
   (c:=aP) ?_ LZ
  simpa[mul_comm,Sh,X7] using adk
 exact Xm.mp (by simpa using adl)
lemma nO
  (aW aD kS:ℕ)
  (aP eJ oP pG:ℤ)
  (aV:0<aW)
  (bU:0<aD)
  (Kw:0<kS)
  (f4:YK aP aD =1)
  (cP:ZD aD aW)
  (dM : b6 aW
   aD aP eJ=
    b6 aW
     kS oP pG):
  aD ∣kS:=by
 exact cP.dvd_of_dvd_mul_left
  (C5
    aW aD kS
    aP eJ oP pG
    aV bU Kw f4 dM)
lemma z7
  (aW aD kS:ℕ)
  (aP eJ oP pG:ℤ)
  (aV:0<aW)
  (bU:0<aD)
  (Kw:0<kS)
  (f4:YK aP aD =1)
  (Ly:YK oP kS=1)
  (cP:ZD aD aW)
  (abQ:ZD kS aW)
  (dM : b6 aW
   aD aP eJ=
    b6 aW
     kS oP pG):
  aD =kS:=by
 apply Nat.dvd_antisymm
 · exact nO
    aW aD kS
    aP eJ oP pG
    aV bU Kw f4 cP dM
 · exact nO
    aW kS aD
    oP pG aP eJ
    aV Kw bU Ly abQ
    dM.symm
lemma EO
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d bF:ℕ) (τ ell:ℝ)
  (bY:f5)
  (aV:∀ p∈S,p.Prime)
  (iW:bY∈aZ
   (∏ p∈S,p) bF)
  (tj:0≤b6
   (∏ p∈S,p) bY.1 bY.2.1 bY.2.2)
  (vP:b6
   (∏ p∈S,p) bY.1 bY.2.1 bY.2.2≤1):
  (∃ p ∈ S,p^2∣bY.1∧
    ∀ α:ℝ,cV
     S b n aR a d τ ell bY α=0)∨
    (∃ pQ ∈aZ
       (∏ p∈S,p) bF,
      pQ.1=
       bY.1/ZQ bY.1 (∏ p∈S,p)∧
      ZD pQ.1 (∏ p∈S,p)∧
      b6 (∏ p∈S,p)
        pQ.1 pQ.2.1 pQ.2.2=
       b6 (∏ p∈S,p)
        bY.1 bY.2.1 bY.2.2):=by
 classical
 let W:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aV p hp).pos
 by_cases cP:ZD
  (bY.1/ZQ bY.1 W) W
 · exact Or.inr
    (Ds
      W bF bY hW iW cP tj vP)
 · have hnot:¬ ∀ p∈S,¬ p^2∣bY.1:=by
    intro ahA
    exact cP
     ((FQ
       S bY.1 aV).mpr ahA)
   push Not at hnot
   obtain ⟨p,hp,abf⟩:=hnot
   refine Or.inl ⟨p,hp,abf,?_⟩
   intro α
   exact yI
    S b n aR a d bF p τ ell α bY
    aV iW hp abf
end Erdos689
end
section
open Filter Finset
open scoped Topology
namespace Erdos689
def g8
  (cw bF:ℕ):ℝ:=
 ∑ aD∈ZM 1 bF,
  aY cw aD
def j9
  (cw bF:ℕ):ℝ:=
 g8 cw bF+
  g8 cw (bF/2)
lemma qo:
  Tendsto (fun bF:ℕ=>bF/2) atTop atTop:=by
 apply tendsto_atTop.2
 intro bound
 filter_upwards [eventually_ge_atTop (2*bound)] with bF dO
 exact (Zt (by norm_num:0< (2:ℕ))).mpr
  (by omega)
lemma Nm
  (cw:ℕ):
  Tendsto
   (fun bF:ℕ=>
    g8 cw (bF/2))
   atTop
   (nhds (∑' aD:ℕ,
     aY cw aD)):=by
 exact
  (lW
    cw).comp qo
lemma C6
  (cw:ℕ):
  Tendsto
   (fun bF:ℕ=>
    j9 cw bF -
     2*g8 cw bF)
   atTop (nhds 0):=by
 have M8:=
  lW
   cw
 have KI:=Nm cw
 have Py:=KI.sub M8
 convert Py using 1
 · ext bF
   unfold j9
    g8
   ring
 · simp
lemma zB
  (cw:ℕ):
  Tendsto
   (fun n :ℕ=>
    j9 cw
         (aE n) -
     2 *g8 cw
         (aE n))
   atTop (nhds 0):=by
 exact
  (C6 cw).comp
    iE
lemma MS
  (aD b9:ℕ)
  (bU:0<aD):
  jc aD (-(b9:ℤ))=
   jc aD (b9:ℤ):=by
 unfold jc
 rw [GoldbachChain.MinorArc.L8
  (-(b9:ℤ)) aD bU,
  GoldbachChain.MinorArc.L8
    (b9:ℤ) aD bU]
 simp
lemma Np
  (bT d aP:ℕ)
  (gd:0<bT)
  (vF:ZD 2 bT)
  (s5:ZD bT (2*d))
  (f4:ZD aP (2*bT)):
  jc
    (2*bT) (-(2*d*aP:ℕ):ℤ)=
   (ZF bT:ℂ):=by
 let b9:=2*d*aP
 have f9:0<2*bT:=by omega
 have adn:bT∣2*bT:=by
  exact WD bT 2
 have ab_:ZD aP bT:=
  f4.coprime_dvd_right adn
 have acd:ZD b9 bT:=by
  dsimp[b9]
  exact s5.symm.mul_left ab_
 have aeH:2∣b9:=by
  dsimp[b9]
  exact XV (dvd_mul_right 2 d) aP
 rw [MS
  (2*bT) b9 f9]
 have aok :
   jc (2*bT) (b9:ℤ)=
    GoldbachChain.MajorArcMainTerm.Pa
     (2*bT) b9:=by
  rfl
 rw [aok,
  GoldbachChain.MajorArcMainTerm.OE
   (2*bT) b9 f9,
  GoldbachChain.MajorArcMainTerm.aiT
   b9 2 bT vF,
  GoldbachChain.MajorArcMainTerm.agS
   2 b9 YG,
  if_pos aeH]
 norm_num
 have AN :
   (GoldbachChain.MajorArcMainTerm.K7
     bT b9:ℂ)=
      (ZF bT:ℂ):=by
  rw [← GoldbachChain.MajorArcMainTerm.OE
   bT b9 gd]
  change
   jc bT (b9:ℤ)=
    (ZF bT:ℂ)
  exact kF
   bT (b9:ℤ) gd
    (mC
        b9 bT acd)
 exact_mod_cast AN
lemma MZ
  (bT a d aP:ℕ)
  (gd:0<bT)
  (vF:ZD 2 bT)
  (abh:ZD a 2)
  (s5:ZD bT (2*a*d))
  (f4:ZD aP (2*bT)):
  d6
    (2*bT) a d aP=
   (ZF bT:ℂ)^3:=by
 have f9:0<2*bT:=by omega
 have ait:ZD a bT:=by
  apply s5.symm.coprime_dvd_left
  refine ⟨2*d,?_⟩
  ring
 have bU:ZD a (2*bT):=
  (Zj).mpr ⟨abh,ait⟩
 have i7:ZD (a*aP) (2*bT):=
  bU.mul_left f4
 have aae:ZD bT (2*d):=by
  apply s5.coprime_dvd_right
  refine ⟨a,?_⟩
  ring
 unfold d6
 rw [kF
   (2 * bT) (aP:ℤ) f9
     (mC
       aP (2*bT) f4),
  kF
   (2 * bT) ((a*aP:ℕ):ℤ) f9
     (mC
       (a*aP) (2*bT) i7),
  Np
   bT d aP gd vF aae f4,
  Y5.2 vF,
  XE YG]
 push_cast
 ring
lemma KY
  (bT a d:ℕ)
  (gd:0<bT)
  (vF:ZD 2 bT)
  (abh:ZD a 2)
  (s5:ZD bT (2*a*d)):
  (∑ aP∈(ZC (2*bT)).filter
     (fun aP=>ZQ aP (2*bT)=1),
    d6
     (2*bT) a d aP)=
    (ZT bT:ℂ)*
     (ZF bT:ℂ)^3:=by
 calc
  (∑ aP ∈ (ZC (2*bT)).filter
     (fun aP=>ZQ aP (2*bT)=1),
    d6
     (2*bT) a d aP)=
    ∑ ane ∈ (ZC (2*bT)).filter
      (fun aP=>ZQ aP (2*bT)=1),
     (ArithmeticFunction.moebius bT:ℂ)^3:=by
      apply ZG rfl
      intro aP f4
      exact MZ
       bT a d aP gd vF abh s5
        (ZB.mp f4).2
  _=(Nat.totient (2*bT):ℂ)*
    (ZF bT:ℂ)^3:=by
    rw [YQ,XB,
     wT]
  _= (ZT bT:ℂ)*
    (ZF bT:ℂ)^3:=by
    rw[UJ vF.odd_of_left]
lemma EU
  (bT a d:ℕ)
  (gd:0<bT)
  (vF:ZD 2 bT)
  (abh:ZD a 2)
  (s5:ZD bT (2*a*d)):
  (∑ aP ∈(ZC (2*bT)).filter
     (fun aP=>ZQ aP (2*bT)=1),
    d6
     (2 *bT) a d aP)/
       (ZT (2*bT):ℂ)^3=
     (ZF bT:ℂ)/
       (ZT bT:ℂ)^2:=by
 rw [KY
  bT a d gd vF abh s5,
  D7 bT,
  UJ vF.odd_of_left]
 have Q7:(ZT bT:ℂ)≠0:=by
  exact_mod_cast (Y9.mpr gd).ne'
 field_simp
lemma Pz
  (bT n7:ℕ) (b9:ℤ)
  (gd:0<bT):
  GoldbachChain.e (((b9:ℝ)*n7)/bT)=
   GoldbachChain.e
    (((b9:ℝ)*((n7 % bT:ℕ):ℝ))/bT):=by
 have alT:(bT:ℝ)≠0:=by
  exact_mod_cast gd.ne'
 have GZ:
   (n7:ℝ)=((n7 % bT:ℕ):ℝ)+
    (bT:ℝ)*((n7/bT:ℕ):ℝ):=by
  exact_mod_cast (WB n7 bT).symm
 have aaN :
   (((b9:ℝ)*n7)/bT)=
     (((b9:ℝ)*((n7 % bT:ℕ):ℝ))/bT)+
       ((b9*((n7/bT:ℕ):ℤ):ℤ):ℝ):=by
  rw[GZ]
  simp g7 [Xh,Zw]
  field_simp
 rw [aaN, ← GoldbachChain.LW,
  GoldbachChain.MinorArc.aaU,mul_one]
lemma FU
  (aW bT Dt:ℕ)
  (b9:ℤ)
  (aV:0<aW)
  (gd:0<bT)
  (cP:ZD aW bT)
  (jM:Dt<aW)
  (qH:ZD Dt aW):
  (∑ n7 ∈ (ZC (aW*bT)).filter
     (fun n7=>
       n7 % aW=Dt∧
        ZD n7 (aW*bT)),
    GoldbachChain.e (((b9:ℝ)*n7)/bT))=
    jc bT b9:=by
 classical
 unfold jc
 apply Wi (fun n7 _=>n7 % bT)
 · intro n7 Pv
   obtain ⟨_,_,ahB⟩:=ZB.mp Pv
   apply ZB.mpr
   refine ⟨ZI.mpr (Yh n7 gd),?_⟩
   have ado:ZD n7 bT:=
    (Zj.mp ahB).2
   have pL:ZD (n7 % bT) bT:=
    (Zn n7 bT).mpr ado
   exact pL
 · intro x hx y hy n3
   obtain ⟨akO,aiu,_⟩:=ZB.mp hx
   obtain ⟨akP,aiv,_⟩:=ZB.mp hy
   have ahC:Yx aW x y:=by
    change x % aW=y % aW
    exact aiu.trans aiv.symm
   have ahD:Yx bT x y:=by
    exact n3
   have jY:=
    (Nat.modEq_and_modEq_iff_modEq_mul cP).mp
      ⟨ahC,ahD⟩
   have alU:=ZI.mp akO
   have alV:=ZI.mp akP
   change x % (aW*bT)=y % (aW*bT) at jY
   simpa[Zo alU,Zo alV] using jY
 · intro residue adp
   obtain ⟨RK,afx⟩:=
    ZB.mp adp
   let lift:=Nat.chineseRemainder cP Dt residue
   have aiw:(lift:ℕ)<aW*bT:=
    Nat.chineseRemainder_lt_mul cP Dt residue
     aV.ne' gd.ne'
   have abR:(lift:ℕ) % aW=Dt:=by
    have h:=lift.property.1
    change (lift:ℕ) % aW=Dt % aW at h
    simpa[Zo jM] using h
   have afy:residue<bT:=
    ZI.mp RK
   have abS:(lift:ℕ) % bT=residue:=by
    have h:=lift.property.2
    change (lift:ℕ) % bT=residue % bT at h
    simpa[Zo afy] using h
   have acD:ZD (lift:ℕ) aW:=by
    apply (Zn (lift:ℕ) aW).mp
    simpa[abR] using qH
   have acE:ZD (lift:ℕ) bT:=by
    apply (Zn (lift:ℕ) bT).mp
    rw[abS]
    exact afx
   refine ⟨lift,ZB.mpr
    ⟨ZI.mpr aiw,abR,
     (Zj).mpr
         ⟨acD,acE⟩⟩,?_⟩
   exact abS
 · intro n7 Pv
   exact Pz
    bT n7 b9 gd
def jV
  (aW bT residue:ℕ):Finset ℕ:=
 (ZC (aW*bT)).filter fun n7=>
   n7 % aW=residue∧ZD n7 (aW*bT)
lemma rV
  (aW bT residue:ℕ) (b9:ℤ)
  (aV:0<aW) (gd:0<bT)
  (cP:ZD aW bT)
  (jM:residue<aW)
  (qH:ZD residue aW):
  (∑ n7∈jV
     aW bT residue,
    GoldbachChain.e (((b9:ℝ)*n7)/bT))=
    jc bT b9:=by
 exact FU
  aW bT residue b9 aV gd
   cP jM qH
def iz
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d aD:ℕ):Finset (ℕ×ℕ×ℕ):=
 (cO
   S b aR a d aD).filter fun bR=>
    (a *bR.2.1+bR.1) % (∏ p∈S,p)=
      (2*d*bR.2.2) % (∏ p∈S,p)
lemma n9
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d aD:ℕ)
  (bR:ℕ×ℕ×ℕ):
  bR ∈ iz
    S b aR a d aD↔
   bR.1 <aF S aD ∧
    bR.2.1<aF S aD ∧
    bR.2.2<aF S aD ∧
    bR.1 % (∏ p∈S,p)=aR∧
    ZD bR.1
     (aF S aD)∧
    ZD bR.2.1
     (aF S aD)∧
    ZD bR.2.2
     (aF S aD)∧
    e8 S b (2*(a*bR.2.1))=0∧
    e8 S b (2*(2*d*bR.2.2))=0∧
    (a *bR.2.1+bR.1) % (∏ p∈S,p)=
      (2*d*bR.2.2) % (∏ p∈S,p):=by
 simp[iz,
  cO,
  iF,
  kA,and_assoc]
lemma r6
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d aD:ℕ)
  (bR:ℕ×ℕ×ℕ)
  (aV:∀ p∈S,p.Prime)
  (k8:bR∈iz
   S b aR a d aD):
  (bR.1 % (∏ p∈S,p),
    bR.2.1 % (∏ p∈S,p),
    bR.2.2 % (∏ p∈S,p))∈
     e5 S b aR a d:=by
 let W:=∏ p∈S,p
 let L:=aF S aD
 have hW:0<W:=ZL fun p hp=> (aV p hp).pos
 have acF:W∣L:=
  (d7 S aD).2
 obtain ⟨nS,i7,jS,e4,
  oM,m6,lV,
  agd, afz,s9⟩:=
   (n9
     S b aR a d aD bR).mp k8
 apply (jN
  S b aR a d _).mpr
 refine ⟨Yh _ hW,Yh _ hW,Yh _ hW,
  ?_,?_,?_,?_,?_,?_,?_⟩
 · simpa using e4
 · exact (Zn bR.1 W).mpr
    (oM.coprime_dvd_right acF)
 · exact (Zn bR.2.1 W).mpr
    (m6.coprime_dvd_right acF)
 · exact (Zn bR.2.2 W).mpr
    (lV.coprime_dvd_right acF)
 · rw[lH
   S b (2*(a*(bR.2.1 % W)))
    (2*(a*bR.2.1)) (by simp[W,Yj])]
   exact agd
 · rw[lH
   S b (2*(2*d*(bR.2.2 % W)))
    (2*(2*d*bR.2.2)) (by simp[W,Yj])]
   exact afz
 · simpa[XK,Yj] using s9
lemma FZ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d bT:ℕ)
  (g6:ℕ×ℕ×ℕ)
  (aee:∀ p∈S,p.Prime)
  (cP:ZD (∏ p∈S,p) bT)
  (k8:g6∈
   e5 S b aR a d):
  (iz
     S b aR a d bT).filter
    (fun bR=>
      (bR.1 % (∏ p∈S,p),
        bR.2.1 % (∏ p∈S,p),
        bR.2.2 % (∏ p∈S,p))=g6)=
    (jV
      (∏ p∈S,p) bT g6.1).product
      ((jV
        (∏ p∈S,p) bT g6.2.1).product
        (jV
          (∏ p∈S,p) bT g6.2.2)):=by
 classical
 let W:=∏ p∈S,p
 have f9:aF S bT=
   W*bT:=by
  unfold aF
  rw[cP.symm.lcm_eq_mul]
  exact XN bT W
 obtain ⟨QO,aaD,aai,
  aju,acn,adq,aco,
  afA, aeI,afB⟩:=
   (jN
     S b aR a d g6).mp k8
 ext bR
 rcases bR with ⟨jf,left,right⟩
 constructor
 · intro nY
   obtain ⟨M8,k_⟩:=ZB.mp nY
   obtain ⟨ach,ac8,aci,_,
     oM, m6,lV,_⟩:=
      (n9
         S b aR a d bT (jf,left,right)).mp M8
   have yA:jf % W=g6.1:=
    congrArg Sa k_
   have Oa:left % W=g6.2.1:=
    congrArg (fun bR:ℕ×ℕ×ℕ=>bR.2.1) k_
   have Nq:right % W=g6.2.2:=
    congrArg (fun bR:ℕ×ℕ×ℕ=>bR.2.2) k_
   apply ZH.mpr
   refine ⟨?_,ZH.mpr ⟨?_,?_⟩⟩
   · apply ZB.mpr
     exact ⟨ZI.mpr (by simpa[f9] using ach),
      yA,by simpa[f9] using oM⟩
   · apply ZB.mpr
     exact ⟨ZI.mpr (by simpa[f9] using ac8),
      Oa,by simpa[f9] using m6⟩
   · apply ZB.mpr
     exact ⟨ZI.mpr (by simpa[f9] using aci),
      Nq,by simpa[f9] using lV⟩
 · intro nY
   obtain ⟨ahE,o8⟩:=ZH.mp nY
   obtain ⟨aix,ahF⟩:=ZH.mp o8
   obtain ⟨DY,yA,oM⟩:=
    ZB.mp ahE
   obtain ⟨Nl,Oa,m6⟩:=
    ZB.mp aix
   obtain ⟨Lq,Nq,lV⟩:=
    ZB.mp ahF
   have ajv:Yx W jf g6.1:=by
    change jf % W=g6.1 % W
    rw[Zo (show g6.1<W from QO)]
    exact yA
   have agC:Yx W left g6.2.1:=by
    change left % W=g6.2.1 % W
    rw[Zo (show g6.2.1<W from aaD)]
    exact Oa
   have afC:Yx W right g6.2.2:=by
    change right % W=g6.2.2 % W
    rw[Zo (show g6.2.2<W from aai)]
    exact Nq
   apply ZB.mpr
   refine ⟨?_,XQ yA
    (XQ Oa Nq)⟩
   apply (n9
    S b aR a d bT (jf,left,right)).mpr
   refine ⟨by simpa[f9] using ZI.mp DY,
    by simpa[f9] using ZI.mp Nl,
    by simpa[f9] using ZI.mp Lq,
    ?_,by simpa[f9] using oM,
    by simpa[f9] using m6,
    by simpa[f9] using lV,
    ?_,?_,?_⟩
   · have aiy:g6.1=aR:=by
      simpa[Zo QO] using aju
     exact yA.trans aiy
   · rw [lH
      S b (2*(a*left))
         (2 *(a*g6.2.1))
           ((agC.mul_left a).mul_left 2)]
     exact afA
   · rw [lH
      S b (2*(2*d*right))
         (2 *(2*d*g6.2.2))
           ((afC.mul_left (2*d)).mul_left 2)]
     exact aeI
   · have ab0 :
         Nat.ModEq W
          (a *g6.2.1+g6.1)
            (2*d*g6.2.2):=afB
     exact ((agC.mul_left a).add ajv).trans
      (ab0.trans (afC.mul_left (2*d)).symm)
lemma LG
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d bT aP:ℕ)
  (g6:ℕ×ℕ×ℕ)
  (aV:∀ p∈S,p.Prime)
  (gd:0<bT)
  (cP:ZD (∏ p∈S,p) bT)
  (k8:g6∈
   e5 S b aR a d):
  (∑ bR ∈ (iz
     S b aR a d bT).filter
     (fun bR=>
       (bR.1 % (∏ p∈S,p),
         bR.2.1 % (∏ p∈S,p),
         bR.2.2 % (∏ p∈S,p))=g6),
    dL
     bR.1 bR.2.1 bR.2.2 a d
      ((aP:ℝ)/bT))=
    d6 bT a d aP:=by
 let W:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aV p hp).pos
 obtain ⟨QO,aaD,aai,
  _, acn,adq,aco,_⟩:=
   (jN
      S b aR a d g6).mp k8
 let kd:=jV
  W bT g6.1
 let QK:=jV
  W bT g6.2.1
 let Oz:=jV
  W bT g6.2.2
 let F:ℕ→ℂ:= fun jf=>
  GoldbachChain.e (((aP:ℝ)*jf)/bT)
 let G:ℕ→ℂ:= fun left=>
  GoldbachChain.e
   (((((a*aP:ℕ):ℤ):ℝ)*left)/bT)
 let H:ℕ→ℂ:= fun right=>
  GoldbachChain.e
   ((((-(2*d*aP:ℕ):ℤ):ℝ)*right)/bT)
 have AN (jf left right:ℕ):
   dL jf left right a d
     ((aP:ℝ)/bT)=
    F jf*G left *H right:=by
  unfold dL
  dsimp[F,G,H]
  congr 1<;>push_cast<;>ring
 rw [FZ
  S b aR a d bT g6 aV cP k8]
 change
  (∑ bR ∈kd.product (QK.product Oz),
    dL
     bR.1 bR.2.1 bR.2.2 a d
      ((aP:ℝ)/bT))=
    d6 bT a d aP
 simp_rw[AN]
 have vG :
   (∑ bR∈kd.product (QK.product Oz),
     F bR.1*G bR.2.1*H bR.2.2)=
     (∑ jf∈kd,F jf)*
       (∑ left∈QK,G left)*
       (∑ right∈Oz,H right):=by
  simp[Yp,Zk,Z1]
  calc
   _ = ∑ jf∈kd,∑ right∈Oz,∑ left∈QK,
     F jf*G left *H right:=by
    apply ZG rfl
    intro jf nS
    exact YB
   _ = ∑ right∈Oz,∑ jf∈kd,∑ left∈QK,
     F jf*G left *H right:=by
    exact YB
   _ =_:=by
    apply ZG rfl
    intro right jS
    exact YB
 rw[vG]
 have nS:=rV
  W bT g6.1 (aP:ℤ)
   hW gd cP QO acn
 simp g7 [Zw]at nS
 have i7:=rV
  W bT g6.2.1 ((a*aP:ℕ):ℤ)
   hW gd cP aaD adq
 have jS:=rV
  W bT g6.2.2 (-(2*d*aP:ℕ):ℤ)
   hW gd cP aai aco
 change
  (∑ jf∈kd,F jf)*
    (∑ left∈QK,G left)*
    (∑ right∈Oz,H right)=
      d6 bT a d aP
 change
  (∑ jf ∈jV
     W bT g6.1,
    GoldbachChain.e (((aP:ℝ)*jf)/bT))*
    (∑ left∈jV
       W bT g6.2.1,
      GoldbachChain.e
       (((((a*aP:ℕ):ℤ):ℝ)*left)/bT))*
    (∑ right∈jV
       W bT g6.2.2,
      GoldbachChain.e
       ((((-(2*d*aP:ℕ):ℤ):ℝ)*right)/bT))=
      d6 bT a d aP
 rw[nS,i7,jS]
 rfl
lemma Km
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d bT aP:ℕ)
  (aV:∀ p∈S,p.Prime)
  (gd:0<bT)
  (cP:ZD (∏ p∈S,p) bT):
  (∑ bR ∈ iz
     S b aR a d bT,
    dL
     bR.1 bR.2.1 bR.2.2 a d
      ((aP:ℝ)/bT))=
    (((e5
      S b aR a d).card:ℕ):ℂ)*
       d6
        bT a d aP:=by
 let W:=∏ p∈S,p
 let Q9:=iz
  S b aR a d bT
 let aW:=e5
  S b aR a d
 let adr :(ℕ×ℕ×ℕ)→(ℕ×ℕ×ℕ):=
  fun bR=>
   (bR.1 % W,bR.2.1 % W,bR.2.2 % W)
 let Rd :(ℕ×ℕ×ℕ)→ℂ:= fun bR=>
  dL
   bR.1 bR.2.1 bR.2.2 a d
    ((aP:ℝ)/bT)
 have adT:∀ bR∈Q9,adr bR∈aW:=by
  intro bR k8
  exact r6
   S b aR a d bT bR aV k8
 change
  (∑ bR∈Q9,Rd bR)=
    (aW.card:ℂ)*
     d6 bT a d aP
 calc
  (∑ bR ∈ Q9,Rd bR)=
     ∑ g6 ∈aW,
      ∑ bR∈Q9 with adr bR=g6,
       Rd bR:=
    (Finset.sum_fiberwise_of_maps_to adT Rd).symm
  _ = ∑ akQ∈aW,
     d6
      bT a d aP:=by
    apply ZG rfl
    intro g6 k8
    exact LG
     S b aR a d bT aP g6
      aV gd cP k8
  _ =(aW.card:ℂ)*
     d6
      bT a d aP:=by
    simp
lemma Eo
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d bT aP:ℕ)
  (aV:∀ p∈S,p.Prime)
  (gd:0<bT)
  (cP:ZD (∏ p∈S,p) bT):
  (∑ dH ∈ ZC (∏ p∈S,p),
    ∑ bR ∈ cO
      S b aR a d bT,
     dL
      bR.1 bR.2.1 bR.2.2 a d
      ((aP:ℝ)/bT -
        (dH:ℝ)/(((∏ p∈S,p):ℕ):ℝ)))=
    (((∏ p∈S,p):ℕ):ℂ)*
      (((e5
        S b aR a d).card:ℕ):ℂ)*
      d6
        bT a d aP:=by
 have k_:=
  qB
   S b aR a d bT (aP:ℤ) 0
   (fun _=> (1:ℂ)) aV
 have ads (bR:ℕ×ℕ×ℕ):
   GoldbachChain.e
    (((iw
      bR.1 bR.2.1 bR.2.2 a d:ℝ)*
       (aP:ℤ))/bT)=
    dL
      bR.1 bR.2.1 bR.2.2 a d
       ((aP:ℝ)/bT):=by
  rw[kZ]
  congr 1
  push_cast
  ring
 simp g7 [Zw,X0,add_zero,
  one_mul]at k_
 simp g7 [Zw]at ads
 rw[show
  (cO
    S b aR a d bT).filter
    (fun bR=>
      (a *bR.2.1+bR.1) % (∏ p∈S,p)=
        (2*d*bR.2.2) % (∏ p∈S,p))=
    iz
      S b aR a d bT by rfl]at k_
 simp_rw[ads]at k_
 rw [Km
  S b aR a d bT aP
   aV gd cP]at k_
 simpa[X7] using k_
lemma EW
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d bT:ℕ)
  (aV:∀ p∈S,p.Prime)
  (gd:0<bT)
  (cP:ZD (∏ p∈S,p) bT):
  (∑ aP ∈ (ZC bT).filter
     (fun aP=>ZQ aP bT=1),
    ∑ dH ∈ ZC (∏ p∈S,p),
     ∑ bR ∈ cO
       S b aR a d bT,
      dL
       bR.1 bR.2.1 bR.2.2 a d
       ((aP:ℝ)/bT -
         (dH:ℝ)/(((∏ p∈S,p):ℕ):ℝ)))=
    (((∏ p ∈S,p):ℕ):ℂ)*
      (((e5
        S b aR a d).card:ℕ):ℂ)*
      (∑ aP∈(ZC bT).filter
         (fun aP=>ZQ aP bT=1),
        d6
         bT a d aP):=by
 simp_rw[Eo
  S b aR a d bT _ aV gd cP]
 rw[Zk]
lemma uZ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d bT:ℕ)
  (aV:∀ p∈S,p.Prime)
  (gd:0<bT)
  (cP:ZD (∏ p∈S,p) bT):
  (∑ aP ∈ (ZC bT).filter
     (fun aP=>ZQ aP bT=1),
    ∑ dH ∈ ZC (∏ p∈S,p),
     ∑ bR ∈ cO
       S b aR a d bT,
      dL
       bR.1 bR.2.1 bR.2.2 a d
       ((aP:ℝ)/bT -
         (dH:ℝ)/(((∏ p∈S,p):ℕ):ℝ)))/
     (ZT
       (aF S bT):ℂ)^3=
    ((((e5
       S b aR a d).card:ℕ):ℂ)*
      (((∏ p∈S,p):ℕ):ℂ)/
        (ZT (∏ p∈S,p):ℂ)^3)*
      ((∑ aP ∈(ZC bT).filter
         (fun aP=>ZQ aP bT=1),
        d6
         bT a d aP)/
          (ZT bT:ℂ)^3):=by
 let W:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aV p hp).pos
 have f9:aF S bT=
   W*bT:=by
  unfold aF
  rw[cP.symm.lcm_eq_mul]
  exact XN bT W
 have ao2:(ZT W:ℂ)≠0:=by
  exact_mod_cast (Y9.mpr hW).ne'
 have amd:(ZT bT:ℂ)≠0:=by
  exact_mod_cast (Y9.mpr gd).ne'
 rw [EW
  S b aR a d bT aV gd cP,
  f9,WA cP]
 push_cast
 field_simp
lemma Dv
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d bT:ℕ)
  (aV:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (lT:ZD a d)
  (jP:aR< ∏ p∈S,p)
  (e4:∀ p∈S,¬ p∣aR)
  (hb:∀ p∈S,¬ p∣b p)
  (gd:0<bT)
  (cP:ZD (∏ p∈S,p) bT)
  (Nr :ZD bT (2*a*d)):
  (∑ aP ∈ (ZC bT).filter
     (fun aP=>ZQ aP bT=1),
    ∑ dH ∈ ZC (∏ p∈S,p),
     ∑ bR ∈ cO
       S b aR a d bT,
      dL
       bR.1 bR.2.1 bR.2.2 a d
       ((aP:ℝ)/bT -
         (dH:ℝ)/(((∏ p∈S,p):ℕ):ℝ)))/
     (ZT
       (aF S bT):ℂ)^3=
    (((a :ℂ)*d*
      (cD S aR b a d:ℂ))/
       (ZT (∏ p∈S,p):ℂ))*
      ((ZF bT:ℂ)/
        (ZT bT:ℂ)^2):=by
 rw [uZ
  S b aR a d bT (fun p hp=> (aV p hp).1)
   gd cP,
  Jx
   bT a d gd Nr]
 congr 1
 have q5:=
  oI
   S b aR a d aV ha hd lT jP e4 hb
 have Fh:= congrArg (fun n7:ℝ=> (n7:ℂ)) q5
 push_cast at Fh
 simpa g7 [Nat.cast_prod] using Fh
lemma A9
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d bT:ℕ)
  (aV:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (lT:ZD a d)
  (jP:aR< ∏ p∈S,p)
  (e4:∀ p∈S,¬ p∣aR)
  (hb:∀ p∈S,¬ p∣b p)
  (gd:0<bT)
  (vF:ZD 2 bT)
  (cP:ZD (∏ p∈S,p) bT)
  (Nr :ZD bT (2*a*d)):
  (∑ aP ∈ (ZC (2*bT)).filter
     (fun aP=>ZQ aP (2*bT)=1),
    ∑ dH ∈ ZC (∏ p∈S,p),
     ∑ bR ∈ cO
       S b aR a d (2*bT),
      dL
       bR.1 bR.2.1 bR.2.2 a d
       ((aP:ℝ)/(((2*bT:ℕ):ℝ)) -
         (dH:ℝ)/(((∏ p∈S,p):ℕ):ℝ)))/
     (ZT
       (aF S (2*bT)):ℂ)^3=
    (((a :ℂ)*d*
      (cD S aR b a d:ℂ))/
       (ZT (∏ p∈S,p):ℂ))*
      ((ZF bT:ℂ)/
        (ZT bT:ℂ)^2):=by
 have anf:ZD (∏ p∈S,p) 2:=
  t8
   S (∏ p∈S,p) aV (dvd_refl _)
 have aiz:ZD (∏ p∈S,p) (2*bT):=
  (Zj).mpr ⟨anf,cP⟩
 have abh:ZD a 2:=
  t8 S a aV ha
 rw [uZ
  S b aR a d (2*bT) (fun p hp=> (aV p hp).1)
   (by omega) aiz,
  EU
   bT a d gd vF abh Nr]
 congr 1
 have q5:=
  oI
   S b aR a d aV ha hd lT jP e4 hb
 have Fh:= congrArg (fun n7:ℝ=> (n7:ℂ)) q5
 push_cast at Fh
 simpa g7 [Nat.cast_prod] using Fh
lemma r8
  (S:Finset ℕ)
  (aV:∀ p∈S,p.Prime∧3<p):
  ZD (∏ p∈S,p) 2:=by
 exact t8
  S (∏ p∈S,p) aV (dvd_refl _)
lemma LH
  (S:Finset ℕ) (aD:ℕ)
  (aV:∀ p∈S,p.Prime∧3<p)
  (xh:4∣aD):
  (∏ p∈S,p)∣
    aF S aD /2:=by
 let W:=∏ p∈S,p
 let L:=aF S aD
 have bU:aD ∣L:=
  (d7 S aD).1
 have hW:W∣L:=
  (d7 S aD).2
 have oO:2∣L:=
  dvd_trans (dvd_trans (by norm_num:2∣4) xh) bU
 have cP:ZD W 2:=
  r8 S aV
 have jY:W*2∣L:=
  cP.mul_dvd_of_dvd_of_dvd hW oO
 exact (Yw oO).mpr
  (by simpa[W,XN] using jY)
lemma KZ
  (S:Finset ℕ) (aD:ℕ)
  (aV:∀ p∈S,p.Prime∧3<p)
  (xh:4∣aD):
  4 ∣aF S aD /
   (∏ p∈S,p):=by
 let W:=∏ p∈S,p
 let L:=aF S aD
 have bU:aD ∣L:=
  (d7 S aD).1
 have hW:W∣L:=
  (d7 S aD).2
 have afD:4∣L:=dvd_trans xh bU
 have oO:ZD 2 W:=
  (r8 S aV).symm
 have afE:ZD 4 W:=by
  simpa using oO.pow_left 2
 have jY:4*W∣L:=
  afE.mul_dvd_of_dvd_of_dvd afD hW
 exact (Yw hW).mpr
  (by simpa[XN] using jY)
lemma K3
  (S:Finset ℕ) (aD:ℕ)
  (aV:∀ p∈S,p.Prime∧3<p)
  (bU:0<aD)
  (xh:4∣aD):
  ¬ 2∣aF S aD / aD:=by
 let W:=∏ p∈S,p
 have AG:Squarefree W:=
  Sieve.qM S
   (fun p hp=> (aV p hp).1)
 have cP:=
  rF
   W aD AG bU
 have oO:2∣aD:=
  dvd_trans (by norm_num:2∣4) xh
 have ajw:
   ZD
    (aF S aD / aD) 2:=
  cP.coprime_dvd_right oO
 exact (YG.coprime_iff_not_dvd).mp ajw.symm
lemma JM
  (S:Finset ℕ) (aD aP:ℕ)
  (dH lift:ℤ)
  (aV:∀ p∈S,p.Prime∧3<p)
  (bU:0<aD)
  (xh:4∣aD)
  (f4:ZD aP aD):
  ¬ (2 :ℤ)∣
   gQ
    S aD aP dH lift:=by
 let W:=∏ p∈S,p
 let L:=aF S aD
 have tw:aD ∣L:=
  (d7 S aD).1
 have aav:2∣aD:=
  dvd_trans (by norm_num:2∣4) xh
 have ang:2∣L:=dvd_trans aav tw
 have adt:2∣L/W:=
  dvd_trans (by norm_num:2∣4)
   (KZ
     S aD aV xh)
 have aeJ:ZD aP 2:=
  f4.coprime_dvd_right aav
 have aeK:¬ 2∣aP:=
  (YG.coprime_iff_not_dvd).mp aeJ.symm
 have ajx:¬ 2∣L/ aD:=
  K3
   S aD aV bU xh
 have agf:¬ 2∣aP*(L/ aD):=by
  intro jY
  rcases (YG.dvd_mul).mp jY with kB | kD
  · exact aeK kB
  · exact ajx kD
 have adu:(2:ℤ)∣((L/W:ℕ):ℤ):=by
  exact_mod_cast adt
 have agg:(2:ℤ)∣(L:ℤ):=by
  exact_mod_cast ang
 have pU:(2:ℤ)∣dH*((L/W:ℕ):ℤ):=
  dvd_mul_of_dvd_right adu dH
 have Rz:(2:ℤ)∣lift *(L:ℤ):=
  dvd_mul_of_dvd_right agg lift
 intro lZ
 have B6 :
   gQ
        S aD aP dH lift -
       lift *(L:ℤ)+dH*((L/W:ℕ):ℤ)=
        (aP:ℤ)*((L/ aD:ℕ):ℤ):=by
  simp[gQ,L,W]
 have agh:
   (2:ℤ)∣(aP:ℤ)*((L/ aD:ℕ):ℤ):=by
  rw[← B6]
  exact dvd_add (dvd_sub lZ Rz) pU
 have agi:2∣aP*(L/ aD):=by
  exact_mod_cast agh
 exact agf agi
lemma zU
  (S:Finset ℕ)
  (aD aP aR:ℕ)
  (dH lift:ℤ)
  (aV:∀ p∈S,p.Prime∧3<p)
  (bU:0<aD)
  (xh:4∣aD)
  (f4:ZD aP aD):
  (∑ jf ∈ lP
     S aR aD,
    GoldbachChain.e
     (((jf :ℝ)*
       gQ
        S aD aP dH lift)/
         aF S aD))=0:=by
 let W:=∏ p∈S,p
 let L:=aF S aD
 have hL:0<L:=
  lN
   S aD bU (fun p hp=> (aV p hp).1)
 have tw:aD ∣L:=
  (d7 S aD).1
 have afD:2^2∣L:=by
  have h:=dvd_trans xh tw
  simpa using h
 have aeL:W∣L/2:=
  LH
   S aD aV xh
 have lZ :
   ¬ (2 :ℤ)∣
    gQ
     S aD aP dH lift:=
  JM
   S aD aP dH lift aV
    bU xh f4
 have i6:=
  qz
   W L 2 aR
   (gQ
     S aD aP dH lift)
   (fun _=> (1:ℂ)) YG hL afD aeL
     lZ (by intros; rfl)
 simpa[lP,
  L,W,mul_comm] using i6
lemma Ep
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aD aP aR a d:ℕ)
  (dH lift:ℤ)
  (aV:∀ p∈S,p.Prime∧3<p)
  (bU:0<aD)
  (xh:4∣aD)
  (f4:ZD aP aD):
  (∑ bR ∈cO
     S b aR a d aD,
    jr
     (aF S aD)
     bR.1 bR.2.1 bR.2.2 a d
     (gQ
       S aD aP dH lift))=0:=by
 rw[qO]
 rw [zU
  S aD aP aR dH lift
   aV bU xh f4]
 ring
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def c7
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d:ℕ) (bY:f5):ℂ:=
 (∑ bR∈cO
    S b aR a d bY.1,
   jr
    (aF S bY.1)
    bR.1 bR.2.1 bR.2.2 a d
    (gC S bY))*
   (1/((aF S bY.1).totient:ℂ))^3
lemma oa
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d:ℕ) (τ ell:ℝ)
  (bY:f5) (α:ℝ):
  cV
    S b n aR a d τ ell bY α=
   c7 S b aR a d bY*
    b8 a d n τ ell
     (α - b6
       (∏ p∈S,p) bY.1 bY.2.1 bY.2.2):=by
 unfold cV
  c7
 rw[n5]
def lG
  (bC:ℕ) (bY:f5):ℝ:=
 1/((bY.1:ℝ)*((bC:ℝ)+1))
lemma M4
  (bC:ℕ) (bY:f5)
  (iW:0<bY.1)
  (k9:0<bC):
  0 <lG bC bY∧
   2*lG bC bY≤1:=by
 have agj:(1:ℝ)≤(bY.1:ℝ):=by
  exact_mod_cast iW
 have ac6:(1:ℝ)≤(bC:ℝ):=by
  exact_mod_cast k9
 have bU:
   0< (bY.1:ℝ)*((bC:ℝ)+1):=by
  positivity
 have oO:
   (2:ℝ)≤(bY.1:ℝ)*((bC:ℝ)+1):=by
  nlinarith[mul_nonneg (sub_nonneg.mpr agj)
   (show 0≤(bC:ℝ)+1 by positivity)]
 constructor
 · unfold lG
   positivity
 · unfold lG
   calc
    2 * (1/((bY.1:ℝ)*((bC:ℝ)+1)))=
     2/((bY.1:ℝ)*((bC:ℝ)+1)):=by ring
    _≤1:=(UQ bU).mpr oO
lemma zC
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d bC:ℕ)
  (τ ell:ℝ) (bY:f5)
  (iW:0<bY.1)
  (k9:0<bC):
  (∫ α in dN
      (∏ p∈S,p) bC
      bY.1 bY.2.1 bY.2.2,
     cV
      S b n aR a d τ ell bY α)=
    c7 S b aR a d bY*
     (((dQ
       (c5 a n)
       (cT d n)
       (dG τ ell n)
       a (2*d)).card:ℂ) -
     ∫ β in Zy
          (lG bC bY)
          (1 - lG bC bY),
       b8 a d n τ ell β):=by
 let center :ℝ:=b6
  (∏ p∈S,p) bY.1 bY.2.1 bY.2.2
 let eo:ℝ:=lG bC bY
 have wQ:=M4
  bC bY iW k9
 change
  (∫ α in ZO center eo,
    cV
     S b n aR a d τ ell bY α)=
    c7 S b aR a d bY*
     (((dQ
       (c5 a n)
       (cT d n)
       (dG τ ell n)
       a (2*d)).card:ℂ) -
     ∫ β in Zy eo (1 - eo),
       b8 a d n τ ell β)
 calc
  (∫ α in ZO center eo,
    cV
     S b n aR a d τ ell bY α)=
    ∫ α in ZO center eo,
     c7 S b aR a d bY*
      b8 a d n τ ell
          (α - center):=by
    apply setIntegral_congr_fun
     Ym.measurableSet
    intro α oK
    exact oa
     S b n aR a d τ ell bY α
  _ = c7 S b aR a d bY*
     (∫ α in ZO center eo,
          b8 a d n τ ell
           (α - center)):=by
    rw[Yd]
  _ = c7 S b aR a d bY*
     (∫ β in ZO (0:ℝ) eo,
          b8 a d n τ ell β):=by
    rw [vq
     (b8 a d n τ ell)
     center eo wQ.1.le]
  _ = c7 S b aR a d bY*
     (∫ β in Zy (-eo) eo,
          b8 a d n τ ell β):=by
    rw[nW]
    simp
  _ = _:=by
    rw [k3
     a d n τ ell eo wQ.1.le wQ.2]
end Erdos689
end
section
open Finset MeasureTheory
namespace Erdos689
lemma F3
  (aW bF bC:ℕ) (center :ℝ)
  (aV:0<aW) (dO:0<bF)
  (lA:2*(aW*bF)^2<bC+1)
  (dM:center∈cZ aW
   (aZ aW bF))
  (tj:0<center) (vP:center<1):
  cI aW bC
    (aZ aW bF) center⊆
   ZR (0:ℝ) 1:=by
 let nP:=aZ aW bF
 have Ra:=qU
  aW bF bC nP aV
   (dK aW bF)
   lA
 have aaE:=pD
  aW bF aV dO
 have abi:=p9
  aW bF aV dO
 have agk:(0:ℝ)∈
   cI aW bC nP 0:=by
  rw [o3
   aW bF bC aV dO]
  simp
  positivity
 have ahG:(1:ℝ)∈
   cI aW bC nP 1:=by
  rw [pO
   aW bF bC aV dO]
  simp
  positivity
 intro α oK
 have adv:= oK
 simp g7 [cI,Zr]at adv
 obtain ⟨bY,Ox,pC⟩:=adv
 obtain ⟨iW,q7⟩:=ZB.mp Ox
 constructor
 · by_contra hnot
   have alW:α≤ 0:=le_of_not_gt hnot
   have aiA:(0:ℝ)∈
       dN aW bC
        bY.1 bY.2.1 bY.2.2:=by
    unfold dN at pC⊢
    rw[q7]at pC⊢
    rw [Zm,Z8,
     abs_of_neg (by linarith:(0:ℝ) - center<0)]
    rw [Zm,Z8,
     abs_of_neg (by linarith:α - center<0)]at pC
    linarith
   have aiB:(0:ℝ)∈
       cI aW bC nP center :=by
    simp g7 [cI,Zr]
    exact ⟨bY,ZB.mpr
     ⟨iW,q7⟩,aiA⟩
   exact Xb.mp
    (Ra dM aaE (ne_of_gt tj))
    aiB agk
 · by_contra hnot
   have afr :1<α:=lt_of_not_ge hnot
   have ajy:(1:ℝ)∈
       dN aW bC
        bY.1 bY.2.1 bY.2.2:=by
    unfold dN at pC⊢
    rw[q7]at pC⊢
    rw [Zm,Z8,
     abs_of_pos (by linarith:(0:ℝ)<1 - center)]
    rw [Zm,Z8,
     abs_of_pos (by linarith:(0:ℝ)<α - center)]at pC
    linarith
   have ajz:(1:ℝ)∈
       cI aW bC nP center :=by
    simp g7 [cI,Zr]
    exact ⟨bY,ZB.mpr
     ⟨iW,q7⟩,ajy⟩
   exact Xb.mp
    (Ra dM abi (ne_of_lt vP))
    ajz ahG
lemma GJ
  (aW bF bC:ℕ) (center :ℝ)
  (aV:0<aW) (dO:0<bF)
  (lA:2*(aW*bF)^2<bC+1)
  (dM:center∈cZ aW
   (aZ aW bF))
  (tj:0<center) (vP:center<1):
  Set.Ioc (0:ℝ) 1∩
    cI aW bC
     (aZ aW bF) center=
   cI aW bC
    (aZ aW bF) center :=by
 exact Set.inter_eq_right.mpr
  (F3
    aW bF bC center aV dO lA
    dM tj vP)
def w5
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d:ℕ) (bY:f5):ℂ:=
 (∑ bR∈cO
    S b aR a d bY.1,
   jr
    (aF S bY.1)
    bR.1 bR.2.1 bR.2.2 a d
    (gC S bY))*
   (1 /((aF
     S bY.1).totient:ℂ))^3
lemma F5
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d:ℕ) (τ ell:ℝ)
  (bY:f5) (α:ℝ):
  cV
    S b n aR a d τ ell bY α=
   w5 S b aR a d bY*
    b8 a d n τ ell
     (α - b6 (∏ p∈S,p)
       bY.1 bY.2.1 bY.2.2):=by
 unfold cV
  w5
 exact n5
  S b n aR a d bY.1 τ ell
  (gC S bY)
  (α - b6 (∏ p∈S,p)
    bY.1 bY.2.1 bY.2.2)
lemma Bb
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d bF bC:ℕ)
  (τ ell center :ℝ) (bY:f5)
  (aV:∀ p∈S,p.Prime)
  (dO:0<bF)
  (lA:
    2*((∏ p∈S,p)*bF)^2<bC+1)
  (dM:center∈cZ
    (∏ p∈S,p)
    (aZ (∏ p∈S,p) bF))
  (tj:0<center) (vP:center<1)
  (iW:bY∈aZ
    (∏ p∈S,p) bF)
  (akR:b6
    (∏ p∈S,p) bY.1 bY.2.1 bY.2.2= center)
  (Ku :cI
    (∏ p∈S,p) bC
      (aZ (∏ p∈S,p) bF) center=
    dN (∏ p∈S,p) bC
      bY.1 bY.2.1 bY.2.2):
  (∫ α in ZR (0:ℝ) 1∩
    cI (∏ p∈S,p) bC
     (aZ (∏ p∈S,p) bF) center,
    cV
     S b n aR a d τ ell bY α)=
    w5 S b aR a d bY*
     (∫ β in Zy
       (-(1/((bY.1:ℝ)*(bC+1))))
       (1/((bY.1:ℝ)*(bC+1))),
       b8
          a d n τ ell β):=by
 let W:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aV p hp).pos
 have bU:=
  (dK
    W bF bY iW).1
 have aiC:=GJ
  W bF bC center hW dO lA
   dM tj vP
 rw[aiC,Ku]
 simp_rw[F5]
 rw[Yd]
 unfold dN
 rw [vq
  (b8 a d n τ ell)
  (b6 W bY.1 bY.2.1 bY.2.2)
  (1/((bY.1:ℝ)*(bC+1))) (by positivity)]
 rw[nW]
 simp
end Erdos689
end
section
open Finset MeasureTheory
namespace Erdos689
def dD
  (aW aD aP eJ:ℕ):ℝ:=
 (jt
   aW aD aP eJ:ℝ)/
    (aD *aW:ℕ)
lemma JN
  (aW aD:ℕ)
  (aV:0<aW) (bU:0<aD):
  Ur
   (fun aol:ℕ=> (aol:ℝ)/
    (aD *aW:ℕ)):=by
 intro left right n3
 have OZ:(0:ℝ)< (aD *aW:ℕ):=by
  exact_mod_cast YW bU aV
 have q5:(left:ℝ)=(right:ℝ):=
  (div_left_inj' OZ.ne').mp n3
 exact_mod_cast q5
lemma s6
  (aW aD aP eJ:ℕ)
  (aV:0<aW) (bU:0<aD):
  0 ≤ dD
   aW aD aP eJ∧
   dD
    aW aD aP eJ<1:=by
 have OZ:0<aD *aW:=
  YW bU aV
 have Rg:(0:ℝ)< (aD *aW:ℕ):=by
  exact_mod_cast OZ
 have ahH:=Yh
  (aP*aW+eJ*aD) OZ
 have abT:
   (jt
     aW aD aP eJ:ℝ)<
     (aD *aW:ℕ):=by
  exact_mod_cast ahH
 unfold dD
 exact ⟨by positivity,(Ve Rg).mpr abT⟩
lemma nJ
  (aW bF aD aP eJ:ℕ)
  (aV:0<aW) (bU:0<aD)
  (dO:aD ≤bF)
  (f4:ZD aP aD):
  ∃ bY ∈ aZ aW bF,
   bY.1 = aD ∧
    b6 aW
     bY.1 bY.2.1 bY.2.2=
      dD
       aW aD aP eJ:=by
 let total:=aP*aW+eJ*aD
 let o4:=aD *aW
 let pZ:=total/o4
 let Ob:ℤ:=
  (aP:ℤ) - (pZ:ℤ)*(aD:ℤ)
 let QS:ℤ:= -(eJ:ℤ)
 have OZ:0<o4:=YW bU aV
 have GZ:total % o4+ o4*pZ=total:=
  WB total o4
 have F6:
   ((total % o4:ℕ):ℝ)+
     (o4:ℝ)*(pZ:ℝ)=(total:ℝ):=by
  exact_mod_cast GZ
 have ad2:YK Ob aD =1:=by
  change YK
   ((aP:ℤ) - (pZ:ℤ)*(aD:ℤ))
     (aD:ℤ)=1
  rw [show (aP:ℤ) - (pZ:ℤ)*(aD:ℤ)=
   (aP:ℤ)+(aD:ℤ)*(-(pZ:ℤ)) by ring,
   WQ,WZ]
  exact f4.gcd_eq_one
 have aeM :
   b6 aW aD
     Ob QS=
    dD
     aW aD aP eJ:=by
  unfold b6
   dD
   jt
  dsimp[Ob,QS]
  push_cast
  dsimp[total,o4,pZ]at F6
  push_cast at F6
  dsimp[pZ,total,o4]
  field_simp
  linear_combination -F6
 obtain ⟨lK,ko,
   PZ,En,O9⟩:=
  tM
   aW aD Ob QS
   aV bU ad2
 have dM:b6 aW aD
    lK (ko:ℤ)=
   dD
    aW aD aP eJ:=
  O9.symm.trans aeM
 obtain ⟨i6,nF⟩:=
  s6
   aW aD aP eJ aV bU
 refine ⟨(aD,lK,
  (ko:ℤ)),?_,rfl,dM⟩
 apply t7
  aW bF aD lK ko
  aV bU dO PZ En
 · rw[dM]
   exact i6
 · rw[dM]
   exact nF.le
lemma o5
  (aW bF aD aP eJ:ℕ)
  (aV:0<aW) (bU:0<aD)
  (dO:aD ≤bF)
  (f4:ZD aP aD):
  dD
    aW aD aP eJ∈
   cZ aW
    (aZ aW bF):=by
 obtain ⟨bY,iW,_,dM⟩:=
  nJ
   aW bF aD aP eJ
    aV bU dO f4
 unfold cZ
 exact Ze.mpr ⟨bY,iW,dM⟩
lemma F7
  (aW bF:ℕ) (bY:f5)
  (aV:0<aW)
  (iW:bY∈aZ aW bF)
  (i6:0≤b6 aW
   bY.1 bY.2.1 bY.2.2)
  (nF:b6 aW
   bY.1 bY.2.1 bY.2.2<1):
  ∃ aP eJ : ℕ,
   aP < bY.1∧ZD aP bY.1∧
    eJ<aW∧
    b6 aW
     bY.1 bY.2.1 bY.2.2=
      dD
       aW bY.1 aP eJ:=by
 have bU:=
  (dK
    aW bF bY iW).1
 have f4:=j4
  aW bF bY iW
 obtain ⟨aP,lift,QV,
   wC,aaj⟩:=
  r5
   bY.1 bY.2.1 bU f4
 let eJ:=((-bY.2.2) % (aW:ℤ)).toNat
 let pZ:=(-bY.2.2)/(aW:ℤ)
 have LD:(0:ℤ)<aW:=by exact_mod_cast aV
 have Qe:
   0≤(-bY.2.2) % (aW:ℤ):=
  V8 (-bY.2.2) LD.ne'
 have MQ:(eJ:ℤ)=
   (-bY.2.2) % (aW:ℤ):=
  VA Qe
 have KX:eJ<aW:=by
  have oX:(eJ:ℤ)<aW:=by
   rw[MQ]
   exact VS (-bY.2.2) LD
  exact_mod_cast oX
 have Jq: -bY.2.2=
   (eJ:ℤ)+(aW:ℤ)*pZ:=by
  rw[MQ]
  exact (Wm
   (-bY.2.2) (aW:ℤ)).symm
 let rS:ℤ:=
  bY.2.1*(aW:ℤ) -
   bY.2.2*(bY.1:ℤ)
 let o4:ℕ:=bY.1*aW
 have OZ:0<o4:=YW bU aV
 have Rg:(0:ℝ)<o4:=by exact_mod_cast OZ
 have RO :
   b6 aW
     bY.1 bY.2.1 bY.2.2=
    (rS:ℝ)/(o4:ℝ):=
  qQ
   aW bY.1 bY.2.1 bY.2.2
   aV bU
 have Qo:(0:ℝ)≤ rS:=by
  have Qy:(0:ℝ)≤(rS:ℝ)/o4:=by
   rw[← RO]
   exact i6
  simpa using (Tn Rg).mp Qy
 have aak:(rS:ℝ)<o4:=by
  apply (Ve Rg).mp
  rw[← RO]
  exact nF
 have RA:(0:ℤ)≤ rS:=by
  exact_mod_cast Qo
 have abj:rS< (o4:ℤ):=by
  exact_mod_cast aak
 have A8 :rS=
   ((aP*aW+eJ*bY.1:ℕ):ℤ)+
     (lift+pZ)*(o4:ℤ):=by
  dsimp[rS,o4]
  rw[aaj]
  calc
   ((aP :ℤ)+lift *(bY.1:ℤ))*
      (aW:ℤ) - bY.2.2*(bY.1:ℤ)=
     (aP:ℤ)*aW+
      (-bY.2.2)*(bY.1:ℤ)+
      lift *((bY.1:ℤ)*aW):=by ring
   _ =_:=by
     rw[Jq]
     ring
 have ahH:
   (jt
     aW bY.1 aP eJ:ℤ)=
     rS:=by
  unfold jt
  rw[Int.natCast_mod]
  have pL:= congrArg (fun n7:ℤ=>
   n7 % (o4:ℤ)) A8
  rw [Int.emod_eq_of_lt RA
   abj]at pL
  dsimp[o4]at pL⊢
  simpa[Int.add_emod,Int.mul_emod] using pL.symm
 refine ⟨aP,eJ,QV,
  wC,KX,?_⟩
 rw[RO]
 unfold dD
 have abT:(rS:ℝ)=
   (jt
     aW bY.1 aP eJ:ℝ):=by
  exact_mod_cast ahH.symm
 rw[abT]
def gT
  (aW bF aD:ℕ):Finset ℝ:=by
 classical
 exact (cZ aW
  (aZ aW bF)).filter fun center=>
    0 ≤ center∧center<1∧
     ∃ bY ∈ aZ aW bF,
      bY.1 =aD ∧
       b6 aW
        bY.1 bY.2.1 bY.2.2= center
def cW
  (aW dH:ℕ):ℕ:=
 (aW - dH) % aW
lemma o6
  (aW dH:ℕ)
  (aee:0<aW) (pU:dH<aW):
  cW aW
   (cW aW dH)=dH:=by
 unfold cW
 by_cases i6:dH=0
 · simp[i6]
 · have gX:0<dH:=WO i6
   have kB:aW - dH<aW:=by omega
   rw[Zo kB]
   have kD:aW - (aW - dH)=dH:=by omega
   rw[kD,Zo pU]
lemma JO
  (aW left right:ℕ)
  (aV:0<aW)
  (i7:left<aW) (jS:right<aW)
  (n3:cW aW left=
   cW aW right):
  left=right:=by
 calc
  left = cW aW
    (cW aW left):=
   (o6
     aW left aV i7).symm
  _ = cW aW
    (cW aW right):=by
   rw[n3]
  _ =right:= o6
   aW right aV jS
lemma qu
  {A:Type*} [AddCommMonoid A]
  (aW bF aD:ℕ) (c8:ℝ→ A)
  (aV:0<aW) (bU:0<aD)
  (dO:aD ≤bF)
  (cP:ZD aD aW):
  (∑ center ∈gT
     aW bF aD,c8 center)=
    ∑ aP ∈ (ZC aD).filter
      (fun aP=>ZQ aP aD =1),
     ∑ dH ∈ ZC aW,
      c8 (dD
       aW aD aP
        (cW aW dH)):=by
 classical
 let adw:=
  ((ZC aD).filter
    (fun aP=>ZQ aP aD =1)).product
      (ZC aW)
 have PX :
   (∑ aP ∈ (ZC aD).filter
      (fun aP=>ZQ aP aD =1),
     ∑ dH ∈ ZC aW,
      c8 (dD
       aW aD aP
        (cW aW dH)))=
     ∑ u6 ∈ adw,
      c8 (dD
       aW aD u6.1
        (cW
          aW u6.2)):=by
  simp[adw,Yp]
 rw[PX]
 symm
 apply Wi
  (fun u6 _=>dD
    aW aD u6.1
     (cW aW u6.2))
 · intro u6 QN
   obtain ⟨f4,pU⟩:=ZH.mp QN
   obtain ⟨ajU,wC⟩:=
    ZB.mp f4
   have LZ:ZD u6.1 aD:=
    wC
   have anu:
     cW
         aW u6.2<aW:=
    Yh _ aV
   obtain ⟨i6,nF⟩:=
    s6
     aW aD u6.1
     (cW aW u6.2)
     aV bU
   obtain ⟨bY,iW,Ij,dM⟩:=
    nJ
     aW bF aD u6.1
     (cW aW u6.2)
     aV bU dO LZ
   unfold gT
   apply ZB.mpr
   refine ⟨o5
    aW bF aD u6.1
    (cW aW u6.2)
    aV bU dO LZ,
    i6,nF,bY,iW,Ij,dM⟩
 · intro left i7 right jS n3
   obtain ⟨ad3,ahI⟩:=
    ZH.mp i7
   obtain ⟨adx,agl⟩:=
    ZH.mp jS
   have ajA:=ZI.mp
    (ZB.mp ad3).1
   have aiD:=ZI.mp
    (ZB.mp adx).1
   have agn:=ZI.mp ahI
   have afF:=ZI.mp agl
   have alX:
     jt aW aD
         left.1 (cW aW left.2)=
     jt aW aD
         right.1 (cW aW right.2):=by
    exact JN
     aW aD aV bU n3
   obtain ⟨kB,kD⟩:=
    Kk
     aW aD left.1 right.1
     (cW aW left.2)
     (cW aW right.2)
     cP ajA aiD
     (Yh _ aV) (Yh _ aV) alX
   exact XQ kB
    (JO
      aW left.2 right.2 aV
         agn afF kD)
 · intro center dM
   unfold gT at dM
   obtain ⟨_,i6,nF,bY,iW,
    RB,q7⟩:=
    ZB.mp dM
   obtain ⟨aP,eJ,QV,
    wC,KX,aaF⟩:=
    F7
     aW bF bY aV iW
         (q7.symm▸i6)
         (q7.symm▸nF)
   subst aD
   let dH:= cW aW eJ
   have pU:dH<aW:=Yh _ aV
   refine ⟨(aP,dH),ZH.mpr
    ⟨ZB.mpr
     ⟨ZI.mpr QV,
         wC.gcd_eq_one⟩,
     ZI.mpr pU⟩,?_⟩
   have agp:
     cW aW dH=eJ:=
    o6
     aW eJ aV KX
   change dD
    aW bY.1 aP
     (cW aW dH)= center
   rw[agp]
   exact aaF.symm.trans q7
 · intro u6 _
   rfl
end Erdos689
end
section
open Finset
namespace Erdos689
lemma K4
  (aW bF bC:ℕ)
  (center :jg aW bF)
  (oz:f5)
  (PI:oz∈aZ aW bF)
  (dM:b6
   aW oz.1 oz.2.1 oz.2.2= center.val):
  (bZ
    aW bF bC center).1≤oz.1:=by
 let wL:=bZ
  aW bF bC center
 obtain ⟨AY,yJ,acG⟩:=
  f7
   aW bF bC center
 have OD:0<wL.1:=
  (dK
    aW bF wL AY).1
 have aaR:0<oz.1:=
  (dK
    aW bF oz PI).1
 let eo:ℝ:=1/((oz.1:ℝ)*(bC+1))
 have wQ:0≤eo:=by
  dsimp[eo]
  positivity
 have Md:center.val+eo∈
   dN aW bC
    oz.1 oz.2.1 oz.2.2:=by
  unfold dN
  rw[dM,Zm,Z8]
  change |center.val+eo - center.val| ≤eo
  simp[abs_of_nonneg wQ]
 have Ku:center.val+eo∈
   cI aW bC
    (aZ aW bF) center.val:=by
  simp g7 [cI,Zr]
  exact ⟨oz,ZB.mpr
   ⟨PI,dM⟩,Md⟩
 rw[acG]at Ku
 unfold dN at Ku
 rw[yJ,Zm,Z8]at Ku
 have agD:eo≤
   1/((wL.1:ℝ)*(bC+1)):=by
  simpa[abs_of_nonneg wQ] using Ku
 have aiE:(0:ℝ)<
  (oz.1:ℝ)*(bC+1):=by positivity
 have aeN:(0:ℝ)<
  (wL.1:ℝ)*(bC+1):=by positivity
 dsimp[eo]at agD
 have ajB:=(div_le_div_iff₀ aiE aeN).mp agD
 norm_num at ajB
 have hQ:(0:ℝ)< (bC:ℝ)+1:=by positivity
 have q5:(wL.1:ℝ)≤oz.1:=by
  nlinarith
 exact_mod_cast q5
lemma jI
  (aW bF bC:ℕ)
  (center :jg aW bF)
  (oz:f5)
  (aV:0<aW)
  (PI:oz∈aZ aW bF)
  (dM:b6
   aW oz.1 oz.2.1 oz.2.2= center.val)
  (cP:ZD oz.1 aW):
  (bZ
    aW bF bC center).1= oz.1:=by
 let wL:=bZ
  aW bF bC center
 obtain ⟨AY,yJ,_⟩:=
  f7
   aW bF bC center
 have OD:0<wL.1:=
  (dK
    aW bF wL AY).1
 have aaR:0<oz.1:=
  (dK
    aW bF oz PI).1
 have Lk:=j4
  aW bF oz PI
 have ajC:oz.1∣wL.1:=
  nO
   aW oz.1 wL.1
   oz.2.1 oz.2.2 wL.2.1 wL.2.2
   aV aaR OD Lk cP
    (dM.trans yJ.symm)
 exact Nat.le_antisymm
  (K4
    aW bF bC center oz PI dM)
  (YS OD ajC)
lemma Dw
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d bF bC:ℕ) (τ ell:ℝ)
  (center :jg (∏ p∈S,p) bF)
  (aV:∀ p∈S,p.Prime)
  (tj:0≤ center.val)
  (vP:center.val≤1):
  (∃ p ∈ S,
    p ^ 2∣
     (bZ
       (∏ p∈S,p) bF bC center).1∧
    ∀ α : ℝ,
     cV
      S b n aR a d τ ell
      (bZ
        (∏ p∈S,p) bF bC center) α=0)∨
    ZD
     (bZ
       (∏ p∈S,p) bF bC center).1
     (∏ p∈S,p):=by
 let W:=∏ p∈S,p
 let wL:=bZ
  W bF bC center
 obtain ⟨AY,yJ,_⟩:=
  f7
   W bF bC center
 have hW:0<W:=
  ZL fun p hp=> (aV p hp).pos
 obtain i6 | aiF:=
  EO
   S b n aR a d bF τ ell wL aV
   AY (yJ.symm▸tj)
    (yJ.symm▸vP)
 · exact Or.inl i6
 · obtain ⟨pQ,afG,_,cP,
    abV⟩:=aiF
   right
   have abW:b6
     W pQ.1 pQ.2.1 pQ.2.2= center.val:=
    abV.trans yJ
   have bU:=
    jI
     W bF bC center pQ hW
     afG abW cP
   rw[bU]
   exact cP
lemma C7
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d:ℕ)
  (aV:∀ p∈S,p.Prime)
  (ha:a∣∏ p∈S,p)
  (_hd:d∣∏ p∈S,p)
  (e4:∀ p∈S,¬ p∣aR)
  (cP:¬ ZD a d):
  e5
   S b aR a d= ∅ :=by
 classical
 apply Yn.mp
 rintro ⟨bR,k8⟩
 obtain ⟨p,hp,hpa,hpd⟩:=
  VN.mp cP
 have QZ:p∣∏ q∈S,q:=dvd_trans hpa ha
 have oE:p∈S:=
  r7 hp aV QZ
 obtain ⟨DY,_,_,Jk,_,_,_,_,_,s9⟩:=
  (jN
    S b aR a d bR).mp k8
 have nS:bR.1=aR:=by
  simpa[Zo DY] using Jk
 have pL:
   Yx p (a*bR.2.1+bR.1)
    (2*d*bR.2.2):=
  (show Yx (∏ q∈S,q)
    (a *bR.2.1+bR.1)
      (2*d*bR.2.2) from s9).of_dvd QZ
 change (a*bR.2.1+bR.1) % p=
  (2*d*bR.2.2) % p at pL
 have ahJ:aR % p=0:=by
  rw[← nS]
  simpa[XK,Yj,
   XO hpa,
   XO hpd] using pL
 exact e4 p oE (Nat.dvd_of_mod_eq_zero ahJ)
lemma Er
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d aD:ℕ)
  (aV:∀ p∈S,p.Prime)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (e4:∀ p∈S,¬ p∣aR)
  (cP:¬ ZD a d):
  iz
   S b aR a d aD = ∅ :=by
 classical
 apply Yn.mp
 rintro ⟨bR,k8⟩
 have aaS:=
  r6
   S b aR a d aD bR aV k8
 rw [C7
  S b aR a d aV ha hd e4 cP]at aaS
 simp at aaS
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def lB
  (cw:ℕ) (lower :ℕ→ℕ)
  (a d n:ℕ) (τ ell:ℝ):ℂ:=
 ∑ aD ∈ ZM 1 (aE n),
  ((aY
    cw aD:ℝ):ℂ)*
    ∫ β in Zy
      (cQ lower n aD)
      (1 - cQ lower n aD),
     b8 a d n τ ell β
def lU
  (cw:ℕ) (lower :ℕ→ℕ)
  (a d n:ℕ) (τ ell:ℝ):ℂ:=
 ∑ aD ∈ ZM
   (c_ n^6+1) (aE n),
  ((aY
    cw aD:ℝ):ℂ)*
    ∫ β in Zy
      (cQ lower n aD)
      (1 - cQ lower n aD),
     b8 a d n τ ell β
lemma yP
  (cw:ℕ):
  Tendsto
   (fun n : ℕ=>
    ∑ aD ∈ ZM
     (c_ n^6+1)
     (aE n),
         ‖aY
          cw aD‖)
   atTop (nhds 0):=by
 have Ea:=
  jU cw
 have abX:
   Tendsto (fun n:ℕ=>c_ n^6+1)
    atTop atTop:=
  (tendsto_add_atTop_nat 1).comp
    ((tendsto_pow_atTop (by norm_num:(6:ℕ)≠0)).comp
      ju)
 have abY:
   Tendsto (fun n:ℕ=>aE n+1)
    atTop atTop:=
  (tendsto_add_atTop_nat 1).comp iE
 have jR:=Ea.hasSum.tendsto_sum_nat.comp abY
 have j5:=Ea.hasSum.tendsto_sum_nat.comp abX
 have Py :
   Tendsto
    (fun n : ℕ=>
     (∑ aD ∈ZC
       (aE n+1),
          ‖aY
           cw aD‖) -
     (∑ aD ∈ZC
       (c_ n^6+1),
          ‖aY
           cw aD‖))
    atTop (nhds 0):=by
  simpa using jR.sub j5
 refine WL ?_ Py
 filter_upwards
  [(tendsto_atTop.1 ju 1)] with n oq
 have dO:c_ n^6+1≤
   aE n+1:=by
  apply X6
  unfold aE
  exact Xd oq (by norm_num)
 have abk :
   Finset.Icc (c_ n^6+1)
     (aE n)=
    ZJ (c_ n^6+1)
     (aE n+1):=by
  ext aD
  simp g7 [ZK,Zv]
  omega
 rw[abk]
 exact (Xr
  (fun aD:ℕ=>
   ‖aY
    cw aD‖) dO).symm
lemma C8
  (cw:ℕ) (lower :ℕ→ℕ)
  (kP:∀ᶠ n:ℕ in atTop,lower n≤n)
  (a d:ℕ) (ha:0<a) (hd:0<d)
  (τ ell:ℝ):
  ∀ᶠ n : ℕ in atTop,
   ‖lU
    cw lower a d n τ ell‖ /(n:ℝ)^2≤
    ∑ aD ∈ ZM
     (c_ n^6+1)
     (aE n),
       ‖aY
        cw aD‖ :=by
 filter_upwards
  [eventually_gt_atTop (0:ℕ),
   (tendsto_atTop.1 ju 1),
   oT,
   kP] with n hn oq KG jR
 let F:=ZM
  (c_ n^6+1) (aE n)
 let term :ℕ→ℂ:= fun aD =>
  ((aY
    cw aD:ℝ):ℂ)*
    ∫ β in Zy
      (cQ lower n aD)
      (1 - cQ lower n aD),
     b8 a d n τ ell β
 have dO:0<aE n:=by
  unfold aE
  positivity
 have DS:(0:ℝ)<aE n:=by
  exact_mod_cast dO
 have E3 : ∀ aD∈F,
   ‖term aD‖ /(n:ℝ)^2≤
    ‖aY
     cw aD‖ :=by
  intro aD bU
  obtain ⟨akS,ajD⟩:=ZK.mp bU
  have gX:0<aD:=by omega
  have O1:=qV
   lower a d n aD τ ell ha hd hn gX
    dO KG jR
  have Qy:
    (aD:ℝ)/
        (aE n:ℝ)≤1:=by
   apply (Y4 DS).mpr
   norm_num
   exact_mod_cast ajD
  dsimp[term]
  rw[YN,Yk]
  calc
   ‖aY
        cw aD‖ *
        ‖∫ β in Zy
          (cQ lower n aD)
          (1 - cQ lower n aD),
         b8
          a d n τ ell β‖ /(n:ℝ)^2=
    ‖aY
        cw aD‖ *
        (‖∫ β in Zy
           (cQ lower n aD)
           (1 - cQ lower n aD),
          b8
           a d n τ ell β‖ /(n:ℝ)^2):=by ring
   _ ≤ ‖aY
        cw aD‖ *1:=
    mul_le_mul_of_nonneg_left (O1.trans Qy) (norm_nonneg _)
   _=_:=by simp
 change ‖∑ aD∈F,term aD‖ /(n:ℝ)^2≤_
 calc
  _ ≤(∑ aD∈F, ‖term aD‖)/(n:ℝ)^2:=
   div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
  _ = ∑ aD∈F,
    (‖term aD‖ /(n:ℝ)^2):=by
   rw[Yt]
  _ ≤ ∑ aD∈F,
   ‖aY
    cw aD‖ :=ZP E3
lemma BJ
  (cw:ℕ) (lower :ℕ→ℕ)
  (kP:∀ᶠ n:ℕ in atTop,lower n≤n)
  (a d:ℕ) (ha:0<a) (hd:0<d)
  (τ ell:ℝ):
  Tendsto
   (fun n:ℕ=>
    ‖lU
     cw lower a d n τ ell‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 exact Zq
  (Eventually.of_forall fun n=>by positivity)
  (C8
    cw lower kP a d ha hd τ ell)
  (yP
    cw)
lemma zD
  (cw:ℕ) (lower :ℕ→ℕ)
  (a d:ℕ) (τ ell:ℝ):
  ∀ᶠ n : ℕ in atTop,
   lB
     cw lower a d n τ ell=
    l7
      cw lower a d n τ ell+
     lU
      cw lower a d n τ ell:=by
 filter_upwards
  [(tendsto_atTop.1 ju 1)] with n oq
 have MG:c_ n^6≤
   aE n:=by
  unfold aE
  exact Xd oq (by norm_num)
 have abk :
   Finset.Icc 1 (aE n)=
    (Finset.Icc 1 (c_ n^6))∪
      (ZM (c_ n^6+1)
        (aE n)):=by
  ext aD
  simp g7 [ZK,WV]
  omega
 have BZ :
   Disjoint
    (ZM 1 (c_ n^6))
    (ZM (c_ n^6+1)
      (aE n)):=by
  apply XX.mpr
  intro aD i7 jS
  have alY:=(ZK.mp i7).2
  have akT:=(ZK.mp jS).1
  omega
 unfold lB
  l7 lU
 rw[abk,WT BZ]
lemma C9
  (cw:ℕ) (lower :ℕ→ℕ)
  (kP:∀ᶠ n:ℕ in atTop,lower n≤n)
  (a d:ℕ) (ha:0<a) (hd:0<d)
  (τ ell:ℝ):
  Tendsto
   (fun n:ℕ=>
    ‖lB
     cw lower a d n τ ell‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 have MG:=DU
  cw lower kP a d ha hd τ ell
 have qJ:=BJ
  cw lower kP a d ha hd τ ell
 have v7 :
   Tendsto
    (fun n :ℕ=>
     ‖l7
          cw lower a d n τ ell‖ /(n:ℝ)^2+
      ‖lU
          cw lower a d n τ ell‖ /(n:ℝ)^2)
    atTop (nhds 0):=by
  simpa using MG.add qJ
 refine Zq
  (Eventually.of_forall fun n=>by positivity) ?_ v7
 filter_upwards
  [zD
   cw lower a d τ ell] with n IG
 rw[IG]
 calc
  ‖l7
    cw lower a d n τ ell+
   lU
    cw lower a d n τ ell‖ /(n:ℝ)^2≤
   (‖l7
      cw lower a d n τ ell‖ +
     ‖lU
      cw lower a d n τ ell‖)/(n:ℝ)^2:=
   div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)
  _=_:=by ring
def kQ
  (cw:ℕ) (lower :ℕ→ℕ)
  (a d n:ℕ) (τ ell:ℝ):ℂ:=
 ∑ aD ∈ ZM 1 (aE n/2),
  ((aY
    cw aD:ℝ):ℂ)*
    ∫ β in Zy
      (cQ lower n (2*aD))
      (1 - cQ lower n (2*aD)),
     b8 a d n τ ell β
def kN
  (cw:ℕ) (lower :ℕ→ℕ)
  (a d n:ℕ) (τ ell:ℝ):ℂ:=
 ∑ aD ∈ ZM 1 (c_ n^6/2),
  ((aY
    cw aD:ℝ):ℂ)*
    ∫ β in Zy
      (cQ lower n (2*aD))
      (1 - cQ lower n (2*aD)),
     b8 a d n τ ell β
def kO
  (cw:ℕ) (lower :ℕ→ℕ)
  (a d n:ℕ) (τ ell:ℝ):ℂ:=
 ∑ aD ∈ ZM
   (c_ n^6/2+1)
   (aE n/2),
  ((aY
    cw aD:ℝ):ℂ)*
    ∫ β in Zy
      (cQ lower n (2*aD))
      (1 - cQ lower n (2*aD)),
     b8 a d n τ ell β
lemma Bc
  (cw:ℕ):
  Tendsto
   (fun n : ℕ=>
    ∑ aD ∈ ZM
     (c_ n^6/2+1)
     (aE n/2),
         ‖aY
          cw aD‖)
   atTop (nhds 0):=by
 have Ea:=
  jU cw
 have ajE:Tendsto (fun n:ℕ=>c_ n^6)
   atTop atTop:=
  (tendsto_pow_atTop (by norm_num:(6:ℕ)≠0)).comp
    ju
 have abX:
   Tendsto (fun n:ℕ=>c_ n^6/2+1)
    atTop atTop:=
  (tendsto_add_atTop_nat 1).comp
    (qo.comp ajE)
 have abY:
   Tendsto (fun n:ℕ=>aE n/2+1)
    atTop atTop:=
  (tendsto_add_atTop_nat 1).comp
    (qo.comp
      iE)
 have jR:=Ea.hasSum.tendsto_sum_nat.comp abY
 have j5:=Ea.hasSum.tendsto_sum_nat.comp abX
 have Py :
   Tendsto
    (fun n : ℕ=>
     (∑ aD ∈ZC
       (aE n/2+1),
          ‖aY
           cw aD‖) -
     (∑ aD ∈ZC
       (c_ n^6/2+1),
          ‖aY
           cw aD‖))
    atTop (nhds 0):=by
  simpa using jR.sub j5
 refine WL ?_ Py
 filter_upwards
  [(tendsto_atTop.1 ju 1)] with n oq
 have Ry:c_ n^6≤
   aE n:=by
  unfold aE
  exact Xd oq (by norm_num)
 have dO:c_ n^6/2+1≤
   aE n/2+1:=by
  exact X6 (Tm Ry) 1
 have abk :
   Finset.Icc (c_ n^6/2+1)
     (aE n/2)=
    ZJ (c_ n^6/2+1)
     (aE n/2+1):=by
  ext aD
  simp g7 [ZK,Zv]
  omega
 rw[abk]
 exact (Xr
  (fun aD:ℕ=>
   ‖aY
    cw aD‖) dO).symm
lemma BK
  (cw:ℕ) (lower :ℕ→ℕ)
  (kP:∀ᶠ n:ℕ in atTop,lower n≤n)
  (a d:ℕ) (ha:0<a) (hd:0<d)
  (τ ell:ℝ):
  ∀ᶠ n : ℕ in atTop,
   ‖kN
    cw lower a d n τ ell‖ /(n:ℝ)^2≤
    (1 / (c_ n:ℝ)^6)*
      ∑' aD:ℕ,
       ‖aY
        cw aD‖ :=by
 have Ea:=
  jU cw
 filter_upwards
  [qN
   lower kP a d ha hd τ ell] with n MG
 let F:=ZM 1 (c_ n^6/2)
 let FK:ℝ:=1/(c_ n:ℝ)^6
 let term :ℕ→ℂ:= fun aD =>
  ((aY
    cw aD:ℝ):ℂ)*
    ∫ β in Zy
      (cQ lower n (2*aD))
      (1 - cQ lower n (2*aD)),
     b8 a d n τ ell β
 have E3 : ∀ aD∈F,
   ‖term aD‖ /(n:ℝ)^2≤
    FK * ‖aY
     cw aD‖ :=by
  intro aD bU
  obtain ⟨gX,KI⟩:=ZK.mp bU
  have aaO:2*aD ≤ c_ n^6:=by
   have h:=
    (Zt (by norm_num:0< (2:ℕ))).mp KI
   omega
  have O1:=MG (2*aD) (by omega) aaO
  dsimp[term,FK]
  rw[YN,Yk]
  calc
   ‖aY
        cw aD‖ *
        ‖∫ β in Zy
          (cQ
            lower n (2*aD))
          (1 - cQ
            lower n (2*aD)),
         b8
          a d n τ ell β‖ /(n:ℝ)^2=
    ‖aY
        cw aD‖ *
        (‖∫ β in Zy
           (cQ
             lower n (2*aD))
           (1 - cQ
             lower n (2*aD)),
          b8
           a d n τ ell β‖ /(n:ℝ)^2):=by ring
   _ ≤ ‖aY
        cw aD‖ *
         (1/(c_ n:ℝ)^6):=
    mul_le_mul_of_nonneg_left O1 (norm_nonneg _)
   _ =_:=by
    rw[Yq]
    ring
 have R5 :
   (∑ aD ∈F,
     ‖aY
      cw aD‖)≤
     ∑' aD:ℕ,
      ‖aY
       cw aD‖ :=
  Ea.sum_le_tsum F (fun _ _=>norm_nonneg _)
 change ‖∑ aD∈F,term aD‖ /(n:ℝ)^2≤
  FK*_
 calc
  _ ≤(∑ aD∈F, ‖term aD‖)/(n:ℝ)^2:=
   div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
  _ = ∑ aD∈F,
    (‖term aD‖ /(n:ℝ)^2):=by
   rw[Yt]
  _ ≤ ∑ aD∈F,
   FK * ‖aY
    cw aD‖ :=ZP E3
  _ = FK *∑ aD∈F,
    ‖aY
     cw aD‖ :=by
   rw[Zk]
  _ ≤ FK *∑' aD:ℕ,
    ‖aY
     cw aD‖ :=
   mul_le_mul_of_nonneg_left R5 (by dsimp[FK]; positivity)
lemma z8
  (cw:ℕ) (lower :ℕ→ℕ)
  (kP:∀ᶠ n:ℕ in atTop,lower n≤n)
  (a d:ℕ) (ha:0<a) (hd:0<d)
  (τ ell:ℝ):
  Tendsto
   (fun n:ℕ=>
    ‖kN
     cw lower a d n τ ell‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 have sO :
   Tendsto
    (fun n : ℕ=>
     (1 / (c_ n:ℝ)^6)*
       ∑' aD:ℕ,
          ‖aY
           cw aD‖)
    atTop (nhds 0):=by
  simpa using
   r4.mul_const
    (∑' aD:ℕ,
     ‖aY
      cw aD‖)
 exact Zq
  (Eventually.of_forall fun n=>by positivity)
  (BK
    cw lower kP a d ha hd τ ell)
  sO
lemma BL
  (cw:ℕ) (lower :ℕ→ℕ)
  (kP:∀ᶠ n:ℕ in atTop,lower n≤n)
  (a d:ℕ) (ha:0<a) (hd:0<d)
  (τ ell:ℝ):
  ∀ᶠ n : ℕ in atTop,
   ‖kO
    cw lower a d n τ ell‖ /(n:ℝ)^2≤
    ∑ aD ∈ ZM
     (c_ n^6/2+1)
     (aE n/2),
       ‖aY
        cw aD‖ :=by
 filter_upwards
  [eventually_gt_atTop (0:ℕ),
   (tendsto_atTop.1 ju 1),
   oT,
   kP] with n hn oq KG jR
 let F:=ZM
  (c_ n^6/2+1)
  (aE n/2)
 let term :ℕ→ℂ:= fun aD =>
  ((aY
    cw aD:ℝ):ℂ)*
    ∫ β in Zy
      (cQ lower n (2*aD))
      (1 - cQ lower n (2*aD)),
     b8 a d n τ ell β
 have dO:0<aE n:=by
  unfold aE
  positivity
 have DS:(0:ℝ)<aE n:=by
  exact_mod_cast dO
 have E3 : ∀ aD∈F,
   ‖term aD‖ /(n:ℝ)^2≤
    ‖aY
     cw aD‖ :=by
  intro aD bU
  obtain ⟨akS,ajD⟩:=ZK.mp bU
  have gX:0<aD:=by omega
  have aaO:2*aD ≤aE n:=by
   have h:=
    (Zt (by norm_num:0< (2:ℕ))).mp ajD
   omega
  have O1:=qV
   lower a d n (2*aD) τ ell ha hd hn (by omega)
    dO KG jR
  have Qy:
    ((2*aD:ℕ):ℝ)/
        (aE n:ℝ)≤1:=by
   apply (Y4 DS).mpr
   norm_num
   exact_mod_cast aaO
  dsimp[term]
  rw[YN,Yk]
  calc
   ‖aY
        cw aD‖ *
        ‖∫ β in Zy
          (cQ
            lower n (2*aD))
          (1 - cQ
            lower n (2*aD)),
         b8
          a d n τ ell β‖ /(n:ℝ)^2=
    ‖aY
        cw aD‖ *
        (‖∫ β in Zy
           (cQ
             lower n (2*aD))
           (1 - cQ
             lower n (2*aD)),
          b8
           a d n τ ell β‖ /(n:ℝ)^2):=by ring
   _ ≤ ‖aY
        cw aD‖ *1:=
    mul_le_mul_of_nonneg_left (O1.trans Qy) (norm_nonneg _)
   _=_:=by simp
 change ‖∑ aD∈F,term aD‖ /(n:ℝ)^2≤_
 calc
  _ ≤(∑ aD∈F, ‖term aD‖)/(n:ℝ)^2:=
   div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
  _ = ∑ aD∈F,
    (‖term aD‖ /(n:ℝ)^2):=by
   rw[Yt]
  _ ≤ ∑ aD∈F,
   ‖aY
    cw aD‖ :=ZP E3
lemma z9
  (cw:ℕ) (lower :ℕ→ℕ)
  (kP:∀ᶠ n:ℕ in atTop,lower n≤n)
  (a d:ℕ) (ha:0<a) (hd:0<d)
  (τ ell:ℝ):
  Tendsto
   (fun n:ℕ=>
    ‖kO
     cw lower a d n τ ell‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 exact Zq
  (Eventually.of_forall fun n=>by positivity)
  (BL
    cw lower kP a d ha hd τ ell)
  (Bc
    cw)
lemma xB
  (cw:ℕ) (lower :ℕ→ℕ)
  (a d:ℕ) (τ ell:ℝ):
  ∀ᶠ n : ℕ in atTop,
   kQ
     cw lower a d n τ ell=
    kN
      cw lower a d n τ ell+
     kO
      cw lower a d n τ ell:=by
 filter_upwards
  [(tendsto_atTop.1 ju 1)] with n oq
 have Ry:c_ n^6≤
   aE n:=by
  unfold aE
  exact Xd oq (by norm_num)
 have MG:c_ n^6/2≤
  aE n/2:=Tm Ry
 have abk :
   Finset.Icc 1 (aE n/2)=
    (Finset.Icc 1 (c_ n^6/2))∪
      (ZM (c_ n^6/2+1)
        (aE n/2)):=by
  ext aD
  simp g7 [ZK,WV]
  omega
 have BZ :
   Disjoint
    (ZM 1 (c_ n^6/2))
    (ZM (c_ n^6/2+1)
      (aE n/2)):=by
  apply XX.mpr
  intro aD i7 jS
  have alY:=(ZK.mp i7).2
  have akT:=(ZK.mp jS).1
  omega
 unfold kQ
  kN
  kO
 rw[abk,WT BZ]
lemma BT
  (cw:ℕ) (lower :ℕ→ℕ)
  (kP:∀ᶠ n:ℕ in atTop,lower n≤n)
  (a d:ℕ) (ha:0<a) (hd:0<d)
  (τ ell:ℝ):
  Tendsto
   (fun n:ℕ=>
    ‖kQ
     cw lower a d n τ ell‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 have MG:=
  z8
   cw lower kP a d ha hd τ ell
 have qJ:=
  z9
   cw lower kP a d ha hd τ ell
 have v7 :
   Tendsto
    (fun n :ℕ=>
     ‖kN
          cw lower a d n τ ell‖ /(n:ℝ)^2+
      ‖kO
          cw lower a d n τ ell‖ /(n:ℝ)^2)
    atTop (nhds 0):=by
  simpa using MG.add qJ
 refine Zq
  (Eventually.of_forall fun n=>by positivity) ?_ v7
 filter_upwards
  [xB
   cw lower a d τ ell] with n IG
 rw[IG]
 calc
  ‖kN
    cw lower a d n τ ell+
   kO
    cw lower a d n τ ell‖ /(n:ℝ)^2≤
   (‖kN
      cw lower a d n τ ell‖ +
     ‖kO
      cw lower a d n τ ell‖)/(n:ℝ)^2:=
   div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)
  _=_:=by ring
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
lemma mJ
  (S:Finset ℕ)
  (aD jf left right a d:ℕ)
  (aP dH:ℤ)
  (bU:0<aD)
  (aV:∀ p∈S,p.Prime):
  jr
    (aF S aD)
    jf left right a d
    (gC S
      (aD,aP,dH))=
   dL jf left right a d
    ((aP:ℝ)/ aD -
      (dH:ℝ)/(((∏ p∈S,p):ℕ):ℝ)):=by
 have dM:=tK
  S aD aP dH 0 bU aV
 simp g7 [X0,add_zero,zero_mul]at dM
 unfold jr
  dL
 rw[dM]
 unfold gC
 dsimp
 congr 2<;>congr 1<;>ring
lemma F8
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d aD:ℕ)
  (aP:ℕ)
  (bU:0<aD)
  (aV:∀ p∈S,p.Prime):
  (∑ dH ∈ ZC (∏ p∈S,p),
    c7 S b aR a d
     (aD,(aP:ℤ),(dH:ℤ)))=
    (((∏ p ∈ S,p):ℕ):ℂ)*
      (∑ bR ∈ iz
        S b aR a d aD,
         dL
          bR.1 bR.2.1 bR.2.2 a d
           ((aP:ℝ)/ aD))*
        (1 /((aF
          S aD).totient:ℂ))^3:=by
 classical
 have k_:=
  qB
   S b aR a d aD (aP:ℤ) 0
   (fun _=> (1:ℂ)) aV
 simp g7 [Zw,X0,add_zero,
  one_mul]at k_
 change
  (∑ dH ∈ ZC (∏ p∈S,p),
    (∑ bR ∈ cO
      S b aR a d aD,
       jr
        (aF S aD)
        bR.1 bR.2.1 bR.2.2 a d
        (gC S
          (aD,(aP:ℤ),(dH:ℤ))))*
       (1 /((aF
         S aD).totient:ℂ))^3)=_
 simp_rw[mJ
  S aD _ _ _ a d _ _ bU aV]
 simp g7 [Zw]
 rw[← Z1]
 rw[show
  (cO
       S b aR a d aD).filter
       (fun bR=>
         (a *bR.2.1+bR.1) % (∏ p∈S,p)=
           (2*d*bR.2.2) % (∏ p∈S,p))=
       iz
         S b aR a d aD by rfl]at k_
 have ads (bR:ℕ×ℕ×ℕ):
   GoldbachChain.e
       (((iw
         bR.1 bR.2.1 bR.2.2 a d:ℝ)*
          aP)/ aD)=
       dL
         bR.1 bR.2.1 bR.2.2 a d
          ((aP:ℝ)/ aD):=by
  rw[kZ]
  congr 1
  ring
 simp_rw[ads]at k_
 rw[k_]
lemma Nt
  (jf left right a d:ℕ) (center :ℝ) (pZ:ℤ):
  dL
    jf left right a d (center+(pZ:ℝ))=
   dL
    jf left right a d center :=by
 rw [kZ,
  kZ]
 have aiG :
   (iw
      jf left right a d:ℝ)*(center+(pZ:ℝ))=
     (iw
       jf left right a d:ℝ)*center+
       ((iw
         jf left right a d*pZ:ℤ):ℝ):=by
  push_cast
  ring
 rw [aiG, ← GoldbachChain.LW,
  GoldbachChain.MinorArc.aaU,mul_one]
lemma qZ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d:ℕ)
  (bY oz:f5)
  (pZ:ℤ)
  (bU:bY.1= oz.1)
  (gX:0<bY.1)
  (aV:∀ p∈S,p.Prime)
  (dM :b6 (∏ p∈S,p)
    bY.1 bY.2.1 bY.2.2=
   b6 (∏ p∈S,p)
    oz.1 oz.2.1 oz.2.2+(pZ:ℝ)):
  c7 S b aR a d bY=
   c7 S b aR a d oz:=by
 rcases bY with ⟨aD,aP,dH⟩
 rcases oz with ⟨acH,aaT,ady⟩
 dsimp at bU gX dM⊢
 subst acH
 unfold c7
 dsimp
 apply congrArg
  (fun n7:ℂ=>n7*
   (1 /((aF
     S aD).totient:ℂ))^3)
 apply ZG rfl
 intro bR k8
 rw [mJ
  S aD bR.1 bR.2.1 bR.2.2 a d
   aP dH gX aV,
  mJ
   S aD bR.1 bR.2.1 bR.2.2 a d
       aaT ady gX aV]
 have q5 :
   (aP : ℝ)/ aD -
        (dH:ℝ)/(((∏ p∈S,p):ℕ):ℝ)=
       ((aaT:ℝ)/ aD -
         (ady:ℝ)/(((∏ p∈S,p):ℕ):ℝ))+
           (pZ:ℝ):=by
  simpa[b6] using dM
 rw[q5,Nt]
lemma GK
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d bF bC:ℕ)
  (r9 wM:jg
   (∏ p∈S,p) bF)
  (aV:∀ p∈S,p.Prime)
  (dO:0<bF)
  (i6:r9.val=0)
  (nF:wM.val=1):
  c7 S b aR a d
    (bZ
      (∏ p∈S,p) bF bC r9)=
   c7 S b aR a d
    (bZ
      (∏ p∈S,p) bF bC wM):=by
 let W:ℕ:=∏ p∈S,p
 have hW:0<W:=
  ZL fun p hp=> (aV p hp).pos
 let K5:=bZ
  W bF bC r9
 let Qg:=bZ
  W bF bC wM
 have acI:K5.1=1:=by
  apply jI
   W bF bC r9 (1,(0:ℤ),(0:ℤ)) hW
  · exact nV W bF hW dO
  · simp[b6,i6]
  · simp
 have QW:Qg.1=1:=by
  apply jI
   W bF bC wM (1,(1:ℤ),(0:ℤ)) hW
  · exact tQ W bF hW dO
  · simp[b6,nF]
  · simp
 apply qZ
  S b aR a d K5 Qg (-1)
 · exact acI.trans QW.symm
 · omega
 · exact aV
 · rw [(f7
    W bF bC r9).2.1,
    (f7
      W bF bC wM).2.1,
    i6,nF]
   norm_num
lemma qP
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d aD:ℕ)
  (bU:0<aD)
  (aV:∀ p∈S,p.Prime):
  (∑ aP ∈ (ZC aD).filter
     (fun aP=>ZQ aP aD =1),
    ∑ dH ∈ZC (∏ p∈S,p),
     c7 S b aR a d
      (aD,(aP:ℤ),(dH:ℤ)))=
    (∑ aP ∈ (ZC aD).filter
       (fun aP=>ZQ aP aD =1),
      ∑ dH ∈ ZC (∏ p∈S,p),
       ∑ bR ∈ cO
         S b aR a d aD,
        dL
         bR.1 bR.2.1 bR.2.2 a d
          ((aP:ℝ)/ aD -
            (dH:ℝ)/(((∏ p∈S,p):ℕ):ℝ)))/
      (ZT (aF
        S aD):ℂ)^3:=by
 unfold c7
 simp_rw[mJ
  S aD _ _ _ a d _ _ bU aV]
 simp g7 [Zw]
 simp_rw[← Z1]
 simp[div_eq_mul_inv]
lemma Io
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d bT:ℕ)
  (aV:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (had:ZD a d)
  (jP:aR< ∏ p∈S,p)
  (e4:∀ p∈S,¬ p∣aR)
  (hb:∀ p∈S,¬ p∣b p)
  (gd:0<bT)
  (cP:ZD (∏ p∈S,p) bT)
  (s5:ZD bT (2*a*d)):
  (∑ aP ∈(ZC bT).filter
     (fun aP=>ZQ aP bT=1),
    ∑ dH ∈ZC (∏ p∈S,p),
     c7 S b aR a d
      (bT,(aP:ℤ),(dH:ℤ)))=
    (((a :ℂ)*d*
      (cD S aR b a d:ℂ))/
       (ZT (∏ p∈S,p):ℂ))*
      ((ZF bT:ℂ)/
        (ZT bT:ℂ)^2):=by
 rw [qP
  S b aR a d bT gd (fun p hp=> (aV p hp).1)]
 exact Dv
  S b aR a d bT aV ha hd had
   jP e4 hb gd cP s5
lemma EY
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d bT:ℕ)
  (aV:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (had:ZD a d)
  (jP:aR< ∏ p∈S,p)
  (e4:∀ p∈S,¬ p∣aR)
  (hb:∀ p∈S,¬ p∣b p)
  (gd:0<bT)
  (vF:ZD 2 bT)
  (cP:ZD (∏ p∈S,p) bT)
  (s5:ZD bT (2*a*d)):
  (∑ aP ∈(ZC (2*bT)).filter
     (fun aP=>ZQ aP (2*bT)=1),
    ∑ dH ∈ZC (∏ p∈S,p),
     c7 S b aR a d
      (2*bT,(aP:ℤ),(dH:ℤ)))=
    (((a :ℂ)*d*
      (cD S aR b a d:ℂ))/
       (ZT (∏ p∈S,p):ℂ))*
      ((ZF bT:ℂ)/
        (ZT bT:ℂ)^2):=by
 rw [qP
  S b aR a d (2*bT) (by omega)
   (fun p hp=> (aV p hp).1)]
 exact A9
  S b aR a d bT aV ha hd had
   jP e4 hb gd vF cP s5
def fG
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d aD bC:ℕ)
  (τ ell:ℝ):ℂ:=
 ∑ aP ∈ (ZC aD).filter
   (fun aP=>ZQ aP aD =1),
  ∑ dH ∈ ZC (∏ p∈S,p),
   ∫ α in dN
     (∏ p∈S,p) bC aD aP dH,
    cV
     S b n aR a d τ ell
      (aD,(aP:ℤ),(dH:ℤ)) α
def gG
  (a d n aD bC:ℕ)
  (τ ell:ℝ):ℂ:=
 ∫ β in Zy
   (1/((aD:ℝ)*((bC:ℝ)+1)))
   (1 - 1/((aD:ℝ)*((bC:ℝ)+1))),
  b8 a d n τ ell β
lemma jF
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d aD bC:ℕ)
  (τ ell:ℝ)
  (bU:0<aD)
  (k9:0<bC):
  fG
    S b n aR a d aD bC τ ell=
   (∑ aP ∈ (ZC aD).filter
      (fun aP=>ZQ aP aD =1),
     ∑ dH ∈ZC (∏ p∈S,p),
      c7 S b aR a d
       (aD,(aP:ℤ),(dH:ℤ)))*
     (((dQ
       (c5 a n)
       (cT d n)
       (dG τ ell n)
       a (2 *d)).card:ℂ) -
         gG
          a d n aD bC τ ell):=by
 unfold fG
 calc
  (∑ aP ∈ (ZC aD).filter
     (fun aP=>ZQ aP aD =1),
    ∑ dH ∈ ZC (∏ p∈S,p),
     ∫ α in dN
       (∏ p∈S,p) bC aD aP dH,
      cV
       S b n aR a d τ ell
        (aD,(aP:ℤ),(dH:ℤ)) α)=
    ∑ aP ∈ (ZC aD).filter
      (fun aP=>ZQ aP aD =1),
     ∑ dH ∈ ZC (∏ p∈S,p),
      c7 S b aR a d
       (aD,(aP:ℤ),(dH:ℤ))*
       (((dQ
         (c5 a n)
         (cT d n)
         (dG τ ell n)
         a (2*d)).card:ℂ) -
         gG
           a d n aD bC τ ell):=by
    apply ZG rfl
    intro aP f4
    apply ZG rfl
    intro dH pU
    simpa [lG,
     gG] using
      zC
          S b n aR a d bC τ ell
           (aD,(aP:ℤ),(dH:ℤ))
             bU k9
  _ =_:=by
    simp_rw[← Z1]
lemma vZ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d bF bC:ℕ)
  (τ ell:ℝ)
  (r9 wM:jg
   (∏ p∈S,p) bF)
  (aV:∀ p∈S,p.Prime)
  (dO:0<bF)
  (k9:0<bC)
  (i6:r9.val=0)
  (nF:wM.val=1):
  (∫ α in ZR (0:ℝ) 1∩
     cI (∏ p∈S,p) bC
      (aZ (∏ p∈S,p) bF)
          r9.val,
    cV
     S b n aR a d τ ell
      (bZ
          (∏ p∈S,p) bF bC r9) α)+
  (∫ α in ZR (0:ℝ) 1∩
     cI (∏ p∈S,p) bC
      (aZ (∏ p∈S,p) bF)
          wM.val,
    cV
     S b n aR a d τ ell
      (bZ
          (∏ p∈S,p) bF bC wM) α)=
    c7 S b aR a d
     (bZ
       (∏ p∈S,p) bF bC r9)*
     (((dQ
       (c5 a n)
       (cT d n)
       (dG τ ell n)
       a (2*d)).card:ℂ) -
       gG
          a d n 1 bC τ ell):=by
 let W:ℕ:=∏ p∈S,p
 let K5:=bZ
  W bF bC r9
 let Qg:=bZ
  W bF bC wM
 let AH:= c7
  S b aR a d K5
 let eo:ℝ:=1/((bC:ℝ)+1)
 let smooth:=b8 a d n τ ell
 have hW:0<W:=
  ZL fun p hp=> (aV p hp).pos
 have s5:c7
   S b aR a d K5=
   c7
    S b aR a d Qg:=
  GK
   S b aR a d bF bC r9 wM
    aV dO i6 nF
 have ahK (α:ℝ):
   cV
    S b n aR a d τ ell K5 α=
    AH*smooth α:=by
  rw [oa,
   (f7
     W bF bC r9).2.1,
   i6]
  simp[AH,smooth]
 have aiH (α:ℝ):
   cV
    S b n aR a d τ ell Qg α=
    AH*smooth α:=by
  rw [oa,
   (f7
     W bF bC wM).2.1,
   nF, ← s5]
  have OJ:=
   qG a d n τ ell
    (α - 1)
  have pU:smooth (α - 1)=smooth α:=by
   simpa[smooth] using OJ.symm
  change AH*smooth (α - 1)=AH*smooth α
  rw[pU]
 have sK:0≤eo:=by
  dsimp[eo]
  positivity
 have adg:eo<1:=by
  dsimp[eo]
  apply (Ve (by positivity:
   (0:ℝ)< (bC:ℝ)+1)).mpr
  have gX:(0:ℝ)<bC:=by
   exact_mod_cast k9
  linarith
 have oO:2*eo≤1:=by
  calc
   2 *eo=2/((bC:ℝ)+1):=by
    dsimp[eo]
    ring
   _ ≤ 1:=by
    apply (UQ (by positivity)).mpr
    have gX:(1:ℝ)≤bC:=by
     exact_mod_cast k9
    linarith
 rw [i6,nF,
  o3
   W bF bC hW dO,
  pO
   W bF bC hW dO]
 change
  (∫ α in ZR (0:ℝ) 1∩
    Metric.closedBall (0:ℝ) eo,
     cV
      S b n aR a d τ ell K5 α)+
  (∫ α in ZR (0:ℝ) 1∩
    Metric.closedBall (1:ℝ) eo,
     cV
      S b n aR a d τ ell Qg α)=_
 calc
  _ =
   (∫ α in ZR (0:ℝ) 1∩
     ZO (0:ℝ) eo,
      AH*smooth α)+
   (∫ α in ZR (0:ℝ) 1∩
     ZO (1:ℝ) eo,
      AH*smooth α):=by
   congr 1
   · apply setIntegral_congr_fun
      (measurableSet_Ioc.inter Ym.measurableSet)
     intro α oK
     exact ahK α
   · apply setIntegral_congr_fun
      (measurableSet_Ioc.inter Ym.measurableSet)
     intro α oK
     exact aiH α
  _ = AH *
    ((∫ α in ZR (0:ℝ) 1∩
           ZO (0:ℝ) eo,smooth α)+
      (∫ α in ZR (0:ℝ) 1∩
           ZO (1:ℝ) eo,smooth α)):=by
   rw [Yd,
    Yd]
   ring
  _ = AH*
    (∫ α in Zy (-eo) eo,smooth α):=by
   rw [BG
    a d n τ ell eo sK adg]
  _ = _:=by
   rw [k3
    a d n τ ell eo sK oO]
   simp[AH,K5,W,eo,
    gG]
lemma BU
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d bT bC:ℕ)
  (τ ell:ℝ)
  (aV:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (had:ZD a d)
  (jP:aR< ∏ p∈S,p)
  (e4:∀ p∈S,¬ p∣aR)
  (hb:∀ p∈S,¬ p∣b p)
  (gd:0<bT)
  (cP:ZD (∏ p∈S,p) bT)
  (s5:ZD bT (2*a*d))
  (k9:0<bC):
  fG
    S b n aR a d bT bC τ ell=
   ((((a : ℂ)*d*
     (cD S aR b a d:ℂ))/
      (ZT (∏ p∈S,p):ℂ))*
     ((ZF bT:ℂ)/
       (ZT bT:ℂ)^2))*
     (((dQ
       (c5 a n)
       (cT d n)
       (dG τ ell n)
       a (2 *d)).card:ℂ) -
         gG
          a d n bT bC τ ell):=by
 rw [jF
  S b n aR a d bT bC τ ell gd k9,
  Io
   S b aR a d bT aV ha hd had
    jP e4 hb gd cP s5]
lemma zE
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d bT bC:ℕ)
  (τ ell:ℝ)
  (aV:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (had:ZD a d)
  (jP:aR< ∏ p∈S,p)
  (e4:∀ p∈S,¬ p∣aR)
  (hb:∀ p∈S,¬ p∣b p)
  (gd:0<bT)
  (vF:ZD 2 bT)
  (cP:ZD (∏ p∈S,p) bT)
  (s5:ZD bT (2*a*d))
  (k9:0<bC):
  fG
    S b n aR a d (2*bT) bC τ ell=
   ((((a : ℂ)*d*
     (cD S aR b a d:ℂ))/
      (ZT (∏ p∈S,p):ℂ))*
     ((ZF bT:ℂ)/
       (ZT bT:ℂ)^2))*
     (((dQ
       (c5 a n)
       (cT d n)
       (dG τ ell n)
       a (2 *d)).card:ℂ) -
         gG
          a d n (2*bT) bC τ ell):=by
 rw [jF
  S b n aR a d (2*bT) bC τ ell (by omega) k9,
  EY
   S b aR a d bT aV ha hd had
    jP e4 hb gd vF cP s5]
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
lemma Kp
  (left center kd:Finset ℕ) (a c:ℕ):
  (dQ left center kd a c).card≤
    left.card*center.card:=by
 classical
 calc
  (dQ left center kd a c).card≤
     (left.product center).card:=by
    apply Vk
     (fun bR:ℕ×(ℕ×ℕ)=> (bR.1,bR.2.1))
    · intro bR k8
      obtain ⟨jY,_⟩:=
       ZB.mp (YD.mp k8)
      obtain ⟨i7,aeR⟩:=ZH.mp jY
      exact YD.mpr
       (ZH.mpr
         ⟨i7,(ZH.mp aeR).1⟩)
    · intro first kB jh kD n3
      obtain ⟨_,ad4⟩:=
       ZB.mp (YD.mp kB)
      obtain ⟨_,ajV⟩:=
       ZB.mp (YD.mp kD)
      have i7:first.1=jh.1:=
       congrArg (fun pair :ℕ×ℕ=>pair.1) n3
      have dM:first.2.1=jh.2.1:=
       congrArg (fun pair :ℕ×ℕ=>pair.2) n3
      rw[i7,dM]at ad4
      have nS:first.2.2=jh.2.2:=by omega
      exact XQ i7 (XQ dM nS)
  _=_:=Wq _ _
lemma Gw
  (a d n:ℕ) (τ ell:ℝ):
  (dQ
    (c5 a n)
    (cT d n)
    (dG τ ell n)
    a (2*d)).card≤n^2:=by
 have i7:
   (c5 a n).card≤n:=by
  simpa[c5] using
   XT n (2*a)
 have jS:
   (cT d n).card≤n:=by
  simpa[cT] using
   XT n (4*d)
 calc
  _ ≤ (c5 a n).card*
    (cT d n).card:=
   Kp _ _ _ _ _
  _≤n*n:=Nat.mul_le_mul i7 jS
  _=n^2:=(pow_two n).symm
def lY
  (S:Finset ℕ) (b:ℕ→ℕ) (aR:ℕ):ℝ:=
 ∑ a ∈ (∏ p∈S,p).divisors,
  ∑ d ∈(∏ p∈S,p).divisors,
   cD S aR b a d*
    (a:ℝ)*d
lemma EZ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR:ℕ) (τ ell:ℝ):
  fO S b n aR τ ell≤
   lY S b aR*
    (n:ℝ)^2:=by
 unfold fO
  lY
 simp_rw[Z1]
 apply ZP
 intro a ha
 apply ZP
 intro d hd
 have vE:
   ((dQ
       (c5 a n)
       (cT d n)
       (dG τ ell n)
       a (2*d)).card:ℝ)≤(n:ℝ)^2:=by
  exact_mod_cast Gw
   a d n τ ell
 have vG:
   0 ≤ cD S aR b a d*
       (a:ℝ)*d:=by
  exact mul_nonneg
   (mul_nonneg
     (oD S aR b a d)
     (by positivity)) (by positivity)
 exact mul_le_mul_of_nonneg_left vE vG
lemma GO
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR:ℕ) (τ ell:ℝ):
  0 ≤fO
   S b n aR τ ell:=by
 unfold fO
 apply XU
 intro a ha
 apply XU
 intro d hd
 have Qc:= oD
  S aR b a d
 positivity
def gO
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR:ℕ) (τ ell:ℝ):ℝ:=
 j9
   (2*(∏ p∈S,p)) (aE n)*
  (fO
    S b n aR τ ell/
    (((∏ p∈S,p).totient:ℕ):ℝ))
lemma Cr
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR:ℕ) (τ ell:ℝ):
  gO S b n aR τ ell -
    jE S b n aR τ ell=
   (j9
      (2*(∏ p∈S,p)) (aE n) -
     2 *g8
      (2*(∏ p∈S,p)) (aE n))*
     (fO
       S b n aR τ ell/
       (((∏ p∈S,p).totient:ℕ):ℝ)):=by
 unfold gO
  jE
  m8
  g8
 ring
lemma Et
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR:ℕ) (τ ell:ℝ)
  (hn:0<n):
  |gO S b n aR τ ell -
    jE S b n aR τ ell| /
    (n:ℝ)^2≤
   |j9
     (2*(∏ p∈S,p)) (aE n) -
    2 *g8
     (2*(∏ p∈S,p)) (aE n)| *
    (lY S b aR/
      (((∏ p∈S,p).totient:ℕ):ℝ)):=by
 let mass:= fO
  S b n aR τ ell
 let bound:=lY S b aR
 let phi:ℝ:=(((∏ p∈S,p).totient:ℕ):ℝ)
 let Rh :=j9
  (2 * (∏ p∈S,p)) (aE n) -
    2 *g8
     (2*(∏ p∈S,p)) (aE n)
 have Ru:(0:ℝ)<n:=by exact_mod_cast hn
 have R5:0≤ mass:=
  GO
   S b n aR τ ell
 have oX:mass /(n:ℝ)^2≤bound:=
  (div_le_iff₀ (UK Ru)).mpr
    (EZ
      S b n aR τ ell)
 have aaF:mass /(n:ℝ)^2/phi≤bound/phi:=
  div_le_div_of_nonneg_right oX (by dsimp[phi]; positivity)
 rw[Cr]
 change |Rh*(mass /phi)| /(n:ℝ)^2≤
  |Rh| *(bound/phi)
 rw[abs_mul,abs_of_nonneg (div_nonneg R5 (by dsimp[phi]; positivity))]
 calc
  |Rh| *(mass /phi)/(n:ℝ)^2=
   |Rh| *(mass /(n:ℝ)^2/phi):=by ring
  _≤_:=mul_le_mul_of_nonneg_left aaF (abs_nonneg _)
lemma sD
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR:ℕ) (τ ell:ℝ):
  Tendsto
   (fun n :ℕ=>
    |gO S b n aR τ ell -
     jE S b n aR τ ell| /
         (n:ℝ)^2)
   atTop (nhds 0):=by
 have afH:=
  zB
   (2*(∏ p∈S,p))
 have aiI :
   Tendsto
    (fun n : ℕ=>
     |j9
      (2 * (∏ p∈S,p)) (aE n) -
          2 *g8
           (2*(∏ p∈S,p)) (aE n)|)
    atTop (nhds 0):=by
  simpa using afH.abs
 have sO:=aiI.mul_const
  (lY S b aR/
    (((∏ p∈S,p).totient:ℕ):ℝ))
 apply Zq
  (Zl fun n=>by positivity)
  _ (by simpa using sO)
 filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
 exact Et
  S b n aR τ ell hn
def n6 : Prop :=
 ∀ (S : Finset ℕ) (b:ℕ→ℕ) (J:ℕ) (τ ell:ℝ),
  (∀ p∈S,p.Prime∧3<p∧J<p∧b p % p≠0)→
  0 < τ → 0 < ell→τ+ell< (1:ℝ)/10→
    ∀ aR ∈ fD S b J,
     Tendsto
      (fun n : ℕ=>
       |gP S b n J aR
            (aE n)
            (b7
              (fun m=>ZU (τ*(m:ℝ))) n)
            τ ell -
        gO
            S b n aR τ ell| /(n:ℝ)^2)
      atTop (nhds 0)
lemma oQ
  (uj old abZ:ℕ→ℝ)
  (mL :
    Tendsto
     (fun n:ℕ=> |uj n - abZ n| /(n:ℝ)^2)
     atTop (nhds 0))
  (akU :
    Tendsto
     (fun n:ℕ=> |abZ n - old n| /(n:ℝ)^2)
     atTop (nhds 0)):
  Tendsto
    (fun n:ℕ=> |uj n - old n| /(n:ℝ)^2)
    atTop (nhds 0):=by
 apply Zq
  (Zl fun n=>by positivity)
  (Zl fun n=>?_)
  (by simpa using mL.add akU)
 have abC:=abs_sub_le (uj n) (abZ n) (old n)
 simpa[add_div] using
  (div_le_div_of_nonneg_right abC (by positivity:
    0≤(n:ℝ)^2))
lemma K6 :
  n6 ↔
   qg:=by
 constructor
 · intro ahL S b J τ ell aV lC j6 jL aR e4
   exact oQ
     (fun n =>gP
       S b n J aR (aE n)
         (b7
           (fun m=>ZU (τ*(m:ℝ))) n) τ ell)
     (fun n=>jE S b n aR τ ell)
     (fun n=>gO S b n aR τ ell)
     (ahL S b J τ ell aV lC j6 jL aR e4)
     (sD
       S b aR τ ell)
 · intro ahd S b J τ ell aV lC j6 jL aR e4
   apply oQ
     (fun n =>gP
       S b n J aR (aE n)
         (b7
           (fun m=>ZU (τ*(m:ℝ))) n) τ ell)
     (fun n=>gO S b n aR τ ell)
     (fun n=>jE S b n aR τ ell)
     (ahd S b J τ ell aV lC j6 jL aR e4)
   simpa g7 [abs_sub_comm] using
    sD
     S b aR τ ell
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def jD
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR P Q:ℕ) (τ ell:ℝ):ℝ:=
 ∑ a ∈ (∏ p ∈ S,p).divisors,
  ∑ d ∈ (∏ p ∈S,p).divisors,
   ∑ center ∈
    (cZ (∏ p∈S,p)
      (aZ (∏ p∈S,p) P)).attach,
    (∫ α in ZR (0:ℝ) 1∩
       cI (∏ p∈S,p) Q
        (aZ (∏ p∈S,p) P) center.val,
      cV
       S b n aR a d τ ell
       (bZ
         (∏ p∈S,p) P Q center) α).re
def jB
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J aR P Q:ℕ) (τ ell:ℝ):ℝ:=
 ∑ a ∈ (∏ p ∈ S,p).divisors,
  ∑ d ∈ (∏ p ∈S,p).divisors,
   ∑ center ∈
    (cZ (∏ p∈S,p)
      (aZ (∏ p∈S,p) P)).attach,
    (∫ α in ZR (0:ℝ) 1∩
       cI (∏ p∈S,p) Q
        (aZ (∏ p∈S,p) P) center.val,
      eW
       S b n J aR a d τ ell
       (bZ
         (∏ p∈S,p) P Q center) α).re
lemma zF
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J aR P Q:ℕ) (τ ell:ℝ):
  k5
    S b n J aR P Q τ ell=
   jD
     S b n aR P Q τ ell+
    jB
     S b n J aR P Q τ ell:=by
 classical
 unfold k5
  jD
  jB
 simp_rw[← WX]
 apply ZG rfl
 intro a ha
 apply ZG rfl
 intro d hd
 apply ZG rfl
 intro center dM
 let W:ℕ:=∏ p∈S,p
 let nL:Set ℝ:=ZR (0:ℝ) 1∩
  cI W Q
   (aZ W P) center.val
 let bY:=bZ
  W P Q center
 have Q6:IntegrableOn
   (cV
       S b n aR a d τ ell bY)
   nL volume:=
  (vk
    S b n aR a d τ ell bY).integrableOn_Ioc.mono_set
       Zu
 have KT:IntegrableOn
   (eW
       S b n J aR a d τ ell bY)
   nL volume:=
  (oC
    S b n J aR a d τ ell bY).integrableOn_Ioc.mono_set
       Zu
 rw[W7 Q6 KT]
 rfl
lemma Bd
  (S:Finset ℕ) (b:ℕ→ℕ)
  (lower :ℕ→ℕ) (κ:ℝ)
  (aV:∀ p∈S,p.Prime)
  (tD:0<κ)
  (j5:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ)):
  ∀ᶠ n : ℕ in atTop,
   ∀ (J aR a d :ℕ) (τ ell:ℝ),
    c9 τ ell n≤n→
    ∀ center : jg
         (∏ p∈S,p) (aE n),
        |(∫ α in ZR (0:ℝ) 1∩
          cI (∏ p∈S,p)
              (b7 lower n)
              (aZ (∏ p∈S,p)
                (aE n)) center.val,
          eW
              S b n J aR a d τ ell
              (bZ
                (∏ p∈S,p) (aE n)
                (b7 lower n) center) α).re| /
              (n:ℝ)^2≤
         (2 /κ)*(((∏ p∈S,p):ℕ):ℝ)^3*
           (aE n:ℝ)^5*
           (((n:ℝ)*ZE (n:ℝ)^3)/(n:ℝ)^2):=by
 classical
 filter_upwards
  [oW
   lower κ tD j5 (∏ p∈S,p)] with n aaQ
 intro J aR a d τ ell jR center
 let W:ℕ:=∏ p∈S,p
 let P:ℕ:=aE n
 let Q:ℕ:=b7 lower n
 let bY:=bZ
  W P Q center
 have adf:= f7
  W P Q center
 have Dr :=dK
  W P bY adf.1
 rw[adf.2.2]
 let nL:Set ℝ:=ZR (0:ℝ) 1∩
  dN W Q bY.1 bY.2.1 bY.2.2
 let u7:ℝ→ℂ:=eW
  S b n J aR a d τ ell bY
 let E:ℝ:=(((W*P)^3:ℕ):ℝ)*
  ((P:ℝ)*ZE n*((n:ℝ)*ZE n)^2)
 have Md:∀ α∈nL, ‖u7 α‖ ≤E:=by
  intro α oK
  dsimp[u7,E,W,P]
  unfold eW
  exact JK
   S b n J aR a d bY.1 (aE n)
   τ ell α Dr.1 Dr.2 aV jR
 have aaC:MeasurableSet nL:=
  measurableSet_Ioc.inter Ym.measurableSet
 have adZ:volume nL< ⊤:=
  (measure_mono Zu).trans_lt measure_Ioc_lt_top
 have Ph:IntegrableOn (fun α=> ‖u7 α‖)
   nL volume:=
  (oC
    S b n J aR a d τ ell bY).norm.integrableOn_Ioc.mono_set
       Zu
 have P9 : ‖∫ α in nL,u7 α‖ ≤
   (volume nL).toReal*E:=by
  calc
   ‖∫ α in nL,u7 α‖ ≤
        ∫ α in nL, ‖u7 α‖ :=
       Y8 _
   _ ≤ ∫ _α in nL,E:=by
       apply setIntegral_mono_on Ph
        (integrableOn_const adZ.ne) aaC
       exact Md
   _ =_:=by
       rw[setIntegral_const,smul_eq_mul]
       rfl
 have bU:(1:ℝ)≤(bY.1:ℝ):=by
  exact_mod_cast Dr.1
 have ad5:κ≤κ*(bY.1:ℝ):=by nlinarith
 have agE:=aaQ bY.1 Dr.1
  bY.2.1 bY.2.2
 rw[Set.inter_comm]at agE
 have Rq:(volume nL).toReal*n≤
   2*(P:ℝ)/κ:=
  agE.trans
   (Ww (by positivity) tD ad5)
 change |(∫ α in nL,u7 α).re| /
  (n:ℝ)^2≤_
 calc
   |(∫ α in nL,u7 α).re| /(n:ℝ)^2≤
       ‖∫ α in nL,u7 α‖ /(n:ℝ)^2:=
    div_le_div_of_nonneg_right
       (Xk _) (Yb _)
   _ ≤((volume nL).toReal*E)/(n:ℝ)^2:=
    div_le_div_of_nonneg_right P9 (Yb _)
   _ = ((volume nL).toReal*n)*
       ((W :ℝ)^3*(P:ℝ)^4)*
         (((n:ℝ)*ZE (n:ℝ)^3)/
           (n:ℝ)^2):=by
    dsimp[E]
    push_cast
    ring
   _ ≤ (2 * (P:ℝ)/κ)*
       ((W :ℝ)^3*(P:ℝ)^4)*
         (((n:ℝ)*ZE (n:ℝ)^3)/
           (n:ℝ)^2):=by
    gcongr
   _ =_:=by
    dsimp[W,P]
    ring
def qd
  (S:Finset ℕ) (κ:ℝ) (n:ℕ):ℝ:=
 ((((∏ p∈S,p).divisors).card:ℝ)^2)*
   (((cZ (∏ p∈S,p)
     (aZ (∏ p∈S,p)
       (aE n))).card:ℝ)*
     ((2/κ)*(((∏ p∈S,p):ℕ):ℝ)^3*
       (aE n:ℝ)^5*
       (((n:ℝ)*ZE (n:ℝ)^3)/(n:ℝ)^2)))
lemma GQ
  (S:Finset ℕ) (κ:ℝ) (tD:0<κ):
  Tendsto
   (fun n:ℕ=>qd S κ n)
   atTop (nhds 0):=by
 exact wZ
  S κ tD
lemma vQ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (lower :ℕ→ℕ) (κ:ℝ)
  (aV:∀ p∈S,p.Prime)
  (tD:0<κ)
  (j5:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ))
  (τ ell:ℝ) (lC:0≤τ) (j6:0≤ell)
  (jL:τ+ell<1):
  ∀ᶠ n : ℕ in atTop,∀ J aR:ℕ,
   |jB
     S b n J aR (aE n)
     (b7 lower n) τ ell| /
    (n :ℝ)^2≤
     qd S κ n:=by
 classical
 filter_upwards
  [Bd
   S b lower κ aV tD j5,
   eventually_gt_atTop (0:ℕ)] with n iW hn
 intro J aR
 obtain ⟨_,jR,_,_⟩:=
  ow
   S τ ell n aV hn lC j6 jL
 let W:ℕ:=∏ p∈S,p
 let P:ℕ:=aE n
 let Q:ℕ:=b7 lower n
 let lO:= cZ W
  (aZ W P)
 let FK:ℝ:=(2/κ)*(W:ℝ)^3*(P:ℝ)^5*
  (((n:ℝ)*ZE (n:ℝ)^3)/(n:ℝ)^2)
 let qA : ℕ →ℕ→jg W P→ℝ:=
   fun a d center=>
    (∫ α in ZR (0:ℝ) 1∩
       cI W Q
        (aZ W P) center.val,
       eW
        S b n J aR a d τ ell
        (bZ
           W P Q center) α).re
 have ab3 (a d:ℕ) (center :jg W P):
   |qA a d center/(n:ℝ)^2| ≤FK:=by
  rw[abs_div,abs_of_nonneg (Yb (n:ℝ))]
  exact iW J aR a d τ ell jR center
 have dM (a d :ℕ):
   |∑ center∈lO.attach,
       qA a d center/(n:ℝ)^2| ≤
       ∑ Qd∈lO.attach,FK:=by
  calc
   |∑ center∈lO.attach,
       qA a d center/(n:ℝ)^2| ≤
        ∑ center∈lO.attach,
           |qA a d center/(n:ℝ)^2| :=
            YU _ _
   _ ≤∑ Qd∈lO.attach,FK:=by
       apply ZP
       intro center dM
       exact ab3 a d center
 have Je (a :ℕ):
   |∑ d ∈W.divisors,
       ∑ center∈lO.attach,
        qA a d center/(n:ℝ)^2| ≤
       ∑ d∈W.divisors,
        ∑ Qd∈lO.attach,FK:=by
  calc
   |∑ d ∈ W.divisors,
       ∑ center∈lO.attach,
        qA a d center/(n:ℝ)^2| ≤
       ∑ d ∈W.divisors,
        |∑ center∈lO.attach,
           qA a d center/(n:ℝ)^2| :=
        YU _ _
   _ ≤ ∑ d∈W.divisors,
        ∑ Qd∈lO.attach,FK:=by
       apply ZP
       intro d hd
       exact dM a d
 have aaM :
   |∑ a ∈ W.divisors,
       ∑ d ∈W.divisors,
        ∑ center∈lO.attach,
           qA a d center/(n:ℝ)^2| ≤
       ∑ a ∈W.divisors,
        ∑ d∈W.divisors,
           ∑ Qd∈lO.attach,FK:=by
  calc
   |∑ a ∈ W.divisors,
       ∑ d ∈W.divisors,
        ∑ center∈lO.attach,
           qA a d center/(n:ℝ)^2| ≤
       ∑ a ∈ W.divisors,
        |∑ d ∈W.divisors,
           ∑ center∈lO.attach,
            qA a d center/(n:ℝ)^2| :=
        YU _ _
   _ ≤ ∑ a∈W.divisors,
        ∑ d∈W.divisors,
           ∑ Qd∈lO.attach,FK:=by
       apply ZP
       intro a ha
       exact Je a
 calc
  |jB
       S b n J aR P Q τ ell| /(n:ℝ)^2=
   |∑ a ∈ W.divisors,
       ∑ d ∈W.divisors,
        ∑ center∈lO.attach,
           qA a d center/(n:ℝ)^2| :=by
   unfold jB
   change
       |∑ a ∈ W.divisors,
        ∑ d ∈W.divisors,
           ∑ center∈lO.attach,
            qA a d center| /(n:ℝ)^2=_
   calc
       |∑ a ∈ W.divisors,
        ∑ d ∈W.divisors,
           ∑ center∈lO.attach,
            qA a d center| /(n:ℝ)^2=
        |(∑ a ∈W.divisors,
           ∑ d ∈W.divisors,
            ∑ center∈lO.attach,
             qA a d center)/(n:ℝ)^2| :=by
           rw[abs_div,abs_of_nonneg (Yb (n:ℝ))]
       _ =_:=by
        congr 1
        simp_rw[Yt]
  _ ≤ ∑ a ∈W.divisors,
        ∑ d∈W.divisors,
           ∑ Qd∈lO.attach,FK:=aaM
  _ =qd S κ n:=by
   unfold qd
   dsimp[W,P,lO,FK]
   simp
   ring
lemma Bh
  (S:Finset ℕ) (b:ℕ→ℕ)
  (lower :ℕ→ℕ) (κ:ℝ)
  (aV:∀ p∈S,p.Prime)
  (tD:0<κ)
  (j5:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ))
  (J aR:ℕ) (τ ell:ℝ)
  (lC:0≤τ) (j6:0≤ell)
  (jL:τ+ell<1):
  Tendsto
   (fun n :ℕ=>
    |jB
         S b n J aR (aE n)
         (b7 lower n) τ ell| /
     (n:ℝ)^2)
   atTop (nhds 0):=by
 apply Zq
 · exact Eventually.of_forall fun n=>
    div_nonneg (abs_nonneg _) (Yb _)
 · filter_upwards
    [vQ
     S b lower κ aV tD j5 τ ell lC j6 jL]
     with n hn
   exact hn J aR
 · exact GQ S κ tD
lemma Cu
  (S:Finset ℕ) (b:ℕ→ℕ)
  (J aR:ℕ) (τ ell:ℝ)
  (aV:∀ p∈S,p.Prime)
  (lC:0<τ) (j6:0<ell)
  (jL:τ+ell< (1:ℝ)/10):
  Tendsto
   (fun n : ℕ=>
    |jB
         S b n J aR (aE n)
         (b7
           (fun m=>ZU (τ*(m:ℝ))) n) τ ell| /
     (n:ℝ)^2)
   atTop (nhds 0):=by
 exact Bh
  S b (fun m=>ZU (τ*(m:ℝ))) (τ/2)
  aV (by positivity)
  (lD τ lC)
  J aR τ ell lC.le j6.le (by nlinarith)
lemma Bk (hOMAStop1:_root_.v8)
  (S:Finset ℕ) (b:ℕ→ℕ)
  (J aR:ℕ) (τ ell:ℝ)
  (aV:∀ p∈S,p.Prime)
  (e4:aR∈fD S b J)
  (lC:0<τ) (j6:0<ell)
  (jL:τ+ell< (1:ℝ)/10):
  Tendsto
   (fun n : ℕ=>
    |gP
         S b n J aR (aE n)
         (b7
           (fun m=>ZU (τ*(m:ℝ))) n) τ ell -
     jD
         S b n aR (aE n)
         (b7
           (fun m=>ZU (τ*(m:ℝ))) n) τ ell| /
           (n:ℝ)^2)
   atTop (nhds 0):=by
 have yW:=(zv (hOMAStop1:=hOMAStop1))
  S b J aR τ ell aV e4 lC j6 jL
 have KT:=Cu
  S b J aR τ ell aV lC j6 jL
 apply Zq
 · exact Eventually.of_forall fun n=>
    div_nonneg (abs_nonneg _) (Yb _)
 · exact Eventually.of_forall fun n=>by
    let P:=aE n
    let Q:=b7
     (fun m=>ZU (τ*(m:ℝ))) n
    let uj:=gP
     S b n J aR P Q τ ell
    let smooth:=jD
     S b n aR P Q τ ell
    let KD:=k5
     S b n J aR P Q τ ell
    let u7:=jB
     S b n J aR P Q τ ell
    have IG:KD =smooth+u7:=
     zF
      S b n J aR P Q τ ell
    have B6:uj - smooth=
      (uj - KD)+u7:=by
     rw[IG]
     ring
    change |uj - smooth| /(n:ℝ)^2≤
     |uj - KD| /(n:ℝ)^2+
      |u7| /(n:ℝ)^2
    calc
     |uj - smooth| /(n:ℝ)^2=
      |(uj - KD)+u7| /(n:ℝ)^2:=by
       rw[B6]
     _ ≤ (|uj - KD| + |u7|)/(n:ℝ)^2:=
      div_le_div_of_nonneg_right
       (abs_add_le _ _) (Yb _)
     _=_:=by ring
 · simpa using yW.add KT
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def jX
  (cw:ℕ) (lower :ℕ→ℕ)
  (a d n:ℕ) (τ ell:ℝ):ℂ:=
 lB cw lower a d n τ ell+
  kQ cw lower a d n τ ell
lemma yQ
  (cw:ℕ) (lower :ℕ→ℕ)
  (kP:∀ᶠ n:ℕ in atTop,lower n≤n)
  (a d:ℕ) (ha:0<a) (hd:0<d)
  (τ ell:ℝ):
  Tendsto
   (fun n:ℕ=>
    ‖jX
     cw lower a d n τ ell‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 have vF:=C9
  cw lower kP a d ha hd τ ell
 have QH:=BT
  cw lower kP a d ha hd τ ell
 have v7 :
   Tendsto
    (fun n :ℕ=>
     ‖lB
          cw lower a d n τ ell‖ /(n:ℝ)^2+
      ‖kQ
          cw lower a d n τ ell‖ /(n:ℝ)^2)
    atTop (nhds 0):=by
  simpa using vF.add QH
 apply Zq
  (Eventually.of_forall fun n=>by positivity)
  (Eventually.of_forall fun n=>?_) v7
 unfold jX
 calc
  _ ≤(‖lB
     cw lower a d n τ ell‖ +
    ‖kQ
     cw lower a d n τ ell‖)/(n:ℝ)^2:=
   div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)
  _=_:=by ring
def k6
  (S:Finset ℕ) (b:ℕ→ℕ) (aR:ℕ)
  (lower :ℕ→ℕ) (n:ℕ) (τ ell:ℝ):ℂ:=
 ∑ a ∈ (∏ p∈S,p).divisors,
  ∑ d ∈ (∏ p∈S,p).divisors,
   (((cD S aR b a d*
     (a:ℝ)*d/(((∏ p∈S,p).totient:ℕ):ℝ)):ℝ):ℂ)*
     jX
      (2*(∏ p∈S,p)) lower a d n τ ell
lemma GR
  (S:Finset ℕ) (b:ℕ→ℕ) (aR:ℕ)
  (lower :ℕ→ℕ) (n:ℕ) (τ ell:ℝ):
  ‖k6
   S b aR lower n τ ell‖ /(n:ℝ)^2≤
   ∑ a ∈ (∏ p ∈S,p).divisors,
    ∑ d ∈ (∏ p∈S,p).divisors,
     ‖cD S aR b a d*
      (a :ℝ)*d/
       (((∏ p∈S,p).totient:ℕ):ℝ)‖ *
      (‖jX
        (2 *(∏ p∈S,p)) lower a d n τ ell‖ /
          (n:ℝ)^2):=by
 unfold k6
 calc
  _ ≤
    (∑ a ∈ (∏ p∈S,p).divisors,
      ‖∑ d ∈ (∏ p∈S,p).divisors,
       (((cD S aR b a d*
         (a :ℝ)*d/
          (((∏ p∈S,p).totient:ℕ):ℝ)):ℝ):ℂ)*
         jX
          (2*(∏ p∈S,p)) lower a d n τ ell‖)/
         (n:ℝ)^2:=
   div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
  _ ≤
    (∑ a ∈ (∏ p∈S,p).divisors,
      ∑ d ∈ (∏ p∈S,p).divisors,
       ‖(((cD S aR b a d*
        (a :ℝ)*d/
         (((∏ p∈S,p).totient:ℕ):ℝ)):ℝ):ℂ)*
        jX
         (2*(∏ p∈S,p)) lower a d n τ ell‖)/
        (n:ℝ)^2:=by
   apply div_le_div_of_nonneg_right _ (by positivity)
   apply ZP
   intro a ha
   exact norm_sum_le _ _
  _ =_:=by
   simp_rw[YN,Yk,Yt]
   congr 1
   funext a
   congr 1
   funext d
   ring
lemma Bl
  (S:Finset ℕ) (b:ℕ→ℕ) (aR:ℕ)
  (lower :ℕ→ℕ)
  (aV:∀ p∈S,p.Prime)
  (kP:∀ᶠ n:ℕ in atTop,lower n≤n)
  (τ ell:ℝ):
  Tendsto
   (fun n:ℕ=>
    ‖k6
     S b aR lower n τ ell‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 let W:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aV p hp).pos
 have gX (a:ℕ) (ha:a∈W.divisors):0<a:=
  Za (Zi.mp ha).1 hW
 have sO :
   Tendsto
    (fun n : ℕ =>
     ∑ a ∈ W.divisors,
      ∑ d ∈ W.divisors,
          ‖cD S aR b a d*
           (a:ℝ)*d/(W.totient:ℝ)‖ *
           (‖jX
             (2*W) lower a d n τ ell‖ /(n:ℝ)^2))
    atTop (nhds 0):=by
  have ae9 := tendsto_finsetSum W.divisors
   (fun a ha =>tendsto_finsetSum W.divisors
     (fun d hd=>
       (yQ
         (2*W) lower kP a d
         (gX a ha) (gX d hd) τ ell).const_mul
           ‖cD S aR b a d*
              (a:ℝ)*d/(W.totient:ℝ)‖))
  simpa using ae9
 apply Zq
  (Eventually.of_forall fun n=>by positivity)
  (Eventually.of_forall fun n=>?_) sO
 exact GR
  S b aR lower n τ ell
def k7
  (cw:ℕ) (lower :ℕ→ℕ)
  (a d n:ℕ) (τ ell:ℝ):ℂ:=
 ∑ aD ∈ ZM 1 (aE n),
  ((aY
    cw aD:ℝ):ℂ)*
    (((dQ
      (c5 a n)
      (cT d n)
      (dG τ ell n)
      a (2*d)).card:ℕ) -
      ∫ β in Zy
        (cQ lower n aD)
        (1 - cQ lower n aD),
        b8 a d n τ ell β)
def kT
  (cw:ℕ) (lower :ℕ→ℕ)
  (a d n:ℕ) (τ ell:ℝ):ℂ:=
 ∑ aD ∈ ZM 1 (aE n/2),
  ((aY
    cw aD:ℝ):ℂ)*
    (((dQ
      (c5 a n)
      (cT d n)
      (dG τ ell n)
      a (2*d)).card:ℕ) -
      ∫ β in Zy
        (cQ lower n (2*aD))
        (1 - cQ lower n (2*aD)),
        b8 a d n τ ell β)
lemma zG
  (cw:ℕ) (lower :ℕ→ℕ)
  (a d n:ℕ) (τ ell:ℝ):
  k7
    cw lower a d n τ ell=
   ((g8 cw
      (aE n):ℝ):ℂ)*
     ((dQ
       (c5 a n)
       (cT d n)
       (dG τ ell n)
       a (2*d)).card:ℂ) -
     lB
       cw lower a d n τ ell:=by
 unfold k7
  lB g8
 simp_rw[mul_sub]
 rw[Yl]
 congr 1
 rw[← Z1]
 norm_cast
lemma yT
  (cw:ℕ) (lower :ℕ→ℕ)
  (a d n:ℕ) (τ ell:ℝ):
  kT
    cw lower a d n τ ell=
   ((g8 cw
      (aE n/2):ℝ):ℂ)*
     ((dQ
       (c5 a n)
       (cT d n)
       (dG τ ell n)
       a (2*d)).card:ℂ) -
     kQ
       cw lower a d n τ ell:=by
 unfold kT
  kQ g8
 simp_rw[mul_sub]
 rw[Yl]
 congr 1
 rw[← Z1]
 norm_cast
lemma w6
  (cw:ℕ) (lower :ℕ→ℕ)
  (a d n:ℕ) (τ ell:ℝ):
  k7
    cw lower a d n τ ell+
   kT
    cw lower a d n τ ell=
   ((j9 cw
      (aE n):ℝ):ℂ)*
     ((dQ
       (c5 a n)
       (cT d n)
       (dG τ ell n)
       a (2*d)).card:ℂ) -
     jX
       cw lower a d n τ ell:=by
 rw [zG,
  yT]
 unfold j9
  jX
 push_cast
 ring
def j_
  (S:Finset ℕ) (b:ℕ→ℕ) (aR:ℕ)
  (lower :ℕ→ℕ) (n:ℕ) (τ ell:ℝ):ℂ:=
 ∑ a ∈ (∏ p ∈S,p).divisors,
  ∑ d ∈ (∏ p∈S,p).divisors,
   (((cD S aR b a d*
     (a:ℝ)*d/(((∏ p∈S,p).totient:ℕ):ℝ)):ℝ):ℂ)*
     (k7
       (2*(∏ p∈S,p)) lower a d n τ ell+
       kT
         (2*(∏ p∈S,p)) lower a d n τ ell)
lemma Cv
  (S:Finset ℕ) (b:ℕ→ℕ) (aR:ℕ)
  (lower :ℕ→ℕ) (n:ℕ) (τ ell:ℝ):
  j_
    S b aR lower n τ ell=
   ((gO
     S b n aR τ ell:ℝ):ℂ) -
     k6
      S b aR lower n τ ell:=by
 unfold j_
  k6
 simp_rw[w6,
  mul_sub,Yl]
 congr 1
 unfold gO
  fO
 push_cast
 simp_rw[Yt,Zk]
 apply ZG rfl
 intro a ha
 apply ZG rfl
 intro d hd
 ring
lemma xG
  (S:Finset ℕ) (b:ℕ→ℕ) (aR:ℕ)
  (lower :ℕ→ℕ)
  (aV:∀ p∈S,p.Prime)
  (kP:∀ᶠ n:ℕ in atTop,lower n≤n)
  (τ ell:ℝ):
  Tendsto
   (fun n :ℕ=>
    ‖j_
         S b aR lower n τ ell -
     ((gO
         S b n aR τ ell:ℝ):ℂ)‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 have O1:=Bl
  S b aR lower aV kP τ ell
 convert O1 using 1
 ext n
 rw[Cv]
 have n3 :
  ((gO
     S b n aR τ ell:ℝ):ℂ) -
    k6
     S b aR lower n τ ell -
    ((gO
      S b n aR τ ell:ℝ):ℂ)=
  -k6
    S b aR lower n τ ell:=by ring
 rw[n3,norm_neg]
end Erdos689
end
section
open Finset Filter MeasureTheory
open scoped Topology
namespace Erdos689
def fo
  (aW bF:ℕ):Finset ℕ:=
 (ZM 1 bF).filter fun aD =>
   ZD aD aW
def kW
  (aW bF:ℕ):Finset ℝ:=
 (fo aW bF).biUnion
   (gT aW bF)
lemma Da
  (aW bF:ℕ) (aV:0<aW):
  ((fo aW bF):Set ℕ).PairwiseDisjoint
    (gT aW bF):=by
 intro aD bU oz PI L6
 apply XX.mpr
 intro center dM PV
 obtain ⟨lQ,cP⟩:=
  ZB.mp bU
 obtain ⟨ahM,abQ⟩:=
  ZB.mp PI
 obtain ⟨gX,_⟩:=ZK.mp lQ
 obtain ⟨ahN,_⟩:=ZK.mp ahM
 unfold gT at dM PV
 obtain ⟨_,_,_,bY,iW,Ij,q5⟩:=
  ZB.mp dM
 obtain ⟨_,_,_,ab4,ajF,afI,alZ⟩:=
  ZB.mp PV
 have f4:YK bY.2.1 aD =1:=by
  simpa[Ij] using
   j4
    aW bF bY iW
 have Ly:YK ab4.2.1 oz=1:=by
  simpa[afI] using
   j4
    aW bF ab4 ajF
 apply L6
 apply z7
  aW aD oz bY.2.1 bY.2.2
   ab4.2.1 ab4.2.2
   aV gX ahN f4 Ly
       cP abQ
 simpa[Ij,afI] using q5.trans alZ.symm
lemma vw
  (aW bF:ℕ) (center :ℝ):
  center ∈ kW
    aW bF↔
   center ∈ cZ aW
     (aZ aW bF)∧
    0≤ center∧center<1∧
    ∃ bY ∈ aZ aW bF,
     Nat.Coprime bY.1 aW∧
      b6 aW
       bY.1 bY.2.1 bY.2.2= center :=by
 classical
 constructor
 · intro nY
   obtain ⟨aD,bU,aal⟩:=
    TK.mp nY
   obtain ⟨_,cP⟩:=ZB.mp bU
   unfold gT at aal
   obtain ⟨mL,i6,nF,bY,iW,
    Ij,dM⟩:=ZB.mp aal
   refine ⟨mL,i6,nF,bY,iW,?_,dM⟩
   simpa[Ij] using cP
 · rintro ⟨mL,i6,nF,bY,
    iW,cP,dM⟩
   have Dr :=dK
    aW bF bY iW
   unfold kW
   apply TK.mpr
   refine ⟨bY.1,?_,?_⟩
   · unfold fo
     exact ZB.mpr
      ⟨ZK.mpr ⟨Dr.1,Dr.2⟩,cP⟩
   · unfold gT
     exact ZB.mpr
      ⟨mL,i6,nF,bY,iW,rfl,dM⟩
lemma LQ
  {A:Type*} [AddCommMonoid A]
  (aW bF:ℕ) (c8:ℝ→ A)
  (aV:0<aW):
  (∑ center ∈ kW
    aW bF,c8 center)=
    ∑ aD ∈ fo
      aW bF,
     ∑ aP ∈ (ZC aD).filter
       (fun aP=>ZQ aP aD =1),
      ∑ dH ∈ ZC aW,
       c8 (dD
        aW aD aP
         (cW aW dH)):=by
 classical
 unfold kW
 rw [Finset.sum_biUnion
  (Da
    aW bF aV)]
 apply ZG rfl
 intro aD bU
 obtain ⟨lQ,cP⟩:=
  ZB.mp bU
 obtain ⟨gX,dO⟩:=ZK.mp lQ
 exact qu
  aW bF aD c8
   aV gX dO cP
def kG
  (aW bF:ℕ):Finset ℝ:=
 (cZ aW
   (aZ aW bF)).filter
     fun center=> 0≤ center∧center<1
lemma Dx
  (aW bF:ℕ):
  kW aW bF⊆
   kG aW bF:=by
 intro center dM
 obtain ⟨mL,i6,nF,_⟩:=
  (vw
    aW bF center).mp dM
 exact ZB.mpr ⟨mL,i6,nF⟩
lemma Ip
  {A:Type*} [AddCommMonoid A]
  (aW bF:ℕ) (c8:ℝ→ A)
  (aV:0<aW)
  (ad6 : ∀ center∈kG
    aW bF,
    (¬ ∃ bY∈aZ aW bF,
      Nat.Coprime bY.1 aW∧
       b6 aW
        bY.1 bY.2.1 bY.2.2= center)→
      c8 center=0):
  (∑ center ∈ kG
    aW bF,c8 center)=
    ∑ aD ∈ fo
      aW bF,
     ∑ aP ∈ (ZC aD).filter
       (fun aP=>ZQ aP aD =1),
      ∑ dH ∈ ZC aW,
       c8 (dD
        aW aD aP
         (cW aW dH)):=by
 calc
  (∑ center∈kG
    aW bF,c8 center)=
     ∑ center∈kW
      aW bF,c8 center :=by
    symm
    apply VO
     (Dx
       aW bF)
    intro center KI hnot
    apply ad6 center KI
    intro akV
    apply hnot
    apply (vw
     aW bF center).mpr
    obtain ⟨mL,i6,nF⟩:=ZB.mp KI
    exact ⟨mL,i6,nF,akV⟩
  _ =_:=LQ
    aW bF c8 aV
lemma Kq
  {A:Type*} [AddCommMonoid A]
  (aW bF:ℕ) (c8:ℝ→ A)
  (aV:0<aW) (dO:0<bF)
  (Oy:∀ center∈cZ aW
    (aZ aW bF),
    (center<0∨1<center)→ c8 center=0):
  (∑ center∈cZ aW
    (aZ aW bF),c8 center)=
    ∑ center∈kG
      aW bF,
      if center=0 then c8 0+ c8 1 else c8 center :=by
 classical
 let lO:= cZ aW
  (aZ aW bF)
 let aam:=kG aW bF
 let afJ:=lO.filter fun center=> 0≤ center∧center≤1
 have aaE:(0:ℝ)∈lO:=
  pD
   aW bF aV dO
 have abi:(1:ℝ)∈lO:=
  p9
   aW bF aV dO
 have aiJ:(0:ℝ)∈aam:=by
  exact ZB.mpr ⟨aaE,by norm_num,by norm_num⟩
 have ajG:(1:ℝ)∉aam:=by
  intro nF
  have hlt:=(ZB.mp nF).2.2
  linarith
 have akW:afJ=insert (1:ℝ) aam:=by
  ext center
  constructor
  · intro nY
    obtain ⟨mL,i6,nF⟩:=
     ZB.mp nY
    by_cases n3:center=1
    · exact XS.mpr (Or.inl n3)
    · apply XS.mpr
      right
      exact ZB.mpr
       ⟨mL,i6,lt_of_le_of_ne nF n3⟩
  · intro nY
    obtain n3 | KI:=XS.mp nY
    · subst center
      exact ZB.mpr
       ⟨abi,by norm_num,le_rfl⟩
    · obtain ⟨mL,i6,nF⟩:=
       ZB.mp KI
      exact ZB.mpr
       ⟨mL,i6,nF.le⟩
 have aiK:
   (∑ center∈lO,c8 center)=
     ∑ center∈afJ,c8 center :=by
  symm
  apply VO (Uw _ _)
  intro center mL hnot
  apply Oy center mL
  by_cases i6:0≤ center
  · right
    apply lt_of_not_ge
    intro nF
    apply hnot
    exact ZB.mpr ⟨mL,i6,nF⟩
  · left
    exact lt_of_not_ge i6
 change (∑ center∈lO,c8 center)=
  ∑ center∈aam,
   if center=0 then c8 0+ c8 1 else c8 center
 calc
  (∑ center∈lO,c8 center)=
    ∑ center∈afJ,c8 center :=aiK
  _ = c8 1+∑ center∈aam,c8 center :=by
    rw[akW,VF ajG]
  _ = ∑ center∈aam,
     (c8 center+if center=0 then c8 1 else 0):=by
    rw[WX]
    simp[aiJ,add_comm]
  _ = ∑ center∈aam,
     if center=0 then c8 0+ c8 1 else c8 center :=by
    apply ZG rfl
    intro center dM
    split_ifs with n3
    · subst center
      rfl
    · simp
def gN
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d bF bC:ℕ)
  (τ ell:ℝ) (center :ℝ):ℝ:=
 if dM : center∈cZ (∏ p∈S,p)
   (aZ (∏ p∈S,p) bF) then
  (∫ α in ZR (0:ℝ) 1∩
    cI (∏ p∈S,p) bC
     (aZ (∏ p∈S,p) bF) center,
    cV
     S b n aR a d τ ell
     (bZ
       (∏ p∈S,p) bF bC
          ⟨center,dM⟩) α).re
 else 0
lemma Iq
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d bF bC:ℕ)
  (τ ell:ℝ):
  (∑ center∈
    (cZ (∏ p∈S,p)
      (aZ (∏ p∈S,p) bF)).attach,
    (∫ α in ZR (0:ℝ) 1∩
      cI (∏ p∈S,p) bC
       (aZ (∏ p∈S,p) bF) center.val,
      cV
       S b n aR a d τ ell
       (bZ
         (∏ p∈S,p) bF bC center) α).re)=
    ∑ center∈cZ (∏ p∈S,p)
      (aZ (∏ p∈S,p) bF),
      gN
        S b n aR a d bF bC τ ell center :=by
 classical
 rw [← Tk
  (cZ (∏ p∈S,p)
    (aZ (∏ p∈S,p) bF))
  (gN
    S b n aR a d bF bC τ ell)]
 apply ZG rfl
 intro center dM
 unfold gN
 simp[center.property]
lemma GS
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d bF bC:ℕ)
  (τ ell center :ℝ)
  (aV:∀ p∈S,p.Prime)
  (dO:0<bF)
  (lA:
    2*((∏ p∈S,p)*bF)^2<bC+1)
  (dM:center∈cZ
    (∏ p∈S,p)
    (aZ (∏ p∈S,p) bF))
  (Oy:center<0∨1<center):
  gN
    S b n aR a d bF bC τ ell center=0:=by
 have hW:0< ∏ p∈S,p:=
  ZL fun p hp=> (aV p hp).pos
 have aaf:=Gt
  (∏ p∈S,p) bF bC center
    hW dO lA dM Oy
 unfold gN
 simp[dM,aaf]
lemma Bm
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d bF bC:ℕ)
  (τ ell center :ℝ)
  (aV:∀ p∈S,p.Prime)
  (dM:center∈cZ
   (∏ p∈S,p)
   (aZ (∏ p∈S,p) bF))
  (i6:0≤ center) (nF:center≤1)
  (hno : ¬ ∃ bY∈aZ
   (∏ p∈S,p) bF,
   Nat.Coprime bY.1 (∏ p∈S,p)∧
     b6 (∏ p∈S,p)
      bY.1 bY.2.1 bY.2.2= center):
  gN
   S b n aR a d bF bC τ ell center=0:=by
 let Bn:jg
  (∏ p∈S,p) bF:=⟨center,dM⟩
 obtain ad6 | cP:=
  Dw
   S b n aR a d bF bC τ ell Bn
    aV i6 nF
 · obtain ⟨_, _,_,ahO⟩:=ad6
   unfold gN
   simp g7 [dif_pos dM]
   have Md : ∀ α:ℝ,
    cV
     S b n aR a d τ ell
     (bZ
       (∏ p∈S,p) bF bC
         ⟨center,dM⟩) α=0:=ahO
   simp_rw[Md]
   simp
 · exfalso
   apply hno
   let bY:=bZ
    (∏ p∈S,p) bF bC Bn
   obtain ⟨iW,q5,_⟩:=
    f7
     (∏ p∈S,p) bF bC Bn
   exact ⟨bY,iW,cP,q5⟩
def iG
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d bF bC:ℕ)
  (τ ell:ℝ) (center :ℝ):ℝ:=
 if center=0 then
  gN
   S b n aR a d bF bC τ ell 0+
  gN
   S b n aR a d bF bC τ ell 1
 else
  gN
   S b n aR a d bF bC τ ell center
lemma Ew
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d bF bC:ℕ)
  (τ ell:ℝ)
  (aV:∀ p∈S,p.Prime)
  (dO:0<bF)
  (lA:
    2*((∏ p∈S,p)*bF)^2<bC+1):
  (∑ center ∈
    (cZ (∏ p∈S,p)
      (aZ (∏ p∈S,p) bF)).attach,
    (∫ α in ZR (0:ℝ) 1∩
      cI (∏ p∈S,p) bC
       (aZ (∏ p∈S,p) bF) center.val,
      cV
       S b n aR a d τ ell
       (bZ
         (∏ p∈S,p) bF bC center) α).re)=
    ∑ aD ∈ fo
       (∏ p∈S,p) bF,
      ∑ aP ∈ (ZC aD).filter
        (fun aP=>ZQ aP aD =1),
       ∑ dH ∈ ZC (∏ p∈S,p),
        iG
            S b n aR a d bF bC τ ell
            (dD
              (∏ p ∈S,p) aD aP
                (cW
                  (∏ p∈S,p) dH)):=by
 let W:=∏ p∈S,p
 have hW:0<W:=
  ZL fun p hp=> (aV p hp).pos
 let c8:=gN
  S b n aR a d bF bC τ ell
 let afK:=iG
  S b n aR a d bF bC τ ell
 rw[Iq]
 rw [Kq
  W bF c8 hW dO (fun center dM Oy=>
   GS
    S b n aR a d bF bC τ ell center
     aV dO lA dM Oy)]
 change
  (∑ center∈kG W bF,
    afK center)=_
 apply Ip
  W bF afK hW
 intro center dM hno
 obtain ⟨mL,i6,nF⟩:=ZB.mp dM
 have aac:center≠0:=by
  intro n3
  subst center
  apply hno
  refine ⟨(1,(0:ℤ),(0:ℤ)),
   nV
    W bF hW dO,?_,?_⟩
  · exact Nat.coprime_one_left W
  · simp[b6]
 dsimp g7 [afK]
 unfold iG
 simp g7 [if_neg aac]
 exact Bm
  S b n aR a d bF bC τ ell center
   aV mL i6 nF.le hno
lemma Iw
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR bF bC:ℕ)
  (τ ell:ℝ)
  (aV:∀ p∈S,p.Prime)
  (dO:0<bF)
  (lA:
    2*((∏ p∈S,p)*bF)^2<bC+1):
  jD
     S b n aR bF bC τ ell=
    ∑ a ∈ (∏ p ∈ S, p).divisors,
      ∑ d ∈ (∏ p ∈ S, p).divisors,
       ∑ aD ∈ fo
         (∏ p∈S,p) bF,
        ∑ aP ∈ (ZC aD).filter
          (fun aP=>ZQ aP aD =1),
         ∑ dH ∈ ZC (∏ p∈S,p),
          iG
           S b n aR a d bF bC τ ell
           (dD
             (∏ p ∈S,p) aD aP
                    (cW
                      (∏ p∈S,p) dH)):=by
 unfold jD
 apply ZG rfl
 intro a ha
 apply ZG rfl
 intro d hd
 exact Ew
  S b n aR a d bF bC τ ell
   aV dO lA
end Erdos689
end
section
open Finset MeasureTheory
namespace Erdos689
lemma Aa
  (aW aD aP dH:ℕ)
  (aV:0<aW)
  (bU:0<aD)
  (pU:dH<aW):
  ∃ pZ : ℤ,
   dD
     aW aD aP
      (cW aW dH)=
    ((aP:ℝ)/ aD -
      (dH:ℝ)/ aW)+(pZ:ℝ):=by
 let aan:= cW aW dH
 let O3:ℕ:=if dH=0 then 0 else 1
 let total:=aP*aW+aan*aD
 let o4:=aD *aW
 let abl:=total/o4
 have ajT:aan+dH= O3*aW:=by
  by_cases i6:dH=0
  · simp[aan,O3,
     cW,i6]
  · have gX:0<dH:=WO i6
    have adg:aW - dH<aW:=by omega
    simp[aan,O3,
     cW,i6,
     Zo adg]
    omega
 have GZ:total % o4+ o4*abl=total:=
  WB total o4
 have aiL:(aan:ℝ)+dH=
  (O3:ℝ)*aW:=by exact_mod_cast ajT
 have F6:
   ((total % o4:ℕ):ℝ)+
     (o4:ℝ)*(abl:ℝ)=(total:ℝ):=by
  exact_mod_cast GZ
 refine ⟨(O3:ℤ) - (abl:ℤ),?_⟩
 change (((total % o4:ℕ):ℝ)/(o4:ℝ))=
  ((aP:ℝ)/ aD - (dH:ℝ)/ aW)+
    (((O3:ℤ) - (abl:ℤ):ℤ):ℝ)
 push_cast
 dsimp[total,o4]at F6
 push_cast at F6
 dsimp[total,o4]
 push_cast
 field_simp
 linear_combination F6+(aD:ℝ)*aiL
def iO
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d bF bC:ℕ) (center :ℝ):ℂ:=
 if dM :center∈cZ
   (∏ p∈S,p)
   (aZ (∏ p∈S,p) bF) then
  c7 S b aR a d
   (bZ
     (∏ p∈S,p) bF bC ⟨center,dM⟩)
 else 0
lemma Bp
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d bF bC aD aP dH:ℕ)
  (aV:∀ p∈S,p.Prime)
  (bU:0<aD)
  (dO:aD ≤bF)
  (cP:ZD aD (∏ p∈S,p))
  (f4:ZD aP aD)
  (pU:dH< ∏ p∈S,p):
  iO
    S b aR a d bF bC
    (dD
      (∏ p ∈S,p) aD aP
        (cW
          (∏ p∈S,p) dH))=
   c7 S b aR a d
    (aD,(aP:ℤ),(dH:ℤ)):=by
 let W:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aV p hp).pos
 let center :=dD
  W aD aP
   (cW W dH)
 have Nu:=
  o5
   W bF aD aP
    (cW W dH)
    hW bU dO f4
 let Bn:jg W bF:=
  ⟨center,Nu⟩
 obtain ⟨oz,PI,RU,afL⟩:=
  nJ
   W bF aD aP
    (cW W dH)
    hW bU dO f4
 have Qj:
   (bZ
     W bF bC Bn).1=aD:=by
  rw[← RU]
  apply jI
   W bF bC Bn oz hW PI
  · exact afL
  · rw[RU]
    exact cP
 obtain ⟨pZ,OJ⟩:=
  Aa
   W aD aP dH hW bU pU
 unfold iO
 rw[dif_pos Nu]
 apply qZ
  S b aR a d
   (bZ
     W bF bC Bn)
   (aD,(aP:ℤ),(dH:ℤ)) pZ
 · exact Qj
 · rw[Qj]
   exact bU
 · exact aV
 · rw [(f7
    W bF bC Bn).2.1]
   change center=
    ((aP:ℝ)/ aD - (dH:ℝ)/W)+
      (pZ:ℝ)
   exact OJ
lemma zV
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d bF bC aD:ℕ)
  (aV:∀ p∈S,p.Prime)
  (bU:0<aD)
  (dO:aD ≤bF)
  (cP:ZD aD (∏ p∈S,p)):
  (∑ center∈gT
     (∏ p∈S,p) bF aD,
    iO
     S b aR a d bF bC center)=
    ∑ aP ∈ (ZC aD).filter
      (fun aP=>ZQ aP aD =1),
     ∑ dH ∈ZC (∏ p∈S,p),
      c7 S b aR a d
       (aD,(aP:ℤ),(dH:ℤ)):=by
 let W:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aV p hp).pos
 rw [qu
  W bF aD
   (iO
     S b aR a d bF bC)
   hW bU dO cP]
 apply ZG rfl
 intro aP f4
 apply ZG rfl
 intro dH pU
 exact Bp
  S b aR a d bF bC aD aP dH
  aV bU dO cP
   (ZB.mp f4).2
   (ZI.mp pU)
def jv
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d bF bC:ℕ)
  (τ ell:ℝ) (center :ℝ):ℂ:=
 if dM : center∈cZ
   (∏ p∈S,p)
   (aZ (∏ p∈S,p) bF) then
  ∫ α in ZR (0:ℝ) 1∩
   cI (∏ p∈S,p) bC
    (aZ (∏ p∈S,p) bF) center,
   cV
    S b n aR a d τ ell
    (bZ
      (∏ p∈S,p) bF bC ⟨center,dM⟩) α
 else 0
def je
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d bF bC:ℕ)
  (τ ell:ℝ) (center :ℝ):ℂ:=
 if center=0 then
  jv
   S b n aR a d bF bC τ ell 0+
  jv
   S b n aR a d bF bC τ ell 1
 else jv
  S b n aR a d bF bC τ ell center
lemma E0
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d bF bC:ℕ)
  (τ ell center :ℝ):
  (je
    S b n aR a d bF bC τ ell center).re=
    iG
     S b n aR a d bF bC τ ell center :=by
 classical
 have ab3 (n7:ℝ):
   (jv
     S b n aR a d bF bC τ ell n7).re=
     gN
      S b n aR a d bF bC τ ell n7:=by
  by_cases dM:n7∈cZ
   (∏ p∈S,p)
   (aZ (∏ p∈S,p) bF)
  · simp[jv,
     gN,dM]
  · simp[jv,
     gN,dM]
 unfold je
  iG
 split
 · simp[ab3]
 · exact ab3 center
lemma xO
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d bF bC:ℕ)
  (τ ell:ℝ)
  (aV:∀ p∈S,p.Prime)
  (dO:0<bF) (k9:0<bC):
  je
    S b n aR a d bF bC τ ell 0=
   iO
    S b aR a d bF bC 0*
    (∫ β in Zy
      (-(1/((bC:ℝ)+1)))
      (1/((bC:ℝ)+1)),
      b8
        a d n τ ell β):=by
 classical
 let W:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aV p hp).pos
 have acJ:=pD
  W bF hW dO
 have agF:=p9
  W bF hW dO
 let r9:jg W bF:=
  ⟨0,acJ⟩
 let wM:jg W bF:=
  ⟨1,agF⟩
 unfold je
 rw[if_pos rfl]
 unfold jv
  iO
 rw[dif_pos acJ,dif_pos agF,dif_pos acJ]
 have LX:=
  vZ
   S b n aR a d bF bC τ ell
   r9 wM aV dO k9 rfl rfl
 rw[LX]
 congr 1
 have ac6:(1:ℝ)≤bC:=by
  exact_mod_cast k9
 have KI :2*(1/((bC:ℝ)+1))≤1:=by
  calc
   2 * (1/((bC:ℝ)+1))=
    2/((bC:ℝ)+1):=by ring
   _≤1:=(UQ (by positivity)).mpr (by linarith)
 have al0:=k3
  a d n τ ell (1/((bC:ℝ)+1)) (by positivity) KI
 simpa[gG] using al0.symm
lemma xP
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d bF bC aD:ℕ)
  (τ ell center :ℝ)
  (aV:∀ p∈S,p.Prime)
  (dO:0<bF) (k9:0<bC)
  (lA:
    2*((∏ p∈S,p)*bF)^2<bC+1)
  (ak2:0<aD)
  (ahT:aD ≤bF)
  (cP:ZD aD (∏ p∈S,p))
  (aal:center∈gT
    (∏ p∈S,p) bF aD):
  je
     S b n aR a d bF bC τ ell center=
    iO
     S b aR a d bF bC center*
     (∫ β in Zy
       (-(1/((aD:ℝ)*(bC+1))))
       (1/((aD:ℝ)*(bC+1))),
       b8
         a d n τ ell β):=by
 classical
 let W:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aV p hp).pos
 unfold gT at aal
 obtain ⟨Nu,i6,nF,
  witness,ajH,Q0,
  ad7⟩:=ZB.mp aal
 let Bn:jg W bF:=
  ⟨center,Nu⟩
 let bY:=bZ
  W bF bC Bn
 obtain ⟨iW,q7,PL⟩:=
  f7
   W bF bC Bn
 have RB:bY.1=aD:=by
  rw[← Q0]
  apply jI
   W bF bC Bn witness hW ajH
  · exact ad7
  · rw[Q0]
    exact cP
 by_cases aaw:center=0
 · have ahP:=nV
    W bF hW dO
   have agG:bY.1=1:=by
    apply jI
     W bF bC Bn
      (1,(0:ℤ),(0:ℤ)) hW ahP
    · simpa[b6,Bn] using aaw.symm
    · simp
   have QW:aD =1:=by
    omega
   rw[aaw,QW]
   simpa using
    xO
     S b n aR a d bF bC τ ell
     aV dO k9
 · have gX : 0<center :=
    lt_of_le_of_ne i6 (Ne.symm aaw)
   unfold je
   rw[if_neg aaw]
   unfold jv
    iO
   rw[dif_pos Nu,dif_pos Nu]
   have yW:=Bb
    S b n aR a d bF bC τ ell center bY
    aV dO lA Nu gX nF
    iW q7 PL
   change
    (∫ α in ZR (0:ℝ) 1∩
      cI W bC
       (aZ W bF) center,
      cV
       S b n aR a d τ ell bY α)=
      c7
       S b aR a d bY*
       (∫ β in Zy
         (-(1/((aD:ℝ)*(bC+1))))
         (1/((aD:ℝ)*(bC+1))),
         b8
            a d n τ ell β)
   rw[yW]
   change c7
    S b aR a d bY*_=_
   rw[RB]
lemma D3
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d bF bC aD:ℕ)
  (τ ell:ℝ)
  (aV:∀ p∈S,p.Prime)
  (dO:0<bF) (k9:0<bC)
  (lA:
    2*((∏ p∈S,p)*bF)^2<bC+1)
  (bU:0<aD)
  (Ez:aD ≤bF)
  (cP:ZD aD (∏ p∈S,p)):
  (∑ center∈gT
     (∏ p∈S,p) bF aD,
    je
     S b n aR a d bF bC τ ell center)=
    (∑ aP ∈(ZC aD).filter
       (fun aP=>ZQ aP aD =1),
      ∑ dH ∈ZC (∏ p∈S,p),
       c7 S b aR a d
        (aD,(aP:ℤ),(dH:ℤ)))*
      (∫ β in Zy
        (-(1/((aD:ℝ)*(bC+1))))
        (1/((aD:ℝ)*(bC+1))),
        b8
          a d n τ ell β):=by
 calc
  _ = ∑ center∈gT
    (∏ p∈S,p) bF aD,
   iO
    S b aR a d bF bC center*
    (∫ β in Zy
      (-(1/((aD:ℝ)*(bC+1))))
      (1/((aD:ℝ)*(bC+1))),
      b8
        a d n τ ell β):=by
   apply ZG rfl
   intro center dM
   exact xP
    S b n aR a d bF bC aD
    τ ell center aV dO k9 lA
    bU Ez cP dM
  _ = _ :=by
   rw [← Z1,
    zV
     S b aR a d bF bC aD
     aV bU Ez cP]
lemma zH
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d bF bC aD:ℕ)
  (τ ell:ℝ)
  (aV:∀ p∈S,p.Prime)
  (dO:0<bF) (k9:0<bC)
  (lA:
    2*((∏ p∈S,p)*bF)^2<bC+1)
  (bU:0<aD)
  (Ez:aD ≤bF)
  (cP:ZD aD (∏ p∈S,p)):
  (∑ aP ∈ (ZC aD).filter
     (fun aP=>ZQ aP aD =1),
    ∑ dH ∈ ZC (∏ p∈S,p),
     iG
      S b n aR a d bF bC τ ell
      (dD
        (∏ p ∈S,p) aD aP
          (cW
            (∏ p∈S,p) dH)))=
    (fG
      S b n aR a d aD bC τ ell).re:=by
 let W:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aV p hp).pos
 rw [← qu
  W bF aD
   (iG
       S b n aR a d bF bC τ ell)
   hW bU Ez cP]
 have Fh:=D3
  S b n aR a d bF bC aD τ ell
  aV dO k9 lA bU
   Ez cP
 have ac7:=jF
  S b n aR a d aD bC τ ell
   bU k9
 have al0 := k3
  a d n τ ell
     (1/((aD:ℝ)*(bC+1)))
     (by positivity) (by
       have afg:(1:ℝ)≤aD:=by
        exact_mod_cast bU
       have Ow:(1:ℝ)≤bC:=by
        exact_mod_cast k9
       have jY :(2:ℝ)≤
          (aD:ℝ)*(bC+1):=by
        calc
          (2:ℝ)=1*(1+1):=by ring
          _ ≤ (aD:ℝ)*(bC+1):=
           mul_le_mul afg (by linarith)
              (by positivity) (by positivity)
       calc
         2 * (1/((aD:ℝ)*(bC+1)))=
             2/((aD:ℝ)*(bC+1)):=by ring
         _ ≤ 1:=(Y4 (by positivity:
          (0 :ℝ)< (aD:ℝ)*(bC+1))).mpr
             (by simpa using jY))
 have PX :
   (∑ center∈gT
        W bF aD,
       je
        S b n aR a d bF bC τ ell center)=
       fG
        S b n aR a d aD bC τ ell:=by
  rw[Fh,ac7]
  congr 1
 have q5:= congrArg Complex.re PX
 simpa[map_sum,
  E0] using q5
end Erdos689
end
section
open Finset
namespace Erdos689
lemma F9
  {A:Type*} [AddCommMonoid A]
  (aW bF:ℕ) (c8:ℕ→ A)
  (aaA:ZD aW 2)
  (xh :∀ aD,
    aD ∈fo
     aW bF→
     4∣aD→ c8 aD =0):
  (∑ aD ∈fo
    aW bF,c8 aD)=
    (∑ bT∈(ZM 1 bF).filter
       (fun bT=>ZD bT (2*aW)),
      c8 bT)+
    ∑ bT ∈(ZM 1 (bF/2)).filter
       (fun bT=>ZD bT (2*aW)),
      c8 (2*bT):=by
 classical
 let all:= fo aW bF
 let odd:=(ZM 1 bF).filter
  (fun bT=>ZD bT (2*aW))
 let aam:=(ZM 1 (bF/2)).filter
  (fun bT=>ZD bT (2*aW))
 let Qk:=aam.image (fun bT:ℕ=>2*bT)
 have aaG (bT:ℕ)
   (h:ZD bT (2*aW)):
   ZD bT 2∧ZD bT aW:=
  (Zj).mp h
 have ahQ (bT:ℕ)
   (h:ZD bT (2*aW)):¬ 2∣bT:=by
  exact YG.coprime_iff_not_dvd.mp
   (aaG bT h).1.symm
 have ahR:odd⊆all:=by
  intro bT gd
  obtain ⟨lQ,cP⟩:=ZB.mp gd
  exact ZB.mpr
   ⟨lQ,(aaG bT cP).2⟩
 have ad8:Qk⊆all:=by
  intro aD bU
  obtain ⟨bT,gd,rfl⟩:=Ze.mp bU
  obtain ⟨lQ,cP⟩:=ZB.mp gd
  obtain ⟨gX,KI⟩:=ZK.mp lQ
  have dO:=
   (Zt (by norm_num:0< (2:ℕ))).mp KI
  apply ZB.mpr
  constructor
  · exact ZK.mpr ⟨by omega,by omega⟩
  · apply (UZ).mpr
    exact ⟨aaA.symm,(aaG bT cP).2⟩
 have BZ:Disjoint odd Qk:=by
  apply XX.mpr
  intro aD vF aae
  obtain ⟨_,cP⟩:=ZB.mp vF
  obtain ⟨bT,_,n3⟩:=Ze.mp aae
  apply ahQ aD cP
  rw[← n3]
  exact dvd_mul_right 2 bT
 have afM:odd∪Qk⊆all:=
  Finset.union_subset ahR ad8
 have ad9 :
   ∀ aD∈all,aD∉odd∪Qk→
    c8 aD =0:=by
  intro aD bU o8
  obtain ⟨lQ,aax⟩:=
   ZB.mp bU
  obtain ⟨gX,dO⟩:=ZK.mp lQ
  have akX:aD∉odd:=by
   intro vF
   exact o8 (Ue Qk vF)
  have oO :2∣aD:=by
   by_contra akY
   have agq:ZD aD 2:=
    (YG.coprime_iff_not_dvd.mpr akY).symm
   apply akX
   exact ZB.mpr
    ⟨lQ,
     (Zj).mpr
         ⟨agq,aax⟩⟩
  let bT:=aD /2
  have A8:aD =2*bT:=
   (Zb oO).symm
  have Jr :0<bT:=by omega
  have ad_:bT≤bF/2:=by
   apply (Zt (by norm_num:0< (2:ℕ))).mpr
   omega
  have adz:ZD bT aW:=by
   apply aax.coprime_dvd_left
   rw[A8]
   exact WD bT 2
  have afN :2∣bT:=by
   by_contra ajI
   have agr :ZD bT 2:=
    (YG.coprime_iff_not_dvd.mpr ajI).symm
   have afO:bT∈aam:=by
    exact ZB.mpr
     ⟨ZK.mpr ⟨Jr,ad_⟩,
        (Zj).mpr
          ⟨agr,adz⟩⟩
   apply o8
   apply UN odd
   exact Ze.mpr
    ⟨bT,afO,A8.symm⟩
  apply xh aD bU
  obtain ⟨k,hk⟩:=afN
  rw[A8,hk]
  exact ⟨k,by ring⟩
 change (∑ aD∈all,c8 aD)=
  (∑ bT∈odd,c8 bT)+
    ∑ bT∈aam,c8 (2*bT)
 calc
  (∑ aD∈all,c8 aD)=
     ∑ aD∈odd∪Qk,c8 aD:=by
    symm
    apply VO afM
    exact ad9
  _ = (∑ bT∈odd,c8 bT)+
     ∑ aD∈Qk,c8 aD:=
    WT BZ
  _ =_:=by
    congr 1
    unfold Qk
    rw[Tx]
    intro left _ right _ n3
    change 2*left=2*right at n3
    omega
end Erdos689
end
section
open Finset
namespace Erdos689
lemma Bq
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR a d aD aP dH:ℕ)
  (aV:∀ p∈S,p.Prime∧3<p)
  (bU:0<aD)
  (xh:4∣aD)
  (f4:ZD aP aD):
  c7 S b aR a d
   (aD,(aP:ℤ),(dH:ℤ))=0:=by
 unfold c7
 have ahS:
   gC S
    (aD,(aP:ℤ),(dH:ℤ))=
   gQ
    S aD aP (dH:ℤ) 0:=by
  simp[gC,
   gQ]
 rw [ahS,
  Ep
   S b aD aP aR a d (dH:ℤ) 0
   aV bU xh f4]
 simp
lemma BW
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d aD bC:ℕ)
  (τ ell:ℝ)
  (aV:∀ p∈S,p.Prime∧3<p)
  (bU:0<aD)
  (k9:0<bC)
  (xh:4∣aD):
  fG
   S b n aR a d aD bC τ ell=0:=by
 rw [jF
  S b n aR a d aD bC τ ell
   bU k9]
 have w8 :
   (∑ aP ∈ (ZC aD).filter
      (fun aP=>ZQ aP aD =1),
     ∑ dH ∈ ZC (∏ p∈S,p),
      c7
       S b aR a d
        (aD,(aP:ℤ),(dH:ℤ)))=0:=by
  apply Y1
  intro aP f4
  apply Y1
  intro dH pU
  exact Bq
   S b aR a d aD aP dH
   aV bU xh (ZB.mp f4).2
 rw[w8]
 ring
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def rW : Prop :=
 ∀ (S : Finset ℕ) (b:ℕ→ℕ) (J aR:ℕ) (τ ell:ℝ),
  (∀ p∈S,p.Prime∧3<p∧J<p∧b p % p≠0)→
  aR∈fD S b J→
  0 < τ → 0 <ell→τ+ell< (1:ℝ)/10→
    ∀ n : ℕ,
     0<aE n→
     0 <b7
      (fun m=>ZU (τ*(m:ℝ))) n→
     2 * ((∏ p∈S,p)*aE n)^2<
      b7
       (fun m=>ZU (τ*(m:ℝ))) n+1→
     jD
       S b n aR (aE n)
       (b7
         (fun m=>ZU (τ*(m:ℝ))) n) τ ell=
      (j_
        S b aR
        (fun m=>ZU (τ*(m:ℝ))) n τ ell).re
lemma rH
  (aW a d bT:ℕ)
  (ha:a∣aW) (hd:d∣aW)
  (gd:ZD bT (2*aW)):
  ZD bT (2*a*d):=by
 obtain ⟨oO,aV⟩:=
  (Zj).mp gd
 exact (Zj).mpr
  ⟨(Zj).mpr
   ⟨oO,aV.coprime_dvd_right ha⟩,
   aV.coprime_dvd_right hd⟩
lemma qv
  (cw bT:ℕ)
  (gd:ZD bT cw):
  ((aY
    cw bT:ℝ):ℂ)=
    (ZF bT:ℂ)/
     (ZT bT:ℂ)^2:=by
 rw [jA,
  if_pos gd,j7]
 push_cast
 rfl
lemma Cw
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d aD bC:ℕ) (τ ell:ℝ)
  (aV:∀ p∈S,p.Prime)
  (ha:a∣∏ p∈S,p) (hd:d∣∏ p∈S,p)
  (e4:∀ p∈S,¬ p∣aR)
  (cP:¬ ZD a d)
  (bU:0<aD)
  (k9:0<bC):
  fG
   S b n aR a d aD bC τ ell=0:=by
 rw [jF
  S b n aR a d aD bC τ ell
   bU k9]
 have w8 :
   (∑ aP ∈(ZC aD).filter
      (fun aP=>ZQ aP aD =1),
     ∑ dH ∈ZC (∏ p∈S,p),
      c7 S b aR a d
       (aD,(aP:ℤ),(dH:ℤ)))=0:=by
  apply Y1
  intro aP f4
  rw [F8
   S b aR a d aD aP bU aV,
   Er
    S b aR a d aD aV ha hd e4 cP]
  simp
 rw[w8,zero_mul]
lemma Br
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d bT bC:ℕ) (τ ell:ℝ)
  (aV:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p) (hd:d∣∏ p∈S,p)
  (had:ZD a d)
  (jP:aR< ∏ p∈S,p)
  (e4:∀ p∈S,¬ p∣aR)
  (hb:∀ p∈S,¬ p∣b p)
  (gd:0<bT)
  (m9:ZD bT (2*(∏ p∈S,p)))
  (k9:0<bC):
  fG
    S b n aR a d bT bC τ ell=
   (((cD S aR b a d*
      (a :ℝ)*d/
       (((∏ p∈S,p).totient:ℕ):ℝ)):ℝ):ℂ)*
     ((aY
       (2*(∏ p∈S,p)) bT:ℝ):ℂ)*
     (((dQ
       (c5 a n)
       (cT d n)
       (dG τ ell n)
       a (2 *d)).card:ℂ) -
         gG
          a d n bT bC τ ell):=by
 have adA:
   ZD (∏ p∈S,p) bT:=
  ((Zj.mp m9).2).symm
 rw [BU
  S b n aR a d bT bC τ ell aV
  ha hd had jP e4 hb gd adA
  (rH
    (∏ p∈S,p) a d bT ha hd m9)
  k9,
  qv
    (2*(∏ p∈S,p)) bT m9]
 push_cast
 ring
lemma Ac
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d bT bC:ℕ) (τ ell:ℝ)
  (aV:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p) (hd:d∣∏ p∈S,p)
  (had:ZD a d)
  (jP:aR< ∏ p∈S,p)
  (e4:∀ p∈S,¬ p∣aR)
  (hb:∀ p∈S,¬ p∣b p)
  (gd:0<bT)
  (m9:ZD bT (2*(∏ p∈S,p)))
  (k9:0<bC):
  fG
    S b n aR a d (2*bT) bC τ ell=
   (((cD S aR b a d*
      (a :ℝ)*d/
       (((∏ p∈S,p).totient:ℕ):ℝ)):ℝ):ℂ)*
     ((aY
       (2*(∏ p∈S,p)) bT:ℝ):ℂ)*
     (((dQ
       (c5 a n)
       (cT d n)
       (dG τ ell n)
       a (2 *d)).card:ℂ) -
         gG
          a d n (2*bT) bC τ ell):=by
 have acp:=
  Zj.mp m9
 rw [zE
  S b n aR a d bT bC τ ell aV
  ha hd had jP e4 hb gd acp.1.symm
  acp.2.symm
  (rH
    (∏ p∈S,p) a d bT ha hd m9)
  k9,
  qv
    (2*(∏ p∈S,p)) bT m9]
 push_cast
 ring
lemma Dz
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aR a d:ℕ) (lower :ℕ→ℕ) (τ ell:ℝ)
  (aV:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p) (hd:d∣∏ p∈S,p)
  (jP:aR< ∏ p∈S,p)
  (e4:∀ p∈S,¬ p∣aR)
  (hb:∀ p∈S,¬ p∣b p)
  (k9:0<b7 lower n)
  (xh : ∀ aD,
   aD ∈fo
    (∏ p∈S,p) (aE n)→
   4 ∣ aD →
    fG
     S b n aR a d aD
      (b7 lower n) τ ell=0):
  (∑ aD ∈ fo
     (∏ p∈S,p) (aE n),
    fG
     S b n aR a d aD
      (b7 lower n) τ ell)=
    (((cD S aR b a d*
       (a :ℝ)*d/
        (((∏ p∈S,p).totient:ℕ):ℝ)):ℝ):ℂ)*
      (k7
         (2*(∏ p∈S,p)) lower a d n τ ell+
        kT
         (2*(∏ p∈S,p)) lower a d n τ ell):=by
 classical
 let W:=∏ p∈S,p
 let P:=aE n
 let Q:=b7 lower n
 let ab5:ℂ:=
  (((cD S aR b a d*
    (a:ℝ)*d/(W.totient:ℝ)):ℝ):ℂ)
 let orbit:ℕ→ℂ:= fun aD =>
  fG
   S b n aR a d aD Q τ ell
 by_cases cP:ZD a d
 · have IG :=F9
    W P orbit (r8 S aV)
     xh
   change (∑ aD∈
    fo W P,orbit aD)=_
   rw[IG]
   have vF :
     (∑ bT∈(ZM 1 P).filter
        (fun bT=>ZD bT (2*W)),
       orbit bT)=
       ab5*k7
        (2*W) lower a d n τ ell:=by
    unfold k7
    rw[Zp,Zk]
    apply ZG rfl
    intro bT gd
    by_cases m9:ZD bT (2*W)
    · simp g7 [if_pos m9]
      have Jr :0<bT:=
       (ZK.mp gd).1
      dsimp[orbit,ab5,Q,W]
      rw [Br
       S b n aR a d bT (b7 lower n)
       τ ell aV ha hd cP jP e4 hb
       Jr m9 k9]
      unfold gG
       cQ
      ring
    · simp[jA,
       m9]
   have QH :
     (∑ bT∈(ZM 1 (P/2)).filter
        (fun bT=>ZD bT (2*W)),
       orbit (2*bT))=
       ab5*kT
        (2*W) lower a d n τ ell:=by
    unfold kT
    rw[Zp,Zk]
    apply ZG rfl
    intro bT gd
    by_cases m9:ZD bT (2*W)
    · simp g7 [if_pos m9]
      have Jr :0<bT:=
       (ZK.mp gd).1
      dsimp[orbit,ab5,Q,W]
      rw [Ac
       S b n aR a d bT (b7 lower n)
       τ ell aV ha hd cP jP e4 hb
       Jr m9 k9]
      unfold gG
       cQ
      ring
    · simp[jA,
       m9]
   rw[vF,QH]
   ring
 · have i6:cD
     S aR b a d=0:=by
    simp[cD,cP]
   change (∑ aD∈
    fo W P,orbit aD)=_
   simp[i6]
   apply Y1
   intro aD bU
   have gX:0<aD:=
    (ZK.mp (ZB.mp bU).1).1
   exact Cw
    S b n aR a d aD Q τ ell
    (fun p hp=> (aV p hp).1) ha hd e4 cP
    gX k9
lemma DA
  (S:Finset ℕ) (b:ℕ→ℕ) (J aR:ℕ)
  (aV:∀ p∈S,p.Prime)
  (e4:aR∈fD S b J):
  aR < ∏ p∈S,p∧
   ∀ p∈S,¬ p∣aR:=by
 classical
 unfold fD at e4
 obtain ⟨Pq,y3⟩:=ZB.mp e4
 refine ⟨ZI.mp Pq,?_⟩
 intro p hp
 have QZ:p∣∏ q∈S,q:=
  Z6 (fun q:ℕ=>q) hp
 have cP:=y3.1.coprime_dvd_right QZ
 exact (aV p hp).coprime_iff_not_dvd.mp cP.symm
lemma D4 :
  rW:=by
 classical
 intro S b J aR τ ell aV e4 lC j6 jL
  n dO k9 lA
 let W:=∏ p∈S,p
 let P:=aE n
 let lower :ℕ→ℕ:= fun m=>ZU (τ*(m:ℝ))
 let Q:=b7 lower n
 have iJ:∀ p∈S,p.Prime:= fun p hp=> (aV p hp).1
 have acq:∀ p∈S,p.Prime∧3<p:=
  fun p hp=> ⟨(aV p hp).1,(aV p hp).2.1⟩
 obtain ⟨jP,u9⟩:=
  DA
   S b J aR iJ e4
 have hb:∀ p∈S,¬ p∣b p:=by
  intro p hp pH
  exact (aV p hp).2.2.2
   (XO pH)
 rw [Iw
  S b n aR P Q τ ell iJ dO lA]
 unfold j_
 simp_rw[SD]
 apply ZG rfl
 intro a ha
 apply ZG rfl
 intro d hd
 have ajJ:a∣W:=(Zi.mp ha).1
 have ajK:d∣W:=(Zi.mp hd).1
 let orbit:ℕ→ℂ:= fun aD =>
  fG
   S b n aR a d aD Q τ ell
 have akZ :
   (∑ aD ∈ fo W P,
       ∑ aP ∈ (ZC aD).filter
         (fun aP=>ZQ aP aD =1),
        ∑ dH ∈ ZC W,
         iG
          S b n aR a d P Q τ ell
          (dD
            W aD aP
            (cW W dH)))=
       (∑ aD∈fo W P,
         orbit aD).re:=by
  rw[SD]
  apply ZG rfl
  intro aD bU
  obtain ⟨lQ,cP⟩:=
   ZB.mp bU
  obtain ⟨gX,oX⟩:=ZK.mp lQ
  exact zH
   S b n aR a d P Q aD τ ell iJ
       dO k9 lA gX oX cP
 have ak0 :=Dz
  S b n aR a d lower τ ell acq ajJ ajK
    jP u9 hb k9
    (fun aD bU xh=>
       BW
        S b n aR a d aD Q τ ell acq
        (ZK.mp
          (ZB.mp bU).1).1 k9 xh)
 change
  (∑ aD ∈ fo W P,
    ∑ aP ∈ (ZC aD).filter
        (fun aP=>ZQ aP aD =1),
       ∑ dH ∈ ZC W,
        iG
         S b n aR a d P Q τ ell
         (dD
           W aD aP
           (cW W dH)))=_
 rw[akZ]
 exact congrArg Complex.re ak0
lemma Cz
  (S:Finset ℕ) (τ ell:ℝ)
  (aV:∀ p∈S,p.Prime)
  (lC:0<τ) (j6:0<ell)
  (jL:τ+ell< (1:ℝ)/10):
  ∀ᶠ n:ℕ in atTop,ZU (τ*(n:ℝ))≤n:=by
 filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
 have wP:= ow
  S τ ell n aV hn lC.le j6.le (by linarith)
 unfold dS at wP
 omega
lemma zW
  (S:Finset ℕ) (b:ℕ→ℕ) (aR:ℕ)
  (τ ell:ℝ)
  (aV:∀ p∈S,p.Prime)
  (lC:0<τ) (j6:0<ell)
  (jL:τ+ell< (1:ℝ)/10):
  Tendsto
   (fun n :ℕ=>
    |(j_
         S b aR (fun m=>ZU (τ*(m:ℝ)))
         n τ ell).re -
     gO S b n aR τ ell| /
         (n:ℝ)^2)
   atTop (nhds 0):=by
 have Fh:=
  xG
   S b aR (fun m=>ZU (τ*(m:ℝ))) aV
   (Cz
     S τ ell aV lC j6 jL) τ ell
 apply Zq
  (Eventually.of_forall fun n=>by positivity)
  (Eventually.of_forall fun n=>?_) Fh
 apply div_le_div_of_nonneg_right _ (by positivity)
 have q5 :=Xk
  (j_
    S b aR (fun m=>ZU (τ*(m:ℝ))) n τ ell -
     ((gO
       S b n aR τ ell:ℝ):ℂ))
 simpa g7 [Vr,Complex.ofReal_re] using q5
lemma Db
  (Iz:rW)
  (S:Finset ℕ) (b:ℕ→ℕ) (J aR:ℕ) (τ ell:ℝ)
  (aV:
    ∀ p∈S,p.Prime∧3<p∧J<p∧b p % p≠0)
  (e4:aR∈fD S b J)
  (lC:0<τ) (j6:0<ell)
  (jL:τ+ell< (1:ℝ)/10):
  Tendsto
    (fun n : ℕ=>
     |jD
          S b n aR (aE n)
          (b7
            (fun m=>ZU (τ*(m:ℝ))) n) τ ell -
      gO S b n aR τ ell| /
          (n:ℝ)^2)
    atTop (nhds 0):=by
 have iJ:∀ p∈S,p.Prime:= fun p hp=> (aV p hp).1
 have Bw:=lD τ lC
 have lA:=sw
  (fun m=>ZU (τ*(m:ℝ))) (τ/2) (by positivity)
    Bw (∏ p∈S,p)
 have jS:=
  zW
   S b aR τ ell iJ lC j6 jL
 apply WL _ jS
 filter_upwards
  [iE.eventually
   (eventually_gt_atTop (0:ℕ)),lA] with n dO aom
 have hW:0< ∏ p∈S,p:=
  ZL fun p hp=> (iJ p hp).pos
 have k9:0<b7
   (fun m=>ZU (τ*(m:ℝ))) n:=by
  have jY:0< (∏ p∈S,p)*aE n:=
   YW hW dO
  nlinarith
 rw [Iz S b J aR τ ell aV e4 lC j6 jL
  n dO k9 aom]
lemma Ak (hOMAStop1:_root_.v8)
  (Iz:rW):
  n6:=by
 intro S b J τ ell aV lC j6 jL aR e4
 have iJ:∀ p∈S,p.Prime:= fun p hp=> (aV p hp).1
 have mL:=
  (Bk (hOMAStop1:=hOMAStop1))
    S b J aR τ ell iJ e4 lC j6 jL
 have Q6:=Db
  Iz S b J aR τ ell aV e4 lC j6 jL
 exact oQ
   (fun n =>gP
     S b n J aR (aE n)
       (b7
         (fun m=>ZU (τ*(m:ℝ))) n) τ ell)
   (fun n=>gO
     S b n aR τ ell)
   (fun n =>jD
     S b n aR (aE n)
       (b7
         (fun m=>ZU (τ*(m:ℝ))) n) τ ell)
   mL Q6
lemma v5 (hOMAStop1:_root_.v8):
  n6:=by
 exact (Ak (hOMAStop1:=hOMAStop1))
  D4
lemma Bv (hOMAStop1:_root_.v8):
  qg:=by
 exact K6.mp
  (v5 (hOMAStop1:=hOMAStop1))
lemma zX (hOMAStop1:_root_.v8):
  m7:=by
 exact tL
  (Bv (hOMAStop1:=hOMAStop1))
lemma CH (hOMAStop1:_root_.v8) (hOMAStop2:_root_.Oq):
  qC:=by
 exact (s4 (hOMAStop2:=hOMAStop2))
  (zX (hOMAStop1:=hOMAStop1))
end Erdos689
end
theorem OMA.solution:OMA.R_erdos_689_R1_H3_R1.H1:=by
 intro h1 h2 M R hM hR
 obtain rfl:M=Erdos689.Me:=
  funext fun S=>funext fun b=>funext fun n=>funext fun τ=>funext fun l=>funext fun e=>
   propext (hM S b n τ l e)
 obtain rfl:R=Erdos689.q6:=
  funext fun S=>funext fun b=>funext fun J=>funext fun r=>propext (hR S b J r)
 exact Erdos689.xT
  (Erdos689.z4
    (Erdos689.CH (hOMAStop1:=h1) (hOMAStop2:=h2)))
