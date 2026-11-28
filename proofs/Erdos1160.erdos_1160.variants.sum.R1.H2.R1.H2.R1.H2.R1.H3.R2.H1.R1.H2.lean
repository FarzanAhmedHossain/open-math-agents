import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1
import Mathlib
-- MULT3 (Li-Qiao Prop 13.1-13.2, class 3, delta = 0): the H2Dev library closure in one file; comments
-- stripped, unused declarations pruned, local names shortened (Q*), Mathlib aliases (Z*), whitespace compacted.
open Subgroup renaming closure → ZA, subset_closure → ZD, closure_le → ZE, mem_sup_left → ZK, mem_sup_right → ZL, mem_top → ZO, closure_mono → ZS, mem_subgroupOf → ZT, mem_map → Zj, commutator_mem_commutator → Zo, mem_comap → Zp, card_mul_index → Z4, commutator_le → Z7, card_subgroup_dvd_card → YC, card_le_of_le → YG, zpowers → YQ, eq_of_le_of_card_ge → YS, nilpotent_iff_lowerCentralSeries → Yh, one_mem → Yl, card_top → Yn, mul_mem → Yq, commutator_mono → XE, subgroupOfEquivOfLe → XM, mem_zpowers → Xc, pow_mem → Xm, closure_univ → X4, mem_bot → WB, card_dvd_of_le → WU, list_prod_mem → Wb, card_bot → Wf, mul_mem_cancel_right → Ww, card_eq_card_quotient_mul_card_subgroup → VO, mem_zpowers_iff → VZ, mem_map_of_mem → Vi, comap_map_eq → V8, mul_mem_sup → UE, coe_subtype → UF, closure_eq → UR, zpowers_le → UU, relIndex_mul_index → T7, card_le_card_group → T9, commutator_comm → SX, map_commutator → Sa, subgroupOf_inj → Sb, closure_empty → Sz, closure_union → S7, rank_congr → Ri, zpow_mem → Ry, inv_mem → PH, mem_sup → PS
open Nat renaming card → ZB, mul_le_mul_right → Za, pow_right_injective → Zd, prime_two → Ze, pow_le_pow_right → Zk, mul_le_mul → Zr, zero_le → Zv, card_eq_fintype_card → YA, card_congr → YJ, card_le_card_of_surjective → YO, log → YZ, add_sub_cancel_left → Yb, eq_of_mul_eq_mul_right → Yc, eq_zero_or_pos → Yj, dvd_prime_pow → Yp, card_le_card_of_injective → Yy, add_sub_cancel → XI, zero_add → XL, pow_le_pow_left → XR, lt_or_ge → XU, le_succ → XV, lt_succ_self → XZ, not_lt_zero → Xg, card_pos → Xi, card_fin → Xk, card_fun → Xl, card_coe_set_eq → Xt, mod_eq_of_lt → Xw, pos_of_ne_zero → X7, pow_dvd_pow_iff_le_right → X8, sInf_le → WK, eq_of_mul_eq_mul_left → WR, div_add_mod → Wa, sInf_mem → Wr, lt_succ_of_le → Ws, add_sub_of_le → Wt, div_lt_iff_lt_mul → W2, mod_lt → W3, le_add_right → W5, card_prod → W7, add_lt_add_left → VN, mul_le_mul_left → VR, Prime → Vd, sub_add_cancel → Vf, lt_pow_succ_log_self → V6, strong_induction_on → V9, cast_smul_eq_nsmul → UJ, sub_zero → UK, cast_sub → UN, choose_succ_succ' → Uq, choose_one_right → U6, bijective_iff_surjective_and_card → TB, add_le_add_left → TE, card_zmod → TP, add_zero → T8, le_induction → SJ, findGreatest → SO, sub_le → S9, exists_eq_add_of_le → Rw, cast_one → Rz, zero_mul → R8, findGreatest_spec → PI, card_pi → Pa, div_mul_cancel → OC, gcd_eq_gcd_ab → OE, lt_succ_of_lt → OF, card_zpowers → OU, cast_nonneg → Om
open Additive renaming ofMul → ZC, toMul → ZW
open Set renaming range → ZF, Iio → ZH, toFinite → Zl, ncard_le_ncard_of_injOn → YM, ncard_le_ncard → Yk, ncard_eq_toFinset_card → Yt, mem_Iio → Yw, ncard_empty → Y3, range_comp → WJ, InjOn → WP, mem_singleton_iff → Wz, ncard_coe_finset → VF, mem_iUnion₂ → VJ, singleton_subset_iff → V0, mem_setOf_eq → UA, mem_insert_of_mem → Uk, image_mono → Uw, ncard_union_le → Tj, mem_range_self → Tk, ncard_image_le → Tm, mem_singleton → Tx, mk_mem_prod → Sj, mem_insert → RA, image_univ → RD, univ → RG, ncard_prod → RM, mem_empty_iff_false → Rm, mem_Ici → PY, ncard_singleton → P5, mem_insert_iff → P9, finite_range → OY, image_empty → Ob
open QuotientGroup renaming mk' → ZG, mk_surjective → Z3, mk → Z6, mk'_surjective → YI, ker_mk' → YV, mk'_apply → YY, eq_one_iff → Yf, quotientKerEquivOfSurjective → Xj, eq → WX, mk_pow → Wg
open Finset renaming mem_filter → ZI, range → ZM, univ → ZU, mem_univ → Zb, mem_range → Zt, sum_congr → Zw, sum_le_sum → Z9, card_univ → Y4, sum_const → Y5, mem_coe → Y9, prod_pow_eq_pow_sum → XB, card_image_of_injective → XG, mem_product → XH, card_sdiff_add_card_eq_card → XX, sum_filter → Xd, card_range → Xf, induction_on → Xn, mem_of_mem_erase → Xo, mem_image → Xp, mem_sdiff → Xq, ne_of_mem_erase → Xx, sum_add_distrib → Xy, filter_eq_empty_iff → WC, mem_erase → WI, card_eq_sum_card_fiberwise → Wd, sum_mul → Wi, coe_univ → W8, card_le_card → VB, range_orderEmbOfFin → VL, coe_insert → Ve, mem_image_of_mem → Vr, exists_max_image → Vt, mul_prod_erase → UC, card_image_le → UZ, prod_le_prod' → Ud, sum_eq_single → Ue, card_filter_add_card_filter_not → Uh, prod_congr → TQ, sum_insert → TV, coe_image → Tu, card_pos → SF, card_insert_eq_ite → Se, set_biUnion_insert → Sh, card_erase_of_mem → Sm, exists_min_image → RB, sum_sub_distrib → RZ, card_filter_le → Rd, disjoint_left → Rr, card_eq_zero → R5, filter_congr → R6, card_filter → PN, Ico → PV, mem_insert → PZ, card_empty → Pk, sum_apply → Py, sum_empty → P7, sum_comm → OD, mul_sum → OH, mem_Ico → OL, le_sup → OV
open Abelianization renaming of → ZJ, lift → YN, ker_of → WV, hom_ext → Tv
open QuotientAddGroup renaming mk → ZP, mk_surjective → UG, eq → Od, lift → Oe, mk_zero → Oi, mk_add → Oj, mk_zsmul → Ol
open Submodule renaming span → ZQ, subset_span → Z1, span_le → YU, mem_top → XK, mem_map → WZ, zero_mem → VA, smul_mem → VE, mem_bot → VS, mem_map_of_mem → VY, finrank_sup_add_finrank_inf_eq → V5, mem_inf → U7, map_subtype_top → SG, map_eq_top_iff → SP, exists_isCompl → SU, finrank_le → RI, map_span → Rh, add_mem → Rj, neg_mem → Rk, mem_sup → Ru, map → Pw
open List renaming ofFn → ZR, mem_ofFn' → XC, prod_eq_one → Xv, map_ofFn → Vv, ofFn_succ → Ut, prod_cons → S5, ofFn_zero → S6, ofFn_injective → Pd, prod_append → OI, prod_ofFn → Oc
open Group renaming rank → ZV, IsNilpotent → XN, rank_spec → SN
open Multiplicative renaming ofAdd → Zi, toAdd → Vk
open MonoidHom renaming mem_ker → Zm, flip_apply → YB, comp_apply → Y0, mul_apply → Y8, eq_of_eqOn_dense → XS, map_closure → XT, mk' → WL, one_apply → UL, fst → SK, snd → SM, comap_ker → RQ, mem_range → RW
open Function renaming Surjective → Zn, Injective → Z8, Bijective → Ur, comp_def → U9
open Fintype renaming card → Zq, card_fin → Zz, card_coe → WG, card_sigma → U4, sum_sigma → TD, card_prod → TI, ofFinite → Tf, card_le_of_injective → Tz, card_subtype → Rg, card_pi → P6
open Subtype renaming ext → Zu, val → XJ
open Finite renaming of_surjective → Zy, of_injective → YH, equivFin → Xz, of_equiv → SI
open CategoryTheory renaming isIsomorphicSetoid → YF
open IsPGroup renaming of_card → YK
open Fin renaming ext → YL, sum_univ_eq_sum_range → XF, lt_def → XO, sum_univ_three → Vh, succ_lt_succ_iff → Uz, cast → U5, le_def → TZ, val → Ty, castLE → RJ, sum_univ_castSucc → PL, sum_univ_zero → OJ, coe_castSucc → OW, not_lt_zero → Oa
open Quotient renaming mk → Yd, sound → Pt
open Classical renaming choose_spec → Ym, choose → XP, epsilon_spec → Sd, epsilon → Rq
open DFunLike renaming coe_injective → Yr
open MulEquiv renaming symm_apply_apply → Yv, ofBijective → RU, toGrpIso → R7
open Module renaming Finite → Yx, finrank → WA, finBasisOfFinrankEq → WD, finrank_fin_fun → Wh, natCard_eq_pow_finrank → W0
open Pi renaming single → Yz, add_apply → Vc, basisFun → Vz, single_apply → Um, smul_apply → Te, sub_apply → SH, basisFun_apply → OX
open Or renaming inl → Y7, inr → XQ
open SetLike renaming mem_coe → Xb, coe_injective → X6
open LinearMap renaming add_apply → WH, smul_apply → RK, mem_range → Ra, mem_ker → Ro, range → PX, mk₂ → Pz
open CategoryTheory.InducedCategory renaming isoMk → Wj
open Real renaming rpow_natCast → Wl, rpow_le_rpow_of_exponent_le → Wm, rpow_add → Vw, logb → OM
open LinearEquiv renaming finrank_map_eq → W6, range → RV
open Prod renaming fst → W9, ext → V7, mk → Tn, snd → PO
open AddCommGroup renaming zmodModule → VK
open SubgroupClass renaming coe_pow → Vg
open Equiv renaming symm_apply_apply → UB, range_eq_univ → U3, apply_symm_apply → Rb, ofBijective → Pq
open Iff renaming rfl → U8
open And renaming intro → TA
open Subgroup.Normal renaming conj_mem → TJ
open Nat.Prime renaming coprime_iff_not_dvd → TK
open Module.Free renaming of_divisionRing → TN
open AddSubgroup renaming toZModSubmodule → TU
open Subgroup.NormalizerCondition renaming normal_of_coatom → Sl
open OneMemClass renaming coe_one → S8
open Composition renaming blocks → RH
open AddMonoidHom renaming mk' → RY
open ZMod renaming natCast_zmod_val → R4
open Sigma renaming mk → R9
open RingHom renaming id_apply → Pe
open Matrix renaming mulVec_add → Ph
open Int renaming emod_lt_of_pos → P8, emod_nonneg → OZ
alias Z5:=le_sup_right
alias YD:=le_rfl
alias YP:=map_mul
alias YW:=map_commutatorElement
alias Yo:=eq_top_iff
alias Y6:=pow_zero
alias XD:=pow_pos
alias Xh:=pow_add
alias Xr:=pow_succ
alias X5:=pow_mul
alias X9:=map_one
alias WE:=commutator_def
alias WM:=le_sup_left
alias WO:=zpow_natCast
alias WS:=le_trans
alias WT:=le_of_eq
alias Wn:=one_mul
alias Wq:=map_inv
alias VG:=pow_succ'
alias VT:=lt_of_le_of_lt
alias Vm:=mul_right_cancel
alias Vq:=lt_trichotomy
alias UH:=mul_one
alias UO:=lt_irrefl
alias UQ:=mul_assoc
alias Uj:=lt_trans
alias Uv:=eq_inv_of_mul_eq_one_left
alias TW:=zpow_mul
alias TY:=pow_card_eq_one'
alias Tw:=le_refl
alias SD:=sup_le_sup_left
alias SY:=finrank_top
alias SZ:=pow_ne_zero
alias RO:=map_list_prod
alias RP:=coe_basisOfTopLeSpanOfCardEqFinrank
alias ON:=zpow_add
alias OO:=zpow_mem
alias OP:=inv_mul_cancel
alias OQ:=top_sup_eq
alias OT:=add_dotProduct
namespace OMA.SimsLite
universe u v
section NF
variable {G:Type u} [Group G] {H:Type v} [Group H]
def nf:List G→(ℕ→ℕ)→G
  | [],_=>1
  | b::l,e=>nf l (λk=>e (k+1))*b^(e 0)
@[simp] lemma aeJ (e:ℕ→ℕ):nf ([]:List G) e=1:=rfl
@[simp] lemma aeG (b:G) (l:List G) (e:ℕ→ℕ):nf (b::l) e=nf l (λk=>e (k+1))*b^(e 0):=rfl
end NF
section Suffix
variable {G:Type u} [Group G]
end Suffix
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section Comm
variable {D:Type u} [Group D]
abbrev lcs (D:Type u) [Group D] (n:ℕ):Subgroup D:=(⊤:Subgroup D).lowerCentralSeries n
lemma lcs_zero:lcs D 0=⊤:=rfl
lemma lcs_succ (n:ℕ):lcs D (n+1)=⁅lcs D n,⊤⁆:=rfl
lemma KR (n:ℕ):lcs D (n+1)=⁅(⊤:Subgroup D),lcs D n⁆:=by rw[lcs_succ,SX]
lemma bC {a b:ℕ} (h:a≤b):lcs D b≤lcs D a:=Subgroup.lowerCentralSeries_antitone (⊤:Subgroup D) h
lemma a8 {n:ℕ} {x:D} (hx:x∈lcs D n) (g:D):⁅x,g⁆∈lcs D (n+1):=by rw[lcs_succ];exact Zo hx (ZO g)
lemma bF {n:ℕ} (g:D) {x:D} (hx:x∈lcs D n):⁅g,x⁆∈lcs D (n+1):=by rw[KR];exact Zo (ZO g) hx
def zn (N:Subgroup D) [N.Normal] (x:D):Subgroup D where
  carrier :={g | ⁅x,g⁆∈N}
  one_mem':=by show ⁅x,(1:D)⁆∈N;rw[commutatorElement_one_right];exact N.one_mem
  mul_mem':=by intro g h hg hh;show ⁅x,g*h⁆∈N;have e:⁅x,g*h⁆=⁅x,g⁆*(g*⁅x,h⁆*g⁻¹):=(by simp only[commutatorElement_def];group);rw[e];exact N.mul_mem hg (‹N.Normal›.conj_mem _ hh g)
  inv_mem':=by intro g hg;show ⁅x,g⁻¹⁆∈N;have e:⁅x,g⁻¹⁆=g⁻¹*⁅x,g⁆⁻¹*g⁻¹⁻¹:=(by simp only[commutatorElement_def];group);rw[e];exact ‹N.Normal›.conj_mem _ (N.inv_mem hg) g⁻¹
lemma mD {N:Subgroup D} [N.Normal] {x g:D}:g∈zn N x↔⁅x,g⁆∈N:=U8
lemma b8 {N:Subgroup D} {x g:D} (h:⁅x,g⁆∈N):⁅g,x⁆∈N:=by rw[← commutatorElement_inv];exact N.inv_mem h
lemma iO {N:Subgroup D} [N.Normal] {A B:Set D} (h:∀ a∈A,∀ b∈B,⁅a,b⁆∈N):⁅ZA A,ZA B⁆≤N:=by have hB:∀ a∈A,ZA B≤zn N a:=(λa ha=> (ZE (zn N a)).mpr λb hb=>h a ha b hb);rw[Z7];intro x hx y hy;have hA:ZA A≤zn N y:=(ZE (zn N y)).mpr (λa ha=>b8 (hB a ha hy));exact b8 (hA hx)
lemma d8 {K:Subgroup D} {n:ℕ} (h1:lcs D (n+1)≤K) (h2:K≤lcs D n):K.Normal:=by constructor;intro k hk g;have e:g*k*g⁻¹=⁅g,k⁆*k:=(by simp only[commutatorElement_def];group);rw[e];exact K.mul_mem (h1 (bF g (h2 hk))) hk
lemma qW {K:Subgroup D} (h1:lcs D 1≤K):K.Normal:=d8 (n:=0) h1 le_top
lemma s5 (N:Subgroup D) [N.Normal] {A B C:Subgroup D} (h1:⁅⁅B,C⁆,A⁆≤N) (h2:⁅⁅C,A⁆,B⁆≤N):⁅⁅A,B⁆,C⁆≤N:=by
 have key:∀ X Y Z:Subgroup D,⁅⁅X,Y⁆,Z⁆≤N↔
     ⁅⁅X.map (ZG N),Y.map (ZG N)⁆,
       Z.map (ZG N)⁆=⊥:=by
  intro X Y Z
  rw[← Sa, ← Sa,Subgroup.map_eq_bot_iff,YV]
 rw[key]at h1 h2⊢;exact Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2
lemma yT:∀ (b a:ℕ),⁅lcs D a,lcs D b⁆≤lcs D (a+b+1)
  | 0,a=>by rw[lcs_zero, ← lcs_succ]
  | b+1,a=>by rw[lcs_succ b,SX];have h1:⁅⁅(⊤:Subgroup D),lcs D a⁆,lcs D b⁆≤lcs D (a+(b+1)+1):=(by rw[← KR];have:=yT b (a+1);rwa[show a+1+b+1=a+(b+1)+1 by omega]at this);have h2:⁅⁅lcs D a,lcs D b⁆,(⊤:Subgroup D)⁆≤lcs D (a+(b+1)+1):=(by rw[show a+(b+1)+1=a+b+1+1 by omega,lcs_succ];exact XE (yT b a) YD);exact s5 _ h1 h2
lemma dY {a b:ℕ} {x y:D} (hx:x∈lcs D a) (hy:y∈lcs D b):⁅x,y⁆∈lcs D (a+b+1):=yT b a (Zo hx hy)
lemma jF (x y z:D):⁅x,y *z⁆=⁅x,y⁆*⁅y,⁅x,z⁆⁆*⁅x,z⁆:=by simp only[commutatorElement_def];group
lemma gX (x y z:D):⁅y *z,x⁆=⁅y,⁅z,x⁆⁆*⁅z,x⁆*⁅y,x⁆:=by simp only[commutatorElement_def];group
lemma wP {W:Subgroup D} (hW:lcs D 2≤W) {x y z:D} (hxz:⁅x,z⁆∈W):⁅x,y *z⁆∈W↔⁅x,y⁆∈W:=by have h3:⁅y,⁅x,z⁆⁆∈W:=hW (bF y (bF (n:=0) x (ZO z)));rw[jF,Ww W hxz,Ww W h3]
lemma Ak {W:Subgroup D} (hW:lcs D 2≤W) {x y z:D} (Ow:⁅y,x⁆∈W):⁅y *z,x⁆∈W↔⁅z,x⁆∈W:=by have h3:⁅y,⁅z,x⁆⁆∈W:=hW (bF y (bF (n:=0) z (ZO x)));rw[gX,Ww W Ow,Subgroup.mul_mem_cancel_left W h3]
end Comm
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section Code
abbrev Shape (m:ℕ):Type:=(Fin m→Fin (m+1))×(Fin m→Option (Option (Fin m×Fin m)))×(Fin m→Option (Fin m))×(Fin m→Fin m)
variable {m:ℕ}
def Shape.lv (s:Shape m) (i:Fin m):ℕ:=s.1 i
def Shape.df (s:Shape m) (i:Fin m):Option (Option (Fin m×Fin m)):=s.2.1 i
def Shape.cidx (s:Shape m) (i:Fin m):Option (Fin m):=s.2.2.1 i
def Shape.st (s:Shape m) (i:Fin m):ℕ:=s.2.2.2 i
noncomputable def Shape.Q5 (s:Shape m):ℕ:=ZB {i:Fin m//(s.cidx i).isSome}
structure Shape.Valid (s:Shape m):Prop where
  mono:∀ i j:Fin m,i≤j→s.lv i≤ s.lv j
  free:∀ i,s.df i=none→s.lv i=0
  pow:∀ i,s.df i=some none→∃ h:0< i.val,s.lv ⟨i.val - 1,VT (S9 _ _) i.isLt⟩=s.lv i∧(s.lv i=1→s.st i=s.st ⟨i.val - 1,VT (S9 _ _) i.isLt⟩)
  comm:∀ i a b,s.df i=some (some (a,b))→a< i∧b< i∧(s.cidx b).isSome∧s.lv i=s.lv a+1∧(s.lv i=1→∃ ka kb:Fin m,s.cidx a=some ka∧s.cidx b=some kb∧ka<kb∧kb.val=s.st i)
  core:∀ i (k:Fin m),s.cidx i=some k→s.df i=none∧k.val<s.Q5
  aej:∀ i j (k:Fin m),s.cidx i=some k→s.cidx j=some k→i=j
  steps:∀ β,1≤β→β<s.Q5→∃ i,s.lv i=1∧s.st i=β
  adN:∀ i,s.lv i=1→1≤ s.st i∧s.st i<s.Q5
def Shape.adY (s:Shape m):Fin 4×Fin m×Fin m×Fin m→Prop
  | (κ,i,k,j)=>
    (κ.val=0∧k=i∧i<j)∨
    (κ.val=1∧s.lv i=0∧s.lv k=0∧i<k∧1≤ s.lv j)∨
    (κ.val=2∧s.lv i=1∧(∃ c:Fin m,s.cidx k=some c∧c.val≤ s.st i)∧2≤ s.lv j)∨
    (κ.val=3∧2≤ s.lv i∧(s.cidx k).isSome∧s.lv i+1≤ s.lv j)
def Shape.Idx (s:Shape m):Type:={q:Fin 4×Fin m×Fin m×Fin m//s.adY q}
instance (s:Shape m):Finite s.Idx:=Subtype.finite
def Code (p m:ℕ):Type:=Σ s:{s:Shape m//s.Valid},(s.1.Idx→Fin p)
instance (p m:ℕ):Finite (Code p m):=by unfold Code;infer_instance
end Code
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section Lie
variable {D:Type u} [Group D]
abbrev iE (E:ℕ→ Set D) (l:ℕ):Subgroup D:=ZA (E l)⊔lcs D (l+1)
lemma jA {E:ℕ→ Set D} {l:ℕ} {x:D} (h:x∈lcs D (l+1)):x∈iE E l:=ZL h
lemma abY {E:ℕ→ Set D} (C7:∀ w,1≤w→ZA (E w)≤lcs D w) {l:ℕ} (hl:1≤l):iE E l≤lcs D l:=sup_le (C7 l hl) (bC (XV l))
lemma N5 {E:ℕ→ Set D} (C7:∀ w,1≤w→ZA (E w)≤lcs D w) {l:ℕ} (hl:1≤l):(iE E l).Normal:=d8 (n:=l) Z5 (abY C7 hl)
lemma kG {N:Subgroup D} [N.Normal] {S:Set D} {L:Subgroup D} {g:D} (hS:∀ x∈S,⁅x,g⁆∈N) (hL:∀ x∈L,⁅x,g⁆∈N):∀ x∈ZA S⊔L,⁅x,g⁆∈N:=by have cO:ZA S⊔L≤zn N g:=sup_le ((ZE (zn N g)).mpr λy hy=>mD.mpr (b8 (hS y hy))) (λy hy=>mD.mpr (b8 (hL y hy)));intro x hx;exact b8 (mD.mp (cO hx))
lemma sW {N:Subgroup D} [N.Normal] {S:Set D} {L:Subgroup D} {x:D} (hS:∀ g∈S,⁅x,g⁆∈N) (hL:∀ g∈L,⁅x,g⁆∈N):∀ g∈ZA S⊔L,⁅x,g⁆∈N:=λg hg=>b8 (kG (N:=N) (S:=S) (L:=L) (g:=x) (λy hy=>b8 (hS y hy)) (λy hy=>b8 (hL y hy)) g hg)
lemma rF {N:Subgroup D} [N.Normal] {K:Subgroup D} {S:Set D} (h:∀ x∈K,∀ s∈S,⁅x,s⁆∈N):⁅K,ZA S⁆≤N:=by have h':=iO (N:=N) (A:=(K:Set D)) (B:=S) (λx hx s hs=>h x (Xb.mp hx) s hs);rwa[UR]at h'
lemma s4 (N K K':Subgroup D) [N.Normal] [K.Normal] [K'.Normal] {a b c:D} (hbc:⁅b,c⁆∈K) (hKa:∀ z∈K,⁅z,a⁆∈N) (hca:⁅c,a⁆∈K') (aef:∀ z∈K',⁅z,b⁆∈N):⁅⁅a,b⁆,c⁆∈N:=by have hBC:⁅ZA ({b}:Set D),ZA ({c}:Set D)⁆≤K:=iO λx hx y hy=>(by rw[Wz]at hx hy;rw[hx,hy];exact hbc);have hCA:⁅ZA ({c}:Set D),ZA ({a}:Set D)⁆≤K':=iO λx hx y hy=>(by rw[Wz]at hx hy;rw[hx,hy];exact hca);have h1:⁅⁅ZA ({b}:Set D),ZA ({c}:Set D)⁆,ZA ({a}:Set D)⁆≤N:=(XE hBC YD).trans (rF λz hz s hs=>by rw[Wz]at hs;rw[hs];exact hKa z hz);have h2:⁅⁅ZA ({c}:Set D),ZA ({a}:Set D)⁆,ZA ({b}:Set D)⁆≤N:=(XE hCA YD).trans (rF λz hz s hs=>by rw[Wz]at hs;rw[hs];exact hKa z hz);have h3:=s5 N h1 h2;exact h3 (Zo (Zo (ZD (Tx a)) (ZD (Tx b))) (ZD (Tx c)))
lemma M4 (t:ℕ) (u:ℕ→D) (P:Set (ℕ×ℕ)) (E:ℕ→ Set D) (EE:E 1=(λab:ℕ×ℕ=> ⁅u ab.1,u ab.2⁆) '' P) (lH:∀ w,1≤w→∀ x∈E (w+1),∃ y∈ZA (E w),∃ b<t,x =⁅y,u b⁆):∀ w,1≤w→ZA (E w)≤lcs D w:=by
  intro w hw;induction w,hw using SJ with
  | base=>
    refine (ZE (lcs D 1)).mpr ?_
    intro x hx
    rw[EE]at hx
    obtain ⟨ab, -,rfl⟩:=hx
    exact a8 (n:=0) (ZO (u ab.1)) (u ab.2)
  | succ w hw ih=>
    refine (ZE (lcs D (w+1))).mpr ?_
    intro x hx
    obtain ⟨y,hy,b, -,rfl⟩:=lH w hw x hx
    exact a8 (ih hy) (u b)
lemma KZ (t:ℕ) (u:ℕ→D) (H1:Set D) (P:Set (ℕ×ℕ)) (E:ℕ→ Set D) (hP:∀ ab∈P,ab.1<ab.2∧ab.2<t) (EE:E 1=(λab:ℕ×ℕ=> ⁅u ab.1,u ab.2⁆) '' P) (lH:∀ w,1≤w→∀ x∈E (w+1),∃ y∈ZA (E w),∃ b<t,x =⁅y,u b⁆) (zL:ZA H1⊔lcs D 1=⊤) (hH1:∀ x∈H1,∀ y∈H1,⁅x,y⁆∈ZA (E 1)⊔lcs D 2) (hH2:∀ ab∈P,∀ k≤ab.2,⁅⁅u ab.1,u ab.2⁆,u k⁆∈ZA (E 2)⊔lcs D 3) (hH3:∀ w,2≤w→∀ x∈E w,∀ k<t,⁅x,u k⁆∈ZA (E (w+1))⊔lcs D (w+2)):∀ w,1≤w→lcs D w≤ZA (E w)⊔lcs D (w+1):=by
  have C7:=M4 t u P E EE lH;have E5:∀ l,1≤l→(iE E l).Normal:=(λl hl=>N5 C7 hl);have lT:∀ a b:D,⁅a,b⁆∈lcs D 1:=(λa b=>a8 (n:=0) (ZO a) b);have hg:∀ g:D,g∈ZA H1⊔lcs D 1:=λg=>(by rw[zL];exact ZO g);have BT:lcs D 1≤ iE E 1:=by have:=E5 1 YD;rw[show lcs D 1=⁅(⊤:Subgroup D),⊤⁆ from lcs_succ 0,Z7];intro x _ g _;refine kG ?_ ?_ x (hg x);(· intro y hy;refine sW ?_ ?_ g (hg g);(· intro h hh;exact hH1 y hy h hh);· intro h hh;exact jA (bF y hh));· intro y hy;exact jA (a8 hy g)
  have hB1:∀ k,k<t→∀ x∈iE E 1,⁅x,u k⁆∈iE E 2:=by
   have:=E5 1 YD;have:=E5 2 (by omega);intro k;induction k using V9 with
   | _ k ih=>
     intro hk
     refine kG ?_ ?_
     · intro z hz;rw[EE]at hz;obtain ⟨ab,hab,rfl⟩:=hz;obtain ⟨adU,ab9⟩:=hP ab hab;show ⁅⁅u ab.1,u ab.2⁆,u k⁆∈iE E 2;by_cases hkb:k≤ab.2;(· exact hH2 ab hab k hkb);· exact hH2 ab hab k hkb
     · intro z hz;exact jA (a8 hz (u k))
  have hB:∀ l,1≤l→∀ k,k<t→∀ x∈iE E l,⁅x,u k⁆∈iE E (l+1):=(by intro l hl k hk;rcases XU l 2 with (h | h);(· have GR:l=1:=(by omega);subst GR;exact hB1 k hk);· have GR:l=1:=(by omega);refine kG ?_ ?_;(· intro z hz;exact hH3 l h z hz k hk);· exact hH2 ab hab k hkb;exact jA (a8 hz (u k)));have acK:∀ l,1≤l→(∀ x∈E l,∀ h∈H1,⁅x,h⁆∈iE E (l+1))→∀ x∈iE E l,∀ g:D,⁅x,g⁆∈iE E (l+1):=by intro l hl dV x hx g;have:=E5 (l+1) (by omega);refine kG ?_ ?_ x hx;(· have GR:l=1:=(by omega);refine sW ?_ ?_ g (hg g);(· intro z hz;exact dV y hy h hh);· exact hH2 ab hab k hkb;exact jA (dY (C7 l hl (ZD hy)) hh));· intro y hy;exact jA (a8 hy g)
  have hA:∀ l,1≤l→∀ x∈iE E l,∀ g:D,⁅x,g⁆∈iE E (l+1):=by
   intro l hl;induction l,hl using SJ with
   | base=>
     refine acK 1 YD ?_
     have:=E5 1 YD
     have:=E5 2 (by omega)
     intro x hx h _
     rw[EE]at hx
     obtain ⟨ab,hab,rfl⟩:=hx
     obtain ⟨adU,ab9⟩:=hP ab hab
     exact s4 (iE E 2) (iE E 1) (iE E 1) (a:=u ab.1) (b:=u ab.2) (c:=h) (BT (lT _ _)) (hB 1 YD ab.1 (by omega)) (BT (lT _ _)) (hB 1 YD ab.2 ab9)
   | succ j hj ih=>
     refine acK (j+1) (by omega) ?_
     have:=E5 1 YD
     have:=E5 (j+1) (by omega)
     have:=E5 (j+1+1) (by omega)
     intro x hx h _
     obtain ⟨y,hy,bi,hbi,rfl⟩:=lH j hj x hx
     have hyM:y∈iE E j:=ZK hy
     have hyl:y∈lcs D j:=C7 j hj hy
     have h5b:∀ z∈iE E 1,⁅z,y⁆∈iE E (j+1+1):=by refine kG ?_ ?_;(· intro z hz;rw[EE]at hz;obtain ⟨cd,hcd,rfl⟩:=hz;obtain ⟨aeQ,acW⟩:=hP cd hcd;exact s4 (iE E (j+1+1)) (iE E (j+1)) (iE E (j+1)) (a:=u cd.1) (b:=u cd.2) (c:=y) (b8 (hB j hj cd.2 acW y hyM)) (hB (j+1) (by omega) cd.1 (by omega)) (hB j hj cd.1 (by omega) y hyM) (hB (j+1) (by omega) cd.2 acW));· have GR:l=1:=(by omega);exact jA (bC (by omega) (dY hz hyl))
     exact s4 (iE E (j+1+1)) (iE E 1) (iE E (j+1)) (a:=y) (b:=u bi) (c:=h) (BT (lT _ _)) h5b (b8 (ih y hyM h)) (hB (j+1) (by omega) bi hbi)
  have A7:∀ l,1≤l→lcs D l≤ iE E l:=by
   intro l hl;induction l,hl using SJ with
   | base=>exact BT
   | succ j hj ih=>
     rw[lcs_succ,Z7]
     intro x hx g _
     exact hA j hj x (ih hx) g
  exact A7
lemma J6 (t:ℕ) (u:ℕ→D) (H1:Set D) (P:Set (ℕ×ℕ)) (E:ℕ→ Set D) (hP:∀ ab∈P,ab.1<ab.2∧ab.2<t) (EE:E 1=(λab:ℕ×ℕ=> ⁅u ab.1,u ab.2⁆) '' P) (lH:∀ w,1≤w→∀ x∈E (w+1),∃ y∈ZA (E w),∃ b<t,x =⁅y,u b⁆) (zL:ZA H1⊔lcs D 1=⊤) (hH1:∀ x∈H1,∀ y∈H1,⁅x,y⁆∈ZA (E 1)⊔lcs D 2) (hH2:∀ ab∈P,∀ k≤ab.2,⁅⁅u ab.1,u ab.2⁆,u k⁆∈ZA (E 2)⊔lcs D 3) (hH3:∀ w,2≤w→∀ x∈E w,∀ k<t,⁅x,u k⁆∈ZA (E (w+1))⊔lcs D (w+2)) (N:ℕ) (hN:lcs D N=⊥):∀ w,1≤w→lcs D w≤ZA (⋃ v∈Set.Ici w,E v):=by
  have hL:=KZ t u H1 P E hP EE lH zL hH1 hH2 hH3
  have key:∀ d w,1≤w→N≤w+d→lcs D w≤ZA (⋃ v∈Set.Ici w,E v):=by
   intro d;induction d with
   | zero=>
     intro w _ hw
     calc lcs D w≤lcs D N:=bC (by omega)
       _=⊥:=hN
       _≤_:=bot_le
   | succ d ih=>
     intro w hw hwd
     have h1:=ih (w+1) (by omega) (by omega)
     refine (hL w hw).trans (sup_le ?_ (h1.trans ?_))
     · exact ZS (Set.subset_biUnion_of_mem (u:=E) (PY.mpr YD))
     · refine ZS (Set.biUnion_subset_biUnion_left ?_);intro v hv;rw[PY]at hv⊢;omega
  intro w hw;exact key N w hw (by omega)
end Lie
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section StrictStmt
variable {G:Type u} [Group G]
def Wk (u:ℕ→G) (k:ℕ):Subgroup G:=ZA {x | ∃ a b,a<b∧b<k∧x =⁅u a,u b⁆}⊔lcs G 2
def Ew (u:ℕ→G) (t:ℕ):Prop:=∀ k,2≤k→k≤t→ Wk u (k - 1)≠Wk u k
lemma Ew.r5 {u:ℕ→G} {t:ℕ} (h:Ew u t) {k:ℕ} (hk:1≤k) (qv:k+1≤t):Wk u k≠Wk u (k+1):=by have:=h (k+1) (by omega) qv;rw[XI]at this;exact this
end StrictStmt
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section RigidityAux
lemma JX {m:ℕ} {C:Fin m→Prop} (h:∀ i:Fin m,(∀ j:Fin m,j.val< i.val→ C j)→ C i):∀ i,C i:=by
 have key:∀ n,∀ i:Fin m,i.val=n→ C i:=by
  intro n;induction n using V9 with
  | _ n ih=>
    intro i hi
    exact h i (λj hj=>ih j.val (by omega) j rfl)
 exact λi=>key _ i rfl
variable {D:Type u} [Group D]
end RigidityAux
section Diag
variable {G G':Type u} [Group G] [Group G'] {m:ℕ}
abbrev diagSub (X:Fin m→G) (X':Fin m→G'):Subgroup (G×G'):=ZA (ZF λi=> (X i,X' i))
def ju (X:Fin m→G) (X':Fin m→G') (i:Fin m):diagSub X X':=⟨(X i,X' i),ZD ⟨i,rfl⟩⟩
def pW (X:Fin m→G) (X':Fin m→G'):diagSub X X'→*G:=(SK G G').comp (diagSub X X').subtype
def pL (X:Fin m→G) (X':Fin m→G'):diagSub X X'→*G':=(SM G G').comp (diagSub X X').subtype
lemma oZ (X:Fin m→G) (X':Fin m→G') (i:Fin m):pW X X' (ju X X' i)=X i:=rfl
lemma oL (X:Fin m→G) (X':Fin m→G') (i:Fin m):pL X X' (ju X X' i)=X' i:=rfl
lemma Ni (X:Fin m→G) (X':Fin m→G') {x y:diagSub X X'} (h1:pW X X' x =pW X X' y) (h2:pL X X' x =pL X X' y):x =y:=Zu (V7 h1 h2)
lemma Jx (X:Fin m→G) (X':Fin m→G'):ZA (ZF (ju X X'))=⊤:=by have ad2:ZF (ju X X')=((↑):diagSub X X'→G×G') ⁻¹' (ZF λi=> (X i,X' i)):=(by ext x;constructor;(· exact ZS (Set.subset_biUnion_of_mem (u:=E) (PY.mpr YD));exact Set.mem_preimage.mpr ⟨i,rfl⟩);· exact ZS (Set.subset_biUnion_of_mem (u:=E) (PY.mpr YD));exact ⟨i,Zu hi⟩);rw[ad2];exact Subgroup.closure_closure_coe_preimage
lemma Nu (X:Fin m→G) (X':Fin m→G') (hX:ZA (ZF X)=⊤):Zn (pW X X'):=by intro y;have hy:y∈(diagSub X X').map (SK G G'):=(by rw[XT, ← WJ];have hr :(⇑(SK G G')∘λi=> (X i,X' i))=X:=rfl;rw[hr,hX];exact ZO y);obtain ⟨z,hz,rfl⟩:=Zj.mp hy;exact ⟨⟨z,hz⟩,rfl⟩
lemma MA (X:Fin m→G) (X':Fin m→G') (hX:ZA (ZF X')=⊤):Zn (pL X X'):=by intro y;have hy:y∈(diagSub X X').map (SM G G'):=(by rw[XT, ← WJ];have hr :(⇑(SM G G')∘λi=> (X i,X' i))=X':=rfl;rw[hr,hX];exact ZO y);obtain ⟨z,hz,rfl⟩:=Zj.mp hy;exact ⟨⟨z,hz⟩,rfl⟩
end Diag
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section CoreFlag
variable {G:Type u} [Group G]
def dQ (N:Subgroup G) (u:ℕ→G) (k:ℕ):Subgroup G:=ZA {x | ∃ a b,a<b∧b<k∧x =⁅u a,u b⁆}⊔N
def cD (N:Subgroup G) (u:ℕ→G) (t:ℕ):Prop:=∀ k,2≤k→k≤t→dQ N u (k - 1)≠dQ N u k
lemma kD (N:Subgroup G) (u:ℕ→G) (k:ℕ):N≤dQ N u k:=by unfold dQ;exact Z5
lemma gI (N:Subgroup G) (u:ℕ→G) {a b k:ℕ} (hab:a<b) (oQ:b<k):⁅u a,u b⁆∈dQ N u k:=by unfold dQ;exact ZK (ZD ⟨a,b,hab,oQ,rfl⟩)
lemma qo (N:Subgroup G) {u:ℕ→G} {k:ℕ} {H:Subgroup G} (h3:N≤H) (h:∀ a b,a<b→ b<k→⁅u a,u b⁆∈H):dQ N u k≤H:=by unfold dQ;refine sup_le ?_ h3;rw[ZE];rintro _ ⟨a,b,hab,oQ,rfl⟩;exact h a b hab oQ
lemma Bc (N:Subgroup G) (u:ℕ→G) {k l:ℕ} (hkl:k≤l):dQ N u k≤dQ N u l:=qo N (kD N u l) λa b hab oQ=>gI N u hab (by omega)
lemma rT (N:Subgroup G) (Cj:N≤lcs G 1) (u:ℕ→G) (k:ℕ):dQ N u k≤lcs G 1:=qo N Cj λa b _ _=>a8 (n:=0) (ZO (u a)) (u b)
lemma Q4 (N:Subgroup G) (Iq:lcs G 2≤N) (Cj:N≤lcs G 1) (u:ℕ→G) (k:ℕ):(dQ N u k).Normal:=d8 (n:=1) (Iq.trans (kD N u k)) (rT N Cj u k)
lemma Dd (N:Subgroup G) {u v:ℕ→G} {k:ℕ} (h:∀ i<k,u i=v i):dQ N u k≤dQ N v k:=qo N (kD N v k) λa b hab oQ=>by rw[h a (by omega),h b oQ];exact gI N v hab oQ
lemma K_ (N:Subgroup G) {u v:ℕ→G} {k:ℕ} (h:∀ i<k,u i=v i):dQ N u k=dQ N v k:=le_antisymm (Dd N h) (Dd N λi hi=> (h i hi).symm)
lemma yD (N:Subgroup G) {u:ℕ→G} {k:ℕ} (h:∀ a<k,⁅u a,u k⁆∈dQ N u k):dQ N u (k+1)≤dQ N u k:=by refine qo N (kD N u k) ?_;intro a b hab oQ;by_cases hb:b<k;(· exact gI N u hab hb);· exact gI N u hab hb;exact h a (by omega)
lemma vV (N:Subgroup G) {u:ℕ→G} {k:ℕ} (h:dQ N u k≠dQ N u (k+1)):∃ a<k,⁅u a,u k⁆∉dQ N u k:=by by_contra hc;apply h;refine le_antisymm (Bc N u (show k≤k+1 by omega)) (yD N ?_);intro a ha;by_contra hn;exact hc ⟨a,ha,hn⟩
lemma Oo (N:Subgroup G) (v:ℕ→G) (t:ℕ):dQ N v t≤⁅ZA (v '' ZH t),ZA (v '' ZH t)⁆⊔N:=qo N Z5 λa b hab hbt=>ZK (Zo (ZD ⟨a,Yw.mpr (by omega),rfl⟩) (ZD ⟨b,Yw.mpr hbt,rfl⟩))
lemma qB (N:Subgroup G) {u:ℕ→G} {t:ℕ} (h:∀ k,1≤k→k+1≤t→dQ N u k≠dQ N u (k+1)):cD N u t:=by intro k hk qv;obtain ⟨j,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;rw[XI];exact h j (by omega) qv
lemma cD.r5 {N:Subgroup G} {u:ℕ→G} {t:ℕ} (h:cD N u t) {k:ℕ} (hk:1≤k) (qv:k+1≤t):dQ N u k≠dQ N u (k+1):=by have:=h (k+1) (by omega) qv;rw[XI]at this;exact this
lemma D9 (N:Subgroup G) (u:ℕ→G):cD N u 0:=by intro k hk qv;omega
lemma o4 {A B:Subgroup G} {z:G} (hB:z∈B) (hA:z∉A):A≠B:=by rintro rfl;exact hA hB
lemma N6 (N:Subgroup G) {u:ℕ→G} {x y:G} (e0:u 0=x) (e1:u 1=y) (CQ:⁅x,y⁆∉N):cD N u 2:=by apply qB;intro k hk qv;rw[show k=1 by omega];have hm:⁅u 0,u 1⁆∈dQ N u (1+1):=gI N u (by norm_num) (by norm_num);have h1:dQ N u 1≤N:=qo N YD λa b hab hb=>(by exfalso;omega);rw[e0,e1]at hm;exact o4 hm λh=>CQ (h1 h)
lemma Kq (N:Subgroup G) {u u':ℕ→G} {t a:ℕ} {v:G} (hu:cD N u t) (ha:a<t) (e1:∀ i<t,u' i=u i) (e2:u' t=v) (hv:⁅u a,v⁆∉dQ N u t):cD N u' (t+1):=by have hW:∀ k≤t,dQ N u' k=dQ N u k:=(λk hk=>K_ N λi hi=>e1 i (by omega));apply qB;intro k hk qv;rcases XU k t with (adu | adu);(· refine ZS (Set.biUnion_subset_biUnion_left ?_);exact hu.r5 hk (by omega));· rw[show k=t by omega,hW t YD];have hm:⁅u' a,u' t⁆∈dQ N u' (t+1):=gI N u' ha (by omega);rw[e1 a ha,e2]at hm;exact o4 hm hv
lemma Fv (N:Subgroup G) {u u':ℕ→G} {s:ℕ} {w y:G} (hu:cD N u (s+1)) (hcw:∀ a<s,⁅u a,w⁆∈dQ N u (s+1)) (e1:∀ i<s,u' i=u i) (e2:u' s=w) (e3:u' (s+1)=y) (Ep:∃ a<s,⁅u a,w⁆∉dQ N u s) (IZ:⁅w,y⁆∉dQ N u (s+1)):cD N u' (s+1+1):=by have hW:∀ k≤ s,dQ N u' k=dQ N u k:=(λk hk=>K_ N λi hi=>e1 i (by omega));have cO:dQ N u' (s+1)≤dQ N u (s+1):=(by refine qo N (kD N u (s+1)) ?_;intro a b hab hb;by_cases Lc:b<s;(· refine ZS (Set.biUnion_subset_biUnion_left ?_);exact gI N u hab (by omega));· refine ZS (Set.biUnion_subset_biUnion_left ?_);exact hcw a (by omega));apply qB;intro k hk qv;by_cases BH:k<s;(· refine ZS (Set.biUnion_subset_biUnion_left ?_);exact hu.r5 hk (by omega));· by_cases lK:k=s;(· rw[lK];obtain ⟨a,ha,wL⟩:=Ep;have hm:⁅u' a,u' s⁆∈dQ N u' (s+1):=gI N u' ha (by omega);rw[e1 a ha,e2]at hm;rw[hW s YD];exact o4 hm wL);· rw[lK];have hm:⁅u' s,u' (s+1)⁆∈dQ N u' (s+1+1):=gI N u' (by omega) (by omega);rw[e2,e3]at hm;exact o4 hm λh=>IZ (cO h)
lemma zv (N:Subgroup G) (hN:lcs G 2≤N) {H:Subgroup G} {u:ℕ→G} {t:ℕ} (ht:2≤t) (hu:cD N u t) (Dx:∀ i<t,u i∈H) {x y:G} (hx:x∈H) (hy:y∈H) (CQ:⁅x,y⁆∉dQ N u t):∃ u':ℕ→G,cD N u' (t+1)∧∀ i<t+1,u' i∈H:=by by_cases hc:∃ a<t,∃ v∈H,⁅u a,v⁆∉dQ N u t;(· intro z hz;refine ⟨λi=>if i<t then u i else v,?_,?_⟩;(· exact gI N u hab hb;(· intro i hi;exact if_pos hi);· intro i hi;exact if_neg (UO t));· intro i hi;show (if i<t then u i else v)∈H;by_cases h:i<t;(· rw[if_pos h];exact Dx i h);· by_cases lK:k=s;exact hv);· intro i hi;obtain ⟨s,rfl⟩:∃ s,t=s+1:=⟨t - 1,by omega⟩;obtain ⟨a0,MH,aaT⟩:=vV N (hu.r5 (k:=s) (by omega) YD);have hw:∃ w∈H,(∃ a<s,⁅u a,w⁆∉dQ N u s)∧⁅w,y⁆∉dQ N u (s+1):=(by by_cases oK:∃ a<s,⁅u a,x⁆∉dQ N u s;(· exact ⟨x,hx,oK,CQ⟩);· exact ⟨x,hx,oK,CQ⟩;(· have hax:⁅u a0,x⁆∈dQ N u s:=(by by_contra hn;exact oK ⟨a0,MH,hn⟩);rw[wP (hN.trans (kD N u s)) hax];exact aaT);· have hax:⁅u a0,x⁆∈dQ N u s:=(by by_contra hn;exact oK ⟨a0,MH,hn⟩);exact CQ);obtain ⟨w,hwH,Ep,IZ⟩:=hw;refine ⟨λi=>if i<s then u i else if i=s then w else y,?_,?_⟩;(· have hax:⁅u a0,x⁆∈dQ N u s:=(by by_contra hn;exact oK ⟨a0,MH,hn⟩);(· intro i hi;exact if_pos hi);(· intro i hi;rw[if_neg (UO s),if_pos rfl]);· intro i hi;rw[if_neg (show ¬ (s+1<s) by omega),if_neg (show ¬ (s+1=s) by omega)]);· intro i hi;show (if i<s then u i else if i=s then w else y)∈H;by_cases h1:i<s;(· rw[if_pos h1];exact Dx i (by omega));· rw[if_neg h1];by_cases h2:i=s;(· rw[if_pos h2];exact hwH);· rw[if_neg h2];exact hy
lemma BG (N M:Subgroup G) (Iq:lcs G 2≤N) (Cj:N≤lcs G 1) (hMN:∀ g m:G,m∈M→⁅g,m⁆∈N) (u:ℕ→G) (t:ℕ) (h:cD N u t) (ht:2≤t):∀ k<t,u k∉ZA (u '' ZH k)⊔M:=by intro k hk cI;rcases Yj k with (Bv | Bv);(· subst Bv;have cO:ZA (u '' ZH 0)⊔M≤M:=(by refine sup_le ?_ YD;rw[ZE];rintro _ ⟨i,hi,rfl⟩;exact absurd (Yw.mp hi) (Xg i));have h0:u 0∈M:= cO cI;refine h.r5 (k:=1) YD (by omega) (le_antisymm (Bc N u (show 1≤1+1 by omega)) (yD N ?_));intro a ha;obtain rfl:a=0:=(by omega);exact kD N u 1 (b8 (hMN (u 1) (u 0) h0)));· exact gI N u hab hb;refine h.r5 (k:=k) (by omega) (by omega) (le_antisymm (Bc N u (show k≤k+1 by omega)) (yD N ?_));intro a ha;have cO:ZA (u '' ZH k)⊔M≤zn (dQ N u k) (u a):=(by refine sup_le ?_ ?_;(· rw[ZE];rintro _ ⟨b,hb,rfl⟩;rw[Xb,mD];rcases Vq a b with (hab | hab | hab);(· exact gI N u hab (Yw.mp hb));(· rw[hab,commutatorElement_self];exact (dQ N u k).one_mem);· rw[hab,commutatorElement_self]);· intro z hz;exact mD.mpr (kD N u k (hMN (u a) z hz)));exact mD.mp (cO cI)
lemma MY (a b k k':G):a*k*(b*k')=a*b*(b⁻¹*k*b⁻¹⁻¹*k'):=by group
lemma My (a k:G):(a*k)⁻¹=a⁻¹*(a*k⁻¹*a⁻¹):=by group
def acH (K:Subgroup G) [hK:K.Normal] (x:G):Subgroup G where
  carrier :={g | ∃ e:ℤ,∃ k∈K,g=x^e *k}
  one_mem':=by show ∃ e:ℤ,∃ k∈K,(1:G)=x^e *k;exact ⟨0,1,K.one_mem,by simp⟩
  mul_mem':=by rintro _ _ ⟨e,k,hk,rfl⟩ ⟨f,k',lK,rfl⟩;show ∃ e':ℤ,∃ k''∈K,x^e *k*(x^f*k')=x^e'*k'';refine ⟨e+f,(x^f)⁻¹*k*(x^f)⁻¹⁻¹*k',K.mul_mem (hK.conj_mem k hk _) lK,?_⟩;rw[ON];exact MY _ _ _ _
  inv_mem':=by rintro _ ⟨e,k,hk,rfl⟩;show ∃ e':ℤ,∃ k''∈K,(x^e *k)⁻¹=x^e'*k'';refine ⟨-e,x^e *k⁻¹*(x^e)⁻¹,hK.conj_mem _ (K.inv_mem hk) _,?_⟩;rw[zpow_neg];exact My _ _
lemma F3 {K:Subgroup G} [K.Normal] {x g:G}:g∈acH K x↔∃ e:ℤ,∃ k∈K,g=x^e *k:=U8
lemma x9 {K:Subgroup G} [K.Normal] {x:G} {p:ℕ} (hp:0<p) (hx:x^p∈K) {g:G} (hg:g∈K⊔YQ x):∃ e:ℕ,e<p∧∃ k∈K,g=x^e *k:=by
 have cO:K⊔YQ x≤acH K x:=(by refine sup_le (λk hk=>F3.mpr ⟨0,k,hk,by simp⟩) ?_;rw[UU];exact F3.mpr ⟨1,1,K.one_mem,by simp⟩);obtain ⟨e,k,hk,rfl⟩:=F3.mp (cO hg);have Qa:(0:ℤ)<p:=(by exact_mod_cast hp);obtain ⟨r,hr⟩:=Int.eq_ofNat_of_zero_le (OZ e Qa.ne');have hrp:r<p:=(by have:=P8 e Qa;rw[hr]at this;exact_mod_cast this);refine ⟨r,hrp,(x^p)^(e/(p:ℤ))*k,K.mul_mem (OO hx _) hk,?_⟩;have he:e=(r :ℤ)+(p:ℤ)*(e/(p:ℤ)):=by rw[← hr];have:=Int.emod_add_mul_ediv e (p:ℤ);linarith
 calc x^e *k=x^((r :ℤ)+(p:ℤ)*(e/(p:ℤ)))*k:=by rw[← he]
   _=x^r*((x^p)^(e/(p:ℤ))*k):=by rw[ON,TW,WO,WO,UQ]
variable [Finite G]
lemma q7 {K:Subgroup G} [K.Normal] {x:G} {p:ℕ} (hp:0<p) (hx:x^p∈K):ZB (K⊔YQ x:Subgroup G)≤p*ZB K:=by have cI:∀ q:Fin p×K,x^(q.1:ℕ)*(q.2:G)∈K⊔YQ x:=(λq=>mul_mem (pow_mem (ZL (Xc x)) _) (ZK q.2.2));let f:Fin p×K→(K⊔YQ x:Subgroup G):=(λq=> ⟨_,cI q⟩);have hf:Zn f:=(by rintro ⟨g,hg⟩;obtain ⟨e,he,k,hk,rfl⟩:=x9 hp hx hg;exact ⟨(⟨e,he⟩,⟨k,hk⟩),rfl⟩);have h:=YO f hf;rwa[W7,(YA:ZB (Fin p)=Zq (Fin p)),Zz]at h
variable {p n:ℕ}
lemma BU (hp:p.Prime) (hG:ZB G=p^n) {K L:Subgroup G} (cO:K≤L) (d6:K≠L):p*ZB K≤ZB L:=by have h2:ZB L∣p^n:=(by rw[← hG];exact YC L);have h1:ZB K∣ZB L:=WU cO;obtain ⟨b, -,hb⟩:=(Yp hp).mp h2;obtain ⟨a, -,ha⟩:=(Yp hp).mp (h1.trans h2);have hab:a≤b:=(by rw[ha,hb]at h1;exact (X8 hp.one_lt).mp h1);have aeT:a≠b:=(by rintro rfl;exact d6 (YS cO (by rw[ha,hb])));rw[ha,hb, ← VG];exact Zk hp.pos (by omega)
lemma q9 (hp:0<p) {M:Subgroup G} (O5:lcs G 1≤M) (Lb:∀ g:G,g^p∈M) (x:ℕ→G):∀ j,ZB (ZA (x '' ZH j)⊔M:Subgroup G)≤p^j*ZB M:=by
 intro j;induction j with
 | zero=>
   have cO:ZA (x '' ZH 0)⊔M≤M:=by refine sup_le ?_ YD;rw[ZE];rintro _ ⟨i,hi,rfl⟩;exact absurd (Yw.mp hi) (Xg i)
   rw[Y6,Wn]
   exact YG cO
 | succ j ih=>
   have:(ZA (x '' ZH j)⊔M).Normal:=qW (O5.trans Z5)
   have cO:ZA (x '' ZH (j+1))⊔M≤(ZA (x '' ZH j)⊔M)⊔YQ (x j):=by refine sup_le ?_ (Z5.trans WM);rw[ZE];rintro _ ⟨i,hi,rfl⟩;have gN:i<j+1:=Yw.mp hi;by_cases hij:i<j;(· exact ZK (ZK (ZD ⟨i,Yw.mpr hij,rfl⟩)));· exact ZK (ZK (ZD ⟨i,Yw.mpr hij,rfl⟩));exact ZL (Xc (x j))
   have h1:=YG cO
   have h2:=q7 (K:=ZA (x '' ZH j)⊔M) hp (ZL (Lb (x j)))
   have h3:p*ZB (ZA (x '' ZH j)⊔M:Subgroup G)≤p*(p^j*ZB M):=Zr YD ih
   have e:p*(p^j*ZB M)=p^(j+1)*ZB M:=by rw[Xr];ring
   rw[← e]
   exact h1.trans (h2.trans h3)
lemma sw (hp:p.Prime) (hG:ZB G=p^n) (M:Subgroup G) {v:ℕ→G}:
    ∀ t,(∀ k<t,v k∉ZA (v '' ZH k)⊔M)→
      p^t *ZB M≤ZB (ZA (v '' ZH t)⊔M:Subgroup G):=by
 intro t
 induction t with
 | zero=>
   intro _
   rw[Y6,Wn]
   exact YG Z5
 | succ t ih=>
   intro gP
   have h1:=ih λk hk=>gP k (by omega)
   have cO:ZA (v '' ZH t)⊔M≤ZA (v '' ZH (t+1))⊔M:=sup_le_sup_right (ZS (Uw (Set.Iio_subset_Iio (XV t)))) M
   have d6:ZA (v '' ZH t)⊔M≠ZA (v '' ZH (t+1))⊔M:=by intro h;apply gP t (XZ t);rw[h];exact ZK (ZD ⟨t,Yw.mpr (XZ t),rfl⟩)
   have h2:=BU hp hG cO d6
   have h3:p*(p^t *ZB M)≤p*ZB (ZA (v '' ZH t)⊔M:Subgroup G):=Zr YD h1
   have e:p*(p^t *ZB M)=p^(t+1)*ZB M:=by rw[Xr];ring
   rw[← e]
   exact h3.trans h2
lemma Jq (hp:p.Prime) (hG:ZB G=p^n) {M:Subgroup G} (O5:lcs G 1≤M) (Lb:∀ g:G,g^p∈M) (x:ℕ→G) (s:ℕ) {v:ℕ→G} {t:ℕ} (gP:∀ k<t,v k∉ZA (v '' ZH k)⊔M) (hvH:∀ i<t,v i∈ZA (x '' ZH s)):t≤ s:=by have h1:=sw hp hG M t gP;have h2:ZB (ZA (v '' ZH t)⊔M:Subgroup G)≤ZB (ZA (x '' ZH s)⊔M:Subgroup G):=(by refine YG (sup_le ?_ Z5);rw[ZE];rintro _ ⟨i,hi,rfl⟩;exact ZK (hvH i (Yw.mp hi)));have h3:=q9 hp.pos O5 Lb x s;have hc:0<ZB M:=Xi;by_contra hts;have h4:p^(s+1)≤p^t:=Zk hp.pos (by omega);have h6:0<p^s:=XD hp.pos s;rw[Xr]at h4;have h7:p^s*p*ZB M≤p^t *ZB M:=Zr h4 YD;have h8:p^s*2*ZB M≤p^s*p*ZB M:=Zr (Zr YD hp.two_le) YD;have h9:0<p^s*ZB M:=Nat.mul_pos h6 hc;linarith
lemma JK (hp:p.Prime) (hG:ZB G=p^n) (N:Subgroup G) {u:ℕ→G} {t:ℕ} (hu:cD N u t):∀ k,1≤k→k≤t→p^(k - 1)*ZB N≤ZB (dQ N u k):=by
 intro k;induction k with
 | zero=>intro hk _; omega
 | succ j ih=>
   intro _ qv
   rcases Yj j with hj | hj
   · subst hj;rw[show 0+1 - 1=0 by omega,Y6,Wn];exact YG (kD N u 1)
   · obtain ⟨i,rfl⟩:∃ i,j=i+1:=⟨j - 1,by omega⟩;have h1:=ih (by omega) (by omega);rw[show i+1 - 1=i by omega]at h1;have h2:=BU hp hG (Bc N u (show i+1≤ i+1+1 by omega)) (hu.r5 (k:=i+1) (by omega) qv);rw[show i+1+1 - 1=i+1 by omega,VG];have h3:p*(p^i*ZB N)≤p*ZB (dQ N u (i+1)):=Zr YD h1;rw[UQ];exact h3.trans h2
omit [Finite G] in
lemma m8 {N H W:Subgroup G} (dD:lcs G 1≤⁅H,H⁆⊔N) (hNW:N≤W) (hW:¬ lcs G 1≤W):∃ x∈H,∃ y∈H,⁅x,y⁆∉W:=by by_contra hc;apply hW;refine dD.trans (sup_le ?_ hNW);rw[Z7];intro x hx y hy;by_contra hn;exact hc ⟨x,hx,y,hy,hn⟩
lemma aal (hp:p.Prime) (hG:ZB G=p^n) (N M:Subgroup G)
    (Iq:lcs G 2≤N) (Cj:N≤lcs G 1) (O5:lcs G 1≤M) (Lb:∀ g:G,g^p∈M)
    (hMN:∀ g m:G,m∈M→⁅g,m⁆∈N) (s:ℕ) (x:ℕ→G)
    (dD:lcs G 1≤⁅ZA (x '' ZH s),ZA (x '' ZH s)⁆⊔N)
    (nW:∀ t<s,∀ v:ℕ→G,(∀ i<t,v i∈ZA (x '' ZH s))→¬ lcs G 1≤⁅ZA (v '' ZH t),ZA (v '' ZH t)⁆⊔N):
    ∃ u:ℕ→G,(∀ i<s,u i∈ZA (x '' ZH s))∧
      cD N u s∧dQ N u s=lcs G 1∧
      (∀ k<s,u k∉ZA (u '' ZH k)⊔M)∧
      ZA (u '' ZH s)⊔M=ZA (x '' ZH s)⊔M∧
      (∀ k,1≤k→k≤ s→p^(k - 1)*ZB N≤ZB (dQ N u k)):=by
 have Mt:s≤1→⁅ZA (x '' ZH s),ZA (x '' ZH s)⁆≤N:=by intro Qj;have:=d8 (n:=1) Iq Cj;apply iO;rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩;have gN:i<s:=Yw.mp hi;have mJ:j<s:=Yw.mp hj;obtain rfl:i=0:=(by omega);obtain rfl:j=0:=(by omega);rw[commutatorElement_self];exact N.one_mem
 rcases (show s=0∨s=1∨2≤ s by omega) with hs | hs | hs
 · subst hs;refine ⟨x,λi hi=>absurd hi (Xg i),D9 N x,?_,λk hk=>absurd hk (Xg k),rfl,λk hk BH=>absurd BH (by omega)⟩;exact le_antisymm (rT N Cj x 0) (dD.trans (sup_le ((Mt (by omega)).trans (kD N x 0)) (kD N x 0)))
 · subst hs;exfalso;exact nW 0 (by omega) x (λi hi=>absurd hi (Xg i)) ((dD.trans (sup_le (Mt YD) YD)).trans Z5)
 · exact ⟨x,hx,oK,CQ⟩;obtain ⟨u,hu,Dx⟩:=stepA (s - 2) (by omega);rw[show s - 2+2=s by omega]at hu Dx;have Eo:lcs G 1≤dQ N u s:=(by by_contra hc;obtain ⟨a,ha,b,hb,hab⟩:=m8 dD (kD N u s) hc;obtain ⟨u',oE,abC⟩:=zv N Iq (by omega) hu Dx ha hb hab;have:=Jq hp hG O5 Lb x s (BG N M Iq Cj hMN u' (s+1) oE (by omega)) abC;omega);have gP:=BG N M Iq Cj hMN u s hu (by omega);refine ⟨u,Dx,hu,le_antisymm (rT N Cj u s) Eo,gP,?_,JK hp hG N hu⟩;have cO:ZA (u '' ZH s)⊔M≤ZA (x '' ZH s)⊔M:=(by refine sup_le ?_ Z5;rw[ZE];rintro _ ⟨i,hi,rfl⟩;exact ZK (Dx i (Yw.mp hi)));refine YS cO ?_;exact (q9 hp.pos O5 Lb x s).trans (sw hp hG M s gP)
end CoreFlag
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section CommForm
variable {G:Type u} [Group G]
abbrev cE (p:ℕ) (G:Type u) [Group G]:Subgroup G:=ZA (ZF (λg:G=>g^p))⊔commutator G
abbrev pN (p:ℕ) (G:Type u) [Group G]:Subgroup G:=lcs G 2⊔ZA (ZF (λg:lcs G 1=> (g:G)^p))
lemma e8:commutator G=lcs G 1:=by rw[WE];rfl
lemma b7 (x y:G):⁅x,y⁆∈lcs G 1:=a8 (n:=0) (ZO x) y
lemma eo (p:ℕ):lcs G 2≤pN p G:=WM
lemma kO (p:ℕ):pN p G≤lcs G 1:=by refine sup_le (bC (by norm_num)) ?_;rw[ZE];rintro _ ⟨g,rfl⟩;exact Xm _ g.2 p
lemma s9 (p:ℕ):(pN p G).Normal:=d8 (n:=1) (eo p) (kO p)
lemma Ac (g y:G) (n:ℕ):⁅g^n,y⁆*(⁅g,y⁆^n)⁻¹∈lcs G 2:=by
 induction n with
 | zero=>simp
 | succ n ih=>have hc:⁅g,⁅g^n,y⁆⁆∈lcs G 2:=bF (n:=1) g (b7 _ _);have e:⁅g^(n+1),y⁆*(⁅g,y⁆^(n+1))⁻¹=⁅g,⁅g^n,y⁆⁆*(⁅g^n,y⁆*(⁅g,y⁆^n)⁻¹):=(by rw[VG g n,gX,Xr];group);rw[e];exact Yq _ hc ih
lemma v5 (p:ℕ) (g y:G):⁅g^p,y⁆∈pN p G:=by have h1:=eo p (Ac g y p);have h2:⁅g,y⁆^p∈pN p G:=(by refine (Z5:_≤pN p G) (ZD ?_);exact ⟨⟨⁅g,y⁆,b7 g y⟩,rfl⟩);have e:⁅g^p,y⁆=⁅g^p,y⁆*(⁅g,y⁆^p)⁻¹*⁅g,y⁆^p:=(by group);rw[e];exact Yq _ h1 h2
lemma uO (p:ℕ) {φ:G} (hφ:φ∈cE p G) (y:G):⁅φ,y⁆∈pN p G:=by
 haveI:=s9 (G:=G) p;suffices h:cE p G≤zn (pN p G) y from b8 (h hφ)
 refine sup_le ?_ ?_;(· rw[ZE];rintro _ ⟨g,rfl⟩;exact b8 (v5 p g y));· intro c hc;rw[e8]at hc;exact eo p (bF (n:=1) y hc)
lemma wn (p:ℕ) (x x' y:G)
    (h:x'*x⁻¹∈ZA (ZF (λg:G=>g^p))⊔commutator G):
    ⁅x',y⁆*⁅x,y⁆⁻¹∈
      lcs G 2⊔ZA (ZF (λg:lcs G 1=> (g:G)^p)):=by
  haveI:=s9 (G:=G) p
  obtain ⟨φ,hφ,rfl⟩:∃ φ∈cE p G,x'=φ*x:=⟨x'*x⁻¹,h,by group⟩
  have h1:⁅φ,⁅x,y⁆⁆∈pN p G:=eo p (bF (n:=1) φ (b7 _ _))
  have h2:⁅x,y⁆*⁅φ,y⁆*⁅x,y⁆⁻¹∈pN p G:=(s9 (G:=G) p).conj_mem _ (uO p hφ y) _
  have e:⁅φ*x,y⁆*⁅x,y⁆⁻¹=⁅φ,⁅x,y⁆⁆*(⁅x,y⁆*⁅φ,y⁆*⁅x,y⁆⁻¹):=by rw[gX];group
  rw[e]
  exact Yq _ h1 h2
lemma D8 (p:ℕ) (x y y':G)
    (h:y'*y⁻¹∈ZA (ZF (λg:G=>g^p))⊔commutator G):
    ⁅x,y'⁆*⁅x,y⁆⁻¹∈
      lcs G 2⊔ZA (ZF (λg:lcs G 1=> (g:G)^p)):=by
  have hu:=wn p y y' x h
  have e:⁅x,y'⁆*⁅x,y⁆⁻¹=⁅y',x⁆⁻¹*(⁅y',x⁆*⁅y,x⁆⁻¹)⁻¹*⁅y',x⁆⁻¹⁻¹:=by rw[← commutatorElement_inv y' x, ← commutatorElement_inv y x];group
  rw[e]
  exact (s9 (G:=G) p).conj_mem _ (PH _ hu) _
lemma Ec (p:ℕ) (x x' y:G):
    ⁅x *x',y⁆*(⁅x,y⁆*⁅x',y⁆)⁻¹∈
      lcs G 2⊔ZA (ZF (λg:lcs G 1=> (g:G)^p)):=by
  have h1:⁅x,⁅x',y⁆⁆∈lcs G 2:=bF (n:=1) x (b7 _ _)
  have h2:⁅⁅x',y⁆,⁅x,y⁆⁆∈lcs G 2:=a8 (n:=1) (b7 _ _) _
  have e:⁅x*x',y⁆*(⁅x,y⁆*⁅x',y⁆)⁻¹=⁅x,⁅x',y⁆⁆*⁅⁅x',y⁆,⁅x,y⁆⁆:=by rw[gX];simp only[commutatorElement_def];group
  rw[e]
  exact eo p (Yq _ h1 h2)
lemma Cz (p:ℕ) (x y y':G):
    ⁅x,y *y'⁆*(⁅x,y⁆*⁅x,y'⁆)⁻¹∈
      lcs G 2⊔ZA (ZF (λg:lcs G 1=> (g:G)^p)):=by
  have h1:⁅y,⁅x,y'⁆⁆∈lcs G 2:=bF (n:=1) y (b7 _ _)
  have e:⁅x,y *y'⁆*(⁅x,y⁆*⁅x,y'⁆)⁻¹=⁅x,y⁆*⁅y,⁅x,y'⁆⁆*⁅x,y⁆⁻¹:=by rw[jF];group
  rw[e]
  exact (s9 (G:=G) p).conj_mem _ (eo p h1) _
lemma LD (p:ℕ):
    lcs G 1≤ZA (ZF (λxy:G×G=> ⁅xy.1,xy.2⁆))⊔
      (lcs G 2⊔ZA (ZF (λg:lcs G 1=> (g:G)^p))):=by
  show ⁅lcs G 0,⊤⁆≤_
  rw[Z7]
  intro a _ b _
  exact ZK (ZD ⟨(a,b),rfl⟩)
end CommForm
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section BurnsideGeneral
variable {G:Type u} [Group G]
lemma wS {H:Subgroup G} (h:commutator G≤H):H.Normal:=⟨λn hn g=>by
    have hc:⁅g,n⁆∈H:=h (by rw[WE];exact Zo (ZO g) (ZO n));have e:g*n*g⁻¹=⁅g,n⁆*n:=(by rw[commutatorElement_def];group);rw[e]
    exact H.mul_mem hc hn⟩
lemma B4 {M:Subgroup G} [M.Normal] (hM:IsCoatom M) (x:G⧸M):x =1∨YQ x =⊤:=by obtain ⟨g,rfl⟩:=Z3 x;obtain ⟨K,hK⟩:∃ K:Subgroup G,K=Subgroup.comap (ZG M) (YQ (g:G⧸M)):=⟨_,rfl⟩;have hMK:M≤K:=(by intro m hm;rw[hK,Zp,YY,(Yf m).mpr hm];exact Yl _);have NA:g∈K:=(by rw[hK,Zp,YY];exact Xc _);rcases eq_or_lt_of_le hMK with (h | h);(· left;rw[Yf,h];exact NA);· right;have hKt:=hM.2 K h;rw[Yo];intro y _;obtain ⟨y,rfl⟩:=Z3 y;have hy:y∈K:=(by rw[hKt];exact ZO y);rw[hK,Zp,YY]at hy;exact hy
lemma gG (p:ℕ) (y:G):y^p∈cE p G:=ZK (ZD ⟨y,rfl⟩)
abbrev aaK (G:Type u) [Group G]:Subgroup (Abelianization G):=(frattini G).map ZJ
abbrev jd (G:Type u) [Group G]:Type u:=Abelianization G⧸aaK G
def dL (G:Type u) [Group G]:G→*jd G:=(ZG (aaK G)).comp ZJ
lemma jW:Zn (dL G):=by intro x;obtain ⟨a,rfl⟩:=Z3 x;obtain ⟨g,hg⟩:=Z3 (a:G⧸commutator G);refine ⟨g,?_⟩;rw[← hg];rfl
end BurnsideGeneral
section Burnside
variable {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Group G] [Finite G]
lemma LY (hG:IsPGroup p G) {M:Subgroup G} (hM:IsCoatom M):M.Normal:=by have:=hG.isNilpotent;exact Sl M Group.normalizerCondition_of_isNilpotent hM
lemma J5 (hG:IsPGroup p G) {M:Subgroup G} (hM:IsCoatom M):cE p G≤M:=by have:=LY hG hM;have hQ:IsPGroup p (G⧸M):=hG.to_quotient M;have hnt:ZB (G⧸M)≠1:=(by intro h1;apply hM.1;rw[← Subgroup.index_eq_one];exact h1);have wO:p∣ZB (G⧸M):=hQ.card_eq_or_dvd.resolve_left hnt;obtain ⟨x,hx⟩:=exists_prime_orderOf_dvd_card' p wO;have Lg:x≠1:=(by intro h;rw[h,orderOf_one]at hx;exact hp.out.one_lt.ne hx);have hxt:YQ x =⊤:=(B4 hM x).resolve_left Lg;have dS:ZB (G⧸M)=p:=(by rw[← hx, ← OU,hxt,Yn]);have vF:∀ a b:G⧸M,a*b=b*a:=(by intro a b;have ha:a∈YQ x:=(by rw[hxt];exact ZO a);have hb:b∈YQ x:=(by rw[hxt];exact ZO b);obtain ⟨i,rfl⟩:=VZ.mp ha;obtain ⟨j,rfl⟩:=VZ.mp hb;exact (Commute.zpow_zpow_self x i j).eq);refine sup_le ?_ ?_;(· rw[ZE];rintro _ ⟨g,rfl⟩;rw[Xb, ← Yf,Wg, ← dS];exact TY);· rw[WE,Z7];intro a _ b _;have e:=YW (ZG M) a b;simp only[YY]at e;rw[← Yf,e,commutatorElement_eq_one_iff_mul_comm];exact vF _ _
lemma zK {g:G} (hg:g∉cE p G):∃ H:Subgroup G,IsCoatom H∧g∉H:=by have:Finite (Subgroup G):=YH (λH:Subgroup G=> (H:Set G)) X6;obtain ⟨H,⟨hPH,hgH⟩,FJ⟩:=(wellFounded_gt (α:=Subgroup G)).has_min {H:Subgroup G | cE p G≤H∧g∉H} ⟨cE p G,YD,hg⟩;have key:∀ K:Subgroup G,H<K→ g∈K:=(by intro K hK;by_contra NA;exact FJ K ⟨hPH.trans hK.le,NA⟩ hK);have:H.Normal:=wS (Z5.trans hPH);refine ⟨H,⟨λh=>hgH (by rw[h]; exact ZO g),λK hK=>?_⟩,hgH⟩;rw[Yo];intro y _;by_cases hyH:y∈H;(· exact hK.le hyH);· exact hK.le hyH;have hgs:=key _ f5;rw[Subgroup.mem_sup_of_normal_left]at hgs;obtain ⟨h,hh,z,hz,hhz⟩:=hgs;obtain ⟨k,rfl⟩:=VZ.mp hz;have NA:=key K hK;by_cases hpk:(p:ℤ)∣k;(· exfalso;obtain ⟨m,rfl⟩:=hpk;apply hgH;rw[← hhz];refine H.mul_mem hh (hPH ?_);rw[TW,WO];exact Ry _ (gG p y) m);· have hyk:y^k∈K:=(by have e:y^k=h⁻¹*g:=(by rw[← hhz];group);rw[e];exact K.mul_mem (K.inv_mem (hK.le hh)) NA);have hyp:y^(p:ℤ)∈K:=(by rw[WO];exact hK.le (hPH (gG p y)));have abr :Int.gcd k (p:ℤ)=1:=(by have hnd:¬ p∣k.natAbs:=(λh'=>hpk (Int.ofNat_dvd_left.mpr h'));have hc:Nat.Coprime p k.natAbs:=(TK hp.out).mpr hnd;exact hc.symm);have e:y=(y^k)^(Int.gcdA k (p:ℤ))*(y^(p:ℤ))^(Int.gcdB k (p:ℤ)):=(by rw[← TW, ← TW, ← ON, ← Int.gcd_eq_gcd_ab,abr,Rz,zpow_one]);rw[e];exact K.mul_mem (K.zpow_mem hyk _) (K.zpow_mem hyp _)
lemma ew (hG:IsPGroup p G):frattini G= cE p G:=by apply le_antisymm;(· exact hK.le hyH;by_contra hgn;obtain ⟨H,hH,hgH⟩:=zK hgn;exact hgH (frattini_le_coatom hH hg));· exact hK.le hyH;exact le_iInf₂ λM hM=>J5 hG hM
lemma GO (hG:IsPGroup p G):(dL G).ker= frattini G:=by have hc:commutator G≤frattini G:=(by rw[ew hG];exact Z5);rw[dL, ← RQ,YV,V8,WV,sup_eq_left.mpr hc]
lemma eD {s:Set G} (h:ZA s⊔frattini G=⊤):ZA s=⊤:=by have:Finite (Subgroup G):=YH (λH:Subgroup G=> (H:Set G)) X6;exact frattini_nongenerating h
lemma k8 (hG:IsPGroup p G):ZB (G⧸frattini G)=p^ZV G:=by
 classical
 have:NeZero p:=⟨hp.out.ne_zero⟩;have j7:=GO hG;have hpow:∀ x:Additive (jd G),p•x =0:=(by intro x;obtain ⟨g,hg⟩:=jW (ZW x);have h1:ZW x^p=1:=(by rw[← hg, ← map_pow, ← Zm,j7,ew hG];exact gG p g);show ZC (ZW x^p)=ZC 1;rw[h1]);have:Module (ZMod p) (Additive (jd G)):=VK hpow;have:Finite (jd G):=Zy (dL G) jW;have:Finite (Additive (jd G)):=inferInstance;have:Module.Free (ZMod p) (Additive (jd G)):=TN (ZMod p) (Additive (jd G));have:Yx (ZMod p) (Additive (jd G)):=inferInstance;have acT:ZB (G⧸frattini G)=ZB (Additive (jd G)):=(by have e:=YJ (Xj (dL G) jW).toEquiv;rw[j7]at e;exact e);have dS:ZB (Additive (jd G))=p^WA (ZMod p) (Additive (jd G)):=(by rw[W0 (K:=ZMod p) (V:=Additive (jd G)),TP]);rw[acT,dS];congr 1;apply le_antisymm
 ·
   obtain ⟨S,hSc,hS⟩:=SN G
   let T:Finset (Additive (jd G)):=S.image (λg=>ZC (dL G g))
   have qJ :ZQ (ZMod p) (T:Set (Additive (jd G)))=⊤:=by
    rw[Submodule.eq_top_iff'];intro v;obtain ⟨g,hg⟩:=jW (ZW v)
    let K :Subgroup G:=
      { carrier :={x | ZC (dL G x)∈
          ZQ (ZMod p) (T:Set (Additive (jd G)))}
        mul_mem':=λ{a b} ha hb=>by show ZC (dL G (a*b))∈ZQ (ZMod p) (T:Set (Additive (jd G)));rw[YP,ofMul_mul];exact Rj _ ha hb
        one_mem':=by show ZC (dL G 1)∈ZQ (ZMod p) (T:Set (Additive (jd G)));rw[X9,ofMul_one];exact VA _
        inv_mem':=λ{a} ha=>by
          show ZC (dL G a⁻¹)∈ZQ (ZMod p) (T:Set (Additive (jd G)));rw[Wq,ofMul_inv]
          exact Rk _ ha }
    have hK:ZA (S:Set G)≤K:=(by rw[ZE];intro x hx;exact Z1 (Y9.mpr (Vr (λg:G=>ZC (dL G g)) hx)));have NA:g∈K:=hK (by rw[hS]; exact ZO g);have hv:v=ZC (dL G g):=(by rw[hg,ofMul_toMul]);rw[hv];exact NA
   have h1:(T:Set (Additive (jd G))).finrank (ZMod p)≤T.card:= finrank_span_finset_le_card T
   unfold Set.finrank at h1
   rw[qJ,SY]at h1
   exact h1.trans (UZ.trans hSc.le)
 ·
   let b:=Module.finBasis (ZMod p) (Additive (jd G))
   choose lift hlift using λi=>jW (G:=G) (ZW (b i))
   let S:Finset G:=ZU.image lift
   have dV :ZA (S:Set G)=⊤:=by
    apply eD;rw[Yo];intro x _
    let W :Submodule (ZMod p) (Additive (jd G)):=
      { carrier :={v | ∃ y∈ZA (S:Set G)⊔frattini G,
          ZC (dL G y)=v}
        add_mem':=by rintro _ _ ⟨y1,h1,rfl⟩ ⟨y2,h2,rfl⟩;exact ⟨y1*y2,Yq _ h1 h2,by rw[YP,ofMul_mul]⟩
        zero_mem':=⟨1,Yl _,by rw[X9,ofMul_one]⟩
        smul_mem':=by
          rintro c _ ⟨y,hy,rfl⟩;refine ⟨y^c.val,Xm _ hy _,?_⟩;conv_rhs=>rw[← R4 c]
          rw[UJ,map_pow,ofMul_pow] }
    have hW:(⊤:Submodule (ZMod p) (Additive (jd G)))≤W:=(by rw[← b.span_eq,YU];rintro _ ⟨i,rfl⟩;show ∃ y∈ZA (S:Set G)⊔frattini G,ZC (dL G y)=b i;refine ⟨lift i,ZK (ZD ?_),?_⟩;(· exact Y9.mpr (Vr lift (Zb i)));· rw[hlift i,ofMul_toMul]);have cI:∃ y∈ZA (S:Set G)⊔frattini G,ZC (dL G y)=ZC (dL G x):=hW (XK (x:=ZC (dL G x)));obtain ⟨y,hy,Ow⟩:= cI;have aed:dL G y=dL G x:=ZC.injective Ow;have hk:y⁻¹*x∈(dL G).ker :=(by rw[Zm,YP,Wq,aed,OP]);rw[j7]at hk;have e:x =y *(y⁻¹*x):=(by group);rw[e];exact Yq _ hy (ZL hk)
   calc Group.rank G≤S.card:=Group.rank_le dV
     _≤(ZU:Finset (Fin (WA (ZMod p) (Additive (jd G))))).card:=UZ
     _=_:=by rw[Y4,Zz]
lemma oc (hG:IsPGroup p G):ZB (G⧸cE p G)=p^ZV G:=by rw[← k8 hG,ew hG]
end Burnside
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u v
section SProd
variable {D:Type u} [Group D]
def sprod:(n:ℕ)→(Fin n→D)→D
  | 0,_=>1
  | n+1,f=>f 0*sprod n (λi=>f i.succ)
lemma KT (K:Subgroup D):∀ (n:ℕ) (f:Fin n→D),(∀ i,f i∈K)→sprod n f∈K
  | 0,_,_=>by show (1:D)∈K;exact K.one_mem
  | n+1,f,h=>by show f 0*sprod n (λi=>f i.succ)∈K;exact K.mul_mem (h 0) (KT K n _ (λi=>h i.succ))
lemma K7 {E:Type v} [Group E] (φ:D→*E):∀ (n:ℕ) (f:Fin n→D),
    φ (sprod n f)=sprod n (λi=>φ (f i))
  | 0,_=>by show φ 1=1;exact X9 φ
  | n+1,f=>by show φ (f 0*sprod n (λi=>f i.succ))=φ (f 0)*sprod n (λi=>φ (f i.succ));rw[YP,K7 φ n]
def gJ {n:ℕ} (X:Fin n→D) (e:Fin n→ℕ):D:=sprod n (λt=>X t^e t)
lemma O7 {E:Type v} [Group E] (φ:D→*E) {n:ℕ} (X:Fin n→D) (e:Fin n→ℕ):φ (gJ X e)=gJ (λt=>φ (X t)) e:=by unfold gJ;rw[K7];simp only[map_pow]
lemma vI {n:ℕ} (X:Fin n→D) (e:Fin n→ℕ) (T:Set (Fin n)) (h:∀ t,e t≠0→t∈T):gJ X e∈ZA (X '' T):=by unfold gJ;apply KT;intro t;show X t^e t∈_;by_cases ht:e t=0;(· rw[ht,Y6];exact one_mem _);· rw[ht,Y6];exact pow_mem cI _
lemma x7:∀ (n:ℕ) (f:Fin n→D),(∀ i,f i=1)→sprod n f=1
  | 0,_,_=>rfl
  | n+1,f,h=>by show f 0*sprod n (λi=>f i.succ)=1;rw[h 0,x7 n _ (λi=>h i.succ),Wn]
lemma CX:∀ (n:ℕ) (f:Fin n→D) (t:Fin n),(∀ i,i≠t→ f i=1)→
    sprod n f= f t
  | 0,_,t,_=>t.elim0
  | n+1,f,t,h=>by show f 0*sprod n (λi=>f i.succ)= f t;by_cases ht:t=0;(· rw[x7 n _ (λi=>h i.succ (by rw[ht]; exact Fin.succ_ne_zero i)),UH,ht]);· rw[x7 n _ (λi=>h i.succ (by rw[ht]; exact Fin.succ_ne_zero i)),UH,ht];rw[h 0 (λh0=>ht h0.symm),Wn];exact CX n _ t' (λi hi=>h i.succ (λh'=>hi (Fin.succ_injective _ h')))
lemma KW:∀ (n:ℕ) (f g:Fin n→D),(∀ i j,f i≠1→ g j≠1→i<j)→
    sprod n f*sprod n g=sprod n (λi=>f i*g i)
  | 0,_,_,_=>by show (1:D)*1=1;rw[Wn]
  | n+1,f,g,h=>by show f 0*sprod n (λi=>f i.succ)*(g 0*sprod n (λi=>g i.succ))= f 0*g 0*sprod n (λi=>f i.succ*g i.succ);by_cases hg:g 0=1;(· rw[hg,Wn,UH,UQ];congr 1;exact KW n _ _ (λi j hi hj=>Uz.mp (h _ _ hi hj)));· have hf:∀ i,f i=1:=(by intro i;by_contra hi;exact absurd (h i 0 hi hg) (Oa i));rw[x7 n _ (λi=>hf i.succ),hf 0];simp only[Wn];congr 1;congr 1;funext i;rw[hf i.succ,Wn]
lemma J7 {n:ℕ} (X:Fin n→D) (e1 e2:Fin n→ℕ) (h:∀ u v,e1 u≠0→e2 v≠0→u<v):gJ X e1*gJ X e2=gJ X (e1+e2):=by unfold gJ;rw[KW];(· have hf:∀ i,f i=1:=(by intro i;by_contra hi;exact absurd (h i 0 hi hg) (Oa i));funext i;rw[Vc,Xh]);· intro i j hi hj;refine h i j (λh0=>hi ?_) (λh0=>hj ?_);(· simp only[h0,Y6]);· simp only[h0,Y6]
def delta {n:ℕ} (t:Fin n) (k:ℕ):Fin n→ℕ:=λu=>if u=t then k else 0
lemma Ld {n:ℕ} (X:Fin n→D) (t:Fin n) (k:ℕ):gJ X (delta t k)=X t^k:=by unfold gJ;rw[CX n _ t];(· simp only[h0,Y6];rw[if_pos rfl]);· intro i hi;show X i^(if i=t then k else 0)=1;rw[if_neg hi,Y6]
lemma abw {n:ℕ} (X:Fin n→D):gJ X (λ_=> 0)=1:=by unfold gJ;exact x7 n _ (λi=>Y6 _)
end SProd
section CardLe
variable {D:Type u} [Group D]
lemma pI (K:Subgroup D) (x:D) (q:ℕ) (hq:0<q) (r6:∀ y∈K,x*y *x⁻¹∈K) (hpow:x^q∈K) (S:Set D) (hS:S⊆insert x (K:Set D)):∀ z∈ZA S,∃ y∈K,∃ k:ℕ,z=y *x^k:=by
 have acd:∀ m:ℕ,∀ y∈K,x^m*y *(x^m)⁻¹∈K:=by
  intro m;induction m with
  | zero=>intro y hy; simpa using hy
  | succ m ih=>
    intro y hy
    have:=r6 _ (ih y hy)
    convert this using 1
    group
 intro z hz;induction hz using Subgroup.closure_induction_left with
 | one=>exact ⟨1,one_mem _,0,by simp⟩
 | mul_left g hg z hz ih=>
   obtain ⟨y,hy,k,rfl⟩:=ih
   rcases P9.mp (hS hg) with rfl | hg'
   · exact ⟨g*y *g⁻¹,r6 y hy,k+1,by group⟩
   · exact ⟨g*y *g⁻¹,r6 y hy,k+1,by group⟩
 | inv_mul_cancel g hg z hz ih=>
   obtain ⟨y,hy,k,rfl⟩:=ih
   rcases P9.mp (hS hg) with rfl | hg'
   · obtain ⟨q',rfl⟩:∃ q',q=q'+1:=⟨q - 1,by omega⟩;refine ⟨g^q'*((g^(q'+1))⁻¹*y)*(g^q')⁻¹,acd q' _ (mul_mem (inv_mem hpow) hy),q'+k,?_⟩;group
   · exact ⟨g⁻¹*y,mul_mem (inv_mem hg') hy,k,by group⟩
lemma BZ [Finite D] (K:Subgroup D) (x:D) (q:ℕ) (hq:0<q) (r6:∀ y∈K,x*y *x⁻¹∈K) (hpow:x^q∈K) (S:Set D) (hS:S⊆insert x (K:Set D)):ZB (ZA S)≤ZB K*q:=by
 have key:∀ z∈ZA S,∃ yk:K×Fin q,z=(yk.1:D)*x^(yk.2:ℕ):=(by intro z hz;obtain ⟨y,hy,k,rfl⟩:=pI K x q hq r6 hpow S hS z hz;refine ⟨(⟨y *(x^q)^(k/q),mul_mem hy (pow_mem hpow _)⟩,⟨k % q,W3 _ hq⟩),?_⟩;show y *x^k=y *(x^q)^(k/q)*x^(k % q);rw[UQ, ← X5, ← Xh,Wa]);choose F hF using key
 have fo:Z8 (λz:ZA S=>F z.1 z.2):=by
   intro z z' h;have h':F z.1 z.2=F z'.1 z'.2:=h;apply Zu
   calc z.1=((F z.1 z.2).1:D)*x^((F z.1 z.2).2:ℕ):=hF _ _
     _=((F z'.1 z'.2).1:D)*x^((F z'.1 z'.2).2:ℕ):=by rw[h']
     _=z'.1:=(hF _ _).symm
 have hc:=Yy _ fo;rwa[W7,Xk]at hc
lemma GW (T:Set D) (x:D) (h:∀ z∈T,x*z*x⁻¹∈ZA T):∀ y∈ZA T,x*y *x⁻¹∈ZA T:=by intro y hy;have cO:ZA T≤(ZA T).comap (MulAut.conj x).toMonoidHom:=(by rw[ZE];intro z hz;exact h z hz);simpa using cO hy
lemma xT [Finite D] {n:ℕ} (X:Fin n→D) (q:Fin n→ℕ)
    (hq:∀ t,0<q t) (prec:Fin n→Fin n→Prop)
    (Ml:∀ t,¬ prec t t) (MO:∀ t u,prec t u→¬ prec u t)
    (nW:∀ S:Finset (Fin n),S.Nonempty→∃ t∈S,∀ u∈S,u≠t→prec t u)
    (hpow:∀ t,X t^q t∈ZA (X '' {u | prec t u}))
    (r6:∀ t u,prec t u→X t *X u*(X t)⁻¹∈ZA (X '' {u | prec t u})):
    ∀ S:Finset (Fin n),(∀ t∈S,∀ u,prec t u→u∈S)→
      ZB (ZA (X '' (S:Set (Fin n))))≤∏ t∈S,q t:=by
  suffices h:∀ k,∀ S:Finset (Fin n),S.card=k→(∀ t∈S,∀ u,prec t u→u∈S)→ZB (ZA (X '' (S:Set (Fin n))))≤∏ t∈S,q t from λS hS=>h _ S rfl hS
  intro k
  induction k with
  | zero=>
    intro S hS _
    rw[R5.mp hS]
    simp
  | succ k ih=>
    intro S hS Qb
    have d6:S.Nonempty:=SF.mp (by omega)
    obtain ⟨t,GJ,GC⟩:=nW S d6
    have abp:∀ t'∈S.erase t,∀ u,prec t' u→u∈S.erase t:=by intro t' iQ u hu;have Nz:=Xo iQ;have abj:=Xx iQ;refine WI.mpr ⟨?_,Qb t' Nz u hu⟩;rintro rfl;exact MO _ _ (GC t' Nz abj) hu
    have dS:(S.erase t).card=k:=by rw[Sm GJ];omega
    have hK:=ih (S.erase t) dS abp
    have abE:ZA (X '' {u | prec t u})≤ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))):=by apply ZS;rintro _ ⟨u,hu,rfl⟩;have oE:prec t u:=hu;refine ⟨u,?_,rfl⟩;rw[Y9];refine WI.mpr ⟨?_,Qb t GJ u oE⟩;rintro rfl;exact Ml _ oE
    have acf:=GW (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))) (X t) (by rintro _ ⟨u,hu,rfl⟩;rw[Y9]at hu;have p7:=Xx hu;have huS:=Xo hu;exact abE (r6 t u (GC u huS p7)))
    have hS':X '' (S:Set (Fin n))⊆
        insert (X t) ((ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))):
          Subgroup D):Set D):=by
     rintro _ ⟨u,hu,rfl⟩
     rw[Y9]at hu
     by_cases p7:u=t
     · rw[p7];exact RA _ _
     · exact abE (r6 t u (GC u huS p7));rw[Y9];exact WI.mpr ⟨p7,hu⟩
    have ac_:=BZ _ (X t) (q t) (hq t) acf (abE (hpow t)) _ hS'
    calc ZB (ZA (X '' (S:Set (Fin n))))
        ≤ZB (ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))))*q t:=ac_
      _≤(∏ u∈S.erase t,q u)*q t:=Za _ hK
      _=∏ u∈S,q u:=by rw[mul_comm,UC S q GJ]
lemma Jj [Finite D] {n:ℕ} (X:Fin n→D) (q:Fin n→ℕ)
    (prec:Fin n→Fin n→Prop) (MO:∀ t u,prec t u→¬ prec u t)
    (nW:∀ S:Finset (Fin n),S.Nonempty→∃ t∈S,∀ u∈S,u≠t→prec t u)
    (hnot:∀ t k,0<k→k<q t→X t^k∉ZA (X '' {u | prec t u})):
    ∀ S:Finset (Fin n),(∀ t∈S,∀ u,prec t u→u∈S)→
      ∏ t∈S,q t≤ZB (ZA (X '' (S:Set (Fin n)))):=by
  suffices h:∀ k,∀ S:Finset (Fin n),S.card=k→(∀ t∈S,∀ u,prec t u→u∈S)→∏ t∈S,q t≤ZB (ZA (X '' (S:Set (Fin n)))) from λS hS=>h _ S rfl hS
  intro k
  induction k with
  | zero=>
    intro S hS _
    rw[R5.mp hS]
    simp
  | succ k ih=>
    intro S hS Qb
    have d6:S.Nonempty:=SF.mp (by omega)
    obtain ⟨t,GJ,GC⟩:=nW S d6
    have abp:∀ t'∈S.erase t,∀ u,prec t' u→u∈S.erase t:=by intro t' iQ u hu;have Nz:=Xo iQ;have abj:=Xx iQ;refine WI.mpr ⟨?_,Qb t' Nz u hu⟩;rintro rfl;exact MO _ _ (GC t' Nz abj) hu
    have dS:(S.erase t).card=k:=by rw[Sm GJ];omega
    have hK:=ih (S.erase t) dS abp
    have hKL:ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n)))≤ZA (X '' (S:Set (Fin n))):=by apply ZS;rintro _ ⟨u,hu,rfl⟩;exact ⟨u,Y9.mpr (Xo (Y9.mp hu)),rfl⟩
    have hKs:ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n)))≤ZA (X '' {u | prec t u}):=by apply ZS;rintro _ ⟨u,hu,rfl⟩;have oE:=Y9.mp hu;exact ⟨u,GC u (Xo oE) (Xx oE),rfl⟩
    have hxL:X t∈ZA (X '' (S:Set (Fin n))):=ZD ⟨t,Y9.mpr GJ,rfl⟩
    have fo :Z8
        (fun yk:ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n)))×
            Fin (q t)=>
          (⟨(yk.1:D)*X t^(yk.2:ℕ),mul_mem (hKL yk.1.2) (pow_mem hxL _)⟩:
            ZA (X '' (S:Set (Fin n))))):=by
      intro a b h
      have heq:(a.1:D)*X t^(a.2:ℕ)=(b.1:D)*X t^(b.2:ℕ):= congrArg XJ h
      have hkk:(a.2:ℕ)=b.2:=by by_contra d6;rcases Nat.lt_or_gt_of_ne d6 with (f5 | f5);(· have e1:X t^((b.2:ℕ) - a.2)=(b.1:D)⁻¹*a.1:=(by rw[pow_sub _ f5.le,eq_mul_inv_of_mul_eq heq];group);have cI:X t^((b.2:ℕ) - a.2)∈ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))):=(by rw[e1];exact mul_mem (inv_mem b.1.2) a.1.2);have uL:=b.2.isLt;exact hnot t _ (by omega) (by omega) (hKs cI));· have e1:X t^((b.2:ℕ) - a.2)=(b.1:D)⁻¹*a.1:=(by rw[pow_sub _ f5.le,eq_mul_inv_of_mul_eq heq];group);have cI:X t^((a.2:ℕ) - b.2)∈ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))):=(by rw[e1];exact mul_mem (inv_mem a.1.2) b.1.2);have ha2:=a.2.isLt;exact hnot t _ (by omega) (by omega) (hKs cI)
      have hy:(a.1:D)=b.1:=by rw[hkk]at heq;exact Vm heq
      exact V7 (Zu hy) (YL hkk)
    have hc:=Yy _ fo
    rw[W7,Xk]at hc
    calc ∏ u∈S,q u=(∏ u∈S.erase t,q u)*q t:=by
          rw[mul_comm,UC S q GJ]
      _≤ZB (ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))))*q t:=Za _ hK
      _≤_:=hc
end CardLe
section Data
structure aO where
  n:ℕ
  s:ℕ
  lv:Fin n→ℕ
  df:Fin n→Fin n×Fin n
  a:Fin n→ℕ
  b:Fin n→Fin n→ℕ
  c:Fin n→Fin n→Fin n→ℕ
namespace aO
def prec (d:aO) (t u:Fin d.n):Prop:=d.lv t<d.lv u∨(d.lv t=d.lv u∧u.val<t.val)
def q8 (d:aO) (t k:Fin d.n):Prop:=(d.lv t=0∧d.lv k=0∧t<k)∨(d.lv t=1∧k.val≤(d.df t).2.val)∨(2≤d.lv t∧k.val<d.s)
structure qA (d:aO):Prop where
  mono:∀ t u:Fin d.n,t≤u→d.lv t≤d.lv u
  y9:d.s≤d.n
  core:∀ t:Fin d.n,t.val<d.s→d.lv t=0
  xB:∀ t,1≤d.lv t→d.lv (d.df t).1+1=d.lv t
  kS:∀ t,1≤d.lv t→(d.df t).2.val<d.s
  o3:∀ t,d.lv t=1→(d.df t).1< (d.df t).2
structure Valid (d:aO):Prop extends qA d where
  HR:∀ t u,d.b t u≠0→d.prec t u
  zz:∀ t k u,d.c t k u≠0→d.lv t<d.lv u
def Bounded (p:ℕ) (d:aO):Prop:=(∀ t u,d.b t u<p^d.a u)∧(∀ t k u,d.c t k u<p^d.a u)
lemma EI (d:aO) (t:Fin d.n):¬ d.prec t t:=by unfold prec;omega
lemma AS (d:aO) (t u:Fin d.n) (h:d.prec t u):¬ d.prec u t:=by unfold prec at *;omega
lemma Gm (d:aO) (S:Finset (Fin d.n)) (hS:S.Nonempty):∃ t∈S,∀ u∈S,u≠t→d.prec t u:=by obtain ⟨t0,ht0,ac5⟩:=RB S d.lv hS;have hT:(S.filter (λu=>d.lv u=d.lv t0)).Nonempty:=⟨t0,ZI.mpr ⟨ht0,rfl⟩⟩;obtain ⟨t,htT,FJ⟩:=Vt _ (λu:Fin d.n=>u.val) hT;obtain ⟨GJ,htl⟩:=ZI.mp htT;refine ⟨t,GJ,λu huS p7=>?_⟩;have h1:=ac5 u huS;unfold prec;by_cases hl:d.lv u=d.lv t0;(· have h2:=FJ u (ZI.mpr ⟨huS,hl⟩);have h3:u.val≠t.val:=(λh=>p7 (YL h));right;constructor;(· omega);· have jK:u.val≤t.val:=h2;omega);· left;omega
end aO
structure iz (p:ℕ) (d:aO) {G:Type u} [Group G] (X:Fin d.n→G):Prop where
  card:ZB G=p^(∑ t,d.a t)
  gen:ZA (ZF X)=⊤
  FL:∀ t,1≤d.lv t→X t=⁅X (d.df t).1,X (d.df t).2⁆
  pow:∀ t,X t^(p^d.a t)=gJ X (d.b t)
  DQ:∀ t k,d.lv t=0→d.lv k=0→t<k→⁅X t,X k⁆=gJ X (d.c t k)
  HW:∀ t k:Fin d.n,d.lv t=1→k.val≤(d.df t).2.val→⁅X t,X k⁆=gJ X (d.c t k)
  GD:∀ t k:Fin d.n,2≤d.lv t→k.val<d.s→⁅X t,X k⁆=gJ X (d.c t k)
end Data
section CardData
variable {D:Type u} [Group D]
abbrev iW (d:aO) (Z:Fin d.n→D) (v:ℕ):Set D:=Z '' {t | d.lv t=v}
def dE (d:aO) (Z:Fin d.n→D) (k:ℕ):D:=if h:k<d.n then Z ⟨k,h⟩ else 1
lemma sD (d:aO) (Z:Fin d.n→D) {k:ℕ} (h:k<d.n):dE d Z k=Z ⟨k,h⟩:=by unfold dE;rw[dif_pos h]
lemma La (d:aO) (Z:Fin d.n→D) (k:Fin d.n):dE d Z k.val=Z k:=sD d Z k.isLt
def Ip (d:aO):Set (ℕ×ℕ):={ab | ∃ t,d.lv t=1∧ab=((d.df t).1.val,(d.df t).2.val)}
lemma wY (d:aO) {ab:ℕ×ℕ}:ab∈Ip d↔∃ t,d.lv t=1∧ab=((d.df t).1.val,(d.df t).2.val):=U8
lemma aaI (d:aO) (hd:d.qA) (t:Fin d.n) (ht:1≤d.lv t):(d.df t).1.val<t.val:=by have h1:=hd.xB t ht;by_contra aeW;have h2:=hd.mono t (d.df t).1 (TZ.mpr (by omega));omega
lemma oA (d:aO) (hd:d.qA) (Z:Fin d.n→D) (lO:∀ t,1≤d.lv t→Z t=⁅Z (d.df t).1,Z (d.df t).2⁆):∀ t,Z t∈lcs D (d.lv t):=by refine JX ?_;intro t ih;by_cases h0:d.lv t=0;(· rw[h0,lcs_zero];exact ZO _);· rw[h0,lcs_zero];have acZ:=ih (d.df t).1 (aaI d hd t h1);rw[← hd.xB t h1,lO t h1];exact a8 acZ _
lemma BK (d:aO) (hd:d.qA) (Z:Fin d.n→D) (dV:ZA (ZF Z)=⊤) (hN:∃ N,lcs D N=⊥) (lO:∀ t,1≤d.lv t→Z t=⁅Z (d.df t).1,Z (d.df t).2⁆) (aa1:∀ i k,d.lv i=0→d.lv k=0→⁅Z i,Z k⁆∈ZA (iW d Z 1)⊔lcs D 2) (aaW:∀ t k:Fin d.n,d.lv t=1→k.val≤(d.df t).2.val→⁅Z t,Z k⁆∈ZA (iW d Z 2)⊔lcs D 3) (aaU:∀ t k:Fin d.n,2≤d.lv t→k.val<d.s→⁅Z t,Z k⁆∈ZA (iW d Z (d.lv t+1))⊔lcs D (d.lv t+2)):∀ w,1≤w→lcs D w≤ZA (Z '' {u | w≤d.lv u}):=by have jV:= oA d hd Z lO;have hu:∀ k:Fin d.n,dE d Z k.val=Z k:=La d Z;have hP:∀ ab∈Ip d,ab.1<ab.2∧ab.2<d.s:=(by intro ab hab;obtain ⟨t,ht,rfl⟩:=(wY d).mp hab;exact ⟨XO.mp (hd.o3 t ht),hd.kS t (by omega)⟩);have EE:iW d Z 1=(λab:ℕ×ℕ=> ⁅dE d Z ab.1,dE d Z ab.2⁆) '' Ip d:=(by ext x;constructor;(· rintro ⟨t,ht,rfl⟩;have iQ:d.lv t=1:=ht;refine ⟨((d.df t).1.val,(d.df t).2.val),(wY d).mpr ⟨t,iQ,rfl⟩,?_⟩;show ⁅dE d Z (d.df t).1.val,dE d Z (d.df t).2.val⁆=Z t;rw[hu,hu,lO t (by omega)]);· rintro ⟨ab,hab,rfl⟩;obtain ⟨t,ht,rfl⟩:=(wY d).mp hab;refine ⟨t,ht,?_⟩;show Z t=⁅dE d Z (d.df t).1.val,dE d Z (d.df t).2.val⁆;rw[hu,hu];exact lO t (by omega));have lH:∀ w,1≤w→∀ x∈iW d Z (w+1),∃ y∈ZA (iW d Z w),∃ b<d.s,x =⁅y,dE d Z b⁆:=(by intro w hw x hx;obtain ⟨t,ht,rfl⟩:=hx;have iQ:d.lv t=w+1:=ht;have h1:1≤d.lv t:=(by omega);have ha:d.lv (d.df t).1=w:=(by have:=hd.xB t h1; omega);refine ⟨Z (d.df t).1,ZD ⟨(d.df t).1,ha,rfl⟩,(d.df t).2.val,hd.kS t h1,?_⟩;rw[hu];exact lO t h1);have zL:ZA (iW d Z 0)⊔lcs D 1=⊤:=(by rw[Yo, ← dV,ZE];rintro _ ⟨t,rfl⟩;by_cases h0:d.lv t=0;(· exact ZK (ZD ⟨t,h0,rfl⟩));· exact ZK (ZD ⟨t,h0,rfl⟩));have hH1:∀ x∈iW d Z 0,∀ y∈iW d Z 0,⁅x,y⁆∈ZA (iW d Z 1)⊔lcs D 2:=(by rintro _ ⟨i,hi,rfl⟩ _ ⟨k,hk,rfl⟩;exact aa1 i k hi hk);have hH2:∀ ab∈Ip d,∀ k≤ab.2,⁅⁅dE d Z ab.1,dE d Z ab.2⁆,dE d Z k⁆∈ZA (iW d Z 2)⊔lcs D 3:=(by intro ab hab k hk;obtain ⟨t,ht,rfl⟩:=(wY d).mp hab;have lK:k≤(d.df t).2.val:=hk;have BH:k<d.n:=(by have:=hd.kS t (by omega);have:=hd.y9;omega);show ⁅⁅dE d Z (d.df t).1.val,dE d Z (d.df t).2.val⁆,dE d Z k⁆∈_;rw[hu,hu, ← lO t (by omega),sD d Z BH];exact aaW t ⟨k,BH⟩ ht lK);have hH3:∀ w,2≤w→∀ x∈iW d Z w,∀ k<d.s,⁅x,dE d Z k⁆∈ZA (iW d Z (w+1))⊔lcs D (w+2):=(by rintro w hw _ ⟨t,ht,rfl⟩ k hk;have iQ:d.lv t=w:=ht;have BH:k<d.n:=lt_of_lt_of_le hk hd.y9;rw[sD d Z BH];have abu:=aaU t ⟨k,BH⟩ (by omega) hk;rwa[iQ]at abu);obtain ⟨N,hN⟩:=hN;have L7:=J6 d.s (dE d Z) (iW d Z 0) (Ip d) (iW d Z) hP EE lH zL hH1 hH2 hH3 N hN;intro w hw;refine WS (L7 w hw) ?_;rw[ZE];intro x hx;simp only[Set.mem_iUnion,PY,exists_prop]at hx;obtain ⟨v,hv,t,ht,rfl⟩:=hx;have iQ:d.lv t=v:=ht;exact ZD ⟨t,(show w≤d.lv t by omega),rfl⟩
lemma IE [Finite D] {p:ℕ} (hp:0<p) (d:aO) (hd:d.Valid) (Z:Fin d.n→D) (dV:ZA (ZF Z)=⊤) (hN:∃ N,lcs D N=⊥) (lO:∀ t,1≤d.lv t→Z t=⁅Z (d.df t).1,Z (d.df t).2⁆) (hpow:∀ t,Z t^(p^d.a t)∈ZA (Z '' {u | d.prec t u})) (hc0:∀ t k,d.lv t=0→d.lv k=0→t<k→⁅Z t,Z k⁆∈ZA (Z '' {u | d.lv t<d.lv u})) (lT:∀ t k:Fin d.n,d.lv t=1→k.val≤(d.df t).2.val→⁅Z t,Z k⁆∈ZA (Z '' {u | d.lv t<d.lv u})) (uj:∀ t k:Fin d.n,2≤d.lv t→k.val<d.s→⁅Z t,Z k⁆∈ZA (Z '' {u | d.lv t<d.lv u})):ZB D ≤p^(∑ t,d.a t):=by have jV:= oA d hd.toqA Z lO;have o6:∀ (P Q:Fin d.n→Prop),(∀ u,P u→Q u)→ZA (Z '' {u | P u})≤ZA (Z '' {u | Q u}):=(λP Q h=>ZS (by rintro _ ⟨u,hu,rfl⟩; exact ⟨u,h u hu,rfl⟩));have L9:∀ w,1≤w→ZA (Z '' {u | w≤d.lv u})≤ZA (iW d Z w)⊔lcs D (w+1):=(by intro w hw;rw[ZE];rintro _ ⟨t,ht,rfl⟩;have iQ:w≤d.lv t:=ht;rcases XU w (d.lv t) with (aeV | Eo);(· exact ZL (bC (D:=D) (show w+1≤d.lv t by omega) (jV t)));· exact ZL (bC (D:=D) (show w+1≤d.lv t by omega) (jV t)));have aa1:∀ i k,d.lv i=0→d.lv k=0→⁅Z i,Z k⁆∈ZA (iW d Z 1)⊔lcs D 2:=(by intro i k gN lK;rcases Vq i k with (hik | rfl | hki);(· exact ZL (bC (D:=D) (show w+1≤d.lv t by omega) (jV t)));(· exact ZL (bC (D:=D) (show w+1≤d.lv t by omega) (jV t));exact one_mem _);· exact ZL (bC (D:=D) (show w+1≤d.lv t by omega) (jV t));exact inv_mem (L9 1 YD (o6 _ _ (λu hu=>by omega) (hc0 k i lK gN hki))));have aaW:∀ t k:Fin d.n,d.lv t=1→k.val≤(d.df t).2.val→⁅Z t,Z k⁆∈ZA (iW d Z 2)⊔lcs D 3:=(λt k ht hk=>L9 2 (by omega) (o6 _ _ (λu hu=>by omega) (lT t k ht hk)));have aaU:∀ t k:Fin d.n,2≤d.lv t→k.val<d.s→⁅Z t,Z k⁆∈ZA (iW d Z (d.lv t+1))⊔lcs D (d.lv t+2):=(by intro t k ht hk;have abu:=L9 (d.lv t+1) (by omega) (o6 _ _ (λu hu=>by omega) (uj t k ht hk));rwa[show d.lv t+1+1=d.lv t+2 by omega]at abu);have f6:=BK d hd.toqA Z dV hN lO aa1 aaW aaU;have r6:∀ t u,d.prec t u→Z t *Z u*(Z t)⁻¹∈ZA (Z '' {u | d.prec t u}):=(by intro t u htu;have he:Z t *Z u*(Z t)⁻¹=⁅Z t,Z u⁆*Z u:=(by simp only[commutatorElement_def];group);rw[he];refine mul_mem ?_ (ZD ⟨u,htu,rfl⟩);have h1:= f6 (d.lv u+1) (by omega) (bF (Z t) (jV u));refine o6 _ _ (λu' oE=>?_) h1;have adS:d.lv u+1≤d.lv u':= oE;have adR:d.lv t<d.lv u∨(d.lv t=d.lv u∧u.val<t.val):=htu;exact Y7 (by omega));have dS:=xT Z (λt=>p^d.a t) (λt=>XD hp _) d.prec d.EI d.AS d.Gm hpow r6 ZU (λ_ _ _ _=>Zb _);have o5:∏ t∈(ZU:Finset (Fin d.n)),(λt=>p^d.a t) t=p^(∑ t,d.a t):=XB _ _ _;rw[W8,RD,dV,Yn]at dS;exact dS.trans (WT o5)
end CardData
section Rigid
variable {G G':Type u} [Group G] [Group G']
lemma D5 [Finite G] [Finite G'] [XN G] [XN G'] {p:ℕ} (hp:0<p) (d:aO) (hd:d.Valid) (X:Fin d.n→G) (X':Fin d.n→G') (h:iz p d X) (h':iz p d X'):ZB (diagSub X X')≤p^(∑ t,d.a t):=by
 have hF:∀ e,pW X X' (gJ (ju X X') e)=gJ X e:=(λe=>O7 _ _ _);have hS:∀ e,pL X X' (gJ (ju X X') e)=gJ X' e:=(λe=>O7 _ _ _);have m9:∀ (x:diagSub X X') (e:Fin d.n→ℕ),pW X X' x =gJ X e→pL X X' x =gJ X' e→x =gJ (ju X X') e:=(by intro x e h1 h2;apply Ni X X';(· rw[h1,hF]);· rw[h2,hS]);refine IE hp d hd (ju X X') (Jx X X') ?_ ?_ ?_ ?_ ?_ ?_;(· exact Yh.mp inferInstance);· intro t ht;apply Ni X X';(· simp only[YW,oZ];exact h.FL t ht);· simp only[YW,oL];exact h'.FL t ht
 · exact Yh.mp inferInstance
   rw [m9 (ju X X' t^(p^d.a t)) (d.b t) (by simp only[map_pow,oZ]; exact h.pow t)
     (by simp only[map_pow,oL]; exact h'.pow t)]
   exact vI _ _ _ (λu hu=>hd.HR t u hu)
 · intro t k ht hk Nh
   rw [m9 ⁅ju X X' t,ju X X' k⁆ (d.c t k) (by simp only[YW,oZ]; exact h.DQ t k ht hk Nh)
     (by simp only[YW,oL]; exact h'.DQ t k ht hk Nh)]
   exact vI _ _ _ (λu hu=>hd.zz t k u hu)
 · intro t k ht hk
   rw [m9 ⁅ju X X' t,ju X X' k⁆ (d.c t k) (by simp only[YW,oZ]; exact h.HW t k ht hk)
     (by simp only[YW,oL]; exact h'.HW t k ht hk)]
   exact vI _ _ _ (λu hu=>hd.zz t k u hu)
 · intro t k ht hk
   rw [m9 ⁅ju X X' t,ju X X' k⁆ (d.c t k) (by simp only[YW,oZ]; exact h.GD t k ht hk)
     (by simp only[YW,oL]; exact h'.GD t k ht hk)]
   exact vI _ _ _ (λu hu=>hd.zz t k u hu)
lemma LJ {p:ℕ} (hp:p.Prime) [Finite G] [Finite G'] (d:aO) (hd:d.Valid) (X:Fin d.n→G) (X':Fin d.n→G') (h:iz p d X) (h':iz p d X'):Nonempty (G≃*G'):=by have:Fact p.Prime:=⟨hp⟩;have:XN G:=(YK h.card).isNilpotent;have:XN G':=(YK h'.card).isNilpotent;have hK:=D5 hp.pos d hd X X' h h';have tM:Ur (pW X X'):=(Nu X X' h.gen).bijective_of_nat_card_le (by rw[h.card]; exact hK);have uL:Ur (pL X X'):=(MA X X' h'.gen).bijective_of_nat_card_le (by rw[h'.card]; exact hK);exact ⟨(RU (pW X X') tM).symm.trans (RU (pL X X') uL)⟩
end Rigid
section Layers
variable {G:Type u} [Group G]
def jv (d:aO) (w j:ℕ):Set (Fin d.n):={u | w<d.lv u∨(w=d.lv u∧u.val<j)}
lemma dW (d:aO) {w j:ℕ} {u:Fin d.n}:u∈jv d w j↔w<d.lv u∨(w=d.lv u∧u.val<j):=U8
noncomputable def e9 (p:ℕ) (d:aO) (X:Fin d.n→G) (t:Fin d.n):ℕ:=sInf {a:ℕ | X t^(p^a)∈ZA (X '' jv d (d.lv t) t.val)}
def Bz (p:ℕ) (d:aO) (X:Fin d.n→G) (w j:ℕ):Prop:=∀ z∈ZA (X '' jv d w j),∃ e:Fin d.n→ℕ,(∀ u,e u≠0→u∈jv d w j)∧(∀ u,e u<p^e9 p d X u)∧z=gJ X e
variable {p m:ℕ} (d:aO) (X:Fin d.n→G)
lemma oM [Finite G] (hG:ZB G=p^m) (t:Fin d.n):X t^(p^e9 p d X t)∈ZA (X '' jv d (d.lv t) t.val):=by have d6:{a:ℕ | X t^(p^a)∈ZA (X '' jv d (d.lv t) t.val)}.Nonempty:=(by refine ⟨m,?_⟩;show X t^(p^m)∈ZA (X '' jv d (d.lv t) t.val);rw[← hG,TY];exact one_mem _);exact Wr d6
lemma aad [Finite G] (hp:p.Prime) (hG:ZB G=p^m) (t:Fin d.n) (k:ℕ) (Bv:0<k) (hk:k<p^e9 p d X t):X t^k∉ZA (X '' jv d (d.lv t) t.val):=by intro cI;have h2:X t^(p^m)∈ZA (X '' jv d (d.lv t) t.val):=(by rw[← hG,TY];exact one_mem _);obtain ⟨e, -,he⟩:=(Yp hp).mp (Nat.gcd_dvd_right k (p^m));have h3:X t^(Nat.gcd k (p^m))∈ZA (X '' jv d (d.lv t) t.val):=(by have h4:X t^((Nat.gcd k (p^m):ℕ):ℤ)∈ZA (X '' jv d (d.lv t) t.val):=(by rw[OE,ON,TW,TW,WO,WO];exact mul_mem (OO cI _) (OO h2 _));rwa[WO]at h4);rw[he]at h3;have cO:e9 p d X t≤e:=WK h3;have wO:p^e∣k:=(by rw[← he];exact Nat.gcd_dvd_left k (p^m));have h5:p^e≤k:=Nat.le_of_dvd Bv wO;have h6:p^e9 p d X t≤p^e:=Zk hp.pos cO;exact absurd (lt_of_lt_of_le (VT h5 hk) h6) (UO _)
lemma EZ (jV:∀ t,X t∈lcs G (d.lv t)) (f6:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})) (w j:ℕ):(ZA (X '' jv d w j)).Normal:=by refine d8 (n:=w) ?_ ?_;(· refine (f6 (w+1) (by omega)).trans (ZS ?_);rintro _ ⟨u,hu,rfl⟩;exact ⟨u,Y7 hu,rfl⟩);· refine (f6 (w+1) (by omega)).trans (ZS ?_);rintro _ ⟨u,hu,rfl⟩;have oE:=(dW d).mp hu;exact bC (D:=G) (show w≤d.lv u by omega) (jV u)
lemma KX {w j w' j':ℕ} (h:jv d w j=jv d w' j') (H:Bz p d X w' j'):Bz p d X w j:=by unfold Bz at *;rw[h];exact H
lemma aaz (hp:0<p) {w:ℕ} (j:ℕ) (h:∀ u:Fin d.n,d.lv u<w):Bz p d X w j:=by intro z hz;have acz:jv d w j= ∅ :=(by ext u;simp only[dW,Rm,iff_false];have:=h u;omega);rw[acz,Ob,Sz,WB]at hz;refine ⟨λ_=> 0,λu hu=> (hu rfl).elim,λu=>XD hp _,?_⟩;rw[hz,abw]
lemma abB {w:ℕ} (H:Bz p d X (w+1) d.n):Bz p d X w 0:=by refine KX d X ?_ H;ext u;simp only[dW];have:=u.isLt;constructor;(· intro h;omega);· intro h;omega
lemma aaV [Finite G] (hp:p.Prime) (hG:ZB G=p^m) (hd:d.qA) (jV:∀ t,X t∈lcs G (d.lv t)) (f6:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})) {w j:ℕ} (hj:Bz p d X w j) (h0:Bz p d X w 0):Bz p d X w (j+1):=by
  have f5:∀ u v:Fin d.n,d.lv u<d.lv v→u<v:=(by intro u v h;by_contra hc;have:=hd.mono v u (not_lt.mp hc);omega);by_cases qO:∃ t:Fin d.n,t.val=j∧d.lv t=w;swap;(· refine KX d X ?_ hj;ext u;simp only[dW];constructor;(· rintro (h | ⟨h1,h2⟩);(· exact Y7 h);· exact Y7 h;rcases XU u.val j with (h3 | h3);(· exact h3);· exact h3);· exact Y7 h;(· exact Y7 h);· exact Y7 h);obtain ⟨t,rfl,rfl⟩:=qO;intro z hz;have hq:0<p^e9 p d X t:=XD hp.pos _;have hK:=EZ d X jV f6 (d.lv t) t.val;have hS:X '' jv d (d.lv t) (t.val+1)⊆insert (X t) ((ZA (X '' jv d (d.lv t) t.val):Subgroup G):Set G):=(by rintro _ ⟨u,hu,rfl⟩;by_cases p7:u=t;(· rw[p7];exact RA _ _);· rw[p7];have oE:=(dW d).mp hu;have d6:u.val≠t.val:=(λh=>p7 (YL h));exact (dW d).mpr (by omega));obtain ⟨y,hy,k,rfl⟩:=pI _ (X t) _ hq (λy hy=>hK.conj_mem y hy (X t)) (oM d X hG t) _ hS z hz
  obtain ⟨y',H_,k',lK,hyk⟩:∃ y'∈ZA (X '' jv d (d.lv t) t.val),
      ∃ k'<p^e9 p d X t,y *X t^k=y'*X t^k':=
    ⟨y *(X t^(p^e9 p d X t))^(k/p^e9 p d X t),
      mul_mem hy (pow_mem (oM d X hG t) _),k % p^e9 p d X t,W3 _ hq,
      by rw[UQ, ← X5, ← Xh,Wa]⟩
  rw[hyk];obtain ⟨e',MG,ad0,rfl⟩:=hj y' H_;have qu:gJ X e'=gJ X (λu=>if d.lv u=d.lv t then e' u else 0)*gJ X (λu=>if d.lv u=d.lv t then 0 else e' u):=(by rw[J7];(· congr 1;funext u;simp only[Vc];split_ifs<;>simp);· intro u v hu hv;apply f5;have hu1:d.lv u=d.lv t:=(by by_contra hc;apply hu;show (if d.lv u=d.lv t then e' u else 0)=0;rw[if_neg hc]);have hv1:d.lv v≠d.lv t∧e' v≠0:=(by by_cases hc:d.lv v=d.lv t;(· exfalso;apply hv;show (if d.lv v=d.lv t then 0 else e' v)=0;rw[if_pos hc]);· exfalso;show (if d.lv v=d.lv t then 0 else e' v)=0;rw[if_neg hc,h0]);have:=(dW d).mp (MG v hv1.2);omega);have ads:gJ X (λu=>if d.lv u=d.lv t then 0 else e' u)∈ZA (X '' jv d (d.lv t) 0):=(by refine vI X _ _ (λv hv=>?_);have hv1:d.lv v≠d.lv t∧e' v≠0:=(by by_cases hc:d.lv v=d.lv t;(· exfalso;apply hv;show (if d.lv v=d.lv t then 0 else e' v)=0;rw[if_pos hc]);· exfalso;show (if d.lv v=d.lv t then 0 else e' v)=0;rw[if_neg hc,h0]);have:=(dW d).mp (MG v hv1.2);exact (dW d).mpr (by omega));have hh:(X t^k')⁻¹*gJ X (λu=>if d.lv u=d.lv t then 0 else e' u)*X t^k'∈ZA (X '' jv d (d.lv t) 0):=(by have:=(EZ d X jV f6 (d.lv t) 0).conj_mem _ ads (X t^k')⁻¹;rwa[inv_inv]at this);obtain ⟨eH,hHS,hHb,hH⟩:=h0 _ hh;have h1:∀ u v,(λu=>if d.lv u=d.lv t then e' u else 0) u≠0→delta t k' v≠0→u<v:=(by intro u v hu hv;have hvt:v=t:=(by by_contra hc;apply hv;show (if v=t then k' else 0)=0;rw[if_neg hc]);have hu1:d.lv u=d.lv t∧e' u≠0:=(by by_cases hc:d.lv u=d.lv t;(· refine ⟨hc,λh0=>hu ?_⟩;show (if d.lv u=d.lv t then e' u else 0)=0;rw[if_pos hc,h0]);· refine ⟨hc,λh0=>hu ?_⟩;apply hu;show (if d.lv u=d.lv t then e' u else 0)=0;rw[if_neg hc]);have:=(dW d).mp (MG u hu1.2);rw[hvt,XO];omega);have h2:∀ u v,((λu=>if d.lv u=d.lv t then e' u else 0)+delta t k') u≠0→eH v≠0→u<v:=(by intro u v hu hv;apply f5;have K5:=(dW d).mp (hHS v hv);have oE:d.lv u=d.lv t:=(by by_contra hc;have p7:u≠t:=(λh=>hc (by rw[h]));apply hu;simp only[Vc,delta,if_neg hc,if_neg p7,add_zero]);omega);refine ⟨(λu=>if d.lv u=d.lv t then e' u else 0)+delta t k'+eH,?_,?_,?_⟩;(· intro u hu;rw[dW];by_cases h3:eH u=0;(· by_cases p7:u=t;(· right;rw[p7];exact ⟨rfl,by omega⟩);· right;by_cases hc:d.lv u=d.lv t;(· rw[if_pos hc]at hL;have:=(dW d).mp (MG u hL);omega);· rw[if_neg hc]at hL;exact absurd rfl hL);· by_cases p7:u=t;omega);(· intro u;show (if d.lv u=d.lv t then e' u else 0)+delta t k' u+eH u<p^e9 p d X u;by_cases hc:d.lv u=d.lv t;(· have hH0:eH u=0:=(by by_contra d6;have:=(dW d).mp (hHS u d6);omega);by_cases p7:u=t;(· have he0:e' u=0:=(by by_contra d6;have:=(dW d).mp (MG u d6);rw[p7]at this;omega);rw[if_pos hc,he0,hH0,p7];simpa[delta] using lK);· rw[if_pos hc,hH0];simpa[delta,p7] using ad0 u);· have hH0:eH u=0:=(by by_contra d6;have:=(dW d).mp (hHS u d6);omega);rw[if_neg hc];simpa[delta,p7] using hHb u);· intro u;group
lemma KB [Finite G] (hp:p.Prime) (hG:ZB G=p^m) (hd:d.qA) (jV:∀ t,X t∈lcs G (d.lv t)) (f6:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})):∀ w j,Bz p d X w j:=by
  obtain ⟨M,hM⟩:∃ M,∀ u:Fin d.n,d.lv u<M:=⟨ZU.sup d.lv+1,λu=>Ws (OV (Zb u))⟩
  have key:∀ k w,M≤w+k→∀ j,Bz p d X w j:=by
   intro k;induction k with
   | zero=>
     intro w hw j
     exact aaz d X hp.pos j (λu=>lt_of_lt_of_le (hM u) (by omega))
   | succ k ih=>
     intro w hw
     have h0:Bz p d X w 0:=abB d X (ih (w+1) (by omega) d.n)
     intro j
     induction j with
     | zero=>exact h0
     | succ j ihj=>exact aaV d X hp hG hd jV f6 ihj h0
  exact λw j=>key M w (by omega) j
lemma JY [Finite G] (hp:p.Prime) (hG:ZB G=p^m) (dV:ZA (ZF X)=⊤) (jV:∀ t,X t∈lcs G (d.lv t)) (f6:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})):ZB G=p^(∑ t,e9 p d X t):=by have o5:∏ t∈(ZU:Finset (Fin d.n)),(λt=>p^e9 p d X t) t=p^(∑ t,e9 p d X t):=XB _ _ _;have r6:∀ t u,d.prec t u→X t *X u*(X t)⁻¹∈ZA (X '' {u | d.prec t u}):=(by intro t u htu;have he:X t *X u*(X t)⁻¹=⁅X t,X u⁆*X u:=(by simp only[commutatorElement_def];group);rw[he];refine mul_mem ?_ (ZD ⟨u,htu,rfl⟩);have h1:= f6 (d.lv u+1) (by omega) (bF (X t) (jV u));refine ZS ?_ h1;rintro _ ⟨u',oE,rfl⟩;refine ⟨u',?_,rfl⟩;have adS:d.lv u+1≤d.lv u':= oE;have adR:d.lv t<d.lv u∨(d.lv t=d.lv u∧u.val<t.val):=htu;exact Y7 (by omega));have cO:=xT X (λt=>p^e9 p d X t) (λt=>XD hp.pos _) d.prec d.EI d.AS d.Gm (λt=>oM d X hG t) r6 ZU (λ_ _ _ _=>Zb _);have Eo:=Jj X (λt=>p^e9 p d X t) d.prec d.AS d.Gm (λt k Bv hk=>aad d X hp hG t k Bv hk) ZU (λ_ _ _ _=>Zb _);rw[W8,RD,dV,Yn]at cO Eo;rw[← o5];exact le_antisymm cO Eo
lemma Lm [Finite G] (hp:p.Prime) (hG:ZB G=p^m) (hd:d.qA)
    (dV:ZA (ZF X)=⊤)
    (lO:∀ t,1≤d.lv t→X t=⁅X (d.df t).1,X (d.df t).2⁆)
    (f6:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})):
    ∃ (b:Fin d.n→Fin d.n→ℕ) (c:Fin d.n→Fin d.n→Fin d.n→ℕ),
      ({ d with a:=e9 p d X,b:=b,c:= c }:aO).Valid∧
      ({ d with a:=e9 p d X,b:=b,c:= c }:aO).Bounded p∧
      iz p ({ d with a:=e9 p d X,b:=b,c:= c }:aO) X:=by
  have jV:= oA d hd X lO
  have hnf:=KB d X hp hG hd jV f6
  have hb:∀ t,∃ e:Fin d.n→ℕ,(∀ u,e u≠0→d.prec t u)∧(∀ u,e u<p^e9 p d X u)∧X t^(p^e9 p d X t)=gJ X e:=λt=>hnf (d.lv t) t.val _ (oM d X hG t)
  have hc:∀ t k,∃ e:Fin d.n→ℕ,(∀ u,e u≠0→d.lv t<d.lv u)∧(∀ u,e u<p^e9 p d X u)∧⁅X t,X k⁆=gJ X e:=by intro t k;have cI:⁅X t,X k⁆∈ZA (X '' jv d (d.lv t) 0):=(by have h1:= f6 (d.lv t+1) (by omega) (a8 (jV t) (X k));refine ZS ?_ h1;rintro _ ⟨u,hu,rfl⟩;exact ⟨u,Y7 hu,rfl⟩);obtain ⟨e,he1,he2,he3⟩:=hnf _ _ _ cI;refine ⟨e,λu hu=>?_,he2,he3⟩;have:=(dW d).mp (he1 u hu);omega
  choose b hb using hb
  choose c hc using hc
  refine ⟨b,c,?_,⟨λt u=> (hb t).2.1 u,λt k u=> (hc t k).2.1 u⟩,?_⟩
  · exact ⟨⟨hd.mono,hd.y9,hd.core,hd.xB,hd.kS,hd.o3⟩,λt u h=> (hb t).1 u h,λt k u h=> (hc t k).1 u h⟩
  · exact ⟨JY d X hp hG dV jV f6,dV,lO,λt=> (hb t).2.2,λt k _ _ _=> (hc t k).2.2,λt k _ _=> (hc t k).2.2,λt k _ _=> (hc t k).2.2⟩
end Layers
section Frattini
variable {G:Type u} [Group G]
def acO (A B:Subgroup G) [B.Normal] (p:ℕ)
    (hc:∀ x∈A,∀ y∈A,ZG B x*ZG B y=
      ZG B y *ZG B x):Subgroup (G⧸B) where
  carrier :={z | ∃ a∈A,z=ZG B a^p}
  mul_mem':=by rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩;show ∃ c∈A,ZG B a^p*ZG B b^p=ZG B c^p;refine ⟨a*b,A.mul_mem ha hb,?_⟩;rw[YP,Commute.mul_pow (hc a ha b hb) p]
  one_mem':=by show ∃ c∈A,(1:G⧸B)=ZG B c^p;exact ⟨1,A.one_mem,by rw[X9,one_pow]⟩
  inv_mem':=by rintro _ ⟨a,ha,rfl⟩;show ∃ c∈A,(ZG B a^p)⁻¹=ZG B c^p;exact ⟨a⁻¹,A.inv_mem ha,by rw[Wq,inv_pow]⟩
lemma CH [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) (A B:Subgroup G) [B.Normal] (hAB:∀ x∈A,∀ y∈A,⁅x,y⁆∈B) (h:A≤B⊔ZA (ZF (λg:A=> (g:G)^p))):A≤B:=by
  classical
  have:Fact p.Prime:=⟨hp⟩;have:Finite (G⧸B):=Zy _ (YI B);have j7:∀ g:G,ZG B g=1↔g∈B:=λg=>(by rw[← Zm,YV]);have hc:∀ x∈A,∀ y∈A,ZG B x*ZG B y=ZG B y *ZG B x:=(by intro x hx y hy;have h1:ZG B ⁅x,y⁆=1:=(j7 _).mpr (hAB x hx y hy);rw[YW]at h1;exact commutatorElement_eq_one_iff_mul_comm.mp h1);have cO:A≤(acO A B p hc).comap (ZG B):=(by refine h.trans (sup_le ?_ ?_);(· intro b hb;show ∃ a'∈A,ZG B b=ZG B a' ^p;exact ⟨1,A.one_mem,by rw[X9,one_pow,(j7 b).mpr hb]⟩);· intro b hb;rintro _ ⟨g,rfl⟩;show ∃ a'∈A,ZG B ((g:G)^p)=ZG B a' ^p;exact ⟨g,g.2,by rw[map_pow]⟩);have hAQ:∀ a∈A,∃ a'∈A,ZG B a=ZG B a' ^p:=(λa ha=>cO ha);have j4:Zn (λz:A.map (ZG B)=> (⟨(z:G⧸B)^p,pow_mem z.2 p⟩:A.map (ZG B))):=(by rintro ⟨y,hy⟩;obtain ⟨a,ha,rfl⟩:=Zj.mp hy;obtain ⟨a',uu,he⟩:=hAQ a ha;exact ⟨⟨ZG B a',Vi _ uu⟩,Zu he.symm⟩);have fo:=Finite.injective_iff_surjective.mpr j4;intro a ha;rw[← j7];by_contra d6;obtain ⟨k,hk⟩:=(YK hG).to_quotient B (ZG B a);have qO:∃ k,ZG B a^p^k=1:=⟨k,hk⟩;obtain ⟨k0,nI,nW⟩:∃ k0,ZG B a^p^k0=1∧∀ j<k0,ZG B a^p^j≠1:=⟨Nat.find qO,Nat.find_spec qO,λj hj=>Nat.find_min qO hj⟩;have Bv:k0≠0:=(by rintro rfl;rw[Y6,pow_one]at nI;exact d6 nI);have hz:(ZG B a^p^(k0 - 1))^p=1:=(by rw[← X5, ← Xr,show k0 - 1+1=k0 by omega,nI]);have hzA:ZG B a^p^(k0 - 1)∈A.map (ZG B):=pow_mem (Vi _ ha) _;have heq:(⟨_,hzA⟩:A.map (ZG B))=⟨1,one_mem _⟩:=(by apply fo;apply Zu;show (ZG B a^p^(k0 - 1))^p=(1:G⧸B)^p;rw[hz,one_pow]);exact nW (k0 - 1) (by omega) (congrArg XJ heq)
def dC (p:ℕ) (G:Type u) [Group G]:ℕ→ Subgroup G
  | 0=>cE p G
  | w+1=>lcs G (w+2)⊔ZA (ZF (λg:lcs G (w+1)=> (g:G)^p))
lemma dG (p:ℕ):∀ w,lcs G (w+1)≤dC p G w
  | 0=>by show lcs G 1≤ cE p G;rw[← e8];exact Z5
  | _+1=>WM
lemma oP (p:ℕ) (w:ℕ):dC p G (w+1)≤lcs G (w+1):=by show lcs G (w+2)⊔ZA (ZF (λg:lcs G (w+1)=> (g:G)^p))≤lcs G (w+1);refine sup_le (bC (by omega)) ?_;rw[ZE];rintro _ ⟨g,rfl⟩;exact pow_mem g.2 p
lemma qg (p:ℕ):∀ (w:ℕ) (x:G),x∈lcs G w→x^p∈dC p G w
  | 0,x,_=>gG p x
  | w+1,x,hx =>ZL (ZD ⟨⟨x,hx⟩,rfl⟩)
lemma jT (p:ℕ) (w:ℕ) (T:Set G) (hT:T⊆lcs G w):(ZA T⊔dC p G w).Normal:=by rcases w with (_ | w);(· exact qW ((dG p 0).trans Z5));· exact qW ((dG p 0).trans Z5)
lemma AG [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) (w:ℕ) (T:Set G) (hT:T⊆lcs G (w+1)) (h:lcs G (w+1)≤ZA T⊔dC p G (w+1)):lcs G (w+1)≤ZA T⊔lcs G (w+2):=by have hN:(ZA T⊔lcs G (w+2)).Normal:=d8 (n:=w+1) Z5 (sup_le ((ZE _).mpr hT) (bC (by omega)));refine CH hp hG (lcs G (w+1)) _ ?_ ?_;(· intro x hx y hy;have h1:=dY hx hy;exact ZL (bC (D:=G) (show w+2≤w+1+(w+1)+1 by omega) h1));· rw[sup_assoc];exact h
lemma lA [Finite G] {p:ℕ} (hp:0<p) (M:Subgroup G) (x:ℕ→G) (hN:∀ j,(ZA (x '' ZH j)⊔M).Normal) (Lb:∀ j,x j^p∈M):∀ j,ZB (ZA (x '' ZH j)⊔M:Subgroup G)≤p^j*ZB M:=by
 intro j;induction j with
 | zero=>
   have cO:ZA (x '' ZH 0)⊔M≤M:=by refine sup_le ?_ YD;rw[ZE];rintro _ ⟨i,hi,rfl⟩;exact absurd (Yw.mp hi) (Xg i)
   rw[Y6,Wn]
   exact YG cO
 | succ j ih=>
   have:=hN j
   have cO:ZA (x '' ZH (j+1))⊔M≤(ZA (x '' ZH j)⊔M)⊔YQ (x j):=by refine sup_le ?_ (Z5.trans WM);rw[ZE];rintro _ ⟨i,hi,rfl⟩;have gN:i<j+1:=Yw.mp hi;by_cases hij:i<j;(· exact ZK (ZK (ZD ⟨i,Yw.mpr hij,rfl⟩)));· exact ZK (ZK (ZD ⟨i,Yw.mpr hij,rfl⟩));exact ZL (Xc (x j))
   have h1:=YG cO
   have h2:=q7 (K:=ZA (x '' ZH j)⊔M) hp (ZL (Lb j))
   have h3:p*ZB (ZA (x '' ZH j)⊔M:Subgroup G)≤p*(p^j*ZB M):=Zr YD ih
   have e:p*(p^j*ZB M)=p^(j+1)*ZB M:=by rw[Xr];ring
   rw[← e]
   exact h1.trans (h2.trans h3)
end Frattini
section Greedy
variable {G:Type u} [Group G]
open Classical in
noncomputable def c9 (c:ℕ→G) (K:Subgroup G):ℕ→Finset ℕ
  | 0=> ∅
  | j +1=>if c j∈ZA (c '' (c9 c K j:Set ℕ))⊔K then c9 c K j
      else insert j (c9 c K j)
lemma qH (c:ℕ→G) (K:Subgroup G) (j:ℕ):
    (c9 c K (j+1)= c9 c K j∧c j∈ZA (c '' (c9 c K j:Set ℕ))⊔K)∨
    (c9 c K (j+1)=insert j (c9 c K j)∧
      c j∉ZA (c '' (c9 c K j:Set ℕ))⊔K):=by
 by_cases h:c j∈ZA (c '' (c9 c K j:Set ℕ))⊔K
 · left;refine ⟨?_,h⟩;simp only[c9,if_pos h]
 · right;refine ⟨?_,h⟩;simp only[c9,if_neg h]
lemma pH (c:ℕ→G) (K:Subgroup G):∀ j,∀ i∈c9 c K j,i<j
  | 0,i,hi=>by simp[c9]at hi
  | j+1,i,hi=>by rcases qH c K j with (⟨h, -⟩ | ⟨h, -⟩);(· rw[h]at hi;exact OF (pH c K j i hi));· rw[h,PZ]at hi;rcases hi with (rfl | hi);(· exact XZ _);· exact XZ _
lemma qQ (c:ℕ→G) (K:Subgroup G):
    ∀ d j i,i<j→(i∈c9 c K (j+d)↔i∈c9 c K j)
  | 0,_,_,_=>U8
  | d+1,j,i,hij=>by rw[← qQ c K d j i hij,show j+(d+1)=j+d+1 by omega];rcases qH c K (j+d) with (⟨h, -⟩ | ⟨h, -⟩);(· rw[h]);· rw[h,PZ];constructor;(· rintro (h' | h');(· exact absurd h' (by omega));· exact h');· exact h'
lemma K4 (c:ℕ→G) (K:Subgroup G):
    ∀ j,∀ i<j,c i∈ZA (c '' (c9 c K j:Set ℕ))⊔K
  | 0,i,hi=>absurd hi (Xg i)
  | j+1,i,hi=>by have o6:ZA (c '' (c9 c K j:Set ℕ))⊔K≤ZA (c '' (c9 c K (j+1):Set ℕ))⊔K:=(by refine sup_le_sup_right (ZS (Uw ?_)) K;intro x hx;rcases qH c K j with (⟨h, -⟩ | ⟨h, -⟩);(· rw[h];exact hx);· rw[h];exact Uk _ hx);by_cases hij:i<j;(· exact o6 (K4 c K j i hij));· exact o6 (K4 c K j i hij);subst Q9;rcases qH c K i with (⟨-,h'⟩ | ⟨h, -⟩);(· exact o6 h');· exact o6 h';rw[h,Ve];exact RA _ _
lemma QV (c:ℕ→G) (K:Subgroup G) {j i:ℕ} (hi:i∈c9 c K j):c i∉ZA (c '' (c9 c K i:Set ℕ))⊔K:=by have hij:=pH c K j i hi;obtain ⟨d,rfl⟩:∃ d,j=i+1+d:=⟨j - (i+1),by omega⟩;have h1:i∈c9 c K (i+1):=(qQ c K d (i+1) i (XZ i)).mp hi;rcases qH c K i with (⟨h, -⟩ | ⟨-,h'⟩);(· rw[h]at h1;exact absurd (pH c K i i h1) (UO i));· exact h'
noncomputable def d9 (S:Finset ℕ) (i:ℕ):ℕ:=
  if h:i<S.card then S.orderEmbOfFin rfl ⟨i,h⟩ else 0
lemma w7 (S:Finset ℕ) {i:ℕ} (h:i<S.card):d9 S i∈S:=by unfold d9;rw[dif_pos h];exact Finset.orderEmbOfFin_mem S rfl _
lemma A8 (S:Finset ℕ) {i j:ℕ} (hij:i<j) (hj:j<S.card):d9 S i<d9 S j:=by unfold d9;rw[dif_pos (Uj hij hj),dif_pos hj];exact (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)
lemma abz (S:Finset ℕ) {i j:ℕ} (hij:i≤j) (hj:j<S.card):d9 S i≤d9 S j:=by rcases XU i j with (h | h);(· exact (A8 S h hj).le);· exact (A8 S h hj).le;subst Q9;exact YD
lemma aaw (S:Finset ℕ) {i j:ℕ} (hi:i<S.card) (hj:j<S.card) (h:d9 S i=d9 S j):i=j:=by rcases Vq i j with (h' | h' | h');(· exact (A8 S h hj).le);(· exact h');· exact h'
lemma QD (S:Finset ℕ) {x:ℕ} (hx:x∈S):∃ i<S.card,d9 S i=x:=by have hr :x∈ZF (S.orderEmbOfFin rfl):=(by rw[VL];exact hx);obtain ⟨⟨i,hi⟩,rfl⟩:=hr;refine ⟨i,hi,?_⟩;unfold d9;rw[dif_pos hi]
structure lC (G:Type u) where
  r :ℕ
  x:ℕ→G
  lN:ℕ→ℕ
  gC:ℕ→ℕ
noncomputable def jM (c:ℕ→G) (K:Subgroup G) (N:ℕ) (pa co:ℕ→ℕ):lC G where
  r :=(c9 c K N).card
  x:=λi=>if i< (c9 c K N).card then c (d9 (c9 c K N) i) else 1
  lN:=λi=>pa (d9 (c9 c K N) i)
  gC:=λi=>co (d9 (c9 c K N) i)
variable (c:ℕ→G) (K:Subgroup G) (N:ℕ) (pa co:ℕ→ℕ)
lemma Dw {i:ℕ} (hi:i< (c9 c K N).card):(jM c K N pa co).x i= c (d9 (c9 c K N) i):=if_pos hi
lemma MS (i:ℕ):(jM c K N pa co).x i= c (d9 (c9 c K N) i)∨(jM c K N pa co).x i=1:=by by_cases hi:i< (c9 c K N).card;(· exact Y7 (if_pos hi));· exact XQ (if_neg hi)
lemma Dr {i i':ℕ} (hi:i< (c9 c K N).card) (gN:i'< i):d9 (c9 c K N) i'∈c9 c K (d9 (c9 c K N) i):=by have h1:=A8 (c9 c K N) gN hi;have h2:=pH c K N _ (w7 _ hi);have h3:=w7 (c9 c K N) (Uj gN hi);have h4:=qQ c K (N - d9 (c9 c K N) i) (d9 (c9 c K N) i) _ h1;rw[show d9 (c9 c K N) i+(N - d9 (c9 c K N) i)=N by omega]at h4;exact h4.mp h3
lemma vk {i:ℕ} (hi:i< (jM c K N pa co).r):(jM c K N pa co).x i∉ZA ((jM c K N pa co).x '' ZH i)⊔K:=by intro cI;have gN:i< (c9 c K N).card:=hi;rw[Dw c K N pa co gN]at cI;apply QV c K (w7 (c9 c K N) gN);refine (sup_le_sup_right (ZS ?_) K) cI;rintro _ ⟨i',ML,rfl⟩;have QX:i'< i:=ML;refine ⟨d9 (c9 c K N) i',Dr c K N gN QX,?_⟩;exact (Dw c K N pa co (Uj QX gN)).symm
lemma C5 {J:ℕ} (hJ:J≤N) {j:ℕ} (hj:j<J):
    c j∈ZA ((jM c K N pa co).x ''
      {i | i< (c9 c K N).card∧d9 (c9 c K N) i<J})⊔K:=by
  refine (sup_le_sup_right (ZS ?_) K) (K4 c K J j hj)
  rintro _ ⟨y,hy,rfl⟩
  have hyJ:y<J:=pH c K J y hy
  have hyS:y∈c9 c K N:=by have h1:=qQ c K (N - J) J y hyJ;rw[show J+(N - J)=N by omega]at h1;exact h1.mpr hy
  obtain ⟨i,hi,rfl⟩:=QD _ hyS
  exact ⟨i,⟨hi,hyJ⟩,Dw c K N pa co hi⟩
lemma L6 {j:ℕ} (hj:j<N):c j∈ZA ((jM c K N pa co).x '' ZH (jM c K N pa co).r)⊔K:=by refine (sup_le_sup_right (ZS ?_) K) (C5 c K N pa co YD hj);rintro _ ⟨i,⟨hi, -⟩,rfl⟩;exact ⟨i,hi,rfl⟩
end Greedy
section TheoremL
variable {G:Type u} [Group G]
def wM (s:ℕ) (u:ℕ→G):ℕ→ Set G
  | 0=> ∅
  | 1=> (λab:ℕ×ℕ=> ⁅u ab.1,u ab.2⁆) '' {ab | ab.1<ab.2∧ab.2<s}
  | w+2=> {x | ∃ y∈ZA (wM s u (w+1)),∃ b<s,x =⁅y,u b⁆}
lemma Gv (s:ℕ) (u:ℕ→G):∀ w,wM s u (w+1)⊆(lcs G (w+1):Set G)
  | 0=>by rintro _ ⟨ab, -,rfl⟩;exact b7 _ _
  | w+1=>by rintro _ ⟨y,hy,b, -,rfl⟩;have H_:y∈lcs G (w+1):=(ZE _).mpr (Gv s u w) hy;exact a8 H_ _
lemma abb (s:ℕ) (u:ℕ→G) (H1:Set G) (zL:ZA H1⊔lcs G 1=⊤) (dD:lcs G 1≤ZA (wM s u 1)⊔lcs G 2):∀ w,1≤w→lcs G w≤ZA (wM s u w)⊔lcs G (w+1):=by refine KZ s u H1 {ab | ab.1<ab.2∧ab.2<s} (wM s u) (λab hab=>hab) rfl ?_ zL ?_ ?_ ?_;(· intro w hw x hx;obtain ⟨w',rfl⟩:∃ w',w=w'+1:=⟨w - 1,by omega⟩;exact hx);(· intro x _ y _;exact dD (b7 x y));(· intro ab hab k hk;have lK:k<s:=VT hk hab.2;refine ZK (ZD ?_);show ⁅⁅u ab.1,u ab.2⁆,u k⁆∈wM s u (0+2);exact ⟨⁅u ab.1,u ab.2⁆,ZD ⟨ab,hab,rfl⟩,k,lK,rfl⟩);· intro w hw x hx k hk;obtain ⟨w',rfl⟩:∃ w',w=w'+1:=⟨w - 1,by omega⟩;refine ZK (ZD ?_);show ⁅x,u k⁆∈wM s u (w'+2);exact ⟨x,ZD hx,k,hk,rfl⟩
end TheoremL
section Layers2
variable {G:Type u} [Group G]
def fO (s w j:ℕ):ℕ:=if w=0 then j % s else j/s
def fq (s w j:ℕ):ℕ:=if w=0 then j/s else j % s
def dN (s:ℕ) (u:ℕ→G) (w:ℕ) (L:lC G) (j:ℕ):G:=
  if (w=0∧¬ fO s w j<fq s w j)∨(w=1∧L.gC (fO s w j)<fq s w j) then 1
  else ⁅L.x (fO s w j),u (fq s w j)⁆
def cN (s w:ℕ) (L:lC G):ℕ:=if w=0 then s*s else L.r*s
lemma s8 {s j:ℕ}:fO s 0 j=j % s:=if_pos rfl
lemma sP {s j:ℕ}:fq s 0 j=j/s:=if_pos rfl
lemma DN {s:ℕ} {L:lC G}:cN s 0 L=s*s:=if_pos rfl
lemma KJ {s w j:ℕ} (hw:w≠0):fO s w j=j/s:=if_neg hw
lemma Kd {s w j:ℕ} (hw:w≠0):fq s w j=j % s:=if_neg hw
lemma abM {s w:ℕ} {L:lC G} (hw:w≠0):cN s w L=L.r*s:=if_neg hw
lemma aaC (s:ℕ) (u:ℕ→G) (w:ℕ) (L:lC G) (j:ℕ) (h:¬ (w=0∧L.gC (j/s)<j % s)):dN s u (w+1) L j=⁅L.x (j/s),u (j % s)⁆:=by unfold dN;have hn:¬ ((w+1=0∧¬ fO s (w+1) j<fq s (w+1) j)∨(w+1=1∧L.gC (fO s (w+1) j)<fq s (w+1) j)):=(by rintro (h' | h');(· exact absurd h'.1 (by omega));· exact absurd h'.1 (by omega);obtain ⟨p8,jK⟩:=h';exact h ⟨by omega,jK⟩);rw[if_neg hn,KJ (show w+1≠0 by omega),Kd (show w+1≠0 by omega)]
lemma JH (s:ℕ) (u:ℕ→G) (L:lC G) {j:ℕ} (h:j % s<j/s):dN s u 0 L j=⁅L.x (j % s),u (j/s)⁆:=by unfold dN;have hn:¬ (((0:ℕ)=0∧¬ fO s 0 j<fq s 0 j)∨((0:ℕ)=1∧L.gC (fO s 0 j)<fq s 0 j)):=(by rintro (h' | h');(· exact h'.2 (by rw[s8,sP]; exact h));· exact h'.2 (by rw[s8,sP]; exact h));rw[if_neg hn,s8,sP]
lemma Ou {s A a b:ℕ} (ha:a<A) (hb:b<s):a*s+b<A*s:=lt_of_lt_of_le (VN hb _) (by rw[← Nat.succ_mul]; exact Za _ ha)
lemma AY {s a b:ℕ} (hb:b<s):(a*s+b)/s=a:=by rw[add_comm,Nat.add_mul_div_right _ _ (by omega:0<s),Nat.div_eq_of_lt hb,zero_add]
lemma AO {s a b:ℕ} (hb:b<s):(a*s+b) % s=b:=by rw[add_comm,Nat.add_mul_mod_self_right,Xw hb]
lemma Lx (s:ℕ) (u:ℕ→G) (hs:0<s) (w:ℕ) (L:lC G)
    (hr :w=0→s≤L.r) (K:Subgroup G) {i:ℕ}
    (hi:i< (jM (dN s u w L) K (cN s w L) (fO s w) (fq s w)).r):
    (jM (dN s u w L) K (cN s w L) (fO s w) (fq s w)).lN i<L.r∧
    (jM (dN s u w L) K (cN s w L) (fO s w) (fq s w)).gC i<s∧
    (w=0→(jM (dN s u w L) K (cN s w L) (fO s w) (fq s w)).lN i< (jM (dN s u w L) K (cN s w L) (fO s w) (fq s w)).gC i)∧
    (jM (dN s u w L) K (cN s w L) (fO s w) (fq s w)).x i=
      ⁅L.x ((jM (dN s u w L) K (cN s w L) (fO s w) (fq s w)).lN i),
        u ((jM (dN s u w L) K (cN s w L) (fO s w) (fq s w)).gC i)⁆:=by
 have gP:=vk (dN s u w L) K (cN s w L) (fO s w) (fq s w) hi
 have gN:i< (c9 (dN s u w L) K (cN s w L)).card:=hi
 have hj:=pH (dN s u w L) K (cN s w L) _ (w7 _ gN)
 have hx:=Dw (dN s u w L) K (cN s w L) (fO s w) (fq s w) gN
 have d6:dN s u w L (d9 (c9 (dN s u w L) K (cN s w L)) i)≠1:=by intro h1;apply gP;rw[hx,h1];exact one_mem _
 have e1:(jM (dN s u w L) K (cN s w L) (fO s w) (fq s w)).lN i= fO s w (d9 (c9 (dN s u w L) K (cN s w L)) i):=rfl
 have e2:(jM (dN s u w L) K (cN s w L) (fO s w) (fq s w)).gC i= fq s w (d9 (c9 (dN s u w L) K (cN s w L)) i):=rfl
 rw[e1,e2,hx]
 generalize d9 (c9 (dN s u w L) K (cN s w L)) i=j at hj d6⊢
 have acw:¬ ((w=0∧¬ fO s w j<fq s w j)∨(w=1∧L.gC (fO s w j)<fq s w j)):=by intro hc;apply d6;unfold dN;rw[if_pos hc]
 have hcv:¬ (w=0∧¬ fO s w j<fq s w j):=λhc=>acw (Y7 hc)
 have ady:dN s u w L j=⁅L.x (fO s w j),u (fq s w j)⁆:=by unfold dN;rw[if_neg acw]
 refine ⟨?_,?_,?_,ady⟩
 · by_cases hw:w=0;(· subst hw;rw[s8];have h1:j % s<s:=W3 _ hs;have h2:=hr rfl;omega);· rw[abM hw]at hj;rw[KJ hw];exact (W2 hs).mpr hj
 · by_cases hw:w=0;(· subst hw;rw[DN]at hj;rw[sP];exact (W2 hs).mpr hj);· rw[Kd hw];exact W3 _ hs
 · intro hw;by_contra hc;exact hcv ⟨hw,hc⟩
lemma Mw (s:ℕ) (u:ℕ→G) (L:lC G) (K:Subgroup G) {i:ℕ}
    (hi:i< (jM (dN s u 1 L) K (cN s 1 L) (fO s 1) (fq s 1)).r):
    ¬ L.gC ((jM (dN s u 1 L) K (cN s 1 L) (fO s 1) (fq s 1)).lN i)<
      (jM (dN s u 1 L) K (cN s 1 L) (fO s 1) (fq s 1)).gC i:=by
 have gP:=vk (dN s u 1 L) K (cN s 1 L) (fO s 1) (fq s 1) hi
 have gN:i< (c9 (dN s u 1 L) K (cN s 1 L)).card:=hi
 have hx:=Dw (dN s u 1 L) K (cN s 1 L) (fO s 1) (fq s 1) gN
 intro f5
 apply gP
 rw[hx]
 have hc:((1:ℕ)=0∧¬ fO s 1 (d9 (c9 (dN s u 1 L) K (cN s 1 L)) i)<fq s 1 (d9 (c9 (dN s u 1 L) K (cN s 1 L)) i))∨((1:ℕ)=1∧L.gC (fO s 1 (d9 (c9 (dN s u 1 L) K (cN s 1 L)) i))<fq s 1 (d9 (c9 (dN s u 1 L) K (cN s 1 L)) i)):=XQ ⟨rfl,f5⟩
 have h1:dN s u 1 L (d9 (c9 (dN s u 1 L) K (cN s 1 L)) i)=1:=if_pos hc
 rw[h1]
 exact one_mem _
lemma y7 (g y:G) (hg:g∈lcs G 1) (n:ℕ):⁅g^n,y⁆*(⁅g,y⁆^n)⁻¹∈lcs G 3:=by
 induction n with
 | zero=>simp
 | succ n ih=>have hc:⁅g,⁅g^n,y⁆⁆∈lcs G 3:=bC (show 3≤1+(1+1)+1 by omega) (dY hg (a8 (pow_mem hg n) y));have e:⁅g^(n+1),y⁆*(⁅g,y⁆^(n+1))⁻¹=⁅g,⁅g^n,y⁆⁆*(⁅g^n,y⁆*(⁅g,y⁆^n)⁻¹):=(by rw[VG g n,gX,Xr];group);rw[e];exact Yq _ hc ih
lemma Ll (p:ℕ) (z:G) (hz:z∈dC p G 1) (g:G):⁅z,g⁆∈dC p G 2:=by haveI:(dC p G 2).Normal:=d8 (n:=2) (dG p 2) (oP p 1);have cO:dC p G 1≤zn (dC p G 2) g:=(by show lcs G 2⊔ZA (ZF (λy:lcs G 1=> (y:G)^p))≤_;refine sup_le ?_ ?_;(· intro x hx;exact mD.mpr (dG p 2 (bF g hx)));· rw[ZE];rintro _ ⟨y,rfl⟩;apply mD.mpr;apply b8;have h1:=y7 (y:G) g y.2 p;have h2:⁅(y:G),g⁆^p∈dC p G 2:=qg p 2 _ (a8 y.2 g);have e:⁅(y:G)^p,g⁆=⁅(y:G)^p,g⁆*(⁅(y:G),g⁆^p)⁻¹*⁅(y:G),g⁆^p:=(by group);rw[e];exact Yq _ (dG p 2 h1) h2);exact b8 (mD.mp (cO hz))
noncomputable def a7 (p s:ℕ) (u:ℕ→G) (L0:lC G):ℕ→lC G
  | 0=>L0
  | w +1=>jM (dN s u w (a7 p s u L0 w)) (dC p G (w+1)) (cN s w (a7 p s u L0 w))
      (fO s w) (fq s w)
variable (p s:ℕ) (u:ℕ→G) (L0:lC G)
lemma pQ (w:ℕ):a7 p s u L0 (w+1)=jM (dN s u w (a7 p s u L0 w)) (dC p G (w+1)) (cN s w (a7 p s u L0 w)) (fO s w) (fq s w):=rfl
lemma vN:a7 p s u L0 1=jM (dN s u 0 L0) (dC p G 1) (cN s 0 L0) (fO s 0) (fq s 0):=rfl
lemma nY :∀ w i,(a7 p s u L0 w).x i∈lcs G w
  | 0,i=>by rw[lcs_zero];exact ZO _
  | w + 1,i=>by
    rw[pQ]
    rcases MS (dN s u w (a7 p s u L0 w)) (dC p G (w+1))
        (cN s w (a7 p s u L0 w)) (fO s w) (fq s w) i with h | h
    (· rw[h];unfold dN;split_ifs;(· exact one_mem _);· exact a8 (nY w _) _);· rw[h];exact one_mem _
lemma Ie (w:ℕ) {i:ℕ} (hi:i< (a7 p s u L0 (w+1)).r):
    (a7 p s u L0 (w+1)).x i∉
      ZA ((a7 p s u L0 (w+1)).x '' ZH i)⊔dC p G (w+1):=by
 rw[pQ]at hi⊢
 exact vk _ _ _ _ _ hi
lemma l8 (hs:0<s) (j_:s≤L0.r) (w:ℕ) {i:ℕ}
    (hi:i< (a7 p s u L0 (w+1)).r):
    (a7 p s u L0 (w+1)).lN i< (a7 p s u L0 w).r∧(a7 p s u L0 (w+1)).gC i<s∧
    (w=0→(a7 p s u L0 (w+1)).lN i< (a7 p s u L0 (w+1)).gC i)∧
    (a7 p s u L0 (w+1)).x i=⁅(a7 p s u L0 w).x ((a7 p s u L0 (w+1)).lN i),
      u ((a7 p s u L0 (w+1)).gC i)⁆:=by
 rw[pQ]at hi⊢
 exact Lx s u hs w (a7 p s u L0 w) (λhw=>by subst hw; exact j_) _ hi
lemma zB (hs:0<s) (w:ℕ) {a b:ℕ} (ha:a< (a7 p s u L0 (w+1)).r)
    (hb:b<s) (hw:¬ (w=0∧(a7 p s u L0 (w+1)).gC a<b)):
    ⁅(a7 p s u L0 (w+1)).x a,u b⁆∈ZA ((a7 p s u L0 (w+1+1)).x ''
      ZH (a7 p s u L0 (w+1+1)).r)⊔dC p G (w+1+1):=by
 have hj:a*s+b<cN s (w+1) (a7 p s u L0 (w+1)):=by rw[abM (show w+1≠0 by omega)];exact Ou ha hb
 have hv:dN s u (w+1) (a7 p s u L0 (w+1)) (a*s+b)=⁅(a7 p s u L0 (w+1)).x a,u b⁆:=by have Et:¬ (w=0∧(a7 p s u L0 (w+1)).gC ((a*s+b)/s)< (a*s+b) % s):=(by rw[AY hb,AO hb];exact hw);rw[aaC s u w _ _ Et,AY hb,AO hb]
 rw[← hv,pQ p s u L0 (w+1)]
 exact L6 _ _ _ _ _ hj
lemma Oy {i:ℕ} (hi:i< (a7 p s u L0 2).r):(a7 p s u L0 2).gC i≤(a7 p s u L0 1).gC ((a7 p s u L0 2).lN i):=not_lt.mp (Mw s u (a7 p s u L0 1) (dC p G 2) (i:=i) hi)
lemma mC (hs:0<s) (kJ:∀ a<s,L0.x a=u a) {k:ℕ} (hk:k≤ s)
    {a b:ℕ} (hab:a<b) (hb:b<k):
    ⁅u a,u b⁆∈ZA ((a7 p s u L0 1).x ''
      {i | i< (a7 p s u L0 1).r∧(a7 p s u L0 1).gC i<k})⊔dC p G 1:=by
  have Lc:b<s:=lt_of_lt_of_le hb hk
  have O6:a<s:=Uj hab Lc
  have hJ:k*s≤ cN s 0 L0:=by rw[DN];exact Za s hk
  have hj:b*s+a<k*s:= Ou hb O6
  have hv:dN s u 0 L0 (b*s+a)=⁅u a,u b⁆:=by
   rw [JH s u L0 (j:=b*s+a) (by rw[AO O6,AY O6]; exact hab),
     AO O6,
     AY O6,kJ a O6]
  rw[← hv,vN]
  refine (sup_le_sup_right (ZS ?_) _) (C5 (dN s u 0 L0) (dC p G 1) (cN s 0 L0) (fO s 0) (fq s 0) hJ hj)
  rintro _ ⟨i,⟨hi,hik⟩,rfl⟩
  refine ⟨i,⟨hi,?_⟩,rfl⟩
  show fq s 0 (d9 _ i)<k
  rw[sP]
  exact (W2 hs).mpr hik
lemma LO (hs:0<s) (j_:s≤L0.r) (kJ:∀ a<s,L0.x a=u a):
    ∀ b,b<s→∀ a,a< (a7 p s u L0 1).r→⁅(a7 p s u L0 1).x a,u b⁆∈
      ZA ((a7 p s u L0 2).x '' ZH (a7 p s u L0 2).r)⊔dC p G 2:=by
 intro b
 induction b using V9 with
 | _ b ih =>
   intro hb a ha
   have hN:(ZA ((a7 p s u L0 2).x '' ZH (a7 p s u L0 2).r)⊔dC p G 2).Normal:=jT p 2 _ (by rintro _ ⟨i, -,rfl⟩; exact nY p s u L0 2 i)
   by_cases hab:(a7 p s u L0 1).gC a<b
   · have hg:=l8 p s u L0 hs j_ 0 ha;have hk:(a7 p s u L0 1).gC a<s:=hg.2.1;have hfk:(a7 p s u L0 1).lN a< (a7 p s u L0 1).gC a:=hg.2.2.1 rfl;have hxa:(a7 p s u L0 1).x a=⁅L0.x ((a7 p s u L0 1).lN a),u ((a7 p s u L0 1).gC a)⁆:=hg.2.2.2;rw[kJ ((a7 p s u L0 1).lN a) (by omega)]at hxa;rw[hxa]
     have hKn:(ZA ((a7 p s u L0 1).x '' {i | i< (a7 p s u L0 1).r∧
         (a7 p s u L0 1).gC i<b+1})⊔dC p G 1).Normal:=
       jT p 1 _ (by rintro _ ⟨i, -,rfl⟩; exact nY p s u L0 1 i)
     have hKM:∀ c,c<b→∀ z∈ZA ((a7 p s u L0 1).x '' {i |
         i< (a7 p s u L0 1).r∧(a7 p s u L0 1).gC i<b+1})⊔dC p G 1,
         ⁅z,u c⁆∈ZA ((a7 p s u L0 2).x '' ZH (a7 p s u L0 2).r)⊔
           dC p G 2:=by
       intro c hc
       haveI:=hN
       refine kG ?_ ?_
       · rintro _ ⟨i,⟨hi, -⟩,rfl⟩;exact ih c hc (by omega) i hi
       · intro z hz;exact ZL (Ll p z hz (u c))
     haveI:=hN;haveI:=hKn
     exact s4 _ _ _
       (mC p s u L0 hs kJ (show b+1≤ s by omega) hab (XZ b))
       (hKM _ (by omega))
       (b8 (mC p s u L0 hs kJ (show b+1≤ s by omega)
         (show (a7 p s u L0 1).lN a<b by omega) (XZ b)))
       (hKM _ hab)
   · have hg:=l8 p s u L0 hs j_ 0 ha
lemma Nd [Finite G] {m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) (hs:0<s)
    (kJ:∀ a<s,L0.x a=u a)
    (zL:ZA (L0.x '' ZH L0.r)⊔lcs G 1=⊤)
    (dD:lcs G 1≤ZA (wM s u 1)⊔lcs G 2) (j_:s≤L0.r):
    ∀ w,lcs G (w+1)≤ZA ((a7 p s u L0 (w+1)).x ''
      ZH (a7 p s u L0 (w+1)).r)⊔lcs G (w+2):=by
 have hT:=abb s u (L0.x '' ZH L0.r) zL dD
 have jo:∀ w,(a7 p s u L0 (w+1)).x '' ZH (a7 p s u L0 (w+1)).r⊆(lcs G (w+1):Set G):=by rintro w _ ⟨i, -,rfl⟩;exact nY p s u L0 (w+1) i
 intro w
 induction w with
 | zero=>
   apply AG hp hG 0 _ (jo 0)
   refine (hT 1 YD).trans (sup_le ?_ ((dG p 1).trans Z5))
   rw[ZE]
   rintro _ ⟨ab,hab,rfl⟩
   have h1:=mC p s u L0 hs kJ YD hab.1 hab.2
   exact (sup_le_sup_right (ZS (Uw (λi hi=>hi.1))) _) h1
 | succ w ih =>
   apply AG hp hG (w+1) _ (jo (w+1))
   have hN:=jT p (w+1+1) ((a7 p s u L0 (w+1+1)).x '' ZH (a7 p s u L0 (w+1+1)).r) (jo (w+1))
   refine (hT (w+1+1) (by omega)).trans (sup_le ?_ ((dG p (w+1+1)).trans Z5))
   rw[ZE]
   rintro _ ⟨y,hy,b,hb,rfl⟩
   have hy1:=ih ((ZE _).mpr (Gv s u w) hy)
   have cO : ZA ((a7 p s u L0 (w+1)).x '' ZH (a7 p s u L0 (w+1)).r)⊔
       lcs G (w+2)≤zn (ZA ((a7 p s u L0 (w+1+1)).x ''
         ZH (a7 p s u L0 (w+1+1)).r)⊔dC p G (w+1+1)) (u b):=by
    refine sup_le ?_ ?_
    · rw[ZE];rintro _ ⟨a,ha,rfl⟩
      have qJ:⁅(a7 p s u L0 (w+1)).x a,u b⁆∈ZA
          ((a7 p s u L0 (w+1+1)).x '' ZH (a7 p s u L0 (w+1+1)).r)⊔
            dC p G (w+1+1):=by
       rcases Yj w with hw | hw
       · subst hw;exact LO p s u L0 hs j_ kJ b hb a ha
       · subst hw
      exact mD.mpr (b8 qJ)
    · intro g hg;exact mD.mpr (ZL ((dG p (w+1+1)) (bF (u b) hg)))
   exact b8 (mD.mp (cO hy1))
end Layers2
section Layer0
noncomputable def GG (G:Type u) [Group G] [Finite G] (j:ℕ):G:=
  if h:j<ZB G then (Xz G).symm ⟨j,h⟩ else 1
variable {G:Type u} [Group G] [Finite G]
lemma N8 (g:G):∃ j<ZB G,GG G j=g:=by refine ⟨(Xz G g).val,(Xz G g).isLt,?_⟩;unfold GG;rw[dif_pos (Xz G g).isLt];simp
noncomputable abbrev vq (p s:ℕ) (u:ℕ→G):lC G:=jM (GG G) (ZA (u '' ZH s)⊔cE p G) (ZB G) id id
noncomputable def f9 (p s:ℕ) (u:ℕ→G):lC G where
  r :=s+(vq p s u).r
  x:=λi=>if i<s then u i else (vq p s u).x (i - s)
  lN:=id
  gC:=id
variable (p s:ℕ) (u:ℕ→G)
lemma nS {i:ℕ} (h:i<s):(f9 p s u).x i=u i:=if_pos h
lemma Cm {i:ℕ} (h:¬ i<s):(f9 p s u).x i=(vq p s u).x (i - s):=if_neg h
lemma QF (hu:∀ k<s,u k∉ZA (u '' ZH k)⊔cE p G) {i:ℕ} (hi:i< (f9 p s u).r):(f9 p s u).x i∉ZA ((f9 p s u).x '' ZH i)⊔cE p G:=by by_cases K6:i<s;(· rw[nS p s u K6];intro cI;apply hu i K6;refine (sup_le_sup_right (ZS ?_) _) cI;rintro _ ⟨i',gN,rfl⟩;have ML:i'< i:=gN;exact ⟨i',gN,(nS p s u (Uj ML K6)).symm⟩);· rw[Cm p s u K6];intro cI;have gN:i - s< (vq p s u).r :=(by have h1:i<s+(vq p s u).r :=hi;omega);apply vk _ _ _ _ _ gN;refine (sup_le ?_ ?_:_≤ZA ((vq p s u).x '' ZH (i - s))⊔(ZA (u '' ZH s)⊔cE p G)) cI;(· rw[ZE];rintro _ ⟨i',ML,rfl⟩;have QX:i'< i:=ML;by_cases h':i'<s;(· rw[nS p s u h'];exact ZL (ZK (ZD ⟨i',h',rfl⟩)));· rw[Cm p s u h'];exact ZK (ZD ⟨i' - s,show i' - s< i - s by omega,rfl⟩));· rw[ZE]
lemma aaE (g:G):g∈ZA ((f9 p s u).x '' ZH (f9 p s u).r)⊔cE p G:=by obtain ⟨j,hj,rfl⟩:=N8 g;have h1:=C5 (GG G) (ZA (u '' ZH s)⊔cE p G) (ZB G) id id YD hj;refine (sup_le ?_ ?_:_≤ZA ((f9 p s u).x '' ZH (f9 p s u).r)⊔cE p G) h1;(· rw[ZE];rintro _ ⟨i,⟨hi, -⟩,rfl⟩;have gN:i< (vq p s u).r :=hi;refine ZK (ZD ⟨s+i,?_,?_⟩);(· show s+i<s+(vq p s u).r;omega);· rw[Cm p s u (by omega),show s+i - s=i by omega]);· rw[ZE];refine (ZS ?_).trans WM;rintro _ ⟨k,hk,rfl⟩;have lK:k<s:=hk;exact ⟨k,show k<s+(vq p s u).r by omega,nS p s u lK⟩
end Layer0
section Flat
variable {G:Type u} [Group G]
def aD (ℓ:ℕ→ℕ):ℕ→ℕ
  | 0=> 0
  | w+1=>aD ℓ w+ℓ w
lemma dM (ℓ:ℕ→ℕ) (w:ℕ):aD ℓ (w+1)=aD ℓ w+ℓ w:=rfl
lemma g5 (ℓ:ℕ→ℕ) {a b:ℕ} (h:a≤b):aD ℓ a≤aD ℓ b:=by
 induction b with
 | zero=>obtain rfl:a=0:=(by omega);exact YD
 | succ b ih=>rcases XU a (b+1) with (h' | h');(· rw[dM];exact WS (ih (by omega)) (W5 _ _));· rw[dM];exact YD
def eJ (ℓ:ℕ→ℕ) (L t:ℕ):ℕ:=SO (λw=>aD ℓ w≤t) L
lemma Dh {ℓ:ℕ→ℕ} {L t w:ℕ} (hw:w≤L) (h1:aD ℓ w≤t) (h2:t<aD ℓ (w+1)):eJ ℓ L t=w:=by unfold eJ;have cO:=Nat.le_findGreatest (P:=λw=>aD ℓ w≤t) hw h1;have nI:aD ℓ (SO (λw=>aD ℓ w≤t) L)≤t:=PI (P:=λw=>aD ℓ w≤t) hw h1;by_contra d6;have hgt:w+1≤SO (λw=>aD ℓ w≤t) L:=(by omega);have:=g5 ℓ hgt;omega
lemma Az {ℓ:ℕ→ℕ} {L t:ℕ} (ht:t<aD ℓ (L+1)):aD ℓ (eJ ℓ L t)≤t∧t<aD ℓ (eJ ℓ L t+1)∧eJ ℓ L t≤L:=by have h1:aD ℓ (eJ ℓ L t)≤t:=PI (P:=λw=>aD ℓ w≤t) (Zv L) (Zv t);have h3:eJ ℓ L t≤L:=Nat.findGreatest_le L;refine ⟨h1,?_,h3⟩;by_cases hL:eJ ℓ L t=L;(· rw[hL];exact ht);· rw[hL];exact not_le.mp h4
lemma aa6 {ℓ:ℕ→ℕ} {L t t':ℕ} (iQ:t'<aD ℓ (L+1)) (h:t≤t'):eJ ℓ L t≤eJ ℓ L t':=by have ht:t<aD ℓ (L+1):=VT h iQ;obtain ⟨h1, -, -⟩:=Az ht;obtain ⟨-,jK, -⟩:=Az iQ;by_contra hc;have:=g5 ℓ (show eJ ℓ L t'+1≤eJ ℓ L t by omega);omega
def Kw (n k:ℕ) (dflt:Fin n):Fin n:=if h:k<n then ⟨k,h⟩ else dflt
lemma M5 {n k:ℕ} (dflt:Fin n) (h:k<n):(Kw n k dflt).val=k:=by unfold Kw;rw[dif_pos h]
def bR (L:ℕ) (r :ℕ→ℕ) (w:ℕ):ℕ:=if w≤L then r w else 0
lemma k9 {L:ℕ} {r :ℕ→ℕ} {w:ℕ} (h:w≤L):bR L r w=r w:=if_pos h
lemma QQ {L:ℕ} {r :ℕ→ℕ} {w:ℕ} (h:¬ w≤L):bR L r w=0:=if_neg h
lemma pC (L:ℕ) (r :ℕ→ℕ):aD (bR L r) 1=r 0:=by show aD (bR L r) 0+bR L r 0=r 0;rw[k9 (Zv L)];show 0+r 0=r 0;omega
lemma pJ {L:ℕ} {r :ℕ→ℕ} {w i:ℕ} (hw:w≤L) (hi:i< r w):aD (bR L r) w+i<aD (bR L r) (L+1):=by have h1:aD (bR L r) (w+1)=aD (bR L r) w+r w:=(by rw[dM,k9 hw]);have h2:=g5 (bR L r) (show w+1≤L+1 by omega);omega
lemma vH {L:ℕ} {r :ℕ→ℕ} {w i:ℕ} (hw:w≤L) (hi:i< r w):eJ (bR L r) L (aD (bR L r) w+i)=w:=by apply Dh hw (W5 _ _);rw[dM,k9 hw];omega
lemma DY {L:ℕ} {r :ℕ→ℕ} {t:ℕ} (ht:t<aD (bR L r) (L+1)):
    eJ (bR L r) L t≤L∧aD (bR L r) (eJ (bR L r) L t)≤t∧
      t - aD (bR L r) (eJ (bR L r) L t)< r (eJ (bR L r) L t):=by
 obtain ⟨h1,h2,h3⟩:=Az ht
 refine ⟨h3,h1,?_⟩
 rw[dM,k9 h3]at h2
 omega
def kH (L:ℕ) (r :ℕ→ℕ) (pa co:ℕ→ℕ→ℕ) (t:Fin (aD (bR L r) (L+1))):
    Fin (aD (bR L r) (L+1))×Fin (aD (bR L r) (L+1)):=
  match eJ (bR L r) L t.val with
  | 0=> (t,t)
  | w +1=> (Kw _ (aD (bR L r) w+pa (w+1) (t.val - aD (bR L r) (w+1))) t,
      Kw _ (co (w+1) (t.val - aD (bR L r) (w+1))) t)
lemma Nj (L:ℕ) (r :ℕ→ℕ) (pa co:ℕ→ℕ→ℕ) (t:Fin (aD (bR L r) (L+1)))
    {w:ℕ} (h:eJ (bR L r) L t.val=w+1):
    kH L r pa co t=(Kw _ (aD (bR L r) w+pa (w+1) (t.val - aD (bR L r) (w+1))) t,
      Kw _ (co (w+1) (t.val - aD (bR L r) (w+1))) t):=by
 unfold kH
 rw[h]
def fX (L:ℕ) (r :ℕ→ℕ) (xs:ℕ→ℕ→G) (t:Fin (aD (bR L r) (L+1))):G:=xs (eJ (bR L r) L t.val) (t.val - aD (bR L r) (eJ (bR L r) L t.val))
lemma Aw (L:ℕ) (r :ℕ→ℕ) (xs:ℕ→ℕ→G) (t:Fin (aD (bR L r) (L+1))) {w:ℕ} (h:eJ (bR L r) L t.val=w):fX L r xs t=xs w (t.val - aD (bR L r) w):=by unfold fX;rw[h]
lemma Cr {L:ℕ} {r :ℕ→ℕ} (xs:ℕ→ℕ→G) {w i:ℕ} (hw:w≤L) (hi:i< r w):fX L r xs ⟨aD (bR L r) w+i,pJ hw hi⟩=xs w i:=by rw[Aw L r xs ⟨aD (bR L r) w+i,pJ hw hi⟩ (vH hw hi)];show xs w (aD (bR L r) w+i - aD (bR L r) w)=xs w i;rw[Yb]
def cZ (s L:ℕ) (r :ℕ→ℕ) (pa co:ℕ→ℕ→ℕ):aO where
  n:=aD (bR L r) (L+1)
  s:=s
  lv:=λt=>eJ (bR L r) L t.val
  df:=kH L r pa co
  a:=λ_=> 0
  b:=λ_ _=> 0
  c:=λ_ _ _=> 0
variable {s L:ℕ} {r :ℕ→ℕ} {xs:ℕ→ℕ→G} {pa co:ℕ→ℕ→ℕ}
lemma Jk (H0:s≤ r 0):s≤aD (bR L r) (L+1):=by have h1:=pC L r;have h2:=g5 (bR L r) (show 1≤L+1 by omega);omega
lemma pG (H0:s≤ r 0) (jr :∀ w i,i< r (w+1)→pa (w+1) i< r w) (jq:∀ w i,i< r (w+1)→ co (w+1) i<s) (t:Fin (aD (bR L r) (L+1))) {w:ℕ} (hw:eJ (bR L r) L t.val=w+1):w+1≤L∧t.val - aD (bR L r) (w+1)< r (w+1)∧((kH L r pa co t).1).val=aD (bR L r) w+pa (w+1) (t.val - aD (bR L r) (w+1))∧((kH L r pa co t).2).val= co (w+1) (t.val - aD (bR L r) (w+1)):=by obtain ⟨hL, -,hi⟩:=DY (r :=r) t.isLt;rw[hw]at hL hi;have hp:=jr w _ hi;have hc:=jq w _ hi;refine ⟨hL,hi,?_,?_⟩;(· rw[Nj L r pa co t hw];exact M5 t (pJ (show w≤L by omega) hp));· rw[Nj L r pa co t hw];exact M5 t (lt_of_lt_of_le hc (Jk (L:=L) H0))
lemma vQ (H0:s≤ r 0) (jr :∀ w i,i< r (w+1)→pa (w+1) i< r w) (jq:∀ w i,i< r (w+1)→ co (w+1) i<s) (H1:∀ i,i< r 1→pa 1 i<co 1 i):(cZ s L r pa co).qA:=by refine ⟨?_,Jk H0,?_,?_,?_,?_⟩;(· intro t v htv;exact aa6 v.isLt (TZ.mp htv));(· intro t ht;have iQ:t.val<aD (bR L r) (0+1):=(by have h1:aD (bR L r) (0+1)=r 0:=pC L r;have h2:t.val<s:=ht;omega);exact Dh (Zv L) (Zv _) iQ);(· intro t ht;obtain ⟨w,hw⟩:∃ w,eJ (bR L r) L t.val=w+1:=⟨eJ (bR L r) L t.val - 1,by have:1≤eJ (bR L r) L t.val:=ht; omega⟩;obtain ⟨hL,hi,h1, -⟩:=pG (pa:=pa) (co:= co) H0 jr jq t hw;show eJ (bR L r) L ((kH L r pa co t).1).val+1=eJ (bR L r) L t.val;rw[h1,hw,vH (show w≤L by omega) (jr w _ hi)]);(· intro t ht;obtain ⟨w,hw⟩:∃ w,eJ (bR L r) L t.val=w+1:=⟨eJ (bR L r) L t.val - 1,by have:1≤eJ (bR L r) L t.val:=ht; omega⟩;obtain ⟨-,hi, -,h2⟩:=pG (pa:=pa) (co:= co) H0 jr jq t hw;show ((kH L r pa co t).2).val<s;rw[h2];exact jq w _ hi);· intro t ht;have hw:eJ (bR L r) L t.val=0+1:=ht;obtain ⟨-,hi,h1,h2⟩:=pG (pa:=pa) (co:= co) H0 jr jq t hw;show (kH L r pa co t).1< (kH L r pa co t).2;rw[XO,h1,h2];have h3:pa 1 (t.val - aD (bR L r) (0+1))<co 1 (t.val - aD (bR L r) (0+1)):=H1 _ hi;show 0+pa 1 (t.val - aD (bR L r) (0+1))<co 1 (t.val - aD (bR L r) (0+1));omega
lemma aaf (H0:s≤ r 0) (jr :∀ w i,i< r (w+1)→pa (w+1) i< r w) (jq:∀ w i,i< r (w+1)→ co (w+1) i<s) (Hx:∀ w i,i< r (w+1)→xs (w+1) i=⁅xs w (pa (w+1) i),xs 0 (co (w+1) i)⁆) (t:Fin (aD (bR L r) (L+1))) (ht:1≤eJ (bR L r) L t.val):fX L r xs t=⁅fX L r xs (kH L r pa co t).1,fX L r xs (kH L r pa co t).2⁆:=by obtain ⟨w,hw⟩:∃ w,eJ (bR L r) L t.val=w+1:=⟨eJ (bR L r) L t.val - 1,by omega⟩;obtain ⟨hL,hi,h1,h2⟩:=pG (pa:=pa) (co:= co) H0 jr jq t hw;have hp:=jr w _ hi;have hc:=jq w _ hi;have e1:eJ (bR L r) L ((kH L r pa co t).1).val=w:=(by rw[h1];exact vH (show w≤L by omega) hp);have e2:eJ (bR L r) L ((kH L r pa co t).2).val=0:=(by rw[h2];have h3:aD (bR L r) (0+1)=r 0:=pC L r;exact Dh (Zv L) (Zv _) (by omega));have e0:aD (bR L r) 0=0:=rfl;rw[Aw L r xs t hw,Aw L r xs _ e1,Aw L r xs _ e2,Hx w _ hi,h1,h2,Yb,e0,UK]
lemma MQ (h0:ZA (xs 0 '' ZH (r 0))=⊤):ZA (ZF (fX L r xs))=⊤:=by rw[Yo, ← h0,ZE];rintro _ ⟨i,hi,rfl⟩;exact ZD ⟨⟨_,pJ (Zv L) hi⟩,Cr xs (Zv L) hi⟩
lemma Bk
    (HU:∀ w,w+1≤L→lcs G (w+1)≤ZA (xs (w+1) '' ZH (r (w+1)))⊔lcs G (w+2))
    (HL:lcs G (L+1)=⊥) (w:ℕ):
    lcs G (w+1)≤ZA (iW (cZ s L r pa co) (fX L r xs) (w+1))⊔
      lcs G (w+2):=by
 by_cases hw:w+1≤L
 · refine (HU w hw).trans (sup_le_sup_right (ZS ?_) _);rintro _ ⟨i,hi,rfl⟩;exact ⟨⟨_,pJ hw hi⟩,vH hw hi,Cr xs hw hi⟩
 · exact ((bC (D:=G) (show L+1≤w+1 by omega)).trans (WT HL)).trans bot_le
lemma aax (H0:s≤ r 0) (jr :∀ w i,i< r (w+1)→pa (w+1) i< r w) (jq:∀ w i,i< r (w+1)→ co (w+1) i<s) (H1:∀ i,i< r 1→pa 1 i<co 1 i) (Hx:∀ w i,i< r (w+1)→xs (w+1) i=⁅xs w (pa (w+1) i),xs 0 (co (w+1) i)⁆) (h0:ZA (xs 0 '' ZH (r 0))=⊤) (HU:∀ w,w+1≤L→lcs G (w+1)≤ZA (xs (w+1) '' ZH (r (w+1)))⊔lcs G (w+2)) (HL:lcs G (L+1)=⊥):∀ w,1≤w→lcs G w≤ZA (fX L r xs '' {v | w≤(cZ s L r pa co).lv v}):=by have hd:=vQ (L:=L) H0 jr jq H1;have lO:∀ t,1≤(cZ s L r pa co).lv t→ fX L r xs t=⁅fX L r xs ((cZ s L r pa co).df t).1,fX L r xs ((cZ s L r pa co).df t).2⁆:=(λt ht=>aaf H0 jr jq Hx t ht);have jV:= oA (cZ s L r pa co) hd (fX L r xs) lO;refine BK (cZ s L r pa co) hd (fX L r xs) (MQ h0) ⟨L+1,HL⟩ lO ?_ ?_ ?_;(· intro i k _ _;exact Bk HU HL 0 (b7 _ _));(· intro t k ht _;have h1:=a8 (jV t) (fX L r xs k);rw[ht]at h1;exact Bk HU HL 1 h1);· intro t k _ _;exact Bk HU HL ((cZ s L r pa co).lv t) (a8 (jV t) _)
lemma aaa (p:ℕ)
    (Bp:∀ w i,i< r w→xs w i∉ZA (xs w '' ZH i)⊔dC p G w)
    (t:Fin (aD (bR L r) (L+1))):
    fX L r xs t∉ZA (fX L r xs '' {v | (cZ s L r pa co).lv v=
      (cZ s L r pa co).lv t∧v<t})⊔dC p G ((cZ s L r pa co).lv t):=by
  obtain ⟨-, -,hi⟩:=DY (r :=r) t.isLt
  intro cI
  apply Bp _ _ hi
  rw[← Aw L r xs t rfl]
  refine (sup_le_sup_right (ZS ?_) _) cI
  rintro _ ⟨v,⟨hv1,hv2⟩,rfl⟩
  have acA:eJ (bR L r) L v.val=eJ (bR L r) L t.val:=hv1
  obtain ⟨-,hv3, -⟩:=DY (r :=r) v.isLt
  rw[acA]at hv3
  have aeR:v.val<t.val:=hv2
  refine ⟨v.val - aD (bR L r) (eJ (bR L r) L t.val),?_,(Aw L r xs v acA).symm⟩
  show v.val - aD (bR L r) (eJ (bR L r) L t.val)<t.val - aD (bR L r) (eJ (bR L r) L t.val)
  omega
lemma Dz (u:ℕ→G) (H0:s≤ r 0) (Mb:∀ i<s,xs 0 i=u i) (t:Fin (aD (bR L r) (L+1))) (ht:t.val<s):fX L r xs t=u t.val:=by have h1:aD (bR L r) (0+1)=r 0:=pC L r;have h0:eJ (bR L r) L t.val=0:=Dh (Zv L) (Zv _) (by omega);rw[Aw L r xs t h0];show xs 0 (t.val - 0)=u t.val;rw[UK];exact Mb _ ht
lemma vY (H0:s≤ r 0) (jr :∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jq:∀ w i,i< r (w+1)→ co (w+1) i<s)
    (t:Fin (aD (bR L r) (L+1))) (ht:eJ (bR L r) L t.val=1):
    1 ≤L∧r 0≤t.val∧t.val - r 0< r 1∧
      ((kH L r pa co t).1).val=pa 1 (t.val - r 0)∧
      ((kH L r pa co t).2).val= co 1 (t.val - r 0):=by
 have hw:eJ (bR L r) L t.val=0+1:=ht
 obtain ⟨hL,hi,h1,h2⟩:=pG (pa:=pa) (co:= co) H0 jr jq t hw
 obtain ⟨-,h3, -⟩:=DY (r :=r) t.isLt
 rw[hw]at h3
 have e:aD (bR L r) (0+1)=r 0:=pC L r
 rw[e]at hi h1 h2 h3
 refine ⟨hL,h3,hi,?_,h2⟩
 rw[h1]
 show 0+pa 1 (t.val - r 0)=pa 1 (t.val - r 0)
 omega
lemma aaQ (H0:s≤ r 0) (jr :∀ w i,i< r (w+1)→pa (w+1) i< r w) (jq:∀ w i,i< r (w+1)→ co (w+1) i<s) (A3:∀ i i',i≤ i'→i'< r 1→ co 1 i≤ co 1 i') (t t':Fin (aD (bR L r) (L+1))) (ht:eJ (bR L r) L t.val=1) (iQ:eJ (bR L r) L t'.val=1) (Lh:t≤t'):(kH L r pa co t).2≤(kH L r pa co t').2:=by obtain ⟨-,h3, -, -,h2⟩:=vY (pa:=pa) (co:= co) H0 jr jq t ht;obtain ⟨-,h3',gN, -,jK⟩:=vY (pa:=pa) (co:= co) H0 jr jq t' iQ;rw[TZ,h2,jK];have h4:t.val≤t'.val:=TZ.mp Lh;exact A3 _ _ (by omega) gN
lemma abl (H0:s≤ r 0) (jr :∀ w i,i< r (w+1)→pa (w+1) i< r w) (jq:∀ w i,i< r (w+1)→ co (w+1) i<s) (Gh:∀ i i',i< r 1→i'< r 1→pa 1 i=pa 1 i'→ co 1 i= co 1 i'→i=i') (t t':Fin (aD (bR L r) (L+1))) (ht:eJ (bR L r) L t.val=1) (iQ:eJ (bR L r) L t'.val=1) (h1:(kH L r pa co t).1=(kH L r pa co t').1) (h2:(kH L r pa co t).2=(kH L r pa co t').2):t=t':=by obtain ⟨-,h3,hi,e1,e2⟩:=vY (pa:=pa) (co:= co) H0 jr jq t ht;obtain ⟨-,h3',gN,e1',e2'⟩:=vY (pa:=pa) (co:= co) H0 jr jq t' iQ;have hp:pa 1 (t.val - r 0)=pa 1 (t'.val - r 0):=(by rw[← e1, ← e1',h1]);have hc:co 1 (t.val - r 0)= co 1 (t'.val - r 0):=(by rw[← e2, ← e2',h2]);have h4:=Gh _ _ hi gN hp hc;exact YL (by omega)
lemma ab8 (p:ℕ) (u:ℕ→G) (H0:s≤ r 0)
    (jr :∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jq:∀ w i,i< r (w+1)→ co (w+1) i<s) (H1:∀ i,i< r 1→pa 1 i<co 1 i)
    (Hx:∀ w i,i< r (w+1)→xs (w+1) i=⁅xs w (pa (w+1) i),xs 0 (co (w+1) i)⁆)
    (Mb:∀ i<s,xs 0 i=u i) (hL1:1≤L)
    (Me:∀ k≤ s,∀ a b,a<b→ b<k→⁅u a,u b⁆∈ZA (xs 1 '' {i | i< r 1∧co 1 i<k})⊔pN p G)
    {k:ℕ} (hk:k≤ s):
    dQ (pN p G) u k=ZA (fX L r xs '' {t | (cZ s L r pa co).lv t=1∧
      ((cZ s L r pa co).df t).2.val<k})⊔pN p G:=by
  apply le_antisymm
  · refine qo (pN p G) Z5 ?_;intro a b hab hb;refine (sup_le_sup_right (ZS ?_) _) (Me k hk a b hab hb);rintro _ ⟨i,⟨hi,hik⟩,rfl⟩;have rJ:=pJ (L:=L) hL1 hi;have jV:=vH (L:=L) hL1 hi;refine ⟨⟨_,rJ⟩,⟨jV,?_⟩,Cr xs hL1 hi⟩;obtain ⟨-, -, -, -,h2⟩:=vY (pa:=pa) (co:= co) H0 jr jq ⟨_,rJ⟩ jV;show ((kH L r pa co ⟨_,rJ⟩).2).val<k;rw[h2];show co 1 (aD (bR L r) 1+i - r 0)<k;have e:aD (bR L r) 1+i - r 0=i:=(by rw[pC];omega);rw[e];exact hik
  · refine sup_le ?_ (kD _ u k);rw[ZE];rintro _ ⟨t,⟨ht1,Nh⟩,rfl⟩;have aeY:eJ (bR L r) L t.val=1:=ht1;have hd:=vQ (L:=L) H0 jr jq H1;have f5:((kH L r pa co t).1).val< ((kH L r pa co t).2).val:=XO.mp (hd.o3 t ht1);have KO:((kH L r pa co t).2).val<s:=hd.kS t (show 1≤eJ (bR L r) L t.val by omega)
    rw [aaf H0 jr jq Hx t (by omega),Dz u H0 Mb _ (Uj f5 KO),
      Dz u H0 Mb _ KO]
    exact gI _ u f5 Nh
lemma ND (p:ℕ) (u:ℕ→G) (eO:cD (pN p G) u s)
    (hWk:∀ k≤ s,dQ (pN p G) u k=ZA (fX L r xs '' {t |
      (cZ s L r pa co).lv t=1∧((cZ s L r pa co).df t).2.val<k})⊔pN p G)
    {k:ℕ} (Bw:1≤k) (BH:k<s):
    ∃ t,(cZ s L r pa co).lv t=1∧((cZ s L r pa co).df t).2.val=k:=by
  by_contra hno
  push_neg at hno
  have aa7:{t:Fin (aD (bR L r) (L+1)) | (cZ s L r pa co).lv t=1∧
      ((cZ s L r pa co).df t).2.val<k}={t | (cZ s L r pa co).lv t=1∧
      ((cZ s L r pa co).df t).2.val<k+1}:=by
    ext t
    simp only[UA]
    constructor
    · rintro ⟨h1,h2⟩;exact ⟨h1,by omega⟩
    · rintro ⟨h1,h2⟩;have h3:=hno t h1;exact ⟨h1,by omega⟩
  apply eO (k+1) (by omega) (by omega)
  rw[XI,hWk k (by omega),hWk (k+1) (by omega),aa7]
  rfl
end Flat
section NormalForm
variable {G:Type u} [Group G]
lemma M8 [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) (d:aO) (hd:d.qA) (X:Fin d.n→G) (dV:ZA (ZF X)=⊤) (jV:∀ t,X t∈lcs G (d.lv t)) (f6:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})):∀ g:G,∃ e:Fin d.n→ℕ,(∀ t,e t<p^e9 p d X t)∧g=gJ X e:=by intro g;have hnf:=KB d X hp hG hd jV f6 0 d.n;have cI:g∈ZA (X '' jv d 0 d.n):=(by have cO:ZA (ZF X)≤ZA (X '' jv d 0 d.n):=(by apply ZS;rintro _ ⟨v,rfl⟩;refine ⟨v,?_,rfl⟩;rw[dW];rcases Yj (d.lv v) with (h | h);(· exact XQ ⟨h.symm,v.isLt⟩);· exact Y7 h);rw[dV]at cO;exact cO (ZO g));obtain ⟨e, -,he,rfl⟩:=hnf g cI;exact ⟨e,he,rfl⟩
lemma QY [Finite G] {p:ℕ} (d:aO) (X:Fin d.n→G) (dS:ZB G=p^(∑ t,d.a t)) (qO:∀ g:G,∃ e:Fin d.n→ℕ,(∀ t,e t<p^d.a t)∧g=gJ X e) (e e':Fin d.n→ℕ) (he:∀ t,e t<p^d.a t) (he':∀ t,e' t<p^d.a t) (h:gJ X e=gJ X e'):e=e':=by have j4:Zn (λf:(t:Fin d.n)→Fin (p^d.a t)=>gJ X (λt=> (f t:ℕ))):=(by intro g;obtain ⟨e0,he0,rfl⟩:=qO g;exact ⟨λt=> ⟨e0 t,he0 t⟩,rfl⟩);have hc:ZB ((t:Fin d.n)→Fin (p^d.a t))=ZB G:=(by rw[Pa,dS];simp only[Xk];exact XB _ _ _);have fo:=(j4.bijective_of_nat_card_le (WT hc)).1;have h2:= @fo (λt=> ⟨e t,he t⟩) (λt=> ⟨e' t,he' t⟩) h;funext t;exact congrArg (λf:(t:Fin d.n)→Fin (p^d.a t)=> ((f t:Fin _):ℕ)) h2
end NormalForm
section SimsCore
variable {G:Type u} [Group G]
noncomputable def bD (G:Type u) [Group G]:ℕ:=
  sInf {k | ∃ u:Fin k→G,
    lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔lcs G 2}
def JN {k:ℕ} (x:Fin k→G) (i:ℕ):G:=if h:i<k then x ⟨i,h⟩ else 1
lemma Ox {k:ℕ} (x:Fin k→G) {i:ℕ} (h:i<k):JN x i=x ⟨i,h⟩:=dif_pos h
lemma JG {k:ℕ} (x:Fin k→G):ZF x =JN x '' ZH k:=by ext y;constructor;(· rintro ⟨i,rfl⟩;exact ⟨i.val,i.isLt,Ox x i.isLt⟩);· rintro ⟨i,rfl⟩;exact ⟨⟨i,hi⟩,(Ox x hi).symm⟩
lemma aa4 [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) {t:ℕ}
    (ht:t<bD G) (v:ℕ→G):
    ¬ lcs G 1≤⁅ZA (v '' ZH t),ZA (v '' ZH t)⁆⊔
      pN p G:=by
 intro h
 have hB:(⁅ZA (v '' ZH t),ZA (v '' ZH t)⁆⊔lcs G 2).Normal:=by refine d8 (n:=1) Z5 (sup_le ?_ (bC (by omega)));exact Z7.mpr (λx _ y _=>b7 x y)
 have h2:lcs G 1≤⁅ZA (v '' ZH t),ZA (v '' ZH t)⁆⊔lcs G 2:=by refine CH hp hG (lcs G 1) _ ?_ ?_;(· rintro ⟨i,rfl⟩;exact ZL (bC (D:=G) (show 2≤1+1+1 by omega) (dY hx hy)));· rw[sup_assoc];exact h
 have cO:bD G≤t:=by apply WK;refine ⟨λi=>v i,?_⟩;have e:ZF (λi:Fin t=>v i)=v '' ZH t:=(by ext x;constructor;(· rintro ⟨i,rfl⟩;exact ⟨i.val,i.isLt,rfl⟩);· rintro ⟨i,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩);rw[e];exact h2
 omega
lemma CS [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) {s:ℕ} {u:ℕ→G} (hW:dQ (pN p G) u s=lcs G 1):lcs G 1≤ZA (wM s u 1)⊔lcs G 2:=by apply AG hp hG 0 (wM s u 1) (Gv s u 0);refine (WT hW.symm).trans ?_;refine qo (pN p G) Z5 ?_;intro a b hab hb;exact ZK (ZD ⟨(a,b),⟨hab,hb⟩,rfl⟩)
lemma EY [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m)
    (wL:lcs G 1≠⊥):
    2 ≤ bD G∧∃ u:ℕ→G,cD (pN p G) u (bD G)∧
      dQ (pN p G) u (bD G)=lcs G 1∧
      (∀ k<bD G,u k∉ZA (u '' ZH k)⊔cE p G)∧
      lcs G 1≤⁅ZA (u '' ZH (bD G)),
        ZA (u '' ZH (bD G))⁆⊔lcs G 2:=by
 have:Fact p.Prime:=⟨hp⟩
 have:XN G:=(YK hG).isNilpotent
 obtain ⟨N,hN⟩:∃ N,lcs G N=⊥:=Yh.mp inferInstance
 let e:Fin (ZB G)→G:=(Xz G).symm
 have he:ZF e=RG:=U3 _
 have d6:{k | ∃ u:Fin k→G,
     lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔
       lcs G 2}.Nonempty:=by
   refine ⟨ZB G,e,?_⟩
   rw[he,X4]
   exact WM
 obtain ⟨x,hx⟩:∃ x:Fin (bD G)→G,lcs G 1≤⁅ZA (ZF x),ZA (ZF x)⁆⊔lcs G 2:=Wr d6
 have hs:2≤bD G:=by
  by_contra f5;have hk:bD G≤1:=(by omega);have Mt:⁅ZA (ZF x),ZA (ZF x)⁆≤⊥:=(by refine iO ?_;rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩;have hij:i=j:=YL (by have:=i.isLt; have:=j.isLt; omega);rw[hij,commutatorElement_self];exact one_mem _);have h12:lcs G 1≤lcs G 2:=WS hx (sup_le (WS Mt bot_le) YD)
  have aaX:∀ n,lcs G 1≤lcs G (n+1):=by
   intro n;induction n with
   | zero=>exact YD
   | succ n ih=>
     refine WS h12 ?_
     rw[lcs_succ 1,lcs_succ (n+1)]
     exact XE ih YD
  have rP:lcs G 1≤⊥:=(by rw[← hN];exact WS (aaX N) (bC (by omega)));exact wL (le_bot_iff.mp rP)
 have acQ:lcs G 1≤⁅ZA (JN x '' ZH (bD G)),ZA (JN x '' ZH (bD G))⁆⊔pN p G:=by rw[← JG];exact hx.trans (SD (eo p) _)
 obtain ⟨u, -,eO,hW,gP, -, -⟩:=aal hp hG (pN p G) (cE p G) (eo p) (kO p) (dG p 0) (gG p) (λg m hm=>b8 (uO p hm g)) (bD G) (JN x) acQ (λt ht v _=>aa4 hp hG ht v)
 have dD:=CS hp hG hW
 have vF:ZA (wM (bD G) u 1)≤
     ⁅ZA (u '' ZH (bD G)),
       ZA (u '' ZH (bD G))⁆:=by
  rw[ZE]
  rintro _ ⟨ab,hab,rfl⟩
  exact Zo (ZD ⟨ab.1,Uj hab.1 hab.2,rfl⟩) (ZD ⟨ab.2,hab.2,rfl⟩)
 exact ⟨hs,u,eO,hW,gP,dD.trans (sup_le_sup_right vF _)⟩
end SimsCore
section aZ
variable {G:Type u} [Group G]
structure aE (p:ℕ) (u:ℕ→G) (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ):Prop where
  core:∀ t:Fin d.n,t.val<d.s→X t=u t.val
  valid:d.Valid
  bounded:d.Bounded p
  e7:iz p d X
  a_pos:∀ t,1≤d.a t
  FK:d.n≤∑ t,d.a t
  fD:∀ (t:Fin d.n) (w:ℕ),d.lv t=w↔aD r w≤t.val∧t.val<aD r w+r w
  k7:∀ w,p^r w*ZB (dC p G w)=ZB (lcs G w)
  EW:∀ t,X t∉ZA (X '' {v | d.lv v=d.lv t∧v<t})⊔dC p G (d.lv t)
  xG:∀ w,lcs G w≤ZA (X '' {t | d.lv t=w})⊔lcs G (w+1)
  Gz:∀ t t',d.lv t=1→d.lv t'=1→t≤t'→(d.df t).2≤(d.df t').2
  Lj:∀ t t',d.lv t=1→d.lv t'=1→(d.df t).1=(d.df t').1→(d.df t).2=(d.df t').2→t=t'
  flag:∀ k≤d.s,dQ (pN p G) u k=ZA (X '' {t | d.lv t=1∧(d.df t).2.val<k})⊔pN p G
  FH:∀ k,1≤k→k<d.s→∃ t,d.lv t=1∧(d.df t).2.val=k
  kW:∀ g:G,∃ e:Fin d.n→ℕ,(∀ t,e t<p^d.a t)∧g=gJ X e
  tj:∀ e e':Fin d.n→ℕ,(∀ t,e t<p^d.a t)→(∀ t,e' t<p^d.a t)→ gJ X e=gJ X e'→e=e'
  JL:∀ w,1≤w→lcs G w≤ZA (X '' {t | w≤d.lv t})
  aap:∀ (w j:ℕ),∀ z∈ZA (X '' jv d w j),∃ e:Fin d.n→ℕ,(∀ t,e t≠0→t∈jv d w j)∧(∀ t,e t<p^d.a t)∧z=gJ X e
  acu:∃ c,d.n=aD r c
  w3:∀ t,d.lv t=2→(d.df t).2.val≤(d.df (d.df t).1).2.val
lemma Je [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) {s L:ℕ}
    {r :ℕ→ℕ} {xs:ℕ→ℕ→G} {pa co:ℕ→ℕ→ℕ} (u:ℕ→G)
    (H0:s≤ r 0) (jr :∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jq:∀ w i,i< r (w+1)→ co (w+1) i<s) (H1:∀ i,i< r 1→pa 1 i<co 1 i)
    (Hx:∀ w i,i< r (w+1)→xs (w+1) i=⁅xs w (pa (w+1) i),xs 0 (co (w+1) i)⁆)
    (Mb:∀ i<s,xs 0 i=u i) (h0:ZA (xs 0 '' ZH (r 0))=⊤)
    (HU:∀ w,w+1≤L→lcs G (w+1)≤ZA (xs (w+1) '' ZH (r (w+1)))⊔lcs G (w+2))
    (HL:lcs G (L+1)=⊥) (hL1:1≤L)
    (Bp:∀ w i,i< r w→xs w i∉ZA (xs w '' ZH i)⊔dC p G w)
    (DJ:∀ w≤L,p^r w*ZB (dC p G w)=ZB (lcs G w))
    (Me:∀ k≤ s,∀ a b,a<b→ b<k→⁅u a,u b⁆∈ZA (xs 1 '' {i | i< r 1∧co 1 i<k})⊔pN p G)
    (A3:∀ i i',i≤ i'→i'< r 1→ co 1 i≤ co 1 i')
    (Gh:∀ i i',i< r 1→i'< r 1→pa 1 i=pa 1 i'→ co 1 i= co 1 i'→i=i')
    (eO:cD (pN p G) u s) (Hw3:∀ i,i< r 2→ co 2 i≤ co 1 (pa 2 i)):
    ∃ (d:aO) (X:Fin d.n→G),d.s=s∧aE p u d X (bR L r)∧
      ∀ w i,w≤L→i< r w→dE d X (aD (bR L r) w+i)=xs w i:=by
  have hd:=vQ (s:=s) (L:=L) H0 jr jq H1
  have lO:∀ t,1≤(cZ s L r pa co).lv t→ fX L r xs t=⁅fX L r xs ((cZ s L r pa co).df t).1,fX L r xs ((cZ s L r pa co).df t).2⁆:=λt ht=>aaf H0 jr jq Hx t ht
  have dV:=MQ (L:=L) h0
  have f6:=aax (s:=s) (pa:=pa) (co:= co) H0 jr jq H1 Hx h0 HU HL
  have jV:= oA (cZ s L r pa co) hd (fX L r xs) lO
  obtain ⟨b,c,hv,hb,hr⟩:=Lm (cZ s L r pa co) (fX L r xs) hp hG hd dV lO f6
  have gP:=aaa (s:=s) (L:=L) (pa:=pa) (co:= co) p Bp
  have ha1:∀ t,1≤e9 p (cZ s L r pa co) (fX L r xs) t:=by intro t;by_contra h0';have hz:e9 p (cZ s L r pa co) (fX L r xs) t=0:=(by omega);have cI:= oM (cZ s L r pa co) (fX L r xs) hG t;rw[hz,Y6,pow_one]at cI;apply gP t;refine (ZE _).mpr ?_ cI;rintro _ ⟨v,K5,rfl⟩;rcases (dW (cZ s L r pa co)).mp K5 with (h | ⟨h1,h2⟩);(· exact ZL (dG p _ (bC (D:=G) (show (cZ s L r pa co).lv t+1≤(cZ s L r pa co).lv v from h) (jV v))));· exact ZL (dG p _ (bC (D:=G) (show (cZ s L r pa co).lv t+1≤(cZ s L r pa co).lv v from h) (jV v)))
  have hWk:∀ k≤ s,dQ (pN p G) u k=ZA (fX L r xs '' {t |
      (cZ s L r pa co).lv t=1∧((cZ s L r pa co).df t).2.val<k})⊔pN p G:=
    λk hk=>ab8 p u H0 jr jq H1 Hx Mb hL1 Me hk
  have qO:=M8 hp hG (cZ s L r pa co) hd (fX L r xs) dV jV f6
  have aem:=KB (cZ s L r pa co) (fX L r xs) hp hG hd jV f6
  have hw3:∀ t:Fin (cZ s L r pa co).n,(cZ s L r pa co).lv t=2→
      ((cZ s L r pa co).df t).2.val≤
        ((cZ s L r pa co).df ((cZ s L r pa co).df t).1).2.val:=by
   intro t ht
   have iQ:eJ (bR L r) L t.val=1+1:=ht
   obtain ⟨-,hi,h1,h2⟩:=pG (L:=L) (pa:=pa) (co:= co) H0 jr jq t iQ
   have GR:(cZ s L r pa co).lv ((cZ s L r pa co).df t).1+1=(cZ s L r pa co).lv t:=hd.xB t (by omega)
   have ht1:eJ (bR L r) L ((kH L r pa co t).1).val=0+1:=by have e:(cZ s L r pa co).lv ((cZ s L r pa co).df t).1=1:=(by omega);exact e
   obtain ⟨-, -, -,h4⟩:=pG (L:=L) (pa:=pa) (co:= co) H0 jr jq _ ht1
   have h5:((kH L r pa co t).1).val - aD (bR L r) (0+1)=pa (1+1) (t.val - aD (bR L r) (1+1)):=by rw[h1];exact Yb _ _
   show ((kH L r pa co t).2).val≤((kH L r pa co (kH L r pa co t).1).2).val
   rw[h4,h2,h5]
   exact Hw3 _ hi
  refine ⟨⟨(cZ s L r pa co).n,(cZ s L r pa co).s,(cZ s L r pa co).lv,(cZ s L r pa co).df,e9 p (cZ s L r pa co) (fX L r xs),b,c⟩,fX L r xs,rfl,?_,λw i hw hi=>?_⟩
  refine { core:=λt ht=>Dz u H0 Mb t ht valid:=hv bounded:=hb e7:=hr a_pos:=ha1 FK:=?_ fD:=?_ k7:=?_ EW:=gP xG:=?_ Gz:=λt t' ht iQ Lh=>aaQ H0 jr jq A3 t t' ht iQ Lh Lj:=λt t' ht iQ h1 h2=>abl H0 jr jq Gh t t' ht iQ h1 h2 flag:=hWk FH:=λk Bw BH=>ND p u eO hWk Bw BH kW:=qO tj:=λe e' he he' h=>QY _ (fX L r xs) hr.card qO e e' he he' h JL:= f6 aap:=λw j=>aem w j acu:=⟨L+1,rfl⟩ w3:=hw3 }
  · calc aD (bR L r) (L+1)=∑ _t:Fin (aD (bR L r) (L+1)),1:=by simp
      _≤∑ t,e9 p (cZ s L r pa co) (fX L r xs) t:=Z9 (λt _=>ha1 t)
  · intro t w;constructor;(· exact ZL (dG p _ (bC (D:=G) (show (cZ s L r pa co).lv t+1≤(cZ s L r pa co).lv v from h) (jV v)));have h':eJ (bR L r) L t.val=w:=h;obtain ⟨h1,h2, -⟩:=Az (ℓ:=bR L r) t.isLt;rw[h']at h1 h2;rw[dM]at h2;exact ⟨h1,h2⟩);· exact ZL (dG p _ (bC (D:=G) (show (cZ s L r pa co).lv t+1≤(cZ s L r pa co).lv v from h) (jV v)));by_cases hw:w≤L;(· exact Dh hw h1 (lt_of_lt_of_eq h2 (dM (bR L r) w).symm));· exact Dh hw h1 (lt_of_lt_of_eq h2 (dM (bR L r) w).symm);have h3:=g5 (bR L r) (show L+1≤w by omega);have h4:t.val<aD (bR L r) (L+1):=t.isLt;omega
  · intro w
    by_cases hw:w≤L;(· rw[k9 hw];exact DJ w hw);· rw[QQ hw,Y6,Wn];obtain ⟨w',rfl⟩:∃ w',w=w'+1:=⟨w - 1,by omega⟩;have h1:lcs G (w'+1)=⊥:=le_bot_iff.mp ((bC (D:=G) (show L+1≤w'+1 by omega)).trans (WT HL));have h2:dC p G (w'+1)=⊥:=le_bot_iff.mp ((oP p w').trans (WT h1));rw[h1,h2]
  · intro w;rcases w with (_ | w);(· rw[lcs_zero, ← h0];refine le_sup_of_le_left (ZS ?_);rintro _ ⟨i,hi,rfl⟩;exact ⟨⟨_,pJ (Zv L) hi⟩,vH (Zv L) hi,Cr xs (Zv L) hi⟩);· rw[lcs_zero, ← h0]
  · show (if h:aD (bR L r) w+i<aD (bR L r) (L+1) then
        fX L r xs ⟨aD (bR L r) w+i,h⟩ else 1)=xs w i
    rw[dif_pos (pJ hw hi)];exact Cr xs hw hi
noncomputable def gR [Finite G] (p s:ℕ) (u:ℕ→G) (w:ℕ):ℕ:=(a7 p s u (f9 p s u) w).r
noncomputable def z7 [Finite G] (p s:ℕ) (u:ℕ→G) (w i:ℕ):G:=(a7 p s u (f9 p s u) w).x i
noncomputable def Mm [Finite G] (p s:ℕ) (u:ℕ→G) (w i:ℕ):ℕ:=(a7 p s u (f9 p s u) w).lN i
noncomputable def zj [Finite G] (p s:ℕ) (u:ℕ→G) (w i:ℕ):ℕ:=(a7 p s u (f9 p s u) w).gC i
lemma qG (p s:ℕ) (u:ℕ→G) (L0:lC G) (i:ℕ):(a7 p s u L0 1).gC i=d9 (c9 (dN s u 0 L0) (dC p G 1) (cN s 0 L0)) i/s:=by rw[vN];exact sP
lemma CJ (p s:ℕ) (u:ℕ→G) (L0:lC G) (i:ℕ):(a7 p s u L0 1).lN i=d9 (c9 (dN s u 0 L0) (dC p G 1) (cN s 0 L0)) i % s:=by rw[vN];exact s8
lemma uZ (p s:ℕ) (u:ℕ→G) (L0:lC G) {i i':ℕ} (h:i≤ i') (gN:i'< (a7 p s u L0 1).r):(a7 p s u L0 1).gC i≤(a7 p s u L0 1).gC i':=by rw[qG,qG];have h1:i'< (c9 (dN s u 0 L0) (dC p G 1) (cN s 0 L0)).card:=gN;exact Nat.div_le_div_right (abz _ h h1)
lemma C4 (p s:ℕ) (u:ℕ→G) (L0:lC G) {i i':ℕ} (hi:i< (a7 p s u L0 1).r) (gN:i'< (a7 p s u L0 1).r) (hp:(a7 p s u L0 1).lN i=(a7 p s u L0 1).lN i') (hc:(a7 p s u L0 1).gC i=(a7 p s u L0 1).gC i'):i=i':=by rw[CJ,CJ]at hp;rw[qG,qG]at hc;have h1:=Wa (d9 (c9 (dN s u 0 L0) (dC p G 1) (cN s 0 L0)) i) s;have h2:=Wa (d9 (c9 (dN s u 0 L0) (dC p G 1) (cN s 0 L0)) i') s;rw[hp,hc]at h1;exact aaw _ hi gN (h1.symm.trans h2)
lemma FZ [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) {s:ℕ}
    (hs:2≤ s) (u:ℕ→G) (eO:cD (pN p G) u s)
    (hW:dQ (pN p G) u s=lcs G 1)
    (gP:∀ k<s,u k∉ZA (u '' ZH k)⊔cE p G):
    ∃ (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ),d.s=s∧d.n≤ m∧
      r 0=ZV G∧aE p u d X r :=by
 have:Fact p.Prime:=⟨hp⟩
 have nD:IsPGroup p G:=YK hG
 have:XN G:=nD.isNilpotent
 have k_:0<s:=by omega
 have kJ:∀ a<s,(f9 p s u).x a=u a:=λa ha=>nS p s u ha
 have j_:s≤(f9 p s u).r :=W5 s _
 have vG:ZA ((f9 p s u).x '' ZH (f9 p s u).r)=⊤:=by apply eD;rw[ew nD,Yo];intro g _;exact aaE p s u g
 have dD:=CS hp hG hW
 have hU:=Nd p s u (f9 p s u) hp hG k_ kJ (by rw[vG,OQ]) dD j_
 obtain ⟨N,hN⟩:∃ N,lcs G N=⊥:=Yh.mp inferInstance
 have hL:lcs G (N+1+1)=⊥:=le_bot_iff.mp (hN▸bC (D:=G) (show N≤N+1+1 by omega))
 have Bp:∀ w i,i<gR p s u w→z7 p s u w i∉ZA (z7 p s u w '' ZH i)⊔dC p G w:=by intro w i hi;rcases w with (_ | w);(· exact QF p s u gP hi);· exact QF p s u gP hi
 have Heq:∀ w,ZA (z7 p s u w '' ZH (gR p s u w))⊔dC p G w=lcs G w:=by intro w;rcases w with (_ | w);(· show ZA ((f9 p s u).x '' ZH (f9 p s u).r)⊔cE p G=lcs G 0;rw[vG,OQ,lcs_zero]);· apply le_antisymm;(· refine sup_le ?_ (oP p w);rw[ZE];rintro _ ⟨i, -,rfl⟩;exact nY p s u (f9 p s u) (w+1) i);· refine sup_le ?_ (oP p w)
 have DJ:∀ w,p^gR p s u w*ZB (dC p G w)=ZB (lcs G w):=by intro w;have cI:∀ i,z7 p s u w i∈lcs G w:=(λi=>nY p s u (f9 p s u) w i);have hN':∀ j,(ZA (z7 p s u w '' ZH j)⊔dC p G w).Normal:=(λj=>jT p w _ (by rintro _ ⟨i, -,rfl⟩; exact cI i));have h1:=sw hp hG (dC p G w) (v:=z7 p s u w) (gR p s u w) (λk hk=>Bp w k hk);have h2:=lA hp.pos (dC p G w) (z7 p s u w) hN' (λj=>qg p w _ (cI j)) (gR p s u w);rw[Heq w]at h1 h2;exact le_antisymm h1 h2
 have adn:gR p s u 0=ZV G:=by have h1:p^gR p s u 0*ZB (cE p G)=ZB (lcs G 0):=DJ 0;have h2:=VO (frattini G);rw[k8 nD,ew nD]at h2;have h3:ZB (lcs G 0)=ZB G:=(by rw[lcs_zero,Yn]);have h4:0<ZB (cE p G):=Xi;have h6:p^gR p s u 0*ZB (cE p G)=p^ZV G*ZB (cE p G):=(by rw[← h2, ← h3,h1]);exact Zd hp.two_le (Yc h4 h6)
 have jr :∀ w i,i<gR p s u (w+1)→Mm p s u (w+1) i<gR p s u w:=λw i hi=> (l8 p s u (f9 p s u) k_ j_ w hi).1
 have jq:∀ w i,i<gR p s u (w+1)→zj p s u (w+1) i<s:=λw i hi=> (l8 p s u (f9 p s u) k_ j_ w hi).2.1
 have H1:∀ i,i<gR p s u 1→Mm p s u 1 i<zj p s u 1 i:=λi hi=> (l8 p s u (f9 p s u) k_ j_ 0 hi).2.2.1 rfl
 have Hx:∀ w i,i<gR p s u (w+1)→z7 p s u (w+1) i=⁅z7 p s u w (Mm p s u (w+1) i),z7 p s u 0 (zj p s u (w+1) i)⁆:=by intro w i hi;obtain ⟨-,hc, -,he⟩:=l8 p s u (f9 p s u) k_ j_ w hi;have e0:z7 p s u 0 (zj p s u (w+1) i)=u (zj p s u (w+1) i):=nS p s u hc;rw[e0];exact he
 have Me:∀ k≤ s,∀ a b,a<b→ b<k→⁅u a,u b⁆∈ZA (z7 p s u 1 '' {i | i<gR p s u 1∧zj p s u 1 i<k})⊔pN p G:=λk hk a b hab hb=>mC p s u (f9 p s u) k_ kJ hk hab hb
 have A3:∀ i i',i≤ i'→i'<gR p s u 1→zj p s u 1 i≤zj p s u 1 i':=λi i' h gN=>uZ p s u (f9 p s u) h gN
 have Gh:∀ i i',i<gR p s u 1→i'<gR p s u 1→Mm p s u 1 i=Mm p s u 1 i'→zj p s u 1 i=zj p s u 1 i'→i=i':=λi i' hi gN Qa hc=>C4 p s u (f9 p s u) hi gN Qa hc
 have Hw3:∀ i,i<gR p s u 2→zj p s u 2 i≤zj p s u 1 (Mm p s u 2 i):=λi hi=>Oy p s u (f9 p s u) hi
 obtain ⟨d,X,oO,nI, -⟩:=Je (L:=N+1) (r :=gR p s u) (xs:=z7 p s u) (pa:=Mm p s u) (co:=zj p s u) hp hG u j_ jr jq H1 Hx kJ vG (λw _=>hU w) hL (by omega) Bp (λw _=>DJ w) Me A3 Gh eO Hw3
 refine ⟨d,X,bR (N+1) (gR p s u),oO,?_,?_,nI⟩
 · have h1:=nI.e7.card;rw[hG]at h1;have h2:=Zd hp.two_le h1;rw[h2];exact nI.FK
 · rw[k9 (Zv _)];exact adn
lemma qZ [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m)
    (wL:lcs G 1≠⊥):
    ∃ (u:ℕ→G) (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ),
      2≤bD G∧d.s=bD G∧
      lcs G 1≤⁅ZA (u '' ZH d.s),ZA (u '' ZH d.s)⁆⊔lcs G 2∧
      cD (pN p G) u d.s∧dQ (pN p G) u d.s=lcs G 1∧
      (∀ k<d.s,u k∉ZA (u '' ZH k)⊔cE p G)∧
      d.n≤ m∧r 0=ZV G∧aE p u d X r :=by
 obtain ⟨bU,u,eO,hW,gP,dD⟩:=EY hp hG wL
 obtain ⟨d,X,r,oO,bZ,adc,nI⟩:=FZ hp hG bU u eO hW gP
 refine ⟨u,d,X,r,bU,oO,?_,?_,?_,?_,bZ,adc,nI⟩
 · rw[oO];exact dD
 · rw[oO];exact eO
 · rw[oO];exact hW
 · rw[oO];exact gP
end aZ
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
abbrev aR (c:ℕ) (r :Fin c→ℕ):Type:=Σ i:Fin c,Fin (r i)
abbrev kd (p c:ℕ) (r :Fin c→ℕ) (a:aR c r→ℕ):Type:=(k:aR c r)→(h:aR c r)→Fin (p^a h)
section PowerWordCount
variable (p:ℕ) {c:ℕ} {r :Fin c→ℕ} (a:aR c r→ℕ)
def j3 (k h:aR c r) (x:ℕ):Prop:=k.1<h.1∨(h.1=k.1∧h.2.val<k.2.val∧p∣x)∨x =0
def nP (B:kd p c r a):Prop:=∀ k h,j3 p k h (B k h).val
def A5 (k h:aR c r):ℕ:=(if k.1<h.1 then a h else 0)+(if h.1=k.1∧h.2.val<k.2.val then a h - 1 else 0)
def sL (i:Fin c):ℕ:=∑ v:Fin (r i),a ⟨i,v⟩
def nT (i:Fin c):ℕ:=∑ u∈ZU.filter (λu=>i<u),sL a u
def o8:ℕ:=∑ i:Fin c,(r i*nT a i+∑ v:Fin (r i),(r i - 1 - v.val)*(a ⟨i,v⟩ - 1))
def kv:ℕ:=∑ i:Fin c,(r i*nT a i+(r i - 1)*(sL a i - r i))
lemma NR (k h:aR c r):ZB {x:Fin (p^a h)//j3 p k h x.val}≤p^A5 a k h:=by
 unfold A5;by_cases h1:k.1<h.1
 · rw [k9 (Zv _)];rw[if_pos h1,if_neg h2,add_zero]
   calc ZB {x:Fin (p^a h)//j3 p k h x.val}≤ZB (Fin (p^a h)):=
         Finite.card_subtype_le _
     _=p^a h:=Xk _
 · by_cases h2:h.1=k.1∧h.2.val<k.2.val
   · rw [if_neg h1,if_pos h2,zero_add];have wO:∀ x:{x:Fin (p^a h)//j3 p k h x.val},p∣x.1.val:=(by intro x;have hx:=x.2;unfold j3 at hx;rcases hx with (h' | ⟨_,_,hd⟩ | h0);(· exact absurd h' h1);(· exact hd);· exact hd;exact dvd_zero p);have f5:∀ x:{x:Fin (p^a h)//j3 p k h x.val},x.1.val/p<p^(a h - 1):=(by intro x;have hx:x.1.val<p^a h:=x.1.isLt;rcases Yj (a h) with (ha | ha);(· have hp1:p^a h=1:=(by rw[ha,Y6]);have kJ:x.1.val=0:=(by omega);have e:a h - 1=0:=(by omega);rw[e,kJ,Nat.zero_div,Y6];exact Nat.one_pos);· have hp1:p^a h=1:=(by rw[ha,Y6]);have oK:x.1.val<p*p^n:=(by rw[← VG, ← hn];exact hx);have e:a h - 1=n:=(by omega);rw[e];exact Nat.div_lt_of_lt_mul oK);let f:{x:Fin (p^a h)//j3 p k h x.val}→Fin (p^(a h - 1)):=λx => ⟨x.1.val/p,f5 x⟩
     have hf:Z8 f:=by
      intro x y CQ;have e:x.1.val/p=y.1.val/p:= congrArg Ty CQ;apply Zu;apply YL
      calc x.1.val=x.1.val/p*p:=(OC (wO x)).symm
        _=y.1.val/p*p:=by rw[e]
        _=y.1.val:= OC (wO y)
     calc ZB {x:Fin (p^a h)//j3 p k h x.val}≤ZB (Fin (p^(a h - 1))):=
           Yy f hf
       _=p^(a h - 1):=Xk _
   · rw [oO];have h0:∀ x:{x:Fin (p^a h)//j3 p k h x.val},x.1.val=0:=(by intro x;have hx:=x.2;unfold j3 at hx;rcases hx with (h' | ⟨e1,e2,_⟩ | h0);(· exact absurd h' h1);(· exact (h2 ⟨e1,e2⟩).elim);· exact h0);have hf:Z8 (λ_:{x:Fin (p^a h)//j3 p k h x.val}=> ()):=by intro x y _;apply Zu;apply YL;rw[h0 x,h0 y]
     calc ZB {x:Fin (p^a h)//j3 p k h x.val}≤ZB Unit:=
           Yy _ hf
       _=1:=Nat.card_unique
lemma D4:ZB {B:kd p c r a//nP p a B}≤p^(∑ k,∑ h,A5 a k h):=by
 have e1:{B:kd p c r a//nP p a B}≃((k:aR c r)→{row:(h:aR c r)→Fin (p^a h)//∀ h,j3 p k h (row h).val}):= @Equiv.subtypePiEquivPi (aR c r) (λ_=> (h:aR c r)→Fin (p^a h)) (λk row=> ∀ h,j3 p k h (row h).val);have e2:∀ k:aR c r,{row:(h:aR c r)→Fin (p^a h)//∀ h,j3 p k h (row h).val}≃((h:aR c r)→{x:Fin (p^a h)//j3 p k h x.val}):=(λk=> @Equiv.subtypePiEquivPi (aR c r) (λh=>Fin (p^a h)) (λh x =>j3 p k h x.val));rw[YJ e1,Pa]
 calc ∏ k,ZB {row:(h:aR c r)→Fin (p^a h)//∀ h,j3 p k h (row h).val}
       =∏ k,∏ h,ZB {x:Fin (p^a h)//j3 p k h x.val}:=by refine TQ rfl (λk _=>?_);rw[YJ (e2 k),Pa]
   _≤∏ k,∏ h,p^A5 a k h:=Ud λk _=>Ud λh _=>NR p a k h
   _=p^(∑ k,∑ h,A5 a k h):=by simp only[XB]
lemma aaL:∑ k,∑ h,A5 a k h= o8 a:=by
 unfold o8;rw[TD];refine Zw rfl (λi _=>?_);have hA:∑ h:aR c r,(if i<h.1 then a h else 0)=nT a i:=by rw[TD];unfold nT sL;rw[Xd];refine Zw rfl (λu _=>?_);by_cases hu:i<u;(· simp[hu]);· simp[hu]
 have hB:∀ j:Fin (r i),
     ∑ h:aR c r,(if h.1=i∧h.2.val<j.val then a h - 1 else 0)=
       ∑ v:Fin (r i),(if v.val<j.val then a ⟨i,v⟩ - 1 else 0):=by
   intro j
   rw[TD,Fintype.sum_eq_single i]
   · simp
   · intro u hu;simp[hu]
 have aes:∀ j:Fin (r i),∑ h,A5 a ⟨i,j⟩ h=nT a i+∑ v:Fin (r i),(if v.val<j.val then a ⟨i,v⟩ - 1 else 0):=(by intro j;rw[← hA, ← hB j, ← Xy];rfl);rw[Zw rfl λj _=>aes j,Xy,Y5,Y4,Zz,smul_eq_mul,OD];congr 1;refine Zw rfl (λv _=>?_);rw[← Xd,Y5,smul_eq_mul];congr 1;rw[← Fin.card_Ioi (a:=v)];congr 1;ext j;simp
lemma Bd (ha:∀ k,1≤a k):o8 a≤kv a:=by unfold o8 kv;refine Z9 (λi _=>?_);have hs:∑ v:Fin (r i),(a ⟨i,v⟩ - 1)=sL a i - r i:=(by have h1:∑ v:Fin (r i),(a ⟨i,v⟩ - 1+1)=sL a i:=Zw rfl (λv _=>Vf (ha _));rw[Xy,Y5,Y4,Zz,smul_eq_mul,UH]at h1;omega);have h2:∑ v:Fin (r i),(r i - 1 - v.val)*(a ⟨i,v⟩ - 1)≤∑ v:Fin (r i),(r i - 1)*(a ⟨i,v⟩ - 1):=Z9 (λv _=>Zr (S9 _ _) YD);rw[← OH,hs]at h2;exact TE h2 _
lemma IQ:ZB {B:kd p c r a//nP p a B}≤p^o8 a:=by rw[← aaL];exact D4 p a
end PowerWordCount
section PowerWordGroup
variable {p:ℕ} [hp:Fact p.Prime]
lemma vX {Q:Type u} [Group Q] [Finite Q] (hQ:IsPGroup p Q) {n:ℕ} (y:Fin n→Q) (dV:ZA (ZF y)=⊤) (Ml:∀ v,ZA (y '' {w | w≠v})≠⊤) (e:Fin n→ℕ) (he:(ZR λv=>y v^e v).prod∈frattini Q) (v:Fin n):p∣e v:=by by_contra hv;have j7:(dL Q).ker= frattini Q:=GO hQ;have o5:∏ w,(dL Q) (y w)^e w=1:=(by have h1:(dL Q) (ZR λv=>y v^e v).prod=1:=(by rw[← Zm,j7];exact he);rw[RO,Vv,Oc]at h1;simp only[U9,map_pow]at h1;exact h1);have hM:(dL Q) (y v)^e v∈(ZA (y '' {w | w≠v})).map (dL Q):=(by have h2:(dL Q) (y v)^e v*∏ w∈ZU.erase v,(dL Q) (y w)^e w=1:=(by rw[UC ZU (λw=> (dL Q) (y w)^e w) (Zb v)];exact o5);have h3:∏ w∈ZU.erase v,(dL Q) (y w)^e w∈(ZA (y '' {w | w≠v})).map (dL Q):=(by refine prod_mem (λw hw=>?_);have cI:y w∈y '' {w | w≠v}:=⟨w,Xx hw,rfl⟩;exact pow_mem (Vi (dL Q) (ZD cI)) _);rw[Uv h2];exact inv_mem h3);have adk:(dL Q) (y v)^p=1:=(by rw[← map_pow, ← Zm,j7,ew hQ];exact gG p (y v));have abr :Nat.Coprime (e v) p:=Nat.Coprime.symm ((TK hp.out).mpr hv);have hyM:(dL Q) (y v)∈(ZA (y '' {w | w≠v})).map (dL Q):=(by have e1:(dL Q) (y v)=((dL Q) (y v)^(e v:ℤ))^(Nat.gcdA (e v) p)*((dL Q) (y v)^(p:ℤ))^(Nat.gcdB (e v) p):=(by rw[← TW, ← TW, ← ON, ← OE,Nat.Coprime.gcd_eq_one abr,Rz,zpow_one]);rw[e1];refine mul_mem (OO ?_ _) (OO ?_ _);(· rw[WO];exact hM);· rw[WO];exact one_mem _);obtain ⟨s,hs,hsy⟩:=Zj.mp hyM;have hyK:y v∈ZA (y '' {w | w≠v})⊔frattini Q:=(by have hk:s⁻¹*y v∈frattini Q:=(by rw[← j7,Zm,YP,Wq,hsy,OP]);have qu:y v=s*(s⁻¹*y v):=(by group);rw[qu];exact UE hs hk);have o9:ZA (y '' {w | w≠v})⊔frattini Q=⊤:=(by rw[Yo, ← dV,ZE];rintro _ ⟨w,rfl⟩;by_cases hw:w=v;(· rw[hw];exact hyK);· have cI:y w∈y '' {w | w≠v}:=⟨w,hw,rfl⟩;exact ZK (ZD cI));exact Ml v (eD o9)
lemma zH {H:Type u} [Group H] (N:Subgroup H) [N.Normal] [Finite (H⧸N)] (hQ:IsPGroup p (H⧸N)) {n:ℕ} (x:Fin n→H) (dV:ZA (ZF λv=> (x v:H⧸N))=⊤) (Ml:∀ v,ZA ((λw=> (x w:H⧸N)) '' {w | w≠v})≠⊤) (j:Fin n) (A:ℕ) (hA:1≤A) (b:Fin n→ℕ) (z:H) (hz:z∈N) (m9:x j^p^A=(ZR λv=>x v^b v).prod*z) (v:Fin n):p∣b v:=by refine vX hQ (λv=> (x v:H⧸N)) dV Ml b ?_ v;show (ZR λv=> (x v:H⧸N)^b v).prod∈frattini (H⧸N);have h1:((x j^p^A:H):H⧸N)=(((ZR λv=>x v^b v).prod:H):H⧸N):=(by rw[m9,QuotientGroup.mk_mul,(Yf z).mpr hz,UH]);have h2:(((ZR λv=>x v^b v).prod:H):H⧸N)=(ZR λv=> (x v:H⧸N)^b v).prod:=(by rw[← YY,RO,Vv];simp only[U9,YY,Wg]);rw[← h2, ← h1,Wg,ew hQ];obtain ⟨A',rfl⟩:∃ A',A=A'+1:=⟨A - 1,by omega⟩;rw[show p^(A'+1)=p*p^A' from VG p A',X5];exact pow_mem (gG p _) _
abbrev eW (G:Type u) [Group G] (i:ℕ):Type u:=↥(lcs G i)⧸(lcs G (i+1)).subgroupOf (lcs G i)
structure kN (p:ℕ) {G:Type u} [Group G] {c:ℕ} {r :Fin c→ℕ}
    (a:aR c r→ℕ) (g:aR c r→G) (B:kd p c r a):Prop where
  mem:∀ k,g k∈lcs G k.1
  gen:∀ i:Fin c,ZA (ZF λv:Fin (r i)=> (Z6 (⟨g ⟨i,v⟩,mem ⟨i,v⟩⟩:lcs G i):eW G i))=⊤
  irr :∀ (i:Fin c) (v:Fin (r i)),ZA ((λw:Fin (r i)=> (Z6 (⟨g ⟨i,w⟩,mem ⟨i,w⟩⟩:lcs G i):eW G i)) '' {w | w≠v})≠⊤
  pos:∀ k,1≤a k
  supp:∀ k h,¬ k.1<h.1→¬ (h.1=k.1∧h.2.val<k.2.val)→(B k h).val=0
  pow : ∀ (i:Fin c) (j:Fin (r i)),g ⟨i,j⟩^p^a ⟨i,j⟩=
      (ZR λv:Fin (r i)=>g ⟨i,v⟩^(B ⟨i,j⟩ ⟨i,v⟩).val).prod*
      (ZR λu:Fin c=>if i<u then
        (ZR λv:Fin (r u)=>g ⟨u,v⟩^(B ⟨i,j⟩ ⟨u,v⟩).val).prod else 1).prod
lemma l9 {G:Type u} [Group G] {c:ℕ} {r :Fin c→ℕ} (g:aR c r→G)
    (cI:∀ k,g k∈lcs G k.1) (b:aR c r→ℕ) (i:Fin c):
    (List.ofFn λu:Fin c=>if i<u then
      (ZR λv:Fin (r u)=>g ⟨u,v⟩^b ⟨u,v⟩).prod else 1).prod∈
        lcs G ((i:ℕ)+1):=by
  refine Wb _ λx hx =>?_
  rw[XC]at hx
  obtain ⟨u,rfl⟩:=hx
  dsimp only
  split_ifs with hu
  · refine Wb _ (λy hy=>?_);rw[XC]at hy;obtain ⟨v,rfl⟩:=hy;exact Xm _ (bC (Nat.succ_le_of_lt (hu:(i:ℕ)<u)) (cI ⟨u,v⟩)) _
  · exact Yl _
lemma kN.JM {G:Type u} [Group G] [Finite G] (hG:IsPGroup p G) {c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G} {B:kd p c r a} (hd:kN p a g B) (i:Fin c) (j v:Fin (r i)):p∣(B ⟨i,j⟩ ⟨i,v⟩).val:=by
 have hQ:IsPGroup p (eW G i):=(hG.to_subgroup _).to_quotient _;have f6:=l9 g hd.mem (λh=> (B ⟨i,j⟩ h).val) i
 have L7:(ZR λu:Fin c=>if i<u then
     (ZR λv:Fin (r u)=>g ⟨u,v⟩^(B ⟨i,j⟩ ⟨u,v⟩).val).prod else 1).prod∈
       lcs G i:=bC (XV _) f6
 have hz:(⟨_,L7⟩:lcs G i)∈(lcs G ((i:ℕ)+1)).subgroupOf (lcs G i):=ZT.mpr f6
 have m9:(⟨g ⟨i,j⟩,hd.mem ⟨i,j⟩⟩:lcs G i)^p^a ⟨i,j⟩=
     (ZR λw:Fin (r i)=>
       (⟨g ⟨i,w⟩,hd.mem ⟨i,w⟩⟩:lcs G i)^(B ⟨i,j⟩ ⟨i,w⟩).val).prod*⟨_,L7⟩:=by
   apply (lcs G i).subtype_injective
   rw[YP,map_pow,RO,Vv]
   simp only[U9,map_pow,UF]
   exact hd.pow i j
 exact zH ((lcs G ((i:ℕ)+1)).subgroupOf (lcs G i)) hQ (λw=> (⟨g ⟨i,w⟩,hd.mem ⟨i,w⟩⟩:lcs G i)) (hd.gen i) (hd.irr i) j (a ⟨i,j⟩) (hd.pos _) (λw=> (B ⟨i,j⟩ ⟨i,w⟩).val) _ hz m9 v
lemma kN.abV {G:Type u} [Group G] [Finite G] (hG:IsPGroup p G) {c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G} {B:kd p c r a} (hd:kN p a g B):nP p a B:=by rintro ⟨i,j⟩ ⟨u,v⟩;by_cases h1:i<u;(· exact Y7 h1);by_cases h2:u=i∧v.val<j.val;(· obtain ⟨hu,hv⟩:=h2;subst hu;exact XQ (Y7 ⟨rfl,hv,hd.JM hG _ _ _⟩));· exact XQ (XQ (hd.supp ⟨i,j⟩ ⟨u,v⟩ h1 h2))
def k5 (p c:ℕ) (r :Fin c→ℕ) (a:aR c r→ℕ):Set (kd p c r a):=
  {B | ∃ (G:Type) (_:Group G) (_:Finite G) (g:aR c r→G),
    IsPGroup p G∧kN p a g B}
lemma zQ (c:ℕ) (r :Fin c→ℕ) (a:aR c r→ℕ):(k5 p c r a).ncard≤p^o8 a:=by
 have jo:k5 p c r a⊆{B | nP p a B}:=by rintro B ⟨G,_,_,g,hG,hd⟩;exact hd.abV hG
 calc (k5 p c r a).ncard≤{B | nP p a B}.ncard:=
       Yk jo (Zl _)
   _=ZB {B:kd p c r a//nP p a B}:=(Xt _).symm
   _≤p^o8 a:=IQ p a
lemma KE (c:ℕ) (r :Fin c→ℕ) (a:aR c r→ℕ) (ha:∀ k,1≤a k):(k5 p c r a).ncard≤p^kv a:=(zQ c r a).trans (Zk hp.out.pos (Bd a ha))
lemma yJ {Q:Type u} [Group Q] {n:ℕ} (y:Fin n→Q) (nW:∀ (m:ℕ) (z:Fin m→Q),ZA (ZF z)=⊤→n≤ m) (v:Fin n):ZA (y '' {w | w≠v})≠⊤:=by intro o9;obtain ⟨m,rfl⟩:∃ m,n=m+1:=⟨n - 1,by have:=v.isLt; omega⟩;have hr :ZF (y∘v.succAbove)=y '' {w | w≠v}:=(by rw[WJ,Fin.range_succAbove];ext w;simp);have h:=nW m (y∘v.succAbove) (by rw[hr]; exact o9);omega
lemma j8 {M:Type*} [Monoid M] (n:ℕ):∀ (f:Fin n→M) (i:Fin n),(∀ u,u< i→ f u=1)→(ZR f).prod= f i*(ZR λu=>if i<u then f u else 1).prod:=by
  induction n with
  | zero=>intro f i; exact i.elim0
  | succ n ih=>
    intro f i hf;rcases Fin.eq_zero_or_eq_succ i with (rfl | ⟨i',rfl⟩);· simp[Ut,Fin.succ_pos]
    · simp[Ut,Fin.succ_pos];have hrec:=ih (λu=>f u.succ) i' (λu hu=>hf u.succ (Uz.mpr hu));rw[Ut,S5,hf0,Wn,hrec];conv_rhs=>rw[Ut,S5]
      simp[Uz,Oa]
section Bridge
variable {G:Type u} [Group G] {c:ℕ} {r :Fin c→ℕ}
def cW (g:aR c r→G) (e:aR c r→ℕ) (u:Fin c):G:=(ZR λv:Fin (r u)=>g ⟨u,v⟩^e ⟨u,v⟩).prod
def jw (g:aR c r→G) (e:aR c r→ℕ):G:=(ZR λu:Fin c=>cW g e u).prod
def zX (g:aR c r→G) (i:Fin c) (j:ℕ):Subgroup G:=ZA {x | ∃ v:Fin (r i),v.val<j∧g ⟨i,v⟩=x}⊔lcs G ((i:ℕ)+1)
def E4 (i:Fin c) (j:ℕ) (e:aR c r→ℕ):Prop:=∀ h:aR c r,(h.1< i∨(h.1=i∧j≤h.2.val))→e h=0
structure oa (p:ℕ) (a:aR c r→ℕ) (g:aR c r→G) where
  coord:G→(h:aR c r)→Fin (p^a h)
  uniq:∀ e:(h:aR c r)→Fin (p^a h),coord (jw g λh=> (e h).val)=e
  sub:∀ (i:Fin c) (j:ℕ) (x:G),x∈zX g i j→∃ e:(h:aR c r)→Fin (p^a h),E4 i j (λh=> (e h).val)∧jw g (λh=> (e h).val)=x
lemma oa.qE {p:ℕ} {a:aR c r→ℕ} {g:aR c r→G}
    (nf:oa p a g) (i:Fin c) (j:ℕ) (x:G) (hx:x∈zX g i j):
    E4 i j (λh=> (nf.coord x h).val)∧
      jw g (λh=> (nf.coord x h).val)=x:=by
  obtain ⟨e,he,o5⟩:=nf.sub i j x hx
  have hc:nf.coord x =e:=by rw[← o5];exact nf.uniq e
  rw[hc]
  exact ⟨he,o5⟩
structure aZ (p:ℕ) (a:aR c r→ℕ) (g:aR c r→G) where
  mem:∀ k,g k∈lcs G k.1
  gen:∀ i:Fin c,ZA (ZF λv:Fin (r i)=> (Z6 (⟨g ⟨i,v⟩,mem ⟨i,v⟩⟩:lcs G i):eW G i))=⊤
  minimum:∀ (i:Fin c) (n:ℕ) (y:Fin n→eW G i),ZA (ZF y)=⊤→ r i≤n
  pos:∀ k,1≤a k
  rel:∀ (i:Fin c) (j:Fin (r i)),g ⟨i,j⟩^p^a ⟨i,j⟩∈zX g i j.val
  nf:oa p a g
def aZ.c_ {p:ℕ} {a:aR c r→ℕ} {g:aR c r→G} (S:aZ p a g):kd p c r a:=λk=>S.nf.coord (g k^p^a k)
lemma aZ.Dm {p:ℕ} {a:aR c r→ℕ} {g:aR c r→G}
    (S:aZ p a g):kN p a g S.c_ where
  mem:=S.mem
  gen:=S.gen
  irr :=λi v=>yJ _ (S.minimum i) v
  pos:=S.pos
  supp:=by rintro ⟨i,j⟩ ⟨u,v⟩ h1 h2;have hs:=(S.nf.qE i j.val _ (S.rel i j)).1;refine hs ⟨u,v⟩ ?_;have p8:u≤ i:=not_lt.mp h1;rcases lt_or_eq_of_le p8 with (hu | hu);(· exact Y7 hu);· subst hu;exact XQ ⟨rfl,not_lt.mp λhv=>h2 ⟨rfl,hv⟩⟩
  pow := by
    intro i j;obtain ⟨hs,o5⟩:=S.nf.qE i j.val _ (S.rel i j)
    show g ⟨i,j⟩^p^a ⟨i,j⟩=
      (ZR λv:Fin (r i)=>g ⟨i,v⟩^(S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) ⟨i,v⟩).val).prod*
      (List.ofFn λu:Fin c=>if i<u then
        (ZR λv:Fin (r u)=>
          g ⟨u,v⟩^(S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) ⟨u,v⟩).val).prod else 1).prod
    have hf:∀ u,u< i→ cW g (λh=> (S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) h).val) u=1:=(by intro u hu;unfold cW;refine Xv (λx hx =>?_);rw[XC]at hx;obtain ⟨v,rfl⟩:=hx;have h0:(S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) ⟨u,v⟩).val=0:=hs ⟨u,v⟩ (Y7 hu);show g ⟨u,v⟩^(S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) ⟨u,v⟩).val=1;rw[h0,Y6]);have qu:=j8 _ (λu=>cW g (λh=> (S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) h).val) u) i hf;conv_lhs=>rw[← o5]
    exact qu
end Bridge
lemma aZ.Km {G:Type} [Group G] [Finite G] (hG:IsPGroup p G) {c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G} (S:aZ p a g):S.c_∈k5 p c r a:=⟨G,inferInstance,inferInstance,g,hG,S.Dm⟩
end PowerWordGroup
end OMA.SimsLite
namespace OMA.SimsLite
section DataCount
abbrev n7 (k n:ℕ):Type:={a:Fin k→Fin (n+1)//(∀ i,0< (a i).val)∧∑ i,(a i).val=n}
def n7.toComp {k n:ℕ} (a:n7 k n):Composition n where
  blocks:=ZR (λi=> (a.1 i).val)
  blocks_pos:=by intro x hx;rw[List.mem_ofFn]at hx;obtain ⟨i,rfl⟩:=hx;exact a.2.1 i
  blocks_sum:=by rw[List.sum_ofFn];exact a.2.2
lemma n7.pD (k n:ℕ):Z8 (@n7.toComp k n):=by intro a b h;have h2:ZR (λi=> (a.1 i).val)=ZR (λi=> (b.1 i).val):= congrArg RH h;have h3:=Pd h2;apply Zu;funext i;exact YL (congrFun h3 i)
lemma zC (k n:ℕ):Zq (n7 k n)≤2^(n - 1):=(Tz _ (n7.pD k n)).trans_eq (composition_card n)
abbrev fG (m c:ℕ):Type:={r :Fin c→Fin (m+1)//(∀ i,0< (r i).val)∧∑ i,(r i).val≤ m}
def fG.toComp {m c:ℕ} (r :fG m c):Composition (m+1) where
  blocks:=ZR (λi=> (r.1 i).val) ++[m+1 - ∑ i,(r.1 i).val]
  blocks_pos:=by intro x hx;rw[List.mem_append,List.mem_ofFn,List.mem_singleton]at hx;rcases hx with (⟨i,rfl⟩ | rfl);(· exact r.2.1 i);· have:=r.2.2;omega
  blocks_sum:=by rw[List.sum_append,List.sum_ofFn,List.sum_singleton];have:=r.2.2;omega
lemma fG.pD (m c:ℕ):Z8 (@fG.toComp m c):=by intro a b h;have h2:ZR (λi=> (a.1 i).val) ++[m+1 - ∑ i,(a.1 i).val]=ZR (λi=> (b.1 i).val) ++[m+1 - ∑ i,(b.1 i).val]:= congrArg RH h;have h3:ZR (λi=> (a.1 i).val)=ZR (λi=> (b.1 i).val):=List.append_inj_left' h2 (by simp);have h4:=Pd h3;apply Zu;funext i;exact YL (congrFun h4 i)
lemma Iw (m c:ℕ):Zq (fG m c)≤2^m:=by have h:=Tz _ (fG.pD m c);rw[composition_card,XI]at h;exact h
def fG.tot {m c:ℕ} (r :fG m c):ℕ:=∑ i,(r.1 i).val
def fG.r2 {m c:ℕ} (r :fG m c):ℕ:=∑ i∈ZU.filter (λi:Fin c=>i.val=1),(r.1 i).val
def fG.r3 {m c:ℕ} (r :fG m c):ℕ:=∑ i∈ZU.filter (λi:Fin c=>2≤ i.val),(r.1 i).val
lemma fG.Mc {m c:ℕ} (r :fG m c):r.r2+r.r3≤ m:=by have Jr :Disjoint (ZU.filter (λi:Fin c=>i.val=1)) (ZU.filter (λi:Fin c=>2≤ i.val)):=(by rw[Finset.disjoint_filter];intro i _ h1 h2;omega);unfold fG.r2 fG.r3;rw[← Finset.sum_union Jr];exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans r.2.2
lemma qU {ι:Type*} [Fintype ι] (f:ι→ℕ) (A B:ℕ) (hA:Zq ι≤A) (hB:∀ i,f i≤B):∑ i,f i≤A*B:=by
 calc ∑ i,f i≤∑ _i:ι,B:=Z9 (λi _=>hB i)
   _=Zq ι*B:=by simp
   _≤A*B:=Zr hA YD
abbrev Kz (m s r₂ R₃:ℕ):Type:=(Fin r₂→Fin (s - 1))×(Fin R₃→Fin m×Fin m)
lemma Md (m s r₂ R₃:ℕ):Zq (Kz m s r₂ R₃)=(s - 1)^r₂*(m*m)^R₃:=by simp only[TI,Fintype.card_fun,Zz]
lemma IU (m s r₂ R₃:ℕ) (hs:s≤ m+1) (hr :r₂+R₃≤ m):Zq (Kz m s r₂ R₃)≤ m^(2*m):=by rw[Md];rcases Yj m with (rfl | hm);(· have h1:r₂=0:=(by omega);have h2:R₃=0:=(by omega);subst h1;subst h2;simp);· have h1:r₂=0:=by omega
lemma FO (R m:ℕ):Zq (n7 R m)≤2^(m - 1):=zC R m
abbrev a9 (m:ℕ):Type:=Σ c:Fin (m+1),Σ s:Fin (m+1),Σ r :fG m c.val,n7 (s.val - 1) r.r2×Kz m s.val r.r2 r.r3×n7 r.tot m
lemma GZ (m:ℕ):
    Zq (a9 m)≤
      (m+1)*((m+1)*(2^m*(2^(m - 1)*(m^(2*m)*2^(m - 1))))):=by
 rw[U4]
 refine qU _ _ _ (by simp) (λc=>?_)
 rw[U4]
 refine qU _ _ _ (by simp) (λs=>?_)
 rw[U4]
 refine qU _ _ _ (Iw m c.val) (λr=>?_)
 have hr :=r.Mc
 rw[TI,TI]
 refine Zr ?_ (Zr ?_ ?_)
 · exact (zC _ _).trans (Zk (by norm_num) (by omega))
 · exact (zC _ _).trans (Zk (by norm_num) (by omega))
 · exact FO r.tot m
lemma BX (m:ℕ) (hm:1≤ m):Zq (a9 m)≤(m+1)^(5*m+2):=by
 refine (GZ m).trans ?_;have h1:2^(m - 1)≤2^m:=Zk (by norm_num) (S9 m 1);have h2:m^(2*m)≤(m+1)^(2*m):=XR (XV m) _
 have h8:(8:ℕ)≤(m+1)^3:=by
  calc (8:ℕ)=2^3:=by norm_num
    _≤(m+1)^3:=XR (by omega) 3
 have h3:2^m*2^m*2^m≤(m+1)^(3*m):=by
  calc 2^m*2^m*2^m=(2*2*2)^m:=by rw[mul_pow,mul_pow]
    _=8^m:=by norm_num
    _≤((m+1)^3)^m:=XR h8 m
    _=(m+1)^(3*m):=by rw[← X5]
 calc (m+1)*((m+1)*(2^m*(2^(m - 1)*(m^(2*m)*2^(m - 1)))))
     ≤(m+1)*((m+1)*(2^m*(2^m*((m+1)^(2*m)*2^m)))):=Zr YD (Zr YD (Zr YD (Zr h1 (Zr h2 h1))))
   _=(m+1)^2*(2^m*2^m*2^m)*(m+1)^(2*m):=by ring
   _≤(m+1)^2*(m+1)^(3*m)*(m+1)^(2*m):=Zr (Zr YD h3) YD
   _=(m+1)^(5*m+2):=by ring
end DataCount
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section ListProd
lemma tK {D:Type u} [Group D]:∀ (n:ℕ) (f:Fin n→D),
    sprod n f=(ZR f).prod
  | 0,f=>by show (1:D)=(ZR f).prod;rw[S6,List.prod_nil]
  | n+1,f=>by show f 0*sprod n (λi=>f i.succ)=_;rw[tK n,Ut,S5]
lemma J8 {D:Type u} {n n':ℕ} (h:n=n') (F:ℕ→D):ZR (λt:Fin n=>F t.val)=ZR (λt:Fin n'=>F t.val):=by subst h;rfl
lemma z5 {D:Type u} [Monoid D] (r :ℕ→ℕ) (F:ℕ→D):∀ c:ℕ,
    (List.ofFn λt:Fin (aD r c)=>F t.val).prod=(ZR λi:Fin c=> (ZR λv:Fin (r i.val)=>F (aD r i.val+v.val)).prod).prod
  | 0=>by show (ZR λt:Fin 0=>F t.val).prod=(ZR λi:Fin 0=> (ZR λv:Fin (r i.val)=>F (aD r i.val+v.val)).prod).prod;rw[S6,S6]
  | c + 1 =>by
    have hL:(ZR λt:Fin (aD r c+r c)=>F t.val)=
        (ZR λt:Fin (aD r c)=>F t.val) ++
          (ZR λv:Fin (r c)=>F (aD r c+v.val)):=by
      rw[List.ofFn_add]<;>rfl
    have hR:(ZR λi:Fin (c+1)=>
        (ZR λv:Fin (r i.val)=>F (aD r i.val+v.val)).prod)=
        (ZR λi:Fin c=>
          (ZR λv:Fin (r i.val)=>F (aD r i.val+v.val)).prod) ++
          [(ZR λv:Fin (r c)=>F (aD r c+v.val)).prod]:=by
      rw[List.ofFn_add]<;>rfl
    show (ZR λt:Fin (aD r c+r c)=>F t.val).prod=_;rw[hL,hR,OI,OI,z5 r F c,List.prod_singleton]
def r7 {D:Type u} [One D] {n:ℕ} (f:Fin n→D) (k:ℕ):D:=
  if h:k<n then f ⟨k,h⟩ else 1
lemma Da {D:Type u} [One D] {n:ℕ} (f:Fin n→D) (t:Fin n):r7 f t.val= f t:=by unfold r7;exact dif_pos t.isLt
end ListProd
section LayerQuot
variable {G:Type u} [Group G]
lemma zD (i:ℕ) {N:ℕ} (x:Fin N→G) (hx:∀ v,x v∈lcs G i)
    (h:lcs G i≤ZA (ZF x)⊔lcs G (i+1)):
    ZA (ZF λv=>
      (Z6 (⟨x v,hx v⟩:lcs G i):eW G i))=⊤:=by
  set Y:=ZA (ZF λv=> (Z6 (⟨x v,hx v⟩:lcs G i):eW G i)) with hY
  have hK:lcs G i≤(Y.comap (ZG ((lcs G (i+1)).subgroupOf (lcs G i)))).map (lcs G i).subtype:=by refine h.trans (sup_le ?_ ?_);(· rw[ZE];rintro _ ⟨v,rfl⟩;exact ⟨⟨x v,hx v⟩,ZD ⟨v,rfl⟩,rfl⟩);· intro z hz;have K9:z∈lcs G i:=bC (XV i) hz;refine ⟨⟨z,K9⟩,?_,rfl⟩;show ZG ((lcs G (i+1)).subgroupOf (lcs G i)) ⟨z,K9⟩∈Y;have h1:ZG ((lcs G (i+1)).subgroupOf (lcs G i)) ⟨z,K9⟩=1:=(Yf _).mpr (ZT.mpr hz);rw[h1];exact Y.one_mem
  rw[Yo]
  rintro q -
  obtain ⟨z,rfl⟩:=Z3 q
  obtain ⟨z',K9,hzz⟩:=hK z.2
  have hz2:z'=z:=Zu hzz
  rw[hz2]at K9
  exact K9
lemma tW (i:ℕ) {N:ℕ} (x:Fin N→lcs G i) (h:ZA (ZF λv=> (Z6 (x v):eW G i))=⊤):lcs G i≤ZA (ZF λv=> (x v:G))⊔lcs G (i+1):=by
  intro z hz;set M:=ZA (ZF λv=> (x v:G))⊔lcs G (i+1) with hM
  have cO:ZA (ZF λv=> (Z6 (x v):eW G i))≤
      (M.subgroupOf (lcs G i)).map
        (ZG ((lcs G (i+1)).subgroupOf (lcs G i))):=by
    rw[ZE]
    rintro _ ⟨v,rfl⟩
    exact ⟨x v,ZT.mpr (ZK (ZD ⟨v,rfl⟩)),rfl⟩
  rw[h]at cO;obtain ⟨z',K9,hzz⟩:= cO (ZO (Z6 (⟨z,hz⟩:lcs G i):eW G i));have aeF:(Z6 z':eW G i)=Z6 ⟨z,hz⟩:=hzz;have h2:z'⁻¹*⟨z,hz⟩∈(lcs G (i+1)).subgroupOf (lcs G i):=WX.mp aeF;have jK:((z'⁻¹*⟨z,hz⟩:lcs G i):G)∈lcs G (i+1):=ZT.mp h2;have aeo:(z':G)∈M:=ZT.mp K9;have h3:z=(z':G)*((z'⁻¹*⟨z,hz⟩:lcs G i):G):=(by simp);rw[h3];exact M.mul_mem aeo (ZL jK)
lemma LX [Finite G] {p:ℕ} (hp:p.Prime) (i R:ℕ) (dS:p^R*ZB (dC p G i)=ZB (lcs G i)) (N:ℕ) (y:Fin N→eW G i) (hy:ZA (ZF y)=⊤):R≤N:=by choose x hx using (λv=>Z3 (y v));have H_:ZA (ZF λv=> (Z6 (x v):eW G i))=⊤:=(by have e:(λv=> (Z6 (x v):eW G i))=y:= funext hx;rw[e];exact hy);have h1:=tW i x H_;have hxN:∀ j,r7 (λv=> (x v:G)) j∈lcs G i:=(by intro j;unfold r7;split_ifs;(· exact (x _).2);· exact one_mem _);have vW:ZF (λv=> (x v:G))⊆r7 (λv=> (x v:G)) '' ZH N:=(by rintro _ ⟨v,rfl⟩;exact ⟨v.val,v.isLt,Da _ v⟩);have h2:lcs G i≤ZA (r7 (λv=> (x v:G)) '' ZH N)⊔dC p G i:=h1.trans (sup_le_sup (ZS vW) (dG p i));have hN:∀ j,(ZA (r7 (λv=> (x v:G)) '' ZH j)⊔dC p G i).Normal:=(λj=>jT p i _ (by rintro _ ⟨k, -,rfl⟩; exact hxN k));have h3:=lA hp.pos (dC p G i) (r7 (λv=> (x v:G))) hN (λj=>qg p i _ (hxN j)) N;have h4:ZB (lcs G i)≤p^N*ZB (dC p G i):=(YG h2).trans h3;have h5:0<ZB (dC p G i):=Xi;rw[← dS]at h4;have h6:p^R≤p^N:=Nat.le_of_mul_le_mul_right h4 h5;by_contra hRN;have e3:p^(N+1)≤p^R:=Zk hp.pos (by omega);have e1:p^(N+1)=p^N*p:=Xr p N;have e2:p^N*2≤p^N*p:=VR _ hp.two_le;have e4:0<p^N:=XD hp.pos N;rw[e1]at e3;linarith
end LayerQuot
section Reindex
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
abbrev mK (r :ℕ→ℕ) (c:ℕ):Fin c→ℕ:=λi=>r i.val
lemma Nt {n:ℕ} (r :ℕ→ℕ) {c:ℕ} (hn:n=aD r c) (i:Fin c) (v:Fin (r i.val)):aD r i.val+v.val<n:=by have h1:=g5 r (show i.val+1≤ c from i.isLt);rw[dM]at h1;have h2:=v.isLt;omega
def Bm {n:ℕ} (r :ℕ→ℕ) {c:ℕ} (hn:n=aD r c) (k:aR c (mK r c)):Fin n:=⟨aD r k.1.val+k.2.val,Nt r hn k.1 k.2⟩
lemma aE.Gd (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (k:aR c (mK r c)):d.lv (Bm r hn k)=k.1.val:=(hS.fD (Bm r hn k) k.1.val).mpr ⟨W5 _ _,VN k.2.isLt _⟩
lemma aE.JE (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (t:Fin d.n):d.lv t<c:=by by_contra h;have h1:=g5 r (not_lt.mp h);have h2:=((hS.fD t (d.lv t)).mp rfl).1;have h3:=t.isLt;omega
lemma aE.aat (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c):Z8 (Bm r hn):=by rintro ⟨i,v⟩ ⟨i',v'⟩ h;have e1:d.lv (Bm r hn ⟨i,v⟩)=i.val:=hS.Gd hn ⟨i,v⟩;have e2:d.lv (Bm r hn ⟨i',v'⟩)=i'.val:=hS.Gd hn ⟨i',v'⟩;rw[h]at e1;have h1:i=i':=YL (e1.symm.trans e2);subst h1;have h3:aD r i.val+v.val=aD r i.val+v'.val:= congrArg Ty h;have h2:v=v':=YL (by omega);subst h2;rfl
lemma aE.Qt (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c):Zn (Bm r hn):=by
 intro t;obtain ⟨h1,h2⟩:=(hS.fD t (d.lv t)).mp rfl
 refine ⟨⟨⟨d.lv t,hS.JE hn t⟩,⟨t.val - aD r (d.lv t),
   show t.val - aD r (d.lv t)< r (d.lv t) by omega⟩⟩,?_⟩
 apply YL;show aD r (d.lv t)+(t.val - aD r (d.lv t))=t.val;omega
noncomputable def aE.aV (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c):aR c (mK r c)≃Fin d.n:=Pq (Bm r hn) ⟨hS.aat hn,hS.Qt hn⟩
lemma aE.j6 (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (k:aR c (mK r c)):d.lv (hS.aV hn k)=k.1.val:=hS.Gd hn k
lemma aE.oY (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (k:aR c (mK r c)):(hS.aV hn k).val=aD r k.1.val+k.2.val:=rfl
lemma aE.J_ (hS:aE p u d X r) (t:Fin d.n):X t∈lcs G (d.lv t):= oA d hS.valid.toqA X hS.e7.FL t
lemma aE.acR (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (k:aR c (mK r c)):X (hS.aV hn k)∈lcs G k.1:=by have h:=hS.J_ (hS.aV hn k);rwa[hS.j6 hn k]at h
lemma aE.x5 (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (e:aR c (mK r c)→ℕ):jw (λk=>X (hS.aV hn k)) e=gJ X (λt=>e ((hS.aV hn).symm t)):=by
  have h1:gJ X (λt=>e ((hS.aV hn).symm t))=
      (ZR λt:Fin d.n=>
        r7 (λt=>X t^e ((hS.aV hn).symm t)) t.val).prod:=by
    unfold gJ
    rw[tK]
    simp only[Da]
  have key:∀ (i:Fin c) (v:Fin (r i.val)),
      r7 (λt=>X t^e ((hS.aV hn).symm t)) (aD r i.val+v.val)=
        X (hS.aV hn ⟨i,v⟩)^e ⟨i,v⟩:=by
    intro i v
    have h:=Da (λt=>X t^e ((hS.aV hn).symm t)) (hS.aV hn ⟨i,v⟩)
    refine h.trans ?_
    show X (hS.aV hn ⟨i,v⟩)^e ((hS.aV hn).symm (hS.aV hn ⟨i,v⟩))=_
    rw[UB]
  rw[h1,J8 hn,z5 r _ c];unfold jw cW;simp only[key]
lemma aE.IL (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (i:Fin c) (j:ℕ):
    ZA (X '' jv d i.val (aD r i.val+j))≤
      zX (λk=>X (hS.aV hn k)) i j:=by
  rw[ZE]
  rintro _ ⟨t,ht,rfl⟩
  rcases (dW d).mp ht with h | ⟨h1,h2⟩
  · exact ZL (bC (show i.val+1≤d.lv t by omega) (hS.J_ t))
  · exact ZL (bC (show i.val+1≤d.lv t by omega) (hS.J_ t));apply ZD;obtain ⟨⟨i',v'⟩,rfl⟩:=(hS.aV hn).surjective t;have hk:d.lv (hS.aV hn ⟨i',v'⟩)=i'.val:=hS.j6 hn _;have hii:i'=i:=YL (by omega);subst hii;have h3:aD r i'.val+v'.val<aD r i'.val+j:=h2;exact ⟨v',by omega,rfl⟩
lemma aE.aaB (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (i:Fin c) (j:ℕ):
    zX (λk=>X (hS.aV hn k)) i j≤
      ZA (X '' jv d i.val (aD r i.val+j)):=by
  refine sup_le ?_ ?_
  · rw[ZE];rintro _ ⟨v,hv,rfl⟩;apply ZD;refine ⟨hS.aV hn ⟨i,v⟩,?_,rfl⟩;refine (dW d).mpr (XQ ⟨(hS.j6 hn ⟨i,v⟩).symm,?_⟩);show aD r i.val+v.val<aD r i.val+j;omega
  · refine (hS.JL (i.val+1) (by omega)).trans (ZS ?_);rintro _ ⟨t,ht,rfl⟩;have iQ:i.val+1≤d.lv t:=ht;exact ⟨t,(dW d).mpr (Y7 (by omega)),rfl⟩
noncomputable def aE.toNF (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c):
    oa p (λk=>d.a (hS.aV hn k)) (λk=>X (hS.aV hn k)) where
  coord x h:=⟨XP (hS.kW x) (hS.aV hn h),(Ym (hS.kW x)).1 _⟩
  uniq e:=by funext h;apply YL;obtain ⟨hb,hx⟩:=Ym (hS.kW (jw (λk=>X (hS.aV hn k)) λh=> (e h).val));have GK:∀ t,(e ((hS.aV hn).symm t)).val<p^d.a t:=(by intro t;have h0:=(e ((hS.aV hn).symm t)).isLt;simpa only[Rb] using h0);have h2:=hS.tj _ (λt=> (e ((hS.aV hn).symm t)).val) hb GK (hx.symm.trans (hS.x5 hn _));show XP (hS.kW (jw (λk=>X (hS.aV hn k)) λh=> (e h).val)) (hS.aV hn h)=(e h).val;rw[h2];show (e ((hS.aV hn).symm (hS.aV hn h))).val=(e h).val;rw[UB]
  sub:=by intro i j x hx;obtain ⟨e0,L8,hbd,kJ⟩:=hS.aap i.val (aD r i.val+j) x (hS.aaB hn i j hx);refine ⟨λh=> ⟨e0 (hS.aV hn h),hbd (hS.aV hn h)⟩,?_,?_⟩;(· rintro ⟨i',v'⟩ hh;show e0 (hS.aV hn ⟨i',v'⟩)=0;by_contra d6;have hm:=(dW d).mp (L8 _ d6);have hk:d.lv (hS.aV hn ⟨i',v'⟩)=i'.val:=hS.j6 hn _;have hv:(hS.aV hn ⟨i',v'⟩).val=aD r i'.val+v'.val:=rfl;rcases hh with (h1 | ⟨h1,h2⟩);(· have p8:i'.val< i.val:=h1;omega);· have p8:i'=i:=h1;subst p8;have jK:j≤v'.val:=h2;omega);· rw[hS.x5 hn,kJ];refine congrArg (gJ X) (funext λt=>?_);show e0 (hS.aV hn ((hS.aV hn).symm t))=e0 t;rw[Rb]
noncomputable def aE.toaZ [Finite G] (hp:p.Prime) (hS:aE p u d X r)
    {c:ℕ} (hn:d.n=aD r c):
    aZ p (λk=>d.a (hS.aV hn k)) (λk=>X (hS.aV hn k)) where
  mem:=hS.acR hn
  gen:=by intro i;refine zD i.val (λv=>X (hS.aV hn ⟨i,v⟩)) (λv=>hS.acR hn ⟨i,v⟩) ?_;refine (hS.xG i.val).trans (sup_le_sup_right (ZS ?_) _);rintro _ ⟨t,ht,rfl⟩;obtain ⟨⟨i',v'⟩,rfl⟩:=(hS.aV hn).surjective t;have hk:d.lv (hS.aV hn ⟨i',v'⟩)=i'.val:=hS.j6 hn _;have iQ:d.lv (hS.aV hn ⟨i',v'⟩)=i.val:=ht;have hii:i'=i:=YL (by omega);subst hii;exact ⟨v',rfl⟩
  minimum:=λi N y hy=>LX hp i.val (r i.val) (hS.k7 i.val) N y hy
  pos:=λk=>hS.a_pos _
  rel:=by intro i j;show X (hS.aV hn ⟨i,j⟩)^p^d.a (hS.aV hn ⟨i,j⟩)∈_;rw[hS.e7.pow (hS.aV hn ⟨i,j⟩)];refine hS.IL hn i j.val (vI X _ _ λt ht=>?_);have hpr :=hS.valid.HR _ t ht;have hk:d.lv (hS.aV hn ⟨i,j⟩)=i.val:=hS.j6 hn _;have hv:(hS.aV hn ⟨i,j⟩).val=aD r i.val+j.val:=rfl;unfold aO.prec at hpr;refine (dW d).mpr ?_;omega
  nf:=hS.toNF hn
end Reindex
section NatLemmas
lemma Oz (r :ℕ→ℕ):∀ c,(∀ w<c,1≤ r w)→ c≤aD r c
  | 0,_=>Zv _
  | c+1,h=>by have h1:= Oz r c (λw hw=>h w (by omega));have h2:=h c (by omega);rw[dM];omega
lemma kZ {r r':ℕ→ℕ} {c:ℕ} (h:∀ w<c,r w=r' w):
    ∀ w≤ c,aD r w=aD r' w
  | 0,_=>rfl
  | w+1,hw=>by rw[dM,dM,kZ h w (by omega),h w (by omega)]
lemma nJ (r :ℕ→ℕ):∀ c,∑ i:Fin c,r i.val=aD r c
  | 0=>by rw[OJ];rfl
  | c+1=>by rw[PL];simp only[OW,Fin.val_last];rw[nJ r c,dM]
lemma w8 (r :ℕ→ℕ) (k:ℕ):∀ c,k≤ c→
    ∑ i:Fin c,(if k≤ i.val then r i.val else 0)=aD r c - aD r k
  | 0,hk=>by rw[OJ];have Bv:k=0:=(by omega);subst Bv;rfl
  | c+1,hk=>by rcases XU k (c+1) with (f5 | Eo);(· rw[PL];simp only[OW,Fin.val_last];rw[w8 r k c (by omega),if_pos (show k≤ c by omega),dM];have:=g5 r (show k≤ c by omega);omega);· rw[PL];subst lK;have hz:∀ i:Fin (c+1),(if c+1≤ i.val then r i.val else 0)=0:=(λi=>if_neg (by have:=i.isLt; omega));rw[Finset.sum_eq_zero (λi _=>hz i),Nat.sub_self]
lemma jQ (f:ℕ→ℕ) (R:ℕ) (hf:∀ i j,i≤j→j<R→ f i≤f j) (k j:ℕ) (hj:j<R):f j<k↔j< ((ZM R).filter (λi=>f i<k)).card:=by constructor;(· intro h;have jo:ZM (j+1)⊆(ZM R).filter (λi=>f i<k):=(by intro i hi;rw[Zt]at hi;rw[ZI,Zt];exact ⟨by omega,VT (hf i j (by omega) hj) h⟩);have h1:=VB jo;rw[Xf]at h1;omega);· intro h;by_contra hk;have lK:k≤f j:=not_lt.mp hk;have jo:(ZM R).filter (λi=>f i<k)⊆ZM j:=(by intro i hi;rw[ZI,Zt]at hi;rw[Zt];by_contra hij;have h2:=hf j i (by omega) hi.1;omega);have h1:=VB jo;rw[Xf]at h1;omega
lemma p9 (f:ℕ→ℕ) (R k:ℕ):
    ((ZM R).filter (λi=>f i<k)).card=
      ∑ b∈ZM k,((ZM R).filter (λi=>f i=b)).card:=by
  have n9:∀ i∈(ZM R).filter (λi=>f i<k),f i∈ZM k:=by intro i hi;rw[ZI]at hi;exact Zt.mpr hi.2
  rw[Wd n9]
  refine Zw rfl λb hb=>?_
  rw[Finset.filter_filter]
  congr 1
  apply R6
  intro i _
  rw[Zt]at hb
  constructor
  · rintro ⟨-,h⟩;exact h
  · intro h;exact ⟨by omega,h⟩
lemma vP (f g:ℕ→ℕ) (R:ℕ) (hf:∀ i j,i≤j→j<R→ f i≤f j) (hg:∀ i j,i≤j→j<R→ g i≤g j) (o_:∀ k,((ZM R).filter (λi=>f i=k)).card=((ZM R).filter (λi=>g i=k)).card) (j:ℕ) (hj:j<R):f j=g j:=by have hA:∀ k,((ZM R).filter (λi=>f i<k)).card=((ZM R).filter (λi=>g i<k)).card:=(by intro k;rw[p9,p9];exact Zw rfl λb _=>o_ b);have h1:=(jQ f R hf (f j+1) j hj).mp (XZ _);rw[hA]at h1;have p8:=(jQ g R hg (f j+1) j hj).mpr h1;have h2:=(jQ g R hg (g j+1) j hj).mp (XZ _);rw[← hA]at h2;have jK:=(jQ f R hf (g j+1) j hj).mpr h2;omega
end NatLemmas
section DataBridge
instance Mr (d:aO) (t k:Fin d.n):Decidable (d.q8 t k):=by unfold aO.q8;infer_instance
def aO.normalize (d:aO):aO where
  n:=d.n
  s:=d.s
  lv:=d.lv
  df:=λt=>if 1≤d.lv t then d.df t else (t,t)
  a:=d.a
  b:=d.b
  c:=λt k v=>if d.q8 t k then d.c t k v else 0
lemma aO.F7 {d:aO} (hd:d.Valid) (t k v:Fin d.n) (h:(if d.q8 t k then d.c t k v else 0)≠0):d.lv t<d.lv v:=by split_ifs at h with hr;(· exact hd.zz t k v h);· exact absurd rfl h
lemma aO.I9 {d:aO} (hd:d.Valid):d.normalize.Valid where
  mono:=hd.mono
  y9:=hd.y9
  core:=hd.core
  xB:=λt ht=>by have e:d.normalize.df t=d.df t:=if_pos ht;rw[e];exact hd.xB t ht
  kS:=λt ht=>by have e:d.normalize.df t=d.df t:=if_pos ht;rw[e];exact hd.kS t ht
  o3:=λt ht=>by have iQ:d.lv t=1:=ht;have e:d.normalize.df t=d.df t:=if_pos (show 1≤d.lv t by omega);rw[e];exact hd.o3 t ht
  HR:=hd.HR
  zz:=λt k v h=>aO.F7 hd t k v h
lemma aO.tD {G:Type u} [Group G] {p:ℕ} {d:aO}
    {X:Fin d.n→G} (h:iz p d X):iz p d.normalize X where
  card:=h.card
  gen:=h.gen
  FL:=λt ht=>by have e:d.normalize.df t=d.df t:=if_pos ht;rw[e];exact h.FL t ht
  pow:=h.pow
  DQ:=λt k ht hk Nh=>by have hrec:d.q8 t k:=Y7 ⟨ht,hk,Nh⟩;have e2:d.normalize.c t k=d.c t k:= funext (λv=>if_pos hrec);rw[e2];exact h.DQ t k ht hk Nh
  HW:=λt k ht hk=>by have iQ:d.lv t=1:=ht;have e:d.normalize.df t=d.df t:=if_pos (show 1≤d.lv t by omega);rw[e]at hk;have hrec:d.q8 t k:=XQ (Y7 ⟨ht,hk⟩);have e2:d.normalize.c t k=d.c t k:= funext (λv=>if_pos hrec);rw[e2];exact h.HW t k ht hk
  GD:=λt k ht hk=>by have hrec:d.q8 t k:=XQ (XQ ⟨ht,hk⟩);have e2:d.normalize.c t k=d.c t k:= funext (λv=>if_pos hrec);rw[e2];exact h.GD t k ht hk
lemma aO.normalize_eq {d1 d2:aO} (hn:d1.n=d2.n) (hs:d1.s=d2.s) (jV:∀ i (h1:i<d1.n) (h2:i<d2.n),d1.lv ⟨i,h1⟩=d2.lv ⟨i,h2⟩) (lO:∀ i (h1:i<d1.n) (h2:i<d2.n),1≤d1.lv ⟨i,h1⟩→(d1.df ⟨i,h1⟩).1.val=(d2.df ⟨i,h2⟩).1.val∧(d1.df ⟨i,h1⟩).2.val=(d2.df ⟨i,h2⟩).2.val) (ha:∀ i (h1:i<d1.n) (h2:i<d2.n),d1.a ⟨i,h1⟩=d2.a ⟨i,h2⟩) (hb:∀ i j (h1:i<d1.n) (p8:j<d1.n) (h2:i<d2.n) (jK:j<d2.n),d1.b ⟨i,h1⟩ ⟨j,p8⟩=d2.b ⟨i,h2⟩ ⟨j,jK⟩) (hc:∀ i j k (h1:i<d1.n) (p8:j<d1.n) (abt:k<d1.n) (h2:i<d2.n) (jK:j<d2.n) (abq:k<d2.n),(if d1.q8 ⟨i,h1⟩ ⟨j,p8⟩ then d1.c ⟨i,h1⟩ ⟨j,p8⟩ ⟨k,abt⟩ else 0)=(if d2.q8 ⟨i,h2⟩ ⟨j,jK⟩ then d2.c ⟨i,h2⟩ ⟨j,jK⟩ ⟨k,abq⟩ else 0)):d1.normalize=d2.normalize:=by
  obtain ⟨n1,s1,lv1,df1,a1,b1,c1⟩:=d1;obtain ⟨n2,s2,lv2,df2,a2,b2,c2⟩:=d2;have hn':n1=n2:=hn;subst hn';have hs':s1=s2:=hs;subst hs';have elv:lv1=lv2:= funext (λt=>jV t.val t.isLt t.isLt);subst elv;have ea:a1=a2:= funext (λt=>ha t.val t.isLt t.isLt);subst ea;have eb:b1=b2:= funext (λt=>funext λk=>hb t.val k.val t.isLt k.isLt t.isLt k.isLt);subst eb;have edf:(λt=>if 1≤lv1 t then df1 t else (t,t))=(λt=>if 1≤lv1 t then df2 t else (t,t)):=by funext t;by_cases h:1≤lv1 t;(· rw[if_pos h,if_pos h];have h':=lO t.val t.isLt t.isLt h;exact V7 (YL h'.1) (YL h'.2));· rw[if_neg h,if_neg h]
  have ec:(λt k v=>if aO.q8 ⟨n1,s1,lv1,df1,a1,b1,c1⟩ t k then c1 t k v
      else 0)=(λt k v=>if aO.q8 ⟨n1,s1,lv1,df2,a1,b1,c2⟩ t k then c2 t k v
      else 0):=by
    funext t k v
    exact hc t.val k.val v.val t.isLt k.isLt v.isLt t.isLt k.isLt v.isLt
  show aO.mk n1 s1 lv1 (λt=>if 1≤lv1 t then df1 t else (t,t)) a1 b1 (λt k v=>if aO.q8 ⟨n1,s1,lv1,df1,a1,b1,c1⟩ t k then c1 t k v else 0)=aO.mk n1 s1 lv1 (λt=>if 1≤lv1 t then df2 t else (t,t)) a1 b1 (λt k v=>if aO.q8 ⟨n1,s1,lv1,df2,a1,b1,c2⟩ t k then c2 t k v else 0);rw[edf,ec]
lemma NV {G H:Type u} [Group G] [Group H] [Finite G] [Finite H] {p:ℕ} (hp:p.Prime) (D1 D2:aO) (e:D1=D2) (hv:D1.Valid) (Y1:Fin D1.n→G) (Y2:Fin D2.n→H) (k1:iz p D1 Y1) (k2:iz p D2 Y2):Nonempty (G≃*H):=by subst e;exact LJ hp D1 hv Y1 Y2 k1 k2
def b9 (d:aO) (r :ℕ→ℕ) (j:ℕ):ℕ:=
  if h:aD r 1+j<d.n then (d.df ⟨aD r 1+j,h⟩).2.val else 0
def t8 (d:aO) (r :ℕ→ℕ) (j:ℕ):ℕ:=
  if h:aD r 1+j<d.n then (d.df ⟨aD r 1+j,h⟩).1.val else 0
def rO (d:aO) (r :ℕ→ℕ) (j:ℕ):ℕ×ℕ:=
  if h:aD r 2+j<d.n then ((d.df ⟨aD r 2+j,h⟩).1.val,(d.df ⟨aD r 2+j,h⟩).2.val)
  else (0,0)
def lR (d:aO) (j:ℕ):ℕ:=if h:j<d.n then d.a ⟨j,h⟩ else 0
def sO (d:aO) (i j:ℕ):ℕ:=
  if h:i<d.n∧j<d.n then d.b ⟨i,h.1⟩ ⟨j,h.2⟩ else 0
def je (d:aO) (i j k:ℕ):ℕ:=
  if h:i<d.n∧j<d.n∧k<d.n then
    (if d.q8 ⟨i,h.1⟩ ⟨j,h.2.1⟩ then d.c ⟨i,h.1⟩ ⟨j,h.2.1⟩ ⟨k,h.2.2⟩ else 0)
  else 0
def ov (d:aO) (r :ℕ→ℕ) (k:ℕ):ℕ:=((ZM (r 1)).filter (λj=>b9 d r j=k+1)).card
lemma kP (d:aO) (r :ℕ→ℕ) (t:Fin d.n) (j:ℕ) (hj:aD r 1+j=t.val):b9 d r j=(d.df t).2.val:=by have h:aD r 1+j<d.n:=(by have:=t.isLt; omega);unfold b9;rw[dif_pos h];have e:(⟨aD r 1+j,h⟩:Fin d.n)=t:=YL hj;rw[e]
lemma rV (d:aO) (r :ℕ→ℕ) (t:Fin d.n) (j:ℕ) (hj:aD r 1+j=t.val):t8 d r j=(d.df t).1.val:=by have h:aD r 1+j<d.n:=(by have:=t.isLt; omega);unfold t8;rw[dif_pos h];have e:(⟨aD r 1+j,h⟩:Fin d.n)=t:=YL hj;rw[e]
lemma O8 (d:aO) (r :ℕ→ℕ) (t:Fin d.n) (j:ℕ) (hj:aD r 2+j=t.val):rO d r j=((d.df t).1.val,(d.df t).2.val):=by have h:aD r 2+j<d.n:=(by have:=t.isLt; omega);unfold rO;rw[dif_pos h];have e:(⟨aD r 2+j,h⟩:Fin d.n)=t:=YL hj;rw[e]
lemma yZ {d:aO} {m:ℕ} (hsum:∑ t,d.a t=m) (t:Fin d.n):d.a t≤ m:=by rw[← hsum];exact Finset.single_le_sum (f:=d.a) (λt _=>Zv _) (Zb t)
lemma acU {d:aO} {m:ℕ} (hsum:∑ t,d.a t=m) (j:ℕ):lR d j≤ m:=by unfold lR;split_ifs with h;(· exact yZ hsum _);· exact Zv _
lemma acC {d:aO} {p m:ℕ} (hp:0<p) (hb:d.Bounded p) (hsum:∑ t,d.a t=m) (i j:ℕ):sO d i j<p^m:=by unfold sO;split_ifs with h;(· exact lt_of_lt_of_le (hb.1 _ _) (Zk hp (yZ hsum _)));· exact XD hp m
lemma abX {d:aO} {p m:ℕ} (hp:0<p) (hb:d.Bounded p) (hsum:∑ t,d.a t=m) (i j k:ℕ):je d i j k<p^m:=by unfold je;split_ifs;(· exact lt_of_lt_of_le (hb.2 _ _ _) (Zk hp (yZ hsum _)));(· exact XD hp m);· exact XD hp m
lemma Ov (d:aO) (r :ℕ→ℕ) {m:ℕ} (bZ:d.n≤ m) (hm:0< m) (j:ℕ):(rO d r j).1< m∧(rO d r j).2< m:=by unfold rO;split_ifs with h;(· exact ⟨lt_of_lt_of_le (d.df ⟨aD r 2+j,h⟩).1.isLt bZ,lt_of_lt_of_le (d.df ⟨aD r 2+j,h⟩).2.isLt bZ⟩);· rw[if_neg h,if_neg h]
abbrev cQ (p m:ℕ):Type:=Σ D:a9 m,(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))×(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))
def rdC {p m:ℕ} (D:cQ p m):ℕ:=D.1.1.val
def rdS {p m:ℕ} (D:cQ p m):ℕ:=D.1.2.1.val
def rdR {p m:ℕ} (D:cQ p m) (i:ℕ):ℕ:=
  if h:i<D.1.1.val then (D.1.2.2.1.1 ⟨i,h⟩).val else 0
def QH {p m:ℕ} (D:cQ p m) (k:ℕ):ℕ:=
  if h:k<D.1.2.1.val - 1 then (D.1.2.2.2.1.1 ⟨k,h⟩).val else 0
def rdF {p m:ℕ} (D:cQ p m) (j:ℕ):ℕ:=
  if h:j<D.1.2.2.1.r2 then (D.1.2.2.2.2.1.1 ⟨j,h⟩).val else 0
def rdP {p m:ℕ} (D:cQ p m) (j:ℕ):ℕ×ℕ:=
  if h:j<D.1.2.2.1.r3 then
    ((D.1.2.2.2.2.1.2 ⟨j,h⟩).1.val,(D.1.2.2.2.2.1.2 ⟨j,h⟩).2.val)
  else (0,0)
def rdA {p m:ℕ} (D:cQ p m) (j:ℕ):ℕ:=
  if h:j<D.1.2.2.1.tot then (D.1.2.2.2.2.2.1 ⟨j,h⟩).val else 0
def rdB {p m:ℕ} (D:cQ p m) (i j:ℕ):ℕ:=
  if h:i<D.1.2.2.1.tot∧j<D.1.2.2.1.tot then (D.2.1 ⟨i,h.1⟩ ⟨j,h.2⟩).val else 0
def QG {p m:ℕ} (D:cQ p m) (i j k:ℕ):ℕ:=
  if h:i<D.1.2.2.1.tot∧j<D.1.2.2.1.tot∧k<D.1.2.2.1.tot then
    (D.2.2 ⟨i,h.1⟩ ⟨j,h.2.1⟩ ⟨k,h.2.2⟩).val
  else 0
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
lemma aE.QO (hS:aE p u d X r):∃ c,aD r c=d.n:=by obtain ⟨c,hc⟩:=hS.acu;exact ⟨c,hc.symm⟩
noncomputable def aE.nL (hS:aE p u d X r):ℕ:=Nat.find hS.QO
lemma aE.g6 (hS:aE p u d X r):aD r hS.nL=d.n:=Nat.find_spec hS.QO
lemma aE.acl (hS:aE p u d X r) {w:ℕ} (hw:w<hS.nL):aD r w≠d.n:=Nat.find_min hS.QO hw
lemma aE.Nm [Finite G] (hp:p.Prime) (hS:aE p u d X r):∀ w<hS.nL,0< r w:=by
 intro w hw;by_contra h0;have j_:r w=0:=(by omega);have f5:aD r w<d.n:=(by have h1:=g5 r hw.le;have h2:=hS.acl hw;rw[hS.g6]at h1;omega);have h4:(⟨aD r w,f5⟩:Fin d.n).val=aD r w:=rfl;have hw0:w<d.lv ⟨aD r w,f5⟩:=(by obtain ⟨h1,h2⟩:=(hS.fD ⟨aD r w,f5⟩ (d.lv ⟨aD r w,f5⟩)).mp rfl;by_contra cO;have adC:d.lv ⟨aD r w,f5⟩≤w:=not_lt.mp cO;rcases lt_or_eq_of_le adC with (hl | he);(· have h3:=g5 r (show d.lv ⟨aD r w,f5⟩+1≤w by omega);rw[dM]at h3;omega);· rw[he,j_]at h2;omega);have jo:lcs G w≤lcs G (w+1):=by refine (hS.xG w).trans (sup_le ?_ YD);rw[ZE];rintro _ ⟨t,ht,rfl⟩;exfalso;have:=(hS.fD t w).mp ht;omega
 have adp:∀ k,lcs G (w+k)=lcs G w:=by
  intro k;induction k with
  | zero=>rfl
  | succ k ih=>
    rw[show w+(k+1)=(w+k)+1 from rfl,lcs_succ,ih, ← lcs_succ]
    exact le_antisymm (bC (XV w)) jo
 have:Fact p.Prime:=⟨hp⟩;have nD:IsPGroup p G:=YK hS.e7.card;have:XN G:=nD.isNilpotent;obtain ⟨N,hN⟩:∃ N,lcs G N=⊥:=Yh.mp inferInstance;have rP:lcs G w=⊥:=(by rw[← adp N];exact le_bot_iff.mp ((bC (Nat.le_add_left N w)).trans (WT hN)));have hX:X ⟨aD r w,f5⟩=1:=(by have h:=bC hw0.le (hS.J_ ⟨aD r w,f5⟩);rw[rP]at h;exact WB.mp h);apply hS.EW ⟨aD r w,f5⟩;rw[hX];exact one_mem _
lemma aE.acG (hS:aE p u d X r) (w:ℕ) (hw:w<hS.nL):r w≤d.n:=by have h1:=g5 r (show w+1≤hS.nL from hw);rw[dM,hS.g6]at h1;omega
lemma aE.ab6 [Finite G] (hp:p.Prime) (hS:aE p u d X r):hS.nL≤d.n:=by have h:= Oz r hS.nL (λw hw=>hS.Nm hp w hw);rw[hS.g6]at h;exact h
lemma aE.tL (hS:aE p u d X r) (bU:2≤d.s):1<hS.nL:=by obtain ⟨t,ht, -⟩:=hS.FH 1 YD (by omega);have:=hS.JE hS.g6.symm t;omega
lemma aE.E9 (hS:aE p u d X r) (bU:2≤d.s):aD r 2≤d.n:=by have h:=g5 r (show 2≤hS.nL from hS.tL bU);rw[hS.g6]at h;exact h
lemma aE.pZ (hS:aE p u d X r) (bU:2≤d.s) (j:ℕ) (hj:j< r 1):∃ h:aD r 1+j<d.n,d.lv ⟨aD r 1+j,h⟩=1:=by have h2:=hS.E9 bU;have e:aD r 2=aD r 1+r 1:=dM r 1;exact ⟨by omega,(hS.fD _ 1).mpr ⟨W5 _ _,VN hj _⟩⟩
lemma aE.jD (hS:aE p u d X r) (bU:2≤d.s) (j:ℕ) (hj:j< r 1):1≤b9 d r j∧b9 d r j<d.s:=by obtain ⟨h,hl⟩:=hS.pZ bU j hj;rw[kP d r ⟨aD r 1+j,h⟩ j rfl];have h1:(d.df ⟨aD r 1+j,h⟩).1.val< (d.df ⟨aD r 1+j,h⟩).2.val:=hS.valid.o3 _ hl;exact ⟨by omega,hS.valid.kS _ (by omega)⟩
lemma aE.DO (hS:aE p u d X r) (bU:2≤d.s) (j:ℕ) (hj:j< r 1):t8 d r j<d.s - 1:=by obtain ⟨h,hl⟩:=hS.pZ bU j hj;rw[rV d r ⟨aD r 1+j,h⟩ j rfl];have h1:(d.df ⟨aD r 1+j,h⟩).1.val< (d.df ⟨aD r 1+j,h⟩).2.val:=hS.valid.o3 _ hl;have h2:=hS.valid.kS ⟨aD r 1+j,h⟩ (by omega);omega
lemma aE.xW (hS:aE p u d X r) (bU:2≤d.s) (i j:ℕ) (hij:i≤j) (hj:j< r 1):b9 d r i≤b9 d r j:=by obtain ⟨h1,GR⟩:=hS.pZ bU i (by omega);obtain ⟨h2,hl2⟩:=hS.pZ bU j hj;rw[kP d r ⟨aD r 1+i,h1⟩ i rfl,kP d r ⟨aD r 1+j,h2⟩ j rfl];exact hS.Gz _ _ GR hl2 (show aD r 1+i≤aD r 1+j by omega)
lemma aE.aaH (hS:aE p u d X r) (k:ℕ) (hk:k<d.s - 1):0<ov d r k:=by obtain ⟨t,ht,Er⟩:=hS.FH (k+1) (by omega) (by omega);obtain ⟨a1,a2⟩:=(hS.fD t 1).mp ht;apply SF.mpr;refine ⟨t.val - aD r 1,ZI.mpr ⟨Zt.mpr (by omega),?_⟩⟩;rw[kP d r t (t.val - aD r 1) (by omega)];exact Er
lemma abm (d:aO) (r :ℕ→ℕ) (k:ℕ):ov d r k≤ r 1:=(Rd _ _).trans (Xf _).le
lemma aE.aaq (hS:aE p u d X r) (bU:2≤d.s):∑ k∈ZM (d.s - 1),ov d r k=r 1:=by have n9:∀ j∈ZM (r 1),b9 d r j - 1∈ZM (d.s - 1):=(by intro j hj;rw[Zt]at hj⊢;have:=hS.jD bU j hj;omega);have h:=Wd n9;rw[Xf]at h;rw[h];refine Zw rfl (λk _=>?_);unfold ov;congr 1;apply R6;intro j hj;have:=hS.jD bU j (Zt.mp hj);constructor;(· intro e;omega);· intro e;omega
noncomputable def aE.f8 [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (bZ:d.n≤ m):fG m hS.nL:=
  ⟨fun i=> ⟨r i.val,by have:=hS.acG i.val i.isLt; omega⟩,
    fun i=>hS.Nm hp i.val i.isLt,by
      show ∑ i:Fin hS.nL,r i.val≤ m;rw[nJ,hS.g6]
      exact bZ⟩
lemma aE.m4 [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ} (bZ:d.n≤ m):(hS.f8 hp bZ).tot=d.n:=by unfold fG.tot;show ∑ i:Fin hS.nL,r i.val=d.n;rw[nJ,hS.g6]
lemma aE.oq [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ} (bZ:d.n≤ m) (bU:2≤d.s):(hS.f8 hp bZ).r2=r 1:=by unfold fG.r2;show ∑ i∈ZU.filter (λi:Fin hS.nL=>i.val=1),r i.val=r 1;have cI:(⟨1,hS.tL bU⟩:Fin hS.nL)∈ZU.filter (λi:Fin hS.nL=>i.val=1):=ZI.mpr ⟨Zb _,rfl⟩;exact Finset.sum_eq_single_of_mem _ cI (λb hb d6=>absurd (YL (ZI.mp hb).2) d6)
lemma aE.QE [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ} (bZ:d.n≤ m) (bU:2≤d.s):(hS.f8 hp bZ).r3=d.n - aD r 2:=by unfold fG.r3;show ∑ i∈ZU.filter (λi:Fin hS.nL=>2≤ i.val),r i.val=d.n - aD r 2;rw[Xd,w8 r 2 hS.nL (hS.tL bU),hS.g6]
noncomputable def aE.abZ [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (bZ:d.n≤ m) (bU:2≤d.s):n7 (d.s - 1) (hS.f8 hp bZ).r2:=
  ⟨fun k=> ⟨ov d r k.val,by
      rw[hS.oq hp bZ bU]
      exact Ws (abm d r k.val)⟩,
    fun k=>hS.aaH k.val k.isLt,by
      show ∑ k:Fin (d.s - 1),ov d r k.val=_;rw[hS.oq hp bZ bU,XF (λk=>ov d r k) (d.s - 1)]
      exact hS.aaq bU⟩
noncomputable def aE.aeE [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ} (bZ:d.n≤ m) (bU:2≤d.s):Fin (hS.f8 hp bZ).r2→Fin (d.s - 1):=λj=> ⟨t8 d r j.val,hS.DO bU j.val (lt_of_lt_of_eq j.isLt (hS.oq hp bZ bU))⟩
noncomputable def aE.aew [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (bZ:d.n≤ m) (bU:2≤d.s):Fin (hS.f8 hp bZ).r3→Fin m×Fin m:=
  fun j=> (⟨(rO d r j.val).1,(Ov d r bZ (by have:=hS.valid.y9; omega) j.val).1⟩,
    ⟨(rO d r j.val).2,(Ov d r bZ (by have:=hS.valid.y9; omega) j.val).2⟩)
noncomputable def aE.aep [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ} (bZ:d.n≤ m) (hsum:∑ t,d.a t=m):n7 (hS.f8 hp bZ).tot m:=⟨λj=> ⟨lR d j.val,Ws (acU hsum j.val)⟩,λj=>by
      have hj:j.val<d.n:=lt_of_lt_of_eq j.isLt (hS.m4 hp bZ);show 0<lR d j.val;unfold lR;rw[dif_pos hj];exact hS.a_pos _,by
      show ∑ j:Fin (hS.f8 hp bZ).tot,lR d j.val=m;rw[XF (λj=>lR d j),hS.m4 hp bZ, ← XF (λj=>lR d j)];have e:∀ t:Fin d.n,lR d t.val=d.a t:=λt=>(by unfold lR;exact dif_pos t.isLt);simp only[e]
      exact hsum⟩
noncomputable def aE.k6 [Finite G] (hp:p.Prime) (hS:aE p u d X r) (m:ℕ) (bZ:d.n≤ m)
    (bU:2≤d.s) (hsum:∑ t,d.a t=m):cQ p m:=
  ⟨⟨⟨hS.nL,by have:=hS.ab6 hp; omega⟩,⟨d.s,by have:=hS.valid.y9; omega⟩,
      hS.f8 hp bZ,hS.abZ hp bZ bU,(hS.aeE hp bZ bU,hS.aew hp bZ bU),
      hS.aep hp bZ hsum⟩,
    (λi j=> ⟨sO d i.val j.val,acC hp.pos hS.bounded hsum _ _⟩,λi j k=> ⟨je d i.val j.val k.val,abX hp.pos hS.bounded hsum _ _ _⟩)⟩
section Readback
variable [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ} (bZ:d.n≤ m) (bU:2≤d.s) (hsum:∑ t,d.a t=m)
lemma aE.J9:rdC (hS.k6 hp m bZ bU hsum)=hS.nL:=rfl
lemma aE.Kh:rdS (hS.k6 hp m bZ bU hsum)=d.s:=rfl
lemma aE.DS (i:ℕ):rdR (hS.k6 hp m bZ bU hsum) i=dite (i<hS.nL) (λ_=>r i) (λ_=> 0):=rfl
lemma aE.DA (k:ℕ):QH (hS.k6 hp m bZ bU hsum) k=dite (k<d.s - 1) (λ_=>ov d r k) (λ_=> 0):=rfl
lemma aE.JS (j:ℕ):rdF (hS.k6 hp m bZ bU hsum) j=dite (j< (hS.f8 hp bZ).r2) (λ_=>t8 d r j) (λ_=> 0):=rfl
lemma aE.O9 (j:ℕ):rdP (hS.k6 hp m bZ bU hsum) j=rO d r j:=by have e:rdP (hS.k6 hp m bZ bU hsum) j=dite (j< (hS.f8 hp bZ).r3) (λ_=> ((rO d r j).1,(rO d r j).2)) (λ_=> (0,0)):=rfl;rw[e,hS.QE hp bZ bU];have h2:=hS.E9 bU;split_ifs with h;(· rfl);· have h':¬ (aD r 2+j<d.n):=(by omega);unfold rO;rw[dif_neg h']
lemma aE.DZ (j:ℕ):rdA (hS.k6 hp m bZ bU hsum) j=lR d j:=by have e:rdA (hS.k6 hp m bZ bU hsum) j=dite (j< (hS.f8 hp bZ).tot) (λ_=>lR d j) (λ_=> 0):=rfl;rw[e,hS.m4 hp bZ];split_ifs with h;(· rfl);· have h':¬ (aD r 2+j<d.n):=(by omega);rw[dif_neg h]
lemma aE.DU (i j:ℕ):rdB (hS.k6 hp m bZ bU hsum) i j=sO d i j:=by have e:rdB (hS.k6 hp m bZ bU hsum) i j=dite (i< (hS.f8 hp bZ).tot∧j< (hS.f8 hp bZ).tot) (λ_=>sO d i j) (λ_=> 0):=rfl;rw[e,hS.m4 hp bZ];split_ifs with h;(· rfl);· unfold sO;rw[dif_neg h]
lemma aE.Fp (i j k:ℕ):QG (hS.k6 hp m bZ bU hsum) i j k=je d i j k:=by have e:QG (hS.k6 hp m bZ bU hsum) i j k=dite (i< (hS.f8 hp bZ).tot∧j< (hS.f8 hp bZ).tot∧k< (hS.f8 hp bZ).tot) (λ_=>je d i j k) (λ_=> 0):=rfl;rw[e,hS.m4 hp bZ];split_ifs with h;(· rfl);· unfold je;rw[dif_neg h]
end Readback
lemma aE.BW {G₁ G₂:Type u} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂] {p m:ℕ} (hp:p.Prime) {u₁:ℕ→G₁} {d₁:aO} {X₁:Fin d₁.n→G₁} {r₁:ℕ→ℕ} {u₂:ℕ→G₂} {d₂:aO} {X₂:Fin d₂.n→G₂} {r₂:ℕ→ℕ} (jL:aE p u₁ d₁ X₁ r₁) (lU:aE p u₂ d₂ X₂ r₂) (n6:d₁.n≤ m) (oC:2≤d₁.s) (lX:∑ t,d₁.a t=m) (n5:d₂.n≤ m) (oX:2≤d₂.s) (l7:∑ t,d₂.a t=m) (heq:jL.k6 hp m n6 oC lX=lU.k6 hp m n5 oX l7):d₁.normalize=d₂.normalize:=by
 have hc:jL.nL=lU.nL:=(by have h:= congrArg rdC heq;rwa[jL.J9 hp n6 oC lX,lU.J9 hp n5 oX l7]at h);have hs:d₁.s=d₂.s:=(by have h:= congrArg rdS heq;rwa[jL.Kh hp n6 oC lX,lU.Kh hp n5 oX l7]at h);have hr :∀ i<jL.nL,r₁ i=r₂ i:=(by intro i hi;have hi2:i<lU.nL:=(by rw[← hc]; exact hi);have h:= congrFun (congrArg rdR heq) i;rw[jL.DS hp n6 oC lX,lU.DS hp n5 oX l7,dif_pos hi,dif_pos hi2]at h;exact h);have wZ:∀ w≤jL.nL,aD r₁ w=aD r₂ w:=kZ hr;have hn:d₁.n=d₂.n:=(by rw[← jL.g6, ← lU.g6, ← hc];exact wZ _ YD);have h1c:1<jL.nL:=jL.tL oC;have jB:r₁ 1=r₂ 1:=hr 1 h1c;have hf1:aD r₁ 1=aD r₂ 1:=wZ 1 h1c.le;have hf2:aD r₁ 2=aD r₂ 2:=wZ 2 h1c;have jV:∀ i (h1:i<d₁.n) (h2:i<d₂.n),d₁.lv ⟨i,h1⟩=d₂.lv ⟨i,h2⟩:=(by intro i h1 h2;have hw:=jL.JE jL.g6.symm ⟨i,h1⟩;obtain ⟨e1,e2⟩:=(jL.fD ⟨i,h1⟩ (d₁.lv ⟨i,h1⟩)).mp rfl;rw[wZ _ hw.le,hr _ hw]at e2;rw[wZ _ hw.le]at e1;exact ((lU.fD ⟨i,h2⟩ (d₁.lv ⟨i,h1⟩)).mpr ⟨e1,e2⟩).symm);have hA:lR d₁=lR d₂:=(by funext j;have h:= congrFun (congrArg rdA heq) j;rwa[jL.DZ hp n6 oC lX,lU.DZ hp n5 oX l7]at h);have hB:sO d₁=sO d₂:=(by funext i j;have h:= congrFun (congrFun (congrArg rdB heq) i) j;rwa[jL.DU hp n6 oC lX,lU.DU hp n5 oX l7]at h);have hCm:je d₁=je d₂:=(by funext i j k;have h:= congrFun (congrFun (congrFun (congrArg QG heq) i) j) k;rwa[jL.Fp hp n6 oC lX,lU.Fp hp n5 oX l7]at h);have hP:rO d₁ r₁=rO d₂ r₂:=(by funext j;have h:= congrFun (congrArg rdP heq) j;rwa[jL.O9 hp n6 oC lX,lU.O9 hp n5 oX l7]at h);have hPa:∀ j< r₁ 1,t8 d₁ r₁ j=t8 d₂ r₂ j:=(by intro j hj;have sK:j< (jL.f8 hp n6).r2:=(by rw[jL.oq hp n6 oC]; exact hj);have zG:j< (lU.f8 hp n5).r2:=(by rw[lU.oq hp n5 oX, ← jB]; exact hj);have h:= congrFun (congrArg rdF heq) j;rw[jL.JS hp n6 oC lX,lU.JS hp n5 oX l7,dif_pos sK,dif_pos zG]at h;exact h);have o_:∀ k,((ZM (r₁ 1)).filter (λj=>b9 d₁ r₁ j=k)).card=((ZM (r₁ 1)).filter (λj=>b9 d₂ r₂ j=k)).card:=(by intro k;by_cases hk:1≤k∧k<d₁.s;(· have Bw:k - 1<d₁.s - 1:=(by omega);have O4:k - 1<d₂.s - 1:=(by omega);have h:= congrFun (congrArg QH heq) (k - 1);rw[jL.DA hp n6 oC lX,lU.DA hp n5 oX l7,dif_pos Bw,dif_pos O4]at h;unfold ov at h;rw[← jB,show k - 1+1=k by omega]at h;exact h);· have e1:(ZM (r₁ 1)).filter (λj=>b9 d₁ r₁ j=k)= ∅ :=WC.mpr λj hj=>(by have:=jL.jD oC j (Zt.mp hj);omega);have e2:(ZM (r₁ 1)).filter (λj=>b9 d₂ r₂ j=k)= ∅ :=WC.mpr λj hj=>(by have mJ:j< r₂ 1:=(by rw[← jB]; exact Zt.mp hj);have:=lU.jD oX j mJ;omega);rw[e1,e2]);have acv:∀ i j,i≤j→j< r₁ 1→ b9 d₂ r₂ i≤b9 d₂ r₂ j:=(λi j hij hj=>lU.xW oX i j hij (by rw[← jB]; exact hj));have Er :∀ j< r₁ 1,b9 d₁ r₁ j=b9 d₂ r₂ j:=λj hj=>vP _ _ _ (λi j hij hj=>jL.xW oC i j hij hj) acv o_ j hj
 have lO:∀ i (h1:i<d₁.n) (h2:i<d₂.n),1≤d₁.lv ⟨i,h1⟩→
     (d₁.df ⟨i,h1⟩).1.val=(d₂.df ⟨i,h2⟩).1.val∧
       (d₁.df ⟨i,h1⟩).2.val=(d₂.df ⟨i,h2⟩).2.val:=by
  intro i h1 h2 hl
  by_cases hw:d₁.lv ⟨i,h1⟩=1
  · obtain ⟨a1,a2⟩:=(jL.fD ⟨i,h1⟩ 1).mp hw;have a1':aD r₁ 1≤ i:=a1;have a2':i<aD r₁ 1+r₁ 1:=a2;have ej1:aD r₁ 1+(i - aD r₁ 1)=(⟨i,h1⟩:Fin d₁.n).val:=(by show aD r₁ 1+(i - aD r₁ 1)=i;omega);have ej2:aD r₂ 1+(i - aD r₁ 1)=(⟨i,h2⟩:Fin d₂.n).val:=(by show aD r₂ 1+(i - aD r₁ 1)=i;omega);have hj:i - aD r₁ 1< r₁ 1:=(by omega);constructor;(· rw[← rV d₁ r₁ ⟨i,h1⟩ _ ej1, ← rV d₂ r₂ ⟨i,h2⟩ _ ej2];exact hPa _ hj);· rw[← rV d₁ r₁ ⟨i,h1⟩ _ ej1, ← rV d₂ r₂ ⟨i,h2⟩ _ ej2];exact Er _ hj
  · obtain ⟨a1,a2⟩:=(jL.fD ⟨i,h1⟩ 1).mp hw;have a1:=((jL.fD ⟨i,h1⟩ (d₁.lv ⟨i,h1⟩)).mp rfl).1;have a1':aD r₁ (d₁.lv ⟨i,h1⟩)≤ i:=a1;have a3:=g5 r₁ Eo;have ej1:aD r₁ 2+(i - aD r₁ 2)=(⟨i,h1⟩:Fin d₁.n).val:=(by show aD r₁ 2+(i - aD r₁ 2)=i;omega);have ej2:aD r₂ 2+(i - aD r₁ 2)=(⟨i,h2⟩:Fin d₂.n).val:=(by show aD r₂ 2+(i - aD r₁ 2)=i;omega);have e:= congrFun hP (i - aD r₁ 2);rw[O8 d₁ r₁ ⟨i,h1⟩ _ ej1,O8 d₂ r₂ ⟨i,h2⟩ _ ej2]at e;exact Tn.inj e
 refine aO.normalize_eq hn hs jV lO ?_ ?_ ?_;(· obtain ⟨a1,a2⟩:=(jL.fD ⟨i,h1⟩ 1).mp hw;have e:= congrFun hA i;unfold lR at e;rwa[dif_pos h1,dif_pos h2]at e);(· obtain ⟨a1,a2⟩:=(jL.fD ⟨i,h1⟩ 1).mp hw;have e:= congrFun (congrFun hB i) j;unfold sO at e;rwa[dif_pos (TA h1 p8),dif_pos (TA h2 jK)]at e);· intro i j k h1 p8 abt h2 jK abq;have e:= congrFun (congrFun (congrFun hCm i) j) k;unfold je at e;rwa[dif_pos (TA h1 (TA p8 abt)),dif_pos (TA h2 (TA jK abq))]at e
def d5 {p:ℕ} (hp:p.Prime) (m:ℕ) (G:Type u) [Group G] [Finite G] (D:cQ p m):Prop:=∃ (u:ℕ→G) (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ) (hS:aE p u d X r) (bZ:d.n≤ m) (bU:2≤d.s) (hsum:∑ t,d.a t=m),hS.k6 hp m bZ bU hsum=D
lemma Iz {G:Type u} [Group G] [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) (wL:lcs G 1≠⊥):∃ D:cQ p m,d5 hp m G D:=by obtain ⟨u,d,X,r,bU,oO, -, -, -, -,bZ, -,hS⟩:=qZ hp hG wL;have hsum:∑ t,d.a t=m:=(by have h1:=hS.e7.card;rw[hG]at h1;exact (Zd hp.two_le h1).symm);have Dv:2≤d.s:=(by rw[oO]; exact bU);exact ⟨_,u,d,X,r,hS,bZ,Dv,hsum,rfl⟩
lemma zE {G H:Type u} [Group G] [Finite G] [Group H] [Finite H] {p m:ℕ} (hp:p.Prime) {D:cQ p m} (hG:d5 hp m G D) (hH:d5 hp m H D):Nonempty (G≃*H):=by obtain ⟨u₁,d₁,X₁,r₁,jL,n6,oC,lX,e₁⟩:=hG;obtain ⟨u₂,d₂,X₂,r₂,lU,n5,oX,l7,e₂⟩:=hH;exact NV hp d₁.normalize d₂.normalize (aE.BW hp jL lU n6 oC lX n5 oX l7 (e₁.trans e₂.symm)) (aO.I9 jL.valid) X₁ X₂ (aO.tD jL.e7) (aO.tD lU.e7)
end DataBridge
section FiberCount
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
lemma aE.r8 (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (k:aR c (mK r c)):lR d (aD r k.1.val+k.2.val)=d.a (hS.aV hn k):=by unfold lR;exact dif_pos (hS.aV hn k).isLt
lemma aE.E3 (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (k k':aR c (mK r c)):
    sO d (aD r k.1.val+k.2.val) (aD r k'.1.val+k'.2.val)=
      d.b (hS.aV hn k) (hS.aV hn k'):=by
 unfold sO
 exact dif_pos ⟨(hS.aV hn k).isLt,(hS.aV hn k').isLt⟩
lemma aE.oD [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (k k':aR c (mK r c)):((hS.toaZ hp hn).c_ k k').val=d.b (hS.aV hn k) (hS.aV hn k'):=by have hx:=Ym (hS.kW (X (hS.aV hn k)^p^d.a (hS.aV hn k)));have h2:=hS.tj _ (d.b (hS.aV hn k)) hx.1 (λt=>hS.bounded.1 _ t) (hx.2.symm.trans (hS.e7.pow _));show XP (hS.kW (X (hS.aV hn k)^p^d.a (hS.aV hn k))) (hS.aV hn k')=_;rw[h2]
lemma aE.u7 [Finite G] (hp:p.Prime) (hS:aE p u d X r)
    {c:ℕ} (hn:d.n=aD r c) (k k':aR c (mK r c)):
    sO d (hS.aV hn k).val (hS.aV hn k').val=
      ((hS.toaZ hp hn).c_ k k').val:=by
 rw[hS.oD hp hn]
 exact hS.E3 hn k k'
lemma tO (r :ℕ→ℕ):∀ c i,i<aD r c→∃ w<c,∃ v< r w,i=aD r w+v
  | 0,i,h=>absurd h (by show ¬ i<0; omega)
  | c+1,i,h=>by by_cases hi:i<aD r c;(· obtain ⟨w,hw,v,hv,e⟩:=tO r c i hi;exact ⟨w,by omega,v,hv,e⟩);· rw[dM]at h;exact ⟨c,by omega,i - aD r c,by omega,by omega⟩
def o7 {n q:ℕ} (B:Fin n→Fin n→Fin q) (i j:ℕ):ℕ:=
  if h:i<n∧j<n then (B ⟨i,h.1⟩ ⟨j,h.2⟩).val else 0
lemma KS {n q:ℕ} (B:Fin n→Fin n→Fin q) (i j:Fin n):o7 B i.val j.val=(B i j).val:=by unfold o7;rw[dif_pos ⟨i.isLt,j.isLt⟩]
def aW {m:ℕ} (D:a9 m) (i:ℕ):ℕ:=
  if h:i<D.1.val then (D.2.2.1.1 ⟨i,h⟩).val else 0
def qL {m:ℕ} (D:a9 m) (j:ℕ):ℕ:=
  if h:j<D.2.2.1.tot then (D.2.2.2.2.2.1 ⟨j,h⟩).val else 0
abbrev aF {m:ℕ} (D:a9 m):Fin D.1.val→ℕ:=mK (aW D) D.1.val
def bT {m:ℕ} (D:a9 m):aR D.1.val (aF D)→ℕ:=λk=>qL D (aD (aW D) k.1.val+k.2.val)
lemma Nv {m:ℕ} (D:a9 m):D.2.2.1.tot=aD (aW D) D.1.val:=by unfold fG.tot;rw[← nJ];refine Zw rfl (λi _=>?_);unfold aW;rw[dif_pos i.isLt]
lemma KQ {m:ℕ} (D:a9 m) (k:aR D.1.val (aF D)):aD (aW D) k.1.val+k.2.val<D.2.2.1.tot:=Nt (aW D) (Nv D) k.1 k.2
lemma Ci {m:ℕ} (D:a9 m) (k:aR D.1.val (aF D)):1≤bT D k:=by show 1≤qL D (aD (aW D) k.1.val+k.2.val);unfold qL;rw[dif_pos (KQ D k)];exact D.2.2.2.2.2.2.1 _
def tB {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (D:a9 m):Set (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):={B | ∃ G∈T,∃ C,d5 hp m G (⟨D,(B,C)⟩:cQ p m)}
lemma Ka {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (hT:∀ G∈T,ZB G=p^m∧lcs G 1≠⊥):(Yd (YF FiniteGrp.{0}) '' T).Finite:=by
 have jo:∀ D:cQ p m,Set.Subsingleton {s | ∃ G∈T,
     Yd (YF FiniteGrp.{0}) G=s∧
       d5 hp m G D}:=by
   intro D
   rintro s₁ ⟨G₁,hG₁,rfl,h₁⟩ s₂ ⟨G₂,hG₂,rfl,h₂⟩
   obtain ⟨e⟩:=zE hp h₁ h₂
   exact Pt ⟨Wj (R7 e)⟩
 refine Set.Finite.subset (Set.finite_iUnion λD:cQ p m=> (jo D).finite) ?_;rintro s ⟨G,hG,rfl⟩;obtain ⟨D,hD⟩:=Iz hp (hT G hG).1 (hT G hG).2;exact Set.mem_iUnion.mpr ⟨D,G,hG,rfl,hD⟩
lemma Jb {m:ℕ} (hp:p.Prime) {H:Type u} [Group H] [Finite H] {D:a9 m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (hc:d5 hp m H (⟨D,(B,C)⟩:cQ p m)):
    ∃ (u :ℕ→H) (d:aO) (X:Fin d.n→H) (r :ℕ→ℕ) (hS:aE p u d X r),
      D.1.val=hS.nL∧(∀ i<hS.nL,aW D i=r i)∧(∀ j,qL D j=lR d j)∧
        D.2.2.1.tot=d.n∧(∀ i j,o7 B i j=sO d i j):=by
 obtain ⟨u,d,X,r,hS,bZ,bU,hsum,e⟩:=hc
 refine ⟨u,d,X,r,hS,(congrArg rdC e).symm,?_,?_,?_,?_⟩
 · intro i hi;have h:= congrFun (congrArg rdR e) i;rw[hS.DS hp bZ bU hsum,dif_pos hi]at h;exact h.symm
 · intro j;have h:= congrFun (congrArg rdA e) j;rw[hS.DZ hp bZ bU hsum]at h;exact h.symm
 · intro i hi;exact h.symm.trans (hS.m4 hp bZ)
 · intro i j;have h:= congrFun (congrFun (congrArg rdB e) i) j;rw[hS.DU hp bZ bU hsum]at h;exact h.symm
lemma Fo {m:ℕ} (hp:p.Prime) {H:Type u} [Group H] [Finite H] {D:a9 m} {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} (hc:d5 hp m H (⟨D,(B,C)⟩:cQ p m)) (i j:ℕ) (hj:j<D.2.2.1.tot):o7 B i j<p^qL D j:=by obtain ⟨u,d,X,r,hS, -, -,hA,adJ,hB⟩:=Jb hp hc;rw[hB,hA];rw[adJ]at hj;unfold sO lR;rw[dif_pos hj];split_ifs with h;(· exact hS.bounded.1 _ _);· exact XD hp.pos _
def aak {m:ℕ} (nU:0<p) (D:a9 m)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):
    kd p D.1.val (aF D) (bT D):=
  fun k h=>if f5:o7 B (aD (aW D) k.1.val+k.2.val)
      (aD (aW D) h.1.val+h.2.val)<p^bT D h then ⟨_,f5⟩
    else ⟨0,XD nU _⟩
lemma oI {m:ℕ} (hp:p.Prime) {H:Type u} [Group H] [Finite H]
    {D:a9 m} {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (hc:d5 hp m H (⟨D,(B,C)⟩:cQ p m)) (k h:aR D.1.val (aF D)):
    (aak hp.pos D B k h).val=
      o7 B (aD (aW D) k.1.val+k.2.val) (aD (aW D) h.1.val+h.2.val):=by
 have f5:o7 B (aD (aW D) k.1.val+k.2.val) (aD (aW D) h.1.val+h.2.val)<p^bT D h:=Fo hp hc _ _ (KQ D h)
 simp only[aak,dif_pos f5]
lemma Fy {c c':ℕ} {r :Fin c→ℕ} {r':Fin c'→ℕ} {a:aR c r→ℕ} {a':aR c' r'→ℕ} {B:kd p c r a} {B':kd p c' r' a'} (hc:c= c') (hr :∀ i:Fin c,r i=r' (U5 hc i)) (ha:∀ (i:Fin c) (v:Fin (r i)),a ⟨i,v⟩=a' ⟨U5 hc i,U5 (hr i) v⟩) (hB:∀ (i:Fin c) (v:Fin (r i)) (i':Fin c) (v':Fin (r i')),(B ⟨i,v⟩ ⟨i',v'⟩).val=(B' ⟨U5 hc i,U5 (hr i) v⟩ ⟨U5 hc i',U5 (hr i') v'⟩).val) (h:B∈k5 p c r a):B'∈k5 p c' r' a':=by subst hc;have er :r=r':= funext hr;subst er;have ea:a=a':= funext (λk=>ha k.1 k.2);subst ea;have eB:B=B':= funext (λk=>funext λk'=>YL (hB k.1 k.2 k'.1 k'.2));subst eB;exact h
lemma Dj {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (D:a9 m):(tB hp T D).ncard≤(k5 p D.1.val (aF D) (bT D)).ncard:=by
 have:Fact p.Prime:=⟨hp⟩;refine YM (aak hp.pos D) ?_ ?_ (Zl _);· rintro B ⟨G, -,C,hc⟩;obtain ⟨u,d,X,r,hS,lT,hR,hA, -,hBf⟩:=Jb hp hc;have hn:d.n=aD r hS.nL:=hS.g6.symm;have hG:IsPGroup p G:=YK hS.e7.card;have cI:=(hS.toaZ hp hn).Km hG;refine Fy lT.symm ?_ ?_ ?_ cI;(· intro i;exact (hR i.val i.isLt).symm);(· intro i v;show d.a (hS.aV hn ⟨i,v⟩)=qL D (aD (aW D) i.val+v.val);rw[hA,kZ hR i.val i.isLt.le];exact (hS.r8 hn ⟨i,v⟩).symm);· intro i v i' v';rw[hS.oD hp hn,oI hp hc];show _= o7 B (aD (aW D) i.val+v.val) (aD (aW D) i'.val+v'.val);rw[hBf,kZ hR i.val i.isLt.le,kZ hR i'.val i'.isLt.le];exact (hS.E3 hn ⟨i,v⟩ ⟨i',v'⟩).symm
 · rintro B₁ ⟨G₁, -,C₁,hc₁⟩ B₂ ⟨G₂, -,C₂,hc₂⟩ heq
   have aaX:∀ k k':aR D.1.val (aF D),
       o7 B₁ (aD (aW D) k.1.val+k.2.val) (aD (aW D) k'.1.val+k'.2.val)=
         o7 B₂ (aD (aW D) k.1.val+k.2.val) (aD (aW D) k'.1.val+k'.2.val):=by
    intro k k'
    have h:= congrArg Ty (congrFun (congrFun heq k) k')
    rw[oI hp hc₁,oI hp hc₂]at h
    exact h
   funext i j;apply YL;obtain ⟨w,hw,v,hv,ei⟩:=tO (aW D) D.1.val i.val (lt_of_lt_of_eq i.isLt (Nv D));obtain ⟨w',Et,v',K5,ej⟩:=tO (aW D) D.1.val j.val (lt_of_lt_of_eq j.isLt (Nv D));have h2:o7 B₁ (aD (aW D) w+v) (aD (aW D) w'+v')= o7 B₂ (aD (aW D) w+v) (aD (aW D) w'+v'):=aaX ⟨⟨w,hw⟩,⟨v,hv⟩⟩ ⟨⟨w',Et⟩,⟨v',K5⟩⟩;rw[← ei, ← ej,KS,KS]at h2;exact h2
end FiberCount
end OMA.SimsLite
namespace OMA.SimsLite.Alt2
open Module Matrix
section Defs
variable {F:Type*} [Field F] {R M:ℕ}
def kA (A:Matrix (Fin R) (Fin R) F):Prop:=(∀ i,A i i=0)∧∀ i j,A j i= -A i j
variable (R) in
abbrev s6:Type:={p:Fin R×Fin R//p.1<p.2}
lemma NX (R:ℕ):Zq (s6 R)=R.choose 2:=by
 have h1:Zq (s6 R)=
     ∑ j:Fin R,∑ i:Fin R,if i<j then 1 else 0:=by
   rw[Rg,PN,Fintype.sum_prod_type,OD]
 have h2:∀ j:Fin R,(∑ i:Fin R,if i<j then 1 else 0)=(j:ℕ):=(by intro j;rw[← PN,Finset.filter_gt_eq_Iio,Fin.card_Iio]);have h3:∑ j:Fin R,(j:ℕ)=∑ i∈ZM R,i:=XF (λi=>i) R;rw[h1,Zw rfl (λj _=>h2 j),h3,Nat.choose_two_right, ← Finset.sum_range_id_mul_two,Nat.mul_div_cancel _ (by norm_num)]
def GF (x y:Fin R→F):Matrix (Fin R) (Fin R) F→ₗ[F] F where
  toFun A:=x ⬝ᵥ (A*ᵥ y)
  map_add' A B:=by rw[Matrix.add_mulVec,dotProduct_add]
  map_smul' c A:=by rw[Matrix.smul_mulVec,dotProduct_smul,Pe]
lemma k4 (x y:Fin R→F) (A:Matrix (Fin R) (Fin R) F):GF x y A=x ⬝ᵥ (A*ᵥ y):=rfl
lemma U_ (A:Matrix (Fin R) (Fin R) F) (i j:Fin R):GF (Yz i 1) (Yz j 1) A=A i j:=by simp[GF,dotProduct,Matrix.mulVec,Um]
lemma mo {A:Matrix (Fin R) (Fin R) F} (hA:kA A) (x:Fin R→F):GF x x A=0:=by rw[k4,Matrix.dot_mulVec_eq_sum_sum];have e:∑ j,∑ i,x i*A i j*x j=∑ p:Fin R×Fin R,x p.2*A p.2 p.1*x p.1:=(Fintype.sum_prod_type' (λj i=>x i*A i j*x j)).symm;rw[e];apply Finset.sum_ninvolution (λp=> (p.2,p.1));(· rintro ⟨j,i⟩;show x i*A i j*x j+x j*A j i*x i=0;rw[hA.2 i j];ring);(· rintro ⟨j,i⟩ d6 heq;have hij:i=j:= congrArg W9 heq;apply d6;show x i*A i j*x j=0;rw[hij,hA.1 j];ring);(· rintro ⟨j,i⟩ d6 heq;exact Zb _);· rintro ⟨j,i⟩ d6 heq;rfl
def Q7 (β:Fin M→Matrix (Fin R) (Fin R) F) (U:Submodule F (Fin R→F)):Set (Fin M→F):={w | ∃ x∈U,∃ y∈U,w=λk=>GF x y (β k)}
def gT (β:Fin M→Matrix (Fin R) (Fin R) F) (U:Submodule F (Fin R→F)):Prop:=ZQ F (Q7 β U)=⊤
noncomputable def kF (β:Fin M→Matrix (Fin R) (Fin R) F):ℕ:=sInf {d | ∃ U:Submodule F (Fin R→F),finrank F U=d∧gT β U}
end Defs
section Duality
variable {F:Type*} [Field F] {R M:ℕ}
lemma wC (β:Fin M→Matrix (Fin R) (Fin R) F) {U:Submodule F (Fin R→F)} {d:ℕ} (hU:finrank F U=d) (hg:gT β U):kF β≤d:=WK ⟨U,hU,hg⟩
lemma NW (β:Fin M→Matrix (Fin R) (Fin R) F) (hg:gT β ⊤):kF β≤R:=wC β (by rw[SY,Wh]) hg
lemma z4 (β:Fin M→Matrix (Fin R) (Fin R) F) (hg:gT β ⊤):∃ U:Submodule F (Fin R→F),finrank F U=kF β∧gT β U:=Wr (s:={d | ∃ U:Submodule F (Fin R→F),finrank F U=d∧gT β U}) ⟨R,⊤,by rw[SY,Wh],hg⟩
end Duality
section N2
open Classical in
noncomputable def N2 (r1 r2 s:ℕ):ℕ:=(ZU.filter (λβ:Fin r2→Matrix (Fin r1) (Fin r1) (ZMod 2)=> (∀ k,kA (β k))∧gT β ⊤∧kF β=s)).card
end N2
section Lemma27
variable {F:Type*} [Field F]
lemma Cv (n k:ℕ):
    {U :Submodule F (Fin n→F) | finrank F U=k}⊆
      ZF (λv:Fin k→(Fin n→F)=>ZQ F (ZF v)):=by
  intro U hU
  let B:=WD F U hU
  refine ⟨λi=> (B i:Fin n→F),?_⟩
  have h:= congrArg (Pw U.subtype) B.span_eq
  rw[Rh,SG, ← WJ]at h
  exact h
end Lemma27
section Grass
variable {F:Type*} [Field F] {n:ℕ}
lemma BL (U:Submodule F (Fin n→F)):
    ∃ S:Finset (Fin n),S.card= finrank F U∧
      (∀ v∈U,(∀ i∈S,v i=0)→v=0)∧
      (∀ w:S→F,∃ v∈U,∀ i:S,v i=w i):=by
 classical
 let P:Finset (Fin n)→Prop:=λS=> ∀ v∈U,(∀ i∈S,v i=0)→v=0
 have d6:(ZU.filter P).Nonempty:=⟨ZU,ZI.2 ⟨Zb _,λv _ hv=>funext λi=>hv i (Zb i)⟩⟩
 obtain ⟨S,hS,nW⟩:=RB (ZU.filter P) Finset.card d6
 have hPS:P S:=(ZI.1 hS).2
 let L:U→ₗ[F] (S→F):=(LinearMap.funLeft F F (λi:S=> (i:Fin n))).comp U.subtype
 have fo:Z8 L:=by rw[← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'];intro v hv;apply Zu;exact hPS v v.2 (λi hi=>congrFun hv ⟨i,hi⟩)
 have j4:Zn L:=by
  rw[← LinearMap.range_eq_top];by_contra Mz;obtain ⟨φ,hφ0,hφ⟩:=Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 Mz)
  obtain ⟨c,key⟩:∃ c:S→F,∀ w,φ w=∑ i,c i*w i:=
    ⟨λi=>φ (λj=>if i=j then 1 else 0),λw=>by rw[LinearMap.pi_apply_eq_sum_univ φ w];exact Zw rfl (λi _=>by rw[smul_eq_mul,mul_comm])⟩
  have hc:c≠0:=(by intro h0;apply hφ0;exact LinearMap.ext λw=>by rw[key w,h0]; simp);obtain ⟨i0,hi0⟩:∃ i0,c i0≠0:=(by by_contra h;push_neg at h;exact hc (funext h));have m9:∀ v∈U,∑ i:S,c i*v i=0:=(by intro v hv;have:=Ro.1 (hφ (LinearMap.mem_range_self L ⟨v,hv⟩));rw[key]at this;exact this);have hP':P (S.erase (i0:Fin n)):=(by intro v hv hz;apply hPS v hv;have hv0:v i0=0:=(by have h1:=m9 v hv;rw[Ue i0]at h1;(· exact (mul_eq_zero.1 h1).resolve_left hi0);(· intro b _ hb;rw[hz b (WI.2 ⟨λh=>hb (Zu h),b.2⟩),mul_zero]);· intro b _ hb;exact absurd (Zb _) h);intro i hi;by_cases h:i=(i0:Fin n);(· rw[h];exact hv0);· exact hz i (WI.2 ⟨h,hi⟩));have h1:=nW (S.erase (i0:Fin n)) (ZI.2 ⟨Zb _,hP'⟩);have h2:=Finset.card_erase_lt_of_mem i0.2;omega
 refine ⟨S,?_,hPS,λw=>?_⟩
 · have e:=(LinearEquiv.ofBijective L ⟨fo,j4⟩).finrank_eq;rw[Module.finrank_fintype_fun_eq_card,WG]at e;exact e.symm
 · rintro B₁ ⟨G₁, -,C₁,hc₁⟩ B₂ ⟨G₂, -,C₂,hc₂⟩ heq;exact ⟨v,v.2,λi=>congrFun hv i⟩
lemma A9 [Finite F] (k:ℕ):
    {U :Submodule F (Fin n→F) | finrank F U=k}.ncard≤
      2^n*ZB F^(k*(n - k)):=by
  classical
  have ade:∀ U:{U:Submodule F (Fin n→F)//finrank F U=k},
      ∃ S:Finset (Fin n),∃ _:S.card=k,∃ u:Fin n→(Fin n→F),
        (∀ i,u i∈U.1)∧(∀ i∈S,∀ j∈S,u i j=if j=i then 1 else 0)∧
        (∀ v∈U.1,(∀ i∈S,v i=0)→v=0):=by
    intro U
    obtain ⟨S,hS,fo,j4⟩:=BL U.1
    choose u' aeh oE using λi:S=>j4 (Yz i 1)
    refine ⟨S,hS.trans U.2,λi=>if h:i∈S then u' ⟨i,h⟩ else 0,?_,?_,fo⟩
    · intro i;by_cases h:i∈S;(· dsimp only;rw[dif_pos h];exact aeh _);· dsimp only;rw[dif_neg h];exact U.1.zero_mem
    · intro i hi j hj;dsimp only;rw[dif_pos hi,oE ⟨i,hi⟩ ⟨j,hj⟩];simp[Um]
  choose S hS u hu abh fo using ade
  have hc:∀ U,((S U)ᶜ).card=n - k:=λU=>by rw[Finset.card_compl,Zz,hS U]
  let code:{U:Submodule F (Fin n→F)//finrank F U=k}→Finset (Fin n)×(Fin k→Fin (n - k)→F):=λU=> (S U,λa b=>u U ((S U).orderEmbOfFin (hS U) a) (((S U)ᶜ).orderEmbOfFin (hc U) b))
  have acD:∀ (T T':Finset (Fin n)) {m:ℕ} (h:T.card=m) (h':T'.card=m),T=T'→∀ a,T.orderEmbOfFin h a=T'.orderEmbOfFin h' a:=by rintro T _ m h h' rfl a;rfl
  have cO:∀ U U',code U= code U'→U.1≤U'.1:=by
   intro U U' h;have hSS:S U=S U':= congrArg W9 h;have h2:= congrArg PO h
   have huu:∀ i∈S U,u U i=u U' i:=by
    intro i hi;funext j;by_cases hj:j∈S U;· rw[abh U i hi j hj,abh U' i (hSS▸hi) j (hSS▸hj)]
    · have hjc:j∈(S U)ᶜ:=Finset.mem_compl.2 hj;obtain ⟨b,hb⟩:j∈ZF ((S U)ᶜ.orderEmbOfFin (hc U)):=(by rw[VL];exact hjc);obtain ⟨a,ha⟩:i∈ZF ((S U).orderEmbOfFin (hS U)):=(by rw[VL];exact hi);have h3:= congrFun (congrFun h2 a) b;simp only[code]at h3
      rw [← acD _ _ (hS U) (hS U') hSS a, ← acD _ _ (hc U) (hc U') (by rw[hSS]) b,ha,
        hb]at h3
      exact h3
   intro v hv
   have hw:v - ∑ i∈S U,v i•u U i=0:=by
    apply fo U _ (sub_mem hv (sum_mem (λi _=>VE _ _ (hu U i))));intro j hj
    have hsum:∑ i∈S U,v i*u U i j=∑ i∈S U,if j=i then v i else 0:=
      Zw rfl (λi hi=>by rw[abh U i hi j hj]; split_ifs<;>simp)
    simp only[SH,Py,Te,smul_eq_mul];rw[hsum,Finset.sum_ite_eq,if_pos hj,sub_self]
   have K5:v=∑ i∈S U,v i•u U i:=sub_eq_zero.1 hw;rw[K5];exact sum_mem (λi hi=>by rw[huu i hi]; exact VE _ _ (hu U' i))
  have adq:Z8 code:=by intro U U' h;exact Zu (le_antisymm (cO U U' h) (cO U' U h.symm))
  rw[← Xt]
  calc Nat.card {U:Submodule F (Fin n→F) | finrank F U=k}
      =ZB {U:Submodule F (Fin n→F)//finrank F U=k}:=rfl
    _≤ZB (Finset (Fin n)×(Fin k→Fin (n - k)→F)):=Yy code adq
    _=2^n*ZB F^(k*(n - k)):=by rw[W7,Xl,Xl,Xk,Xk,YA (α:=Finset (Fin n)),Fintype.card_finset,Zz, ← X5,mul_comm (n - k) k]
end Grass
section Lemma27ii
variable {F:Type*} [Field F] {R:ℕ}
lemma aby {A:Matrix (Fin R) (Fin R) F} (hA:kA A) (x y:Fin R→F):GF x y A= -GF y x A:=by have h:=mo hA (x+y);have hx:=mo hA x;have hy:=mo hA y;rw[k4,Ph,dotProduct_add,OT,OT]at h;rw[k4]at hx hy;rw[k4,k4];linear_combination h - hx - hy
end Lemma27ii
section Lemma81
variable {F:Type*} [Field F] {R:ℕ}
end Lemma81
section SimsBounds
variable {F:Type*} [Field F] {R M:ℕ}
def jp (β:Fin M→Matrix (Fin R) (Fin R) F):(Fin R→F)→ₗ[F] (Fin R→F)→ₗ[F] (Fin M→F):=Pz F (λx y k=>GF x y (β k)) (λx x' y=>by funext k; simp[k4,OT]) (λc x y=>by funext k; simp[k4,smul_dotProduct]) (λx y y'=>by funext k; simp[k4,Ph,dotProduct_add]) (λc x y=>by funext k; simp[k4,Matrix.mulVec_smul,dotProduct_smul])
lemma QJ (β:Fin M→Matrix (Fin R) (Fin R) F) (x y:Fin R→F):jp β x y=λk=>GF x y (β k):=rfl
lemma Lr (β:Fin M→Matrix (Fin R) (Fin R) F) {U:Submodule F (Fin R→F)} {x y:Fin R→F} (hx:x∈U) (hy:y∈U):jp β x y∈Q7 β U:=⟨x,hx,y,hy,rfl⟩
lemma aaM (β:Fin M→Matrix (Fin R) (Fin R) F) (hA:∀ k,kA (β k)) (x:Fin R→F):jp β x x =0:=by funext k;exact mo (hA k) x
lemma aaN (β:Fin M→Matrix (Fin R) (Fin R) F) (hA:∀ k,kA (β k)) (x y:Fin R→F):jp β y x = -jp β x y:=by funext k;exact aby (hA k) y x
lemma y4 (β:Fin M→Matrix (Fin R) (Fin R) F) (hA:∀ k,kA (β k))
    {s:ℕ} (v:Fin s→(Fin R→F)):
    Q7 β (ZQ F (ZF v))⊆
      ZQ F (ZF (λq:s6 s=>jp β (v q.1.1) (v q.1.2))):=by
  set S:=ZQ F (ZF (λq:s6 s=>jp β (v q.1.1) (v q.1.2)))
  have h1:∀ i j,jp β (v i) (v j)∈S:=by intro i j;rcases Vq i j with (h | h | h);(· exact Z1 ⟨⟨(i,j),h⟩,rfl⟩);(· exact Z1 ⟨⟨(i,j),h⟩,rfl⟩;exact S.zero_mem);· exact Z1 ⟨⟨(i,j),h⟩,rfl⟩;exact S.neg_mem (Z1 ⟨⟨(j,i),h⟩,rfl⟩)
  have h2:∀ j,∀ x∈ZQ F (ZF v),jp β x (v j)∈S:=by intro j x hx;have cO:ZQ F (ZF v)≤S.comap ((jp β).flip (v j)):=(by rw[YU];rintro _ ⟨i,rfl⟩;exact h1 i j);exact cO hx
  rintro w ⟨x,hx,y,hy,rfl⟩
  have cO:ZQ F (ZF v)≤S.comap (jp β x):=by rw[YU];rintro _ ⟨j,rfl⟩;exact h2 j x hx
  exact cO hy
lemma zo (β:Fin M→Matrix (Fin R) (Fin R) F) (hA:∀ k,kA (β k)) (hg:gT β ⊤):M≤(kF β).choose 2:=by obtain ⟨U,hU,hgU⟩:=z4 β hg;obtain ⟨v,hv⟩:=Cv (F:=F) R (kF β) hU;have K5:ZQ F (ZF v)=U:=hv;have jo:=y4 β hA v;rw[K5]at jo;have o9:ZQ F (ZF (λq:s6 (kF β)=>jp β (v q.1.1) (v q.1.2)))=⊤:=(by apply top_unique;unfold gT at hgU;rw[← hgU];exact YU.2 jo);have h1:finrank F (ZQ F (ZF (λq:s6 (kF β)=>jp β (v q.1.1) (v q.1.2))))≤Zq (s6 (kF β)):= finrank_range_le_card (λq:s6 (kF β)=>jp β (v q.1.1) (v q.1.2));rw[o9,SY,Wh,NX]at h1;exact h1
def d7 (β:Fin M→Matrix (Fin R) (Fin R) F) (u:ℕ→(Fin R→F)) (k:ℕ):Submodule F (Fin M→F):=ZQ F {w | ∃ a b,a<b∧b<k∧w=jp β (u a) (u b)}
def kq (β:Fin M→Matrix (Fin R) (Fin R) F) (u:ℕ→(Fin R→F)) (t:ℕ):Prop:=∀ k,1≤k→k<t→d7 β u k≠d7 β u (k+1)
lemma lw (β:Fin M→Matrix (Fin R) (Fin R) F) (u:ℕ→(Fin R→F)) {a b k:ℕ} (hab:a<b) (oQ:b<k):jp β (u a) (u b)∈d7 β u k:=Z1 ⟨a,b,hab,oQ,rfl⟩
lemma En (β:Fin M→Matrix (Fin R) (Fin R) F) (u:ℕ→(Fin R→F)) {k l:ℕ} (hkl:k≤l):d7 β u k≤d7 β u l:=by apply Submodule.span_mono;rintro _ ⟨a,b,hab,oQ,rfl⟩;exact ⟨a,b,hab,by omega,rfl⟩
lemma pO (β:Fin M→Matrix (Fin R) (Fin R) F) {u:ℕ→(Fin R→F)} {k:ℕ} {S:Submodule F (Fin M→F)} (h:∀ a b,a<b→ b<k→jp β (u a) (u b)∈S):d7 β u k≤S:=by rw[d7,YU];rintro _ ⟨a,b,hab,oQ,rfl⟩;exact h a b hab oQ
lemma CR (β:Fin M→Matrix (Fin R) (Fin R) F) {u u':ℕ→(Fin R→F)} {k:ℕ} (h:∀ i<k,u i=u' i):d7 β u k=d7 β u' k:=by apply le_antisymm;(· refine pO β (λa b hab oQ=>?_);rw[h a (by omega),h b oQ];exact lw β u' hab oQ);· refine pO β (λa b hab oQ=>?_);rw[← h a (by omega), ← h b oQ];exact lw β u hab oQ
lemma QS (β:Fin M→Matrix (Fin R) (Fin R) F) (u:ℕ→(Fin R→F)):d7 β u 1=⊥:=by refine le_antisymm ?_ bot_le;refine pO β (λa b hab hb=>?_);exact absurd hab (by omega)
lemma z9 (β:Fin M→Matrix (Fin R) (Fin R) F) {u:ℕ→(Fin R→F)} {s:ℕ} (h:d7 β u s≠d7 β u (s+1)):∃ a<s,jp β (u a) (u s)∉d7 β u s:=by by_contra hc;push_neg at hc;apply h;apply le_antisymm (En β u (XV s));refine pO β (λa b hab hb=>?_);by_cases Lc:b<s;(· exact lw β u hab Lc);· exact lw β u hab Lc;exact hc a (by omega)
lemma D7 (β:Fin M→Matrix (Fin R) (Fin R) F) {u:ℕ→(Fin R→F)} {t:ℕ} (hu:kq β u t):∀ k,1≤k→k≤t→k - 1≤finrank F (d7 β u k):=by
 intro k;induction k with
 | zero=>intro h; exact absurd h (by norm_num)
 | succ k ih=>
   intro _ qv
   rcases Yj k with hk | hk
   · subst hk;simp
   · have h1:=ih hk (by omega);have f5:d7 β u k<d7 β u (k+1):=lt_of_le_of_ne (En β u (XV k)) (hu k hk (by omega));have h2:=Submodule.finrank_lt_finrank_of_lt f5;omega
lemma wJ (β:Fin M→Matrix (Fin R) (Fin R) F) {u:ℕ→(Fin R→F)} {t:ℕ} (hu:kq β u t) (ht:1≤t):t≤M+1:=by have h1:=D7 β hu t ht YD;have h2:=RI (d7 β u t);rw[Wh]at h2;omega
lemma Kt (β:Fin M→Matrix (Fin R) (Fin R) F) {u:ℕ→(Fin R→F)} {t:ℕ} (ht:2≤t) (hu:kq β u t) {x y:Fin R→F} (CQ:jp β x y∉d7 β u t):∃ u':ℕ→(Fin R→F),kq β u' (t+1):=by by_cases hc:∃ a<t,∃ v,jp β (u a) v∉d7 β u t;(· obtain ⟨a,ha,v,hv⟩:=hc;set u':ℕ→(Fin R→F):=(λi=>if i<t then u i else v with oE);have hW:∀ k≤t,d7 β u' k=d7 β u k:=(λk hk=>CR β λi hi=> (if_pos (show i<t by omega):u' i=u i));refine ⟨u',λk Bw qv=>?_⟩;rcases XU k t with (hk | hk);(· rw[hW k hk.le,hW (k+1) (by omega)];exact hu k Bw hk);· rw[show k=t by omega,hW t YD];intro heq;apply hv;have hm:=lw β u' ha (show t<t+1 by omega);have e1:u' a=u a:=if_pos ha;have e2:u' t=v:=if_neg (UO t);rw[e1,e2, ← heq]at hm;exact hm);· obtain ⟨a,ha,v,hv⟩:=hc;obtain ⟨s,rfl⟩:∃ s,t=s+1:=⟨t - 1,by omega⟩;obtain ⟨a0,MH,aaT⟩:=z9 β (hu s (by omega) (by omega));have hw:∃ w,(∃ a<s,jp β (u a) w∉d7 β u s)∧jp β w y∉d7 β u (s+1):=(by by_cases oK:∃ a<s,jp β (u a) x∉d7 β u s;(· rw[hW k hk.le,hW (k+1) (by omega)]);· push_neg at oK;refine ⟨u s+x,⟨a0,MH,?_⟩,?_⟩;(· rw[map_add,Submodule.add_mem_iff_left _ (oK a0 MH)];exact aaT);· rw[map_add,WH,Submodule.add_mem_iff_right _ (hc' s (by omega) y)];exact CQ);obtain ⟨w,Ep,IZ⟩:=hw;set u':ℕ→(Fin R→F):=(λi=>if i<s then u i else if i=s then w else y with oE);have e1:∀ i<s,u' i=u i:=(λi hi=>if_pos hi);have e2:u' s=w:=(by show (if s<s then u s else if s=s then w else y)=w;rw[if_neg (UO s),if_pos rfl]);have e3:u' (s+1)=y:=(by show (if s+1<s then u (s+1) else if s+1=s then w else y)=y;rw[if_neg (show ¬ (s+1<s) by omega),if_neg (show ¬ (s+1=s) by omega)]);have hW:∀ k≤ s,d7 β u' k=d7 β u k:=(λk hk=>CR β λi hi=>e1 i (by omega));have cO:d7 β u' (s+1)≤d7 β u (s+1):=(by refine pO β (λa b hab hb=>?_);by_cases Lc:b<s;(· rw[e1 a (by omega),e1 b Lc];exact lw β u hab (by omega));· rw[e1 a (by omega),e1 b Lc];exact hc' a (by omega) w);refine ⟨u',λk Bw qv=>?_⟩;by_cases BH:k<s;(· rw[hW k (by omega),hW (k+1) (by omega)];exact hu k Bw (by omega));· by_cases lK:k=s;(· rw[lK,hW s YD];obtain ⟨a,ha,wL⟩:=Ep;intro heq;apply wL;have hm:=lw β u' ha (show s<s+1 by omega);rw[e1 a ha,e2, ← heq]at hm;exact hm);· rw[show k=s+1 by omega];intro heq;apply IZ;have hm:=lw β u' (show s<s+1 by omega) (show s+1<s+1+1 by omega);rw[e2,e3, ← heq]at hm;exact cO hm
lemma tA (β:Fin M→Matrix (Fin R) (Fin R) F) (hg:gT β ⊤) {S:Submodule F (Fin M→F)} (hS:S≠⊤):∃ x y,jp β x y∉S:=by by_contra hc;push_neg at hc;apply hS;apply top_unique;unfold gT at hg;rw[← hg,YU];rintro _ ⟨x, -,y, -,rfl⟩;exact hc x y
lemma Eb (β:Fin M→Matrix (Fin R) (Fin R) F) (hg:gT β ⊤)
    (hM:1≤M):∃ u:ℕ→(Fin R→F),∃ t,kq β u t∧2≤t∧
      d7 β u t=⊤:=by
 have d6:(⊥:Submodule F (Fin M→F))≠⊤:=by intro h;have cI:(Yz (⟨0,hM⟩:Fin M) (1:F):Fin M→F)∈(⊥:Submodule F (Fin M→F)):=(by rw[h];exact XK);rw[VS]at cI;have:= congrFun cI ⟨0,hM⟩;simp at this
 obtain ⟨x0,y0,h0⟩:=tA β hg d6
 have step:∀ j,∃ u:ℕ→(Fin R→F),∃ t,kq β u t∧2≤t∧(d7 β u t=⊤∨j+2≤t):=by
  intro j;induction j with
  | zero=>
    set u:ℕ→(Fin R→F):=λi=>if i=0 then x0 else y0 with hu
    refine ⟨u,2,λk Bw O4=>?_,YD,XQ (by norm_num)⟩
    rw[show k=1 by omega,QS]
    intro heq
    apply h0
    have hm:=lw β u (show 0<1 by norm_num) (show 1<1+1 by norm_num)
    have e0:u 0=x0:=if_pos rfl
    have e1:u 1=y0:=if_neg (by norm_num)
    rw[e0,e1, ← heq]at hm
    exact hm
  | succ j ih=>
    obtain ⟨u,t,hu,ht,hor⟩:=ih
    by_cases o9:d7 β u t=⊤
    · exact ⟨u,t,hu,ht,Y7 o9⟩
    · have hj:j+2≤t:=hor.resolve_left o9;obtain ⟨x,y,CQ⟩:=tA β hg o9;obtain ⟨u',oE⟩:=Kt β ht hu CQ;exact ⟨u',t+1,oE,by omega,XQ (by omega)⟩
 obtain ⟨u,t,hu,ht,hor⟩:=step M
 rcases hor with h | h
 · exact ⟨u,t,hu,ht,h⟩
 · exact ⟨u,t,hu,ht,Y7 o9⟩;omega
lemma Kp (β:Fin M→Matrix (Fin R) (Fin R) F) (hg:gT β ⊤):kF β≤M+1:=by rcases Yj M with (hM | hM);(· subst hM;have rP:gT β ⊥:=(by unfold gT;apply Yo.2;intro w _;rw[Subsingleton.elim w 0];exact VA _);have:=wC β (U:=⊥) (d:=0) (by simp) rP;omega);· obtain ⟨u,t,hu,ht,o9⟩:=Eb β hg hM;set U:Submodule F (Fin R→F):=ZQ F (ZF (λi:Fin t=>u i));have abL:∀ i<t,u i∈U:=(λi hi=>Z1 ⟨⟨i,hi⟩,rfl⟩);have hgU:gT β U:=(by unfold gT;apply top_unique;rw[← o9];refine pO β (λa b hab hb=>?_);exact Z1 (Lr β (abL a (by omega)) (abL b hb)));have h1:=wC β rfl hgU;have h2:finrank F U≤Zq (Fin t):= finrank_range_le_card (λi:Fin t=>u i);have h3:=wJ β hu (by omega);rw[Zz]at h2;omega
end SimsBounds
section GrassLower
variable {F:Type*} [Field F] {n k:ℕ}
end GrassLower
section SubgroupCount
variable {G:Type*} [Group G]
end SubgroupCount
section Transport
variable {F V W:Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] {r1 r2:ℕ}
def jg (B:V→ₗ[F] V→ₗ[F] W) (U:Submodule F V):Prop:=ZQ F {w | ∃ x∈U,∃ y∈U,w=B x y}=⊤
noncomputable def xh (B:V→ₗ[F] V→ₗ[F] W):ℕ:=sInf {d | ∃ U:Submodule F V,finrank F U=d∧jg B U}
noncomputable def gY (B:V→ₗ[F] V→ₗ[F] W) (bV:Basis (Fin r1) F V) (bW:Basis (Fin r2) F W):Fin r2→Matrix (Fin r1) (Fin r1) F:=λk i j=>bW.repr (B (bV i) (bV j)) k
lemma equivFun_symm_single (b:Basis (Fin r1) F V) (i:Fin r1):b.equivFun.symm (Yz i 1)=b i:=by rw[Basis.equivFun_symm_apply];simp[Um]
lemma BJ (B:V→ₗ[F] V→ₗ[F] W) (bV:Basis (Fin r1) F V)
    (bW:Basis (Fin r2) F W) (x y:Fin r1→F):
    jp (gY B bV bW) x y=
      bW.equivFun (B (bV.equivFun.symm x) (bV.equivFun.symm y)):=by
 have h :jp (gY B bV bW)=
     (B.compl₁₂ bV.equivFun.symm.toLinearMap bV.equivFun.symm.toLinearMap).compr₂
       bW.equivFun.toLinearMap:=by
  refine LinearMap.ext_basis (Vz F (Fin r1)) (Vz F (Fin r1)) λi j=>?_
  show jp (gY B bV bW) (Vz F (Fin r1) i) (Vz F (Fin r1) j)=bW.equivFun (B (bV.equivFun.symm (Vz F (Fin r1) i)) (bV.equivFun.symm (Vz F (Fin r1) j)))
  rw[OX,OX,equivFun_symm_single,equivFun_symm_single,QJ]
  funext k
  rw[U_,Basis.equivFun_apply]
  rfl
 rw[h]
 rfl
lemma Ky (B:V→ₗ[F] V→ₗ[F] W) (hB:∀ x,B x x =0) (bV:Basis (Fin r1) F V) (bW:Basis (Fin r2) F W) (k:Fin r2):kA (gY B bV bW k):=by refine ⟨λi=>?_,λi j=>?_⟩;(· show bW.repr (B (bV i) (bV i)) k=0;rw[hB,map_zero,Finsupp.zero_apply]);· show bW.repr (B (bV i) (bV i)) k=0;show bW.repr (B (bV j) (bV i)) k= -bW.repr (B (bV i) (bV j)) k;rw[h2,map_neg,Finsupp.neg_apply]
lemma Gi (bV:Basis (Fin r1) F V) (U:Submodule F V):(U.map bV.equivFun.toLinearMap).map bV.equivFun.symm.toLinearMap=U:=by rw[← Submodule.map_comp];convert Submodule.map_id U;ext v;simp
lemma m7 (B:V→ₗ[F] V→ₗ[F] W) (bV:Basis (Fin r1) F V) (bW:Basis (Fin r2) F W) (U:Submodule F (Fin r1→F)):gT (gY B bV bW) U↔jg B (U.map bV.equivFun.symm.toLinearMap):=by
 set U':=U.map bV.equivFun.symm.toLinearMap with Ny;set S:Set W:={w | ∃ x∈U',∃ y∈U',w=B x y} with hS;have hv:Q7 (gY B bV bW) U=bW.equivFun.toLinearMap '' S:=(by ext w;constructor;(· rintro ⟨x,hx,y,hy,rfl⟩;refine ⟨B (bV.equivFun.symm x) (bV.equivFun.symm y),⟨_,VY hx,_,VY hy,rfl⟩,?_⟩;exact (BJ B bV bW x y).symm);· exact XD hp m;obtain ⟨x,hx,rfl⟩:=WZ.1 oK;obtain ⟨y,hy,rfl⟩:=WZ.1 H_;exact ⟨x,hx,y,hy,(BJ B bV bW x y).symm⟩);unfold gT jg;rw[hv,Submodule.span_image]
 first
   | exact SP
   | rw[SP (RV _),LinearEquiv.ker,sup_bot_eq]
lemma Jv (B:V→ₗ[F] V→ₗ[F] W) (bV:Basis (Fin r1) F V) (bW:Basis (Fin r2) F W):kF (gY B bV bW)=xh B:=by
 unfold kF xh;congr 1;ext d;constructor
 · exact ⟨u,t,hu,ht,h⟩
   exact ⟨U.map bV.equivFun.symm.toLinearMap,by rw[W6,hU],
     (m7 B bV bW U).1 hg⟩
 · exact ⟨u,t,hu,ht,h⟩;refine ⟨U'.map bV.equivFun.toLinearMap,by rw[W6,Ny],?_⟩;rw[m7,Gi];exact hg
lemma wQ (B:V→ₗ[F] V→ₗ[F] W) (bV:Basis (Fin r1) F V) (bW:Basis (Fin r2) F W):gT (gY B bV bW) ⊤↔jg B ⊤:=by rw[m7,Submodule.map_top,RV]
end Transport
end OMA.SimsLite.Alt2
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section jC
variable {p:ℕ} {H:Type u} [Group H]
abbrev DK (p:ℕ) (H:Type u) [Group H] (K:Subgroup H):Subgroup (Abelianization H):=K.map ZJ⊔(powMonoidHom p:Abelianization H→*Abelianization H).range
abbrev jC (p:ℕ) (H:Type u) [Group H] (K:Subgroup H):Type u:=Abelianization H⧸DK p H K
def zU (p:ℕ) (H:Type u) [Group H] (K:Subgroup H):H→*jC p H K:=(ZG (DK p H K)).comp ZJ
lemma jX (K:Subgroup H):Zn (zU p H K):=by intro x;obtain ⟨a,rfl⟩:=Z3 x;obtain ⟨g,hg⟩:=Z3 (a:H⧸commutator H);refine ⟨g,?_⟩;rw[← hg];rfl
lemma aav (K:Subgroup H) (x:jC p H K):x^p=1:=by obtain ⟨a,rfl⟩:=Z3 x;rw[← Wg,Yf];exact ZL (RW.mpr ⟨a,rfl⟩)
lemma Bn {K:Subgroup H} (h1:commutator H≤K) (h2:∀ g:H,g^p∈K):(zU p H K).ker=K:=by have cO:(powMonoidHom p:Abelianization H→*Abelianization H).range≤K.map ZJ:=(by rintro _ ⟨a,rfl⟩;obtain ⟨g,hg⟩:=Z3 (a:H⧸commutator H);refine Zj.mpr ⟨g^p,h2 g,?_⟩;rw[map_pow];rw[← hg];rfl);have hK:DK p H K=K.map ZJ:=sup_eq_left.mpr cO;rw[zU, ← RQ,YV,hK,V8,WV,sup_eq_left.mpr h1]
lemma GS {K:Subgroup H} (h1:commutator H≤K) (h2:∀ g:H,g^p∈K):ZB (jC p H K)=K.index:=by have e:=YJ (Xj (zU p H K) (jX K)).toEquiv;rw[Bn h1 h2]at e;exact e.symm
variable [hp:Fact p.Prime]
lemma NY (K:Subgroup H) (x:Additive (jC p H K)):p•x =0:=by show ZC (ZW x^p)=ZC 1;rw[aav]
instance acs (K:Subgroup H):Module (ZMod p) (Additive (jC p H K)):=letI:NeZero p:=⟨hp.out.ne_zero⟩ VK (NY K)
lemma jt (K:Subgroup H) (c:ZMod p) (x:Additive (jC p H K)):c•x = c.val•x:=by
 have:NeZero p:=⟨hp.out.ne_zero⟩;conv_lhs=>rw[← R4 c]
 exact UJ (ZMod p) c.val x
lemma i8 [Finite H] (K:Subgroup H):ZB (jC p H K)=p^WA (ZMod p) (Additive (jC p H K)):=by have:Finite (jC p H K):=Zy _ (jX K);have:Finite (Additive (jC p H K)):=inferInstance;have:Module.Free (ZMod p) (Additive (jC p H K)):=TN (ZMod p) (Additive (jC p H K));have:Yx (ZMod p) (Additive (jC p H K)):=inferInstance;have h:=W0 (K:=ZMod p) (V:=Additive (jC p H K));rw[TP]at h;exact h
end jC
section Frame0
variable (p:ℕ) (G:Type u) [Group G]
abbrev VQ:Type u:=jC p G (cE p G)
abbrev WQ:Type u:=jC p (lcs G 1) ((pN p G).subgroupOf (lcs G 1))
def dH:G→*VQ p G:=zU p G (cE p G)
def jE:lcs G 1→*WQ p G:=zU p (lcs G 1) ((pN p G).subgroupOf (lcs G 1))
def cw {G:Type u} [Group G] (g h:G):lcs G 1:=⟨⁅g,h⁆,b7 g h⟩
variable {p G}
lemma cV:Zn (dH p G):=jX _
lemma lP:Zn (jE p G):=jX _
lemma tJ:commutator G≤ cE p G:=Z5
lemma lG:commutator (lcs G 1)≤(pN p G).subgroupOf (lcs G 1):=by rw[WE,Z7];intro a _ b _;rw[ZT];show ⁅(a:G),(b:G)⁆∈pN p G;exact eo p (a8 (n:=1) a.2 (b:G))
lemma lL (g:lcs G 1):g^p∈(pN p G).subgroupOf (lcs G 1):=by rw[ZT];have e:((g^p:lcs G 1):G)=(g:G)^p:=map_pow (lcs G 1).subtype g p;rw[e];exact ZL (ZD ⟨g,rfl⟩)
lemma Ku:(dH p G).ker= cE p G:=Bn tJ (gG p)
lemma Kb:(jE p G).ker=(pN p G).subgroupOf (lcs G 1):=Bn lG lL
lemma AQ {g g':G}:dH p G g=dH p G g'↔g*g'⁻¹∈cE p G:=by rw[← mul_inv_eq_one, ← Wq, ← YP, ← Zm,Ku]
lemma Dl {a b:lcs G 1} (h:(a:G)*(b:G)⁻¹∈pN p G):jE p G a=jE p G b:=by have hk:a*b⁻¹∈(jE p G).ker :=(by rw[Kb,ZT];exact h);rw[Zm,YP,Wq,mul_inv_eq_one]at hk;exact hk
lemma tP {a:lcs G 1} (h:(a:G)∈pN p G):jE p G a=1:=by rw[← Zm,Kb,ZT];exact h
lemma x6:ZB (VQ p G)=(cE p G).index:=GS tJ (gG p)
lemma xP:ZB (WQ p G)=((pN p G).subgroupOf (lcs G 1)).index:=GS lG lL
noncomputable def og (v:VQ p G):G:=Function.surjInv cV v
lemma w6 (v:VQ p G):dH p G (og v)=v:=Function.surjInv_eq cV v
noncomputable def lB (v w:VQ p G):WQ p G:=jE p G (cw (og v) (og w))
lemma oz (g h:G):lB (dH p G g) (dH p G h)=jE p G (cw g h):=by show jE p G (cw (og (dH p G g)) (og (dH p G h)))=jE p G (cw g h);apply Dl;have hg:og (dH p G g)*g⁻¹∈cE p G:=AQ.mp (w6 _);have hh:og (dH p G h)*h⁻¹∈cE p G:=AQ.mp (w6 _);have e1:=wn p g (og (dH p G g)) (og (dH p G h)) hg;have e2:=D8 p g h (og (dH p G h)) hh;have e3:=Yq _ e1 e2;rw[UQ,inv_mul_cancel_left]at e3;exact e3
lemma Lv (v v' w:VQ p G):lB (v*v') w=lB v w*lB v' w:=by obtain ⟨g,rfl⟩:= cV v;obtain ⟨g',rfl⟩:= cV v';obtain ⟨h,rfl⟩:= cV w;have e:dH p G g*dH p G g'=dH p G (g*g'):=(YP _ _ _).symm;rw[e,oz,oz,oz, ← YP];apply Dl;exact Ec p g g' h
lemma KI (v w w':VQ p G):lB v (w*w')=lB v w*lB v w':=by obtain ⟨g,rfl⟩:= cV v;obtain ⟨h,rfl⟩:= cV w;obtain ⟨h',rfl⟩:= cV w';have e:dH p G h*dH p G h'=dH p G (h*h'):=(YP _ _ _).symm;rw[e,oz,oz,oz, ← YP];apply Dl;exact Cz p g h h'
lemma aas (v:VQ p G):lB v v=1:=by obtain ⟨g,rfl⟩:= cV v;have e:cw g g=1:=Zu (commutatorElement_self g);rw[oz,e,X9]
lemma MZ:ZA (ZF (λvw:VQ p G×VQ p G=>lB vw.1 vw.2))=⊤:=by
  have h1:ZA (ZF (λxy:G×G=> ⁅xy.1,xy.2⁆))≤
      ((ZA (ZF (λvw:VQ p G×VQ p G=>lB vw.1 vw.2))).comap
        (jE p G)).map (lcs G 1).subtype:=by
    rw[ZE]
    rintro _ ⟨⟨x,y⟩,rfl⟩
    refine Zj.mpr ⟨cw x y,?_,rfl⟩
    rw[Zp, ← oz]
    exact ZD ⟨(dH p G x,dH p G y),rfl⟩
  have h2:pN p G≤
      ((ZA (ZF (λvw:VQ p G×VQ p G=>lB vw.1 vw.2))).comap
        (jE p G)).map (lcs G 1).subtype:=by
    intro n hn
    refine Zj.mpr ⟨⟨n,kO p hn⟩,?_,rfl⟩
    rw[Zp,tP (a:=⟨n,kO p hn⟩) hn]
    exact Yl _
  have h3:=(LD (G:=G) p).trans (sup_le h1 h2);rw[Yo];intro w _;obtain ⟨a,rfl⟩:=lP w;obtain ⟨b,hb,hba⟩:=Zj.mp (h3 a.2);have e:b=a:=Zu hba;rw[← e];exact hb
section Lin
variable [hp:Fact p.Prime]
noncomputable def lQ (v w:Additive (VQ p G)):Additive (WQ p G):=ZC (lB (ZW v) (ZW w))
lemma xg (v v' w:Additive (VQ p G)):lQ (v+v') w=lQ v w+lQ v' w:=by show ZC (lB (ZW v*ZW v') (ZW w))=ZC (lB (ZW v) (ZW w)*lB (ZW v') (ZW w));rw[Lv]
lemma v8 (v w w':Additive (VQ p G)):lQ v (w+w')=lQ v w+lQ v w':=by show ZC (lB (ZW v) (ZW w*ZW w'))=ZC (lB (ZW v) (ZW w)*lB (ZW v) (ZW w'));rw[KI]
lemma Fn (c:ZMod p) (v w:Additive (VQ p G)):lQ (c•v) w= c•lQ v w:=by rw[jt,jt];exact map_nsmul (RY (λv=>lQ v w) (λa b=>xg a b w)) c.val v
lemma Ee (c:ZMod p) (v w:Additive (VQ p G)):lQ v (c•w)= c•lQ v w:=by rw[jt,jt];exact map_nsmul (RY (λw=>lQ v w) (λa b=>v8 v a b)) c.val w
noncomputable def cP:Additive (VQ p G)→ₗ[ZMod p] Additive (VQ p G)→ₗ[ZMod p] Additive (WQ p G):=Pz (ZMod p) lQ xg Fn v8 Ee
lemma Ck (v w:Additive (VQ p G)):cP v w=ZC (lB (ZW v) (ZW w)):=rfl
lemma C6 (g h:G):
    cP (ZC (dH p G g)) (ZC (dH p G h))=
      ZC (jE p G (cw g h)):=by
 rw[Ck]
 exact congrArg ZC (oz g h)
lemma Fd (v:Additive (VQ p G)):cP v v=0:=by rw[Ck,aas];rfl
lemma N7:
    ZQ (ZMod p)
      (ZF (λvw:Additive (VQ p G)×Additive (VQ p G)=>cP vw.1 vw.2))=⊤:=by
  let T:Submodule (ZMod p) (Additive (WQ p G)):=ZQ (ZMod p) (ZF (λvw:Additive (VQ p G)×Additive (VQ p G)=>cP vw.1 vw.2))
  let K :Subgroup (WQ p G):=
    { carrier :={w | ZC w∈T}
      mul_mem':=λ{a b} ha hb=>by have uu:ZC a∈T:=ha;have GK:ZC b∈T:=hb;exact Rj T uu GK
      one_mem':=by have h0:(0:Additive (WQ p G))∈T:=VA T;exact h0
      inv_mem':=λ{a} ha=>by
        have uu:ZC a∈T:=ha;have h1: - ZC a∈T:=Rk T uu
        exact h1 }
  have cO:ZA (ZF (λvw:VQ p G×VQ p G=>lB vw.1 vw.2))≤K:=by rw[ZE];rintro _ ⟨⟨v,w⟩,rfl⟩;show ZC (lB v w)∈ZQ (ZMod p) (ZF (λvw:Additive (VQ p G)×Additive (VQ p G)=>cP vw.1 vw.2));exact Z1 ⟨(ZC v,ZC w),rfl⟩
  rw[Yo]
  intro x _
  have hx:ZW x∈K:= cO (by rw[MZ]; exact ZO _)
  exact hx
noncomputable def r2 (p:ℕ) [Fact p.Prime] (G:Type u) [Group G]:ℕ:=WA (ZMod p) (Additive (WQ p G))
end Lin
end Frame0
section Frame
variable {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Group G] [Finite G]
lemma lD {a b:ℕ} (hp2:2≤p) (h:p^a≤p^b):a≤b:=by by_contra hc;push_neg at hc;have h1:p^(b+1)≤p^a:=Zk (by omega) hc;have h2:0<p^b:=X7 (SZ _ (by omega));rw[Xr]at h1;nlinarith
lemma Nq (hG:IsPGroup p G):ZB (VQ p G)=p^ZV G:=by rw[x6];exact oc hG
lemma KY (hG:IsPGroup p G):WA (ZMod p) (Additive (VQ p G))=ZV G:=by have h1:=i8 (p:=p) (cE p G);rw[Nq hG]at h1;exact (Zd hp.out.two_le h1).symm
lemma aaJ:ZB (WQ p G)=p^r2 p G:=i8 _
lemma wW:ZB (lcs G 1)=ZB (pN p G)*p^r2 p G:=by have h1:=Z4 ((pN p G).subgroupOf (lcs G 1));have h2:=YJ (XM (kO (G:=G) p)).toEquiv;have h3:((pN p G).subgroupOf (lcs G 1)).index =p^r2 p G:=(by rw[← aaJ (p:=p) (G:=G)];exact xP.symm);rw[h3,h2]at h1;exact h1.symm
lemma B5:
    (cE p (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))).comap
      (ZG ((lcs G 2).subgroupOf (lcs G 1)))=(pN p G).subgroupOf (lcs G 1):=by
 have hKN:(lcs G 2).subgroupOf (lcs G 1)≤(pN p G).subgroupOf (lcs G 1):=by intro a ha;rw[ZT]at ha⊢;exact eo p ha
 apply le_antisymm
 · have h1:cE p (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))≤
       ((pN p G).subgroupOf (lcs G 1)).map
         (ZG ((lcs G 2).subgroupOf (lcs G 1))):=by
     refine sup_le ?_ ?_
     · rw[ZE];rintro _ ⟨q,rfl⟩;obtain ⟨a,rfl⟩:=YI ((lcs G 2).subgroupOf (lcs G 1)) q;exact Zj.mpr ⟨a^p,lL a,map_pow _ a p⟩
     · rw[WE,Z7];intro q1 _ q2 _;obtain ⟨a,rfl⟩:=YI ((lcs G 2).subgroupOf (lcs G 1)) q1;obtain ⟨b,rfl⟩:=YI ((lcs G 2).subgroupOf (lcs G 1)) q2;refine Zj.mpr ⟨⁅a,b⁆,?_,YW _ a b⟩;exact lG (Zo (ZO a) (ZO b))
   refine (Subgroup.comap_mono h1).trans ?_;rw[V8,YV];exact sup_le YD hKN
 · intro a ha;rw[ZT]at ha;have h2:pN p G≤((cE p (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))).comap (ZG ((lcs G 2).subgroupOf (lcs G 1)))).map (lcs G 1).subtype:=(by refine sup_le ?_ ?_;(· intro n hn;have hn1:n∈lcs G 1:=bC (by norm_num) hn;refine Zj.mpr ⟨⟨n,hn1⟩,?_,rfl⟩;rw[Zp];have e:ZG ((lcs G 2).subgroupOf (lcs G 1)) ⟨n,hn1⟩=1:=(by rw[YY,Yf,ZT];exact hn);rw[e];exact Yl _);· intro n hn;rintro _ ⟨g,rfl⟩;refine Zj.mpr ⟨g^p,?_,map_pow (lcs G 1).subtype g p⟩;rw[Zp,map_pow];exact gG p _);obtain ⟨b,hb,hba⟩:=Zj.mp (h2 ha);have e:b=a:=Zu hba;rw[← e];exact hb
lemma m_ (hG:IsPGroup p G):ZV (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))=r2 p G:=by have hQ:IsPGroup p (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1)):=(hG.to_subgroup (lcs G 1)).to_quotient _;have h1:(cE p (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))).index =p^ZV (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1)):= oc hQ;have h2:((pN p G).subgroupOf (lcs G 1)).index =p^r2 p G:=(by rw[← xP,aaJ]);rw[← B5,Subgroup.index_comap_of_surjective _ (YI _),h1]at h2;exact Zd hp.out.two_le h2
lemma aaP (hG:IsPGroup p G):lcs G 1≤frattini G:=by rw[ew hG, ← e8 (G:=G)];exact Z5
lemma M9 (hG:IsPGroup p G) (H:Subgroup G):lcs G 1≤⁅H,H⁆⊔pN p G↔⁅H,H⁆⊔lcs G 2=lcs G 1:=by
 have Mt:⁅H,H⁆≤lcs G 1:=XE le_top le_top;have h21:lcs G 2≤lcs G 1:=bC (by norm_num);constructor;· intro h;refine le_antisymm (sup_le Mt h21) ?_;have hP:IsPGroup p (lcs G 1):=hG.to_subgroup (lcs G 1);have hS:lcs G 1≤((⁅H,H⁆⊔lcs G 2).subgroupOf (lcs G 1)⊔frattini (lcs G 1)).map (lcs G 1).subtype:=(by rw[ew hP];refine h.trans (sup_le ?_ (sup_le ?_ ?_));(· intro x hx;refine Zj.mpr ⟨⟨x,Mt hx⟩,ZK ?_,rfl⟩;rw[ZT];exact ZK hx);(· intro x hx;refine Zj.mpr ⟨⟨x,h21 hx⟩,ZK ?_,rfl⟩;rw[ZT];exact ZL hx);· intro x hx;rintro _ ⟨g,rfl⟩;exact Zj.mpr ⟨g^p,ZL (gG p g),map_pow (lcs G 1).subtype g p⟩);have hL:(⁅H,H⁆⊔lcs G 2).subgroupOf (lcs G 1)⊔frattini (lcs G 1)=⊤:=(by rw[Yo];intro a _;obtain ⟨b,hb,hba⟩:=Zj.mp (hS a.2);have e:b=a:=Zu hba;rw[← e];exact hb);have hLt:(⁅H,H⁆⊔lcs G 2).subgroupOf (lcs G 1)=⊤:=(by have h3:=eD (s:=(((⁅H,H⁆⊔lcs G 2).subgroupOf (lcs G 1):Subgroup (lcs G 1)):Set (lcs G 1))) (by rw[UR]; exact hL);rwa[UR]at h3);intro x hx;have cI:(⟨x,hx⟩:lcs G 1)∈(⁅H,H⁆⊔lcs G 2).subgroupOf (lcs G 1):=(by rw[hLt];exact ZO _);exact ZT.mp cI
 · intro h
   calc lcs G 1=⁅H,H⁆⊔lcs G 2:=h.symm
     _≤⁅H,H⁆⊔pN p G:=SD (eo p) _
lemma Db (T:Finset G):∃ x:ℕ→G,x '' ZH T.card=(T:Set G):=by refine ⟨λi=>if h:i<T.card then ((T.equivFin.symm ⟨i,h⟩:T):G) else 1,?_⟩;ext y;constructor;(· rintro ⟨i,hi,rfl⟩;have gN:i<T.card:=hi;dsimp only;rw[dif_pos gN];exact (T.equivFin.symm ⟨i,gN⟩).2);· intro hy;have hj:=(T.equivFin ⟨y,hy⟩).2;refine ⟨(T.equivFin ⟨y,hy⟩:ℕ),hj,?_⟩;dsimp only;rw[dif_pos hj,Fin.eta,UB]
lemma B8 (H:Subgroup G):∃ x:ℕ→G,ZA (x '' ZH (ZV H))=H:=by
 classical
 obtain ⟨T,GA,hTg⟩:=SN H;have dS:(T.image XJ).card=ZV H:=(by rw[XG T Subtype.val_injective,GA]);obtain ⟨x,hx⟩:=Db (T.image XJ);refine ⟨x,?_⟩;rw[← dS,hx];apply le_antisymm;(· rw[ZE];intro y hy;obtain ⟨z, -,rfl⟩:=Xp.mp hy;exact z.2);· intro h hh;have h1:ZA (T:Set H)≤(ZA ((T.image XJ:Finset G):Set G)).comap H.subtype:=(by rw[ZE];intro z hz;exact ZD (Y9.mpr (Vr XJ hz)));have h2:(⟨h,hh⟩:H)∈ZA (T:Set H):=(by rw[hTg];exact ZO _);exact h1 h2
lemma u8 (v:ℕ→G) (t:ℕ):ZV (ZA (v '' ZH t))≤t:=by
 classical
 have e:v '' ZH t=(((ZM t).image v:Finset G):Set G):=(by rw[Tu,Finset.coe_range]);rw[Ri (congrArg ZA e)];exact (Subgroup.rank_closure_finset_le_card _).trans (UZ.trans (Xf t).le)
noncomputable def s1 (p:ℕ) (G:Type u) [Group G]:ℕ:=YZ p (lcs G 1).index
noncomputable def j9 (p:ℕ) (G:Type u) [Group G] [Finite G]:ℕ:=s1 p G - ZV G
lemma oF (hG:IsPGroup p G):(lcs G 1).index =p^s1 p G:=by obtain ⟨n,hn⟩:=IsPGroup.iff_card.mp hG;have hd:(lcs G 1).index∣p^n:=(by rw[← hn];exact Subgroup.index_dvd_card (lcs G 1));obtain ⟨k, -,hk⟩:=(Yp hp.out).mp hd;rw[s1,hk,Nat.log_pow hp.out.one_lt]
lemma aah (hG:IsPGroup p G):ZV G≤ s1 p G:=by have hd:(frattini G).index∣(lcs G 1).index:=Subgroup.index_dvd_of_le (aaP hG);have hi:(frattini G).index =p^ZV G:=k8 hG;rw[hi,oF hG]at hd;exact lD hp.out.two_le (Nat.le_of_dvd (X7 (SZ _ hp.out.ne_zero)) hd)
lemma pj (hG:IsPGroup p G):(lcs G 1).index =p^(ZV G+j9 p G):=by rw[oF hG,j9,Wt (aah hG)]
end Frame
end OMA.SimsLite
namespace OMA.SimsLite.Alt2
open Module
universe u
section Bridge
variable {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Group G]
def M6 (H:Subgroup G):AddSubgroup (Additive (VQ p G)) where
  carrier :={x | ∃ h∈H,ZC (dH p G h)=x}
  add_mem':=by rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩;exact ⟨a*b,H.mul_mem ha hb,by rw[YP]; rfl⟩
  zero_mem':=⟨1,H.one_mem,by rw[X9]; rfl⟩
  neg_mem':=by rintro _ ⟨a,ha,rfl⟩;exact ⟨a⁻¹,H.inv_mem ha,by rw[Wq]; rfl⟩
def aay (K:Subgroup G):AddSubgroup (Additive (WQ p G)) where
  carrier :={w | ∃ a:lcs G 1,(a:G)∈K∧ZC (jE p G a)=w}
  add_mem':=by rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩;exact ⟨a*b,K.mul_mem ha hb,by rw[YP]; rfl⟩
  zero_mem':=⟨1,K.one_mem,by rw[X9]; rfl⟩
  neg_mem':=by rintro _ ⟨a,ha,rfl⟩;exact ⟨a⁻¹,K.inv_mem ha,by rw[Wq]; rfl⟩
def aci (U:Submodule (ZMod p) (Additive (VQ p G))):Subgroup G where
  carrier :={g | ZC (dH p G g)∈U}
  mul_mem':=by intro a b ha hb;show ZC (dH p G (a*b))∈U;rw[YP];exact U.add_mem ha hb
  one_mem':=by show ZC (dH p G 1)∈U;rw[X9];exact U.zero_mem
  inv_mem':=by intro a ha;show ZC (dH p G a⁻¹)∈U;rw[Wq];exact U.neg_mem ha
def adv (S:Submodule (ZMod p) (Additive (WQ p G))):Subgroup G where
  carrier :={g | ∃ hg:g∈lcs G 1,ZC (jE p G ⟨g,hg⟩)∈S}
  mul_mem':=by rintro a b ⟨ha,hSa⟩ ⟨hb,hSb⟩;refine ⟨(lcs G 1).mul_mem ha hb,?_⟩;show ZC (jE p G (⟨a,ha⟩*⟨b,hb⟩))∈S;rw[YP];exact S.add_mem hSa hSb
  one_mem':=by refine ⟨(lcs G 1).one_mem,?_⟩;show ZC (jE p G 1)∈S;rw[X9];exact S.zero_mem
  inv_mem':=by rintro a ⟨ha,hSa⟩;refine ⟨(lcs G 1).inv_mem ha,?_⟩;show ZC (jE p G (⟨a,ha⟩⁻¹))∈S;rw[Wq];exact S.neg_mem hSa
lemma x8 {k:ℕ} (u:Fin k→G)
    (dD:lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔lcs G 2):
    jg (cP (p:=p) (G:=G))
      (ZQ (ZMod p) (ZF (λi=>ZC (dH p G (u i))))):=by
  set U:=ZQ (ZMod p) (ZF (λi=>ZC (dH p G (u i))))
  set S:=ZQ (ZMod p) {w | ∃ x∈U,∃ y∈U,w= cP (p:=p) (G:=G) x y}
  have hHU:ZA (ZF u)≤aci U:=by rw[ZE];rintro _ ⟨i,rfl⟩;exact Z1 ⟨i,rfl⟩
  have cO:⁅ZA (ZF u),ZA (ZF u)⁆⊔lcs G 2≤adv S:=by refine sup_le ?_ ?_;(· rw[Z7];intro g hg h hh;refine ⟨b7 g h,?_⟩;show ZC (jE p G (cw g h))∈S;rw[← C6];exact Z1 ⟨ZC (dH p G g),hHU hg,ZC (dH p G h),hHU hh,rfl⟩);· rw[Z7];have hg1:g∈lcs G 1:=(eo p).trans (kO p) hg;refine ⟨hg1,?_⟩;rw[tP (a:=⟨g,hg1⟩) (eo p hg)];exact S.zero_mem
  show S=⊤
  rw[Yo]
  intro w _
  obtain ⟨a,ha⟩:=lP (p:=p) (G:=G) (ZW w)
  obtain ⟨h,hS⟩:= cO (dD a.2)
  have e:w=ZC (jE p G a):=by rw[ha];rfl
  rw[e]
  exact hS
lemma yQ [Finite G] (hG:IsPGroup p G) {d:ℕ} (v:Fin d→ Additive (VQ p G)) (hU:jg (cP (p:=p) (G:=G)) (ZQ (ZMod p) (ZF v))):bD G≤d:=by set U:=ZQ (ZMod p) (ZF v);set x:Fin d→G:=(λi=>og (ZW (v i)));set H:=ZA (ZF x);set K:=⁅H,H⁆⊔pN p G;have hUP:U≤TU p (M6 (p:=p) H):=(by rw[YU];rintro _ ⟨i,rfl⟩;refine ⟨x i,ZD ⟨i,rfl⟩,?_⟩;show ZC (dH p G (og (ZW (v i))))=v i;rw[w6];rfl);have hT:(⊤:Submodule (ZMod p) (Additive (WQ p G)))≤TU p (aay (p:=p) K):=(by unfold jg at hU;rw[← hU,YU];rintro _ ⟨a,ha,b,hb,rfl⟩;have uu:a∈M6 (p:=p) H:=hUP ha;have GK:b∈M6 (p:=p) H:=hUP hb;obtain ⟨g,hg,rfl⟩:=uu;obtain ⟨h,hh,rfl⟩:=GK;exact ⟨cw g h,ZK (Zo hg hh),(C6 g h).symm⟩);have dD:lcs G 1≤K:=(by intro g hg;have hw:ZC (jE p G ⟨g,hg⟩)∈aay (p:=p) K:=hT XK;obtain ⟨a,haK,heq⟩:=hw;have adM:jE p G a=jE p G ⟨g,hg⟩:= congrArg ZW heq;have hk:(⟨g,hg⟩*a⁻¹:lcs G 1)∈(jE p G).ker :=(by rw[Zm,YP,Wq, ← adM,mul_inv_cancel]);rw[Kb,ZT]at hk;have lK:g*(a:G)⁻¹∈pN p G:=hk;have e:g=g*(a:G)⁻¹*a:=(by group);rw[e];exact K.mul_mem (ZL lK) haK);apply WK;exact ⟨x,((M9 hG H).1 dD).ge⟩
lemma tw:jg (cP (p:=p) (G:=G)) ⊤:=by
 have e :ZF (λvw:Additive (VQ p G)×Additive (VQ p G)=>cP vw.1 vw.2)=
     {w | ∃ x∈(⊤:Submodule (ZMod p) (Additive (VQ p G))),
       ∃ y∈(⊤:Submodule (ZMod p) (Additive (VQ p G))),w= cP (p:=p) (G:=G) x y}:=by
   ext w
   constructor
   · rintro ⟨⟨x,y⟩,rfl⟩;exact ⟨x,XK,y,XK,rfl⟩
   · rintro ⟨x, -,y, -,rfl⟩;exact ⟨(x,y),rfl⟩
 have h:=N7 (p:=p) (G:=G);rw[e]at h;exact h
lemma JQ [Finite G] (U:Submodule (ZMod p) (Additive (VQ p G))):∃ v:Fin (finrank (ZMod p) U)→ Additive (VQ p G),ZQ (ZMod p) (ZF v)=U:=by have:Finite (VQ p G):=Zy _ cV;have:Finite (Additive (VQ p G)):=inferInstance;have:Finite U:=inferInstance;have:Yx (ZMod p) U:=inferInstance;let B:=WD (ZMod p) U rfl;refine ⟨λi=> (B i:Additive (VQ p G)),?_⟩;have h:= congrArg (Pw U.subtype) B.span_eq;rw[Rh,SG, ← WJ]at h;exact h
lemma wI [Finite G] (hG:IsPGroup p G):xh (cP (p:=p) (G:=G))=bD G:=by
 apply le_antisymm
 · have d6:{k | ∃ u:Fin k→G,
       lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔
         lcs G 2}.Nonempty:=by
     let e:Fin (ZB G)→G:=(Xz G).symm
     have he:ZF e=RG:=U3 _
     refine ⟨ZB G,e,?_⟩
     rw[he,X4]
     exact WM
   obtain ⟨u,hu⟩:=Wr d6;have hg:=x8 (p:=p) u hu;have h1:xh (cP (p:=p) (G:=G))≤finrank (ZMod p) (ZQ (ZMod p) (ZF (λi=>ZC (dH p G (u i))))):=WK ⟨_,rfl,hg⟩;have h2:finrank (ZMod p) (ZQ (ZMod p) (ZF (λi=>ZC (dH p G (u i)))))≤Zq (Fin (bD G)):= finrank_range_le_card (λi=>ZC (dH p G (u i)));rw[Zz]at h2;exact h1.trans h2
 · have o9:jg (cP (p:=p) (G:=G)) ⊤:=tw
   have d6:{d | ∃ U:Submodule (ZMod p) (Additive (VQ p G)),finrank (ZMod p) U=d∧
       jg (cP (p:=p) (G:=G)) U}.Nonempty:=⟨_,⊤,rfl,o9⟩
   obtain ⟨U,hU,hg⟩:=Wr d6;obtain ⟨v,hv⟩:=JQ (p:=p) U;rw[← hv]at hg;have:=yQ hG v hg;exact this.trans hU.le
lemma rD [Finite G] (hG:IsPGroup p G) {r1 r2:ℕ}
    (bV:Basis (Fin r1) (ZMod p) (Additive (VQ p G)))
    (bW:Basis (Fin r2) (ZMod p) (Additive (WQ p G))):
    (∀ k,kA (gY (cP (p:=p) (G:=G)) bV bW k))∧
      gT (gY (cP (p:=p) (G:=G)) bV bW) ⊤∧
      kF (gY (cP (p:=p) (G:=G)) bV bW)=bD G:=by
 refine ⟨Ky _ (λx =>Fd (p:=p) (G:=G) x) bV bW,?_,?_⟩
 · have o9:jg (cP (p:=p) (G:=G)) ⊤:=tw;exact tw
 · rw[Jv,wI hG]
lemma zR [Finite G] (hG:IsPGroup p G):
    ∃ β:Fin (r2 p G)→Matrix (Fin (ZV G)) (Fin (ZV G)) (ZMod p),
      (∀ k,kA (β k))∧gT β ⊤∧kF β=bD G:=by
 have:Finite (VQ p G):=Zy _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yx (ZMod p) (Additive (VQ p G)):=inferInstance
 have:Finite (WQ p G):=Zy _ lP
 have:Finite (Additive (WQ p G)):=inferInstance
 have:Yx (ZMod p) (Additive (WQ p G)):=inferInstance
 let bV:=WD (ZMod p) (Additive (VQ p G)) (KY (p:=p) (G:=G) hG)
 let bW:=WD (ZMod p) (Additive (WQ p G)) (rfl:finrank (ZMod p) (Additive (WQ p G))=r2 p G)
 exact ⟨_,rD hG bV bW⟩
lemma Jw [Finite G] (hG:IsPGroup p G):bD G≤ r2 p G+1∧r2 p G≤(bD G).choose 2∧bD G≤ZV G:=by obtain ⟨β,hA,hg,hs⟩:=zR hG;refine ⟨?_,?_,?_⟩;(· rw[← hs];exact Kp β hg);(· rw[← hs];exact zo β hA hg);· rw[← hs];exact NW β hg
end Bridge
end OMA.SimsLite.Alt2
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section BrCount
lemma G8 {α β:Type*} [Finite β] (S:Set α) (f:α→β) (M:ℕ) (hM:∀ b,(S∩f ⁻¹' {b}).ncard≤M):S.ncard≤ZB β *M:=by
 classical
 have:=Tf β;rcases S.finite_or_infinite with hS | hS
 · rw [Set.ncard_eq_toFinset_card S hS,Wd (f:= f) (t:=ZU) (by intro x _; simp)]
   calc ∑ b:β,(hS.toFinset.filter (λa=>f a=b)).card≤∑ _b:β,M:=by
         refine Z9 λb _=>?_
         have h1:((hS.toFinset.filter (λa=>f a=b):Finset α):Set α)=S∩f ⁻¹' {b}:=by ext a;simp
         rw[← VF,h1]
         exact hM b
     _=ZB β *M:=by simp
 · rw[Set.ncard_eq_toFinset_card S hS,Wd (f:= f) (t:=ZU) (by intro x _; simp)];exact Zv _
lemma jO {α β:Type*} (S:Set α) (f:α→β) (M:ℕ) (hM:∀ b,(S∩f ⁻¹' {b}).ncard≤M):S.ncard≤(f '' S).ncard*M:=by
 classical
 rcases S.finite_or_infinite with hS | hS
 · rw [Set.ncard_eq_toFinset_card S hS,Finset.card_eq_sum_card_image f hS.toFinset];have qK:(f '' S).ncard=(hS.toFinset.image f).card:=(by rw[← VF,Tu,Set.Finite.coe_toFinset]);rw[qK]
   calc ∑ b∈hS.toFinset.image f,(hS.toFinset.filter (λa=>f a=b)).card
       ≤∑ _b∈hS.toFinset.image f,M:=by refine Z9 (λb _=>?_);have h1:((hS.toFinset.filter (λa=>f a=b):Finset α):Set α)=S∩f ⁻¹' {b}:=(by ext a;simp);rw[← VF,h1];exact hM b
     _=(hS.toFinset.image f).card*M:=by simp
 · rw[Set.ncard_eq_toFinset_card S hS,Finset.card_eq_sum_card_image f hS.toFinset];exact Zv _
lemma i7 {α β:Type*} [Finite β] (S:Set α) (f:α→β) (hf:WP f S):S.ncard≤ZB β:=by have h:=YM (t:=(RG:Set β)) f (λ_ _=>Set.mem_univ _) hf;rwa[Set.ncard_univ]at h
lemma iJ {p a b:ℕ} (hp:1<p) (h:p^a≤p^b):a≤b:=by by_contra hc;push_neg at hc;have h1:p^(b+1)≤p^a:=Zk (by omega) hc;have h2:0<p^b:=X7 (SZ _ (by omega));rw[Xr]at h1;nlinarith
lemma uY {p n a c:ℕ} (hp:p.Prime) (ha:a∣p^n) (hc:c∣p^n) (hac:a∣c) (d6:a≠c):p*a≤ c:=by obtain ⟨i, -,rfl⟩:=(Yp hp).1 ha;obtain ⟨j, -,rfl⟩:=(Yp hp).1 hc;have hij:i≤j:=(X8 hp.one_lt).1 hac;have Q9:i≠j:=(λh=>d6 (by rw[h]));rw[← VG];exact Zk hp.pos (by omega)
lemma JO {M N:Type*} [Group M] [Group N] [Finite M] {p s b:ℕ} (hp:p.Prime) (f:M→*N) (hM:ZB M=p^s) (hb:p^b≤ZB f.range):ZB f.ker≤p^(s - b):=by have h1:ZB f.ker*ZB f.range=p^s:=(by have e:=YJ (QuotientGroup.quotientKerEquivRange f).toEquiv;rw[← e, ← hM];exact Z4 f.ker);obtain ⟨k, -,hk⟩:=(Yp hp).1 (⟨_,h1.symm⟩:ZB f.ker∣p^s);obtain ⟨j, -,hj⟩:=(Yp hp).1 (⟨ZB f.ker,by rw[mul_comm]; exact h1.symm⟩:ZB f.range∣p^s);rw[hk,hj, ← Xh]at h1;have hkj:k+j=s:=Zd hp.two_le h1;rw[hj]at hb;have hbj:b≤j:=iJ hp.one_lt hb;rw[hk];exact Zk hp.pos (by omega)
end BrCount
section BrSub
variable {L:Type*} [CommGroup L]
lemma rW [Finite L] (H K:Subgroup L):ZB ↥(H⊔K)≤ZB H*ZB K:=by rw[← W7];refine YO (λq:H×K=> (⟨(q.1:L)*q.2,UE q.1.2 q.2.2⟩:↥(H⊔K))) ?_;rintro ⟨x,hx⟩;obtain ⟨y,hy,z,hz,rfl⟩:=PS.mp hx;exact ⟨(⟨y,hy⟩,⟨z,hz⟩),rfl⟩
end BrSub
section BrSubCount
lemma oN {L:Type*} [Group L] [Finite L]:{H:Subgroup L | ZB H=1}.ncard≤1:=by
  have jo:{H:Subgroup L | ZB H=1}⊆{⊥}:=by intro H hH;exact Subgroup.eq_bot_of_card_eq H hH
  calc _≤({⊥}:Set (Subgroup L)).ncard:=Yk jo (Set.finite_singleton _)
    _=1:=P5 _
lemma oT {L:Type*} [Group L] [Finite L] {p e b:ℕ} (hp:p.Prime) (hL:ZB L=p^e) (hb:e<b):{H:Subgroup L | ZB H=p^b}.ncard=0:=by have he:{H:Subgroup L | ZB H=p^b}= ∅ :=(by ext H;simp only[UA,Rm,iff_false];intro hH;have h:=YC H;rw[hH,hL]at h;have:=(X8 hp.one_lt).1 h;omega);rw[he,Y3]
lemma AR {p:ℕ} (hp:p.Prime) (e:ℕ):
    ∀ (L:Type u) [CommGroup L] [Finite L],ZB L=p^e→∀ b:ℕ,
      {H:Subgroup L | ZB H=p^b}.ncard≤p^(b*(e+1 - b)):=by
  haveI:=Fact.mk hp
  induction e with
  | zero=>
    intro L _ _ hL b
    rcases Yj b with rfl | hb
    · simpa using oN (L:=L)
    · rw[oT hp hL hb];exact Zv _
  | succ e ih=>
    intro L _ _ hL b
    rcases Yj b with rfl | Fe
    · simpa using oN (L:=L)
    rcases XU (e+1) b with hbe | hbe
    · rw[oT hp hL hbe];exact Zv _
    obtain ⟨c,rfl⟩:∃ c,b= c+1:=⟨b - 1,by omega⟩
    obtain ⟨d,rfl⟩:∃ d,e= c+d:=⟨e - c,by omega⟩
    classical
    haveI:Finite (Subgroup L):=YH (λH:Subgroup L=> (H:Set L)) X6
    obtain ⟨M,hM⟩:=Sylow.exists_subgroup_card_pow_prime p (show p^(c+d)∣ZB L by rw[hL]; exact pow_dvd_pow p (XV _))
    haveI:Finite (Subgroup M):=YH (λH:Subgroup M=> (H:Set M)) X6
    have hMi:M.index =p:=by have h:=Z4 M;rw[hM,hL,Xr]at h;exact WR (XD hp.pos _) h
    have ac0:M≠⊤:=by intro h;rw[h,Subgroup.index_top]at hMi;exact hp.one_lt.ne hMi
    obtain ⟨t,htM⟩:∃ t,t∉M:=by by_contra d6;push_neg at d6;exact ac0 (Yo.2 λx _=>d6 x)
    set S1:={H:Subgroup L | ZB H=p^(c+1)∧H≤M} with Nl
    set S2:={H:Subgroup L | ZB H=p^(c+1)∧¬ H≤M} with Mo
    have qu:{H:Subgroup L | ZB H=p^(c+1)}=S1∪S2:=by ext H;simp only[Nl,Mo,Set.mem_union,UA];tauto
    have h1:S1.ncard≤p^((c+1)*(c+d+1 - (c+1))):=by refine WS ?_ (ih M hM (c+1));refine YM (λH=>H.subgroupOf M) ?_ ?_ (Zl _);(· rintro H ⟨hH,ME⟩;show ZB (H.subgroupOf M)=p^(c+1);rw[← hH];exact YJ (XM ME).toEquiv);· rintro H ⟨hH,ME⟩;have:=Sb.1 he;rwa[inf_of_le_left ME,inf_of_le_left aea]at this
    have Qk:∀ H∈S2,ZB ↥(M⊓H)=p^c:=by rintro H ⟨hH,ME⟩;have wO:M.relIndex H∣p:=hMi▸Subgroup.relIndex_dvd_index_of_normal (H:=M) (K:=H);have d6:M.relIndex H≠1:=(λh1=>ME (Subgroup.relIndex_eq_one.1 h1));have m9:M.relIndex H=p:=((Nat.dvd_prime hp).1 wO).resolve_left d6;have lT:=Z4 (M⊓H);have uj:=T7 (inf_le_right:M⊓H≤H);rw[Subgroup.inf_relIndex_right (H:=M) (K:=H),m9]at uj;have hc3:=Z4 H;rw[hH]at hc3;rw[← uj,hL]at lT;have hi:H.index≠0:=Subgroup.index_ne_zero_of_finite;have e1:(ZB ↥(M⊓H)*p)*H.index =(p^c*p)*H.index:=(by rw[← Xr,hc3,hL, ← lT];ring);have e2:=Yc (X7 hi) e1;exact Yc hp.pos e2
    have qO:∀ H∈S2,∃ y,y∈H∧t⁻¹*y∈M:=by rintro H ⟨hH,ME⟩;have cO:M≤H⊔M:=Z5;have d6:M≠H⊔M:=(λh=>ME (WM.trans h.symm.le));have adP:ZB M≠ZB ↥(H⊔M):=(λh=>d6 (YS cO h.symm.le));have hp1:=uY hp (n:= c+d+1) (by rw[← hL]; exact YC _) (by rw[← hL]; exact YC _) (WU cO) adP;have o9:H⊔M=⊤:=(by refine YS le_top ?_;rw[Yn,hL,Xr, ← hM,mul_comm];exact hp1);have ht:t∈H⊔M:=(by rw[o9];exact ZO t);obtain ⟨y,hy,z,hz,hyz⟩:=PS.1 ht;refine ⟨y,hy,?_⟩;have e:t⁻¹*y=z⁻¹:=(by rw[← hyz];group);rw[e];exact inv_mem hz
    let ch:Subgroup L→ L:=λH=>Rq (λy=>y∈H∧t⁻¹*y∈M)
    have hch:∀ H∈S2,ch H∈H∧t⁻¹*ch H∈M:=λH hH=>Sd (qO H hH)
    let f:Subgroup L→ Subgroup M:=λH=> (M⊓H).subgroupOf M
    have o_:∀ a:Subgroup M,(S2∩f ⁻¹' {a}).ncard≤p^d:=by
     intro a;rcases (S2∩f ⁻¹' {a}).eq_empty_or_nonempty with (he | ⟨H0,hH0,adZ⟩);(· rw[he,Y3];exact Zv _);obtain ⟨K,hK⟩:∃ K:Subgroup L,K=M⊓H0:=⟨_,rfl⟩;have hKc:ZB K=p^c:=(by rw[hK];exact Qk H0 hH0);have hKM:K≤M:=(by rw[hK];exact inf_le_left);have hfK:∀ H∈S2∩f ⁻¹' {a},M⊓H=K:=(by rintro H ⟨-,hHa⟩;have e:f H= f H0:=(show f H=a from hHa).trans (show f H0=a from adZ).symm;have e2:=Sb.1 e;rw[inf_of_le_left inf_le_left,inf_of_le_left inf_le_left]at e2;rw[hK];exact e2);have MJ:ZB ↥(M.map (ZG K))=p^d:=(by have e:=Subgroup.relIndex_ker (K:=M) (f:=ZG K);rw[YV]at e;have uj:=T7 hKM;rw[e,hMi]at uj;have lT:=Z4 K;rw[hKc, ← uj,hL]at lT;have h3:p^c*(ZB ↥(M.map (ZG K))*p)=p^c*(p^d*p):=(by rw[lT];ring);exact Yc hp.pos (WR (XD hp.pos c) h3));let Φ:Subgroup L→ L⧸K:=(λH=> ((t⁻¹*ch H:L):L⧸K));have n9:∀ H∈S2∩f ⁻¹' {a},Φ H∈((M.map (ZG K):Subgroup (L⧸K)):Set (L⧸K)):=(by intro H hH;exact Zj.2 ⟨t⁻¹*ch H,(hch H hH.1).2,rfl⟩);have fo:WP Φ (S2∩f ⁻¹' {a}):=by intro H hH H' hH' hΦ;obtain ⟨hy1, -⟩:=hch H hH.1;obtain ⟨ad8,adT⟩:=hch H' hH'.1;have acg:ZB H=p^(c+1):=hH.1.1;have O0:ZB H'=p^(c+1):=hH'.1.1;have hKH:K≤H:=(by rw[← hfK H hH];exact inf_le_right);have ael:K≤H':=(by rw[← hfK H' hH'];exact inf_le_right);have hq:(ch H)⁻¹*ch H'∈K:=(by have h0:=WX.1 hΦ;have e:(t⁻¹*ch H)⁻¹*(t⁻¹*ch H')=(ch H)⁻¹*ch H':=(by group);rwa[e]at h0);have hcH:ch H'∈H:=(by have e:ch H'= ch H*((ch H)⁻¹*ch H'):=(by group);rw[e];exact mul_mem hy1 (hKH hq));have ac1:ch H'∉K:=(by intro hc;have hcM:ch H'∈M:=hKM hc;apply htM;have e:t= ch H'*(t⁻¹*ch H')⁻¹:=(by group);rw[e];exact mul_mem hcM (inv_mem adT));obtain ⟨J,hJ⟩:∃ J:Subgroup L,J=K⊔YQ (ch H'):=⟨_,rfl⟩;have hJH:J≤H:=(by rw[hJ];exact sup_le hKH (UU.2 hcH));have ad1:J≤H':=(by rw[hJ];exact sup_le ael (UU.2 ad8));have hKJ:K≤J:=(by rw[hJ];exact WM);have aer :ZB K≠ZB J:=(by intro h;have h':=YS hKJ h.symm.le;apply ac1;rw[h',hJ];exact ZL (Xc _));have hpJ:=uY hp (n:= c+d+1) (by rw[← hL]; exact YC _) (by rw[← hL]; exact YC _) (WU hKJ) aer;have adG:J=H':=(by refine YS ad1 ?_;rw[O0,Xr, ← hKc,mul_comm];exact hpJ);have aeu:H'≤H:=(by rw[← adG];exact hJH);exact (YS aeu (by rw[acg,O0])).symm
     calc (S2∩f ⁻¹' {a}).ncard
         ≤((M.map (ZG K):Subgroup (L⧸K)):Set (L⧸K)).ncard:=YM Φ n9 fo (Zl _)
       _=p^d:=by rw[← Xt]; exact MJ
    have qK:(f '' S2).ncard≤p^(c*(c+d+1 - c)):=by refine WS (Yk ?_ (Zl _)) (ih M hM c);rintro _ ⟨H,hH,rfl⟩;show ZB ((M⊓H).subgroupOf M)=p^c;rw[← Qk H hH];exact YJ (XM inf_le_left).toEquiv
    have h2:S2.ncard≤(f '' S2).ncard*p^d:=jO S2 f _ o_
    have e1:c+d+1 - (c+1)=d:=by omega
    have e2:c+d+1 - c=d+1:=by omega
    have e3:c+d+1+1 - (c+1)=d+1:=by omega
    rw[e1]at h1
    rw[e2]at qK
    rw[e3,qu]
    calc (S1∪S2).ncard≤S1.ncard+S2.ncard:=Tj _ _
      _≤p^((c+1)*d)+p^(c*(d+1))*p^d:=Nat.add_le_add h1 (h2.trans (Za _ qK))
      _≤p^(c*d+ c+d)+p^(c*d+ c+d):=by refine Nat.add_le_add (Zk hp.pos ?_) (WT ?_);(· rw[add_mul,Wn];omega);· rw[← Xh];congr 1<;>ring
      _=2*p^(c*d+ c+d):=by ring
      _≤p*p^(c*d+ c+d):=Za _ hp.two_le
      _=p^((c+1)*(d+1)):=by rw[← VG];congr 1;ring
end BrSubCount
section BrProp42
variable {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
lemma Dk {X:Type*} [Finite X] (T:Set X) (x0:X) (kJ:x0∈T) (s:ℕ):{κ:Fin s→X | ∀ k,κ k∈T}.ncard≤T.ncard^s:=by
  classical
  let F:(Fin s→X)→(Fin s→T):=(λκ k=>if h:κ k∈T then ⟨κ k,h⟩ else ⟨x0,kJ⟩);have fo:WP F {κ:Fin s→X | ∀ k,κ k∈T}:=by intro κ hκ κ' hκ' he;funext k;have Bw:κ k∈T:=hκ k;have O4:κ' k∈T:=hκ' k;have e:= congrArg XJ (congrFun he k);have e1:((F κ k:T):X)=κ k:=(by show ((if h:κ k∈T then (⟨κ k,h⟩:T) else ⟨x0,kJ⟩:T):X)=κ k;rw[dif_pos Bw]);have e2:((F κ' k:T):X)=κ' k:=(by show ((if h:κ' k∈T then (⟨κ' k,h⟩:T) else ⟨x0,kJ⟩:T):X)=κ' k;rw[dif_pos O4]);rw[← e1, ← e2];exact e
  calc _≤ZB (Fin s→T):=i7 _ F fo
    _=T.ncard^s:=by rw[Xl,Xk,Xt]
lemma zP [Finite L2] [Finite L3] {p s3 n b:ℕ} (hp:p.Prime) (jN:ZB L3=p^s3) (hb:b≤ s3) (y:Fin n→ L2) (hy:ZA (ZF y)=⊤):{φ:L2→*L3 | ZB φ.range≤p^b}.ncard≤p^(b*(n+s3+1 - b)):=by
  classical
  haveI:=Fact.mk hp;haveI:Finite (Subgroup L3):=YH (λH:Subgroup L3=> (H:Set L3)) X6;set S:={φ:L2→*L3 | ZB φ.range≤p^b} with DH;have hext:∀ φ∈S,∃ K:Subgroup L3,ZB K=p^b∧φ.range≤K:=(by intro φ hφ;have hφ':ZB φ.range≤p^b:=hφ;obtain ⟨k, -,hk⟩:=(Yp hp).1 (show ZB φ.range∣p^s3 by rw[← jN]; exact YC _);rw[hk]at hφ';have hkb:k≤b:=iJ hp.one_lt hφ';exact Sylow.exists_subgroup_card_pow_prime_le p (show p^b∣ZB L3 by rw[jN]; exact pow_dvd_pow p hb) φ.range hk hkb);let f:(L2→*L3)→ Subgroup L3:=(λφ=>Rq (λK:Subgroup L3=>ZB K=p^b∧φ.range≤K));have hf:∀ φ∈S,ZB (f φ)=p^b∧φ.range≤f φ:=λφ hφ=>Sd (hext φ hφ)
  have hM:∀ K:Subgroup L3,(S∩f ⁻¹' {K}).ncard≤(p^b)^n:=by
   intro K;rcases (S∩f ⁻¹' {K}).eq_empty_or_nonempty with (he | ⟨φ0,hφ0S,hφ0K⟩);· rw[he,Y3];exact Zv _
   · have hK:ZB K=p^b:=(by have h0:=(hf φ0 hφ0S).1;rwa[show f φ0=K from hφ0K]at h0);have cI:∀ φ∈S∩f ⁻¹' {K},∀ i,φ (y i)∈K:=by rintro φ ⟨hφS,hφK⟩ i;have hφK':f φ=K:=hφK;rw[← hφK'];exact (hf φ hφS).2 ⟨y i,rfl⟩
     let F:(L2→*L3)→(Fin n→K):=λφ i=>
       if h:φ (y i)∈K then ⟨φ (y i),h⟩ else 1
     have fo:WP F (S∩f ⁻¹' {K}):=by intro φ hφ ψ hψ aei;apply XS hy;rintro _ ⟨i,rfl⟩;have h1:= congrFun aei i;have h2:((F φ i:K):L3)=φ (y i):=(by show ((if h:φ (y i)∈K then (⟨φ (y i),h⟩:K) else 1:K):L3)=φ (y i);rw[dif_pos (cI φ hφ i)]);have h3:((F ψ i:K):L3)=ψ (y i):=(by show ((if h:ψ (y i)∈K then (⟨ψ (y i),h⟩:K) else 1:K):L3)=ψ (y i);rw[dif_pos (cI ψ hψ i)]);rw[← h2, ← h3,h1]
     calc (S∩f ⁻¹' {K}).ncard≤ZB (Fin n→K):=i7 _ F fo
       _=ZB K^n:=by rw[Xl,Xk]
       _=(p^b)^n:=by rw[hK]
  have qK:(f '' S).ncard≤p^(b*(s3+1 - b)):=by refine WS (Yk ?_ (Zl _)) (AR hp s3 L3 jN b);rintro _ ⟨φ,hφ,rfl⟩;exact (hf φ hφ).1
  calc S.ncard≤(f '' S).ncard*(p^b)^n:=jO S f _ hM
    _≤p^(b*(s3+1 - b))*(p^b)^n:=Za _ qK
    _=p^(b*(n+s3+1 - b)):=by rw[← X5, ← Xh];congr 1;obtain ⟨d,rfl⟩:∃ d,s3=b+d:=⟨s3 - b,by omega⟩;rw[show b+d+1 - b=d+1 by omega,show n+(b+d)+1 - b=n+d+1 by omega];ring
lemma aaR [Finite L2] [Finite L3] {p s3 n b:ℕ} (hp:p.Prime)
    (jN:ZB L3=p^s3) (hb:b≤ s3) (y:Fin n→ L2)
    (hy:ZA (ZF y)=⊤) (s:ℕ):
    {κ :Fin s→(L2→*L3) | ∀ k,ZB (κ k).range≤p^b}.ncard≤
      p^(s*(b*(n+s3+1 - b))):=by
  haveI:Finite (L2→*L3):=YH (λf:L2→*L3=> (f:L2→ L3)) Yr
  have h1:(1:L2→*L3)∈{φ:L2→*L3 | ZB φ.range≤p^b}:=by show ZB (1:L2→*L3).range≤p^b;rw[MonoidHom.range_one,Wf];exact Nat.one_le_pow _ _ hp.pos
  calc _ ≤{φ:L2→*L3 | ZB φ.range≤p^b}.ncard^s:=
        Dk {φ:L2→*L3 | ZB φ.range≤p^b} 1 h1 s
    _≤(p^(b*(n+s3+1 - b)))^s:=XR (zP hp jN hb y hy) s
    _=p^(s*(b*(n+s3+1 - b))):=by rw[← X5,mul_comm]
end BrProp42
section BrBracket
variable {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
abbrev g4 (β:L1→*L1→*L2):Prop:=∀ x,β x x =1
abbrev f4 (β1:L1→*L1→*L2) (β2:L2→*L1→*L3):Prop:=∀ x y z,β2 (β1 x y) z*β2 (β1 y z) x*β2 (β1 z x) y=1
lemma h_ {β:L1→*L1→*L2} (hA:g4 β) (x y:L1):β y x =(β x y)⁻¹:=by have h:=hA (x*y);simp only[YP,Y8,hA x,hA y,Wn,UH]at h;exact Uv h
lemma nO (β:L1→*L1→*L2) (x y:L1) (n:ℕ):β (x^n) y=(β x y)^n:=by have h:=map_pow (β.flip y) x n;simpa[YB] using h
lemma Io (C:Subgroup L1) {β1 β1':L1→*L1→*L2} {β2 β2':L2→*L1→*L3} (hA:g4 β1) (Br :g4 β1') (hJ:f4 β1 β2) (hJ':f4 β1' β2') (dV:ZA {w | ∃ u∈C,∃ v∈C,β1 u v=w}=⊤) (h1:∀ x,∀ u∈C,β1 x u=β1' x u) (h2:∀ z,∀ u∈C,β2 z u=β2' z u):β2=β2':=by have key:∀ w∈{w | ∃ u∈C,∃ v∈C,β1 u v=w},β2 w=β2' w:=(by rintro _ ⟨u,hu,v,hv,rfl⟩;ext x;have e1:=hJ u v x;have e2:=hJ' u v x;have a1:β1 v x =β1' v x:=(by rw[h_ hA x v,h_ Br x v,h1 x v hv]);have a2:β2 (β1 v x) u=β2' (β1' v x) u:=(by rw[a1,h2 _ u hu]);have a3:β2 (β1 x u) v=β2' (β1' x u) v:=(by rw[h1 x u hu,h2 _ v hv]);have a4:β1' u v=β1 u v:=(h1 u v hv).symm;rw[a2,a3]at e1;rw[a4]at e2;exact Vm (Vm (e1.trans e2.symm)));exact XS dV key
lemma Gt (C:Subgroup L1) {κ:L2→*L1→*L3} {β β0:L1→*L1→*L2} {β2 β20:L2→*L1→*L3} (hA:g4 β) (BT:g4 β0) (hJ:f4 β β2) (hJ0:f4 β0 β20) (dV:ZA {w | ∃ u∈C,∃ v∈C,β u v=w}=⊤) (hκ:∀ z,∀ u∈C,β2 z u=κ z u) (hκ0:∀ z,∀ u∈C,β20 z u=κ z u) (MW:∀ x,∀ u∈C,β x u=β0 x u) {h:L1} (hh:h∈C) (x y:L1):κ (β x y) h=κ (β0 x y) h:=by have h22:β2=β20:=Io C hA BT hJ hJ0 dV MW (λz u hu=> (hκ z u hu).trans (hκ0 z u hu).symm);have e1:=hJ x y h;have e2:=hJ0 x y h;have b1:β y h=β0 y h:=MW y h hh;have b2:β h x =β0 h x:=(by rw[h_ hA x h,h_ BT x h,MW x h hh]);rw[b1,b2,h22]at e1;rw[← hκ _ h hh, ← hκ0 _ h hh,h22];exact Vm (Vm (e1.trans e2.symm))
lemma Lz {ι:Type*} {g:ι→ L1} (hg:ZA (ZF g)=⊤) {Cidx:Set ι} {β β':L1→*L1→*L2} (hA:g4 β) (Br :g4 β') (Pc:Finset (ι×ι)) (Gp:∀ i,∀ j∈Cidx,i=j∨(i,j)∈Pc∨(j,i)∈Pc) (hP:∀ q∈Pc,β (g q.1) (g q.2)=β' (g q.1) (g q.2)):∀ x,∀ u∈ZA (g '' Cidx),β x u=β' x u:=by have dV:∀ j∈Cidx,β.flip (g j)=β'.flip (g j):=(by intro j hj;apply XS hg;rintro _ ⟨i,rfl⟩;simp only[YB];rcases Gp i j hj with (rfl | h | h);(· exact (hA _).trans (Br _).symm);(· exact hP _ h);· exact hP _ h);intro x u hu;have cO:ZA (g '' Cidx)≤(β x).eqLocus (β' x):=(by rw[ZE];rintro _ ⟨j,hj,rfl⟩;show β x (g j)=β' x (g j);have:= congrArg (λφ:L1→*L2=>φ x) (dV j hj);simpa[YB] using this);exact cO hu
lemma Gw {ι:Type*} {g:ι→ L1} (hg:ZA (ZF g)=⊤) {Cidx:Set ι} {β β':L1→*L1→*L2} (hA:g4 β) (Br :g4 β') (Po:Finset (ι×ι)) (A6:∀ i j,i∉Cidx→j∉Cidx→i=j∨(i,j)∈Po∨(j,i)∈Po) (hC:∀ x,∀ u∈ZA (g '' Cidx),β x u=β' x u) (ED:∀ q∈Po,β (g q.1) (g q.2)=β' (g q.1) (g q.2)):β=β':=by have hgi:∀ i,β (g i)=β' (g i):=(by intro i;apply XS hg;rintro _ ⟨j,rfl⟩;by_cases hj:j∈Cidx;(· exact hC _ _ (ZD ⟨j,hj,rfl⟩));· by_cases hi:i∈Cidx;(· rw[h_ hA (g j) (g i),h_ Br (g j) (g i),hC _ _ (ZD ⟨i,hi,rfl⟩)]);· rw[h_ hA (g j) (g i),h_ Br (g j) (g i),hC _ _ (ZD ⟨i,hi,rfl⟩)];(· exact (hA _).trans (Br _).symm);(· exact ED _ h);· exact ED _ h);apply XS hg;rintro _ ⟨i,rfl⟩;exact hgi i
lemma Oq {L:Type*} [Group L] {K:Subgroup L} {x:L} [Decidable (x∈K)] (h:x∈K):((if hp:x∈K then (⟨x,hp⟩:K) else 1:K):L)=x:=by rw[dif_pos h]
lemma Ls [Finite L2] {ι:Type*} [DecidableEq ι] (g:ι→ L1)
    (hg:ZA (ZF g)=⊤) (Cidx:Set ι) (κ:L2→*L1→*L3) {h:L1}
    (hh:h∈ZA (g '' Cidx)) (Pc Po D:Finset (ι×ι))
    (Gp:∀ i,∀ j∈Cidx,i=j∨(i,j)∈Pc∨(j,i)∈Pc)
    (A6:∀ i j,i∉Cidx→j∉Cidx→i=j∨(i,j)∈Po∨(j,i)∈Po)
    (v:ι×ι→ L2):
    {β1 : L1→*L1→*L2 | g4 β1∧
        ZA {w | ∃ u∈ZA (g '' Cidx),
          ∃ u'∈ZA (g '' Cidx),β1 u u'=w}=⊤∧
        (∃ β2:L2→*L1→*L3,(∀ z,∀ u∈ZA (g '' Cidx),β2 z u=κ z u)∧f4 β1 β2)∧
        ∀ q∈D,β1 (g q.1) (g q.2)=v q}.ncard≤
      ZB L2^(Pc \ D).card*ZB (κ.flip h).ker^Po.card:=by
  classical
  set C:=ZA (g '' Cidx) with abN
  set S :={β1:L1→*L1→*L2 | g4 β1∧
        ZA {w | ∃ u∈C,∃ u'∈C,β1 u u'=w}=⊤∧
        (∃ β2:L2→*L1→*L3,(∀ z,∀ u∈C,β2 z u=κ z u)∧f4 β1 β2)∧
        ∀ q∈D,β1 (g q.1) (g q.2)=v q} with DH
  let fc:(L1→*L1→*L2)→(↥(Pc \ D)→ L2):=λβ q=>β (g q.1.1) (g q.1.2)
  have o_ : ∀ a,(S∩fc ⁻¹' {a}).ncard≤ZB (κ.flip h).ker^Po.card:=by
   intro a;rcases (S∩fc ⁻¹' {a}).eq_empty_or_nonempty with (he | ⟨β0,hβ0S,hβ0a⟩);· rw[he,Y3];exact Zv _
   · obtain ⟨BT, -,⟨β20,hκ0,hJ0⟩,hD0⟩:=hβ0S;have hβ0a':fc β0=a:=hβ0a;have IG:∀ β∈S∩fc ⁻¹' {a},∀ x,∀ u∈C,β x u=β0 x u:=(by rintro β ⟨⟨hA, -, -,hD⟩,hβa⟩;have hβa':fc β=a:=hβa;apply Lz hg hA BT Pc Gp;intro q hq;by_cases hqD:q∈D;(· rw[hD q hqD,hD0 q hqD]);· rw[hD q hqD,hD0 q hqD];exact congrFun (hβa'.trans hβ0a'.symm) ⟨q,hq'⟩);have j7:∀ β∈S∩fc ⁻¹' {a},∀ x y,β x y/β0 x y∈(κ.flip h).ker :=by intro β hβ x y;obtain ⟨⟨hA,dV,⟨β2,hκ,hJ⟩, -⟩, -⟩:=id hβ;rw[Zm,map_div,YB,YB,Gt C hA BT hJ hJ0 dV hκ hκ0 (IG β hβ) hh x y,div_self']
     let F:(L1→*L1→*L2)→(↥Po→(κ.flip h).ker):=λβ q=>
       if hq:β (g q.1.1) (g q.1.2)/β0 (g q.1.1) (g q.1.2)∈(κ.flip h).ker then
         ⟨_,hq⟩ else 1
     have hv:∀ β∈S∩fc ⁻¹' {a},∀ q:↥Po,((F β q:(κ.flip h).ker):L2)=β (g q.1.1) (g q.1.2)/β0 (g q.1.1) (g q.1.2):=(by intro β hβ q;exact Oq (j7 β hβ _ _));have fo:WP F (S∩fc ⁻¹' {a}):=by intro β hβ β' hβ' hF;have hpo:∀ q∈Po,β (g q.1) (g q.2)=β' (g q.1) (g q.2):=(by intro q hq;have e:= congrArg XJ (congrFun hF ⟨q,hq⟩);rw[hv β hβ ⟨q,hq⟩,hv β' hβ' ⟨q,hq⟩]at e;exact div_left_inj.mp e);obtain ⟨⟨hA, -⟩, -⟩:=id hβ;obtain ⟨⟨Br, -⟩, -⟩:=id hβ';exact Gw hg hA Br Po A6 (λx u hu=> (IG β hβ x u hu).trans (IG β' hβ' x u hu).symm) hpo
     calc (S∩fc ⁻¹' {a}).ncard≤ZB (↥Po→(κ.flip h).ker):=
           i7 _ F fo
       _=ZB (κ.flip h).ker^Po.card:=by rw[Xl,YA (α:=↥Po),WG]
  calc S.ncard≤ZB (↥(Pc \ D)→ L2)*ZB (κ.flip h).ker^Po.card:=
        G8 S fc _ o_
    _=ZB L2^(Pc \ D).card*ZB (κ.flip h).ker^Po.card:=by rw[Xl,YA (α:=↥(Pc \ D)),WG]
lemma aaO [Finite L2] {ι:Type*} [DecidableEq ι] {p s2 b:ℕ} (hp:p.Prime)
    (lH:ZB L2=p^s2) (g:ι→ L1)
    (hg:ZA (ZF g)=⊤) (Cidx:Set ι) (κ:L2→*L1→*L3) {h:L1}
    (hh:h∈ZA (g '' Cidx)) (hb:p^b≤ZB (κ.flip h).range)
    (Pc Po D:Finset (ι×ι))
    (Gp:∀ i,∀ j∈Cidx,i=j∨(i,j)∈Pc∨(j,i)∈Pc)
    (A6:∀ i j,i∉Cidx→j∉Cidx→i=j∨(i,j)∈Po∨(j,i)∈Po)
    (v:ι×ι→ L2):
    {β1 : L1→*L1→*L2 | g4 β1∧
        ZA {w | ∃ u∈ZA (g '' Cidx),
          ∃ u'∈ZA (g '' Cidx),β1 u u'=w}=⊤∧
        (∃ β2:L2→*L1→*L3,(∀ z,∀ u∈ZA (g '' Cidx),β2 z u=κ z u)∧f4 β1 β2)∧
        ∀ q∈D,β1 (g q.1) (g q.2)=v q}.ncard≤
      p^(s2*(Pc \ D).card+(s2 - b)*Po.card):=by
  refine WS (Ls g hg Cidx κ hh Pc Po D Gp A6 v) ?_
  rw[lH,Xh,X5,X5]
  exact VR _ (XR (JO hp _ lH hb) _)
lemma uh (s:ℕ):∀ r :ℕ,
    ((ZM r×ˢ ZM r).filter (λq:ℕ×ℕ=>q.1<q.2∧s≤q.1)).card=(r - s).choose 2
  | 0=>by simp
  | r + 1 =>by
    classical
    have qu:(ZM (r+1)×ˢ ZM (r+1)).filter
          (λq:ℕ×ℕ=>q.1<q.2∧s≤q.1)=
        (ZM r×ˢ ZM r).filter (λq:ℕ×ℕ=>q.1<q.2∧s≤q.1)∪
          (PV s r).image (λi=> (i,r)):=by
      ext ⟨i,j⟩
      simp only[ZI,XH,Zt,Finset.mem_union,Xp,OL,Tn.injEq]
      constructor
      · rintro ⟨⟨hi,hj⟩,hij,O3⟩;by_cases jZ:j< r;(· exact Y7 ⟨⟨by omega,jZ⟩,hij,O3⟩);· exact Y7 ⟨⟨by omega,jZ⟩,hij,O3⟩
      · rintro (⟨⟨hi,hj⟩,hij,O3⟩ | ⟨a,⟨Ot,har⟩,rfl,rfl⟩);(· exact ⟨⟨by omega,by omega⟩,hij,O3⟩);· exact ⟨⟨by omega,by omega⟩,hij,O3⟩
    have Jr :Disjoint ((ZM r×ˢ ZM r).filter (λq:ℕ×ℕ=>q.1<q.2∧s≤q.1)) ((PV s r).image (λi=> (i,r))):=(by rw[Rr];rintro ⟨i,j⟩ h1 h2;simp only[ZI,XH,Zt,Xp,OL,Tn.injEq]at h1 h2;obtain ⟨a, -, -,hj⟩:=h2;omega);have fo:Z8 (λi:ℕ=> (i,r)):=(λa b h=> (Tn.inj h).1);have hu:=Finset.card_union_add_card_inter ((ZM r×ˢ ZM r).filter (λq:ℕ×ℕ=>q.1<q.2∧s≤q.1)) ((PV s r).image (λi=> (i,r)));rw[Finset.disjoint_iff_inter_eq_empty.1 Jr,Pk,add_zero]at hu;rw[qu,hu,uh s r,XG _ fo,Nat.card_Ico];rcases XU r s with (h | h);(· rw[show r - s=0 by omega,show r+1 - s=0 by omega,T8]);· rw[show r - s=0 by omega,show r+1 - s=0 by omega,T8]
lemma jY (r s:ℕ):
    ((ZU:Finset (Fin r×Fin r)).filter
      (λq=>q.1<q.2∧¬ (q.1:ℕ)<s)).card=(r - s).choose 2:=by
  classical
  rw[← uh s r]
  have fo:Z8 (λq:Fin r×Fin r=> ((q.1:ℕ),(q.2:ℕ))):=by intro q1 q2 h;simp only[Tn.injEq]at h;exact V7 (YL h.1) (YL h.2)
  rw[← XG _ fo]
  congr 1
  ext ⟨i,j⟩
  simp only[Xp,ZI,Zb,true_and,XH,Zt,Tn.injEq]
  constructor
  · rintro ⟨q,⟨h1,h2⟩,rfl,rfl⟩;exact ⟨⟨q.1.2,q.2.2⟩,h1,not_lt.1 h2⟩
  · rintro ⟨⟨hi,hj⟩,hij,O3⟩;exact ⟨(⟨i,hi⟩,⟨j,hj⟩),⟨hij,not_lt.2 O3⟩,rfl,rfl⟩
lemma LL [Finite L2] {p r s s2 b:ℕ} (hp:p.Prime)
    (lH:ZB L2=p^s2) (g:Fin r→ L1)
    (hg:ZA (ZF g)=⊤) (κ:L2→*L1→*L3) {h:L1}
    (hh:h∈ZA (g '' {j | (j:ℕ)<s}))
    (hb:p^b≤ZB (κ.flip h).range) (D:Finset (Fin r×Fin r))
    (hD:∀ q∈D,q.1<q.2∧(q.1:ℕ)<s) (v:Fin r×Fin r→ L2):
    {β1 : L1→*L1→*L2 | g4 β1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β1 u u'=w}=⊤∧
        (∃ β2:L2→*L1→*L3,(∀ z,∀ u∈ZA (g '' {j | (j:ℕ)<s}),β2 z u=κ z u)∧f4 β1 β2)∧
        ∀ q∈D,β1 (g q.1) (g q.2)=v q}.ncard≤
      p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=by
  classical
  set T:=(ZU:Finset (Fin r×Fin r)).filter (λq=>q.1<q.2) with qz
  set Pc:=T.filter (λq=> (q.1:ℕ)<s) with Cn
  set Po:=T.filter (λq=> ¬ (q.1:ℕ)<s) with I7
  have Gp:∀ i,∀ j∈{j:Fin r | (j:ℕ)<s},i=j∨(i,j)∈Pc∨(j,i)∈Pc:=by intro i j hj;have mJ:(j:ℕ)<s:=hj;rcases Vq i j with (hij | hij | hij);(· refine XQ (Y7 ?_);rw[Cn,qz,ZI,ZI];exact ⟨⟨Zb _,hij⟩,Nat.lt_trans (show (i:ℕ)<j from hij) mJ⟩);(· exact Y7 hij);· refine XQ (XQ ?_);rw[Cn,qz,ZI,ZI];exact ⟨⟨Zb _,hij⟩,mJ⟩
  have A6:∀ i j,i∉{j:Fin r | (j:ℕ)<s}→j∉{j:Fin r | (j:ℕ)<s}→i=j∨(i,j)∈Po∨(j,i)∈Po:=by intro i j hi hj;have gN:¬ (i:ℕ)<s:=hi;have mJ:¬ (j:ℕ)<s:=hj;rcases Vq i j with (hij | hij | hij);(· refine XQ (Y7 ?_);rw[I7,qz,ZI,ZI];exact ⟨⟨Zb _,hij⟩,gN⟩);(· exact Y7 hij);· refine XQ (XQ ?_);rw[I7,qz,ZI,ZI];exact ⟨⟨Zb _,hij⟩,mJ⟩
  have main:=aaO hp lH g hg {j:Fin r | (j:ℕ)<s} κ hh hb Pc Po D Gp A6 v
  refine WS main (Zk hp.pos ?_)
  have GA:T.card=r.choose 2:=by have h0:=jY r 0;rw[UK]at h0;rw[← h0,qz];congr 1;ext q;simp
  have hT:Pc.card+Po.card=r.choose 2:=by rw[Cn,I7,Uh,GA]
  have ED:Po.card=(r - s).choose 2:=by rw[← jY r s,I7,qz];congr 1;ext q;simp
  have QC:D⊆Pc:=by intro q hq;rw[Cn,qz,ZI,ZI];exact ⟨⟨Zb _,(hD q hq).1⟩,(hD q hq).2⟩
  have hsd:(Pc \ D).card+D.card=Pc.card:=XX QC
  have vW:ZB (κ.flip h).range≤ZB L2:=YO _ (κ.flip h).rangeRestrict_surjective
  have Lc:b≤ s2:=iJ hp.one_lt (hb.trans (vW.trans lH.le))
  have key:∀ a o b c:ℕ,(b+ c)*a+ c* o≤(a+ o)*(b+ c) - o*b:=by intro a o b c;have e:(a+ o)*(b+ c)= o*b+((b+ c)*a+ c* o):=(by ring);rw[e,Yb]
  have e1:r.choose 2 - D.card=(Pc \ D).card+Po.card:=by omega
  rw[e1, ← ED]
  obtain ⟨c,hc⟩:∃ c,s2=b+ c:=⟨s2 - b,by omega⟩
  rw[hc,Yb]
  exact key _ _ _ _
lemma ab3 [Finite L1] [Finite L2] [Finite L3] {p r s s2 s3 n b:ℕ} (hp:p.Prime)
    (kB:s≤ r) (lH:ZB L2=p^s2) (jN:ZB L3=p^s3) (y:Fin n→ L2)
    (hy:ZA (ZF y)=⊤) (g:Fin r→ L1)
    (hg:ZA (ZF g)=⊤) (D:Finset (Fin r×Fin r))
    (hD:∀ q∈D,q.1<q.2∧(q.1:ℕ)<s) (v:Fin r×Fin r→ L2):
    {β : (L1→*L1→*L2)×(L2→*L1→*L3) | g4 β.1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
        f4 β.1 β.2∧
        (∀ j:Fin r,(j:ℕ)<s→ZB (β.2.flip (g j)).range≤p^b)∧
        (∃ h∈ZA (g '' {j | (j:ℕ)<s}),p^b≤ZB (β.2.flip h).range)∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q}.ncard≤
      p ^(s*(b*(n+s3+1 - b)))*
        p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=by
  classical
  haveI:Finite (L2→*L3):=YH (λf:L2→*L3=> (f:L2→ L3)) Yr
  haveI:Finite (L1→*L2):=YH (λf:L1→*L2=> (f:L1→ L2)) Yr
  haveI:Finite (L1→*L1→*L2):=YH (λf:L1→*L1→*L2=> (f:L1→(L1→*L2))) Yr
  set C:=ZA (g '' {j | (j:ℕ)<s}) with abN
  let c:Fin s→ L1:=λk=>g (RJ kB k)
  set BR :={β:(L1→*L1→*L2)×(L2→*L1→*L3) | g4 β.1∧
        ZA {w | ∃ u∈C,∃ u'∈C,β.1 u u'=w}=⊤∧
        f4 β.1 β.2∧
        (∀ j:Fin r,(j:ℕ)<s→ZB (β.2.flip (g j)).range≤p^b)∧
        (∃ h∈C,p^b≤ZB (β.2.flip h).range)∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q} with hBR
  rcases BR.eq_empty_or_nonempty with hBe | ⟨β1,hβ1⟩
  · rw[hBe,Y3];exact Zv _
  have aeg:b≤ s3:=by obtain ⟨-, -, -, -,⟨h1, -,tM⟩, -⟩:=id hβ1;have hr :ZB (β1.2.flip h1).range≤ZB L3:=T9 (H:=(β1.2.flip h1).range);exact iJ hp.one_lt (tM.trans (hr.trans jN.le))
  let ρ:(L1→*L1→*L2)×(L2→*L1→*L3)→(Fin s→(L2→*L3)):=λβ k=>β.2.flip (c k)
  have qK:(ρ '' BR).ncard≤p^(s*(b*(n+s3+1 - b))):=by refine WS (Yk ?_ (Zl _)) (aaR hp jN aeg y hy s (b:=b));rintro _ ⟨β,hβ,rfl⟩ k;obtain ⟨-, -, -,aet, -⟩:=id hβ;exact aet (RJ kB k) (by simp)
  have o_ : ∀ a,(BR∩ρ ⁻¹' {a}).ncard≤p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=by
   intro a;rcases (BR∩ρ ⁻¹' {a}).eq_empty_or_nonempty with (he | ⟨β0,hβ0,hβ0a⟩);· rw[he,Y3];exact Zv _
   · obtain ⟨-, -, -, -,⟨h0,hh0,Fe⟩, -⟩:=id hβ0;have hβ0a':ρ β0=a:=hβ0a;have hsl:∀ β∈BR∩ρ ⁻¹' {a},∀ z,∀ u∈C,β.2 z u=β0.2 z u:=by rintro β ⟨-,hβa⟩ z u hu;have hβa':ρ β=a:=hβa;have dV:∀ j:Fin r,(j:ℕ)<s→β.2.flip (g j)=β0.2.flip (g j):=(by intro j hj;have e:= congrFun (hβa'.trans hβ0a'.symm) ⟨(j:ℕ),hj⟩;change β.2.flip (c ⟨(j:ℕ),hj⟩)=β0.2.flip (c ⟨(j:ℕ),hj⟩) at e;have e2:c ⟨(j:ℕ),hj⟩=g j:= congrArg g (YL rfl);rw[e2]at e;exact e);have cO:C≤(β.2 z).eqLocus (β0.2 z):=(by rw[abN,ZE];rintro _ ⟨j,hj,rfl⟩;show β.2 z (g j)=β0.2 z (g j);have:= congrArg (λφ:L2→*L3=>φ z) (dV j hj);simpa[YB] using this);exact cO hu
     let S43:Set (L1→*L1→*L2):={β1 | g4 β1∧
       ZA {w | ∃ u∈C,∃ u'∈C,β1 u u'=w}=⊤∧
       (∃ β2:L2→*L1→*L3,(∀ z,∀ u∈C,β2 z u=β0.2 z u)∧f4 β1 β2)∧
       ∀ q∈D,β1 (g q.1) (g q.2)=v q}
     have n9:∀ β∈BR∩ρ ⁻¹' {a},W9 β∈S43:=(by intro β hβ;obtain ⟨⟨hA,dV,hJ, -, -,hDv⟩, -⟩:=id hβ;exact ⟨hA,dV,⟨β.2,hsl β hβ,hJ⟩,hDv⟩);have fo:WP W9 (BR∩ρ ⁻¹' {a}):=by intro β hβ β' hβ' h1;obtain ⟨⟨hA,dV,hJ, -⟩, -⟩:=id hβ;obtain ⟨⟨Br, -,hJ', -⟩, -⟩:=id hβ';have p8:β.1=β'.1:=h1;have h2:β.2=β'.2:=Io C hA Br hJ hJ' dV (λx u _=>by rw[p8]) (λz u hu=> (hsl β hβ z u hu).trans (hsl β' hβ' z u hu).symm);exact V7 p8 h2
     calc (BR∩ρ ⁻¹' {a}).ncard≤S43.ncard:=
           YM W9 n9 fo (Zl _)
       _≤_:=LL hp lH g hg β0.2 hh0 Fe D hD v
  calc BR.ncard≤(ρ '' BR).ncard*p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=
        jO BR ρ _ o_
    _≤p^(s*(b*(n+s3+1 - b)))*p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=Za _ qK
end BrBracket
section BrBreadth
variable {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
noncomputable def jh (p:ℕ) (κ:L2→*L1→*L3) (C:Subgroup L1):ℕ:=sSup {k | ∃ u∈C,p^k≤ZB (κ.flip u).range}
lemma tq [Finite L3] (p:ℕ) (κ:L2→*L1→*L3) (C:Subgroup L1):{k | ∃ u∈C,p^k≤ZB (κ.flip u).range}.Nonempty:=⟨0,show ∃ u∈C,p^0≤ZB (κ.flip u).range from ⟨1,C.one_mem,by rw[Y6]; exact Xi⟩⟩
lemma tZ [Finite L3] {p s3:ℕ} (hp:p.Prime) (jN:ZB L3=p^s3) (κ:L2→*L1→*L3) (C:Subgroup L1):∀ k∈{k | ∃ u∈C,p^k≤ZB (κ.flip u).range},k≤ s3:=by rintro k ⟨u, -,hk⟩;exact iJ hp.one_lt (hk.trans ((T9 (H:=(κ.flip u).range)).trans jN.le))
lemma zS [Finite L3] {p s3:ℕ} (hp:p.Prime) (jN:ZB L3=p^s3) (κ:L2→*L1→*L3) (C:Subgroup L1):∃ h∈C,p^jh p κ C≤ZB (κ.flip h).range:=Nat.sSup_mem (tq p κ C) ⟨s3,tZ hp jN κ C⟩
lemma GU [Finite L3] {p s3:ℕ} (hp:p.Prime) (jN:ZB L3=p^s3) (κ:L2→*L1→*L3) (C:Subgroup L1):jh p κ C≤ s3:= csSup_le (tq p κ C) (tZ hp jN κ C)
lemma n3 [Finite L3] {p s3:ℕ} (hp:p.Prime) (jN:ZB L3=p^s3) (κ:L2→*L1→*L3) (C:Subgroup L1) {u:L1} (hu:u∈C):ZB (κ.flip u).range≤p^jh p κ C:=by obtain ⟨k, -,hk⟩:=(Yp hp).1 (show ZB (κ.flip u).range∣p^s3 by rw[← jN]; exact YC _);rw[hk];exact Zk hp.pos (le_csSup ⟨s3,tZ hp jN κ C⟩ (show ∃ v∈C,p^k≤ZB (κ.flip v).range from ⟨u,hu,hk.ge⟩))
lemma Jn [Finite L2] [Finite L3] {p s2 s3:ℕ} (hp:p.Prime) (lH:ZB L2=p^s2) (jN:ZB L3=p^s3) (κ:L2→*L1→*L3) (C:Subgroup L1):jh p κ C≤ s2:=by obtain ⟨h, -,hh⟩:=zS hp jN κ C;have hr :ZB (κ.flip h).range≤ZB L2:=YO _ (κ.flip h).rangeRestrict_surjective;exact iJ hp.one_lt (hh.trans (hr.trans lH.le))
lemma zV {L:Type*} [CommGroup L] [Finite L] {ι:Type*} (H:ι→ Subgroup L) (M:ℕ):∀ I:Finset ι,(∀ i∈I,ZB (H i)≤M)→ZB ↥(I.sup H)≤M^I.card:=by
 classical
 intro I;refine Xn I ?_ ?_;(· intro _;rw[Finset.sup_empty,Wf,Pk,Y6]);· intro a I ha ih hM;rw[Finset.sup_insert,Se,if_neg ha,Xr,mul_comm];exact (rW _ _).trans (Zr (hM a (Finset.mem_insert_self a I)) (ih λi hi=>hM i (Finset.mem_insert_of_mem hi)))
lemma Fw [Finite L3] {p r s s3:ℕ} (hp:p.Prime) (kB:s≤ r) (jN:ZB L3=p^s3) (κ:L2→*L1→*L3) (g:Fin r→ L1) (Bh:ZA {w | ∃ z,∃ u∈ZA (g '' {j | (j:ℕ)<s}),κ z u=w}=⊤):s3≤ s*jh p κ (ZA (g '' {j | (j:ℕ)<s})):=by
  classical
  let c:Fin s→ L1:=(λk=>g (RJ kB k));have hc:∀ j:Fin r,∀ hj:(j:ℕ)<s,c ⟨(j:ℕ),hj⟩=g j:=(λj hj=>congrArg g (YL rfl));have aa9:(⊤:Subgroup L3)≤ZU.sup (λk=> (κ.flip (c k)).range):=(by rw[← Bh,ZE];rintro _ ⟨z,u,hu,rfl⟩;have cO:ZA (g '' {j | (j:ℕ)<s})≤(ZU.sup (λk=> (κ.flip (c k)).range)).comap (κ z):=(by rw[ZE];rintro _ ⟨j,hj,rfl⟩;rw[Xb,Zp];have mJ:(j:ℕ)<s:=hj;have cI:κ z (g j)∈(κ.flip (c ⟨(j:ℕ),mJ⟩)).range:=(by rw[hc j mJ];exact ⟨z,YB _ _ _⟩);exact OV (f:=λk=> (κ.flip (c k)).range) (b:=⟨(j:ℕ),mJ⟩) (Zb _) cI);exact cO hu);have dS:ZB L3≤(p^jh p κ (ZA (g '' {j | (j:ℕ)<s})))^s:=(by have h1:=zV (λk=> (κ.flip (c k)).range) (p^jh p κ (ZA (g '' {j | (j:ℕ)<s}))) ZU (λk _=>n3 hp jN κ _ (ZD ⟨RJ kB k,by simp,rfl⟩));rw[Y4,Zz]at h1;rw[← Yn (G:=L3)];exact (YG aa9).trans h1);rw[jN, ← X5]at dS;have h2:=iJ hp.one_lt dS;rw[mul_comm]at h2;exact h2
lemma Gq [Finite L2] [Finite L3] {p r s s2 s3:ℕ} (hp:p.Prime) (kB:s≤ r) (lH:ZB L2=p^s2) (jN:ZB L3=p^s3) (κ:L2→*L1→*L3) (g:Fin r→ L1) (Bh:ZA {w | ∃ z,∃ u∈ZA (g '' {j | (j:ℕ)<s}),κ z u=w}=⊤):s3≤ s*jh p κ (ZA (g '' {j | (j:ℕ)<s}))∧jh p κ (ZA (g '' {j | (j:ℕ)<s}))≤ min s2 s3:=⟨Fw hp kB jN κ g Bh,le_min (Jn hp lH jN κ _) (GU hp jN κ _)⟩
lemma qd [Finite L1] [Finite L2] [Finite L3]:Finite ((L1→*L1→*L2)×(L2→*L1→*L3)):=by haveI:Finite (L1→*L2):=YH (λf:L1→*L2=> (f:L1→ L2)) Yr;haveI:Finite (L1→*L3):=YH (λf:L1→*L3=> (f:L1→ L3)) Yr;haveI:Finite (L1→*L1→*L2):=YH (λf:L1→*L1→*L2=> (f:L1→(L1→*L2))) Yr;haveI:Finite (L2→*L1→*L3):=YH (λf:L2→*L1→*L3=> (f:L2→(L1→*L3))) Yr;infer_instance
lemma Ju [Finite L1] [Finite L2] [Finite L3] {p r s s2 s3 n b:ℕ}
    (hp:p.Prime) (kB:s≤ r) (lH:ZB L2=p^s2) (jN:ZB L3=p^s3)
    (y:Fin n→ L2) (hy:ZA (ZF y)=⊤) (g:Fin r→ L1)
    (hg:ZA (ZF g)=⊤) (D:Finset (Fin r×Fin r))
    (hD:∀ q∈D,q.1<q.2∧(q.1:ℕ)<s) (v:Fin r×Fin r→ L2):
    {β : (L1→*L1→*L2)×(L2→*L1→*L3) | g4 β.1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
        f4 β.1 β.2∧
        jh p β.2 (ZA (g '' {j | (j:ℕ)<s}))=b∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q}.ncard≤
      p ^(s*(b*(n+s3+1 - b)))*
        p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=by
  have:=qd (L1:=L1) (L2:=L2) (L3:=L3)
  refine WS (Yk ?_ (Zl _)) (ab3 hp kB lH jN y hy g hg D hD v)
  rintro β ⟨hA,dV,hJ,hb,hDv⟩
  refine ⟨hA,dV,hJ,?_,?_,hDv⟩
  · intro j hj;rw[← hb];exact n3 hp jN β.2 _ (ZD ⟨j,hj,rfl⟩)
  · rw[← hb];exact zS hp jN β.2 _
lemma rG {ι α:Type*} [DecidableEq ι] (I:Finset ι) (T:ι→ Set α):(⋃ i∈I,T i).ncard≤∑ i∈I,(T i).ncard:=by refine Xn I ?_ ?_;(· simp);· rw[← hb];rw[Sh,TV ha];exact (Tj _ _).trans (TE ih _)
lemma Os [Finite L1] [Finite L2] [Finite L3] {p r s s2 s3 n:ℕ}
    (hp:p.Prime) (kB:s≤ r) (lH:ZB L2=p^s2) (jN:ZB L3=p^s3)
    (y:Fin n→ L2) (hy:ZA (ZF y)=⊤) (g:Fin r→ L1)
    (hg:ZA (ZF g)=⊤) (D:Finset (Fin r×Fin r))
    (hD:∀ q∈D,q.1<q.2∧(q.1:ℕ)<s) (v:Fin r×Fin r→ L2):
    {β : (L1→*L1→*L2)×(L2→*L1→*L3) | g4 β.1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
        f4 β.1 β.2∧
        ZA {w | ∃ z,∃ u∈ZA (g '' {j | (j:ℕ)<s}),β.2 z u=w}=⊤∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q}.ncard≤
      ∑ b ∈(ZM (min s2 s3+1)).filter (λb=>s3≤ s*b),
        p ^(s*(b*(n+s3+1 - b)))*
          p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=by
  classical
  have:=qd (L1:=L1) (L2:=L2) (L3:=L3)
  set I:=(ZM (min s2 s3+1)).filter (λb=>s3≤ s*b) with hI
  obtain ⟨T,hT⟩:∃ T:ℕ→ Set ((L1→*L1→*L2)×(L2→*L1→*L3)),T=λb=>
    {β | g4 β.1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
        f4 β.1 β.2∧
        jh p β.2 (ZA (g '' {j | (j:ℕ)<s}))=b∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q}:=⟨_,rfl⟩
  have jo :{β:(L1→*L1→*L2)×(L2→*L1→*L3) | g4 β.1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
        f4 β.1 β.2∧
        ZA {w | ∃ z,∃ u∈ZA (g '' {j | (j:ℕ)<s}),β.2 z u=w}=⊤∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q}⊆ ⋃ b∈I,T b:=by
    rintro β ⟨hA,dV,hJ,Bh,hDv⟩
    obtain ⟨h51,nW⟩:=Gq hp kB lH jN β.2 g Bh
    refine VJ.2 ⟨jh p β.2 (ZA (g '' {j | (j:ℕ)<s})),?_,?_⟩
    · rw[hI,ZI,Zt];exact ⟨Ws nW,h51⟩
    · rw[hT];exact ⟨hA,dV,hJ,rfl,hDv⟩
  calc _≤(⋃ b∈I,T b).ncard:=Yk jo (Zl _)
    _≤∑ b∈I,(T b).ncard:=rG I T
    _≤_:=Z9 λb _=>by rw[hT];exact Ju hp kB lH jN y hy g hg D hD v
lemma Ij {Γ:Type*} [Finite Γ] {ι:Type*} [DecidableEq ι] {p m3:ℕ} (hΓ:ZB Γ=p^m3) (P D:Finset (ι×ι)) (hDP:D⊆P) (c0:ι×ι→Γ):{c:ι×ι→Γ | ∀ q,q∉P \ D→ c q= c0 q}.ncard≤p^((P.card - D.card)*m3):=by
  classical
  let F:(ι×ι→Γ)→(↥(P \ D)→Γ):=(λc q=>c q.1);have fo:WP F {c:ι×ι→Γ | ∀ q,q∉P \ D→ c q= c0 q}:=(by intro c hc c' hc' he;funext q;by_cases hq:q∈P \ D;(· exact congrFun he ⟨q,hq⟩);· rw[hc q hq,hc' q hq]);have hk:(P \ D).card=P.card - D.card:=by have:=XX hDP;omega
  calc _≤ZB (↥(P \ D)→Γ):=i7 _ F fo
    _=p^((P.card - D.card)*m3):=by rw[Xl,YA (α:=↥(P \ D)),WG,hk,hΓ, ← X5];ring
lemma rH {Γ:Type*} [Finite Γ] {p r m3:ℕ} (hΓ:ZB Γ=p^m3)
    (D:Finset (Fin r×Fin r)) (hD:∀ q∈D,q.1<q.2) (c0:Fin r×Fin r→Γ):
    {c :Fin r×Fin r→Γ | ∀ q,q∉(ZU.filter (λq:Fin r×Fin r=>q.1<q.2)) \ D→
      c q= c0 q}.ncard≤p^((r.choose 2 - D.card)*m3):=by
  classical
  have GA:(ZU.filter (λq:Fin r×Fin r=>q.1<q.2)).card=r.choose 2:=by have h0:=jY r 0;rw[UK]at h0;rw[← h0];congr 1;ext q;simp
  have hDP:D⊆ZU.filter (λq:Fin r×Fin r=>q.1<q.2):=by intro q hq;rw[ZI];exact ⟨Zb _,hD q hq⟩
  have h:=Ij hΓ _ D hDP c0
  rwa[GA]at h
end BrBreadth
section BrLemma61
variable {L1 L2:Type*} [CommGroup L1] [CommGroup L2]
def yI {A B:Type*} [CommGroup A] [CommGroup B] (γ:A→*A→*B) (S:Subgroup A):Subgroup B:=ZA {w | ∃ a∈S,∃ b∈S,γ a b=w}
lemma B7 {A B:Type*} [CommGroup A] [CommGroup B] [Finite A] [Finite B] {p k:ℕ} (hp:p.Prime) (γ:A→*A→*B) (hA:g4 γ) (hk:ZB A=p^k):ZB (ZA {w | ∃ a b:A,γ a b=w})≤p^k.choose 2:=by
  classical
  haveI:=Tf A
  have main:∀ T:Finset A,∀ j,ZB (ZA (T:Set A))=p^j→ZB (yI γ (ZA (T:Set A)))≤p^j.choose 2:=by
   intro T;refine Xn T ?_ ?_;· intro j _;have rP:yI γ (ZA ((∅ :Finset A):Set A))=⊥:=(by rw[eq_bot_iff,yI,ZE];rintro _ ⟨a,ha,b, -,rfl⟩;simp only[Finset.coe_empty,Sz,WB]at ha;rw[ha,X9,UL];exact Yl _);rw[rP,Wf];exact Nat.one_le_pow _ _ hp.pos
   · intro x T _ ih j hj;set S':=ZA (T:Set A) with aeK;set S:=ZA ((insert x T:Finset A):Set A) with DH;have hS:S=ZA {x}⊔S':=(by rw[DH,Ve,Set.insert_eq,S7]);have aev:ZB S'∣p^k:=(by rw[← hk];exact YC S');obtain ⟨j', -,mJ⟩:=(Yp hp).1 aev;have IH:=ih j' mJ;have cO:S'≤S:=(by rw[hS]; exact Z5);by_cases heq:S'=S;· rw[← heq,mJ]at hj;have Ez:j'=j:=Zd hp.two_le hj;rw[← heq, ← Ez];exact IH
     · intro x T _ ih j hj;have wO:=WU cO;rw[mJ,hj]at wO;rw[mJ,hj]at d6;have h1:j'≤j:=(X8 hp.one_lt).1 wO;have h2:j'≠j:=(λh'=>d6 (by rw[h']));have f5:j'+1≤j:=(by omega);let R:=S'.map (γ.flip x);set Qs:=yI γ S'⊔R with hQs;have f1:∀ b∈S,γ x b∈Qs:=(by have hc:S≤Qs.comap (γ x):=(by rw[hS];refine sup_le ?_ ?_;(· rw[ZE,V0];show γ x x∈Qs;rw[hA x];exact Yl _);· intro b' GK;show γ x b'∈Qs;rw[h_ hA b' x];exact ZL (PH _ (Zj.2 ⟨b',GK,YB _ _ _⟩)));exact λb hb=>hc hb);have f2:∀ a'∈S',∀ b∈S,γ a' b∈Qs:=(by intro a' uu;have hc:S≤Qs.comap (γ a'):=(by rw[hS];refine sup_le ?_ ?_;(· rw[ZE,V0];show γ a' x∈Qs;exact ZL (Zj.2 ⟨a',uu,YB _ _ _⟩));· intro b' GK;show γ a' b'∈Qs;exact ZK (ZD ⟨a',uu,b',GK,rfl⟩));exact λb hb=>hc hb);have f3:∀ b∈S,S≤Qs.comap (γ.flip b):=(by intro b hb;rw[hS];refine sup_le ?_ ?_;(· rw[ZE,V0];show γ.flip b x∈Qs;rw[YB];exact f1 b hb);· intro a' uu;show γ.flip b a'∈Qs;rw[YB];exact f2 a' uu b hb);have jo:yI γ S≤Qs:=(by rw[yI,ZE];rintro _ ⟨a,ha,b,hb,rfl⟩;have:= f3 b hb ha;rw[Zp,YB]at this;exact this);have hR:ZB R≤ZB S':=YO _ (MonoidHom.subgroupMap_surjective (γ.flip x) S')
       calc ZB (yI γ S)≤ZB ↥Qs:=YG jo
         _≤ZB (yI γ S')*ZB R:=rW _ _
         _≤p^j'.choose 2*p^j':=Zr IH (hR.trans mJ.le)
         _=p^(j'+1).choose 2:=by rw[Uq,U6,Xh,mul_comm]
         _≤p^j.choose 2:=Zk hp.pos (Nat.choose_le_choose 2 f5)
  have key:=main ZU k (by rw[W8,X4,
    Yn,hk])
  have e:yI γ (ZA ((ZU:Finset A):Set A))=ZA {w | ∃ a b:A,γ a b=w}:=(by rw[W8,X4,yI];congr 1;ext w;simp);rw[← e];exact key
lemma Qz [Finite L1] [Finite L2] {p δ:ℕ} (hp:p.Prime) (β:L1→*L1→*L2) (hA:g4 β) (dV:ZA (ZF (λq:L1×L1=>β q.1 q.2))=⊤) (hd:ZB (powMonoidHom p:L1→*L1).range=p^δ):ZB (powMonoidHom p:L2→*L2).range≤p^δ.choose 2:=by
  classical
  set P:=(powMonoidHom p:L1→*L1).range with hP;have Qy:∀ a:P,∃ x:L1,x^p=(a:L1):=λa=>(by obtain ⟨x,hx⟩:=RW.1 a.2;exact ⟨x,hx⟩);let r :P→ L1:=(λa=>XP (Qy a));have hr :∀ a,r a^p=(a:L1):=(λa=>Ym (Qy a));have adB:∀ k:L1,k^p=1→∀ b:P,β k (b:L1)=1:=(by intro k hk b;obtain ⟨y,hy⟩:=Qy b;rw[← hy,map_pow, ← nO,hk,X9,UL]);let γ:P→*P→*L2:=WL (λa=> (β (r a)).comp P.subtype) (by intro a a';ext b;simp only[Y0,UF,Y8];have hk:(r (a*a')*(r a*r a')⁻¹)^p=1:=(by rw[mul_pow,inv_pow,mul_pow,hr,hr,hr];simp);have h0:=adB _ hk b;simp only[YP,Wq,Y8,MonoidHom.inv_apply]at h0;exact mul_inv_eq_one.mp h0);have hγ:∀ a b:P,γ a b=β (r a) (b:L1):=λa b=>rfl
  have hAγ:g4 γ:=by
   intro a;rw[hγ];conv_lhs=>rw[← hr a]
   rw[map_pow,hA (r a),one_pow]
  have hQ:(powMonoidHom p:L2→*L2).range≤ZA {w | ∃ a b:P,γ a b=w}:=by
    have h1:ZA (ZF (λq:L1×L1=>β q.1 q.2))≤(ZA {w | ∃ a b:P,γ a b=w}).comap (powMonoidHom p):=by
      rw[ZE];rintro _ ⟨⟨x,y⟩,rfl⟩;show powMonoidHom p (β x y)∈ZA {w | ∃ a b:P,γ a b=w};rw[powMonoidHom_apply];apply ZD;let ax:P:=⟨x^p,x,rfl⟩;let ay:P:=⟨y^p,y,rfl⟩;refine ⟨ax,ay,?_⟩;have e1:r ax^p=x^p:=hr ax
      calc γ ax ay=β (r ax) (y^p):=rfl
        _=(β (r ax) y)^p:=map_pow _ _ _
        _=β (r ax^p) y:=(nO β _ y p).symm
        _=β (x^p) y:=by rw[e1]
        _=(β x y)^p:=nO β x y p
    rw[dV]at h1;rintro _ ⟨z,rfl⟩;exact h1 (ZO z)
  calc ZB (powMonoidHom p:L2→*L2).range
      ≤ZB (ZA {w | ∃ a b:P,γ a b=w}):=YG hQ
    _≤p^δ.choose 2:=B7 hp γ hAγ hd
lemma Ea {L:Type*} [CommGroup L] [Finite L] {n:ℕ} (hn:0<n) (adx:∀ z:L,z^n=1) (T:Finset L) (hT:ZA (T:Set L)=⊤):ZB L≤n^T.card:=by
 classical
 have main:∀ T:Finset L,ZB (ZA (T:Set L))≤n^T.card:=(by intro T;refine Xn T ?_ ?_;(· simp);· intro x T hx ih;rw[Ve,Set.insert_eq,S7,Se,if_neg hx,Xr,mul_comm];refine WS (rW _ _) (Zr ?_ ih);rw[← Subgroup.zpowers_eq_closure,OU];exact orderOf_le_of_pow_eq_one hn (adx x));have h:=main T;rwa[hT,Yn]at h
lemma abo [Finite L1] [Finite L2] {p δ:ℕ} (hp:p.Prime) (β:L1→*L1→*L2) (dV:ZA (ZF (λq:L1×L1=>β q.1 q.2))=⊤) (hd:ZB (powMonoidHom p:L1→*L1).range=p^δ) (T:Finset L2) (hT:ZA (T:Set L2)=⊤):ZB L2≤p^((δ+1)*T.card):=by have hx:∀ x:L1,x^(p^(δ+1))=1:=(by intro x;have h1:(⟨x^p,x,rfl⟩:(powMonoidHom p:L1→*L1).range)^ZB (powMonoidHom p:L1→*L1).range=1:=TY;rw[hd]at h1;have h2:= congrArg XJ h1;simp only[Vg,S8]at h2;rw[VG,X5];exact h2);have hz:∀ z:L2,z^(p^(δ+1))=1:=(by have cO:ZA (ZF (λq:L1×L1=>β q.1 q.2))≤(powMonoidHom (p^(δ+1)):L2→*L2).ker :=(by rw[ZE];rintro _ ⟨⟨x,y⟩,rfl⟩;show (β x y)^(p^(δ+1))=1;rw[← nO,hx,X9,UL]);rw[dV]at cO;intro z;exact (Zm).1 (cO (ZO z)));have h:=Ea (X7 (SZ _ hp.ne_zero)) hz T hT;rwa[← X5]at h
end BrLemma61
section BrGroup
variable {G:Type u} [Group G]
lemma xZ {H:Type*} [Group H] (N:Subgroup H) [N.Normal] {x y:H} (h:x*y⁻¹∈N):ZG N x =ZG N y:=by have h1:ZG N (x*y⁻¹)=1:=(by rw[← Zm,YV];exact h);rw[YP,Wq]at h1;exact mul_inv_eq_one.mp h1
lemma Cu {A B:Subgroup G} [(B.subgroupOf A).Normal] (h:∀ x∈A,∀ y∈A,⁅x,y⁆∈B) (a b:A⧸B.subgroupOf A):a*b=b*a:=by obtain ⟨x,rfl⟩:=YI (B.subgroupOf A) a;obtain ⟨y,rfl⟩:=YI (B.subgroupOf A) b;rw[← YP, ← YP];apply xZ;rw[ZT];show (x:G)*(y:G)*((y:G)*(x:G))⁻¹∈B;have e:(x:G)*(y:G)*((y:G)*(x:G))⁻¹=⁅(x:G),(y:G)⁆:=(by simp only[commutatorElement_def];group);rw[e];exact h _ x.2 _ y.2
variable (G) in
def gW:Type u:=lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1)
variable (G) in
def oH:Type u:=lcs G 2⧸(lcs G 3).subgroupOf (lcs G 2)
noncomputable instance gW.instCommGroup:CommGroup (gW G):={ (inferInstance:Group (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))) with mul_comm:=Cu (A:=lcs G 1) (B:=lcs G 2) (λx hx y hy=>bC (by norm_num) (dY hx hy)) }
noncomputable instance oH.instCommGroup:CommGroup (oH G):={ (inferInstance:Group (lcs G 2⧸(lcs G 3).subgroupOf (lcs G 2))) with mul_comm:=Cu (A:=lcs G 2) (B:=lcs G 3) (λx hx y hy=>bC (by norm_num) (dY hx hy)) }
instance gW.instFinite [Finite G]:Finite (gW G):=inferInstanceAs (Finite (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1)))
instance oH.instFinite [Finite G]:Finite (oH G):=inferInstanceAs (Finite (lcs G 2⧸(lcs G 3).subgroupOf (lcs G 2)))
variable (G) in
noncomputable def gd:lcs G 1→*gW G:=ZG ((lcs G 2).subgroupOf (lcs G 1))
variable (G) in
noncomputable def jI:lcs G 2→* oH G:=ZG ((lcs G 3).subgroupOf (lcs G 2))
lemma nF:Zn (gd G):=YI ((lcs G 2).subgroupOf (lcs G 1))
lemma jS (w:lcs G 1):gd G w=1↔(w:G)∈lcs G 2:=by have hk:(gd G).ker=(lcs G 2).subgroupOf (lcs G 1):=YV ((lcs G 2).subgroupOf (lcs G 1));rw[← Zm,hk,ZT]
lemma jR (w:lcs G 2):jI G w=1↔(w:G)∈lcs G 3:=by have hk:(jI G).ker=(lcs G 3).subgroupOf (lcs G 2):=YV ((lcs G 3).subgroupOf (lcs G 2));rw[← Zm,hk,ZT]
lemma Jh {a b:lcs G 1} (h:(a:G)*(b:G)⁻¹∈lcs G 2):gd G a=gd G b:=by have h1:gd G (a*b⁻¹)=1:=(jS _).2 h;rw[YP,Wq]at h1;exact mul_inv_eq_one.mp h1
lemma GI {a b:lcs G 2} (h:(a:G)*(b:G)⁻¹∈lcs G 3):jI G a=jI G b:=by have h1:jI G (a*b⁻¹)=1:=(jR _).2 h;rw[YP,Wq]at h1;exact mul_inv_eq_one.mp h1
def uW (w:lcs G 1) (y:G):lcs G 2:=⟨⁅(w:G),y⁆,a8 w.2 y⟩
lemma D3 (x y z:G):gd G (cw x (y *z))=gd G (cw x y)*gd G (cw x z):=by
 rw[← YP];apply Jh;show ⁅x,y *z⁆*(⁅x,y⁆*⁅x,z⁆)⁻¹∈lcs G 2;rw[jF];have hc:⁅y,⁅x,z⁆⁆∈lcs G 2:=bF y (bF (n:=0) x (ZO z))
 have e:⁅x,y⁆*⁅y,⁅x,z⁆⁆*⁅x,z⁆*(⁅x,y⁆*⁅x,z⁆)⁻¹=
     ⁅x,y⁆*⁅y,⁅x,z⁆⁆*⁅x,y⁆⁻¹:=by group
 rw[e];exact TJ inferInstance _ hc _
lemma FU (x x' y:G):gd G (cw (x*x') y)=gd G (cw x y)*gd G (cw x' y):=by rw[mul_comm (gd G (cw x y)), ← YP];apply Jh;show ⁅x*x',y⁆*(⁅x',y⁆*⁅x,y⁆)⁻¹∈lcs G 2;rw[gX];have e:⁅x,⁅x',y⁆⁆*⁅x',y⁆*⁅x,y⁆*(⁅x',y⁆*⁅x,y⁆)⁻¹=⁅x,⁅x',y⁆⁆:=(by group);rw[e];exact bF x (bF (n:=0) x' (ZO y))
lemma Cw (w:lcs G 1) (y z:G):jI G (uW w (y *z))=jI G (uW w y)*jI G (uW w z):=by
 rw[← YP];apply GI;show ⁅(w:G),y *z⁆*(⁅(w:G),y⁆*⁅(w:G),z⁆)⁻¹∈lcs G 3;rw[jF];have hc:⁅y,⁅(w:G),z⁆⁆∈lcs G 3:=bF y (a8 w.2 z)
 have e:⁅(w:G),y⁆*⁅y,⁅(w:G),z⁆⁆*⁅(w:G),z⁆*(⁅(w:G),y⁆*⁅(w:G),z⁆)⁻¹=
     ⁅(w:G),y⁆*⁅y,⁅(w:G),z⁆⁆*⁅(w:G),y⁆⁻¹:=by group
 rw[e];exact TJ inferInstance _ hc _
lemma Ed (w w':lcs G 1) (y:G):jI G (uW (w*w') y)=jI G (uW w y)*jI G (uW w' y):=by
 rw[mul_comm (jI G (uW w y)), ← YP];apply GI;show ⁅(w:G)*(w':G),y⁆*(⁅(w':G),y⁆*⁅(w:G),y⁆)⁻¹∈lcs G 3;rw[gX]
 have e:⁅(w:G),⁅(w':G),y⁆⁆*⁅(w':G),y⁆*⁅(w:G),y⁆*
     (⁅(w':G),y⁆*⁅(w:G),y⁆)⁻¹=⁅(w:G),⁅(w':G),y⁆⁆:=by group
 rw[e];exact bF (w:G) (a8 w'.2 y)
noncomputable def v6 (x:G):G→*gW G:=WL (λy=>gd G (cw x y)) (λy z=>D3 x y z)
noncomputable def vZ (w:lcs G 1):G→* oH G:=WL (λy=>jI G (uW w y)) (λy z=>Cw w y z)
lemma aaj (x x':G):v6 (x*x')=v6 x*v6 x':=by ext y;rw[Y8];exact FU x x' y
lemma aai (w w':lcs G 1):vZ (w*w')=vZ w*vZ w':=by ext y;rw[Y8];exact Ed w w' y
lemma EH {A:Type*} [CommGroup A] (f f':G→*A):YN (f*f')=YN f*YN f':=by apply Tv;ext y;simp only[Y0,Y8,Abelianization.lift_apply_of]
variable (G) in
noncomputable def Ao:Abelianization G→*Abelianization G→*gW G:=
  Abelianization.lift (WL (λx =>YN (v6 x)) (λx x'=>by show YN (v6 (x*x'))=YN (v6 x)*YN (v6 x');rw[aaj,EH]))
variable (G) in
noncomputable def F5:gW G→*Abelianization G→* oH G:=
  QuotientGroup.lift ((lcs G 2).subgroupOf (lcs G 1))
    (MonoidHom.mk' (λw=>YN (vZ w)) (λw w'=>by show YN (vZ (w*w'))=YN (vZ w)*YN (vZ w');rw[aai,EH]))
    (by intro w hw;rw[Zm];apply Tv;ext y;show jI G (uW w y)=1;rw[jR];rw[ZT]at hw;exact a8 hw y)
lemma zW (x y:G):Ao G (ZJ x) (ZJ y)=gd G (cw x y):=rfl
lemma qP (w:lcs G 1) (z:G):F5 G (gd G w) (ZJ z)=jI G (uW w z):=rfl
lemma jz:Zn (ZJ:G→*Abelianization G):=λa=>QuotientGroup.induction_on a λx => ⟨x,rfl⟩
instance ab1 [Finite G]:Finite (Abelianization G):=Zy _ jz
lemma Nw:g4 (Ao G):=by intro a;obtain ⟨x,rfl⟩:=jz a;rw[zW,jS];show ⁅x,x⁆∈lcs G 2;rw[commutatorElement_self];exact Yl _
lemma C8:
    ZA (ZF (λq:Abelianization G×Abelianization G=>
      Ao G q.1 q.2))=⊤:=by
  set K:=ZA (ZF (λq:Abelianization G×Abelianization G=>Ao G q.1 q.2)) with hK
  have hcw:∀ a b:G,cw a b∈K.comap (gd G):=by intro a b;rw[Zp];exact ZD ⟨(ZJ a,ZJ b),rfl⟩
  have cO:commutator G≤(K.comap (gd G)).map (lcs G 1).subtype:=by rw[commutator_eq_closure,ZE];rintro _ ⟨a,b,rfl⟩;exact Zj.2 ⟨cw a b,hcw a b,rfl⟩
  rw[Yo]
  intro q _
  obtain ⟨w,rfl⟩:=nF q
  have hw:(w:G)∈commutator G:=by rw[e8];exact w.2
  obtain ⟨w',Et,hww⟩:=Zj.1 (cO hw)
  have:w'=w:=Zu hww
  rw[← this]
  exact Et
lemma Mv (a b c:G):⁅⁅a,b⁆,b*c*b⁻¹⁆*⁅⁅b,c⁆,c*a*c⁻¹⁆*⁅⁅c,a⁆,a*b*a⁻¹⁆=1:=by simp only[commutatorElement_def];group
lemma po {w:G} (hw:w∈lcs G 1) (y z:G):⁅w,z⁆*⁅w,y *z*y⁻¹⁆⁻¹∈lcs G 3:=by
 have e:y *z*y⁻¹=⁅y,z⁆*z:=(by simp only[commutatorElement_def];group);rw[e,jF];have h1:⁅w,⁅y,z⁆⁆∈lcs G 3:=dY (a:=1) (b:=1) hw (b7 y z);have h2:⁅⁅y,z⁆,⁅w,z⁆⁆∈lcs G 3:=bC (show 3≤1+2+1 by norm_num) (dY (a:=1) (b:=2) (b7 y z) (a8 hw z))
 have e2:⁅w,z⁆*(⁅w,⁅y,z⁆⁆*⁅⁅y,z⁆,⁅w,z⁆⁆*⁅w,z⁆)⁻¹=
     ⁅⁅y,z⁆,⁅w,z⁆⁆⁻¹*⁅w,⁅y,z⁆⁆⁻¹:=by group
 rw[e2];exact mul_mem (inv_mem h2) (inv_mem h1)
lemma Q8:f4 (Ao G) (F5 G):=by intro a b c;obtain ⟨x,rfl⟩:=jz a;obtain ⟨y,rfl⟩:=jz b;obtain ⟨z,rfl⟩:=jz c;rw[zW,zW,zW,qP,qP,qP, ← YP, ← YP,jR];show ⁅⁅x,y⁆,z⁆*⁅⁅y,z⁆,x⁆*⁅⁅z,x⁆,y⁆∈lcs G 3;have h1:=po (b7 x y) y z;have h2:=po (b7 y z) z x;have h3:=po (b7 z x) x y;have key:ZG (lcs G 3) (⁅⁅x,y⁆,z⁆*⁅⁅y,z⁆,x⁆*⁅⁅z,x⁆,y⁆)=1:=(by rw[YP,YP,xZ _ h1,xZ _ h2,xZ _ h3, ← YP, ← YP,Mv,X9]);rwa[← Zm,YV]at key
variable {p:ℕ} [hp:Fact p.Prime] [Finite G]
lemma xQ:ZB (lcs G 1)=ZB (lcs G 2)*ZB (gW G):=by have h1:=Z4 ((lcs G 2).subgroupOf (lcs G 1));have h2:=YJ (XM (bC (D:=G) (show 1≤2 by norm_num))).toEquiv;rw[h2]at h1;exact h1.symm
lemma Q3 (hG:IsPGroup p G):ZB (powMonoidHom p:gW G→*gW G).range *p^r2 p G=ZB (gW G):=by have hQ:IsPGroup p (gW G):=(hG.to_subgroup (lcs G 1)).to_quotient _;have h1:(cE p (gW G)).index =p^ZV (gW G):= oc hQ;have h2:ZV (gW G)=r2 p G:=m_ hG;have h3:cE p (gW G)=(powMonoidHom p:gW G→*gW G).range:=(by apply le_antisymm;(· refine sup_le ?_ ?_;(· rw[ZE];rintro _ ⟨g,rfl⟩;exact ⟨g,rfl⟩);· rw[WE,Z7];intro g1 _ g2 _;rw[commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm g1 g2)];exact Yl _);· refine sup_le ?_ ?_;exact ZK (ZD ⟨g,rfl⟩));rw[h3,h2]at h1;rw[← h1];exact Z4 _
lemma EO (hG:IsPGroup p G):
    ZB (powMonoidHom p:Abelianization G→*Abelianization G).range=
      p^j9 p G:=by
 have hK:DK p G (cE p G)=(powMonoidHom p:Abelianization G→*Abelianization G).range:=by apply le_antisymm _ Z5;refine sup_le ?_ YD;rw[Subgroup.map_sup];refine sup_le ?_ ?_;(· rw[XT,ZE];rintro _ ⟨_,⟨g,rfl⟩,rfl⟩;exact ⟨ZJ g,(map_pow ZJ g p).symm⟩);· rw[Subgroup.map_le_iff_le_comap];intro x hx;rw[Zp];have h1:ZJ x =1:=(by rw[← Zm,WV];exact hx);rw[h1];exact Yl _
 have hV:(DK p G (cE p G)).index =p^ZV G:=Nq hG
 have hAb:ZB (Abelianization G)=p^(ZV G+j9 p G):=by rw[← pj hG, ← e8];rfl
 have h1:=Z4 (DK p G (cE p G))
 rw[hV,hAb,hK,Xh,mul_comm (p^ZV G)]at h1
 exact Yc (X7 (SZ _ hp.out.ne_zero)) h1
lemma F9 (hG:IsPGroup p G):ZB (lcs G 1)≤ZB (lcs G 2)*p^(r2 p G+(j9 p G).choose 2):=by have h61:=Qz hp.out (Ao G) Nw C8 (EO hG);rw[xQ, ← Q3 hG,Xh,mul_comm (p^r2 p G)];exact VR _ (Za _ h61)
lemma JP (hG:IsPGroup p G):ZB (lcs G 1)≤ZB (lcs G 2)*p^(r2 p G*(j9 p G+1)):=by obtain ⟨T,GA,hT⟩:=SN (gW G);have h:=abo hp.out (Ao G) C8 (EO hG) T hT;have hr :ZV (gW G)=r2 p G:=m_ hG;rw[GA,hr,mul_comm]at h;rw[xQ];exact VR _ h
end BrGroup
section BrTransport
variable {G:Type u} [Group G] {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
noncomputable def qV (e1:Abelianization G≃*L1) (e2:gW G≃*L2):L1→*L1→*L2:=
  MonoidHom.mk' (λx => (e2.toMonoidHom.comp (Ao G (e1.symm x))).comp e1.symm.toMonoidHom) (λx x'=>by ext z;simp[Y0,Y8,YP])
noncomputable def t5 (e1:Abelianization G≃*L1) (e2:gW G≃*L2) (e3:oH G≃*L3):
    L2→*L1→*L3:=
  MonoidHom.mk' (λx => (e3.toMonoidHom.comp (F5 G (e2.symm x))).comp e1.symm.toMonoidHom) (λx x'=>by ext z;simp[Y0,Y8,YP])
variable (e1:Abelianization G≃*L1) (e2:gW G≃*L2) (e3:oH G≃*L3)
lemma qM (x y:L1):qV e1 e2 x y=e2 (Ao G (e1.symm x) (e1.symm y)):=rfl
lemma qN (z:L2) (x:L1):t5 e1 e2 e3 z x =e3 (F5 G (e2.symm z) (e1.symm x)):=rfl
lemma DG (a b:G):qV e1 e2 (e1 (ZJ a)) (e1 (ZJ b))=e2 (gd G (cw a b)):=by rw[qM,Yv,Yv,zW]
lemma Qg (w:lcs G 1) (c:G):t5 e1 e2 e3 (e2 (gd G w)) (e1 (ZJ c))=e3 (jI G (uW w c)):=by rw[qN,Yv,Yv,qP]
lemma aaZ:g4 (qV e1 e2):=by intro x;rw[qM,Nw,X9]
lemma Jp:f4 (qV e1 e2) (t5 e1 e2 e3):=by intro x y z;rw[qM,qM,qM,qN,qN,qN,Yv,Yv,Yv, ← YP e3, ← YP e3,Q8 (G:=G) (e1.symm x) (e1.symm y) (e1.symm z),X9]
lemma LH {G':Type u} [Group G'] (e1':Abelianization G'≃*L1) (e2':gW G'≃*L2) (hT:qV e1 e2=qV e1' e2') {ι:Type*} (a:ι→G) (a':ι→G') (ha:∀ i,e1 (ZJ (a i))=e1' (ZJ (a' i))) (j k:ι):e2 (gd G (cw (a j) (a k)))=e2' (gd G' (cw (a' j) (a' k))):=by rw[← DG e1 e2, ← DG e1' e2',hT,ha j,ha k]
lemma LW {G':Type u} [Group G'] (e1':Abelianization G'≃*L1) (e2':gW G'≃*L2) (e3':oH G'≃*L3) (hT:t5 e1 e2 e3=t5 e1' e2' e3') (w:lcs G 1) (w':lcs G' 1) (hw:e2 (gd G w)=e2' (gd G' w')) (c:G) (c':G') (hc:e1 (ZJ c)=e1' (ZJ c')):e3 (jI G (uW w c))=e3' (jI G' (uW w' c')):=by rw[← Qg e1 e2 e3, ← Qg e1' e2' e3',hT,hw,hc]
end BrTransport
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section CNT3Defs
def fF (m r1 r2 s lam m2 m3 r3:ℕ):Set FiniteGrp.{0}:=
  {G | ZB G=2^m∧
    (⊤:Subgroup G).lowerCentralSeries 2≠⊥∧
    (⊤:Subgroup G).lowerCentralSeries 3=⊥∧
    ZV G=r1∧
    Group.rank ((⊤:Subgroup G).lowerCentralSeries 1⧸((⊤:Subgroup G).lowerCentralSeries 2).subgroupOf ((⊤:Subgroup G).lowerCentralSeries 1))=r2∧
    sInf {k | ∃ H:Subgroup G,(⊤:Subgroup G).lowerCentralSeries 1=
      ⁅H,H⁆⊔(⊤:Subgroup G).lowerCentralSeries 2∧ZV H=k}=s∧
    ((⊤:Subgroup G).lowerCentralSeries 1).index =2^(r1+lam)∧
    ZB ((⊤:Subgroup G).lowerCentralSeries 1)=2^m2∧
    ZB ((⊤:Subgroup G).lowerCentralSeries 2)=2^m3∧
    ZV ((⊤:Subgroup G).lowerCentralSeries 2)=r3}
def f7 (m r1 r2 s lam m2 m3 r3:ℕ):Set (Quotient (YF FiniteGrp.{0})):=Yd (YF FiniteGrp.{0}) '' fF m r1 r2 s lam m2 m3 r3
def kC (r1 r2 r3 lam m2 m3:ℕ):ℕ:=(r1*m2+(r1 - 1)*lam)+(r2*m3+(r2 - 1)*(m2 - m3 - r2))+(r3 - 1)*(m3 - r3)
noncomputable def ow (r1 r2 s m2 m3 b2:ℕ):ℝ:=((r1.choose 2:ℝ) - r2)*m2+(b2:ℝ)*((s:ℝ)*((r2:ℝ)+m3 - b2+1) - ((r1 - s).choose 2:ℝ))
def w5 (r1 r2 s lam m2 m3:ℕ):Prop:=2≤ s∧s≤ r1∧s - 1≤ r2∧r2≤ s.choose 2∧m2 - m3 - r2≤lam.choose 2∧m2 - m3≤ r2*(lam+1)
def Lk:Prop:=∀ m r1 r2 s lam m2 m3 r3:ℕ,¬ w5 r1 r2 s lam m2 m3→ f7 m r1 r2 s lam m2 m3 r3= ∅
end CNT3Defs
section CNT3Bridge
variable (G:Type u) [Group G] [Finite G]
noncomputable def zg:ℕ:=sInf {k | ∃ H:Subgroup G,lcs G 1=⁅H,H⁆⊔lcs G 2∧ZV H=k}
lemma FI (H:Subgroup G):⁅H,H⁆⊔lcs G 2≤lcs G 1:=by refine sup_le ?_ (bC (by norm_num));rw[← e8,WE];exact XE le_top le_top
lemma z6:zg G=bD G:=by
 apply le_antisymm
 · have d6:{k | ∃ u:Fin k→G,
       lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔
         lcs G 2}.Nonempty:=by
     let e:Fin (ZB G)→G:=(Xz G).symm
     have he:ZF e=RG:=U3 _
     refine ⟨ZB G,e,?_⟩
     rw[he,X4]
     exact WM
   obtain ⟨u,hu⟩:=Wr d6;have cI:ZV (ZA (ZF u))∈{k | ∃ H:Subgroup G,lcs G 1=⁅H,H⁆⊔lcs G 2∧ZV H=k}:=⟨_,le_antisymm hu (FI G _),rfl⟩;have h1:=WK cI;have h2:=(Ri (congrArg ZA (JG u))).le.trans (u8 (JN u) _);unfold zg bD;exact h1.trans h2
 · have ad_:{k | ∃ H:Subgroup G,lcs G 1=⁅H,H⁆⊔lcs G 2∧ZV H=k}.Nonempty:=⟨_,⊤,(sup_eq_left.mpr (bC (by norm_num):lcs G 2≤lcs G 1)).symm,rfl⟩;obtain ⟨H,hH,hk⟩:=Wr ad_;obtain ⟨x,hx⟩:=B8 H;unfold zg bD;apply WK;refine ⟨λi=>x i.val,?_⟩
   have e:ZF (λi:Fin (sInf {k | ∃ H:Subgroup G,
       lcs G 1=⁅H,H⁆⊔lcs G 2∧ZV H=k})=>x i.val)=
       x '' ZH (ZV H):=by
     rw[hk]
     ext y
     constructor
     · rintro ⟨i,rfl⟩;exact ⟨i.val,i.isLt,rfl⟩
     · rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩
   rw[e,hx];exact hH.le
variable {G}
lemma zF [Fact (Vd 2)] (hG:IsPGroup 2 G):ZV (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))=r2 2 G:=m_ hG
lemma wA [Fact (Vd 2)] (hG:IsPGroup 2 G) (lam:ℕ):(lcs G 1).index =2^(ZV G+lam)↔j9 2 G=lam:=by constructor;(· intro h;have h':=(pj hG).symm.trans h;have:=Zd (Tw 2) h';omega);· rintro rfl;exact pj hG
end CNT3Bridge
section CNT3Mem
variable {m r1 r2 s lam m2 m3 r3:ℕ}
lemma jc [Fact (Vd 2)] (G:FiniteGrp.{0}):
    G ∈ fF m r1 r2 s lam m2 m3 r3↔
      ZB G=2^m∧lcs G 2≠⊥∧lcs G 3=⊥∧ZV G=r1∧OMA.SimsLite.r2 2 G=r2∧
        bD G=s∧j9 2 G=lam∧ZB (lcs G 1)=2^m2∧
        ZB (lcs G 2)=2^m3∧ZV (lcs G 2)=r3:=by
 unfold fF
 constructor
 · rintro ⟨hc,h3,h4,jB,rE,hs,abf,w9,EU,hr3⟩;have hp:IsPGroup 2 G:=YK hc;refine ⟨hc,h3,h4,jB,(zF hp).symm.trans rE,(z6 G).symm.trans hs,?_,w9,EU,hr3⟩;have h:(lcs G 1).index =2^(ZV G+lam):=(by rw[jB];exact abf);exact (wA hp lam).mp h
 · rintro ⟨hc,h3,h4,jB,rE,hs,hl,w9,EU,hr3⟩;have hp:IsPGroup 2 G:=YK hc;refine ⟨hc,h3,h4,jB,(zF hp).trans rE,(z6 G).trans hs,?_,w9,EU,hr3⟩;have h:=(wA hp lam).mpr hl;rw[jB]at h;exact h
lemma CZ {G:FiniteGrp.{0}} (hG:G∈fF m r1 r2 s lam m2 m3 r3):m=r1+lam+m2:=by obtain ⟨hc, -, -, -, -, -,abf,w9, -, -⟩:=hG;have h:=Z4 ((⊤:Subgroup G).lowerCentralSeries 1);rw[abf,w9,hc, ← Xh]at h;have:=Zd (Tw 2) h;omega
lemma s7:(f7 m r1 r2 s lam m2 m3 r3).Finite:=by unfold f7;refine Ka (m:=m) Ze _ ?_;intro G hG;refine ⟨hG.1,?_⟩;intro h;apply hG.2.1;rw[eq_bot_iff, ← h];exact bC (by norm_num)
end CNT3Mem
section Lk
lemma y5 [Fact (Vd 2)] {G:Type u} [Group G] [Finite G] {m:ℕ}
    (dS:ZB G=2^m) (h3:lcs G 2≠⊥):
    2 ≤bD G∧bD G≤ZV G∧bD G - 1≤ r2 2 G∧
      r2 2 G≤(bD G).choose 2∧
      ZB (lcs G 1)≤ZB (lcs G 2)*2^(r2 2 G+(j9 2 G).choose 2)∧
      ZB (lcs G 1)≤ZB (lcs G 2)*2^(r2 2 G*(j9 2 G+1)):=by
 have hG:IsPGroup 2 G:=YK dS
 have wL:lcs G 1≠⊥:=by intro h;apply h3;rw[eq_bot_iff, ← h];exact bC (by norm_num)
 obtain ⟨u,d,X,r,bU, -⟩:=qZ Ze dS wL
 obtain ⟨h1,h2,h3'⟩:=Alt2.Jw (p:=2) hG
 exact ⟨bU,h3',by omega,h2,F9 hG,JP hG⟩
variable {m r1 r2 s lam m2 m3 r3:ℕ}
lemma wT {G:FiniteGrp.{0}} (hG:G∈fF m r1 r2 s lam m2 m3 r3):w5 r1 r2 s lam m2 m3:=by have:Fact (Vd 2):=⟨Ze⟩;have hG':=(jc G).mp hG;obtain ⟨hc,h3, -,jB,rE,hs,hl,w9,EU, -⟩:=hG';obtain ⟨c1,c2,c3,c4,c5,c6⟩:=y5 hc h3;rw[hs]at c1 c2 c3 c4;rw[jB]at c2;rw[rE]at c3 c4 c5 c6;rw[hl]at c5 c6;rw[w9,EU, ← Xh]at c5 c6;have e5:= OMA.SimsLite.lD (p:=2) (Tw 2) c5;have e6:= OMA.SimsLite.lD (p:=2) (Tw 2) c6;refine ⟨c1,c2,c3,c4,?_,?_⟩<;>omega
end Lk
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section Mult3Defs
end Mult3Defs
section Mult3Bridge
variable {m r1 r2 s lam m2 m3 r3 z k:ℕ}
end Mult3Bridge
namespace Mult3
open Module
section CoreCent
variable {F V W:Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
def gz (B:V→ₗ[F] V→ₗ[F] W) (U:Submodule F V):Submodule F V where
  carrier :={v | ∀ u∈U,B v u=0}
  add_mem':=by intro a b ha hb u hu;rw[map_add,WH,ha u hu,hb u hu,add_zero]
  zero_mem':=by intro u _;rw[map_zero,LinearMap.zero_apply]
  smul_mem':=by intro c a ha u hu;rw[map_smul,RK,ha u hu,smul_zero]
lemma wc {B:V→ₗ[F] V→ₗ[F] W} {U:Submodule F V} {v:V}:v∈gz B U↔∀ u∈U,B v u=0:=U8
lemma yW (B:V→ₗ[F] V→ₗ[F] W) (hB:∀ x,B x x =0) (x y:V):B x y= - B y x:=by have h:=hB (x+y);simp only[map_add,WH,hB,zero_add,add_zero]at h;exact eq_neg_of_add_eq_zero_right h
lemma B3 [FiniteDimensional F V] (B:V→ₗ[F] V→ₗ[F] W) (hB:∀ x,B x x =0) (U:Submodule F V) (hU:Alt2.jg B U) (nW:∀ U':Submodule F V,Alt2.jg B U'→ finrank F U≤finrank F U'):gz B U⊓U=⊥:=by rw[eq_bot_iff];intro v hv;rw[VS];by_contra hv0;obtain ⟨hvK,hvU⟩:=U7.mp hv;have acI:=wc.mp hvK;have aeA:(⟨v,hvU⟩:U)≠0:=(by intro h;apply hv0;have:= congrArg XJ h;exact this);obtain ⟨C,hC⟩:=SU (F ∙ (⟨v,hvU⟩:U));have FN:finrank F (F ∙ (⟨v,hvU⟩:U))+finrank F C= finrank F U:=Submodule.finrank_add_eq_of_isCompl hC;rw[finrank_span_singleton aeA]at FN;have Ny:finrank F (C.map U.subtype)= finrank F C:=Submodule.finrank_map_subtype_eq U C;have abO:∀ c∈C.map U.subtype,c∈U:=(by intro c hc;obtain ⟨c', -,rfl⟩:=WZ.mp hc;exact c'.2);have acq:∀ x∈U,∃ a:F,∃ c∈C.map U.subtype,x =a•v+ c:=(by intro x hx;have cI:(⟨x,hx⟩:U)∈(F ∙ (⟨v,hvU⟩:U))⊔C:=(by rw[hC.sup_eq_top];exact XK);obtain ⟨y,hy,c,hc,hyc⟩:=Ru.mp cI;obtain ⟨a,rfl⟩:=Submodule.mem_span_singleton.mp hy;refine ⟨a,(c:V),VY hc,?_⟩;have:= congrArg XJ hyc;rw[Submodule.coe_add,Submodule.coe_smul]at this;exact this.symm);have hsk:∀ y∈U,B y v=0:=(by intro y hy;rw[yW B hB y v,acI y hy,neg_zero]);have hG':Alt2.jg B (C.map U.subtype):=(by unfold Alt2.jg at hU⊢;rw[Yo, ← hU,YU];rintro w ⟨x,hx,y,hy,rfl⟩;obtain ⟨a,c1,lT,rfl⟩:=acq x hx;obtain ⟨b,c2,uj,rfl⟩:=acq y hy;have e:B (a•v+ c1) (b•v+ c2)=B c1 c2:=(by simp only[map_add,map_smul,WH,RK,hB v,acI c2 (abO c2 uj),hsk c1 (abO c1 lT),smul_zero,zero_add,add_zero]);rw[e];exact Z1 ⟨c1,lT,c2,uj,rfl⟩);have:=nW _ hG';omega
end CoreCent
section Prop131
variable {F V W:Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
def zO (B:V→ₗ[F] V→ₗ[F] W) {s z:ℕ} (u:Fin s→V) (x:Fin z→V):Fin z→Fin s→ W:=λl j=>B (u j) (x l)
lemma yA (B:V→ₗ[F] V→ₗ[F] W) (hB:∀ x,B x x =0) {s z:ℕ} (u:Fin s→V) {x y:Fin z→V} (h:zO B u x =zO B u y) (l:Fin z):x l - y l∈gz B (ZQ F (ZF u)):=by rw[wc];have cO:ZQ F (ZF u)≤LinearMap.ker (B (x l - y l)):=(by rw[YU];rintro _ ⟨j,rfl⟩;have hj:B (u j) (x l)=B (u j) (y l):= congrFun (congrFun h l) j;show B (x l - y l) (u j)=0;rw[yW B hB (x l - y l) (u j),map_sub,hj,sub_self,neg_zero]);intro w hw;exact Ro.mp (cO hw)
lemma y8 {α β:Type*} [Finite α] (f:α→β) (M:ℕ) (h:∀ a:α,ZB {a':α//f a'= f a}≤M):ZB α≤ZB (ZF f)*M:=by
 classical
 have:=Tf α;have h1:=Finset.card_le_mul_card_image (f:= f) (ZU:Finset α) M (by intro b hb;obtain ⟨a, -,rfl⟩:=Xp.mp hb;have e:(ZU.filter λx =>f x = f a).card=ZB {a':α//f a'= f a}:=(by rw[YA,Rg]);rw[e];exact h a);have e2:ZB (ZF f)=(ZU.image f).card:=(by rw[show ZF f=((ZU.image f:Finset β):Set β) by rw[Tu,W8,RD],Xt,;VF]);rw[Y4, ← YA]at h1;rw[e2,mul_comm];exact h1
lemma Kk {q:ℕ} (hq:2≤q) (z:ℕ):q^(z*(z - 1))≤∏ i:Fin z,(q^z - q^(i:ℕ)):=by
 have key:∀ A B X:ℕ,2*X≤A→B≤X→X≤A - B:=(by intro A B X h1 h2;omega);have hi:∀ i∈(ZU:Finset (Fin z)),q^(z - 1)≤q^z - q^(i:ℕ):=by intro i _;have h1:q^(i:ℕ)≤q^(z - 1):=Zk (by omega) (by omega);have h2:q^z=q*q^(z - 1):=(by rw[← VG];congr 1;have:=i.2;omega);have h3:2*q^(z - 1)≤q*q^(z - 1):=Za _ hq;exact key _ _ _ (h2▸h3) h1
 calc q ^(z*(z - 1))=∏ _i:Fin z,q^(z - 1):=by
       rw[Finset.prod_const,Y4,Zz, ← X5,mul_comm]
   _≤∏ i:Fin z,(q^z - q^(i:ℕ)):=Ud hi
lemma Ln [Fintype F] [Finite V] (Z:Submodule F V):
    ZB F^(finrank F Z*(finrank F Z - 1))≤
      ZB {x:Fin (finrank F Z)→Z//LinearIndependent F x}:=by
 rw[card_linearIndependent (K:=F) (V:=Z) (k:= finrank F Z) YD,YA]
 exact Kk (Fintype.one_lt_card) _
lemma Jy [Fintype F] [Finite V] [FiniteDimensional F V]
    (B:V→ₗ[F] V→ₗ[F] W) (hB:∀ x,B x x =0) {s:ℕ} (u:Fin s→V)
    (Z:Submodule F V):
    Nat.card F^(finrank F Z*(finrank F Z - 1))≤
      ZB (ZF (λx:{x:Fin (finrank F Z)→Z//LinearIndependent F x}=>
        zO B u (λl=> (x.1 l:V))))*
        ZB F^(finrank F Z*finrank F (gz B (ZQ F (ZF u)))):=by
  set K:=gz B (ZQ F (ZF u))
  set f:=λx:{x:Fin (finrank F Z)→Z//LinearIndependent F x}=>zO B u (λl=> (x.1 l:V))
  have o_ :∀ a,ZB {a'//f a'= f a}≤ZB F^(finrank F Z*finrank F K):=by
   intro a;let g:{a'//f a'= f a}→(Fin (finrank F Z)→K):=(λy l=> ⟨(y.1.1 l:V) - (a.1 l:V),yA B hB u y.2 l⟩);have hg:Z8 g:=by intro y y' hyy;apply Zu;apply Zu;funext l;have h1:= congrArg XJ (congrFun hyy l);have h2:(y.1.1 l:V)=(y'.1.1 l:V):=sub_left_injective h1;exact Zu h2
   calc Nat.card {a'//f a'= f a}≤ZB (Fin (finrank F Z)→K):=
         Yy g hg
     _=ZB F^(finrank F Z*finrank F K):=by rw[Xl,Xk,W0 (K:=F) (V:=K), ← X5,mul_comm]
  exact (Ln Z).trans (y8 f _ o_)
end Prop131
section Rem64
variable {F X Y:Type*} [Field F] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
end Rem64
section Cor141
end Cor141
end Mult3
namespace Mult3
open Module
section GroupCore
variable {p:ℕ} [Fact p.Prime] {G:Type u} [Group G]
def cT {k:ℕ} (u:Fin k→G):Submodule (ZMod p) (Additive (VQ p G)):=ZQ (ZMod p) (ZF (λi=>ZC (dH p G (u i))))
lemma Bb (x:Additive (VQ p G)):cP (p:=p) (G:=G) x x =0:=Fd x
lemma j5 [Finite G] (hG:IsPGroup p G) {k:ℕ} (u:Fin k→G)
    (dD:lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔lcs G 2) (hk:k=bD G):
    gz (cP (p:=p) (G:=G)) (cT (p:=p) u)⊓cT (p:=p) u=⊥∧
      finrank (ZMod p) (cT (p:=p) u)=k:=by
 have:Finite (VQ p G):=Zy _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yx (ZMod p) (Additive (VQ p G)):=inferInstance
 have dV:Alt2.jg (cP (p:=p) (G:=G)) (cT (p:=p) u):=Alt2.x8 (p:=p) u dD
 have acp:∀ U':Submodule (ZMod p) (Additive (VQ p G)),Alt2.jg (cP (p:=p) (G:=G)) U'→k≤finrank (ZMod p) U':=by intro U' Ny;rw[hk, ← Alt2.wI (p:=p) hG];exact WK ⟨U',rfl,Ny⟩
 have Qb:finrank (ZMod p) (cT (p:=p) u)≤k:=by have h2:finrank (ZMod p) (cT (p:=p) u)≤Zq (Fin k):= finrank_range_le_card (λi=>ZC (dH p G (u i)));rw[Zz]at h2;exact h2
 have heq:finrank (ZMod p) (cT (p:=p) u)=k:=le_antisymm Qb (acp _ dV)
 refine ⟨B3 _ Bb _ dV ?_,heq⟩
 intro U' Ny
 rw[heq]
 exact acp U' Ny
lemma vE [Finite G] (hG:IsPGroup p G) {k:ℕ} (u:Fin k→G)
    (dD:lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔lcs G 2) (hk:k=bD G):
    finrank (ZMod p) (gz (cP (p:=p) (G:=G)) (cT (p:=p) u))+bD G≤
      ZV G:=by
 have:Finite (VQ p G):=Zy _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yx (ZMod p) (Additive (VQ p G)):=inferInstance
 obtain ⟨rP,FN⟩:=j5 hG u dD hk
 have h:=V5 (gz (cP (p:=p) (G:=G)) (cT (p:=p) u)) (cT (p:=p) u)
 rw[rP,finrank_bot,FN]at h
 have h2:=RI (gz (cP (p:=p) (G:=G)) (cT (p:=p) u)⊔cT (p:=p) u)
 rw[KY hG]at h2
 omega
end GroupCore
section Mult3Group
variable {m r1 r2 s lam m2 m3 r3 z k:ℕ}
end Mult3Group
section Summand
variable {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Group G]
abbrev omQ (p:ℕ) (G:Type u) [Group G]:Subgroup (Abelianization G):=(powMonoidHom p:Abelianization G→*Abelianization G).ker
lemma ab0 (x:omQ p G):(x:Abelianization G)^p=1:=Zm.mp x.2
lemma aau (x:Additive (omQ p G)):p•x =0:=by show ZC (ZW x^p)=ZC 1;have h:ZW x^p=1:=Zu (by rw[Vg,S8];exact ab0 _);rw[h]
instance acY:Module (ZMod p) (Additive (omQ p G)):=letI:NeZero p:=⟨hp.out.ne_zero⟩ VK aau
def Cc (K:Subgroup G):Submodule (ZMod p) (Additive (VQ p G)) where
  carrier :={x | ∃ b∈K,ZC (dH p G b)=x}
  add_mem':=by rintro _ _ ⟨b1,h1,rfl⟩ ⟨b2,h2,rfl⟩;exact ⟨b1*b2,K.mul_mem h1 h2,by rw[YP,ofMul_mul]⟩
  zero_mem':=⟨1,K.one_mem,by rw[X9,ofMul_one]⟩
  smul_mem':=by rintro c _ ⟨b,hb,rfl⟩;refine ⟨b^c.val,K.pow_mem hb _,?_⟩;rw[jt,map_pow,ofMul_pow]
lemma A4 {K:Subgroup G} {x:Additive (VQ p G)}:x∈Cc (p:=p) K↔∃ b∈K,ZC (dH p G b)=x:=U8
end Summand
section Mult3Cover
variable {m r1 r2 s lam m2 m3 r3 z k:ℕ}
end Mult3Cover
end Mult3
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section NSer
variable {G:Type u} [Group G]
structure aeI (F:ℕ→ Subgroup G):Prop where
  normal:∀ i,(F i).Normal
  succ_le:∀ i,F (i+1)≤F i
  aeH:∀ a b,⁅F a,F b⁆≤F (a+b+1)
variable {F:ℕ→ Subgroup G}
lemma Nb (g:G):g∈lcs G 0:=by rw[lcs_zero];exact ZO g
abbrev grK (F:ℕ→ Subgroup G) (i:ℕ):Subgroup (F i):=(F (i+1)).subgroupOf (F i)
abbrev GrL (F:ℕ→ Subgroup G) (i:ℕ):Type u:=Additive (jC 0 (F i) (grK F i))
instance ac2 [Finite G] (F:ℕ→ Subgroup G) (i:ℕ):Finite (GrL F i):=by have:Finite (jC 0 (F i) (grK F i)):=Zy _ (jX (p:=0) (grK F i));exact inferInstanceAs (Finite (Additive (jC 0 (F i) (grK F i))))
section Remark26
variable {p:ℕ}
end Remark26
lemma aZ.q6 {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G} (S:aZ p a g) (i:Fin c) (j v:Fin (r i)) (h:j.val≤v.val):(S.c_ ⟨i,j⟩ ⟨i,v⟩).val=0:=S.Dm.supp ⟨i,j⟩ ⟨i,v⟩ (UO _) (λh'=> (not_lt.mpr h) h'.2)
lemma r4 {i n:ℕ} (X:Fin n→G) (hX:∀ v,X v∈lcs G i) (dV:ZA (ZF λv=> (Z6 (⟨X v,hX v⟩:lcs G i):eW G i))=⊤):lcs G i≤ZA (ZF X)⊔lcs G (i+1):=by
  intro x hx;have MJ:(ZA (ZF λv=> (⟨X v,hX v⟩:lcs G i))).map (ZG ((lcs G (i+1)).subgroupOf (lcs G i)))=⊤:=by rw[XT, ← WJ];exact dV
  have cI:ZG ((lcs G (i+1)).subgroupOf (lcs G i)) (⟨x,hx⟩:lcs G i)∈
      (ZA (ZF λv=> (⟨X v,hX v⟩:lcs G i))).map
        (ZG ((lcs G (i+1)).subgroupOf (lcs G i))):=by
    rw[MJ]
    exact ZO _
  obtain ⟨y,hy,Ow⟩:=Zj.mp cI;rw[YY,YY,WX,ZT]at Ow;have cO:(ZA (ZF λv=> (⟨X v,hX v⟩:lcs G i))).map (lcs G i).subtype≤ZA (ZF X):=(by rw[XT,ZE];rintro _ ⟨_,⟨v,rfl⟩,rfl⟩;exact ZD ⟨v,rfl⟩);have hyc:(y:G)∈ZA (ZF X):= cO ⟨y,hy,rfl⟩;have e:x =(y:G)*((y⁻¹*⟨x,hx⟩:lcs G i):G):=(by simp);rw[e];exact UE hyc Ow
end NSer
section Breadth
variable {C M N:Type*} [AddCommGroup M] [AddCommGroup N]
end Breadth
section GrBreadth
variable {G:Type u} [Group G] {F:ℕ→ Subgroup G}
end GrBreadth
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section LfRecover
variable {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
end LfRecover
section LfCore
variable {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
lemma QI {β1:L1→*L1→*L2} {β2:L2→*L1→*L3} (hJ:f4 β1 β2) (C:Subgroup L1) (adi:ZA {w | ∃ u∈C,∃ v∈C,β1 u v=w}=⊤) (Bh:ZA {w | ∃ z x,β2 z x =w}=⊤):ZA {w | ∃ z,∃ u∈C,β2 z u=w}=⊤:=by set K:=ZA {w | ∃ z,∃ u∈C,β2 z u=w} with hK;have hx:∀ x:L1,∀ z:L2,β2 z x∈K:=(by intro x;have cO:ZA {w | ∃ u∈C,∃ v∈C,β1 u v=w}≤K.comap (β2.flip x):=(by rw[ZE];rintro _ ⟨u,hu,v,hv,rfl⟩;rw[Xb,Zp,YB];have e:=hJ u v x;have hA:β2 (β1 v x) u∈K:=ZD ⟨_,u,hu,rfl⟩;have hB:β2 (β1 x u) v∈K:=ZD ⟨_,v,hv,rfl⟩;have e':β2 (β1 u v) x =(β2 (β1 v x) u*β2 (β1 x u) v)⁻¹:=(by rw[UQ]at e;exact Uv e);rw[e'];exact K.inv_mem (K.mul_mem hA hB));rw[adi]at cO;intro z;have h:= cO (ZO z);rwa[Zp,YB]at h);rw[Yo, ← Bh,ZE];rintro _ ⟨z,x,rfl⟩;exact hx x z
lemma nZ (G:Type u) [Group G]:Zn (jI G):=YI ((lcs G 3).subgroupOf (lcs G 2))
lemma G9 (G:Type u) [Group G]:ZA {w | ∃ z x,F5 G z x =w}=⊤:=by set K:=ZA {w | ∃ z x,F5 G z x =w} with hK;have cO:⁅lcs G 1,(⊤:Subgroup G)⁆≤(K.comap (jI G)).map (lcs G 2).subtype:=(by rw[Subgroup.commutator_def,ZE];rintro _ ⟨w,hw,y, -,rfl⟩;refine Zj.2 ⟨uW ⟨w,hw⟩ y,?_,rfl⟩;rw[Zp, ← qP];exact ZD ⟨_,_,rfl⟩);rw[Yo];intro q _;obtain ⟨w,rfl⟩:=nZ G q;obtain ⟨w',Et,hww⟩:=Zj.1 (cO w.2);have:w'=w:=Zu hww;rw[← this];exact Et
end LfCore
section LfTransport
lemma EK {G:Type u} [Group G] {L1:Type*} [CommGroup L1]
    (e1:Abelianization G≃*L1) {r s:ℕ} (X:Fin r→G) {a:G}
    (ha:a∈ZA (X '' {j | (j:ℕ)<s})):
    e1 (ZJ a)∈
      ZA ((λj=>e1 (ZJ (X j))) '' {j | (j:ℕ)<s}):=by
  have cO:ZA (X '' {j | (j:ℕ)<s})≤
      (ZA ((λj=>e1 (ZJ (X j))) '' {j | (j:ℕ)<s})).comap
        (e1.toMonoidHom.comp ZJ):=by
    rw[ZE]
    rintro _ ⟨j,hj,rfl⟩
    rw[Xb,Zp]
    exact ZD ⟨j,hj,rfl⟩
  exact Zp.mp (cO ha)
lemma Dq {G:Type u} [Group G] {L1 L2:Type*} [CommGroup L1] [CommGroup L2]
    (e1:Abelianization G≃*L1) (e2:gW G≃*L2) {r s:ℕ} (X:Fin r→G)
    (dD:lcs G 1≤⁅ZA (X '' {j | (j:ℕ)<s}),
      ZA (X '' {j | (j:ℕ)<s})⁆⊔lcs G 2):
    Subgroup.closure {w | ∃ u∈ZA
        ((λj=>e1 (ZJ (X j))) '' {j | (j:ℕ)<s}),
      ∃ u'∈ZA ((λj=>e1 (ZJ (X j))) '' {j | (j:ℕ)<s}),
        qV e1 e2 u u'=w}=⊤:=by
  set K :=ZA {w | ∃ u∈ZA
        ((λj=>e1 (ZJ (X j))) '' {j | (j:ℕ)<s}),
      ∃ u'∈ZA ((λj=>e1 (ZJ (X j))) '' {j | (j:ℕ)<s}),qV e1 e2 u u'=w} with hK
  have hM:lcs G 1≤(K.comap (e2.toMonoidHom.comp (gd G))).map (lcs G 1).subtype:=by refine dD.trans (sup_le ?_ ?_);(· rw[Z7];intro a ha b hb;refine Zj.2 ⟨cw a b,?_,rfl⟩;rw[Zp,Y0];have e:e2.toMonoidHom (gd G (cw a b))=qV e1 e2 (e1 (ZJ a)) (e1 (ZJ b)):=(DG e1 e2 a b).symm;rw[e];exact ZD ⟨_,EK e1 X ha,_,EK e1 X hb,rfl⟩);· intro x hx;have Lg:x∈lcs G 1:=bC (by norm_num) hx;refine Zj.2 ⟨⟨x,Lg⟩,?_,rfl⟩;rw[Zp,Y0];have h1:gd G ⟨x,Lg⟩=1:=(jS _).2 hx;rw[h1,X9];exact K.one_mem
  rw[Yo]
  intro q _
  obtain ⟨w,hw⟩:=nF (e2.symm q)
  obtain ⟨w',Et,hww⟩:=Zj.1 (hM w.2)
  have aec:w'=w:=Zu hww
  rw[aec,Zp,Y0,hw]at Et
  simpa using Et
lemma NC {G:Type u} [Group G] {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3] (e1:Abelianization G≃*L1) (e2:gW G≃*L2) (e3:oH G≃*L3):ZA {w | ∃ z x,t5 e1 e2 e3 z x =w}=⊤:=by have cO:ZA {w | ∃ z x,F5 G z x =w}≤(ZA {w | ∃ z x,t5 e1 e2 e3 z x =w}).comap e3.toMonoidHom:=(by rw[ZE];rintro _ ⟨z,x,rfl⟩;rw[Xb,Zp];refine ZD ⟨e2 z,e1 x,?_⟩;simp[qN]);rw[G9 G]at cO;rw[Yo];intro q _;have h:= cO (ZO (e3.symm q));rw[Zp]at h;simpa using h
lemma Nk {G:Type u} [Group G] {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2]
    [CommGroup L3] (e1:Abelianization G≃*L1) (e2:gW G≃*L2) (e3:oH G≃*L3)
    {r s:ℕ} (X:Fin r→G)
    (dD:lcs G 1≤⁅ZA (X '' {j | (j:ℕ)<s}),
      ZA (X '' {j | (j:ℕ)<s})⁆⊔lcs G 2):
    Subgroup.closure {w | ∃ z,∃ u∈ZA
        ((λj=>e1 (ZJ (X j))) '' {j | (j:ℕ)<s}),
      t5 e1 e2 e3 z u=w}=⊤:=
  QI (Jp e1 e2 e3) _ (Dq e1 e2 X dD) (NC e1 e2 e3)
def DM {L1 L2:Type*} [CommGroup L1] [CommGroup L2] (L3:Type*) [CommGroup L3] {r :ℕ}
    (s:ℕ) (g:Fin r→ L1) (D:Finset (Fin r×Fin r)) (v:Fin r×Fin r→ L2):
    Set ((L1→*L1→*L2)×(L2→*L1→*L3)):=
  {β | g4 β.1∧
    ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
      ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
    f4 β.1 β.2∧
    ZA {w | ∃ z,∃ u∈ZA (g '' {j | (j:ℕ)<s}),β.2 z u=w}=⊤∧
    ∀ q∈D,β.1 (g q.1) (g q.2)=v q}
lemma aag {G:Type u} [Group G] {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2]
    [CommGroup L3] (e1:Abelianization G≃*L1) (e2:gW G≃*L2) (e3:oH G≃*L3)
    {r s:ℕ} (X:Fin r→G) (g:Fin r→ L1) (hg:∀ j,e1 (ZJ (X j))=g j)
    (dD:lcs G 1≤⁅ZA (X '' {j | (j:ℕ)<s}),
      ZA (X '' {j | (j:ℕ)<s})⁆⊔lcs G 2)
    (D:Finset (Fin r×Fin r)) (v:Fin r×Fin r→ L2)
    (hv:∀ q∈D,e2 (gd G (cw (X q.1) (X q.2)))=v q):
    (qV e1 e2,t5 e1 e2 e3)∈DM L3 s g D v:=by
  have hgX:g=λj=>e1 (ZJ (X j)):= funext λj=> (hg j).symm
  subst hgX
  rw[DM,UA]
  refine ⟨aaZ e1 e2,Dq e1 e2 X dD,Jp e1 e2 e3,Nk e1 e2 e3 X dD,λq hq=>?_⟩
  show qV e1 e2 (e1 (ZJ (X q.1))) (e1 (ZJ (X q.2)))=v q
  rw[DG]
  exact hv q hq
end LfTransport
section LfPresent
def kT {n:ℕ} (p:ℕ) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ) (j:Fin n):Fin n→ℤ:=
  λi=>if i=j then (p:ℤ)^a j else if i<j then -(b j i:ℤ) else 0
def g9 {n:ℕ} (p:ℕ) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ):AddSubgroup (Fin n→ℤ):=AddSubgroup.closure (ZF (kT p a b))
lemma Qm {n p:ℕ} (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ) (j:Fin n):kT p a b j j=(p:ℤ)^a j:=by unfold kT;rw[if_pos rfl]
lemma NZ {n p:ℕ} (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ) {i j:Fin n} (h:j< i):kT p a b j i=0:=by unfold kT;rw[if_neg h.ne',if_neg (not_lt.mpr h.le)]
lemma aar {n p:ℕ} (hp:0<p) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ)
    (x :Fin n→ℤ):∃ w:Fin n→ℤ,(∀ j,0≤w j∧w j< (p:ℤ)^a j)∧
      x - w∈g9 p a b:=by
 have key:∀ k:ℕ,∃ w:Fin n→ℤ,
     (∀ j:Fin n,n≤(j:ℕ)+k→0≤w j∧w j< (p:ℤ)^a j)∧
       x - w∈g9 p a b:=by
  intro k
  induction k with
  | zero=>
    refine ⟨x,λj hj=>absurd hj (by have:=j.isLt; omega),?_⟩
    rw[sub_self]
    exact (g9 p a b).zero_mem
  | succ k ih=>
    obtain ⟨w,hw,hx⟩:=ih
    by_cases hk:k<n
    · obtain ⟨jk,aeC⟩:∃ jk:Fin n,(jk:ℕ)=n - 1 - k:=⟨⟨n - 1 - k,by omega⟩,rfl⟩;have abP:(0:ℤ)< (p:ℤ)^a jk:=XD (by exact_mod_cast hp) _;obtain ⟨q,hq⟩:∃ q:ℤ,q=w jk/(p:ℤ)^a jk:=⟨_,rfl⟩;refine ⟨w - q•kT p a b jk,λj hj=>?_,?_⟩;(· by_cases Ez:j=jk;(· rw[Ez];have e:(w - q•kT p a b jk) jk=w jk % (p:ℤ)^a jk:=(by rw[SH,Te,Qm,smul_eq_mul,hq];have h:=Int.mul_ediv_add_emod (w jk) ((p:ℤ)^a jk);linear_combination -h);rw[e];exact ⟨OZ _ abP.ne',P8 _ abP⟩);· rw[Ez];have f5:jk<j:=XO.mpr (by omega);have h0:(w - q•kT p a b jk) j=w j:=(by rw[SH,Te,NZ a b f5,smul_zero,sub_zero]);rw[h0];exact hw j (by omega));· by_cases Ez:j=jk;rw[e];have cI:kT p a b jk∈g9 p a b:=AddSubgroup.subset_closure ⟨jk,rfl⟩;exact (g9 p a b).add_mem hx (zsmul_mem cI q)
    · obtain ⟨jk,aeC⟩:∃ jk:Fin n,(jk:ℕ)=n - 1 - k:=⟨⟨n - 1 - k,by omega⟩,rfl⟩
 obtain ⟨w,hw,hx⟩:=key n
 exact ⟨w,λj=>hw j (by omega),hx⟩
lemma Fj {n p:ℕ} (hp:0<p) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ):
    Zn (λe:(j:Fin n)→Fin (p^a j)=>
      (ZP (λj=> ((e j:ℕ):ℤ)):(Fin n→ℤ)⧸g9 p a b)):=by
    intro q
    obtain ⟨x,rfl⟩:=UG q
    obtain ⟨w,hw,hxw⟩:=aar hp a b x
    have Z_:∀ j,((w j).toNat:ℤ)=w j:=λj=>Int.toNat_of_nonneg (hw j).1
    have f5:∀ j,(w j).toNat<p^a j:=by intro j;have h1:((w j).toNat:ℤ)< ((p^a j:ℕ):ℤ):=(by rw[Z_ j,Nat.cast_pow];exact (hw j).2);exact_mod_cast h1
    refine ⟨λj=> ⟨(w j).toNat,f5 j⟩,?_⟩
    have abi:(λj=> (((w j).toNat:ℕ):ℤ))=w:= funext Z_
    show ZP (λj=> (((w j).toNat:ℕ):ℤ))=ZP x
    rw[abi,Od]
    have e: -w+x =x - w:=by abel
    rw[e]
    exact hxw
lemma m6 {n p:ℕ} (a:Fin n→ℕ):ZB ((j:Fin n)→Fin (p^a j))=p^∑ j,a j:=by rw[YA,P6];simp only[Zz];rw[XB]
lemma nC {n p:ℕ} (hp:0<p) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ):
    Finite ((Fin n→ℤ)⧸g9 p a b)∧
      ZB ((Fin n→ℤ)⧸g9 p a b)≤p^∑ j,a j:=by
 have j4:=Fj hp a b
 refine ⟨Zy _ j4,?_⟩
 rw[← m6 (p:=p) a]
 exact YO _ j4
variable {L:Type*} [CommGroup L]
def jU {n:ℕ} (y:Fin n→ L):(Fin n→ℤ)→+Additive L where
  toFun x:=∑ j,x j•ZC (y j)
  map_zero':=by simp
  map_add' x x':=by simp only[Vc,add_smul,Xy]
lemma y3 {n:ℕ} (y:Fin n→ L) (x:Fin n→ℤ):jU y x =∑ j,x j•ZC (y j):=rfl
lemma qy {n:ℕ} (y:Fin n→ L) (j:Fin n):jU y (Yz j 1)=ZC (y j):=by rw[y3,Ue j];(· simp);(· intro i _ hi;simp[hi]);· intro h;exact absurd (Zb j) h
lemma aaA {n p:ℕ} (y:Fin n→ L) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ) (j:Fin n):
    jU y (kT p a b j)=((p:ℤ)^a j)•ZC (y j) -
      ∑ i∈ZU.filter (λi=>i<j),(b j i:ℤ)•ZC (y i):=by
  have hpt:∀ i,kT p a b j i•ZC (y i)=
      (if i=j then ((p:ℤ)^a i)•ZC (y i) else 0) -
        (if i<j then (b j i:ℤ)•ZC (y i) else 0):=by
    intro i
    unfold kT
    by_cases h1:i=j
    · subst h1;simp
    · by_cases h2:i<j;(· simp[h1,h2]);· simp[h1,h2]
  rw[y3,Zw rfl (λi _=>hpt i),RZ,Finset.sum_ite_eq',if_pos (Zb j),Xd]
lemma Ek {n p:ℕ} (y:Fin n→ L) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ) (j:Fin n) (m9:(p^a j)•ZC (y j)=∑ i∈ZU.filter (λi=>i<j),b j i•ZC (y i)):jU y (kT p a b j)=0:=by rw[aaA, ← Nat.cast_pow,natCast_zsmul];simp only[natCast_zsmul];rw[m9,sub_self]
lemma LV [Finite L] {n p:ℕ} (hp:0<p) (a:Fin n→ℕ)
    (b:Fin n→Fin n→ℕ) (y:Fin n→ L) (hy:ZA (ZF y)=⊤)
    (hL:ZB L=p^∑ j,a j) (m9:∀ j,jU y (kT p a b j)=0):
    ∃ φ :((Fin n→ℤ)⧸g9 p a b)≃+Additive L,
      (∀ j,φ (ZP (Yz j 1))=ZC (y j))∧
        ∀ x,φ (ZP x)=jU y x:=by
 have cO:g9 p a b≤(jU y).ker :=by rw[g9,AddSubgroup.closure_le];rintro _ ⟨j,rfl⟩;exact AddMonoidHom.mem_ker.2 (m9 j)
 let φ:= Oe (g9 p a b) (jU y) cO
 have hs :∀ z:L,∃ x,jU y x =ZC z:=by
  let T :Subgroup L:=
    { carrier :={z | ∃ x,jU y x =ZC z}
      mul_mem':=by rintro z z' ⟨x,hx⟩ ⟨x',oK⟩;exact ⟨x+x',by rw[map_add,hx,oK,ofMul_mul]⟩
      one_mem':=⟨0,by rw[map_zero,ofMul_one]⟩
      inv_mem':=by
        rintro z ⟨x,hx⟩
        exact ⟨-x,by rw[map_neg,hx,ofMul_inv]⟩ }
  have hT:ZA (ZF y)≤T:=(by rw[ZE];rintro _ ⟨j,rfl⟩;exact ⟨Yz j 1,qy y j⟩);rw[hy]at hT;intro z;obtain ⟨x,hx⟩:=hT (ZO z);exact ⟨x,hx⟩
 have j4:Zn φ:=by intro z;obtain ⟨x,hx⟩:=hs (ZW z);exact ⟨ZP x,hx⟩
 obtain ⟨A7,dS⟩:=nC hp a b
 have hLA:ZB L=ZB (Additive L):=YJ ZC
 have aa0:Ur φ:=by refine (TB φ).2 ⟨j4,le_antisymm ?_ ?_⟩;(· rw[← hLA,hL];exact dS);· rw[← hLA,hL]
 refine ⟨AddEquiv.ofBijective φ aa0,λj=>?_,λx =>rfl⟩
 have h1:φ (ZP (Yz j 1))=jU y (Yz j 1):=rfl
 show φ (ZP (Yz j 1))=ZC (y j)
 rw[h1,qy]
lemma Ja {n p:ℕ} (hp:0<p) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ)
    (φ:((Fin n→ℤ)⧸g9 p a b)≃+Additive L) (hL:ZB L=p^∑ j,a j)
    (e e':Fin n→ℕ) (he:∀ j,e j<p^a j) (he':∀ j,e' j<p^a j)
    (h :(ZP (λj=> (e j:ℤ)):(Fin n→ℤ)⧸g9 p a b)=
      ZP (λj=> (e' j:ℤ))):e=e':=by
  have dS:ZB ((j:Fin n)→Fin (p^a j))=ZB ((Fin n→ℤ)⧸g9 p a b):=by rw[m6, ← hL];exact (YJ (ZC:L≃ Additive L)).trans (YJ φ.toEquiv).symm
  have aa0:=(TB _).2 ⟨Fj hp a b,dS⟩
  have key:(λj=> (⟨e j,he j⟩:Fin (p^a j)))=λj=> ⟨e' j,he' j⟩:=aa0.1 h
  funext j
  exact congrArg Ty (congrFun key j)
end LfPresent
section LfSimsLift
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G}
lemma aZ.t6 (S:aZ p a g) (i:Fin c) {x:G} (hx:x∈lcs G i):x∈zX g i (r i):=by have h:=r4 (λv:Fin (r i)=>g ⟨i,v⟩) (λv=>S.mem ⟨i,v⟩) (S.gen i) hx;have o6:ZA (ZF λv:Fin (r i)=>g ⟨i,v⟩)≤ZA {x | ∃ v:Fin (r i),v.val< r i∧g ⟨i,v⟩=x}:=(by apply ZS;rintro _ ⟨v,rfl⟩;exact ⟨v,v.isLt,rfl⟩);exact sup_le_sup_right o6 (lcs G ((i:ℕ)+1)) h
lemma aZ.nV (S:aZ p a g) (i:Fin c) {x:G}
    (hx:x∈lcs G i):
    x = cW g (λh=> (S.nf.coord x h).val) i*
      (ZR λu:Fin c=>
        if i<u then cW g (λh=> (S.nf.coord x h).val) u else 1).prod:=by
  obtain ⟨L8,o5⟩:=S.nf.qE i (r i) x (S.t6 i hx)
  refine o5.symm.trans (j8 c (cW g λh=> (S.nf.coord x h).val) i λu hu=>?_)
  unfold cW
  refine Xv λz hz=>?_
  rw[XC]at hz
  obtain ⟨v,rfl⟩:=hz
  have h0:(S.nf.coord x ⟨u,v⟩).val=0:=L8 ⟨u,v⟩ (Y7 hu)
  show g ⟨u,v⟩^(S.nf.coord x ⟨u,v⟩).val=1
  rw[h0,Y6]
def v9 (hp:0<p) (i:Fin c) (e:Fin (r i)→ℕ) (he:∀ v,e v<p^a ⟨i,v⟩)
    (dc:(h:aR c r)→Fin (p^a h)):(h:aR c r)→Fin (p^a h)
  | ⟨i',v⟩=>if hh:i'=i then ⟨e (hh▸v),by subst hh; exact he v⟩
      else if i< i' then dc ⟨i',v⟩ else ⟨0,XD hp _⟩
lemma NU (hp:0<p) (i:Fin c) (e:Fin (r i)→ℕ) (he:∀ v,e v<p^a ⟨i,v⟩) (dc:(h:aR c r)→Fin (p^a h)) (v:Fin (r i)):(v9 hp i e he dc ⟨i,v⟩).val=e v:=by rw[v9,dif_pos rfl];try rfl
lemma aam (hp:0<p) (i:Fin c) (e:Fin (r i)→ℕ) (he:∀ v,e v<p^a ⟨i,v⟩) (dc:(h:aR c r)→Fin (p^a h)) {u:Fin c} (hu:u< i) (v:Fin (r u)):(v9 hp i e he dc ⟨u,v⟩).val=0:=by rw[v9,dif_neg hu.ne,if_neg (not_lt.mpr hu.le)]
lemma aaD (hp:0<p) (i:Fin c) (e:Fin (r i)→ℕ) (he:∀ v,e v<p^a ⟨i,v⟩) (dc:(h:aR c r)→Fin (p^a h)) {u:Fin c} (hu:i<u) (v:Fin (r u)):v9 hp i e he dc ⟨u,v⟩=dc ⟨u,v⟩:=by rw[v9,dif_neg hu.ne',if_pos hu]
lemma aZ.zA (S:aZ p a g) (hp:0<p) (i:Fin c) (e:Fin (r i)→ℕ) (he:∀ v,e v<p^a ⟨i,v⟩) {d:G} (hd:d∈lcs G ((i:ℕ)+1)) (hlast:(i:ℕ)+1<c∨lcs G ((i:ℕ)+1)=⊥) (v:Fin (r i)):(S.nf.coord ((ZR λw=>g ⟨i,w⟩^e w).prod*d) ⟨i,v⟩).val=e v:=by
  have hdi:d∈lcs G i:=bC (XV _) hd;have acE:jw g (λh=> (S.nf.coord d h).val)=d:=(S.nf.qE i (r i) d (S.t6 i hdi)).2;have hdc:∀ h:aR c r,h.1≤ i→(S.nf.coord d h).val=0:=(by rcases hlast with (h1 | rP);(· intro h hh;have aa9:=(S.nf.qE ⟨(i:ℕ)+1,h1⟩ (r ⟨(i:ℕ)+1,h1⟩) d (S.t6 ⟨(i:ℕ)+1,h1⟩ hd)).1;exact aa9 h (Y7 (XO.mpr (Ws (TZ.mp hh)))));· have hd1:d=1:=(by rw[rP]at hd;exact WB.mp hd);intro h _;have hZ:jw g (λh=> ((⟨0,XD hp _⟩:Fin (p^a h)):ℕ))=1:=(by unfold jw;refine Xv (λz hz=>?_);rw[XC]at hz;obtain ⟨u,rfl⟩:=hz;unfold cW;refine Xv (λz hz=>?_);rw[XC]at hz;obtain ⟨w,rfl⟩:=hz;exact Y6 _);have hu:S.nf.coord (jw g (λh=> ((⟨0,XD hp _⟩:Fin (p^a h)):ℕ)))=(λh=> ⟨0,XD hp _⟩:=S.nf.uniq _);rw[hZ, ← hd1]at hu;rw[hu]);obtain ⟨E,hE⟩:∃ E,E=v9 hp i e he (S.nf.coord d):=⟨_,rfl⟩;have hEi:∀ w,(E ⟨i,w⟩).val=e w:=(by intro w;rw[hE];exact NU hp i e he _ w);have adH:∀ u,u< i→∀ w,(E ⟨u,w⟩).val=0:=(by intro u hu w;rw[hE];exact aam hp i e he _ hu w);have adw:∀ u,i<u→∀ w,E ⟨u,w⟩=S.nf.coord d ⟨u,w⟩:=(by intro u hu w;rw[hE];exact aaD hp i e he _ hu w);have hs:=j8 c (cW g λh=> (E h).val) i λu hu=>(by unfold cW;refine Xv (λz hz=>?_);rw[XC]at hz;obtain ⟨w,rfl⟩:=hz;show g ⟨u,w⟩^(E ⟨u,w⟩).val=1;rw[adH u hu w,Y6]);have hd':=j8 c (cW g λh=> (S.nf.coord d h).val) i λu hu=>(by unfold cW;refine Xv (λz hz=>?_);rw[XC]at hz;obtain ⟨w,rfl⟩:=hz;show g ⟨u,w⟩^(S.nf.coord d ⟨u,w⟩).val=1;rw[hdc ⟨u,w⟩ hu.le,Y6]);have tM:cW g (λh=> (S.nf.coord d h).val) i=1:=(by unfold cW;refine Xv (λz hz=>?_);rw[XC]at hz;obtain ⟨w,rfl⟩:=hz;show g ⟨i,w⟩^(S.nf.coord d ⟨i,w⟩).val=1;rw[hdc ⟨i,w⟩ YD,Y6]);have hbi:cW g (λh=> (E h).val) i=(ZR λw=>g ⟨i,w⟩^e w).prod:=by simp only[cW,hEi]
  have f6:(ZR λu:Fin c=>
        if i<u then cW g (λh=> (E h).val) u else 1).prod=
      (ZR λu:Fin c=>
        if i<u then cW g (λh=> (S.nf.coord d h).val) u else 1).prod:=by
    congr 2
    funext u
    by_cases hu:i<u
    · rw[if_pos hu,if_pos hu];simp only[cW,adw u hu]
    · rw[if_pos hu,if_pos hu]
  have hdd:d=(ZR λu:Fin c=>
        if i<u then cW g (λh=> (S.nf.coord d h).val) u else 1).prod:=by
    have h2:=acE.symm.trans hd'
    rwa[tM,Wn]at h2
  have adf :jw g (λh=> (E h).val)=(ZR λw=>g ⟨i,w⟩^e w).prod*d:=by
    calc jw g (λh=> (E h).val)
        = cW g (λh=> (E h).val) i*(ZR λu:Fin c=>
          if i<u then cW g (λh=> (E h).val) u else 1).prod:=hs
      _=_:=by rw[hbi,f6, ← hdd]
  have hu:=S.nf.uniq E;rw[adf]at hu;rw[hu];exact hEi v
lemma aZ.BV (S:aZ p a g) (hp:0<p) (i:Fin c) (hlast:(i:ℕ)+1<c∨lcs G ((i:ℕ)+1)=⊥):ZB (eW G i)=p^∑ v:Fin (r i),a ⟨i,v⟩:=by
 have hB:∀ e:(v:Fin (r i))→Fin (p^a ⟨i,v⟩),(ZR λw=>g ⟨i,w⟩^(e w).val).prod∈lcs G i:=λe=>Wb _ λz hz=>by rw[XC]at hz;obtain ⟨w,rfl⟩:=hz;exact Xm _ (S.mem ⟨i,w⟩) _
 let β:((v:Fin (r i))→Fin (p^a ⟨i,v⟩))→eW G i:=(λe=>Z6 (⟨(ZR λw=>g ⟨i,w⟩^(e w).val).prod,hB e⟩:lcs G i));have fo:Z8 β:=by intro e e' hee;have aeq:(Z6 (⟨(ZR λw=>g ⟨i,w⟩^(e w).val).prod,hB e⟩:lcs G i):eW G i)=Z6 (⟨(ZR λw=>g ⟨i,w⟩^(e' w).val).prod,hB e'⟩:lcs G i):=hee;have h1:=ZT.mp (WX.mp aeq);have hd:((ZR λw=>g ⟨i,w⟩^(e w).val).prod)⁻¹*(ZR λw=>g ⟨i,w⟩^(e' w).val).prod∈lcs G ((i:ℕ)+1):=h1;funext v;apply YL;have lT:=S.zA hp i (λw=> (e w).val) (λw=> (e w).isLt) hd hlast v;have uj:=S.zA hp i (λw=> (e' w).val) (λw=> (e' w).isLt) (Yl _) hlast v;beta_reduce at lT uj;rw[UH]at uj;rw[mul_inv_cancel_left]at lT;exact lT.symm.trans uj
 have j4 : Zn β:=by
  intro q;obtain ⟨⟨x,hx⟩,rfl⟩:=Z3 q;refine ⟨λw=>S.nf.coord x ⟨i,w⟩,?_⟩;show (Z6 _:eW G i)=Z6 _;rw[WX,ZT];have hl:=S.nV i hx;have f6:=l9 g S.mem (λh=> (S.nf.coord x h).val) i;show (cW g (λh=> (S.nf.coord x h).val) i)⁻¹*x∈lcs G ((i:ℕ)+1)
  have e1 : (cW g (λh=> (S.nf.coord x h).val) i)⁻¹*x =
      (ZR λu:Fin c=>if i<u then
        cW g (λh=> (S.nf.coord x h).val) u else 1).prod:=by
    calc _ = (cW g (λh=> (S.nf.coord x h).val) i)⁻¹*
          (cW g (λh=> (S.nf.coord x h).val) i*(ZR λu:Fin c=>
            if i<u then cW g (λh=> (S.nf.coord x h).val) u else 1).prod):=by
          rw[← hl]
      _=_:=inv_mul_cancel_left _ _
  rw[e1];exact f6
 rw[← YJ (Pq β ⟨fo,j4⟩),YA,P6];simp only[Zz];rw[XB]
lemma Fz {K:Subgroup G} {M:Type*} [Monoid M] (π:K→*M) {n:ℕ} (f:Fin n→G) (hf:∀ v,f v∈K) (h:(ZR f).prod∈K):π ⟨(ZR f).prod,h⟩=(ZR λv=>π ⟨f v,hf v⟩).prod:=by have e:(⟨(ZR f).prod,h⟩:K)=(ZR λv=> (⟨f v,hf v⟩:K)).prod:=(by apply Zu;rw[SubmonoidClass.coe_list_prod,Vv];try rfl);rw[e,RO,Vv];try rfl
lemma aZ.oW (S:aZ p a g) (i:Fin c) {L:Type*} [CommGroup L] (π:lcs G i→*L) (j7:∀ x:lcs G i,(x:G)∈lcs G ((i:ℕ)+1)→π x =1) (e:Fin (r i)→ℕ) {d:G} (hd:d∈lcs G ((i:ℕ)+1)) {x:G} (hx:x∈lcs G i) (B9:x =(ZR λv=>g ⟨i,v⟩^e v).prod*d):π ⟨x,hx⟩=∏ v,π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩^e v:=by have hf:∀ v,g ⟨i,v⟩^e v∈lcs G i:=(λv=>Xm _ (S.mem ⟨i,v⟩) _);have hB:(ZR λv=>g ⟨i,v⟩^e v).prod∈lcs G i:=Wb _ λz hz=>(by rw[XC]at hz;obtain ⟨v,rfl⟩:=hz;exact hf v);have hdi:d∈lcs G i:=bC (XV _) hd;have e1:(⟨x,hx⟩:lcs G i)=⟨_,hB⟩*⟨d,hdi⟩:=Zu B9;rw[e1,YP,j7 ⟨d,hdi⟩ hd,UH,Fz π _ hf hB,Oc];refine TQ rfl (λv _=>?_);rw[← map_pow];exact congrArg π (Zu (by simp))
lemma aZ.aaF (S:aZ p a g) (i:Fin c) {L:Type*} [CommGroup L]
    (π:lcs G i→*L) (j7:∀ x:lcs G i,(x:G)∈lcs G ((i:ℕ)+1)→π x =1)
    (j:Fin (r i)):
    π ⟨g ⟨i,j⟩,S.mem ⟨i,j⟩⟩^(p^a ⟨i,j⟩)=
      ∏ v∈ZU.filter (λv:Fin (r i)=>v<j),
        π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩^(S.c_ ⟨i,j⟩ ⟨i,v⟩).val:=by
  have hpow:=S.Dm.pow i j
  have f6:=l9 g S.mem (λh=> (S.c_ ⟨i,j⟩ h).val) i
  have cI:g ⟨i,j⟩^p^a ⟨i,j⟩∈lcs G i:=Xm _ (S.mem ⟨i,j⟩) _
  have hb:=S.oW i π j7 (λv=> (S.c_ ⟨i,j⟩ ⟨i,v⟩).val) f6 cI hpow
  rw[← map_pow]
  have e1:(⟨g ⟨i,j⟩,S.mem ⟨i,j⟩⟩:lcs G i)^(p^a ⟨i,j⟩)=⟨_,cI⟩:=Zu (Vg _ _)
  rw[e1,hb,Finset.prod_filter]
  refine TQ rfl λv _=>?_
  by_cases hv:v<j
  · rw[if_pos hv]
  · rw[if_pos hv]
lemma aZ.t7 (S:aZ p a g) (hp:0<p) (i:Fin c) (hlast:(i:ℕ)+1<c∨lcs G ((i:ℕ)+1)=⊥) {L:Type*} [CommGroup L] (π:lcs G i→*L) (hπ:Zn π) (j7:∀ x:lcs G i,π x =1↔(x:G)∈lcs G ((i:ℕ)+1)):ZB L=p^∑ v:Fin (r i),a ⟨i,v⟩:=by have acx:π.ker=(lcs G ((i:ℕ)+1)).subgroupOf (lcs G i):=(by ext x;rw[Zm,ZT,j7]);rw[← S.BV hp i hlast];exact (YJ ((QuotientGroup.quotientMulEquivOfEq acx).symm.trans (Xj π hπ)).toEquiv).symm
lemma aZ.rS (S:aZ p a g) (hp:0<p) (i:Fin c)
    (hlast:(i:ℕ)+1<c∨lcs G ((i:ℕ)+1)=⊥) {L:Type*} [CommGroup L] [Finite L]
    (π:lcs G i→*L) (hπ:Zn π)
    (j7:∀ x:lcs G i,π x =1↔(x:G)∈lcs G ((i:ℕ)+1))
    (b:Fin (r i)→Fin (r i)→ℕ) (hb:∀ j v,(S.c_ ⟨i,j⟩ ⟨i,v⟩).val=b j v):
    ∃ φ :((Fin (r i)→ℤ)⧸g9 p (λv=>a ⟨i,v⟩) b)≃+Additive L,
      ∀ x:Fin (r i)→ℤ,φ (ZP x)=
        jU (λv=>π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩) x:=by
  have abT:∀ x:lcs G i,(x:G)∈lcs G ((i:ℕ)+1)→π x =1:=λx hx => (j7 x).2 hx
  have dV:ZA (ZF λv=>π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩)=⊤:=by rw[Yo];intro z _;obtain ⟨⟨x,hx⟩,rfl⟩:=hπ z;rw[S.oW i π abT (λv=> (S.nf.coord x ⟨i,v⟩).val) (l9 g S.mem (λh=> (S.nf.coord x h).val) i) hx (S.nV i hx)];exact Subgroup.prod_mem _ λv _=>Xm _ (ZD (Tk v)) _
  have dS:=S.t7 hp i hlast π hπ j7
  have m9:∀ j,jU (λv=>π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩) (kT p (λv=>a ⟨i,v⟩) b j)=0:=by intro j;apply Ek;beta_reduce;rw[← ofMul_pow,S.aaF i π abT j,ofMul_prod];simp only[ofMul_pow,hb]
  obtain ⟨φ, -,hφ⟩:=LV hp _ b _ dV dS m9
  exact ⟨φ,hφ⟩
lemma aZ.qX (S:aZ p a g) (i:Fin c) {L:Type*}
    [CommGroup L] (π:lcs G i→*L)
    (j7:∀ x:lcs G i,(x:G)∈lcs G ((i:ℕ)+1)→π x =1)
    (b:Fin (r i)→Fin (r i)→ℕ)
    (φ:((Fin (r i)→ℤ)⧸g9 p (λv=>a ⟨i,v⟩) b)≃+Additive L)
    (hφ:∀ x:Fin (r i)→ℤ,φ (ZP x)=jU (λv=>π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩) x) {x:G} (hx:x∈lcs G i):
    φ (ZP (λv=> ((S.nf.coord x ⟨i,v⟩:ℕ):ℤ)))=
      ZC (π ⟨x,hx⟩):=by
  rw[hφ,y3,S.oW i π j7 (λv=> (S.nf.coord x ⟨i,v⟩).val) (l9 g S.mem (λh=> (S.nf.coord x h).val) i) hx (S.nV i hx),ofMul_prod]
  simp only[ofMul_pow,natCast_zsmul]
lemma aZ.Ly [Finite G] (S:aZ p a g) (hp:0<p) (h0:0<c)
    (hlast:1<c∨lcs G 1=⊥) (b:Fin (r ⟨0,h0⟩)→Fin (r ⟨0,h0⟩)→ℕ)
    (hb:∀ j v,(S.c_ ⟨⟨0,h0⟩,j⟩ ⟨⟨0,h0⟩,v⟩).val=b j v):
    ∃ φ :((Fin (r ⟨0,h0⟩)→ℤ)⧸g9 p (λv=>a ⟨⟨0,h0⟩,v⟩) b)≃+
        Additive (Abelianization G),
      ∀ x,φ (ZP x)=jU (λv=>
        (ZJ.comp (lcs G 0).subtype) ⟨g ⟨⟨0,h0⟩,v⟩,S.mem ⟨⟨0,h0⟩,v⟩⟩) x:=by
  refine S.rS hp ⟨0,h0⟩ hlast (ZJ.comp (lcs G 0).subtype) ?_ ?_ b hb
  · intro z;obtain ⟨x,rfl⟩:=jz z;exact ⟨⟨x,Nb x⟩,rfl⟩
  · intro x;rw[Y0,UF, ← Zm,WV,e8];try exact U8
lemma aZ.LQ [Finite G] (S:aZ p a g) (hp:0<p) (h1:1<c) (hlast:2<c∨lcs G 2=⊥) (b:Fin (r ⟨1,h1⟩)→Fin (r ⟨1,h1⟩)→ℕ) (hb:∀ j v,(S.c_ ⟨⟨1,h1⟩,j⟩ ⟨⟨1,h1⟩,v⟩).val=b j v):∃ φ:((Fin (r ⟨1,h1⟩)→ℤ)⧸g9 p (λv=>a ⟨⟨1,h1⟩,v⟩) b)≃+Additive (gW G),∀ x,φ (ZP x)=jU (λv=>gd G ⟨g ⟨⟨1,h1⟩,v⟩,S.mem ⟨⟨1,h1⟩,v⟩⟩) x:=S.rS hp ⟨1,h1⟩ hlast (gd G) nF (λx =>jS x) b hb
lemma aZ.LR [Finite G] (S:aZ p a g) (hp:0<p) (h2:2<c) (hlast:3<c∨lcs G 3=⊥) (b:Fin (r ⟨2,h2⟩)→Fin (r ⟨2,h2⟩)→ℕ) (hb:∀ j v,(S.c_ ⟨⟨2,h2⟩,j⟩ ⟨⟨2,h2⟩,v⟩).val=b j v):∃ φ:((Fin (r ⟨2,h2⟩)→ℤ)⧸g9 p (λv=>a ⟨⟨2,h2⟩,v⟩) b)≃+Additive (oH G),∀ x,φ (ZP x)=jU (λv=>jI G ⟨g ⟨⟨2,h2⟩,v⟩,S.mem ⟨⟨2,h2⟩,v⟩⟩) x:=S.rS hp ⟨2,h2⟩ hlast (jI G) (nZ G) (λx =>jR x) b hb
end LfSimsLift
section LfFiber
variable {p:ℕ}
def jf {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (D:a9 m) (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):Set (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):={C | ∃ G∈T,d5 hp m G (⟨D,(B,C)⟩:cQ p m)}
end LfFiber
section LfLead
def dK {Q L:Type*} [AddCommGroup Q] [CommGroup L] (φ:Q≃+Additive L):
    L≃*Multiplicative Q where
  toFun x:=Zi (φ.symm (ZC x))
  invFun y:=ZW (φ (Vk y))
  left_inv x:=by simp
  right_inv y:=by simp
  map_mul' x y:=by show Zi (φ.symm (ZC x+ZC y))=_;exact (congrArg Zi (map_add φ.symm _ _)).trans (ofAdd_add _ _)
lemma MU {Q L:Type*} [AddCommGroup Q] [CommGroup L] (φ:Q≃+Additive L) (x:L):dK φ x =Zi (φ.symm (ZC x)):=rfl
lemma xd {Q L:Type*} [AddCommGroup Q] [CommGroup L] (φ:Q≃+Additive L) {x:L} {q:Q} (h:φ q=ZC x):dK φ x =Zi q:=by rw[MU, ← h,AddEquiv.symm_apply_apply]
abbrev kL {n:ℕ} (p:ℕ) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ):Type:=(Fin n→ℤ)⧸g9 p a b
lemma J4 {n:ℕ} (x:Fin n→ℤ) (j:Fin n):Yz j (x j)=x j•(Yz j (1:ℤ):Fin n→ℤ):=by funext i;by_cases h:i=j;(· subst h;simp);· subst h
lemma uq {n:ℕ} (p:ℕ) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ):
    ZA (ZF λj:Fin n=>
      Zi (ZP (Yz j (1:ℤ)):kL p a b))=⊤:=by
  rw[Yo]
  rintro z -
  obtain ⟨x,hx⟩:=UG (Vk z)
  have hz:z=Zi (ZP x:kL p a b):=by rw[hx];rfl
  rw[hz]
  have key:∀ s:Finset (Fin n),Zi
      (ZP (∑ j∈s,Yz j (x j)):kL p a b)∈
      ZA (ZF λj:Fin n=>
        Zi (ZP (Yz j (1:ℤ)):kL p a b)):=by
    intro s
    refine Xn s ?_ ?_
    · rw[P7,Oi,ofAdd_zero];exact Yl _
    · intro j s hj ih;rw[TV hj,Oj,ofAdd_add];refine Yq _ ?_ ih;rw[J4 x j,Ol,ofAdd_zsmul];exact Ry _ (ZD (Tk j)) _
  have h:=key ZU
  rwa[Finset.univ_sum_single]at h
lemma Ds {n p:ℕ} {a:Fin n→ℕ} {b:Fin n→Fin n→ℕ} {L:Type*} [CommGroup L] (φ:kL p a b≃+Additive L) {N:ℕ} (hL:ZB L=N):ZB (Multiplicative (kL p a b))=N:=by rw[← hL,YJ (Vk:Multiplicative (kL p a b)≃_),YJ φ.toEquiv];exact YJ ZW
abbrev aP {c:ℕ} (h2:2<c):Fin c:=⟨0,by omega⟩
abbrev aY {c:ℕ} (h2:2<c):Fin c:=⟨1,by omega⟩
abbrev bY {c:ℕ} (h2:2<c):Fin c:=⟨2,h2⟩
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G}
def aZ.i6 (S:aZ p a g) (h2:2<c):Fin (r (aP h2))→Fin (r (aP h2))→Fin (r (aY h2))→ℕ:=λj k v=> (S.nf.coord ⁅g ⟨aP h2,j⟩,g ⟨aP h2,k⟩⁆ ⟨aY h2,v⟩).val
def aZ.lJ (S:aZ p a g) (h2:2<c):Fin (r (aY h2))→Fin (r (aP h2))→Fin (r (bY h2))→ℕ:=λj k v=> (S.nf.coord ⁅g ⟨aY h2,j⟩,g ⟨aP h2,k⟩⁆ ⟨bY h2,v⟩).val
structure aZ.kQ (S:aZ p a g) (h2:2<c)
    (b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ)
    (b1:Fin (r (aY h2))→Fin (r (aY h2))→ℕ)
    (b2:Fin (r (bY h2))→Fin (r (bY h2))→ℕ) where
  φ1:kL p (λv=>a ⟨aP h2,v⟩) b0≃+Additive (Abelianization G)
  φ2:kL p (λv=>a ⟨aY h2,v⟩) b1≃+Additive (gW G)
  φ3:kL p (λv=>a ⟨bY h2,v⟩) b2≃+Additive (oH G)
  adr :∀ x,φ1 (ZP x)=jU (λv=> (ZJ.comp (lcs G 0).subtype) ⟨g ⟨aP h2,v⟩,S.mem ⟨aP h2,v⟩⟩) x
  abH:∀ x,φ2 (ZP x)=jU (λv=>gd G ⟨g ⟨aY h2,v⟩,S.mem ⟨aY h2,v⟩⟩) x
  ac9:∀ x,φ3 (ZP x)=jU (λv=>jI G ⟨g ⟨bY h2,v⟩,S.mem ⟨bY h2,v⟩⟩) x
  abI:ZB (gW G)=p^∑ v,a ⟨aY h2,v⟩
  abD:ZB (oH G)=p^∑ v,a ⟨bY h2,v⟩
lemma aZ.t9 [Finite G] (S:aZ p a g) (hp:0<p) (h2:2<c) (hlast:3<c∨lcs G 3=⊥) (b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ) (b1:Fin (r (aY h2))→Fin (r (aY h2))→ℕ) (b2:Fin (r (bY h2))→Fin (r (bY h2))→ℕ) (Fe:∀ j v,(S.c_ ⟨aP h2,j⟩ ⟨aP h2,v⟩).val=b0 j v) (tM:∀ j v,(S.c_ ⟨aY h2,j⟩ ⟨aY h2,v⟩).val=b1 j v) (uL:∀ j v,(S.c_ ⟨bY h2,j⟩ ⟨bY h2,v⟩).val=b2 j v):Nonempty (S.kQ h2 b0 b1 b2):=by obtain ⟨φ1,h1⟩:=S.Ly hp (by omega) (Y7 (by omega)) b0 Fe;obtain ⟨φ2,jK⟩:=S.LQ hp (by omega) (Y7 h2) b1 tM;obtain ⟨φ3,h3⟩:=S.LR hp h2 hlast b2 uL;have c2:=S.t7 hp (aY h2) (Y7 (show (1:ℕ)+1<c by omega)) (gd G) nF (λx =>jS x);have c3:=S.t7 hp (bY h2) hlast (jI G) (nZ G) (λx =>jR x);exact ⟨⟨φ1,φ2,φ3,h1,jK,h3,c2,c3⟩⟩
variable {S:aZ p a g} {h2:2<c} {b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ} {b1:Fin (r (aY h2))→Fin (r (aY h2))→ℕ} {b2:Fin (r (bY h2))→Fin (r (bY h2))→ℕ}
lemma aZ.kQ.Mh (I:S.kQ h2 b0 b1 b2) (v:Fin (r (aP h2))):dK I.φ1 (ZJ (g ⟨aP h2,v⟩))=Zi (ZP (Yz v (1:ℤ))):=xd _ ((I.adr _).trans (qy _ v))
lemma aZ.kQ.aaG (I:S.kQ h2 b0 b1 b2) (v:Fin (r (aY h2))):dK I.φ2 (gd G ⟨g ⟨aY h2,v⟩,S.mem ⟨aY h2,v⟩⟩)=Zi (ZP (Yz v (1:ℤ))):=xd _ ((I.abH _).trans (qy _ v))
lemma aZ.kQ.Fk (I:S.kQ h2 b0 b1 b2) {x:G} (hx:x∈lcs G 1):dK I.φ2 (gd G ⟨x,hx⟩)=Zi (ZP (λv=> ((S.nf.coord x ⟨aY h2,v⟩:ℕ):ℤ))):=xd _ (S.qX (aY h2) (gd G) (λy hy=> (jS y).2 hy) b1 I.φ2 I.abH hx)
lemma aZ.kQ.Nc (I:S.kQ h2 b0 b1 b2) {x:G} (hx:x∈lcs G 2):dK I.φ3 (jI G ⟨x,hx⟩)=Zi (ZP (λv=> ((S.nf.coord x ⟨bY h2,v⟩:ℕ):ℤ))):=xd _ (S.qX (bY h2) (jI G) (λy hy=> (jR y).2 hy) b2 I.φ3 I.ac9 hx)
variable {G':Type u} [Group G'] {g':aR c r→G'} {S':aZ p a g'}
lemma aZ.Qr (hp:0<p) (I:S.kQ h2 b0 b1 b2) (I':S'.kQ h2 b0 b1 b2) (hT1:qV (dK I.φ1) (dK I.φ2)=qV (dK I'.φ1) (dK I'.φ2)) (hT2:t5 (dK I.φ1) (dK I.φ2) (dK I.φ3)=t5 (dK I'.φ1) (dK I'.φ2) (dK I'.φ3)):S.i6 h2=S'.i6 h2∧S.lJ h2=S'.lJ h2:=by have ha:∀ i,dK I.φ1 (ZJ (g ⟨aP h2,i⟩))=dK I'.φ1 (ZJ (g' ⟨aP h2,i⟩)):=(λi=> (I.Mh i).trans (I'.Mh i).symm);constructor;(· funext j k;have hc:=LH (dK I.φ1) (dK I.φ2) (dK I'.φ1) (dK I'.φ2) hT1 (λi=>g ⟨aP h2,i⟩) (λi=>g' ⟨aP h2,i⟩) ha j k;have hc':=((I.Fk (cw (g ⟨aP h2,j⟩) (g ⟨aP h2,k⟩)).2).symm.trans hc).trans (I'.Fk (cw (g' ⟨aP h2,j⟩) (g' ⟨aP h2,k⟩)).2);exact Ja hp _ b1 I.φ2 I.abI (S.i6 h2 j k) (S'.i6 h2 j k) (λv=> (S.nf.coord ⁅g ⟨aP h2,j⟩,g ⟨aP h2,k⟩⁆ ⟨aY h2,v⟩).isLt) (λv=> (S'.nf.coord ⁅g' ⟨aP h2,j⟩,g' ⟨aP h2,k⟩⁆ ⟨aY h2,v⟩).isLt) (Zi.injective hc'));· funext j k;have hw:dK I.φ2 (gd G ⟨g ⟨aY h2,j⟩,S.mem ⟨aY h2,j⟩⟩)=dK I'.φ2 (gd G' ⟨g' ⟨aY h2,j⟩,S'.mem ⟨aY h2,j⟩⟩):=(I.aaG j).trans (I'.aaG j).symm;have hc:=LW (dK I.φ1) (dK I.φ2) (dK I.φ3) (dK I'.φ1) (dK I'.φ2) (dK I'.φ3) hT2 _ _ hw (g ⟨aP h2,k⟩) (g' ⟨aP h2,k⟩) (ha k);have hc':=((I.Nc (uW ⟨g ⟨aY h2,j⟩,S.mem ⟨aY h2,j⟩⟩ (g ⟨aP h2,k⟩)).2).symm.trans hc).trans (I'.Nc (uW ⟨g' ⟨aY h2,j⟩,S'.mem ⟨aY h2,j⟩⟩ (g' ⟨aP h2,k⟩)).2);exact Ja hp _ b2 I.φ3 I.abD (S.lJ h2 j k) (S'.lJ h2 j k) (λv=> (S.nf.coord ⁅g ⟨aY h2,j⟩,g ⟨aP h2,k⟩⁆ ⟨bY h2,v⟩).isLt) (λv=> (S'.nf.coord ⁅g' ⟨aY h2,j⟩,g' ⟨aP h2,k⟩⁆ ⟨bY h2,v⟩).isLt) (Zi.injective hc')
end LfLead
section LfLeadCount
variable {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ}
lemma vT (hp:p.Prime) (h2:2<c)
    (b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ)
    (b1:Fin (r (aY h2))→Fin (r (aY h2))→ℕ)
    (b2:Fin (r (bY h2))→Fin (r (bY h2))→ℕ) {s:ℕ} (hs:s≤ r (aP h2))
    (D:Finset (Fin (r (aP h2))×Fin (r (aP h2))))
    (hD:∀ q∈D,q.1<q.2∧(q.1:ℕ)<s)
    (w:Fin (r (aP h2))×Fin (r (aP h2))→Fin (r (aY h2))→ℕ)
    (Λ:Set ((Fin (r (aP h2))→Fin (r (aP h2))→Fin (r (aY h2))→ℕ)×(Fin (r (aY h2))→Fin (r (aP h2))→Fin (r (bY h2))→ℕ)))
    (hΛ:∀ x∈Λ,∃ (G:Type u) (_:Group G) (_:Finite G) (g:aR c r→G) (S:aZ p a g),(∀ j v,(S.c_ ⟨aP h2,j⟩ ⟨aP h2,v⟩).val=b0 j v)∧(∀ j v,(S.c_ ⟨aY h2,j⟩ ⟨aY h2,v⟩).val=b1 j v)∧(∀ j v,(S.c_ ⟨bY h2,j⟩ ⟨bY h2,v⟩).val=b2 j v)∧(3<c∨lcs G 3=⊥)∧lcs G 1≤⁅ZA ((λj=>g ⟨aP h2,j⟩) '' {j | (j:ℕ)<s}),ZA ((λj=>g ⟨aP h2,j⟩) '' {j | (j:ℕ)<s})⁆⊔lcs G 2∧(∀ q∈D,S.i6 h2 q.1 q.2=w q)∧x =(S.i6 h2,S.lJ h2)):
    Λ.ncard≤∑ β∈(ZM (min (∑ v,a ⟨aY h2,v⟩) (∑ v,a ⟨bY h2,v⟩)+1)).filter
        (λβ=> (∑ v,a ⟨bY h2,v⟩)≤ s*β),
      p ^ (s*(β *(r (aY h2)+(∑ v,a ⟨bY h2,v⟩)+1 - β)))*
        p ^(((r (aP h2)).choose 2 - D.card)*(∑ v,a ⟨aY h2,v⟩) -
          (r (aP h2) - s).choose 2*β):=by
  classical
  have nU:=hp.pos
  have:Finite (kL p (λv=>a ⟨aP h2,v⟩) b0):=(nC nU _ b0).1
  have:Finite (kL p (λv=>a ⟨aY h2,v⟩) b1):=(nC nU _ b1).1
  have:Finite (kL p (λv=>a ⟨bY h2,v⟩) b2):=(nC nU _ b2).1
  have:Finite (Multiplicative (kL p (λv=>a ⟨aP h2,v⟩) b0)):=SI _ Zi
  have:Finite (Multiplicative (kL p (λv=>a ⟨aY h2,v⟩) b1)):=SI _ Zi
  have:Finite (Multiplicative (kL p (λv=>a ⟨bY h2,v⟩) b2)):=SI _ Zi
  rcases Λ.eq_empty_or_nonempty with hE | ⟨x0,kJ⟩
  · rw[hE,Y3];exact Zv _
  obtain ⟨G0,_,_,g0,S0,Fe,tM,uL,hl, -, -, -⟩:=hΛ x0 kJ
  obtain ⟨I0⟩:=S0.t9 nU h2 hl b0 b1 b2 Fe tM uL
  have lH:=Ds I0.φ2 I0.abI
  have jN:=Ds I0.φ3 I0.abD
  have:=qd (L1:=Multiplicative (kL p (λv=>a ⟨aP h2,v⟩) b0)) (L2:=Multiplicative (kL p (λv=>a ⟨aY h2,v⟩) b1)) (L3:=Multiplicative (kL p (λv=>a ⟨bY h2,v⟩) b2))
  let gg:Fin (r (aP h2))→Multiplicative (kL p (λv=>a ⟨aP h2,v⟩) b0):=λj=>Zi (ZP (Yz j (1:ℤ)))
  let yy:Fin (r (aY h2))→Multiplicative (kL p (λv=>a ⟨aY h2,v⟩) b1):=λj=>Zi (ZP (Yz j (1:ℤ)))
  let vv:Fin (r (aP h2))×Fin (r (aP h2))→Multiplicative (kL p (λv=>a ⟨aY h2,v⟩) b1):=λq=>Zi (ZP (λv=> ((w q v:ℕ):ℤ)))
  obtain ⟨R,hR⟩:∃ R:((Fin (r (aP h2))→Fin (r (aP h2))→Fin (r (aY h2))→ℕ)×(Fin (r (aY h2))→Fin (r (aP h2))→Fin (r (bY h2))→ℕ))→((Multiplicative (kL p (λv=>a ⟨aP h2,v⟩) b0)→*Multiplicative (kL p (λv=>a ⟨aP h2,v⟩) b0)→*Multiplicative (kL p (λv=>a ⟨aY h2,v⟩) b1))×(Multiplicative (kL p (λv=>a ⟨aY h2,v⟩) b1)→*Multiplicative (kL p (λv=>a ⟨aP h2,v⟩) b0)→*Multiplicative (kL p (λv=>a ⟨bY h2,v⟩) b2)))→Prop,R=λx β=> ∃ (G:Type u) (_:Group G) (g:aR c r→G) (S:aZ p a g) (I:S.kQ h2 b0 b1 b2),x =(S.i6 h2,S.lJ h2)∧β=(qV (dK I.φ1) (dK I.φ2),t5 (dK I.φ1) (dK I.φ2) (dK I.φ3)):=⟨_,rfl⟩
  have abi:∀ x x' β,R x β→R x' β→x =x':=by intro x x' β h h';rw[hR]at h h';obtain ⟨G,_,g,S,I,rfl,rfl⟩:=h;obtain ⟨G',_,g',S',I',rfl,hβ⟩:=h';obtain ⟨h1,jK⟩:=Tn.inj hβ;obtain ⟨e1,e2⟩:=aZ.Qr nU I I' h1 jK;rw[e1,e2]
  have qO:∀ x∈Λ,∃ β,β∈DM (Multiplicative (kL p (λv=>a ⟨bY h2,v⟩) b2)) s gg D vv∧R x β:=by intro x hx;obtain ⟨G,_,_,g,S,Fe,tM,uL,hl,dD,hDw,rfl⟩:=hΛ x hx;obtain ⟨I⟩:=S.t9 nU h2 hl b0 b1 b2 Fe tM uL;refine ⟨_,aag (dK I.φ1) (dK I.φ2) (dK I.φ3) (λj=>g ⟨aP h2,j⟩) gg (λj=>I.Mh j) dD D vv (λq hq=>?_),?_⟩;swap;(· rw[hR];exact ⟨G,inferInstance,g,S,I,rfl,rfl⟩);refine (I.Fk (cw (g ⟨aP h2,q.1⟩) (g ⟨aP h2,q.2⟩)).2).trans ?_;show _=Zi (ZP (λv=> ((w q v:ℕ):ℤ)));rw[← hDw q hq];rfl
  let F:=λx =>if h:x∈Λ then XP (qO x h) else 1
  have hF:∀ x (h:x∈Λ),F x =XP (qO x h):=λx h=>dif_pos h
  have n9:∀ x∈Λ,F x∈DM (Multiplicative (kL p (λv=>a ⟨bY h2,v⟩) b2)) s gg D vv:=λx h=>by rw[hF x h];exact (Ym (qO x h)).1
  have fo:WP F Λ:=by intro x hx x' oK he;refine abi x x' (F x) ?_ ?_;(· rw[hF x hx];exact (Ym (qO x hx)).2);· rw[he,hF x' oK];exact (Ym (qO x' oK)).2
  refine (YM F n9 fo (Zl _)).trans ?_
  exact Os hp hs lH jN yy (uq p _ b1) gg (uq p _ b0) D hD vv
end LfLeadCount
section LfFlat
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
lemma aE.LG [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (t k:Fin d.n) (hrec:d.q8 t k) (k':aR c (mK r c)):((hS.toaZ hp hn).nf.coord ⁅X t,X k⁆ k').val=d.c t k (hS.aV hn k'):=by have vF:⁅X t,X k⁆=gJ X (d.c t k):=(by rcases hrec with (⟨h1,h2,h3⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩);(· exact hS.e7.DQ t k h1 h2 h3);(· exact hS.e7.DQ t k h1 h2 h3);· exact hS.e7.DQ t k h1 h2 h3);have hx:=Ym (hS.kW ⁅X t,X k⁆);have h2:=hS.tj _ (d.c t k) hx.1 (λv=>hS.bounded.2 t k v) (hx.2.symm.trans vF);show XP (hS.kW ⁅X t,X k⁆) (hS.aV hn k')=_;rw[h2]
lemma aE.vO [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ}
    (hn:d.n=aD r c) (k1 k2 k3:aR c (mK r c))
    (hrec:d.q8 (hS.aV hn k1) (hS.aV hn k2)):
    je d (hS.aV hn k1).val (hS.aV hn k2).val (hS.aV hn k3).val=
      ((hS.toaZ hp hn).nf.coord
        ⁅X (hS.aV hn k1),X (hS.aV hn k2)⁆ k3).val:=by
 unfold je
 rw[dif_pos (show _∧_∧_ from ⟨(hS.aV hn k1).isLt,(hS.aV hn k2).isLt,(hS.aV hn k3).isLt⟩)]
 refine (if_pos ?_).trans ?_
 · exact hrec
 · exact hrec
lemma aE.JR (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (h0:0<c)
    (dD:lcs G 1≤⁅ZA (u '' ZH d.s),ZA (u '' ZH d.s)⁆⊔lcs G 2):
    d.s ≤ r 0∧lcs G 1≤⁅ZA ((λj:Fin (mK r c ⟨0,h0⟩)=>
        X (hS.aV hn ⟨⟨0,h0⟩,j⟩)) '' {j | (j:ℕ)<d.s}),
      ZA ((λj:Fin (mK r c ⟨0,h0⟩)=>
        X (hS.aV hn ⟨⟨0,h0⟩,j⟩)) '' {j | (j:ℕ)<d.s})⁆⊔lcs G 2:=by
  have e0:aD r 0=0:=rfl
  have hsn:=hS.valid.y9
  have kB:d.s≤ r 0:=by rcases Yj d.s with (h | h);(· omega);· have hl:=hS.valid.core ⟨d.s - 1,by omega⟩ (show d.s - 1<d.s by omega);have:=((hS.fD ⟨d.s - 1,by omega⟩ 0).mp hl).2;rw[e0]at this;show d.s≤ r 0;have h':d.s - 1< r 0:=(by simpa using this);omega
  have hX:∀ (k:ℕ) (hk:k<d.s) (GQ:k< mK r c ⟨0,h0⟩),X (hS.aV hn ⟨⟨0,h0⟩,⟨k,GQ⟩⟩)=u k:=by intro k hk GQ;have hv:hS.aV hn ⟨⟨0,h0⟩,⟨k,GQ⟩⟩=⟨k,by omega⟩:=(by apply YL;rw[hS.oY hn];show aD r 0+k=k;rw[e0,zero_add]);rw[hv];exact hS.core ⟨k,by omega⟩ hk
  have aa7:u '' ZH d.s=(λj:Fin (mK r c ⟨0,h0⟩)=>X (hS.aV hn ⟨⟨0,h0⟩,j⟩)) '' {j | (j:ℕ)<d.s}:=by ext z;constructor;(· rintro ⟨k,hk,rfl⟩;have lK:k<d.s:=hk;exact ⟨⟨k,show k< r 0 by omega⟩,lK,hX k lK _⟩);· rintro ⟨k,hk,rfl⟩;have mJ:(j:ℕ)<d.s:=hj;exact ⟨j.val,mJ,(hX j.val mJ j.isLt).symm⟩
  rw[aa7]at dD
  exact ⟨kB,dD⟩
lemma aE.wB [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (h2:2<c) (j k:Fin (mK r c (aP h2))) (u6:j<k) (v:Fin (mK r c (aY h2))):je d (hS.aV hn ⟨aP h2,j⟩).val (hS.aV hn ⟨aP h2,k⟩).val (hS.aV hn ⟨aY h2,v⟩).val=(hS.toaZ hp hn).i6 h2 j k v:=hS.vO hp hn _ _ _ (Y7 ⟨hS.j6 hn _,hS.j6 hn _,by
    rw[XO,hS.oY hn,hS.oY hn]
    exact VN u6 _⟩)
lemma aE.F6 [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (h2:2<c) (j:Fin (mK r c (aY h2))) (k:Fin (mK r c (aP h2))) (hk:(k:ℕ)≤(d.df (hS.aV hn ⟨aY h2,j⟩)).2.val) (v:Fin (mK r c (bY h2))):je d (hS.aV hn ⟨aY h2,j⟩).val (hS.aV hn ⟨aP h2,k⟩).val (hS.aV hn ⟨bY h2,v⟩).val=(hS.toaZ hp hn).lJ h2 j k v:=hS.vO hp hn _ _ _ (XQ (Y7 ⟨hS.j6 hn _,by
    rw[hS.oY hn];show 0+(k:ℕ)≤_
    omega⟩))
end LfFlat
section LfCBGen
lemma NL (d:aO) (t k w:Fin d.n) (hrec:d.q8 t k):je d t.val k.val w.val=d.c t k w:=by unfold je;rw[dif_pos ⟨t.isLt,k.isLt,w.isLt⟩];exact if_pos hrec
lemma Qv {p:ℕ} (nU:0<p) {d:aO} (hb:d.Bounded p) (i j k:ℕ):je d i j k<p^lR d k:=by unfold je lR;by_cases h:i<d.n∧j<d.n∧k<d.n;(· rw[dif_pos h,dif_pos h.2.2];split_ifs;(· exact hb.2 _ _ _);· exact XD nU _);· exact XD nU _;exact XD nU _
end LfCBGen
section LfCBGroup
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
lemma aE.v7 (hS:aE p u d X r):
    lcs G 1≤⁅ZA (u '' ZH d.s),ZA (u '' ZH d.s)⁆⊔
      lcs G 2:=by
 refine (hS.xG 1).trans (sup_le_sup_right ?_ _)
 rw[ZE]
 rintro _ ⟨t,ht,rfl⟩
 have iQ:d.lv t=1:=ht
 have lO:=hS.e7.FL t (by omega)
 have h1:(d.df t).1< (d.df t).2:=hS.valid.o3 t iQ
 have h2:((d.df t).2:ℕ)<d.s:=hS.valid.kS t (by omega)
 have hf:((d.df t).1:ℕ)<d.s:=Uj (XO.mp h1) h2
 rw[Xb,lO,hS.core _ hf,hS.core _ h2]
 exact Zo (ZD ⟨_,hf,rfl⟩) (ZD ⟨_,h2,rfl⟩)
lemma aE.Jg (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (hc:1≤ c):lcs G c=⊥:=by rw[eq_bot_iff];refine (hS.JL c hc).trans ?_;rw[ZE];rintro _ ⟨t,ht,rfl⟩;exfalso;have h1:=hS.JE hn t;have h2:c≤d.lv t:=ht;omega
lemma aE.vh (hS:aE p u d X r) (hn:d.n=aD r 3) {i j k:ℕ}
    (h:je d i j k≠0):
    (i < j∧j<aD r 1∧aD r 1≤k∧k<aD r 3)∨
      (aD r 1≤ i∧i<aD r 2∧j<aD r 1∧j≤b9 d r (i - aD r 1)∧
        aD r 2≤k∧k<aD r 3):=by
 unfold je at h
 by_cases hr :i<d.n∧j<d.n∧k<d.n
 swap
 · rw[dif_neg hr]at h;exact absurd rfl h
 rw[dif_pos hr]at h
 by_cases hrec:d.q8 ⟨i,hr.1⟩ ⟨j,hr.2.1⟩
 swap
 · have hl:=hS.valid.core ⟨d.s - 1,by omega⟩ (show d.s - 1<d.s by omega);exact absurd rfl h
 rw[if_pos hrec]at h
 have L8:=hS.valid.zz _ _ _ h
 have hk3:=hS.JE hn ⟨k,hr.2.2⟩
 obtain ⟨ki1, -⟩:=(hS.fD ⟨k,hr.2.2⟩ (d.lv ⟨k,hr.2.2⟩)).mp rfl
 have ki1':aD r (d.lv ⟨k,hr.2.2⟩)≤k:=ki1
 have e01:aD r 1=aD r 0+r 0:=dM r 0
 have e12:aD r 2=aD r 1+r 1:=dM r 1
 have e0:aD r 0=0:=rfl
 have hkn:k<aD r 3:=by rw[← hn]; exact hr.2.2
 rcases hrec with ⟨h1,h2,h3⟩ | ⟨h1,h2⟩ | ⟨h1, -⟩
 · left;obtain ⟨-,j2⟩:=(hS.fD ⟨j,hr.2.1⟩ 0).mp h2;have j2':j<aD r 0+r 0:=j2;have Bw:aD r 1≤aD r (d.lv ⟨k,hr.2.2⟩):=g5 r (by omega);have h3':i<j:=h3;exact ⟨h3',by omega,by omega,hkn⟩
 · right;obtain ⟨i1,i2⟩:=(hS.fD ⟨i,hr.1⟩ 1).mp h1;have i1':aD r 1≤ i:=i1;have i2':i<aD r 1+r 1:=i2;have hlk:d.lv ⟨k,hr.2.2⟩=2:=(by omega);rw[hlk]at ki1';have Er :=kP d r ⟨i,hr.1⟩ (i - aD r 1) (by show aD r 1+(i - aD r 1)=i; omega);have KO:=hS.valid.kS ⟨i,hr.1⟩ (by omega);have hc0:=hS.valid.core (d.df ⟨i,hr.1⟩).2 KO;obtain ⟨-,c2⟩:=(hS.fD _ 0).mp hc0;have c2':((d.df ⟨i,hr.1⟩).2:ℕ)<aD r 0+r 0:= c2;have jK:j≤((d.df ⟨i,hr.1⟩).2:ℕ):=h2;refine ⟨i1',by omega,by omega,?_,ki1',hkn⟩;rw[Er];exact jK
 · exfalso;omega
lemma aE.Mx (hp:p.Prime) (hS:aE p u d X r) (t:Fin d.n)
    (hl:d.lv t=1) (k:ℕ):
    je d (d.df t).1.val (d.df t).2.val k=if k=t.val then 1 else 0:=by
  have f5:(d.df t).1< (d.df t).2:=hS.valid.o3 t hl
  have KO:((d.df t).2:ℕ)<d.s:=hS.valid.kS t (by omega)
  have hl0:d.lv (d.df t).1=0:=by have:=hS.valid.xB t (by omega);omega
  have acS:d.lv (d.df t).2=0:=hS.valid.core _ KO
  have vF:=hS.e7.DQ _ _ hl0 acS f5
  have lO:=hS.e7.FL t (by omega)
  have hbd:∀ v,delta t 1 v<p^d.a v:=by intro v;unfold delta;split_ifs;(· exact one_lt_pow' hp.one_lt (by have:=hS.a_pos v; omega));· exact XD hp.pos _
  have heq:=hS.tj (d.c (d.df t).1 (d.df t).2) (delta t 1) (λv=>hS.bounded.2 _ _ v) hbd (vF.symm.trans (lO.symm.trans (by rw[Ld,pow_one])))
  by_cases hk:k<d.n
  · show je d (d.df t).1.val (d.df t).2.val (⟨k,hk⟩:Fin d.n).val=_;rw[NL d (d.df t).1 (d.df t).2 ⟨k,hk⟩ (Y7 ⟨hl0,acS,f5⟩),heq];show (if (⟨k,hk⟩:Fin d.n)=t then 1 else 0)=_;by_cases qv:k=t.val;(· rw[if_pos (YL qv:(⟨k,hk⟩:Fin d.n)=t),if_pos qv]);· rw[if_pos (YL qv:(⟨k,hk⟩:Fin d.n)=t),if_pos qv]
  · show je d (d.df t).1.val (d.df t).2.val (⟨k,hk⟩:Fin d.n).val=_;rw[h1,if_neg (by have:=t.isLt; omega)]
lemma aE.G7 (hp:p.Prime) (hS:aE p u d X r) (bU:2≤d.s) {j:ℕ}
    (hj:j< r 1) (k:ℕ):
    je d (t8 d r j) (b9 d r j) k=if k=aD r 1+j then 1 else 0:=by
  obtain ⟨h,hl⟩:=hS.pZ bU j hj
  rw[rV d r ⟨aD r 1+j,h⟩ j rfl,kP d r ⟨aD r 1+j,h⟩ j rfl]
  exact hS.Mx hp ⟨aD r 1+j,h⟩ hl k
lemma aE.q5 (hS:aE p u d X r) (bU:2≤d.s) {j:ℕ} (hj:j< r 1):t8 d r j<b9 d r j:=by obtain ⟨h,hl⟩:=hS.pZ bU j hj;rw[rV d r ⟨aD r 1+j,h⟩ j rfl,kP d r ⟨aD r 1+j,h⟩ j rfl];exact hS.valid.o3 _ hl
lemma aE.yF (hS:aE p u d X r) (bU:2≤d.s) {j j':ℕ} (hj:j< r 1) (mJ:j'< r 1) (h1:t8 d r j=t8 d r j') (h2:b9 d r j=b9 d r j'):j=j':=by obtain ⟨h,hl⟩:=hS.pZ bU j hj;obtain ⟨h',hl'⟩:=hS.pZ bU j' mJ;rw[rV d r ⟨aD r 1+j,h⟩ j rfl,rV d r ⟨aD r 1+j',h'⟩ j' rfl]at h1;rw[kP d r ⟨aD r 1+j,h⟩ j rfl,kP d r ⟨aD r 1+j',h'⟩ j' rfl]at h2;have e:=hS.Lj _ _ hl hl' (YL h1) (YL h2);have e':aD r 1+j=aD r 1+j':= congrArg Ty e;omega
lemma aE.Q6 [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ}
    (hn:d.n=aD r c) (h2:2<c) (r':Fin c→ℕ) (hr :∀ i:Fin c,r i.val=r' i)
    (a':aR c r'→ℕ) (ha:∀ k:aR c r',a' k=lR d (aD r k.1.val+k.2.val)):
    ∃ (g':aR c r'→G) (S:aZ p a' g'),
      (∀ (i:Fin c) (j v:Fin (r' i)),(S.c_ ⟨i,j⟩ ⟨i,v⟩).val=sO d (aD r i.val+j.val) (aD r i.val+v.val))∧
      (∀ (j k:Fin (r' (aP h2))) (v:Fin (r' (aY h2))),j<k→ S.i6 h2 j k v=je d (aD r 0+j.val) (aD r 0+k.val) (aD r 1+v.val))∧
      (∀ (j:Fin (r' (aY h2))) (k:Fin (r' (aP h2))) (v:Fin (r' (bY h2))),k.val≤b9 d r j.val→ S.lJ h2 j k v=je d (aD r 1+j.val) (aD r 0+k.val) (aD r 2+v.val))∧
      lcs G 1≤⁅ZA ((λj=>g' ⟨aP h2,j⟩) '' {j | (j:ℕ)<d.s}),
        ZA ((λj=>g' ⟨aP h2,j⟩) '' {j | (j:ℕ)<d.s})⁆⊔lcs G 2:=by
  have hr':mK r c=r':= funext hr
  subst hr'
  have uu:a'=λk=>d.a (hS.aV hn k):= funext λk=> (ha k).trans (hS.r8 hn k)
  subst uu
  refine ⟨λk=>X (hS.aV hn k),hS.toaZ hp hn,λi j v=>?_,λj k v u6=>?_,λj k v hk=>?_,?_⟩
  · exact (hS.u7 hp hn ⟨i,j⟩ ⟨i,v⟩).symm
  · exact (hS.u7 hp hn ⟨i,j⟩ ⟨i,v⟩).symm
  · exact (hS.u7 hp hn ⟨i,j⟩ ⟨i,v⟩).symm;exact (hS.F6 hp hn h2 j k lK v).symm
  · exact (hS.u7 hp hn ⟨i,j⟩ ⟨i,v⟩).symm
end LfCBGroup
section LfCBCount
def kM {p m:ℕ} (D:a9 m)
    (C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)) (i j k:ℕ):ℕ:=
  if h:i<D.2.2.1.tot∧j<D.2.2.1.tot∧k<D.2.2.1.tot then
    (C ⟨i,h.1⟩ ⟨j,h.2.1⟩ ⟨k,h.2.2⟩).val
  else 0
def acV {p m:ℕ} (D:a9 m) (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))
    (i j:ℕ):ℕ:=
  if h:i<D.2.2.1.tot∧j<D.2.2.1.tot then (B ⟨i,h.1⟩ ⟨j,h.2⟩).val else 0
def adh {m:ℕ} (D:a9 m) (k:ℕ):ℕ:=
  if h:k<D.2.1.val - 1 then (D.2.2.2.1.1 ⟨k,h⟩).val else 0
def dO {m:ℕ} (D:a9 m) (j:ℕ):ℕ:=
  if h:j<D.2.2.1.r2 then (D.2.2.2.2.1.1 ⟨j,h⟩).val else 0
lemma Nr {p m:ℕ} (D:a9 m) (C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)) (i j k:Fin D.2.2.1.tot):kM D C i.val j.val k.val=(C i j k).val:=by unfold kM;rw[dif_pos ⟨i.isLt,j.isLt,k.isLt⟩]
lemma aE.kR {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO}
    {X:Fin d.n→G} {r :ℕ→ℕ} [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (bZ:d.n≤ m) (bU:2≤d.s) (hsum:∑ t,d.a t=m) {D:a9 m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e:hS.k6 hp m bZ bU hsum=⟨D,(B,C)⟩):
    hS.nL=D.1.val∧d.s=D.2.1.val∧(∀ i<hS.nL,r i=aW D i)∧lR d=qL D ∧
      kM D C=je d∧acV D B=sO d∧(∀ k<d.s - 1,ov d r k=adh D k)∧
      (∀ j< r 1,t8 d r j=dO D j):=by
 refine ⟨(hS.J9 hp bZ bU hsum).symm.trans (congrArg rdC e),(hS.Kh hp bZ bU hsum).symm.trans (congrArg rdS e),λi hi=>?_,?_,?_,?_,λk hk=>?_,λj hj=>?_⟩
 · have h:= congrFun (congrArg rdR e) i;rw[hS.DS hp bZ bU hsum,dif_pos hi]at h;exact h
 · funext j;exact (hS.DZ hp bZ bU hsum j).symm.trans (congrFun (congrArg rdA e) j)
 · funext i j k;exact ((hS.Fp hp bZ bU hsum i j k).symm.trans (congrFun (congrFun (congrFun (congrArg QG e) i) j) k)).symm
 · funext i j k;exact ((hS.DU hp bZ bU hsum i j).symm.trans (congrFun (congrFun (congrArg rdB e) i) j)).symm
 · funext j;rw[hS.DA hp bZ bU hsum,dif_pos hk]at h;exact h
 · have h:= congrFun (congrArg rdF e) j
   rw [hS.JS hp bZ bU hsum,dif_pos (show j< (hS.f8 hp bZ).r2 by
     rw[hS.oq hp bZ bU]; exact hj)]at h
   exact h
lemma z8 {G₁ G₂:Type u} [Group G₁] [Group G₂] {p:ℕ} {u₁:ℕ→G₁} {d₁:aO} {X₁:Fin d₁.n→G₁} {r₁:ℕ→ℕ} {u₂:ℕ→G₂} {d₂:aO} {X₂:Fin d₂.n→G₂} {r₂:ℕ→ℕ} (jL:aE p u₁ d₁ X₁ r₁) (lU:aE p u₂ d₂ X₂ r₂) (oC:2≤d₁.s) (hs:d₁.s=d₂.s) (jB:r₁ 1=r₂ 1) (o_:∀ k<d₁.s - 1,ov d₁ r₁ k= ov d₂ r₂ k):∀ j< r₁ 1,b9 d₁ r₁ j=b9 d₂ r₂ j:=by have oX:2≤d₂.s:=(by omega);have ac7:∀ k,((ZM (r₁ 1)).filter (λj=>b9 d₁ r₁ j=k)).card=((ZM (r₁ 1)).filter (λj=>b9 d₂ r₂ j=k)).card:=(by intro k;by_cases hk:1≤k∧k<d₁.s;(· have h:= o_ (k - 1) (by omega);unfold ov at h;rw[← jB,show k - 1+1=k by omega]at h;exact h);· have h:= o_ (k - 1) (by omega);have e2:(ZM (r₁ 1)).filter (λj=>b9 d₂ r₂ j=k)= ∅ :=WC.mpr λj hj=>(by have mJ:j< r₂ 1:=(by rw[← jB]; exact Zt.mp hj);have:=lU.jD oX j mJ;omega);rw[e1,e2]);intro j hj;exact vP _ _ _ (λi j hij hj=>jL.xW oC i j hij hj) (λi j hij hj=>lU.xW oX i j hij (by rw[← jB]; exact hj)) ac7 j hj
abbrev ko {m:ℕ} (D:a9 m) (h2:2<D.1.val):Type:=(Fin (aF D (aP h2))→Fin (aF D (aP h2))→Fin (aF D (aY h2))→ℕ)×(Fin (aF D (aY h2))→Fin (aF D (aP h2))→Fin (aF D (bY h2))→ℕ)
abbrev DE (p:ℕ) {m:ℕ} (D:a9 m) (h2:2<D.1.val):Type:=(v:Fin (aF D (bY h2)))→Fin (p^bT D ⟨bY h2,v⟩)
def jG {p m:ℕ} (D:a9 m) (h2:2<D.1.val) (C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):ko D h2:=(λj k v=>kM D C (aD (aW D) 0+j.val) (aD (aW D) 0+k.val) (aD (aW D) 1+v.val),λj k v=>kM D C (aD (aW D) 1+j.val) (aD (aW D) 0+k.val) (aD (aW D) 2+v.val))
def qI {p m:ℕ} (nU:0<p) (D:a9 m) (h2:2<D.1.val) (C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):Fin (aF D (aP h2))×Fin (aF D (aP h2))→DE p D h2:=λq v=> ⟨kM D C (aD (aW D) 0+q.1.val) (aD (aW D) 0+q.2.val) (aD (aW D) 2+v.val) % p^bT D ⟨bY h2,v⟩,W3 _ (XD nU _)⟩
def mO {m:ℕ} (D:a9 m) (h2:2<D.1.val) (co:ℕ→ℕ) (x:ko D h2):
    ko D h2:=
  (fun j k v=>if j<k then x.1 j k v else 0,
    λj k v=>if k.val≤ co j.val then x.2 j k v else 0)
def gO {m:ℕ} (D:a9 m) (h2:2<D.1.val) (f co:ℕ→ℕ):Finset (Fin (aF D (aP h2))×Fin (aF D (aP h2))):=ZU.filter (λq=> ∃ j:Fin (aF D (aY h2)),q.1.val= f j.val∧q.2.val= co j.val)
def Cd {m:ℕ} (D:a9 m) (h2:2<D.1.val) (f co:ℕ→ℕ)
    (q:Fin (aF D (aP h2))×Fin (aF D (aP h2))) (v:Fin (aF D (aY h2))):ℕ:=
  if q.1.val= f v.val∧q.2.val= co v.val then 1 else 0
def iw {p m:ℕ} (D:a9 m) (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)) (i:Fin D.1.val) (j v:Fin (aF D i)):ℕ:=acV D B (aD (aW D) i.val+j.val) (aD (aW D) i.val+v.val)
def xO (p:ℕ) {m:ℕ} (D:a9 m) (h2:2<D.1.val)
    (b0:Fin (aF D (aP h2))→Fin (aF D (aP h2))→ℕ)
    (b1:Fin (aF D (aY h2))→Fin (aF D (aY h2))→ℕ)
    (b2:Fin (aF D (bY h2))→Fin (aF D (bY h2))→ℕ)
    (Dp:Finset (Fin (aF D (aP h2))×Fin (aF D (aP h2))))
    (w:Fin (aF D (aP h2))×Fin (aF D (aP h2))→Fin (aF D (aY h2))→ℕ):
    Set (ko D h2):=
  {x | (∃ (G:Type) (_:Group G) (_:Finite G) (g:aR D.1.val (aF D)→G)
      (S:aZ p (bT D) g),
      (∀ j v,(S.c_ ⟨aP h2,j⟩ ⟨aP h2,v⟩).val=b0 j v)∧
      (∀ j v,(S.c_ ⟨aY h2,j⟩ ⟨aY h2,v⟩).val=b1 j v)∧
      (∀ j v,(S.c_ ⟨bY h2,j⟩ ⟨bY h2,v⟩).val=b2 j v)∧
      (3<D.1.val∨lcs G 3=⊥)∧
      lcs G 1≤⁅ZA ((λj=>g ⟨aP h2,j⟩) '' {j | (j:ℕ)<D.2.1.val}),ZA ((λj=>g ⟨aP h2,j⟩) '' {j | (j:ℕ)<D.2.1.val})⁆⊔lcs G 2∧
      (∀ q∈Dp,S.i6 h2 q.1 q.2=w q)∧
      x =(S.i6 h2,S.lJ h2))∧
    (∀ j k v,x.1 j k v<p^bT D ⟨aY h2,v⟩)∧
    (∀ j k v,x.2 j k v<p^bT D ⟨bY h2,v⟩)}
def lM (p:ℕ) {m:ℕ} (nU:0<p) (D:a9 m) (h2:2<D.1.val)
    (Dp:Finset (Fin (aF D (aP h2))×Fin (aF D (aP h2)))):
    Set (Fin (aF D (aP h2))×Fin (aF D (aP h2))→DE p D h2):=
  {c | ∀ q,q∉(ZU.filter
      (λq:Fin (aF D (aP h2))×Fin (aF D (aP h2))=>q.1<q.2)) \ Dp→
    c q=λ_=> ⟨0,XD nU _⟩}
structure Dt (p:ℕ) {m:ℕ} (nU:0<p) (D:a9 m) (h2:2<D.1.val)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)) (co:ℕ→ℕ)
    (C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):Prop where
  zero:∀ i j k,kM D C i j k≠0→(i<j∧j<aD (aW D) 1∧aD (aW D) 1≤k∧k<aD (aW D) 3)∨(aD (aW D) 1≤ i∧i<aD (aW D) 2∧j<aD (aW D) 1∧aD (aW D) 2≤k∧k<aD (aW D) 3)
  bd:∀ i j k,kM D C i j k<p^qL D k
  acB:∃ x∈xO p D h2 (iw D B (aP h2)) (iw D B (aY h2)) (iw D B (bY h2)) (gO D h2 (dO D) co) (Cd D h2 (dO D) co),jG D h2 C=mO D h2 co x
  JL:qI nU D h2 C∈lM p nU D h2 (gO D h2 (dO D) co)
lemma aE.O1 {G:Type} [Group G] [Finite G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ} (hp:p.Prime) (hS:aE p u d X r) {m:ℕ} (bZ:d.n≤ m) (bU:2≤d.s) (hsum:∑ t,d.a t=m) {D:a9 m} {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} (e:hS.k6 hp m bZ bU hsum=⟨D,(B,C)⟩) (h2:2<D.1.val) (h3:D.1.val=3) (co:ℕ→ℕ) (Er :∀ j< r 1,b9 d r j= co j):Dt p hp.pos D h2 B co C:=by
 obtain ⟨cf1,cf2,cf3,cf4,cf5,cf6, -,cf8⟩:=hS.kR hp bZ bU hsum e;have hn:d.n=aD r D.1.val:=(by rw[← cf1]; exact hS.g6.symm);have wZ:∀ w≤D.1.val,aD r w=aD (aW D) w:=kZ (λw hw=>cf3 w (by rw[cf1]; exact hw));have hn3:d.n=aD r 3:=(by rw[hn,h3]);have f1:=wZ 1 (by omega);have f2:=wZ 2 (by omega);have f3:=wZ 3 (by omega);have e0:aD r 0=0:=rfl;have e0':aD (aW D) 0=0:=rfl;have e01:aD r 1=aD r 0+r 0:=dM r 0;have e12:aD r 2=aD r 1+r 1:=dM r 1;have j_:r 0=aW D 0:= cf3 0 (by rw[cf1]; omega);have jB:r 1=aW D 1:= cf3 1 (by rw[cf1]; omega);obtain ⟨g',S,hpw,GR,hl2,dD⟩:=hS.Q6 hp hn h2 (aF D) (λi=>cf3 i.val (by rw[cf1]; exact i.isLt)) (bT D) (λk=>by show qL D (aD (aW D) k.1.val+k.2.val)=_;funext j);have aa8:∀ (i:Fin D.1.val) (j v:Fin (aF D i)),(S.c_ ⟨i,j⟩ ⟨i,v⟩).val=iw D B i j v:=(by intro i j v;rw[hpw, ← cf6];unfold iw;rw[wZ _ i.isLt.le]);refine ⟨λi j k h=>?_,λi j k=>?_,⟨(S.i6 h2,S.lJ h2),⟨⟨G,inferInstance,inferInstance,g',S,aa8 (aP h2),aa8 (aY h2),aa8 (bY h2),?_,?_,?_,rfl⟩,λj k v=>Fin.isLt _,λj k v=>Fin.isLt _⟩,?_⟩,?_⟩
 ·
   rw[cf5]at h
   have hz:=hS.vh hn3 h
   rw[f1,f2,f3]at hz
   rcases hz with ⟨a1,a2,a3,a4⟩ | ⟨b1,b2,b3, -,b5,b6⟩
   · exact Y7 ⟨a1,a2,a3,a4⟩
   · exact Y7 ⟨a1,a2,a3,a4⟩
 ·
   rw[cf5, ← cf4]
   exact Qv hp.pos hS.bounded i j k
 ·
   have hb:=hS.Jg hn (by omega)
   rw[h3]at hb
   exact XQ hb
 ·
   rw[← cf2]
   exact dD
 ·
   intro q hq
   obtain ⟨j,sK,zG⟩:=(ZI.mp hq).2
   have jZ:j.val< r 1:=by have:j.val<aW D 1:=j.isLt;omega
   rw[← cf8 _ jZ]at sK
   rw[← Er _ jZ]at zG
   have f5:q.1<q.2:=by show q.1.val<q.2.val;rw[sK,zG];exact hS.q5 bU jZ
   funext v
   have hv:v.val< r 1:=by have:v.val<aW D 1:=v.isLt;omega
   rw[GR q.1 q.2 v f5,e0,XL,XL,sK,zG,hS.G7 hp bU jZ]
   unfold Cd
   rw[sK,zG, ← cf8 _ hv, ← Er _ hv]
   by_cases hvj:v.val=j.val
   · rw[if_pos (by omega),if_pos ⟨by rw[hvj],by rw[hvj]⟩]
   · rw[if_neg (by omega),if_neg];rintro ⟨p8,jK⟩;exact hvj (hS.yF bU hv jZ p8.symm jK.symm)
 ·
   refine V7 (funext λj=>funext λk=>funext λv=>?_) (funext λj=>funext λk=>funext λv=>?_)
   · show kM D C (aD (aW D) 0+j.val) (aD (aW D) 0+k.val)
         (aD (aW D) 1+v.val)=if j<k then S.i6 h2 j k v else 0
     rw[cf5,e0', ← f1];split_ifs with u6;(· rw[GR j k v u6,e0]);· by_contra d6;have hj0:j.val<aW D 0:=j.isLt;rcases hS.vh hn3 d6 with (⟨a1, -⟩ | ⟨b1, -⟩);(· exact u6 (by show j.val<k.val; omega));· exact u6 (by show j.val<k.val; omega)
   · show kM D C (aD (aW D) 1+j.val) (aD (aW D) 0+k.val)
         (aD (aW D) 2+v.val)=if k.val≤ co j.val then S.lJ h2 j k v else 0
     have sK:j.val< r 1:=(by have:j.val<aW D 1:=j.isLt;omega);rw[cf5,e0', ← f1, ← f2, ← Er j.val sK];split_ifs with hk;(· rw[hl2 j k v hk,e0]);· by_contra d6;have Bv:k.val<aW D 0:=k.isLt;rcases hS.vh hn3 d6 with (⟨a1,a2, -, -⟩ | ⟨-, -, -,b4, -, -⟩);(· omega);· rw[Yb]at b4;exact hk (by omega)
 ·
   simp only[lM,Set.mem_ofPred_eq]
   intro q hq
   funext v
   apply YL
   have hz:je d q.1.val q.2.val (aD r 2+v.val)=0:=by by_cases f5:q.1<q.2;(· rw[Yb]at b4;obtain ⟨j,sK,zG⟩:=(ZI.mp hqD).2;have jZ:j.val< r 1:=(by have:j.val<aW D 1:=j.isLt;omega);rw[sK,zG, ← cf8 _ jZ, ← Er _ jZ,hS.G7 hp bU jZ,if_neg (by omega)]);· by_contra d6;have hq0:q.1.val<aW D 0:=q.1.isLt;rcases hS.vh hn3 d6 with (⟨a1, -⟩ | ⟨b1, -⟩);(· exact f5 a1);· exact f5 a1
   show kM D C (aD (aW D) 0+q.1.val) (aD (aW D) 0+q.2.val) (aD (aW D) 2+v.val) % p^bT D ⟨bY h2,v⟩=0
   rw[cf5,e0',XL,XL, ← f2,hz,Nat.zero_mod]
lemma Ho {p m:ℕ} (nU:0<p) {D:a9 m} (h2:2<D.1.val) {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} {co:ℕ→ℕ} {C C':Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} (hC:Dt p nU D h2 B co C) (Qc:Dt p nU D h2 B co C') (h1:jG D h2 C=jG D h2 C') (h3:qI nU D h2 C=qI nU D h2 C'):C=C':=by
 have e0:aD (aW D) 0=0:=rfl;have e01:aD (aW D) 1=aD (aW D) 0+aW D 0:=dM _ 0;have e12:aD (aW D) 2=aD (aW D) 1+aW D 1:=dM _ 1;have e23:aD (aW D) 3=aD (aW D) 2+aW D 2:=dM _ 2;have K1:∀ j0 k0 v (hj:j0<aW D 0) (hk:k0<aW D 0) (hv:v<aW D 1),kM D C (aD (aW D) 0+j0) (aD (aW D) 0+k0) (aD (aW D) 1+v)=kM D C' (aD (aW D) 0+j0) (aD (aW D) 0+k0) (aD (aW D) 1+v):=(λj0 k0 v hj hk hv=>congrFun (congrFun (congrFun (congrArg W9 h1) (⟨j0,hj⟩:Fin (aF D (aP h2)))) (⟨k0,hk⟩:Fin (aF D (aP h2)))) (⟨v,hv⟩:Fin (aF D (aY h2))));have K2:∀ j0 k0 v (hj:j0<aW D 1) (hk:k0<aW D 0) (hv:v<aW D 2),kM D C (aD (aW D) 1+j0) (aD (aW D) 0+k0) (aD (aW D) 2+v)=kM D C' (aD (aW D) 1+j0) (aD (aW D) 0+k0) (aD (aW D) 2+v):=(λj0 k0 v hj hk hv=>congrFun (congrFun (congrFun (congrArg PO h1) (⟨j0,hj⟩:Fin (aF D (aY h2)))) (⟨k0,hk⟩:Fin (aF D (aP h2)))) (⟨v,hv⟩:Fin (aF D (bY h2))));have K3:∀ j0 k0 v (hj:j0<aW D 0) (hk:k0<aW D 0) (hv:v<aW D 2),kM D C (aD (aW D) 0+j0) (aD (aW D) 0+k0) (aD (aW D) 2+v) % p^qL D (aD (aW D) 2+v)=kM D C' (aD (aW D) 0+j0) (aD (aW D) 0+k0) (aD (aW D) 2+v) % p^qL D (aD (aW D) 2+v):=λj0 k0 v hj hk hv=>congrArg Ty (congrFun (congrFun h3 ((⟨j0,hj⟩:Fin (aF D (aP h2))),(⟨k0,hk⟩:Fin (aF D (aP h2))))) (⟨v,hv⟩:Fin (aF D (bY h2))))
 have key:∀ i j k,kM D C i j k=kM D C' i j k:=by
  intro i j k;by_cases h0:kM D C i j k=0∧kM D C' i j k=0;· rw[h0.1,h0.2]
  have hz:(i<j∧j<aD (aW D) 1∧aD (aW D) 1≤k∧k<aD (aW D) 3)∨
      (aD (aW D) 1≤ i∧i<aD (aW D) 2∧j<aD (aW D) 1∧
        aD (aW D) 2≤k∧k<aD (aW D) 3):=by
   rcases not_and_or.mp h0 with h | h
   · exact hC.zero i j k h
   · exact Qc.zero i j k h
  rcases hz with (⟨a1,a2,a3,a4⟩ | ⟨b1,b2,b3,b4,b5⟩);(· exact Qc.zero i j k h;(· have:=K1 i j (k - aD (aW D) 1) (by omega) (by omega) (by omega);rwa[e0,XL,XL,Wt a3]at this);· have:=K1 i j (k - aD (aW D) 1) (by omega) (by omega) (by omega);rw[e0,XL,XL,Wt (show aD (aW D) 2≤k by omega)]at this;rwa[Xw (hC.bd i j k),Xw (Qc.bd i j k)]at this);· exact Qc.zero i j k h;rwa[e0,XL,Wt b1,Wt b4]at this
 funext i j k;apply YL;rw[← Nr D C i j k, ← Nr D C' i j k];exact key _ _ _
lemma y6 {p m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0})
    (D:a9 m) (h2:2<D.1.val) (h3:D.1.val=3)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):
    (jf hp T D B).ncard≤
      (∑ β ∈(ZM (min (∑ v,bT D ⟨aY h2,v⟩)
          (∑ v,bT D ⟨bY h2,v⟩)+1)).filter
          (λβ=> (∑ v,bT D ⟨bY h2,v⟩)≤D.2.1.val*β),
        p^(D.2.1.val*(β *(aF D (aY h2)+(∑ v,bT D ⟨bY h2,v⟩)+1 - β)))*p^(((aF D (aP h2)).choose 2 - aF D (aY h2))*(∑ v,bT D ⟨aY h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β))*
        p ^(((aF D (aP h2)).choose 2 - aF D (aY h2))*
          ∑ v,bT D ⟨bY h2,v⟩):=by
  rcases (jf hp T D B).eq_empty_or_nonempty with hE | ⟨C0,hC0⟩
  · rw[hE,Y3];exact Zv _
  obtain ⟨G0, -,u0,d0,X0,r0,mL,abn,k_,Qn,e0⟩:=hC0
  obtain ⟨c1,c2,c3, -, -, -,c7,c8⟩:=mL.kR hp abn k_ Qn e0
  have hn0:d0.n=aD r0 D.1.val:=by rw[← c1]; exact mL.g6.symm
  have Gb:r0 0=aW D 0:= c3 0 (by rw[c1]; omega)
  have abk:r0 1=aW D 1:= c3 1 (by rw[c1]; omega)
  have aa2:=(mL.JR hn0 (by omega) mL.v7).1
  have u9:∀ C∈jf hp T D B,Dt p hp.pos D h2 B (b9 d0 r0) C:=by rintro C ⟨G, -,u,d,X,r,hS,bZ,bU,hsum,e⟩;obtain ⟨g1,g2,g3, -, -, -,g7, -⟩:=hS.kR hp bZ bU hsum e;refine hS.O1 hp bZ bU hsum e h2 h3 _ (z8 hS mL bU (g2.trans c2.symm) ?_ ?_);(· rw[if_pos (by omega),if_pos ⟨by rw[hvj],by rw[hvj]⟩]);· intro k hk;rw[g7 k hk,c7 k (by rw[c2, ← g2]; exact hk)]
  have jZ:∀ j:Fin (aF D (aY h2)),j.val< r0 1:=λj=>by have:j.val<aW D 1:=j.isLt;omega
  have E0:∀ q∈gO D h2 (dO D) (b9 d0 r0),q.1<q.2∧(q.1:ℕ)<D.2.1.val:=by intro q hq;obtain ⟨j,sK,zG⟩:=(ZI.mp hq).2;rw[← c8 _ (jZ j)]at sK;refine ⟨?_,?_⟩;(· show q.1.val<q.2.val;rw[sK,zG];exact mL.q5 k_ (jZ j));· rw[sK, ← c2];have:=mL.DO k_ j.val (jZ j);omega
  have tM:∀ j:Fin (aF D (aY h2)),dO D j.val<aF D (aP h2):=by intro j;show dO D j.val<aW D 0;rw[← c8 _ (jZ j), ← Gb];have:=mL.DO k_ j.val (jZ j);omega
  have uL:∀ j:Fin (aF D (aY h2)),b9 d0 r0 j.val<aF D (aP h2):=by intro j;show b9 d0 r0 j.val<aW D 0;rw[← Gb];have:=mL.jD k_ j.val (jZ j);omega
  obtain ⟨F,hF⟩:∃ F:Fin (aF D (aY h2))→Fin (aF D (aP h2))×Fin (aF D (aP h2)),∀ j,(F j).1.val=dO D j.val∧(F j).2.val=b9 d0 r0 j.val:=⟨λj=> (⟨_,tM j⟩,⟨_,uL j⟩),λj=> ⟨rfl,rfl⟩⟩
  have aab:Z8 F:=by intro j j' Ez;have e1:dO D j.val=dO D j'.val:=(by rw[← (hF j).1, ← (hF j').1,Ez]);have e2:b9 d0 r0 j.val=b9 d0 r0 j'.val:=(by rw[← (hF j).2, ← (hF j').2,Ez]);rw[← c8 _ (jZ j), ← c8 _ (jZ j')]at e1;exact YL (mL.yF k_ (jZ j) (jZ j') e1 e2)
  have qK:gO D h2 (dO D) (b9 d0 r0)=ZU.image F:=by ext q;simp only[gO,ZI,Zb,true_and,Xp];constructor;(· rintro ⟨j,h1,jK⟩;exact ⟨j,V7 (YL ((hF j).1.trans h1.symm)) (YL ((hF j).2.trans jK.symm))⟩);· rintro ⟨j,h1,jK⟩;exact ⟨j,(hF j).1,(hF j).2⟩
  have zY:(gO D h2 (dO D) (b9 d0 r0)).card=aF D (aY h2):=by rw[qK,XG _ aab,Y4,Zz]
  have abG:=vT (p:=p) (c:=D.1.val) (r :=aF D) (a:=bT D) hp h2 (iw D B (aP h2)) (iw D B (aY h2)) (iw D B (bY h2)) (s:=D.2.1.val) (by show D.2.1.val≤aW D 0; rw[← c2, ← Gb]; exact aa2) (gO D h2 (dO D) (b9 d0 r0)) E0 (Cd D h2 (dO D) (b9 d0 r0)) (xO p D h2 (iw D B (aP h2)) (iw D B (aY h2)) (iw D B (bY h2)) (gO D h2 (dO D) (b9 d0 r0)) (Cd D h2 (dO D) (b9 d0 r0))) (λx hx =>hx.1)
  rw[zY]at abG
  have H7:=rH (Γ:=DE p D h2) (m6 (p:=p) (λv:Fin (aF D (bY h2))=>bT D ⟨bY h2,v⟩)) (gO D h2 (dO D) (b9 d0 r0)) (λq hq=> (E0 q hq).1) (λ_ _=> ⟨0,XD hp.pos _⟩)
  rw[zY]at H7
  have hΛfin:(xO p D h2 (iw D B (aP h2)) (iw D B (aY h2)) (iw D B (bY h2)) (gO D h2 (dO D) (b9 d0 r0)) (Cd D h2 (dO D) (b9 d0 r0))).Finite:=by
   refine (OY (λy:(Fin (aF D (aP h2))→Fin (aF D (aP h2))→
       (v:Fin (aF D (aY h2)))→Fin (p^bT D ⟨aY h2,v⟩))×
       (Fin (aF D (aY h2))→Fin (aF D (aP h2))→
         (v:Fin (aF D (bY h2)))→Fin (p^bT D ⟨bY h2,v⟩))=>
       ((λj k v=> (y.1 j k v).val,λj k v=> (y.2 j k v).val):ko D h2))).subset ?_
   rintro x ⟨-,Lg,hx2⟩;exact ⟨(λj k v=> ⟨x.1 j k v,Lg j k v⟩,λj k v=> ⟨x.2 j k v,hx2 j k v⟩),rfl⟩
  have fo:WP (λC=> (jG D h2 C,qI hp.pos D h2 C)) (jf hp T D B):=by intro C hC C' Qc he;exact Ho hp.pos h2 (u9 C hC) (u9 C' Qc) (congrArg W9 he) (congrArg PO he)
  have n9:∀ C∈jf hp T D B,(λC=> (jG D h2 C,qI hp.pos D h2 C)) C∈
      (mO D h2 (b9 d0 r0) '' xO p D h2 (iw D B (aP h2)) (iw D B (aY h2))
        (iw D B (bY h2)) (gO D h2 (dO D) (b9 d0 r0))
        (Cd D h2 (dO D) (b9 d0 r0)))×ˢ
        lM p hp.pos D h2 (gO D h2 (dO D) (b9 d0 r0)):=by
    intro C hC
    obtain ⟨x,hx,B9⟩:=(u9 C hC).acB
    show (jG D h2 C,qI hp.pos D h2 C)∈_
    exact Sj ⟨x,hx,B9.symm⟩ (u9 C hC).JL
  calc (jf hp T D B).ncard
      ≤((mO D h2 (b9 d0 r0) '' xO p D h2 (iw D B (aP h2)) (iw D B (aY h2)) (iw D B (bY h2)) (gO D h2 (dO D) (b9 d0 r0)) (Cd D h2 (dO D) (b9 d0 r0)))×ˢ lM p hp.pos D h2 (gO D h2 (dO D) (b9 d0 r0))).ncard:=YM _ n9 fo ((hΛfin.image (mO D h2 (b9 d0 r0))).prod (Zl _))
    _=(mO D h2 (b9 d0 r0) '' xO p D h2 (iw D B (aP h2)) (iw D B (aY h2)) (iw D B (bY h2)) (gO D h2 (dO D) (b9 d0 r0)) (Cd D h2 (dO D) (b9 d0 r0))).ncard*(lM p hp.pos D h2 (gO D h2 (dO D) (b9 d0 r0))).ncard:=RM
    _≤(xO p D h2 (iw D B (aP h2)) (iw D B (aY h2)) (iw D B (bY h2)) (gO D h2 (dO D) (b9 d0 r0)) (Cd D h2 (dO D) (b9 d0 r0))).ncard*(lM p hp.pos D h2 (gO D h2 (dO D) (b9 d0 r0))).ncard:=Za _ (Tm hΛfin)
    _≤_:=Zr abG H7
end LfCBCount
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section LfsTransport
variable {G:Type u} [Group G] {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
end LfsTransport
section LfsIdent
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G} {S:aZ p a g} {h2:2<c} {b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ} {b1:Fin (r (aY h2))→Fin (r (aY h2))→ℕ} {b2:Fin (r (bY h2))→Fin (r (bY h2))→ℕ}
end LfsIdent
section LfsLeadCount
variable {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ}
end LfsLeadCount
section LfsGroup
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
end LfsGroup
section LfsCount
end LfsCount
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
section CNT3MainDefs
def JI {m:ℕ} (r1 r2 s m2 m3:ℕ) (D:a9 m):Prop:=∃ h2:2<D.1.val,D.1.val=3∧D.2.1.val=s∧aF D (aP h2)=r1∧aF D (aY h2)=r2∧(∑ v,bT D ⟨aY h2,v⟩)=m2 - m3∧(∑ v,bT D ⟨bY h2,v⟩)=m3
def m5 (s m2 m3:ℕ):Finset ℕ:=(ZM (min (m2 - m3) m3+1)).filter (λβ=>m3≤ s*β)
def pU (r1 r2 s m2 m3 b2:ℕ):ℕ:=2^(s*(b2*(r2+m3+1 - b2)))*2^((r1.choose 2 - r2)*(m2 - m3) - (r1 - s).choose 2*b2)*2^((r1.choose 2 - r2)*m3)
def abR:Prop:=∀ m r1 r2 s lam m2 m3 r3:ℕ,∀ G∈fF m r1 r2 s lam m2 m3 r3,∃ D:cQ 2 m,d5 Ze m G D ∧JI r1 r2 s m2 m3 D.1∧kv (bT D.1)≤kC r1 r2 r3 lam m2 m3
def ab7:Prop:=∃ C0:ℝ,∀ m:ℕ,1≤ m→(Zq (a9 m):ℝ)≤(2:ℝ)^(C0*m*((YZ 2 m:ℝ)+1))
end CNT3MainDefs
section CNT3MainArith
lemma Fh {s m2 m3 β:ℕ}:β∈m5 s m2 m3↔β≤ min (m2 - m3) m3∧m3≤ s*β:=by unfold m5;rw[ZI,Zt,Nat.lt_add_one_iff]
lemma IT (s m2 m3:ℕ):(m5 s m2 m3).card≤ min (m2 - m3) m3+1:=(Rd _ _).trans (Xf _).le
lemma qw (n:ℕ):(n+1).choose 2=n+n.choose 2:=by have h:=Uq n 1;rw[U6]at h;exact h
lemma yP (a b:ℕ):a.choose 2+b.choose 2≤(a+b).choose 2:=by
 induction b with
 | zero=>rw[T8,Nat.choose_eq_zero_of_lt (by norm_num:0<2),T8]
 | succ b ih=>rw[← Nat.add_assoc,qw (a+b),qw b];omega
lemma oG (e:ℕ):((2^e:ℕ):ℝ)=(2:ℝ)^(e:ℝ):=by rw[Wl];norm_cast
lemma KG {r1 r2 s m2 m3 β:ℕ} (kB:s≤ r1) (rE:r2≤ s.choose 2) (Np:m3≤ m2) (uL:β≤ m2 - m3) (hb3:β≤ m3):(pU r1 r2 s m2 m3 β:ℝ)=(2:ℝ)^(ow r1 r2 s m2 m3 β):=by
 have hK:(r1 - s).choose 2+s.choose 2≤ r1.choose 2:=(by have:=yP (r1 - s) s;rwa[Vf kB]at this);have hC:r2≤ r1.choose 2:=(by omega);have hKb:(r1 - s).choose 2*β≤(r1.choose 2 - r2)*(m2 - m3):=Zr (by omega) uL;have tM:β≤ r2+m3+1:=by omega
 have e :pU r1 r2 s m2 m3 β=2^(s*(β *(r2+m3+1 - β))+
     ((r1.choose 2 - r2)*(m2 - m3) - (r1 - s).choose 2*β)+
       (r1.choose 2 - r2)*m3):=by
  unfold pU
  rw[Xh,Xh]
 rw[e,oG];congr 1;unfold ow;push_cast[UN hKb,UN hC,UN Np,UN tM];ring
lemma F8 {I:Finset ℕ} {n:ℕ} (hI:I.card≤n+1) (g e:ℕ→ℝ) (b:ℕ) (hg:∀ β∈I,g β≤(2:ℝ)^(e β)) (hb:∀ β∈I,e β≤e b):∑ β∈I,g β≤((n:ℝ)+1)*(2:ℝ)^(e b):=by
 calc ∑ β∈I,g β≤∑ _β∈I,(2:ℝ)^(e b):=Z9 λβ h=>
       (hg β h).trans (Wm (by norm_num) (hb β h))
   _=(I.card:ℝ)*(2:ℝ)^(e b):=by rw[Y5,nsmul_eq_mul]
   _≤((n:ℝ)+1)*(2:ℝ)^(e b):=by gcongr;exact_mod_cast hI
lemma QW {N m n PW:ℕ} {C0 E:ℝ} (hD:∀ m:ℕ,1≤ m→(Zq (a9 m):ℝ)≤(2:ℝ)^(C0*m*((YZ 2 m:ℝ)+1))) (hm:1≤ m) (hn:n≤ m) (hN:1≤N) (h:(N:ℝ)≤(Zq (a9 m):ℝ)*2^PW*(((n:ℝ)+1)*(2:ℝ)^E)):OM 2 (N:ℝ)≤(C0+1)*(m:ℝ)*((YZ 2 m:ℝ)+1)+(PW:ℝ)+E:=by
 have h1:=hD m hm;have h2n:n+1≤2^(YZ 2 m+1):=(by have h':m<2^(YZ 2 m+1):=V6 (by norm_num) m;omega);have hL:(n:ℝ)+1≤(2:ℝ)^((YZ 2 m:ℝ)+1):=(by have h':((n+1:ℕ):ℝ)≤((2^(YZ 2 m+1):ℕ):ℝ):=(by exact_mod_cast h2n);rw[oG]at h';push_cast at h';exact h');have aen:(2:ℝ)^PW=(2:ℝ)^(PW:ℝ):=(Wl 2 PW).symm;have adg:(0:ℝ)<N:=(by exact_mod_cast hN);have hm':(1:ℝ)≤ m:=(by exact_mod_cast hm);have zL:(0:ℝ)≤(YZ 2 m:ℝ):= Om _;rw[Real.logb_le_iff_le_rpow (by norm_num) adg]
 calc (N :ℝ)≤(Zq (a9 m):ℝ)*2^PW*(((n:ℝ)+1)*(2:ℝ)^E):=h
   _≤(2:ℝ)^(C0*m*((YZ 2 m:ℝ)+1))*(2:ℝ)^(PW:ℝ)*((2:ℝ)^((YZ 2 m:ℝ)+1)*(2:ℝ)^E):=by rw[aen];gcongr
   _ = (2 :ℝ)^(C0*m*((YZ 2 m:ℝ)+1)+(PW:ℝ)+(((YZ 2 m:ℝ)+1)+E)):=by
       rw [← Vw (by norm_num), ← Vw (by norm_num),
         ← Vw (by norm_num)]
   _≤(2:ℝ)^((C0+1)*(m:ℝ)*((YZ 2 m:ℝ)+1)+(PW:ℝ)+E):=by apply Wm (by norm_num);nlinarith[mul_nonneg (sub_nonneg.mpr hm') zL]
lemma abW:ab7:=by
 refine ⟨7,λm hm=>?_⟩;have h1:=BX m hm;have f5:m<2^(YZ 2 m+1):=V6 (by norm_num) m;have h2:(m+1)^(5*m+2)≤2^((YZ 2 m+1)*(5*m+2)):=(by rw[X5];exact XR (by omega) _);have h3:(YZ 2 m+1)*(5*m+2)≤7*m*(YZ 2 m+1):=(by rw[Nat.mul_comm (YZ 2 m+1)];exact Za _ (by omega));have h4:Zq (a9 m)≤2^(7*m*(YZ 2 m+1)):=h1.trans (h2.trans (Zk (by norm_num) h3))
 calc (Zq (a9 m):ℝ)≤((2^(7*m*(YZ 2 m+1)):ℕ):ℝ):=by
       exact_mod_cast h4
   _=(2:ℝ)^((7:ℝ)*m*((YZ 2 m:ℝ)+1)):=by rw[oG];congr 1;norm_num
end CNT3MainArith
section CNT3MainCount
variable {m r1 r2 s lam m2 m3 r3:ℕ}
lemma KD (D:a9 m) (hL:JI r1 r2 s m2 m3 D)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)):
    (jf Ze (fF m r1 r2 s lam m2 m3 r3) D B).ncard≤
      ∑ β∈m5 s m2 m3,pU r1 r2 s m2 m3 β:=by
 obtain ⟨h2,h3,hs,jB,rE,bU,hs3⟩:=hL
 have h:=y6 Ze (fF m r1 r2 s lam m2 m3 r3) D h2 h3 B
 rw[bU,hs3,jB,rE]at h
 refine h.trans (WT ?_)
 rw[hs,Wi]
 rfl
lemma Qw (hPW:abR) (d6:(fF m r1 r2 s lam m2 m3 r3).Nonempty):
    1 ≤ m∧s≤ r1∧r2≤ s.choose 2∧m3≤ m2∧r2≤ m2 - m3∧
      (m5 s m2 m3).Nonempty∧1≤(f7 m r1 r2 s lam m2 m3 r3).ncard:=by
 obtain ⟨G,hG⟩:=d6
 have hm:=CZ hG
 obtain ⟨c1,c2, -,c4, -, -⟩:=wT hG
 have:Fact (Vd 2):=⟨Ze⟩
 obtain ⟨-, -, -, -, -, -, -,w9,EU, -⟩:=(jc G).mp hG
 have Np:m3≤ m2:=by have cO:ZB (lcs G 2)≤ZB (lcs G 1):=YG (bC (by norm_num));rw[w9,EU]at cO;exact lD (p:=2) (Tw 2) cO
 obtain ⟨Df,w_,hL, -⟩:=hPW m r1 r2 s lam m2 m3 r3 G hG
 have acX:r2≤ m2 - m3:=by obtain ⟨h2, -, -, -,rE,bU, -⟩:=hL;have hsum:∑ _v:Fin (aF Df.1 (aY h2)),1≤∑ v,bT Df.1 ⟨aY h2,v⟩:=Z9 (λv _=>Ci Df.1 _);have dS:∑ _v:Fin (aF Df.1 (aY h2)),(1:ℕ)=aF Df.1 (aY h2):=(by rw[Y5,Y4,Zz,smul_eq_mul,UH]);omega
 have hC:Df.2.2∈jf Ze (fF m r1 r2 s lam m2 m3 r3) Df.1 Df.2.1:=⟨G,hG,w_⟩
 have hA:=KD (lam:=lam) (r3:=r3) Df.1 hL Df.2.1
 have rJ:0< (jf Ze (fF m r1 r2 s lam m2 m3 r3) Df.1 Df.2.1).ncard:=(Set.ncard_pos (Zl _)).mpr ⟨Df.2.2,hC⟩
 have abe:(m5 s m2 m3).Nonempty:=by rcases Finset.eq_empty_or_nonempty (m5 s m2 m3) with (h | h);(· rw[h,P7]at hA;omega);· exact h
 have C7:1≤(f7 m r1 r2 s lam m2 m3 r3).ncard:=(Set.ncard_pos s7).mpr ⟨_,G,hG,rfl⟩
 exact ⟨by omega,c2,c4,Np,acX,abe,C7⟩
end CNT3MainCount
section CNT3MainThm
end CNT3MainThm
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section C3PWArith
lemma D6 {c:ℕ} {r :Fin c→ℕ} (a:aR c r→ℕ) (hc:c=3)
    (R0 R1 R2 S0 S1 S2:ℕ)
    (hr :∀ i:Fin c,r i=if i.val=0 then R0 else if i.val=1 then R1 else R2)
    (hs:∀ i:Fin c,sL a i=if i.val=0 then S0 else if i.val=1 then S1 else S2):
    kv a=(R0*(S1+S2)+(R0 - 1)*(S0 - R0))+(R1*S2+(R1 - 1)*(S1 - R1))+
      (R2 - 1)*(S2 - R2):=by
  subst hc
  have j_:r 0=R0:=by simp +decide [hr]
  have jB:r 1=R1:=by simp +decide [hr]
  have rE:r 2=R2:=by simp +decide [hr]
  have k_:sL a 0=S0:=by simp +decide [hs]
  have Qj:sL a 1=S1:=by simp +decide [hs]
  have bU:sL a 2=S2:=by simp +decide [hs]
  have hm0:nT a 0=S1+S2:=by unfold nT;rw[Xd,Vh];simp +decide [Qj,bU]
  have hm1:nT a 1=S2:=by unfold nT;rw[Xd,Vh];simp +decide [bU]
  have w9:nT a 2=0:=by unfold nT;rw[Xd,Vh];simp +decide
  unfold kv
  simp only[Vh,hm0,hm1,w9,k_,Qj,bU,j_,jB,rE]
  ring
end C3PWArith
section C3Layer
lemma nQ {H:Type u} [Group H] (i:ℕ):ZB (eW H i)*ZB (lcs H (i+1))=ZB (lcs H i):=by have h1:=Z4 ((lcs H (i+1)).subgroupOf (lcs H i));have h2:=YJ (XM (bC (XV i):lcs H (i+1)≤lcs H i)).toEquiv;rw[h2]at h1;rw[mul_comm];exact h1
lemma n8 {p m:ℕ} (hp:p.Prime) {H:Type u} [Group H] [Finite H] {D:a9 m} {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} (hc:d5 hp m H (⟨D,(B,C)⟩:cQ p m)) (i:Fin D.1.val) (hlast:i.val+1<D.1.val∨lcs H (i.val+1)=⊥):ZB (eW H i.val)=p^sL (bT D) i:=by obtain ⟨u,d,X,r,hS,bZ,bU,hsum,e⟩:=hc;obtain ⟨c1, -,c3,c4, -⟩:=hS.kR hp bZ bU hsum e;have hn:d.n=aD r hS.nL:=hS.g6.symm;have hi:i.val<hS.nL:=(by rw[c1]; exact i.isLt);have hl:i.val+1<hS.nL∨lcs H (i.val+1)=⊥:=(by rw[c1]; exact hlast);have h:=(hS.toaZ hp hn).BV hp.pos ⟨i.val,hi⟩ hl;refine h.trans ?_;congr 1;show ∑ v:Fin (r i.val),d.a (hS.aV hn ⟨⟨i.val,hi⟩,v⟩)=∑ v:Fin (aW D i.val),qL D (aD (aW D) i.val+v.val);have e1:∑ v:Fin (r i.val),d.a (hS.aV hn ⟨⟨i.val,hi⟩,v⟩)=∑ v:Fin (r i.val),lR d (aD r i.val+v.val):=Zw rfl (λv _=> (hS.r8 hn ⟨⟨i.val,hi⟩,v⟩).symm);rw[e1,XF (λv=>lR d (aD r i.val+v)) (r i.val),XF (λv=>qL D (aD (aW D) i.val+v)) (aW D i.val),c3 i.val hi,kZ (c:=i.val) (λw hw=>c3 w (by omega)) i.val YD,c4]
end C3Layer
section C3Ranks
variable {G:Type u} [Group G] [Finite G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
lemma aE.abg (hp:p.Prime) (hS:aE p u d X r) (bU:2≤d.s) (h3:lcs G 2≠⊥) (h4:lcs G 3=⊥):hS.nL=3:=by
 have h1:=hS.tL bU;rcases XU hS.nL 4 with (f5 | Eo);· rcases (show hS.nL=2∨hS.nL=3 by omega) with (h | h);(· exfalso;have hb:=hS.Jg hS.g6.symm (by omega);rw[h]at hb;exact h3 hb);· exfalso
 · rcases (show hS.nL=2∨hS.nL=3 by omega) with (h | h);have rJ:=hS.Nm hp 3 (by omega);have dS:=hS.k7 3;rw[h4,Wf]at dS;have hK:1≤ZB (dC p G 3):=Xi
   have hP:p≤p^r 3:=by
    calc p=p^1:=(pow_one p).symm
      _≤p^r 3:=Zk hp.pos rJ
   have hm:=Zr hP hK;rw[UH,dS]at hm;have:=hp.two_le;omega
lemma aE.aaS (hp:p.Prime) (hS:aE p u d X r):r 0=ZV G:=by have:Fact p.Prime:=⟨hp⟩;have nD:IsPGroup p G:=YK hS.e7.card;have h1:p^r 0*ZB (cE p G)=ZB (lcs G 0):=hS.k7 0;have h2:=VO (frattini G);rw[k8 nD,ew nD]at h2;have h3:ZB (lcs G 0)=ZB G:=(by rw[lcs_zero,Yn]);have h4:0<ZB (cE p G):=Xi;have h6:p^r 0*ZB (cE p G)=p^ZV G*ZB (cE p G):=(by rw[← h2, ← h3,h1]);exact Zd hp.two_le (Yc h4 h6)
lemma aE.abd [hp:Fact p.Prime] (hS:aE p u d X r):r 1=r2 p G:=by have h1:p^r 1*ZB (pN p G)=ZB (lcs G 1):=hS.k7 1;have h2:ZB (lcs G 1)=ZB (pN p G)*p^r2 p G:=wW;have h4:0<ZB (pN p G):=Xi;have h6:p^r 1*ZB (pN p G)=p^r2 p G*ZB (pN p G):=(by rw[h1,h2,mul_comm]);exact Zd hp.out.two_le (Yc h4 h6)
omit [Finite G] in
lemma rL (h4:lcs G 3=⊥):commutator (lcs G 2)=⊥:=by rw[eq_bot_iff,WE,Z7];intro x _ y _;rw[WB];have h:⁅(x:G),(y:G)⁆∈lcs G 3:=a8 x.2 (y:G);rw[h4,WB]at h;have e:((⁅x,y⁆:lcs G 2):G)=⁅(x:G),(y:G)⁆:=(by simp only[commutatorElement_def,Subgroup.coe_mul,Subgroup.coe_inv]);exact Zu (e.trans h)
lemma aE.aa3 (hp:p.Prime) (hS:aE p u d X r) (h4:lcs G 3=⊥):r 2=ZV (lcs G 2):=by
 have:Fact p.Prime:=⟨hp⟩;have nD:IsPGroup p G:=YK hS.e7.card;have hK:IsPGroup p (lcs G 2):=nD.to_subgroup _;have vF:=rL h4;have MJ:(cE p (lcs G 2)).map (lcs G 2).subtype=dC p G 2:=(by show (ZA (ZF (λg:lcs G 2=>g^p))⊔commutator (lcs G 2)).map (lcs G 2).subtype=lcs G 3⊔ZA (ZF (λg:lcs G 2=> (g:G)^p));rw[vF,sup_bot_eq,h4,bot_sup_eq,XT, ← WJ];refine congrArg ZA (congrArg ZF ?_);funext g;exact map_pow (lcs G 2).subtype g p);have lT:ZB ((cE p (lcs G 2)).map (lcs G 2).subtype)=ZB (cE p (lcs G 2)):=(YJ (Subgroup.equivMapOfInjective _ _ (lcs G 2).subtype_injective).toEquiv).symm;rw[MJ]at lT;have h1:p^r 2*ZB (dC p G 2)=ZB (lcs G 2):=hS.k7 2;have h2:=Z4 (cE p (lcs G 2));have h3:(cE p (lcs G 2)).index =p^ZV (lcs G 2):= oc hK;rw[h3]at h2;have h5:0<ZB (cE p (lcs G 2)):=Xi
 have h6:p^r 2*ZB (cE p (lcs G 2))=
     p^ZV (lcs G 2)*ZB (cE p (lcs G 2)):=
   calc p^r 2*ZB (cE p (lcs G 2))=p^r 2*ZB (dC p G 2):=by rw[lT]
     _=ZB (lcs G 2):=h1
     _=ZB (cE p (lcs G 2))*p^ZV (lcs G 2):=h2.symm
     _=p^ZV (lcs G 2)*ZB (cE p (lcs G 2)):=mul_comm _ _
 exact Zd hp.two_le (Yc h5 h6)
omit [Finite G] in
lemma aE.JT (hS:aE p u d X r):bD G≤d.s:=by unfold bD;apply WK;refine ⟨λi:Fin d.s=>u i.val,?_⟩;have e:ZF (λi:Fin d.s=>u i.val)=u '' ZH d.s:=(by ext y;constructor;(· rintro ⟨i,rfl⟩;exact ⟨i.val,i.isLt,rfl⟩);· rintro ⟨i,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩);rw[e];exact hS.v7
end C3Ranks
section CNT3Codes
variable {m r1 r2 s lam m2 m3 r3:ℕ}
noncomputable def lV (m r1 r2 s lam m2 m3 r3:ℕ):Finset (a9 m):=by
 classical
 exact ZU.filter (λD =>D.2.1.val=s∧∃ G∈fF m r1 r2 s lam m2 m3 r3,∃ x:(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m))×(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)),d5 Ze m G (⟨D,x⟩:cQ 2 m))
lemma tQ {D:a9 m}:
    D ∈ lV m r1 r2 s lam m2 m3 r3↔D.2.1.val=s∧∃ G∈fF m r1 r2 s lam m2 m3 r3,
      ∃ x:(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m))×
        (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)),
        d5 Ze m G (⟨D,x⟩:cQ 2 m):=by
 simp only[lV,ZI,Zb,true_and]
lemma ab5:∀ G∈fF m r1 r2 s lam m2 m3 r3,∃ D:cQ 2 m,d5 Ze m G D ∧D.1∈lV m r1 r2 s lam m2 m3 r3:=by intro G hG;have:Fact (Vd 2):=⟨Ze⟩;have hsG:bD G=s:=((jc G).mp hG).2.2.2.2.2.1;have wL:lcs G 1≠⊥:=(by intro h;apply hG.2.1;rw[eq_bot_iff, ← h];exact bC (by norm_num));obtain ⟨u,d,X,r,bU,oO, -, -, -, -,bZ, -,hS⟩:=qZ Ze hG.1 wL;have hsum:∑ t,d.a t=m:=(by have h1:=hS.e7.card;rw[hG.1]at h1;exact (Zd (Tw 2) h1).symm);have Dv:2≤d.s:=(by rw[oO]; exact bU);have hc:d5 Ze m G (hS.k6 Ze m bZ Dv hsum):=⟨u,d,X,r,hS,bZ,Dv,hsum,rfl⟩;have hDs:(hS.k6 Ze m bZ Dv hsum).1.2.1.val=s:= oO.trans hsG;exact ⟨_,hc,tQ.mpr ⟨hDs,G,hG,(hS.k6 Ze m bZ Dv hsum).2,hc⟩⟩
lemma wX {G:FiniteGrp.{0}} (hG:G∈fF m r1 r2 s lam m2 m3 r3)
    {D:a9 m} {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)}
    (hc:d5 Ze m G (⟨D,(B,C)⟩:cQ 2 m)):
    D.1.val=3∧aW D 0=r1∧aW D 1=r2∧aW D 2=r3∧s≤D.2.1.val∧m3≤ m2∧
      (∀ h:0<D.1.val,sL (bT D) ⟨0,h⟩=r1+lam)∧
      (∀ h:1<D.1.val,sL (bT D) ⟨1,h⟩=m2 - m3)∧
      (∀ h:2<D.1.val,sL (bT D) ⟨2,h⟩=m3):=by
 have:Fact (Vd 2):=⟨Ze⟩
 obtain ⟨dS,h3,h4,jB,rE,hs, -,w9,EU,hr3⟩:=(jc G).mp hG
 have hm:=CZ hG
 have hc':=hc
 obtain ⟨u,d,X,r,hS,bZ,bU,hsum,e⟩:=hc
 obtain ⟨c1,c2,c3, -⟩:=hS.kR Ze bZ bU hsum e
 have hnL:=hS.abg Ze bU h3 h4
 have hD3:D.1.val=3:= c1.symm.trans hnL
 have L1:∀ h:1<D.1.val,sL (bT D) ⟨1,h⟩+m3=m2:=by intro h;have a1:ZB (eW G 1)=2^sL (bT D) ⟨1,h⟩:=n8 Ze hc' ⟨1,h⟩ (Y7 (show 1+1<D.1.val by omega));have a2:ZB (eW G 1)*ZB (lcs G 2)=ZB (lcs G 1):=nQ 1;rw[a1,w9,EU, ← Xh]at a2;exact Zd (Tw 2) a2
 have h1D:1<D.1.val:=by omega
 have ad4:m3≤ m2:=by have:=L1 h1D;omega
 refine ⟨hD3,?_,?_,?_,?_,ad4,?_,?_,?_⟩
 · rw[← c3 0 (by omega),hS.aaS Ze,jB]
 · rw[← c3 0 (by omega),hS.aaS Ze,jB]
 · rw[← c3 0 (by omega),hS.aaS Ze,jB]
 · rw[← c2, ← hs];exact hS.JT
 · intro h;have a1:ZB (eW G 0)=2^sL (bT D) ⟨0,h⟩:=n8 Ze hc' ⟨0,h⟩ (Y7 (show 0+1<D.1.val by omega));have a2:ZB (eW G 0)*ZB (lcs G 1)=ZB (lcs G 0):=nQ 0;rw[a1,w9,lcs_zero,Yn,dS, ← Xh]at a2;have:=Zd (Tw 2) a2;omega
 · intro h;have:=L1 h;omega
 · intro h;have a1:ZB (eW G 2)=2^sL (bT D) ⟨2,h⟩:=n8 Ze hc' ⟨2,h⟩ (XQ h4);have a2:ZB (eW G 2)*ZB (lcs G 3)=ZB (lcs G 2):=nQ 2;rw[a1,h4,Wf,UH,EU]at a2;exact Zd (Tw 2) a2
lemma lZ {D:a9 m} (hD:D∈lV m r1 r2 s lam m2 m3 r3):
    D.1.val=3∧aW D 0=r1∧aW D 1=r2∧aW D 2=r3∧D.2.1.val=s∧m3≤ m2∧
      (∀ h:0<D.1.val,sL (bT D) ⟨0,h⟩=r1+lam)∧
      (∀ h:1<D.1.val,sL (bT D) ⟨1,h⟩=m2 - m3)∧
      (∀ h:2<D.1.val,sL (bT D) ⟨2,h⟩=m3):=by
 obtain ⟨hDs,G,hG,⟨B,C⟩,hc⟩:=tQ.mp hD
 obtain ⟨a1,a2,a3,a4, -,a6⟩:=wX hG hc
 exact ⟨a1,a2,a3,a4,hDs,a6⟩
lemma Bq {D:a9 m} (hD:D∈lV m r1 r2 s lam m2 m3 r3)
    (h2:2<D.1.val):
    aF D (aP h2)=r1∧aF D (aY h2)=r2∧aF D (bY h2)=r3∧
      D.2.1.val=s∧m3≤ m2∧
      ∑ v,bT D ⟨aP h2,v⟩=r1+lam∧∑ v,bT D ⟨aY h2,v⟩=m2 - m3∧
      ∑ v,bT D ⟨bY h2,v⟩=m3:=by
 obtain ⟨-,hR0,hR1,hR2,hs,hm,mL,Nl,Mo⟩:=lZ hD
 exact ⟨hR0,hR1,hR2,hs,hm,mL (by omega),Nl (by omega),Mo h2⟩
lemma JJ {D:a9 m} (hD:D∈lV m r1 r2 s lam m2 m3 r3):kv (bT D)=kC r1 r2 r3 lam m2 m3:=by obtain ⟨h3,hR0,hR1,hR2, -,hm,mL,Nl,Mo⟩:=lZ hD;rw[D6 (bT D) h3 r1 r2 r3 (r1+lam) (m2 - m3) m3 ?_ ?_];(· unfold kC;rw[Vf hm,Yb]);(· rintro ⟨i,hi⟩;have:i<3:=(by omega);interval_cases i;(· show aW D 0=_;simp[hR0]);(· show aW D 1=_;simp[hR1]);· show aW D 2=_;simp[hR2]);· unfold kC;have:i<3:=(by omega);interval_cases i;(· rw[mL hi];simp);(· rw[mL hi];simp);· rw[Mo hi];simp
lemma Ql {D:a9 m} (hD:D∈lV m r1 r2 s lam m2 m3 r3):kv (bT D)≤kC r1 r2 r3 lam m2 m3:=(JJ hD).le
end CNT3Codes
section CNT3Data
end CNT3Data
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
open Module
universe u
section CbtAbstract
variable {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
end CbtAbstract
section CbtRed
end CbtRed
section CbtTup
def DX {r n:ℕ} {M:Type*} [Neg M] [Zero M] (y:Fin r→Fin r→Fin n→M):
    Fin n→Matrix (Fin r) (Fin r) M:=
  λv j k=>if j<k then y j k v else if k<j then -y k j v else 0
def gQ (p:ℕ) {r n:ℕ} (x:Fin r→Fin r→Fin n→ℕ):Fin n→Matrix (Fin r) (Fin r) (ZMod p):=DX (λj k v=> (x j k v:ZMod p))
lemma LI {r n:ℕ} {M:Type*} [Neg M] [Zero M] {y y':Fin r→Fin r→Fin n→M} (h:∀ j k,j<k→∀ v,y j k v=y' j k v):DX y=DX y':=by funext v;ext j k;show (if j<k then y j k v else if k<j then -y k j v else 0)=(if j<k then y' j k v else if k<j then -y' k j v else 0);split_ifs with h1 h2;(· exact h j k h1 v);(· rw[h k j h2 v]);· rw[h k j h2 v]
lemma Eh {F:Type*} [Field F] {r n:ℕ} (y:Fin r→Fin r→Fin n→F) (M:Fin n→Matrix (Fin r) (Fin r) F) (hA:∀ v,Alt2.kA (M v)) (h:∀ j k,j<k→∀ v,M v j k=y j k v):DX y=M:=by funext v;ext j k;show (if j<k then y j k v else if k<j then -y k j v else 0)=M v j k;split_ifs with h1 h2;(· exact (h j k h1 v).symm);(· rw[(hA v).2 k j,h k j h2 v]);· rw[(hA v).2 k j,h k j h2 v];subst u6;exact ((hA v).1 _).symm
lemma LZ (p:ℕ) {m:ℕ} (D:a9 m) (h2:2<D.1.val) (co:ℕ→ℕ) (x:ko D h2):gQ p (mO D h2 co x).1=gQ p x.1:=LI λj k u6 v=>by show (((if j<k then x.1 j k v else 0:ℕ)):ZMod p)=_;rw[if_pos u6]
end CbtTup
section CbtLead
variable {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ}
end CbtLead
section CbtBasis
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G}
lemma aZ.QZ [hp:Fact p.Prime] [Finite G] (S:aZ p a g)
    (h0:0<c) (j_:p^r ⟨0,h0⟩*ZB (cE p G)=ZB G):
    ∃ bV:Basis (Fin (r ⟨0,h0⟩)) (ZMod p) (Additive (VQ p G)),
      ∀ j,bV j=ZC (dH p G (g ⟨⟨0,h0⟩,j⟩)):=by
 have:Finite (VQ p G):=Zy _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yx (ZMod p) (Additive (VQ p G)):=inferInstance
 let w:Fin (r ⟨0,h0⟩)→ Additive (VQ p G):=λj=>ZC (dH p G (g ⟨⟨0,h0⟩,j⟩))
 have key :∀ x:G,ZC (dH p G x)∈ZQ (ZMod p) (ZF w):=by
  intro x;have hx:x∈lcs G ((⟨0,h0⟩:Fin c):ℕ):=ZO x
  have hb:=S.oW ⟨0,h0⟩ ((dH p G).comp (lcs G ((⟨0,h0⟩:Fin c):ℕ)).subtype)
    (λy hy=>by show dH p G (y:G)=1;refine (Zm).1 ?_;rw[Ku];exact dG p 0 hy)
    (λv=> (S.nf.coord x ⟨⟨0,h0⟩,v⟩).val)
    (l9 g S.mem (λh=> (S.nf.coord x h).val) ⟨0,h0⟩) hx
    (S.nV ⟨0,h0⟩ hx)
  have e :ZC (dH p G x)=∑ v,(S.nf.coord x ⟨⟨0,h0⟩,v⟩).val•w v:=by
   calc Additive.ofMul (dH p G x)=ZC
         ((dH p G).comp (lcs G ((⟨0,h0⟩:Fin c):ℕ)).subtype ⟨x,hx⟩):=rfl
     _=ZC (∏ v:Fin (r ⟨0,h0⟩),(dH p G).comp (lcs G ((⟨0,h0⟩:Fin c):ℕ)).subtype ⟨g ⟨⟨0,h0⟩,v⟩,S.mem ⟨⟨0,h0⟩,v⟩⟩^(S.nf.coord x ⟨⟨0,h0⟩,v⟩).val):= congrArg ZC hb
     _=_:=by rw[ofMul_prod];exact Zw rfl λv _=>ofMul_pow _ _
  rw[e];exact sum_mem λv _=>nsmul_mem (Z1 (Tk (f:=w) v):w v∈ZQ (ZMod p) (ZF w)) _
 have qJ:⊤≤ZQ (ZMod p) (ZF w):=by intro y _;obtain ⟨x,hx⟩:= cV (p:=p) (G:=G) (ZW y);have e:y=ZC (dH p G x):=(by rw[hx];rfl);rw[e];exact key x
 have dS:Zq (Fin (r ⟨0,h0⟩))=WA (ZMod p) (Additive (VQ p G)):=by rw[Zz];have h1:=i8 (p:=p) (cE p G);rw[x6 (p:=p) (G:=G)]at h1;have h3:=Z4 (cE p G);rw[h1, ← j_,mul_comm (p^r ⟨0,h0⟩)]at h3;have rJ:0<ZB (cE p G):=Xi;exact (Zd hp.out.two_le (WR rJ h3)).symm
 refine ⟨basisOfTopLeSpanOfCardEqFinrank w qJ dS,λj=>?_⟩
 rw[RP]
end CbtBasis
section CbtTuple
variable {G:Type} [Group G] [Finite G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
end CbtTuple
section CbtBrDef
variable {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
end CbtBrDef
section CbtReal
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G} {S:aZ p a g} {h2:2<c} {b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ} {b1:Fin (r (aY h2))→Fin (r (aY h2))→ℕ} {b2:Fin (r (bY h2))→Fin (r (bY h2))→ℕ}
end CbtReal
section CbtLeadBreadth
variable {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ}
end CbtLeadBreadth
section CbtCount
end CbtCount
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
section CNT3Final
lemma ac4:abR:=by intro m r1 r2 s lam m2 m3 r3 G hG;obtain ⟨D,hc,hD⟩:=ab5 G hG;have h3:D.1.1.val=3:=(lZ hD).1;have h2:2<D.1.1.val:=(by omega);obtain ⟨jB,rE, -,hs, -, -,bU,hs3⟩:=Bq hD h2;exact ⟨D,hc,⟨h2,h3,hs,jB,rE,bU,hs3⟩,Ql hD⟩
variable {m r1 r2 s lam m2 m3 r3:ℕ}
end CNT3Final
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
open Module
universe u
section M3tPivot
variable {F:Type*} [Field F] {n:ℕ}
def oB (s:ℕ):(Fin n→F)→ₗ[F] (Fin n→F) where
  toFun w:=λt=>if s≤t.val then w t else 0
  map_add':=by intro a b;funext t;simp only[Vc];split_ifs<;>simp
  map_smul':=by intro c a;funext t;simp only[Te,smul_eq_mul,Pe];split_ifs<;>simp
lemma l5 (s:ℕ) (w:Fin n→F) (t:Fin n):
    oB (F:=F) s w t=if s≤t.val then w t else 0:=rfl
lemma Ej (s:ℕ) (K:Submodule F (Fin n→F))
    (hK:∀ w∈K,(∀ t:Fin n,s≤t.val→w t=0)→w=0):
    ∃ P:Finset (Fin n),P.card= finrank F K∧(∀ t∈P,s≤t.val)∧
      ∀ t∈P,∃ w∈K,∀ t'∈P,w t'=if t'=t then 1 else 0:=by
  classical
  set f:= oB (F:=F) (n:=n) s with hf
  have fo:Z8 (f.comp K.subtype):=by intro a b hab;apply Zu;have h:=hK ((a:Fin n→F) - b) (K.sub_mem a.2 b.2) (λt ht=>by have h1:= congrFun hab t;have e1:(f.comp K.subtype) a t=(a:Fin n→F) t:=(by show oB s (a:Fin n→F) t=_;rw[l5,if_pos ht]);have e2:(f.comp K.subtype) b t=(b:Fin n→F) t:=(by show oB s (b:Fin n→F) t=_;rw[l5,if_pos ht]);rw[e1,e2]at h1;rw[SH,h1,sub_self]);exact sub_eq_zero.mp h
  have FN:finrank F (PX (f.comp K.subtype))= finrank F K:=LinearMap.finrank_range_of_inj fo
  obtain ⟨S,hS, -,j4⟩:=Alt2.BL (PX (f.comp K.subtype))
  have Qo:∀ t∈S,s≤t.val:=by intro t ht;by_contra f5;obtain ⟨v,hv,hvt⟩:=j4 (λi=>if i=⟨t,ht⟩ then 1 else 0);obtain ⟨w,rfl⟩:=Ra.mp hv;have h1:=hvt ⟨t,ht⟩;rw[if_pos rfl]at h1;have h2:(f.comp K.subtype) w t=0:=(by show oB s (w:Fin n→F) t=0;rw[l5,if_neg f5]);exact zero_ne_one (h2.symm.trans h1)
  refine ⟨S,hS.trans FN,Qo,λt ht=>?_⟩
  obtain ⟨v,hv,hvt⟩:=j4 (λi=>if i=⟨t,ht⟩ then 1 else 0)
  obtain ⟨w,rfl⟩:=Ra.mp hv
  refine ⟨w,w.2,λt' iQ=>?_⟩
  have h1:=hvt ⟨t',iQ⟩
  have h2:(f.comp K.subtype) w t'=(w:Fin n→F) t':=by show oB s (w:Fin n→F) t'=_;rw[l5,if_pos (Qo t' iQ)]
  rw[← h2]
  refine h1.trans ?_
  by_cases Lh:t'=t
  · rw[if_pos (Zu Lh),if_pos Lh]
  · rw[if_pos (Zu Lh),if_pos Lh]
lemma AN {V:Type*} [AddCommGroup V] [Module F V] [Finite V]:Finite (Submodule F V):=YH (λq:Submodule F V=>λx:V=>x∈q) (λ_ _ hpq=>SetLike.ext λx =>Iff.of_eq (congrFun hpq x))
end M3tPivot
section M3tKC
def Bl (p:ℕ) {r1 r2:ℕ} (s:ℕ) (K:Submodule (ZMod p) (Fin r1→ZMod p)) (M:Fin r2→Matrix (Fin r1) (Fin r1) (ZMod p)):Prop:=∀ w∈K,∀ j:Fin r1,(j:ℕ)<s→∀ v,∑ t,M v j t *w t=0
def i9 (r1 s:ℕ):Finset (Fin r1×Fin r1):=ZU.filter (λq=>q.1<q.2∧(q.1:ℕ)<s)
lemma lW {r1 s:ℕ} {q:Fin r1×Fin r1}:q∈i9 r1 s↔q.1<q.2∧(q.1:ℕ)<s:=by unfold i9;rw[ZI];exact ⟨λh=>h.2,λh=> ⟨Zb _,h⟩⟩
lemma N4 (r1 s:ℕ):(i9 r1 s).card+(r1 - s).choose 2=r1.choose 2:=by
 classical
 set T:=(ZU:Finset (Fin r1×Fin r1)).filter (λq=>q.1<q.2) with qz;have GA:T.card=r1.choose 2:=(by have h0:=jY r1 0;rw[UK]at h0;rw[← h0,qz];congr 1;ext q;simp);have KV:i9 r1 s=T.filter (λq=> (q.1:ℕ)<s):=(by ext q;rw[lW,qz,ZI,ZI];simp);have ED:(T.filter (λq=> ¬ (q.1:ℕ)<s)).card=(r1 - s).choose 2:=(by rw[← jY r1 s,qz];congr 1;ext q;simp);rw[KV, ← ED,Uh,GA]
lemma lY (p:ℕ) {r n:ℕ} (x:Fin r→Fin r→Fin n→ℕ) (v:Fin n)
    (j k:Fin r):gQ p x v j k=
      if j<k then ((x j k v:ℕ):ZMod p) else if k<j then -((x k j v:ℕ):ZMod p) else 0:=
  rfl
variable {p:ℕ} [hpf:Fact p.Prime]
lemma QP {r1 r2 s:ℕ} {K:Submodule (ZMod p) (Fin r1→ZMod p)} {P:Finset (Fin r1)} (hP:∀ t∈P,s≤t.val) {x x':Fin r1→Fin r1→Fin r2→ℕ} (hx:Bl p s K (gQ p x)) (oK:Bl p s K (gQ p x')) (IG:∀ j t',(j,t')∈i9 r1 s→t'∉P→x j t'=x' j t') {t:Fin r1} (ht:t∈P) {w:Fin r1→ZMod p} (hwK:w∈K) (hw:∀ t'∈P,w t'=if t'=t then 1 else 0) {j:Fin r1} (hj:(j:ℕ)<s) (v:Fin r2):((x j t v:ℕ):ZMod p)=((x' j t v:ℕ):ZMod p):=by have e1:=hx w hwK j hj v;have e2:= oK w hwK j hj v;have hst:=hP t ht;have hjt:j<t:=XO.mpr (by omega);have key:∑ t',(gQ p x v j t' - gQ p x' v j t')*w t'=(gQ p x v j t - gQ p x' v j t)*w t:=(by refine Ue t (λt' _ iQ=>?_) (λh=>absurd (Zb t) h);by_cases htP:t'∈P;(· rw[hw t' htP,if_neg iQ,mul_zero]);· rw[hw t' htP,if_neg iQ,mul_zero];rw[hc,sub_self,zero_mul]);have hsum:∑ t',(gQ p x v j t' - gQ p x' v j t')*w t'=0:=(by simp only[sub_mul,RZ];rw[e1,e2,sub_self]);rw[key,hw t ht,if_pos rfl,UH,sub_eq_zero,lY,lY,if_pos hjt,if_pos hjt]at hsum;exact hsum
lemma Jm {y a:ℕ} (ha:1≤a) (hy:y<p^a):y/p<p^(a - 1):=by rw[W2 hpf.out.pos, ← Xr,Vf ha];exact hy
lemma Lq {r1 r2 s:ℕ} (hs:s≤ r1) (a:Fin r2→ℕ) (ha:∀ v,1≤a v)
    (K:Submodule (ZMod p) (Fin r1→ZMod p))
    (hK:∀ w∈K,(∀ t:Fin r1,s≤t.val→w t=0)→w=0)
    (Dp:Finset (Fin r1×Fin r1)) (E0:∀ q∈Dp,q.1<q.2∧(q.2:ℕ)<s)
    (wD:Fin r1×Fin r1→Fin r2→ℕ)
    (Λ:Set (Fin r1→Fin r1→Fin r2→ℕ))
    (hΛ:∀ x∈Λ,Bl p s K (gQ p x)∧(∀ j k v,x j k v<p^a v)∧∀ q∈Dp,x q.1 q.2=wD q):
    ((fun x:Fin r1→Fin r1→Fin r2→ℕ=>λq:↥(i9 r1 s)=>x q.1.1 q.1.2) '' Λ).ncard*
        p^(s*finrank (ZMod p) K*r2)≤
      p^((∑ v,a v)*((i9 r1 s).card - Dp.card)):=by
  classical
  obtain ⟨P,KV,ED,hPw⟩:=Ej (F:=ZMod p) s K hK
  choose! wv aex hwv using hPw
  set Pc:=i9 r1 s with Cn
  set Sc:Finset (Fin r1):=ZU.filter (λj:Fin r1=> (j:ℕ)<s) with acr
  set Pv:Finset (Fin r1×Fin r1):=Sc×ˢ P with acj
  set A:=(Pc \ Pv) \ Dp with abK
  have abF:Pv⊆Pc:=by intro q hq;obtain ⟨h1,h2⟩:=XH.mp hq;have hj:((q.1:Fin r1):ℕ)<s:=(ZI.mp h1).2;have ht:=ED q.2 h2;exact lW.mpr ⟨XO.mpr (by omega),hj⟩
  have adb:Dp⊆Pc \ Pv:=by intro q hq;obtain ⟨h1,h2⟩:=E0 q hq;refine Xq.mpr ⟨lW.mpr ⟨h1,by have:=XO.mp h1; omega⟩,?_⟩;intro hv;have:=ED q.2 (XH.mp hv).2;omega
  have acN:Sc.card=s:=by have e:Sc=(ZU:Finset (Fin s)).map (Fin.castLEEmb hs):=(by ext j;rw[acr,ZI,Finset.mem_map];constructor;(· rintro ⟨-,hj⟩;exact ⟨⟨j,hj⟩,Zb _,YL rfl⟩);· rintro ⟨-,hj⟩;exact ⟨Zb _,i.isLt⟩);rw[e,Finset.card_map,Y4,Zz]
  have ab2:Pv.card=s*finrank (ZMod p) K:=by rw[acj,Finset.card_product,acN,KV]
  have aeL:A.card+Dp.card+Pv.card=Pc.card:=by have h1:=XX adb;have h2:=XX abF;rw[abK];omega
  have ad9:∀ q∈A,q∈Pc:=λq hq=> (Xq.mp (Xq.mp hq).1).1
  let ψ:=λx:Fin r1→Fin r1→Fin r2→ℕ=>λq:↥Pc=>x q.1.1 q.1.2
  let Φ:(↥Pc→Fin r2→ℕ)→(↥A→(v:Fin r2)→Fin (p^a v))×(↥Pv→(v:Fin r2)→Fin (p^(a v - 1))):=λy=> (λq v=> ⟨y ⟨q.1,ad9 q.1 q.2⟩ v % p^a v,W3 _ (XD hpf.out.pos _)⟩,λq v=> ⟨(y ⟨q.1,abF q.2⟩ v/p) % p^(a v - 1),W3 _ (XD hpf.out.pos _)⟩)
  have fo:WP Φ (ψ '' Λ):=by rintro _ ⟨x,hx,rfl⟩ _ ⟨x',oK,rfl⟩ hΦ;obtain ⟨hkx,hbx,hdx⟩:=hΛ x hx;obtain ⟨adV,ace,adI⟩:=hΛ x' oK;have adQ:∀ q (hq:q∈A),x q.1 q.2=x' q.1 q.2:=(by intro q hq;funext v;have h:= congrArg (λF=> ((F.1 ⟨q,hq⟩ v:Fin _):ℕ)) hΦ;simp only[Φ,ψ]at h;rwa[Xw (hbx _ _ _),Xw (ace _ _ _)]at h);have IG:∀ j t',(j,t')∈Pc→t'∉P→x j t'=x' j t':=(by intro j t' hq iQ;by_cases hD:(j,t')∈Dp;(· exact (hdx _ hD).trans (adI _ hD).symm);· refine adQ (j,t') ?_;rw[abK,Xq,Xq];exact ⟨⟨hq,λhv=>iQ (XH.mp hv).2⟩,hD⟩);funext q v;show x q.1.1 q.1.2 v=x' q.1.1 q.1.2 v;have acJ:=lW.mp q.2;by_cases hqv:q.1∈Pv;(· have ht:q.1.2∈P:=(XH.mp hqv).2;have acF:=QP ED hkx adV IG ht (aex _ ht) (hwv _ ht) acJ.2 v;rw[ZMod.natCast_eq_natCast_iff']at acF;have abx:= congrArg (λF=> ((F.2 ⟨q.1,hqv⟩ v:Fin _):ℕ)) hΦ;simp only[Φ,ψ]at abx;rw[Xw (Jm (ha v) (hbx _ _ _)),Xw (Jm (ha v) (ace _ _ _))]at abx;rw[← Wa (x q.1.1 q.1.2 v) p, ← Wa (x' q.1.1 q.1.2 v) p,abx,acF]);· refine congrFun (IG q.1.1 q.1.2 q.2 (λht=>hqv ?_)) v;exact XH.mpr ⟨ZI.mpr ⟨Zb _,acJ.2⟩,ht⟩
  have cO:=YM Φ (λ_ _=>Set.mem_univ _) fo (Zl (RG:Set ((↥A→(v:Fin r2)→Fin (p^a v))×(↥Pv→(v:Fin r2)→Fin (p^(a v - 1))))))
  rw[Set.ncard_univ,W7,Xl,Xl,m6,m6,YA (α:=↥A),WG,YA (α:=↥Pv),WG]at cO
  have abQ:∑ v,(a v - 1)+r2=∑ v,a v:=by
   have e1:∑ v,a v=∑ v,((a v - 1)+1):=
     Zw rfl λv _=>by have:=ha v; omega
   rw[e1,Xy];simp
  have rE:r2≤∑ v,a v:=by omega
  calc (ψ '' Λ).ncard*p^(s*finrank (ZMod p) K*r2)
      ≤((p^∑ v,a v)^A.card*(p^∑ v,(a v - 1))^Pv.card)*p^(s*finrank (ZMod p) K*r2):=Za _ cO
    _=p^((∑ v,a v)*(Pc.card - Dp.card)):=by rw[← X5, ← X5, ← Xh, ← Xh];congr 1;have e2:Pc.card - Dp.card=A.card+s*finrank (ZMod p) K:=(by omega);have e3:∑ v,(a v - 1)=∑ v,a v - r2:=(by omega);rw[e2,ab2,e3];obtain ⟨c,hc⟩:∃ c,∑ v,a v=r2+ c:=⟨∑ v,a v - r2,by omega⟩;rw[hc,Yb];ring
end M3tKC
section M3tSaving
variable {p:ℕ}
def ez {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (D:a9 m) (h2:2<D.1.val) (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)) (K:Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p)):Set (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):={C | C∈jf hp T D B∧Bl p D.2.1.val K (gQ p (jG D h2 C).1)}
lemma Qu (s2 r2 Pc X β:ℕ) (h1:r2≤Pc) (h2:β≤ s2):s2*(Pc - r2)+((Pc+X - Pc)*s2 - X*β)=(Pc+X - r2)*s2 - X*β:=by obtain ⟨e,rfl⟩:=Rw h1;obtain ⟨c,rfl⟩:=Rw h2;have e1:r2+e+X - (r2+e)=X:=(by omega);have e2:r2+e - r2=e:=(by omega);have e3:r2+e+X - r2=e+X:=(by omega);have e4:X*(β+ c) - X*β=X*c:=(by rw[show X*(β+ c)=X*c+X*β by ring,XI]);have e5:(e+X)*(β+ c) - X*β=e *(β+ c)+X*c:=(by rw[show (e+X)*(β+ c)=e *(β+ c)+X*c+X*β by ring,XI]);rw[e1,e2,e3,e4,e5];ring
lemma wN {m :ℕ} [Fact p.Prime] (hp:p.Prime) (T:Set FiniteGrp.{0})
    (D:a9 m) (h2:2<D.1.val) (h3:D.1.val=3)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))
    (K:Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p))
    (hK:∀ w∈K,(∀ t:Fin (aF D (aP h2)),D.2.1.val≤t.val→w t=0)→w=0):
    (ez hp T D h2 B K).ncard*
        p^(D.2.1.val*finrank (ZMod p) K*aF D (aY h2))≤
      (∑ β ∈(ZM (min (∑ v,bT D ⟨aY h2,v⟩)
          (∑ v,bT D ⟨bY h2,v⟩)+1)).filter
          (λβ=> (∑ v,bT D ⟨bY h2,v⟩)≤D.2.1.val*β),
        p^(D.2.1.val*(β *(aF D (aY h2)+(∑ v,bT D ⟨bY h2,v⟩)+1 - β)))*p^(((aF D (aP h2)).choose 2 - aF D (aY h2))*(∑ v,bT D ⟨aY h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β))*
        p ^(((aF D (aP h2)).choose 2 - aF D (aY h2))*
          ∑ v,bT D ⟨bY h2,v⟩):=by
  classical
  rcases (ez hp T D h2 B K).eq_empty_or_nonempty with hE | ⟨C0,hC0⟩
  · rw[hE,Y3,R8];exact Zv _
  obtain ⟨G0, -,u0,d0,X0,r0,mL,abn,k_,Qn,e0⟩:=hC0.1
  obtain ⟨c1,c2,c3, -, -, -,c7,c8⟩:=mL.kR hp abn k_ Qn e0
  have hn0:d0.n=aD r0 D.1.val:=by rw[← c1]; exact mL.g6.symm
  have Gb:r0 0=aW D 0:= c3 0 (by rw[c1]; omega)
  have abk:r0 1=aW D 1:= c3 1 (by rw[c1]; omega)
  have aa2:=(mL.JR hn0 (by omega) mL.v7).1
  have kB:D.2.1.val≤aF D (aP h2):=by show D.2.1.val≤aW D 0;rw[← c2, ← Gb];exact aa2
  have u9:∀ C∈jf hp T D B,Dt p hp.pos D h2 B (b9 d0 r0) C:=by rintro C ⟨G, -,u,d,X,r,hS,bZ,bU,hsum,e⟩;obtain ⟨g1,g2,g3, -, -, -,g7, -⟩:=hS.kR hp bZ bU hsum e;refine hS.O1 hp bZ bU hsum e h2 h3 _ (z8 hS mL bU (g2.trans c2.symm) ?_ ?_);(· rw[g3 1 (by rw[g1]; omega),abk]);· intro k hk;rw[g7 k hk,c7 k (by rw[c2, ← g2]; exact hk)]
  have jZ:∀ j:Fin (aF D (aY h2)),j.val< r0 1:=λj=>by have:j.val<aW D 1:=j.isLt;omega
  have E0:∀ q∈gO D h2 (dO D) (b9 d0 r0),q.1<q.2∧(q.2:ℕ)<D.2.1.val:=by intro q hq;obtain ⟨j,sK,zG⟩:=(ZI.mp hq).2;rw[← c8 _ (jZ j)]at sK;refine ⟨?_,?_⟩;(· show q.1.val<q.2.val;rw[sK,zG];exact mL.q5 k_ (jZ j));· rw[zG, ← c2];exact (mL.jD k_ j.val (jZ j)).2
  have tM:∀ j:Fin (aF D (aY h2)),dO D j.val<aF D (aP h2):=by intro j;show dO D j.val<aW D 0;rw[← c8 _ (jZ j), ← Gb];have:=mL.DO k_ j.val (jZ j);omega
  have uL:∀ j:Fin (aF D (aY h2)),b9 d0 r0 j.val<aF D (aP h2):=by intro j;show b9 d0 r0 j.val<aW D 0;rw[← Gb];have:=mL.jD k_ j.val (jZ j);omega
  obtain ⟨F,hF⟩:∃ F:Fin (aF D (aY h2))→Fin (aF D (aP h2))×Fin (aF D (aP h2)),∀ j,(F j).1.val=dO D j.val∧(F j).2.val=b9 d0 r0 j.val:=⟨λj=> (⟨_,tM j⟩,⟨_,uL j⟩),λj=> ⟨rfl,rfl⟩⟩
  have aab:Z8 F:=by intro j j' Ez;have e1:dO D j.val=dO D j'.val:=(by rw[← (hF j).1, ← (hF j').1,Ez]);have e2:b9 d0 r0 j.val=b9 d0 r0 j'.val:=(by rw[← (hF j).2, ← (hF j').2,Ez]);rw[← c8 _ (jZ j), ← c8 _ (jZ j')]at e1;exact YL (mL.yF k_ (jZ j) (jZ j') e1 e2)
  have qK:gO D h2 (dO D) (b9 d0 r0)=ZU.image F:=by ext q;simp only[gO,ZI,Zb,true_and,Xp];constructor;(· rintro ⟨j,h1,jK⟩;exact ⟨j,V7 (YL ((hF j).1.trans h1.symm)) (YL ((hF j).2.trans jK.symm))⟩);· rintro ⟨j,h1,jK⟩;exact ⟨j,(hF j).1,(hF j).2⟩
  have zY:(gO D h2 (dO D) (b9 d0 r0)).card=aF D (aY h2):=by rw[qK,XG _ aab,Y4,Zz]
  set Λ:=xO p D h2 (iw D B (aP h2)) (iw D B (aY h2)) (iw D B (bY h2)) (gO D h2 (dO D) (b9 d0 r0)) (Cd D h2 (dO D) (b9 d0 r0)) with hΛdef
  set ΛK:Set (ko D h2):={x | x∈Λ∧Bl p D.2.1.val K (gQ p x.1)} with hΛKdef
  set M:=∑ β∈(ZM (min (∑ v,bT D ⟨aY h2,v⟩) (∑ v,bT D ⟨bY h2,v⟩)+1)).filter (λβ=> (∑ v,bT D ⟨bY h2,v⟩)≤D.2.1.val*β),p^(D.2.1.val*(β *(aF D (aY h2)+(∑ v,bT D ⟨bY h2,v⟩)+1 - β)))*p^(((aF D (aP h2)).choose 2 - (i9 (aF D (aP h2)) D.2.1.val).card)*(∑ v,bT D ⟨aY h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β) with hM
  have o_:∀ y,(ΛK∩(λx:ko D h2=>λq:↥(i9 (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2) ⁻¹' {y}).ncard≤M:=by intro y;refine vT (p:=p) (c:=D.1.val) (r :=aF D) (a:=bT D) hp h2 (iw D B (aP h2)) (iw D B (aY h2)) (iw D B (bY h2)) (s:=D.2.1.val) kB (i9 (aF D (aP h2)) D.2.1.val) (λq hq=>lW.mp hq) (λq v=>if h:q∈i9 (aF D (aP h2)) D.2.1.val then y ⟨q,h⟩ v else 0) _ (λx hx =>?_);have hy:(λq:↥(i9 (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2)=y:=hx.2;obtain ⟨G,iG,iF,g,S,Fe,aek,adD,hl,dD, -,B9⟩:=hx.1.1.1;refine ⟨G,iG,iF,g,S,Fe,aek,adD,hl,dD,λq hq=>?_,B9⟩;funext v;show S.i6 h2 q.1 q.2 v=(if h:q∈i9 (aF D (aP h2)) D.2.1.val then y ⟨q,h⟩ v else 0);rw[dif_pos hq, ← hy];show S.i6 h2 q.1 q.2 v=x.1 q.1 q.2 v;rw[B9]
  have QN:=jO ΛK (λx:ko D h2=>λq:↥(i9 (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2) M o_
  have abJ:=Lq (p:=p) kB (λv=>bT D ⟨aY h2,v⟩) (λv=>Ci D _) K hK (gO D h2 (dO D) (b9 d0 r0)) E0 (Cd D h2 (dO D) (b9 d0 r0)) (W9 '' ΛK) (by rintro _ ⟨x,hx,rfl⟩;obtain ⟨⟨⟨G,iG,iF,g,S, -, -, -, -, -,hDw,B9⟩,hbd, -⟩,hkc⟩:=hx;refine ⟨hkc,hbd,λq hq=>?_⟩;rw[← hDw q hq,B9])
  have hψ:(λx:ko D h2=>
      λq:↥(i9 (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2) '' ΛK=
      (fun x:Fin (aF D (aP h2))→Fin (aF D (aP h2))→Fin (aF D (aY h2))→ℕ=>
        λq:↥(i9 (aF D (aP h2)) D.2.1.val)=>x q.1.1 q.1.2) '' (W9 '' ΛK):=by
    rw[Set.image_image]
  rw[← hψ,zY]at abJ
  have acM:=N4 (aF D (aP h2)) D.2.1.val
  have QC:gO D h2 (dO D) (b9 d0 r0)⊆i9 (aF D (aP h2)) D.2.1.val:=λq hq=>lW.mpr ⟨(E0 q hq).1,by have:=XO.mp (E0 q hq).1;have:=(E0 q hq).2;omega⟩
  have ac3:aF D (aY h2)≤(i9 (aF D (aP h2)) D.2.1.val).card:=by rw[← zY];exact VB QC
  have hΛK :ΛK.ncard*p^(D.2.1.val*finrank (ZMod p) K*aF D (aY h2))≤
      ∑ β ∈(ZM (min (∑ v,bT D ⟨aY h2,v⟩)
          (∑ v,bT D ⟨bY h2,v⟩)+1)).filter
          (λβ=> (∑ v,bT D ⟨bY h2,v⟩)≤D.2.1.val*β),
        p ^(D.2.1.val*(β *(aF D (aY h2)+(∑ v,bT D ⟨bY h2,v⟩)+1 - β)))*
          p ^ (((aF D (aP h2)).choose 2 - aF D (aY h2))*
              (∑ v,bT D ⟨aY h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β):=by
    calc ΛK.ncard*p^(D.2.1.val*finrank (ZMod p) K*aF D (aY h2))
        ≤(((λx:ko D h2=>λq:↥(i9 (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2) '' ΛK).ncard*M)*p^(D.2.1.val*finrank (ZMod p) K*aF D (aY h2)):=Za _ QN
      _=(((λx:ko D h2=>λq:↥(i9 (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2) '' ΛK).ncard*p^(D.2.1.val*finrank (ZMod p) K*aF D (aY h2)))*M:=by ring
      _≤p^((∑ v,bT D ⟨aY h2,v⟩)*((i9 (aF D (aP h2)) D.2.1.val).card - aF D (aY h2)))*M:=Za _ abJ
      _=_:=by rw[hM,OH];refine Zw rfl (λβ hβ=>?_);obtain ⟨hβ1, -⟩:=ZI.mp hβ;have hβs2:β≤∑ v,bT D ⟨aY h2,v⟩:=(by have:=Zt.mp hβ1;have:=min_le_left (∑ v,bT D ⟨aY h2,v⟩) (∑ v,bT D ⟨bY h2,v⟩);omega);rw[mul_left_comm, ← Xh];congr 2;have hC:(aF D (aP h2)).choose 2=(i9 (aF D (aP h2)) D.2.1.val).card+(aF D (aP h2) - D.2.1.val).choose 2:=acM.symm;rw[hC];exact Qu _ _ _ _ _ ac3 hβs2
  have H7:=rH (Γ:=DE p D h2) (m6 (p:=p) (λv:Fin (aF D (bY h2))=>bT D ⟨bY h2,v⟩)) (gO D h2 (dO D) (b9 d0 r0)) (λq hq=> (E0 q hq).1) (λ_ _=> ⟨0,XD hp.pos _⟩)
  rw[zY]at H7
  have hΛfin:ΛK.Finite:=by
   refine (OY (λy:(Fin (aF D (aP h2))→Fin (aF D (aP h2))→
       (v:Fin (aF D (aY h2)))→Fin (p^bT D ⟨aY h2,v⟩))×
       (Fin (aF D (aY h2))→Fin (aF D (aP h2))→
         (v:Fin (aF D (bY h2)))→Fin (p^bT D ⟨bY h2,v⟩))=>
       ((λj k v=> (y.1 j k v).val,λj k v=> (y.2 j k v).val):ko D h2))).subset ?_
   rintro x ⟨⟨-,Lg,hx2⟩, -⟩;exact ⟨(λj k v=> ⟨x.1 j k v,Lg j k v⟩,λj k v=> ⟨x.2 j k v,hx2 j k v⟩),rfl⟩
  have fo:WP (λC=> (jG D h2 C,qI hp.pos D h2 C)) (ez hp T D h2 B K):=by intro C hC C' Qc he;exact Ho hp.pos h2 (u9 C hC.1) (u9 C' Qc.1) (congrArg W9 he) (congrArg PO he)
  have n9:∀ C∈ez hp T D h2 B K,
      (λC=> (jG D h2 C,qI hp.pos D h2 C)) C∈
      (mO D h2 (b9 d0 r0) '' ΛK)×ˢ
        lM p hp.pos D h2 (gO D h2 (dO D) (b9 d0 r0)):=by
    intro C hC
    obtain ⟨x,hx,B9⟩:=(u9 C hC.1).acB
    have hkc:Bl p D.2.1.val K (gQ p x.1):=by have h:=hC.2;rw[B9,LZ]at h;exact h
    show (jG D h2 C,qI hp.pos D h2 C)∈_
    exact Sj ⟨x,⟨hx,hkc⟩,B9.symm⟩ (u9 C hC.1).JL
  have hCB:(ez hp T D h2 B K).ncard≤ΛK.ncard*
      (lM p hp.pos D h2 (gO D h2 (dO D) (b9 d0 r0))).ncard:=
    calc (ez hp T D h2 B K).ncard
        ≤((mO D h2 (b9 d0 r0) '' ΛK)×ˢ lM p hp.pos D h2 (gO D h2 (dO D) (b9 d0 r0))).ncard:=YM _ n9 fo ((hΛfin.image (mO D h2 (b9 d0 r0))).prod (Zl _))
      _=(mO D h2 (b9 d0 r0) '' ΛK).ncard*(lM p hp.pos D h2 (gO D h2 (dO D) (b9 d0 r0))).ncard:=RM
      _≤ΛK.ncard*(lM p hp.pos D h2 (gO D h2 (dO D) (b9 d0 r0))).ncard:=Za _ (Tm hΛfin)
  calc (ez hp T D h2 B K).ncard*
        p^(D.2.1.val*finrank (ZMod p) K*aF D (aY h2))
      ≤(ΛK.ncard*(lM p hp.pos D h2 (gO D h2 (dO D) (b9 d0 r0))).ncard)*p^(D.2.1.val*finrank (ZMod p) K*aF D (aY h2)):=Za _ hCB
    _=(ΛK.ncard*p^(D.2.1.val*finrank (ZMod p) K*aF D (aY h2)))*
          (lM p hp.pos D h2 (gO D h2 (dO D) (b9 d0 r0))).ncard:=by ring
    _≤_:=Zr hΛK H7
end M3tSaving
section M3tBasis
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G}
lemma aZ.Q2 [hp:Fact p.Prime] [Finite G] (S:aZ p a g)
    (h1:1<c) (jB:p^r ⟨1,h1⟩*ZB (pN p G)=ZB (lcs G 1)):
    ∃ bW : Basis (Fin (r ⟨1,h1⟩)) (ZMod p) (Additive (WQ p G)),
      (∀ v,bW v=ZC (jE p G ⟨g ⟨⟨1,h1⟩,v⟩,S.mem ⟨⟨1,h1⟩,v⟩⟩))∧
      ∀ (x :G) (hx:x∈lcs G 1) (v:Fin (r ⟨1,h1⟩)),
        bW.repr (ZC (jE p G ⟨x,hx⟩)) v=
          ((S.nf.coord x ⟨⟨1,h1⟩,v⟩:ℕ):ZMod p):=by
 have:Finite (WQ p G):=Zy _ lP
 have:Finite (Additive (WQ p G)):=inferInstance
 have:Yx (ZMod p) (Additive (WQ p G)):=inferInstance
 let w:Fin (r ⟨1,h1⟩)→ Additive (WQ p G):=λv=>ZC (jE p G ⟨g ⟨⟨1,h1⟩,v⟩,S.mem ⟨⟨1,h1⟩,v⟩⟩)
 have key:∀ (x:G) (hx:x∈lcs G 1),ZC (jE p G ⟨x,hx⟩)=∑ v,((S.nf.coord x ⟨⟨1,h1⟩,v⟩:ℕ):ZMod p)•w v:=by
  intro x hx;have hb:=S.oW ⟨1,h1⟩ (jE p G) (λy hy=>tP (eo p hy)) (λv=> (S.nf.coord x ⟨⟨1,h1⟩,v⟩).val) (l9 g S.mem (λh=> (S.nf.coord x h).val) ⟨1,h1⟩) hx (S.nV ⟨1,h1⟩ hx)
  calc Additive.ofMul (jE p G ⟨x,hx⟩)=ZC (∏ v:Fin (r ⟨1,h1⟩),
        jE p G ⟨g ⟨⟨1,h1⟩,v⟩,S.mem ⟨⟨1,h1⟩,v⟩⟩^(S.nf.coord x ⟨⟨1,h1⟩,v⟩).val):=
        congrArg ZC hb
    _=∑ v,((S.nf.coord x ⟨⟨1,h1⟩,v⟩:ℕ):ZMod p)•w v:=by rw[ofMul_prod];exact Zw rfl λv _=> (ofMul_pow _ _).trans (UJ (ZMod p) _ _).symm
 have qJ:⊤≤ZQ (ZMod p) (ZF w):=by intro y _;obtain ⟨⟨x,hxm⟩,hx⟩:=lP (p:=p) (G:=G) (ZW y);have e:y=ZC (jE p G ⟨x,hxm⟩):=(by rw[hx];rfl);rw[e,key x hxm];exact sum_mem λv _=>VE _ _ (Z1 ⟨v,rfl⟩)
 have dS:Zq (Fin (r ⟨1,h1⟩))=WA (ZMod p) (Additive (WQ p G)):=by rw[Zz];have h:=wW (p:=p) (G:=G);rw[← jB,mul_comm (p^r ⟨1,h1⟩)]at h;have rJ:0<ZB (pN p G):=Xi;exact Zd hp.out.two_le (WR rJ h)
 have hbw:∀ v,basisOfTopLeSpanOfCardEqFinrank w qJ dS v=w v:=λv=>by rw[RP]
 refine ⟨basisOfTopLeSpanOfCardEqFinrank w qJ dS,hbw,λx hx v=>?_⟩
 have hs:(∑ v,((S.nf.coord x ⟨⟨1,h1⟩,v⟩:ℕ):ZMod p)•w v)=
     ∑ v,((S.nf.coord x ⟨⟨1,h1⟩,v⟩:ℕ):ZMod p)•basisOfTopLeSpanOfCardEqFinrank w qJ dS v:=
   Zw rfl λv _=>by rw[hbw v]
 rw[key x hx,hs,Basis.repr_sum_self]
end M3tBasis
section M3tReindex
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
lemma aE.N9 [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ}
    (hn:d.n=aD r c) (h2:2<c) (r':Fin c→ℕ) (hr :∀ i:Fin c,r i.val=r' i)
    (a':aR c r'→ℕ) (ha:∀ k:aR c r',a' k=lR d (aD r k.1.val+k.2.val)):
    ∃ (g':aR c r'→G) (S:aZ p a' g'),
      (∀ (i:Fin c) (j v:Fin (r' i)),(S.c_ ⟨i,j⟩ ⟨i,v⟩).val=sO d (aD r i.val+j.val) (aD r i.val+v.val))∧
      (∀ (j k:Fin (r' (aP h2))) (v:Fin (r' (aY h2))),j<k→ S.i6 h2 j k v=je d (aD r 0+j.val) (aD r 0+k.val) (aD r 1+v.val))∧
      (∀ k:aR c r',g' k=dE d X (aD r k.1.val+k.2.val)):=by
 have hr':mK r c=r':= funext hr
 subst hr'
 have uu:a'=λk=>d.a (hS.aV hn k):= funext λk=> (ha k).trans (hS.r8 hn k)
 subst uu
 refine ⟨λk=>X (hS.aV hn k),hS.toaZ hp hn,λi j v=>?_,λj k v u6=>?_,λk=>?_⟩
 · exact (hS.u7 hp hn ⟨i,j⟩ ⟨i,v⟩).symm
 · exact (hS.u7 hp hn ⟨i,j⟩ ⟨i,v⟩).symm
 · show X (hS.aV hn k)=_;rw[← hS.oY hn k,La]
end M3tReindex
section M3tTuple
variable {G:Type} [Group G] [Finite G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
lemma aE.DB [Fact p.Prime] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (bZ:d.n≤ m) (bU:2≤d.s) (hsum:∑ t,d.a t=m) {D:a9 m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e:hS.k6 hp m bZ bU hsum=⟨D,(B,C)⟩) (h2:2<D.1.val) (hG:IsPGroup p G):
    ∃ (bV:Basis (Fin (aF D (aP h2))) (ZMod p) (Additive (VQ p G)))
      (bW:Basis (Fin (aF D (aY h2))) (ZMod p) (Additive (WQ p G)))
      (hw:∀ v:Fin (aF D (aY h2)),dE d X (aW D 0+v.val)∈lcs G 1),
      (∀ j:Fin (aF D (aP h2)),bV j=ZC (dH p G (dE d X j.val)))∧
      (∀ v,bW v=ZC (jE p G ⟨dE d X (aW D 0+v.val),hw v⟩))∧
      gQ p (jG D h2 C).1=Alt2.gY (cP (p:=p) (G:=G)) bV bW:=by
 obtain ⟨cf1, -,cf3,cf4,cf5,cf6, -, -⟩:=hS.kR hp bZ bU hsum e
 have hn:d.n=aD r D.1.val:=by rw[← cf1]; exact hS.g6.symm
 have wZ:∀ w≤D.1.val,aD r w=aD (aW D) w:=kZ (λw hw=>cf3 w (by rw[cf1]; exact hw))
 have f1:=wZ 1 (by omega)
 have e0:aD r 0=0:=rfl
 have e0':aD (aW D) 0=0:=rfl
 have f1r :aD r 1=aW D 0:=by rw[dM,e0,XL];exact cf3 0 (by rw[cf1]; omega)
 obtain ⟨g',S, -,GR,hg'⟩:=hS.N9 hp hn h2 (aF D) (λi=>cf3 i.val (by rw[cf1]; exact i.isLt)) (bT D) (λk=>by show qL D (aD (aW D) k.1.val+k.2.val)=_;rw[cf4,wZ _ k.1.isLt.le])
 have hg0:∀ j:Fin (aF D (aP h2)),g' ⟨aP h2,j⟩=dE d X j.val:=by intro j;rw[hg' ⟨aP h2,j⟩];show dE d X (aD r 0+j.val)=_;rw[e0,XL]
 have hg1:∀ v:Fin (aF D (aY h2)),g' ⟨aY h2,v⟩=dE d X (aW D 0+v.val):=by intro v;rw[hg' ⟨aY h2,v⟩];show dE d X (aD r 1+v.val)=_;rw[f1r]
 have j_:p^aF D ⟨0,by omega⟩*ZB (cE p G)=ZB G:=by have h:=hS.k7 0;rw[cf3 0 (by rw[cf1]; omega),lcs_zero,Yn]at h;exact h
 have jB:p^aF D ⟨1,by omega⟩*ZB (pN p G)=ZB (lcs G 1):=by have h:=hS.k7 1;rw[cf3 1 (by rw[cf1]; omega)]at h;exact h
 obtain ⟨bW,adX,hbW⟩:=S.Q2 (by omega) jB
 obtain ⟨bV,hbV⟩:=S.QZ (by omega) j_
 have ac6:∀ j k:Fin (aF D (aP h2)),j<k→∀ v:Fin (aF D (aY h2)),(jG D h2 C).1 j k v=S.i6 h2 j k v:=by intro j k u6 v;rw[GR j k v u6];show kM D C (aD (aW D) 0+j.val) (aD (aW D) 0+k.val) (aD (aW D) 1+v.val)=_;rw[cf5,e0', ← f1,e0]
 have hM:=Alt2.rD hG bV bW
 have heq:gQ p (jG D h2 C).1=Alt2.gY (cP (p:=p) (G:=G)) bV bW:=by refine Eh _ _ hM.1 (λj k u6 v=>?_);show bW.repr (cP (bV j) (bV k)) v=(((jG D h2 C).1 j k v:ℕ):ZMod p);rw[hbV j,hbV k,C6];refine (hbW _ (cw (g' ⟨aP h2,j⟩) (g' ⟨aP h2,k⟩)).2 v).trans ?_;rw[ac6 j k u6 v];rfl
 have hw:∀ v:Fin (aF D (aY h2)),dE d X (aW D 0+v.val)∈lcs G 1:=by intro v;rw[← hg1 v];exact S.mem ⟨aY h2,v⟩
 refine ⟨bV,bW,hw,λj=>?_,λv=>?_,heq⟩
 · rw[hbV j];show ZC (dH p G (g' ⟨aP h2,j⟩))=_;rw[hg0 j]
 · rw[adX v];exact congrArg (λy:lcs G 1=>ZC (jE p G y)) (Zu (hg1 v))
lemma aE.acP [Fact p.Prime] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (bZ:d.n≤ m) (bU:2≤d.s) (hsum:∑ t,d.a t=m) {D:a9 m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e:hS.k6 hp m bZ bU hsum=⟨D,(B,C)⟩) (h2:2<D.1.val) (hG:IsPGroup p G)
    (kB:d.s=bD G):
    ∃ K:Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p),
      finrank (ZMod p) K= finrank (ZMod p) (Mult3.gz (cP (p:=p) (G:=G)) (Mult3.cT (p:=p) (λj:Fin d.s=>u j.val)))∧
      (∀ w∈K,(∀ t:Fin (aF D (aP h2)),D.2.1.val≤t.val→w t=0)→w=0)∧
      Bl p D.2.1.val K (gQ p (jG D h2 C).1):=by
  have:Finite (VQ p G):=Zy _ cV
  have:Finite (Additive (VQ p G)):=inferInstance
  have:Yx (ZMod p) (Additive (VQ p G)):=inferInstance
  obtain ⟨bV,bW, -,hbV, -,heq⟩:=hS.DB hp bZ bU hsum e h2 hG
  obtain ⟨-,cf2, -⟩:=hS.kR hp bZ bU hsum e
  set U:=Mult3.cT (p:=p) (λj:Fin d.s=>u j.val) with aeN
  set KC:=Mult3.gz (cP (p:=p) (G:=G)) U with aeM
  have hUb:∀ j:Fin (aF D (aP h2)),j.val<D.2.1.val→ bV j∈U:=by intro j hj;have Qe:j.val<d.s:=(by rw[cf2]; exact hj);have hjn:j.val<d.n:=lt_of_lt_of_le Qe hS.valid.y9;rw[hbV j,sD d X hjn,hS.core ⟨j.val,hjn⟩ Qe];exact Z1 ⟨⟨j.val,Qe⟩,rfl⟩
  have vW:ZF (λj:Fin d.s=>u j.val)=u '' ZH d.s:=by ext z;constructor;(· rintro ⟨j,rfl⟩;exact ⟨j.val,j.isLt,rfl⟩);· rintro ⟨j,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩
  have dD:lcs G 1≤⁅ZA (ZF (λj:Fin d.s=>u j.val)),ZA (ZF (λj:Fin d.s=>u j.val))⁆⊔lcs G 2:=by rw[vW];exact hS.v7
  have rP:=(Mult3.j5 (p:=p) hG (λj:Fin d.s=>u j.val) dD kB).1
  refine ⟨KC.map (bV.equivFun:Additive (VQ p G)≃ₗ[ZMod p] _).toLinearMap,W6 _ _,λw hw Qo=>?_,λw hw j hj v=>?_⟩
  · obtain ⟨x,hx,rfl⟩:=WZ.mp hw;have hxU:x∈U:=(by have oK:x =∑ t,bV.equivFun x t•bV t:=(bV.sum_equivFun x).symm;rw[oK];refine Submodule.sum_mem _ (λt _=>?_);by_cases ht:D.2.1.val≤t.val;(· have h0:bV.equivFun x t=0:=Qo t ht;rw[h0,zero_smul];exact VA _);· exact VE _ _ (hUb t (by omega)));have kJ:x∈KC⊓U:=U7.mpr ⟨hx,hxU⟩;rw[rP,VS]at kJ;rw[kJ,map_zero]
  · obtain ⟨x,hx,rfl⟩:=WZ.mp hw
    have key:∀ y:Additive (VQ p G),bW.repr (cP (p:=p) (G:=G) (bV j) y) v=∑ t,Alt2.gY (cP (p:=p) (G:=G)) bV bW v j t *bV.equivFun y t:=by
     intro y;conv_lhs=>rw[← bV.sum_equivFun y]
     rw[map_sum,map_sum];simp only[map_smul,Finsupp.coe_finsetSum,Py,Finsupp.smul_apply,smul_eq_mul,Alt2.gY];exact Zw rfl λt _=>mul_comm _ _
    rw[heq];show ∑ t,Alt2.gY (cP (p:=p) (G:=G)) bV bW v j t *bV.equivFun x t=0;rw[← key x];have h0:cP (p:=p) (G:=G) x (bV j)=0:=(Mult3.wc.mp hx) _ (hUb j hj);rw[Mult3.yW _ Mult3.Bb (bV j) x,h0,neg_zero,map_zero,Finsupp.coe_zero,Pi.zero_apply]
end M3tTuple
section M3tStrat
variable {p:ℕ}
def FQ {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (D:a9 m) (h2:2<D.1.val)
    (k:ℕ):
    Set ((Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))×(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))):=
  {y | y.1∈tB hp T D ∧∃ K:Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p),
    finrank (ZMod p) K=k∧
    (∀ w∈K,(∀ t:Fin (aF D (aP h2)),D.2.1.val≤t.val→w t=0)→w=0)∧
    y.2∈ez hp T D h2 y.1 K}
lemma l6 {ι α:Type*} [DecidableEq ι] (I:Finset ι) (S:ι→ Set α):(⋃ i∈I,S i).ncard≤∑ i∈I,(S i).ncard:=by refine Xn I ?_ ?_;(· rw[← hDw q hq,B9]);· intro a J ha ih;rw[Sh,TV ha];exact (Tj _ _).trans (TE ih _)
lemma CY {m:ℕ} [Fact p.Prime] (hp:p.Prime) (T:Set FiniteGrp.{0})
    (D:a9 m) (h2:2<D.1.val) (h3:D.1.val=3) (k:ℕ):
    (FQ hp T D h2 k).ncard*p^(D.2.1.val*k*aF D (aY h2))≤
      p^kv (bT D)*(2^aF D (aP h2)*p^(k*(aF D (aP h2) - k)))*
      ((∑ β∈(ZM (min (∑ v,bT D ⟨aY h2,v⟩)
          (∑ v,bT D ⟨bY h2,v⟩)+1)).filter
          (λβ=> (∑ v,bT D ⟨bY h2,v⟩)≤D.2.1.val*β),
        p^(D.2.1.val*(β *(aF D (aY h2)+(∑ v,bT D ⟨bY h2,v⟩)+1 - β)))*p^(((aF D (aP h2)).choose 2 - aF D (aY h2))*(∑ v,bT D ⟨aY h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β))*
        p ^(((aF D (aP h2)).choose 2 - aF D (aY h2))*
          ∑ v,bT D ⟨bY h2,v⟩)):=by
  classical
  have:NeZero p:=⟨hp.ne_zero⟩
  have:Finite (Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p)):=AN
  set R:=(∑ β∈(ZM (min (∑ v,bT D ⟨aY h2,v⟩) (∑ v,bT D ⟨bY h2,v⟩)+1)).filter (λβ=> (∑ v,bT D ⟨bY h2,v⟩)≤D.2.1.val*β),p^(D.2.1.val*(β *(aF D (aY h2)+(∑ v,bT D ⟨bY h2,v⟩)+1 - β)))*p^(((aF D (aP h2)).choose 2 - aF D (aY h2))*(∑ v,bT D ⟨aY h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β))*p^(((aF D (aP h2)).choose 2 - aF D (aY h2))*∑ v,bT D ⟨bY h2,v⟩) with hR
  set Gr :Set (Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p)):=
    {K | finrank (ZMod p) K=k∧
      ∀ w∈K,(∀ t:Fin (aF D (aP h2)),D.2.1.val≤t.val→w t=0)→w=0} with hGr
  set IB:=(Zl (tB hp T D)).toFinset with hIB
  set IK:=(Zl Gr).toFinset with hIK
  have jo:FQ hp T D h2 k⊆ ⋃ B∈IB, ⋃ K∈IK,(({B}:Set _)×ˢ ez hp T D h2 B K):=by rintro ⟨B,C⟩ ⟨hB,K,hKk,hK,hC⟩;refine VJ.mpr ⟨B,(Zl _).mem_toFinset.mpr hB,?_⟩;exact VJ.mpr ⟨K,(Zl _).mem_toFinset.mpr ⟨hKk,hK⟩,Sj rfl hC⟩
  have hKb:∀ B,∀ K∈IK,(ez hp T D h2 B K).ncard*p^(D.2.1.val*k*aF D (aY h2))≤R:=λB K hK=>by obtain ⟨hKk,hK'⟩:=(Zl _).mem_toFinset.mp hK;have h:=wN hp T D h2 h3 B K hK';rwa[hKk]at h
  have aeb:IK.card≤2^aF D (aP h2)*p^(k*(aF D (aP h2) - k)):=by
   have h:=Alt2.A9 (F:=ZMod p) (n:=aF D (aP h2)) k;rw[TP]at h
   calc IK.card=Gr.ncard:=(Yt Gr (Zl Gr)).symm
     _≤_:=Yk (λK hK=>hK.1) (Zl _)
     _≤_:=h
  have aeB:IB.card≤p^kv (bT D):=by
   calc IB.card=(tB hp T D).ncard:=
         (Yt _ (Zl (tB hp T D))).symm
     _≤_:=(Dj hp T D).trans (KE (p:=p) D.1.val (aF D) (bT D) (Ci D))
  calc (FQ hp T D h2 k).ncard*p^(D.2.1.val*k*aF D (aY h2))
      ≤(∑ B∈IB,∑ K∈IK,(ez hp T D h2 B K).ncard)*p^(D.2.1.val*k*aF D (aY h2)):=by refine Za _ ((Yk jo (Zl _)).trans ?_);refine (l6 IB _).trans (Z9 λB _=>?_);refine (l6 IK _).trans (Z9 λK _=>?_);exact WT (by rw[RM,P5,Nat.one_mul])
    _=∑ B∈IB,∑ K∈IK,(ez hp T D h2 B K).ncard*p^(D.2.1.val*k*aF D (aY h2)):=by rw[Wi];exact Zw rfl λB _=>Wi _ _ _
    _≤∑ _B∈IB,∑ _K∈IK,R:=Z9 λB _=>Z9 λK hK=>hKb B K hK
    _=IB.card*(IK.card*R):=by rw[Y5,Y5,smul_eq_mul,smul_eq_mul]
    _≤p^kv (bT D)*((2^aF D (aP h2)*p^(k*(aF D (aP h2) - k)))*R):=Zr aeB (Za _ aeb)
    _=_:=by ring
lemma aE.JZ {m:ℕ} [Fact p.Prime] (hp:p.Prime) (T:Set FiniteGrp.{0})
    {G:FiniteGrp.{0}} (Qd:G∈T) (hG:IsPGroup p G) {u:ℕ→G} {d:aO}
    {X:Fin d.n→G} {r :ℕ→ℕ} (hS:aE p u d X r)
    (bZ:d.n≤ m) (bU:2≤d.s) (hsum:∑ t,d.a t=m) {D:a9 m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e:hS.k6 hp m bZ bU hsum=⟨D,(B,C)⟩) (h2:2<D.1.val)
    (kB:bD G=D.2.1.val):
    (B, C)∈FQ hp T D h2 (finrank (ZMod p) (Mult3.gz (cP (p:=p) (G:=G))
        (Mult3.cT (p:=p) (λj:Fin d.s=>u j.val)))):=by
  obtain ⟨-,cf2, -⟩:=hS.kR hp bZ bU hsum e
  have w_:d5 hp m G (⟨D,(B,C)⟩:cQ p m):=⟨u,d,X,r,hS,bZ,bU,hsum,e⟩
  obtain ⟨K,hKk,hK,hkc⟩:=hS.acP hp bZ bU hsum e h2 hG (cf2.trans kB.symm)
  exact ⟨⟨G,Qd,C,w_⟩,K,hKk,hK,⟨G,Qd,w_⟩,hkc⟩
end M3tStrat
section M3tMult
variable {p:ℕ}
lemma Aa [Fact p.Prime] (hp:p.Prime) {G:Type} [Group G] [Finite G]
    (hG:IsPGroup p G) {u₁:ℕ→G} {d₁:aO} {X₁:Fin d₁.n→G} {r₁:ℕ→ℕ}
    {u₂:ℕ→G} {d₂:aO} {X₂:Fin d₂.n→G} {r₂:ℕ→ℕ}
    (jL:aE p u₁ d₁ X₁ r₁) (lU:aE p u₂ d₂ X₂ r₂) {m:ℕ}
    (n6:d₁.n≤ m) (oC:2≤d₁.s) (lX:∑ t,d₁.a t=m)
    (n5:d₂.n≤ m) (oX:2≤d₂.s) (l7:∑ t,d₂.a t=m) {D:a9 m}
    {B₁ B₂:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e₁:jL.k6 hp m n6 oC lX=⟨D,(B₁,C)⟩)
    (e₂:lU.k6 hp m n5 oX l7=⟨D,(B₂,C)⟩) (h2:2<D.1.val)
    (hW:∀ v<aW D 1,dE d₁ X₁ (aW D 0+v)=dE d₂ X₂ (aW D 0+v))
    {j t:ℕ} (hj:j<aW D 0) (ht:t<aW D 0):
    cP (p:=p) (G:=G) (ZC (dH p G (dE d₁ X₁ j)))
        (ZC (dH p G (dE d₁ X₁ t)))=
      cP (p:=p) (G:=G) (ZC (dH p G (dE d₂ X₂ j)))
        (ZC (dH p G (dE d₂ X₂ t))):=by
 obtain ⟨bV₁,bW₁,hw₁,acL,ad6,ad5⟩:=jL.DB hp n6 oC lX e₁ h2 hG
 obtain ⟨bV₂,bW₂,hw₂,acy,adW,adL⟩:=lU.DB hp n5 oX l7 e₂ h2 hG
 have hbW:∀ v,bW₁ v=bW₂ v:=by intro v;rw[ad6 v,adW v];exact congrArg (λy:lcs G 1=>ZC (jE p G y)) (Zu (hW v.val v.isLt))
 let jj:Fin (aF D (aP h2)):=⟨j,hj⟩
 let tt:Fin (aF D (aP h2)):=⟨t,ht⟩
 have h1:cP (p:=p) (G:=G) (bV₁ jj) (bV₁ tt)=∑ v,gQ p (jG D h2 C).1 v jj tt•bW₁ v:=by rw[ad5];exact (bW₁.sum_repr _).symm
 have jK:cP (p:=p) (G:=G) (bV₂ jj) (bV₂ tt)=∑ v,gQ p (jG D h2 C).1 v jj tt•bW₂ v:=by rw[adL];exact (bW₂.sum_repr _).symm
 have e1:bV₁ jj=ZC (dH p G (dE d₁ X₁ j)):=acL jj
 have e2:bV₁ tt=ZC (dH p G (dE d₁ X₁ t)):=acL tt
 have e3:bV₂ jj=ZC (dH p G (dE d₂ X₂ j)):=acy jj
 have e4:bV₂ tt=ZC (dH p G (dE d₂ X₂ t)):=acy tt
 rw[e1,e2]at h1
 rw[e3,e4]at jK
 rw[h1,jK]
 exact Zw rfl λv _=>by rw[hbW v]
end M3tMult
section M3tDiv
variable {p:ℕ}
end M3tDiv
section M3tFamily
variable {G:Type u} [Group G]
lemma KM (p s:ℕ) (u:ℕ→G) {L0 L0':lC G} (hs:0<s) (h:∀ a<s,L0.x a=L0'.x a) (w:ℕ):a7 p s u L0 (w+1)=a7 p s u L0' (w+1):=by
 induction w with
 | zero=>show a7 p s u L0 1=a7 p s u L0' 1;rw[vN,vN];have hc:dN s u 0 L0=dN s u 0 L0':=(by funext j;unfold dN;have e1:fO s 0 j=j % s:=s8;rw[e1,h (j % s) (W3 _ hs)];by_cases hc:j % s<fq s 0 j<;>simp[hc]);rw[hc,DN,DN]
 | succ w ih=>rw[pQ p s u L0 (w+1),pQ p s u L0' (w+1),ih]
lemma C9 [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m)
    {s:ℕ} (hs:2≤ s) (u:ℕ→G) (eO:cD (pN p G) u s)
    (hW:dQ (pN p G) u s=lcs G 1) (L0:lC G) (kJ:∀ a<s,L0.x a=u a)
    (j_:s≤L0.r) (vG:ZA (L0.x '' ZH L0.r)=⊤)
    (Q1:∀ i<L0.r,L0.x i∉ZA (L0.x '' ZH i)⊔cE p G):
    ∃ (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ),d.s=s∧d.n≤ m∧∑ t,d.a t=m∧
      r 0=L0.r∧r 1=(a7 p s u L0 1).r∧aE p u d X r∧
      (∀ i<L0.r,dE d X i=L0.x i)∧
      (∀ v< (a7 p s u L0 1).r,dE d X (L0.r+v)=(a7 p s u L0 1).x v):=by
 have:Fact p.Prime:=⟨hp⟩
 have nD:IsPGroup p G:=YK hG
 have:XN G:=nD.isNilpotent
 have k_:0<s:=by omega
 have dD:=CS hp hG hW
 have hU:=Nd p s u L0 hp hG k_ kJ (by rw[vG,OQ]) dD j_
 obtain ⟨N,hN⟩:∃ N,lcs G N=⊥:=Yh.mp inferInstance
 have hL:lcs G (N+1+1)=⊥:=le_bot_iff.mp (hN▸bC (D:=G) (show N≤N+1+1 by omega))
 have Bp:∀ w i,i< (a7 p s u L0 w).r→(a7 p s u L0 w).x i∉ZA ((a7 p s u L0 w).x '' ZH i)⊔dC p G w:=by intro w i hi;rcases w with (_ | w);(· exact Q1 i hi);· exact Ie p s u L0 w hi
 have Heq:∀ w,ZA ((a7 p s u L0 w).x '' ZH (a7 p s u L0 w).r)⊔dC p G w=lcs G w:=by intro w;rcases w with (_ | w);(· show ZA (L0.x '' ZH L0.r)⊔cE p G=lcs G 0;rw[vG,OQ,lcs_zero]);· apply le_antisymm;(· refine sup_le ?_ (oP p w);rw[ZE];rintro _ ⟨i, -,rfl⟩;exact nY p s u L0 (w+1) i);· refine sup_le ?_ (oP p w)
 have DJ:∀ w,p^(a7 p s u L0 w).r*ZB (dC p G w)=ZB (lcs G w):=by intro w;have cI:∀ i,(a7 p s u L0 w).x i∈lcs G w:=(λi=>nY p s u L0 w i);have hN':∀ j,(ZA ((a7 p s u L0 w).x '' ZH j)⊔dC p G w).Normal:=(λj=>jT p w _ (by rintro _ ⟨i, -,rfl⟩; exact cI i));have h1:=sw hp hG (dC p G w) (v:=(a7 p s u L0 w).x) (a7 p s u L0 w).r (λk hk=>Bp w k hk);have h2:=lA hp.pos (dC p G w) (a7 p s u L0 w).x hN' (λj=>qg p w _ (cI j)) (a7 p s u L0 w).r;rw[Heq w]at h1 h2;exact le_antisymm h1 h2
 have jr :∀ w i,i< (a7 p s u L0 (w+1)).r→(a7 p s u L0 (w+1)).lN i< (a7 p s u L0 w).r :=λw i hi=> (l8 p s u L0 k_ j_ w hi).1
 have jq:∀ w i,i< (a7 p s u L0 (w+1)).r→(a7 p s u L0 (w+1)).gC i<s:=λw i hi=> (l8 p s u L0 k_ j_ w hi).2.1
 have H1:∀ i,i< (a7 p s u L0 1).r→(a7 p s u L0 1).lN i< (a7 p s u L0 1).gC i:=λi hi=> (l8 p s u L0 k_ j_ 0 hi).2.2.1 rfl
 have Hx:∀ w i,i< (a7 p s u L0 (w+1)).r→(a7 p s u L0 (w+1)).x i=
     ⁅(a7 p s u L0 w).x ((a7 p s u L0 (w+1)).lN i),
       (a7 p s u L0 0).x ((a7 p s u L0 (w+1)).gC i)⁆:=by
  intro w i hi
  obtain ⟨-,hc, -,he⟩:=l8 p s u L0 k_ j_ w hi
  have e0:(a7 p s u L0 0).x ((a7 p s u L0 (w+1)).gC i)=u ((a7 p s u L0 (w+1)).gC i):=kJ _ hc
  rw[e0]
  exact he
 have Me:∀ k≤ s,∀ a b,a<b→ b<k→⁅u a,u b⁆∈ZA ((a7 p s u L0 1).x '' {i | i< (a7 p s u L0 1).r∧(a7 p s u L0 1).gC i<k})⊔pN p G:=λk hk a b hab hb=>mC p s u L0 k_ kJ hk hab hb
 have A3:∀ i i',i≤ i'→i'< (a7 p s u L0 1).r→(a7 p s u L0 1).gC i≤(a7 p s u L0 1).gC i':=λi i' h gN=>uZ p s u L0 h gN
 have Gh:∀ i i',i< (a7 p s u L0 1).r→i'< (a7 p s u L0 1).r→(a7 p s u L0 1).lN i=(a7 p s u L0 1).lN i'→(a7 p s u L0 1).gC i=(a7 p s u L0 1).gC i'→i=i':=λi i' hi gN Qa hc=>C4 p s u L0 hi gN Qa hc
 have Hw3:∀ i,i< (a7 p s u L0 2).r→(a7 p s u L0 2).gC i≤(a7 p s u L0 1).gC ((a7 p s u L0 2).lN i):=λi hi=>Oy p s u L0 hi
 obtain ⟨d,X,oO,nI,rJ⟩:=Je (L:=N+1) (r :=λw=> (a7 p s u L0 w).r) (xs:=λw i=> (a7 p s u L0 w).x i) (pa:=λw i=> (a7 p s u L0 w).lN i) (co:=λw i=> (a7 p s u L0 w).gC i) hp hG u j_ jr jq H1 Hx kJ vG (λw _=>hU w) hL (by omega) Bp (λw _=>DJ w) Me A3 Gh eO Hw3
 have hsum:∑ t,d.a t=m:=by have h1:=nI.e7.card;rw[hG]at h1;exact (Zd hp.two_le h1).symm
 refine ⟨d,X,bR (N+1) (λw=> (a7 p s u L0 w).r),oO,?_,hsum,?_,?_,nI,?_,?_⟩
 · rw[← hsum];exact nI.FK
 · refine sup_le ?_ (oP p w)
 · rw[← hsum]
 · intro i hi;have h:=rJ 0 i (Zv _) hi;have e:∀ q:ℕ→ℕ,aD q 0+i=i:=(λq=>XL i);rw[e]at h;exact h
 · intro v hv;have h:=rJ 1 v (by omega) hv;rw[pC]at h;exact h
def jP (s z:ℕ) (u y:ℕ→G):lC G where
  r :=s+z
  x:=λi=>if i<s then u i else y (i - s)
  lN:=id
  gC:=id
lemma l_ {s z:ℕ} {u y:ℕ→G} {i:ℕ} (h:i<s):(jP s z u y).x i=u i:=if_pos h
lemma sI {s z:ℕ} {u y:ℕ→G} (l:ℕ):(jP s z u y).x (s+l)=y l:=by show (if s+l<s then u (s+l) else y (s+l - s))=y l;rw[if_neg (by omega),Yb]
lemma NG [Finite G] {p:ℕ} [Fact p.Prime] (nD:IsPGroup p G) {s:ℕ} (u:ℕ→G)
    (gP:∀ k<s,u k∉ZA (u '' ZH k)⊔cE p G)
    (Z:Submodule (ZMod p) (Additive (VQ p G)))
    (hZ:Z⊓Mult3.cT (p:=p) (λj:Fin s=>u j.val)=⊥)
    (r9:Z⊔Mult3.cT (p:=p) (λj:Fin s=>u j.val)=⊤)
    (z:ℕ) (hz:finrank (ZMod p) Z=z) (x:Fin z→Z) (hx:LinearIndependent (ZMod p) x)
    (y:ℕ→G)
    (hy:∀ l (hl:l<z),ZC (dH p G (y l))=((x ⟨l,hl⟩:Z):Additive (VQ p G))):
    Subgroup.closure ((jP s z u y).x '' ZH (jP s z u y).r)=⊤∧
      ∀ i< (jP s z u y).r,(jP s z u y).x i∉
        ZA ((jP s z u y).x '' ZH i)⊔cE p G:=by
  have:Finite (VQ p G):=Zy _ cV
  have:Finite (Additive (VQ p G)):=inferInstance
  have:Yx (ZMod p) (Additive (VQ p G)):=inferInstance
  have adl:∀ g∈cE p G,ZC (dH p G g)=0:=by intro g hg;have h:g∈(dH p G).ker :=(by rw[Ku]; exact hg);rw[Zm.mp h];rfl
  constructor
  · apply eD;rw[ew nD,Yo];intro g _;have ad3:Mult3.cT (p:=p) (λj:Fin s=>u j.val)≤Mult3.Cc (p:=p) (ZA ((jP s z u y).x '' ZH (jP s z u y).r)):=(by unfold Mult3.cT;rw[YU];rintro _ ⟨j,rfl⟩;refine Mult3.A4.mpr ⟨u j.val,ZD ⟨j.val,?_,l_ j.isLt⟩,rfl⟩;show j.val<s+z;have:=j.isLt;omega);have qJ:ZQ (ZMod p) (ZF x)=⊤:=hx.span_eq_top_of_card_eq_finrank' (by rw[Zz,hz])
    have adO:Z≤Mult3.Cc (p:=p) (ZA ((jP s z u y).x '' ZH (jP s z u y).r)):=by
     intro v hv
     have h1:ZQ (ZMod p) (ZF x)≤(Mult3.Cc (p:=p)
         (ZA ((jP s z u y).x '' ZH (jP s z u y).r))).comap
           Z.subtype:=by
      rw[YU]
      rintro _ ⟨l,rfl⟩
      refine Submodule.mem_comap.mpr (Mult3.A4.mpr ⟨y l.val,ZD ⟨s+l.val,?_,sI l.val⟩,hy l.val l.isLt⟩)
      show s+l.val<s+z
      have:=l.isLt
      omega
     have h2:(⟨v,hv⟩:Z)∈ZQ (ZMod p) (ZF x):=(by rw[qJ];exact XK);exact h1 h2
    have hv:ZC (dH p G g)∈Mult3.Cc (p:=p) (ZA ((jP s z u y).x '' ZH (jP s z u y).r)):=(by have h0:ZC (dH p G g)∈Z⊔Mult3.cT (p:=p) (λj:Fin s=>u j.val):=(by rw[r9];exact XK);exact (sup_le adO ad3) h0);obtain ⟨b,hb,hbg⟩:=Mult3.A4.mp hv;have hpe:dH p G g=dH p G b:=(congrArg ZW hbg).symm;rw[AQ]at hpe;rw[← inv_mul_cancel_right g b];exact Yq _ (ZL hpe) (ZK hb)
  · apply eD;have gN:i<s+z:=hi;by_cases K6:i<s;(· have qK:(jP s z u y).x '' ZH i=u '' ZH i:=Set.image_congr (λj hj=>l_ (Uj (Yw.mp hj) K6));rw[l_ K6,qK]at cI;exact gP i K6 cI);· have qK:(jP s z u y).x '' ZH i=u '' ZH i:=Set.image_congr (λj hj=>l_ (Uj (Yw.mp hj) K6));have hl:l<z:=(by omega);rw[sI]at cI;obtain ⟨Wv,hWv⟩:∃ Wv:Submodule (ZMod p) (Additive (VQ p G)),Wv=Mult3.cT (p:=p) (λj:Fin s=>u j.val)⊔ZQ (ZMod p) ((λl':Fin z=> ((x l':Z):Additive (VQ p G))) '' {l' | l'.val<l}):=⟨_,rfl⟩;have cO:ZA ((jP s z u y).x '' ZH (s+l))⊔cE p G≤Alt2.aci (p:=p) Wv:=(by refine sup_le ?_ ?_;(· rw[ZE];rintro _ ⟨j,hj,rfl⟩;have mJ:j<s+l:=hj;show ZC (dH p G ((jP s z u y).x j))∈Wv;rw[hWv];by_cases Qe:j<s;(· rw[l_ Qe];exact Submodule.mem_sup_left (Z1 ⟨⟨j,Qe⟩,rfl⟩));· rw[l_ Qe];have hl':l'<z:=(by omega);rw[sI,hy l' hl'];exact Submodule.mem_sup_right (Z1 ⟨⟨l',hl'⟩,show l'<l by omega,rfl⟩));· intro g hg;show ZC (dH p G g)∈Wv;rw[adl g hg];exact Wv.zero_mem);have h1:((x ⟨l,hl⟩:Z):Additive (VQ p G))∈Wv:=(by rw[← hy l hl];exact cO cI);rw[hWv]at h1;obtain ⟨a,ha,b,hb,hab⟩:=Ru.mp h1;have hbZ:b∈Z:=(by refine (YU.mpr ?_) hb;rintro _ ⟨l', -,rfl⟩;exact (x l').2);have haZ:a∈Z:=(by rw[eq_sub_of_add_eq hab];exact Z.sub_mem (x ⟨l,hl⟩).2 hbZ);have MH:a=0:=(by have h0:a∈Z⊓Mult3.cT (p:=p) (λj:Fin s=>u j.val):=U7.mpr ⟨haZ,ha⟩;rw[hZ,VS]at h0;exact h0);rw[MH,zero_add]at hab;have hli:LinearIndependent (ZMod p) (λl':Fin z=> ((x l':Z):Additive (VQ p G))):=hx.map' Z.subtype (Submodule.ker_subtype Z);apply hli.notMem_span_image (s:={l':Fin z | l'.val<l}) (x:=⟨l,hl⟩) (by simp);have h2:((x ⟨l,hl⟩:Z):Additive (VQ p G))∈ZQ (ZMod p) ((λl':Fin z=> ((x l':Z):Additive (VQ p G))) '' {l' | l'.val<l}):=hab▸hb;exact h2
lemma I8 [Finite G] {p m:ℕ} [Fact p.Prime] (hp:p.Prime)
    (hG:ZB G=p^m) {s:ℕ} (hs:2≤ s) (u:ℕ→G)
    (eO:cD (pN p G) u s) (hW:dQ (pN p G) u s=lcs G 1)
    (gP:∀ k<s,u k∉ZA (u '' ZH k)⊔cE p G)
    (Z:Submodule (ZMod p) (Additive (VQ p G)))
    (hZ:Z⊓Mult3.cT (p:=p) (λj:Fin s=>u j.val)=⊥)
    (r9:Z⊔Mult3.cT (p:=p) (λj:Fin s=>u j.val)=⊤)
    (x:Fin (finrank (ZMod p) Z)→Z) (hx:LinearIndependent (ZMod p) x):
    ∃ (d :aO) (X:Fin d.n→G) (r :ℕ→ℕ),d.s=s∧d.n≤ m∧∑ t,d.a t=m∧
      r 0=s+finrank (ZMod p) Z∧r 1=(a7 p s u (f9 p s u) 1).r∧aE p u d X r∧
      (∀ j<s,dE d X j=u j)∧
      (∀ l:Fin (finrank (ZMod p) Z),ZC (dH p G (dE d X (s+l.val)))=((x l:Z):Additive (VQ p G)))∧
      (∀ v< (a7 p s u (f9 p s u) 1).r,
        dE d X (s+finrank (ZMod p) Z+v)=(a7 p s u (f9 p s u) 1).x v):=by
  have nD:IsPGroup p G:=YK hG
  obtain ⟨y,hy⟩:∃ y:ℕ→G,∀ l (hl:l<finrank (ZMod p) Z),
      ZC (dH p G (y l))=((x ⟨l,hl⟩:Z):Additive (VQ p G)):=
    ⟨fun l=>if h:l<finrank (ZMod p) Z then
        og (ZW ((x ⟨l,h⟩:Z):Additive (VQ p G))) else 1,λl hl=>by
      dsimp only
      rw[dif_pos hl,w6,ofMul_toMul]⟩
  obtain ⟨vG,Q1⟩:=NG nD u gP Z hZ r9 (finrank (ZMod p) Z) rfl x hx y hy
  obtain ⟨d,X,r,oO,bZ,hsum,j_,jB,hS,abS,ada⟩:=C9 hp hG hs u eO hW (jP s (finrank (ZMod p) Z) u y) (λa ha=>l_ ha) (by show s≤ s+_; omega) vG Q1
  have QK:a7 p s u (jP s (finrank (ZMod p) Z) u y) 1=a7 p s u (f9 p s u) 1:=KM p s u (by omega) (λa ha=>by rw[l_ ha,nS p s u ha]) 0
  refine ⟨d,X,r,oO,bZ,hsum,j_,jB.trans (by rw[QK]),hS,λj hj=>?_,
    λl=>?_,λv hv=>?_⟩
  · rw[abS j (by show j<s+_; omega),l_ hj]
  · rw[abS (s+l.val) (by show s+l.val<s+_; have:=l.isLt; omega),sI];exact hy l.val l.isLt
  · rw[abS j (by show j<s+_; omega),l_ hj];rw[QK]at h;exact h
lemma oR [Finite G] {p m:ℕ} [Fact p.Prime] (hp:p.Prime)
    (hG:ZB G=p^m) (wL:lcs G 1≠⊥):
    2 ≤ bD G∧∃ u:ℕ→G,cD (pN p G) u (bD G)∧
      dQ (pN p G) u (bD G)=lcs G 1∧
      (∀ k<bD G,u k∉ZA (u '' ZH k)⊔cE p G)∧
      ∃ Z :Submodule (ZMod p) (Additive (VQ p G)),
        Z⊓Mult3.cT (p:=p) (λj:Fin (bD G)=>u j.val)=⊥∧
        Z⊔Mult3.cT (p:=p) (λj:Fin (bD G)=>u j.val)=⊤∧
        finrank (ZMod p) Z+bD G=ZV G∧
        finrank (ZMod p) (Mult3.gz (cP (p:=p) (G:=G))
          (Mult3.cT (p:=p) (λj:Fin (bD G)=>u j.val)))+bD G≤
          ZV G:=by
  have nD:IsPGroup p G:=YK hG
  have:Finite (VQ p G):=Zy _ cV
  have:Finite (Additive (VQ p G)):=inferInstance
  have:Yx (ZMod p) (Additive (VQ p G)):=inferInstance
  obtain ⟨bU,u,eO,hW,gP,dD⟩:=EY hp hG wL
  obtain ⟨Z,hZ⟩:=SU (Mult3.cT (p:=p) (λj:Fin (bD G)=>u j.val))
  have vW:ZF (λj:Fin (bD G)=>u j.val)=u '' ZH (bD G):=by ext w;constructor;(· rintro ⟨j,rfl⟩;exact ⟨j.val,j.isLt,rfl⟩);· rintro ⟨j,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩
  have aao:lcs G 1≤⁅ZA (ZF (λj:Fin (bD G)=>u j.val)),ZA (ZF (λj:Fin (bD G)=>u j.val))⁆⊔lcs G 2:=by rw[vW];exact dD
  obtain ⟨-,FN⟩:=Mult3.j5 (p:=p) nD (λj:Fin (bD G)=>u j.val) aao rfl
  have h:=V5 Z (Mult3.cT (p:=p) (λj:Fin (bD G)=>u j.val))
  rw[hZ.symm.inf_eq_bot,hZ.symm.sup_eq_top,finrank_bot,SY,FN]at h
  have hfr :finrank (ZMod p) (Additive (VQ p G))=ZV G:=Zd hp.two_le ((i8 (p:=p) (cE p G)).symm.trans (Nq nD))
  have GQ:=Mult3.vE (p:=p) nD (λj:Fin (bD G)=>u j.val) aao rfl
  refine ⟨bU,u,eO,hW,gP,Z,hZ.symm.inf_eq_bot,hZ.symm.sup_eq_top,?_,GQ⟩
  omega
end M3tFamily
section M3tFull
variable {p:ℕ}
lemma B6 [Fact p.Prime] (hp:p.Prime) {G:Type} [Group G] [Finite G]
    (hG:IsPGroup p G) {m s:ℕ} (u:Fin s→G) (Z:Submodule (ZMod p) (Additive (VQ p G)))
    (z0:ℕ) (y:ℕ→G)
    (F:{x:Fin (finrank (ZMod p) Z)→Z//LinearIndependent (ZMod p) x}→ cQ p m)
    (hF:∀ x,∃ (u':ℕ→G) (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ) (hS:aE p u' d X r) (bZ:d.n≤ m) (bU:2≤d.s) (hsum:∑ t,d.a t=m),hS.k6 hp m bZ bU hsum=F x∧2< (F x).1.1.val∧s≤aW (F x).1 0∧z0+finrank (ZMod p) Z≤aW (F x).1 0∧(∀ j:Fin s,dE d X j.val=u j)∧(∀ l:Fin (finrank (ZMod p) Z),ZC (dH p G (dE d X (z0+l.val)))=((x.1 l:Z):Additive (VQ p G)))∧∀ v<aW (F x).1 1,dE d X (aW (F x).1 0+v)=y v):
    Nat.card (ZMod p)^(finrank (ZMod p) Z*(finrank (ZMod p) Z - 1))≤
      ZB (ZF F)*ZB (ZMod p)^(finrank (ZMod p) Z*
        finrank (ZMod p) (Mult3.gz (cP (p:=p) (G:=G)) (Mult3.cT (p:=p) u))):=by
 have:NeZero p:=⟨hp.ne_zero⟩
 have:Finite (VQ p G):=Zy _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yx (ZMod p) (Additive (VQ p G)):=inferInstance
 have hpc:=Mult3.Jy (cP (p:=p) (G:=G)) Mult3.Bb (λj=>ZC (dH p G (u j))) Z
 refine hpc.trans (Za _ ?_)
 set R:=λx:{x:Fin (finrank (ZMod p) Z)→Z//LinearIndependent (ZMod p) x}=>Mult3.zO (cP (p:=p) (G:=G)) (λj=>ZC (dH p G (u j))) (λl=> (x.1 l:Additive (VQ p G))) with aeP
 have hRF:∀ x x',F x =F x'→R x =R x':=by
  intro x x' hxx;obtain ⟨u1,d1,X1,r1',Nl,adK,ad7,abQ,e1,h2a,Ot,hza,lT,hz1,Ep⟩:=hF x;obtain ⟨u2,d2,X2,r2',Mo,adt,adA,aae,e2, -, -, -,uj,hz2,IZ⟩:=hF x';rw[hxx]at e1 h2a Ot hza Ep;funext l j;show cP (p:=p) (G:=G) (ZC (dH p G (u j))) (x.1 l:Additive (VQ p G))= cP (p:=p) (G:=G) (ZC (dH p G (u j))) (x'.1 l:Additive (VQ p G));conv_lhs=>rw[← hz1 l, ← lT j]
  conv_rhs=>rw[← hz2 l, ← uj j]
  revert e1 e2 h2a Ot hza Ep IZ;generalize F x'=q;obtain ⟨D,B,C⟩:=q;intro e1 h2a Ot hza Ep e2 IZ;have jK:2<D.1.val:=h2a;have aeS:s≤aW D 0:= Ot;have aeU:z0+finrank (ZMod p) Z≤aW D 0:=hza;exact Aa hp hG Nl Mo adK ad7 abQ adt adA aae (D:=D) (B₁:=B) (B₂:=B) (C:=C) e1 e2 jK (λv hv=> (Ep v hv).trans (IZ v hv).symm) (by have:=j.isLt; omega) (by have:=l.isLt; omega)
 let g:ZF F→ZF R:=λyy=> ⟨R (XP yy.2),_,rfl⟩
 have hg:Zn g:=by rintro ⟨_,x,rfl⟩;refine ⟨⟨F x,x,rfl⟩,Zu ?_⟩;exact hRF _ _ (Ym (⟨x,rfl⟩:∃ x',F x'=F x))
 exact YO g hg
lemma wR {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0})
    (E:Set (cQ p m)) (A B:ℕ)
    (hT:∀ G∈T,∃ P⊆E,(∀ y∈P,d5 hp m G y)∧A≤P.ncard*B):
    (Yd (YF FiniteGrp.{0}) '' T).ncard*A≤
      E.ncard*B:=by
 classical
 rcases T.eq_empty_or_nonempty with hT0 | ⟨G0, -⟩
 · rw[hT0,Ob,Y3,R8];exact Zv _
 have:Nonempty FiniteGrp.{0}:=⟨G0⟩
 set Q:=Yd (YF FiniteGrp.{0}) '' T with aeO
 rcases Q.finite_or_infinite with O2 | hQi
 swap
 · rw[hQi.ncard,R8];exact Zv _
 have adz:∀ q∈Q,∃ G∈T,Yd (YF FiniteGrp.{0}) G=q:=λq hq=>hq
 choose! Gs aey aco using adz
 have hP:∀ q∈Q,∃ P⊆E,(∀ y∈P,d5 hp m (Gs q) y)∧A≤P.ncard*B:=λq hq=>hT (Gs q) (aey q hq)
 choose! Ps hPE KV hPA using hP
 set S:= O2.toFinset with hS
 set Pf:=λq=> (Zl (Ps q)).toFinset with hPf
 have Jr :∀ q∈S,∀ q'∈S,q≠q'→Disjoint (Pf q) (Pf q'):=by intro q hq q' hq' d6;rw[Rr];intro y hy H_;apply d6;have hq1:= O2.mem_toFinset.mp hq;have hq2:= O2.mem_toFinset.mp hq';obtain ⟨e⟩:=zE hp (KV q hq1 y ((Zl _).mem_toFinset.mp hy)) (KV q' hq2 y ((Zl _).mem_toFinset.mp H_));rw[← aco q hq1, ← aco q' hq2];exact Pt ⟨Wj (R7 e)⟩
 have jo:S.biUnion Pf⊆(Zl E).toFinset:=by intro y hy;obtain ⟨q,hq,hyq⟩:=Finset.mem_biUnion.mp hy;exact (Zl E).mem_toFinset.mpr (hPE q (O2.mem_toFinset.mp hq) ((Zl _).mem_toFinset.mp hyq))
 calc Q.ncard*A=∑ _q∈S,A:=by
       rw[Y5,smul_eq_mul,Yt _ O2]
   _≤∑ q∈S,(Pf q).card*B:=Z9 λq hq=>by rw[hPf];dsimp only;rw[← Yt _ (Zl _)];exact hPA q (O2.mem_toFinset.mp hq)
   _=(∑ q∈S,(Pf q).card)*B:=(Wi _ _ _).symm
   _=(S.biUnion Pf).card*B:=by rw[Finset.card_biUnion Jr]
   _≤(Zl E).toFinset.card*B:=Za _ (VB jo)
   _=E.ncard*B:=by rw[← Yt _ (Zl E)]
def AH {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (s k:ℕ):Set (cQ p m):={y | y.1.2.1.val=s∧∃ h2:2<y.1.1.val,y.2∈FQ hp T y.1 h2 k}
def l4 {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (k:ℕ) (D:a9 m):Set ((Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))×(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))):={y | ∃ h2:2<D.1.val,y∈FQ hp T D h2 k}
lemma aa5 {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (k:ℕ) (D:a9 m) (h2:2<D.1.val):l4 hp T k D =FQ hp T D h2 k:=by ext y;exact ⟨λ⟨_,h⟩=>h,λh=> ⟨h2,h⟩⟩
def qC (m s:ℕ):Finset (a9 m):=ZU.filter (λD:a9 m=>D.2.1.val=s)
lemma K8 {m s:ℕ} {D:a9 m}:D∈qC m s↔D.2.1.val=s:=by unfold qC;rw[ZI];exact ⟨λh=>h.2,λh=> ⟨Zb _,h⟩⟩
lemma Ih {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (s k:ℕ):
    AH (m:=m) hp T s k⊆ ⋃ D∈qC m s,
      (R9 D) '' l4 hp T k D:=by
 intro y hy
 obtain ⟨hs,h2,hy2⟩:=hy
 refine VJ.mpr ⟨y.1,K8.mpr hs,y.2,⟨h2,hy2⟩,rfl⟩
lemma El {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (s k:ℕ):(AH (m:=m) hp T s k).ncard≤∑ D∈qC m s,(l4 hp T k D).ncard:=by
 classical
 have A7:(⋃ D∈qC m s,(R9 D) '' l4 hp T k D).Finite:=Set.Finite.biUnion (Finset.finite_toSet _) (λD _=>Set.Finite.image _ (Zl (l4 hp T k D)));have h1:=Yk (Ih hp T s k) A7;have h2:=l6 (qC m s) (λD => (R9 D) '' l4 hp T k D);have h3:∀ D:a9 m,((R9 D:_→ cQ p m) '' l4 hp T k D).ncard≤(l4 hp T k D).ncard:=(λD =>Tm (Zl (l4 hp T k D)));exact h1.trans (h2.trans (Z9 λD _=>h3 D))
lemma Jt {m:ℕ} [Fact p.Prime] (hp:p.Prime) (T:Set FiniteGrp.{0})
    {G:FiniteGrp.{0}} (Qd:G∈T) (hG:ZB G=p^m) {s:ℕ} (hs:2≤ s)
    (kB:bD G=s) (u:ℕ→G) (eO:cD (pN p G) u s)
    (hW:dQ (pN p G) u s=lcs G 1)
    (gP:∀ k<s,u k∉ZA (u '' ZH k)⊔cE p G)
    (Z:Submodule (ZMod p) (Additive (VQ p G)))
    (hZ:Z⊓Mult3.cT (p:=p) (λj:Fin s=>u j.val)=⊥)
    (r9:Z⊔Mult3.cT (p:=p) (λj:Fin s=>u j.val)=⊤)
    (h3:∀ y:cQ p m,d5 hp m G y→2<y.1.1.val):
    ∃ P : Set (cQ p m),P⊆AH hp T s (finrank (ZMod p) (Mult3.gz
        (cP (p:=p) (G:=G)) (Mult3.cT (p:=p) (λj:Fin s=>u j.val))))∧
      (∀ y∈P,d5 hp m G y)∧
      p ^ (finrank (ZMod p) Z*(finrank (ZMod p) Z - 1))≤P.ncard*
        p ^(finrank (ZMod p) Z*finrank (ZMod p) (Mult3.gz (cP (p:=p) (G:=G))
          (Mult3.cT (p:=p) (λj:Fin s=>u j.val)))):=by
  have nD:IsPGroup p G:=YK hG
  choose d X r oO bZ hsum j_ jB hS hc hz hw using λx:{x:Fin (finrank (ZMod p) Z)→Z//LinearIndependent (ZMod p) x}=>I8 hp hG hs u eO hW gP Z hZ r9 x.1 x.2
  have bU:∀ x,2≤(d x).s:=λx =>by rw[oO x]; exact hs
  obtain ⟨F,hF⟩:∃ F:{x:Fin (finrank (ZMod p) Z)→Z//LinearIndependent (ZMod p) x}→ cQ p m,∀ x,F x =(hS x).k6 hp m (bZ x) (bU x) (hsum x):=⟨_,λx =>rfl⟩
  have w_:∀ x,d5 hp m G (F x):=λx => ⟨u,d x,X x,r x,hS x,bZ x,bU x,hsum x,(hF x).symm⟩
  have he:∀ x,(hS x).k6 hp m (bZ x) (bU x) (hsum x)=⟨(F x).1,((F x).2.1,(F x).2.2)⟩:=λx => (hF x).symm
  refine ⟨ZF F,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩;have h2:=h3 _ (w_ x);obtain ⟨-,c2, -⟩:=(hS x).kR hp (bZ x) (bU x) (hsum x) (he x);have cI:=(hS x).JZ hp T Qd nD (bZ x) (bU x) (hsum x) (he x) h2 (kB.trans ((oO x).symm.trans c2));have KO:(F x).1.2.1.val=s:= c2.symm.trans (oO x);rw[oO x]at cI;exact ⟨KO,h2,cI⟩
  · rintro _ ⟨x,rfl⟩;exact w_ x
  · rintro _ ⟨x,rfl⟩;rw[TP,Xt]at QN;exact QN
lemma Gk {m:ℕ} [Fact p.Prime] (hp:p.Prime) (T:Set FiniteGrp.{0})
    (s z k:ℕ) (hs:2≤ s)
    (hT:∀ G∈T,ZB G=p^m∧bD G=s∧(∀ y:cQ p m,d5 hp m G y→2<y.1.1.val)∧∃ u:ℕ→G,cD (pN p G) u s∧dQ (pN p G) u s=lcs G 1∧(∀ k<s,u k∉ZA (u '' ZH k)⊔cE p G)∧∃ Z:Submodule (ZMod p) (Additive (VQ p G)),Z⊓Mult3.cT (p:=p) (λj:Fin s=>u j.val)=⊥∧Z⊔Mult3.cT (p:=p) (λj:Fin s=>u j.val)=⊤∧finrank (ZMod p) Z=z∧finrank (ZMod p) (Mult3.gz (cP (p:=p) (G:=G)) (Mult3.cT (p:=p) (λj:Fin s=>u j.val)))=k):
    (Quotient.mk (YF FiniteGrp.{0}) '' T).ncard*
        p^(z*(z - 1))≤
      (∑ D∈qC m s,(l4 hp T k D).ncard)*p^(z*k):=by
  refine (wR hp T (AH hp T s k) _ _ λG hG=>?_).trans (Za _ (El hp T s k))
  obtain ⟨dS,kB,h3,u,eO,hW,gP,Z,hZ,r9,hzz,hkk⟩:=hT G hG
  obtain ⟨P,hPE,KV,hPA⟩:=Jt hp T hG dS hs kB u eO hW gP Z hZ r9 h3
  rw[hzz,hkk]at hPA
  rw[hkk]at hPE
  exact ⟨P,hPE,KV,hPA⟩
end M3tFull
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
open Module CategoryTheory
section M3CB
def kV (m r1 r2 s m2 m3 r3 z k:ℕ):Set FiniteGrp.{0}:=
  {G | G∈fF m r1 r2 s 0 m2 m3 r3∧
    ∃ u:ℕ→G,cD (pN 2 G) u s∧dQ (pN 2 G) u s=lcs G 1∧(∀ i<s,u i∉ZA (u '' ZH i)⊔cE 2 G)∧∃ Z:Submodule (ZMod 2) (Additive (VQ 2 G)),Z⊓Mult3.cT (p:=2) (λj:Fin s=>u j.val)=⊥∧Z⊔Mult3.cT (p:=2) (λj:Fin s=>u j.val)=⊤∧finrank (ZMod 2) Z=z∧finrank (ZMod 2) (Mult3.gz (cP (p:=2) (G:=G)) (Mult3.cT (p:=2) (λj:Fin s=>u j.val)))=k}
variable {m r1 r2 s m2 m3 r3:ℕ}
lemma Mj {lam:ℕ} {G:FiniteGrp.{0}} (hG:G∈fF m r1 r2 s lam m2 m3 r3):lcs G 1≠⊥:=by intro h;apply hG.2.1;rw[eq_bot_iff, ← h];exact bC (by norm_num)
lemma ab4 {lam:ℕ} {G:FiniteGrp.{0}} (hG:G∈fF m r1 r2 s lam m2 m3 r3):2≤ s:=by have h:=(oR Ze hG.1 (Mj hG)).1;rwa[((jc G).mp hG).2.2.2.2.2.1]at h
lemma M7 (z:ℕ):((z*(z - 1):ℕ):ℝ)=(z:ℝ)^2 - z:=by rcases z with (_ | n);(· simp);· rw[XI];push_cast;ring
lemma abA {x P E:ℝ} {u v:ℕ} (h:x*2^u≤P*(2:ℝ)^E*2^v):x≤P*(2:ℝ)^(E+v - u):=by
 rw [Real.rpow_sub (by norm_num:(0:ℝ)<2),Vw (by norm_num:(0:ℝ)<2),
   Wl,Wl, ← mul_div_assoc,le_div_iff₀ (by positivity),
   ← UQ]
 exact h
lemma aac:
    (f7 m r1 r2 s 0 m2 m3 r3).ncard≤∑ k∈ZM (r1 - s+1),
      (Yd (isIsomorphicSetoid FiniteGrp.{0}) ''
        kV m r1 r2 s m2 m3 r3 (r1 - s) k).ncard:=by
 classical
 have jo:f7 m r1 r2 s 0 m2 m3 r3⊆ ⋃ k∈ZM (r1 - s+1),Yd (isIsomorphicSetoid FiniteGrp.{0}) '' kV m r1 r2 s m2 m3 r3 (r1 - s) k:=by
  rintro _ ⟨G,hG,rfl⟩;have cI:=(jc G).mp hG;have hsG:bD G=s:= cI.2.2.2.2.2.1;have jB:ZV G=r1:= cI.2.2.2.1;obtain ⟨-,u,eO,hW,gP,Z,hZ,r9,hZr,GQ⟩:= oR Ze hG.1 (Mj hG);rw[hsG]at eO hW gP hZ r9 hZr GQ
  exact VJ.2 ⟨_,Zt.2 (by omega),G,
    ⟨hG,u,eO,hW,gP,Z,hZ,r9,by omega,rfl⟩,rfl⟩
 have A7:(⋃ k∈ZM (r1 - s+1),Yd (isIsomorphicSetoid FiniteGrp.{0}) '' kV m r1 r2 s m2 m3 r3 (r1 - s) k).Finite:=s7.subset (Set.iUnion₂_subset λk _=>Uw (λG hG=>hG.1))
 exact (Yk jo A7).trans (rG _ _)
lemma Q0 {lam:ℕ} {G:FiniteGrp.{0}} (hG:G∈fF m r1 r2 s lam m2 m3 r3) (y:cQ 2 m) (hy:d5 Ze m G y):2<y.1.1.val:=by obtain ⟨D,B,C⟩:=y;have h:=(wX hG hy).1;show 2<D.1.val;omega
lemma aan {z k b2:ℕ} (bU:2≤ s) (hz:z+s=r1) (hk:k+s≤ r1)
    (kB:s≤ r1) (aa_:r2≤ s.choose 2) (Np:m3≤ m2)
    (FJ:∀ β∈m5 s m2 m3,ow r1 r2 s m2 m3 β≤ow r1 r2 s m2 m3 b2):
    ((Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        kV m r1 r2 s m2 m3 r3 z k).ncard:ℝ)≤
      (Fintype.card (a9 m):ℝ)*2^kC r1 r2 r3 0 m2 m3*
        (((min (m2 - m3) m3:ℕ):ℝ)+1)*
        (2 :ℝ)^(ow r1 r2 s m2 m3 b2+((r1+z:ℕ):ℝ) - (z:ℝ)^2+
          (k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2)):=by
 classical
 have GQ:k≤ r1:=by omega
 have C7:=Gk Ze (kV m r1 r2 s m2 m3 r3 z k) s z k bU (λG hG=> ⟨hG.1.1,((jc G).mp hG.1).2.2.2.2.2.1,Q0 hG.1,hG.2⟩)
 obtain ⟨S,DH⟩:∃ S:ℕ,S=∑ β∈m5 s m2 m3,pU r1 r2 s m2 m3 β:=⟨_,rfl⟩
 have hD:∀ D∈qC m s,
     (l4 Ze (kV m r1 r2 s m2 m3 r3 z k) k D).ncard*2^(s*k*r2)≤
       2^kC r1 r2 r3 0 m2 m3*(2^r1*2^(k*(r1 - k)))*S:=by
  intro D hD
  rcases (l4 Ze (kV m r1 r2 s m2 m3 r3 z k) k D).eq_empty_or_nonempty
    with he | ⟨y,h2,hyB, -⟩
  · rw[he,Y3,zero_mul];exact Zv _
  obtain ⟨G,Qd,C,hc⟩:=hyB
  have hDc:D∈lV m r1 r2 s 0 m2 m3 r3:=tQ.2 ⟨K8.1 hD,G,Qd.1,(y.1,C),hc⟩
  have h3:D.1.val=3:=(lZ hDc).1
  obtain ⟨jB,rE, -,hsD, -, -,Dv,aeD⟩:=Bq hDc h2
  have hpw:=JJ hDc
  rw[aa5 _ _ _ _ h2]
  have h:=CY Ze (kV m r1 r2 s m2 m3 r3 z k) D h2 h3 k
  rw[Dv,aeD,jB,rE,hpw]at h
  simp only[hsD]at h
  refine h.trans (WT ?_)
  rw[DH,Wi]
  rfl
 have hsum:∑ D∈qC m s,
     (l4 Ze (kV m r1 r2 s m2 m3 r3 z k) k D).ncard*2^(s*k*r2)≤
       Zq (a9 m)*(2^kC r1 r2 r3 0 m2 m3*(2^r1*2^(k*(r1 - k)))*S):=by
  refine (Z9 hD).trans ?_
  rw[Y5,smul_eq_mul]
  exact Za _ (Finset.card_le_univ _)
 have Z_ :(Yd (isIsomorphicSetoid FiniteGrp.{0}) ''
       kV m r1 r2 s m2 m3 r3 z k).ncard*2^(z*(z - 1))*2^(s*k*r2)≤
     Zq (a9 m)*(2^kC r1 r2 r3 0 m2 m3*(2^r1*2^(k*(r1 - k)))*S)*
       2^(z*k):=by
  calc _ ≤(∑ D∈qC m s,(l4 Ze (kV m r1 r2 s m2 m3 r3 z k) k D).ncard)*
        2^(z*k)*2^(s*k*r2):=Za _ C7
    _ = (∑ D∈qC m s,(l4 Ze (kV m r1 r2 s m2 m3 r3 z k) k D).ncard*
        2^(s*k*r2))*2^(z*k):=by rw[← Wi]; ring
    _≤_:=Za _ hsum
 have hS:(S:ℝ)≤(((min (m2 - m3) m3:ℕ):ℝ)+1)*(2:ℝ)^(ow r1 r2 s m2 m3 b2):=by rw[DH,Nat.cast_sum];refine F8 (IT s m2 m3) (λβ=> (pU r1 r2 s m2 m3 β:ℝ)) (λβ=>ow r1 r2 s m2 m3 β) b2 (λβ hβ=>?_) FJ;obtain ⟨hβa, -⟩:=Fh.mp hβ;exact WT (KG kB aa_ Np (le_min_iff.mp hβa).1 (le_min_iff.mp hβa).2)
 have h1:((Yd (isIsomorphicSetoid FiniteGrp.{0}) ''
       kV m r1 r2 s m2 m3 r3 z k).ncard:ℝ)*2^(z*(z - 1))*2^(s*k*r2)≤
     (Zq (a9 m):ℝ)*(2^kC r1 r2 r3 0 m2 m3*
       (2^r1*2^(k*(r1 - k)))*(S:ℝ))*2^(z*k):=by
  exact_mod_cast Z_
 have ado :((Yd (isIsomorphicSetoid FiniteGrp.{0}) ''
       kV m r1 r2 s m2 m3 r3 z k).ncard:ℝ)*2^(z*(z - 1)+s*k*r2)≤
     ((Zq (a9 m):ℝ)*2^kC r1 r2 r3 0 m2 m3*
       (((min (m2 - m3) m3:ℕ):ℝ)+1))*(2:ℝ)^(ow r1 r2 s m2 m3 b2)*
         2^(r1+k*(r1 - k)+z*k):=by
  calc _ = ((Yd (isIsomorphicSetoid FiniteGrp.{0}) ''
        kV m r1 r2 s m2 m3 r3 z k).ncard:ℝ)*2^(z*(z - 1))*2^(s*k*r2):=by
        ring
    _≤_:=h1
    _ ≤ (Zq (a9 m):ℝ)*(2^kC r1 r2 r3 0 m2 m3*
        (2 ^r1*2^(k*(r1 - k)))*((((min (m2 - m3) m3:ℕ):ℝ)+1)*
          (2:ℝ)^(ow r1 r2 s m2 m3 b2)))*2^(z*k):=by gcongr
    _=_:=by rw[Xh,Xh]; ring
 refine (abA ado).trans (WT ?_)
 have hzr :(z:ℝ)+s=r1:=by exact_mod_cast hz
 have e1:((z*(z - 1)+s*k*r2:ℕ):ℝ)=(z:ℝ)^2 - z+s*k*r2:=by rw[Nat.cast_add,M7];push_cast;try ring
 have e2:((r1+k*(r1 - k)+z*k:ℕ):ℝ)=r1+k*(r1 - k)+z*k:=by push_cast[UN GQ];try ring
 rw[e1,e2]
 congr 2
 push_cast
 linear_combination (k:ℝ)*hzr
lemma m3cB_H2:
  ∃ C : ℝ, ∀ m r1 r2 s s1 m2 m3 r3:ℕ,∀ S:Set FiniteGrp.{0},
    S = {G :FiniteGrp.{0} | ZB G=2^m∧
        (⊤:Subgroup G).lowerCentralSeries 2≠⊥∧
        (⊤:Subgroup G).lowerCentralSeries 3=⊥∧
        ZV G=r1∧
        Group.rank ((⊤:Subgroup G).lowerCentralSeries 1⧸((⊤:Subgroup G).lowerCentralSeries 2).subgroupOf ((⊤:Subgroup G).lowerCentralSeries 1))=r2∧
        sInf {k | ∃ H:Subgroup G,(⊤:Subgroup G).lowerCentralSeries 1=
          ⁅H,H⁆⊔(⊤:Subgroup G).lowerCentralSeries 2∧ZV H=k}=s∧
        ((⊤:Subgroup G).lowerCentralSeries 1).index =2^s1∧
        ZB ((⊤:Subgroup G).lowerCentralSeries 1)=2^m2∧
        ZB ((⊤:Subgroup G).lowerCentralSeries 2)=2^m3∧
        ZV ((⊤:Subgroup G).lowerCentralSeries 2)=r3}→
    s1=r1→(s - 1).choose 2≤ r2→ S.Nonempty→
    ∃ b2 k:ℕ,m3≤ s*b2∧b2≤ m2 - m3∧b2≤ m3∧k≤ r1 - s∧
      Real.logb 2 ((Yd (isIsomorphicSetoid FiniteGrp.{0}) '' S).ncard:ℝ)≤
        C*(m:ℝ)*((YZ 2 m:ℝ)+1)+
        ((r1*m2+(r1 - 1)*(s1 - r1)+(r2*m3+(r2 - 1)*(m2 - m3 - r2))+(r3 - 1)*(m3 - r3):ℕ):ℝ)+
        (((r1.choose 2:ℝ) - r2)*m2+(b2:ℝ)*((s:ℝ)*((r2:ℝ)+m3 - b2+1) - ((r1 - s).choose 2:ℝ))) -
        ((r1 - s:ℕ):ℝ)^2+(k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2):=by
  obtain ⟨C0,hC0⟩:=abW
  refine ⟨C0+1+3,λm r1 r2 s s1 m2 m3 r3 S hS Qj _ d6=>?_⟩
  have ach:S= fF m r1 r2 s 0 m2 m3 r3:=by rw[hS,Qj,fF,T8]
  have Mz:(fF m r1 r2 s 0 m2 m3 r3).Nonempty:=by rw[← ach];exact d6
  obtain ⟨hm,kB,aa_,Np, -,abe,hN⟩:=Qw ac4 Mz
  have bU:2≤ s:=ab4 Mz.some_mem
  obtain ⟨b2,uL,FJ⟩:=Vt (m5 s m2 m3) (λβ=>ow r1 r2 s m2 m3 β) abe
  obtain ⟨ab_,aez⟩:=Fh.mp uL
  obtain ⟨k0,Bv,ac8⟩:=Vt (ZM (r1 - s+1)) (λk:ℕ=> (k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2)) ⟨0,Zt.2 (by omega)⟩
  have aee:k0≤ r1 - s:=by rw[Zt]at Bv;omega
  refine ⟨b2,k0,aez,(le_min_iff.mp ab_).1,(le_min_iff.mp ab_).2,aee,?_⟩
  have aeX:=CZ Mz.some_mem
  set P:ℝ:=(Zq (a9 m):ℝ)*2^kC r1 r2 r3 0 m2 m3*(((min (m2 - m3) m3:ℕ):ℝ)+1) with hP
  set Ψ:ℕ→ℝ:=λk=>ow r1 r2 s m2 m3 b2+((r1+(r1 - s):ℕ):ℝ) - ((r1 - s:ℕ):ℝ)^2+(k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2) with hΨ
  have hP0:0≤P:=by rw[hP];positivity
  have oQ :∀ k∈ZM (r1 - s+1),
      ((Yd (isIsomorphicSetoid FiniteGrp.{0}) ''
        kV m r1 r2 s m2 m3 r3 (r1 - s) k).ncard:ℝ)≤P*(2:ℝ)^(Ψ k0):=by
   intro k hk
   have lK:k≤ r1 - s:=by rw[Zt]at hk;omega
   have h:=aan (m:=m) (r3:=r3) (b2:=b2) bU (by omega:r1 - s+s=r1) (by omega:k+s≤ r1) kB aa_ Np FJ
   have O4:(k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2)≤(k0:ℝ)*(2*(r1:ℝ) - s - k0 - (s:ℝ)*r2):=ac8 k hk
   have o6:(2:ℝ)^(Ψ k)≤(2:ℝ)^(Ψ k0):=by apply Wm (by norm_num);simp only[hΨ];linarith[O4]
   calc _ ≤P*(2:ℝ)^(Ψ k):=by
         rw[hP]
         exact h
     _≤P*(2:ℝ)^(Ψ k0):=mul_le_mul_of_nonneg_left o6 hP0
  have hsum:((f7 m r1 r2 s 0 m2 m3 r3).ncard:ℝ)≤
      ∑ k∈ZM (r1 - s+1),((Yd (isIsomorphicSetoid FiniteGrp.{0}) ''
        kV m r1 r2 s m2 m3 r3 (r1 - s) k).ncard:ℝ):=by
   exact_mod_cast (aac (m:=m) (r1:=r1) (r2:=r2) (s:=s) (m2:=m2) (m3:=m3) (r3:=r3))
  have aae:((f7 m r1 r2 s 0 m2 m3 r3).ncard:ℝ)≤((r1 - s+1:ℕ):ℝ)*(P*(2:ℝ)^(Ψ k0)):=by refine hsum.trans ((Z9 oQ).trans (WT ?_));rw[Y5,Xf,nsmul_eq_mul]
  have hz2:((r1 - s+1:ℕ):ℝ)≤(2:ℝ)^((YZ 2 m:ℝ)+1):=by have h':m<2^(YZ 2 m+1):=V6 (by norm_num) m;have h'':r1 - s+1≤2^(YZ 2 m+1):=(by omega);have e:(2:ℝ)^((YZ 2 m:ℝ)+1)=(2:ℝ)^(YZ 2 m+1):=(by rw[← Wl,Nat.cast_add,Rz]);rw[e];exact_mod_cast h''
  have acn:((f7 m r1 r2 s 0 m2 m3 r3).ncard:ℝ)≤
      (Zq (a9 m):ℝ)*2^kC r1 r2 r3 0 m2 m3*
        ((((min (m2 - m3) m3:ℕ):ℝ)+1)*(2:ℝ)^(Ψ k0+((YZ 2 m:ℝ)+1))):=by
   refine aae.trans ?_
   calc ((r1 - s+1:ℕ):ℝ)*(P*(2:ℝ)^(Ψ k0))
       ≤(2:ℝ)^((YZ 2 m:ℝ)+1)*(P*(2:ℝ)^(Ψ k0)):=mul_le_mul_of_nonneg_right hz2 (mul_nonneg hP0 (Real.rpow_nonneg (by norm_num) _))
     _=_:=by rw[Vw (by norm_num) (Ψ k0) ((YZ 2 m:ℝ)+1),hP];ring
  have bZ:min (m2 - m3) m3≤ m:=by omega
  have A7:=QW hC0 hm bZ hN acn
  have hm':(1:ℝ)≤ m:=by exact_mod_cast hm
  have zL:(0:ℝ)≤(YZ 2 m:ℝ):= Om _
  have hrz:((r1+(r1 - s):ℕ):ℝ)≤2*(m:ℝ):=by have:r1+(r1 - s)≤2*m:=(by omega);exact_mod_cast this
  have key:((r1+(r1 - s):ℕ):ℝ)+((YZ 2 m:ℝ)+1)≤3*(m:ℝ)*((YZ 2 m:ℝ)+1):=by
   nlinarith[mul_nonneg (by linarith:(0:ℝ)≤ m) zL,
     mul_nonneg (sub_nonneg.mpr hm') (by linarith:(0:ℝ)≤(YZ 2 m:ℝ)+1)]
  simp only[hΨ]at A7
  have aaY :OM 2 ((f7 m r1 r2 s 0 m2 m3 r3).ncard:ℝ)≤
      (C0 +1+3)*(m:ℝ)*((YZ 2 m:ℝ)+1)+(kC r1 r2 r3 0 m2 m3:ℝ)+
        ow r1 r2 s m2 m3 b2 - ((r1 - s:ℕ):ℝ)^2+
          (k0:ℝ)*(2*(r1:ℝ) - s - k0 - (s:ℝ)*r2):=by
   linarith[A7,key]
  have e1:f7 m r1 r2 s 0 m2 m3 r3=Yd (isIsomorphicSetoid FiniteGrp.{0}) '' S:=by unfold f7;rw[ach]
  rw[e1]at aaY
  rw[Qj,Nat.sub_self]
  unfold kC ow at aaY
  exact aaY
end M3CB
end OMA.SimsLite
theorem OMA.solution:OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1.H2:= OMA.SimsLite.m3cB_H2
