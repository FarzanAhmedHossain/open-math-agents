import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1
import Mathlib
-- MULT3 (Li-Qiao Prop 13.1-13.2, class 3, delta = 0): the H2Dev library closure in one file; comments
-- stripped, unused declarations pruned, local names shortened (Q*), Mathlib aliases (Z*), whitespace compacted.
open Subgroup renaming closure → ZA, subset_closure → ZD, closure_le → ZE, mem_sup_left → ZL, mem_sup_right → ZO, mem_top → ZQ, mem_subgroupOf → ZU, closure_mono → ZW, mem_comap → Zd, mem_map → Zp, card_mul_index → Zq, commutator_mem_commutator → Zv, commutator_le → YC, card_subgroup_dvd_card → YH, card_le_of_le → YK, zpowers → YY, eq_of_le_of_card_ge → YZ, nilpotent_iff_lowerCentralSeries → Yk, one_mem → Ym, card_top → Yq, mul_mem → Yw, commutator_mono → XK, subgroupOfEquivOfLe → XQ, card_eq_card_quotient_mul_card_subgroup → Xj, mem_zpowers → Xn, pow_mem → X4, closure_univ → WJ, mem_bot → WV, index_comap_of_surjective → Ww, card_dvd_of_le → W0, list_prod_mem → W8, card_bot → VA, mul_mem_cancel_right → VO, mul_mem_sup → VR, mem_zpowers_iff → Vz, mem_map_of_mem → V9, comap_map_eq → UN, coe_subtype → Ue, closure_eq → Uv, zpowers_le → Uw, index_ne_zero_of_finite → TZ, relIndex_mul_index → SP, card_le_card_group → SX, commutator_comm → S5, map_commutator → RA, subgroupOf_inj → RB, closure_empty → RM, closure_union → RQ, rank_congr → R6, zpow_mem → PN, inv_mem → Pd, mem_sup → Pt, mem_inf → Py
open Nat renaming card → ZB, prime_two → ZM, mul_le_mul_right → Za, pow_right_injective → Zj, pow_le_pow_right → Zk, mul_le_mul → Zt, zero_le → Z5, card_le_card_of_injective → Z7, card_congr → Z9, card_eq_fintype_card → YD, eq_of_mul_eq_mul_right → YF, card_le_card_of_surjective → YV, log → Yf, add_sub_cancel_left → Yj, eq_zero_or_pos → Yl, dvd_prime_pow → Yr, card_pos → XJ, add_sub_cancel → XO, zero_add → XP, pow_le_pow_left → XX, lt_or_ge → Xc, le_succ → Xd, card_zmod → Xf, lt_succ_self → Xh, Prime → Xi, pos_of_ne_zero → Xl, eq_of_mul_eq_mul_left → Xr, not_lt_zero → Xt, card_fin → Xx, card_fun → Xz, card_coe_set_eq → WB, mod_eq_of_lt → WD, pow_dvd_pow_iff_le_right → WS, sInf_le → Wi, sInf_mem → Wt, card_prod → W2, div_add_mod → W7, cast_nonneg → VB, lt_succ_of_le → VL, add_sub_of_le → VN, div_lt_iff_lt_mul → VT, mod_lt → VY, le_add_right → VZ, add_lt_add_left → Vm, mul_le_mul_left → Vq, cast_sub → Vv, sub_add_cancel → V6, lt_pow_succ_log_self → UL, strong_induction_on → UQ, cast_smul_eq_nsmul → Uk, sub_zero → Um, choose_succ_succ' → TA, choose_one_right → TQ, bijective_iff_surjective_and_card → Te, add_le_add_left → Tj, add_zero → SU, le_induction → Sd, findGreatest → Sl, sub_le → RV, le_of_mul_le_mul_right → Rb, exists_eq_add_of_le → PL, cast_one → PO, zero_mul → Pa, findGreatest_spec → Pe, card_pi → P7, div_mul_cancel → OP, gcd_eq_gcd_ab → OV, lt_succ_of_lt → OW, card_zpowers → Oj
open Additive renaming ofMul → ZC, toMul → ZK
open Set renaming range → ZF, Iio → ZI, toFinite → Zr, ncard_le_ncard_of_injOn → YL, ncard_le_ncard → YW, ncard_eq_toFinset_card → Yy, mem_Iio → Y3, ncard_empty → Y8, ncard_coe_finset → Xy, InjOn → WT, range_comp → Wh, univ → W5, mem_singleton_iff → VS, singleton_subset_iff → UK, mem_empty_iff_false → UR, mem_setOf_eq → UU, mem_iUnion₂ → U6, mem_insert_of_mem → U8, image_mono → TI, ncard_union_le → SF, mem_range_self → SG, mem_singleton → SM, mem_insert → RW, image_univ → RZ, mem_univ → PZ, mem_Ici → P5, mem_insert_iff → OO, ncard_image_le → OT, finite_range → Oq, mk_mem_prod → O1
open QuotientGroup renaming mk' → ZG, mk_surjective → Z1, mk → YB, mk'_surjective → YP, eq_one_iff → Yb, ker_mk' → Yc, mk'_apply → Yh, quotientKerEquivOfSurjective → Xw, eq → W6, mk_pow → VE
open Abelianization renaming of → ZH, lift → YU, ker_of → X6, hom_ext → SK
open Finset renaming mem_filter → ZJ, range → ZT, univ → Zb, mem_univ → Ze, mem_range → Zz, sum_congr → Z6, sum_le_sum → YS, mem_coe → Yt, card_univ → Y9, sum_const → XB, prod_pow_eq_pow_sum → XG, card_image_of_injective → XM, mem_product → XN, card_sdiff_add_card_eq_card → Xg, sum_filter → Xo, card_range → Xp, induction_on → X5, mem_of_mem_erase → X7, mem_image → X8, mem_sdiff → X9, ne_of_mem_erase → WE, sum_add_distrib → WG, filter_eq_empty_iff → WX, mem_erase → Wg, exists_max_image → W3, card_eq_sum_card_fiberwise → W9, coe_univ → Vd, card_le_card → Vf, range_orderEmbOfFin → Vk, coe_insert → V5, mem_image_of_mem → UF, mul_prod_erase → Ud, card_image_le → Uz, prod_le_prod' → U3, sum_eq_single → U4, card_filter_add_card_filter_not → U5, prod_congr → Tv, sum_insert → Tx, mem_sigma → SH, coe_image → SJ, card_pos → SY, sum_mul → S6, card_insert_eq_ite → RG, set_biUnion_insert → RH, card_erase_of_mem → RK, exists_min_image → RY, sum_sub_distrib → Rr, card_filter_le → Rz, disjoint_left → PI, card_eq_zero → PV, filter_congr → PX, card_filter → Pk, Ico → Pw, mem_insert → P6, card_sigma → P8, card_empty → OE, sum_apply → OI, sum_empty → OM, sum_comm → OQ, mul_sum → OX, mem_Ico → Oa, le_sup → Ol
open Group renaming rank → ZP, IsNilpotent → XR, rank_spec → Sj
open QuotientAddGroup renaming mk → ZR, mk_surjective → Uh, eq → Ow, lift → Ox, mk_zero → Oy, mk_add → Oz, mk_zsmul → O0
open Submodule renaming span → ZS, subset_span → Z3, span_le → YJ, finrank_sup_add_finrank_inf_eq → Yp, mem_top → XE, zero_mem → XV, mem_map → Xk, mem_bot → WL, mem_inf → WM, mem_map_of_mem → Wj, exists_isCompl → Wm, finrank_add_eq_of_isCompl → Wn, smul_mem → Vg, mem_sup → TU, map_subtype_top → SZ, map_eq_top_iff → Sm, mem_sup_left → RI, finrank_le → Rd, map_span → R5, add_mem → R8, neg_mem → R9, map → OH
open List renaming ofFn → ZV, mem_ofFn' → XH, prod_eq_one → WC, map_ofFn → UG, ofFn_succ → TD, prod_cons → RO, ofFn_zero → RP, ofFn_injective → P9, prod_append → OY, prod_ofFn → Ov
open CategoryTheory renaming isIsomorphicSetoid → Zi
open Finite renaming of_surjective → Zl, of_injective → YM, equivFin → WI, of_equiv → Sb
open MonoidHom renaming mem_ker → Zm, flip_apply → YG, comp_apply → Y5, mul_apply → XF, eq_of_eqOn_dense → XZ, map_closure → Xb, mk' → Wl, mem_range → Uq, one_apply → Ur, fst → Se, snd → Sh, comap_ker → Rk
open Subtype renaming ext → Zn, val → Y0
open Multiplicative renaming ofAdd → Zo, toAdd → UA
open Function renaming Surjective → Zu, Injective → Zw, Bijective → TB, comp_def → TW
open Fintype renaming card → Zy, card_fin → Z4, card_coe → Wd, card_sigma → TN, sum_sigma → Tf, card_prod → Tk, ofFinite → SD, card_le_of_injective → SO, card_subtype → R4, card_pi → OL
open IsPGroup renaming of_card → Z8
open Module renaming natCard_eq_pow_finrank → YO, Finite → Yv, finrank → WU, finBasisOfFinrankEq → WZ, finrank_fin_fun → VF
open Fin renaming ext → YQ, sum_univ_eq_sum_range → XL, lt_def → XS, sum_univ_three → V8, succ_lt_succ_iff → TJ, cast → TP, le_def → T7, val → SN, castLE → Rg, sum_univ_castSucc → Ph, sum_univ_zero → OZ, coe_castSucc → Om, not_lt_zero → Ou
open Classical renaming choose_spec → Yo, choose → XT, epsilon_spec → RD, epsilon → PH
open DFunLike renaming coe_injective → Yx
open MulEquiv renaming symm_apply_apply → Yz, ofBijective → Rm, toGrpIso → PY
open Pi renaming single → Y4, add_apply → V0, basisFun → UJ, single_apply → U9, smul_apply → T9, sub_apply → Sa, basisFun_apply → Oo
open Quotient renaming mk → Y6, sound → OF
open Or renaming inl → XD, inr → XU
open SetLike renaming mem_coe → Xm, coe_injective → WR
open Real renaming rpow_natCast → Xv, rpow_le_rpow_of_exponent_le → VK, rpow_add → UH, rpow_sub → Ru, logb → R7
open LinearMap renaming ker → WH, mem_ker → WK, add_apply → Wf, smul_apply → Rh, mem_range → Rw, range → Pz, mk₂ → OJ
open CategoryTheory.InducedCategory renaming isoMk → VJ
open LinearEquiv renaming finrank_map_eq → Vc, range → Ro
open Prod renaming fst → Ve, ext → Vw, mk → SI, snd → Pq
open AddCommGroup renaming zmodModule → Vi
open Iff renaming rfl → Vt
open SubgroupClass renaming coe_pow → V7
open Equiv renaming symm_apply_apply → UZ, range_eq_univ → TK, ofBijective → T8, apply_symm_apply → Ry
open And renaming intro → TY
open Subgroup.Normal renaming conj_mem → Tm
open Nat.Prime renaming coprime_iff_not_dvd → Tn
open Module.Free renaming of_divisionRing → Tu
open AddSubgroup renaming toZModSubmodule → Tw
open Set.Finite renaming mem_toFinset → Sz
open Subgroup.NormalizerCondition renaming normal_of_coatom → RJ
open OneMemClass renaming coe_one → RU
open Composition renaming blocks → Ra
open AddMonoidHom renaming mk' → Rq
open ZMod renaming natCast_zmod_val → PS
open RingHom renaming id_apply → OC
open Matrix renaming mulVec_add → OD
open Int renaming emod_lt_of_pos → ON, emod_nonneg → Ot
alias YA:=le_sup_right
alias YI:=le_rfl
alias YN:=map_mul
alias Yd:=map_commutatorElement
alias Yn:=eq_top_iff
alias Y7:=pow_pos
alias XC:=pow_zero
alias XI:=pow_add
alias Xq:=pow_succ
alias WA:=map_inv
alias WO:=map_one
alias WP:=pow_mul
alias Wa:=commutator_def
alias Wb:=mul_right_cancel
alias Wq:=le_sup_left
alias Wr:=zpow_natCast
alias Ws:=one_mul
alias Wz:=le_trans
alias VG:=le_of_eq
alias Vh:=pow_succ'
alias Vr:=lt_of_le_of_lt
alias UB:=mul_assoc
alias UC:=lt_trichotomy
alias UE:=le_refl
alias UO:=sup_le_sup_left
alias Uj:=mul_one
alias Ut:=lt_irrefl
alias U7:=lt_trans
alias TE:=eq_inv_of_mul_eq_one_left
alias TV:=finrank_top
alias Ty:=zpow_mul
alias Tz:=pow_card_eq_one'
alias S7:=mul_inv_eq_one
alias S8:=pow_ne_zero
alias S9:=inv_mul_cancel_right
alias Ri:=map_list_prod
alias Rj:=coe_basisOfTopLeSpanOfCardEqFinrank
alias OU:=mul_pow
alias Ob:=zpow_add
alias Oc:=zpow_mem
alias Od:=inv_mul_cancel
alias Oe:=top_sup_eq
alias Oi:=add_dotProduct
alias Os:=mul_le_mul_of_nonneg_left
namespace OMA.SimsLite
universe u v
section NF
variable {G:Type u} [Group G] {H:Type v} [Group H]
def nf:List G→(ℕ→ℕ)→G
  | [],_=>1
  | b::l,e=>nf l (λk=>e (k+1))*b^(e 0)
@[simp] lemma afG (e:ℕ→ℕ):nf ([]:List G) e=1:=rfl
@[simp] lemma afE (b:G) (l:List G) (e:ℕ→ℕ):nf (b::l) e=nf l (λk=>e (k+1))*b^(e 0):=rfl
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
lemma Ml (n:ℕ):lcs D (n+1)=⁅(⊤:Subgroup D),lcs D n⁆:=by rw[lcs_succ,S5]
lemma a9 {a b:ℕ} (h:a≤b):lcs D b≤lcs D a:=Subgroup.lowerCentralSeries_antitone (⊤:Subgroup D) h
lemma a8 {n:ℕ} {x:D} (hx:x∈lcs D n) (g:D):⁅x,g⁆∈lcs D (n+1):=by rw[lcs_succ];exact Zv hx (ZQ g)
lemma bD {n:ℕ} (g:D) {x:D} (hx:x∈lcs D n):⁅g,x⁆∈lcs D (n+1):=by rw[Ml];exact Zv (ZQ g) hx
def zn (N:Subgroup D) [N.Normal] (x:D):Subgroup D where
  carrier :={g | ⁅x,g⁆∈N}
  one_mem':=by show ⁅x,(1:D)⁆∈N;rw[commutatorElement_one_right];exact N.one_mem
  mul_mem':=by intro g h hg hh;show ⁅x,g*h⁆∈N;have e:⁅x,g*h⁆=⁅x,g⁆*(g*⁅x,h⁆*g⁻¹):=(by simp only[commutatorElement_def];group);rw[e];exact N.mul_mem hg (‹N.Normal›.conj_mem _ hh g)
  inv_mem':=by intro g hg;show ⁅x,g⁻¹⁆∈N;have e:⁅x,g⁻¹⁆=g⁻¹*⁅x,g⁆⁻¹*g⁻¹⁻¹:=(by simp only[commutatorElement_def];group);rw[e];exact ‹N.Normal›.conj_mem _ (N.inv_mem hg) g⁻¹
lemma m9 {N:Subgroup D} [N.Normal] {x g:D}:g∈zn N x↔⁅x,g⁆∈N:=Vt
lemma b7 {N:Subgroup D} {x g:D} (h:⁅x,g⁆∈N):⁅g,x⁆∈N:=by rw[← commutatorElement_inv];exact N.inv_mem h
lemma jd {N:Subgroup D} [N.Normal] {A B:Set D} (h:∀ a∈A,∀ b∈B,⁅a,b⁆∈N):⁅ZA A,ZA B⁆≤N:=by have hB:∀ a∈A,ZA B≤zn N a:=(λa ha=> (ZE (zn N a)).mpr λb hb=>h a ha b hb);rw[YC];intro x hx y hy;have hA:ZA A≤zn N y:=(ZE (zn N y)).mpr (λa ha=>b7 (hB a ha hy));exact b7 (hA hx)
lemma ew {K:Subgroup D} {n:ℕ} (h1:lcs D (n+1)≤K) (h2:K≤lcs D n):K.Normal:=by constructor;intro k hk g;have e:g*k*g⁻¹=⁅g,k⁆*k:=(by simp only[commutatorElement_def];group);rw[e];exact K.mul_mem (h1 (bD g (h2 hk))) hk
lemma sI {K:Subgroup D} (h1:lcs D 1≤K):K.Normal:=ew (n:=0) h1 le_top
lemma t6 (N:Subgroup D) [N.Normal] {A B C:Subgroup D} (h1:⁅⁅B,C⁆,A⁆≤N) (h2:⁅⁅C,A⁆,B⁆≤N):⁅⁅A,B⁆,C⁆≤N:=by
 have key:∀ X Y Z:Subgroup D,⁅⁅X,Y⁆,Z⁆≤N↔
     ⁅⁅X.map (ZG N),Y.map (ZG N)⁆,
       Z.map (ZG N)⁆=⊥:=by
  intro X Y Z
  rw[← RA, ← RA,Subgroup.map_eq_bot_iff,Yc]
 rw[key]at h1 h2⊢;exact Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2
lemma zW:∀ (b a:ℕ),⁅lcs D a,lcs D b⁆≤lcs D (a+b+1)
  | 0,a=>by rw[lcs_zero, ← lcs_succ]
  | b+1,a=>by rw[lcs_succ b,S5];have h1:⁅⁅(⊤:Subgroup D),lcs D a⁆,lcs D b⁆≤lcs D (a+(b+1)+1):=(by rw[← Ml];have:=zW b (a+1);rwa[show a+1+b+1=a+(b+1)+1 by omega]at this);have h2:⁅⁅lcs D a,lcs D b⁆,(⊤:Subgroup D)⁆≤lcs D (a+(b+1)+1):=(by rw[show a+(b+1)+1=a+b+1+1 by omega,lcs_succ];exact XK (zW b a) YI);exact t6 _ h1 h2
lemma d8 {a b:ℕ} {x y:D} (hx:x∈lcs D a) (hy:y∈lcs D b):⁅x,y⁆∈lcs D (a+b+1):=zW b a (Zv hx hy)
lemma jT (x y z:D):⁅x,y *z⁆=⁅x,y⁆*⁅y,⁅x,z⁆⁆*⁅x,z⁆:=by simp only[commutatorElement_def];group
lemma g6 (x y z:D):⁅y *z,x⁆=⁅y,⁅z,x⁆⁆*⁅z,x⁆*⁅y,x⁆:=by simp only[commutatorElement_def];group
lemma xW {W:Subgroup D} (hW:lcs D 2≤W) {x y z:D} (hxz:⁅x,z⁆∈W):⁅x,y *z⁆∈W↔⁅x,y⁆∈W:=by have h3:⁅y,⁅x,z⁆⁆∈W:=hW (bD y (bD (n:=0) x (ZQ z)));rw[jT,VO W hxz,VO W h3]
lemma Az {W:Subgroup D} (hW:lcs D 2≤W) {x y z:D} (hyx:⁅y,x⁆∈W):⁅y *z,x⁆∈W↔⁅z,x⁆∈W:=by have h3:⁅y,⁅z,x⁆⁆∈W:=hW (bD y (bD (n:=0) z (ZQ x)));rw[g6,VO W hyx,Subgroup.mul_mem_cancel_left W h3]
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
noncomputable def Shape.abg (s:Shape m):ℕ:=ZB {i:Fin m//(s.cidx i).isSome}
structure Shape.Valid (s:Shape m):Prop where
  mono:∀ i j:Fin m,i≤j→s.lv i≤ s.lv j
  free:∀ i,s.df i=none→s.lv i=0
  pow:∀ i,s.df i=some none→∃ h:0< i.val,s.lv ⟨i.val - 1,Vr (RV _ _) i.isLt⟩=s.lv i∧(s.lv i=1→s.st i=s.st ⟨i.val - 1,Vr (RV _ _) i.isLt⟩)
  comm:∀ i a b,s.df i=some (some (a,b))→a< i∧b< i∧(s.cidx b).isSome∧s.lv i=s.lv a+1∧(s.lv i=1→∃ ka kb:Fin m,s.cidx a=some ka∧s.cidx b=some kb∧ka<kb∧kb.val=s.st i)
  core:∀ i (k:Fin m),s.cidx i=some k→s.df i=none∧k.val<s.abg
  aeS:∀ i j (k:Fin m),s.cidx i=some k→s.cidx j=some k→i=j
  steps:∀ β,1≤β→β<s.abg→∃ i,s.lv i=1∧s.st i=β
  ae7:∀ i,s.lv i=1→1≤ s.st i∧s.st i<s.abg
def Shape.ae5 (s:Shape m):Fin 4×Fin m×Fin m×Fin m→Prop
  | (κ,i,k,j)=>
    (κ.val=0∧k=i∧i<j)∨
    (κ.val=1∧s.lv i=0∧s.lv k=0∧i<k∧1≤ s.lv j)∨
    (κ.val=2∧s.lv i=1∧(∃ c:Fin m,s.cidx k=some c∧c.val≤ s.st i)∧2≤ s.lv j)∨
    (κ.val=3∧2≤ s.lv i∧(s.cidx k).isSome∧s.lv i+1≤ s.lv j)
def Shape.Idx (s:Shape m):Type:={q:Fin 4×Fin m×Fin m×Fin m//s.ae5 q}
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
abbrev i9 (E:ℕ→ Set D) (l:ℕ):Subgroup D:=ZA (E l)⊔lcs D (l+1)
lemma jL {E:ℕ→ Set D} {l:ℕ} {x:D} (h:x∈lcs D (l+1)):x∈i9 E l:=ZO h
lemma ac3 {E:ℕ→ Set D} (KM:∀ w,1≤w→ZA (E w)≤lcs D w) {l:ℕ} (hl:1≤l):i9 E l≤lcs D l:=sup_le (KM l hl) (a9 (Xd l))
lemma Q7 {E:ℕ→ Set D} (KM:∀ w,1≤w→ZA (E w)≤lcs D w) {l:ℕ} (hl:1≤l):(i9 E l).Normal:=ew (n:=l) YA (ac3 KM hl)
lemma kR {N:Subgroup D} [N.Normal] {S:Set D} {L:Subgroup D} {g:D} (hS:∀ x∈S,⁅x,g⁆∈N) (hL:∀ x∈L,⁅x,g⁆∈N):∀ x∈ZA S⊔L,⁅x,g⁆∈N:=by have cT:ZA S⊔L≤zn N g:=sup_le ((ZE (zn N g)).mpr λy hy=>m9.mpr (b7 (hS y hy))) (λy hy=>m9.mpr (b7 (hL y hy)));intro x hx;exact b7 (m9.mp (cT hx))
lemma u8 {N:Subgroup D} [N.Normal] {S:Set D} {L:Subgroup D} {x:D} (hS:∀ g∈S,⁅x,g⁆∈N) (hL:∀ g∈L,⁅x,g⁆∈N):∀ g∈ZA S⊔L,⁅x,g⁆∈N:=λg hg=>b7 (kR (N:=N) (S:=S) (L:=L) (g:=x) (λy hy=>b7 (hS y hy)) (λy hy=>b7 (hL y hy)) g hg)
lemma sW {N:Subgroup D} [N.Normal] {K:Subgroup D} {S:Set D} (h:∀ x∈K,∀ s∈S,⁅x,s⁆∈N):⁅K,ZA S⁆≤N:=by have h':=jd (N:=N) (A:=(K:Set D)) (B:=S) (λx hx s hs=>h x (Xm.mp hx) s hs);rwa[Uv]at h'
lemma uO (N K K':Subgroup D) [N.Normal] [K.Normal] [K'.Normal] {a b c:D} (hbc:⁅b,c⁆∈K) (hKa:∀ z∈K,⁅z,a⁆∈N) (hca:⁅c,a⁆∈K') (afd:∀ z∈K',⁅z,b⁆∈N):⁅⁅a,b⁆,c⁆∈N:=by have hBC:⁅ZA ({b}:Set D),ZA ({c}:Set D)⁆≤K:=jd λx hx y hy=>(by rw[VS]at hx hy;rw[hx,hy];exact hbc);have hCA:⁅ZA ({c}:Set D),ZA ({a}:Set D)⁆≤K':=jd λx hx y hy=>(by rw[VS]at hx hy;rw[hx,hy];exact hca);have h1:⁅⁅ZA ({b}:Set D),ZA ({c}:Set D)⁆,ZA ({a}:Set D)⁆≤N:=(XK hBC YI).trans (sW λz hz s hs=>by rw[VS]at hs;rw[hs];exact hKa z hz);have h2:⁅⁅ZA ({c}:Set D),ZA ({a}:Set D)⁆,ZA ({b}:Set D)⁆≤N:=(XK hCA YI).trans (sW λz hz s hs=>by rw[VS]at hs;rw[hs];exact hKa z hz);have h3:=t6 N h1 h2;exact h3 (Zv (Zv (ZD (SM a)) (ZD (SM b))) (ZD (SM c)))
lemma O3 (t:ℕ) (u:ℕ→D) (P:Set (ℕ×ℕ)) (E:ℕ→ Set D) (F5:E 1=(λab:ℕ×ℕ=> ⁅u ab.1,u ab.2⁆) '' P) (lX:∀ w,1≤w→∀ x∈E (w+1),∃ y∈ZA (E w),∃ b<t,x =⁅y,u b⁆):∀ w,1≤w→ZA (E w)≤lcs D w:=by
  intro w hw;induction w,hw using Sd with
  | base=>
    refine (ZE (lcs D 1)).mpr ?_
    intro x hx
    rw[F5]at hx
    obtain ⟨ab, -,rfl⟩:=hx
    exact a8 (n:=0) (ZQ (u ab.1)) (u ab.2)
  | succ w hw ih=>
    refine (ZE (lcs D (w+1))).mpr ?_
    intro x hx
    obtain ⟨y,hy,b, -,rfl⟩:=lX w hw x hx
    exact a8 (ih hy) (u b)
lemma Md (t:ℕ) (u:ℕ→D) (H1:Set D) (P:Set (ℕ×ℕ)) (E:ℕ→ Set D) (hP:∀ ab∈P,ab.1<ab.2∧ab.2<t) (F5:E 1=(λab:ℕ×ℕ=> ⁅u ab.1,u ab.2⁆) '' P) (lX:∀ w,1≤w→∀ x∈E (w+1),∃ y∈ZA (E w),∃ b<t,x =⁅y,u b⁆) (A9:ZA H1⊔lcs D 1=⊤) (hH1:∀ x∈H1,∀ y∈H1,⁅x,y⁆∈ZA (E 1)⊔lcs D 2) (hH2:∀ ab∈P,∀ k≤ab.2,⁅⁅u ab.1,u ab.2⁆,u k⁆∈ZA (E 2)⊔lcs D 3) (hH3:∀ w,2≤w→∀ x∈E w,∀ k<t,⁅x,u k⁆∈ZA (E (w+1))⊔lcs D (w+2)):∀ w,1≤w→lcs D w≤ZA (E w)⊔lcs D (w+1):=by
  have KM:= O3 t u P E F5 lX;have FO:∀ l,1≤l→(i9 E l).Normal:=(λl hl=>Q7 KM hl);have l8:∀ a b:D,⁅a,b⁆∈lcs D 1:=(λa b=>a8 (n:=0) (ZQ a) b);have hg:∀ g:D,g∈ZA H1⊔lcs D 1:=λg=>(by rw[A9];exact ZQ g);have CS:lcs D 1≤ i9 E 1:=by have:=FO 1 YI;rw[show lcs D 1=⁅(⊤:Subgroup D),⊤⁆ from lcs_succ 0,YC];intro x _ g _;refine kR ?_ ?_ x (hg x);(· intro y hy;refine u8 ?_ ?_ g (hg g);(· intro h hh;exact hH1 y hy h hh);· intro h hh;exact jL (bD y hh));· intro y hy;exact jL (a8 hy g)
  have hB1:∀ k,k<t→∀ x∈i9 E 1,⁅x,u k⁆∈i9 E 2:=by
   have:=FO 1 YI;have:=FO 2 (by omega);intro k;induction k using UQ with
   | _ k ih=>
     intro hk
     refine kR ?_ ?_
     · intro z hz;rw[F5]at hz;obtain ⟨ab,hab,rfl⟩:=hz;obtain ⟨afy,ado⟩:=hP ab hab;show ⁅⁅u ab.1,u ab.2⁆,u k⁆∈i9 E 2;by_cases hkb:k≤ab.2;(· exact hH2 ab hab k hkb);· exact hH2 ab hab k hkb
     · intro z hz;exact jL (a8 hz (u k))
  have hB:∀ l,1≤l→∀ k,k<t→∀ x∈i9 E l,⁅x,u k⁆∈i9 E (l+1):=(by intro l hl k hk;rcases Xc l 2 with (h | h);(· have JM:l=1:=(by omega);subst JM;exact hB1 k hk);· have JM:l=1:=(by omega);refine kR ?_ ?_;(· intro z hz;exact hH3 l h z hz k hk);· exact hH2 ab hab k hkb;exact jL (a8 hz (u k)));have adp:∀ l,1≤l→(∀ x∈E l,∀ h∈H1,⁅x,h⁆∈i9 E (l+1))→∀ x∈i9 E l,∀ g:D,⁅x,g⁆∈i9 E (l+1):=by intro l hl d5 x hx g;have:=FO (l+1) (by omega);refine kR ?_ ?_ x hx;(· have JM:l=1:=(by omega);refine u8 ?_ ?_ g (hg g);(· intro z hz;exact d5 y hy h hh);· exact hH2 ab hab k hkb;exact jL (d8 (KM l hl (ZD hy)) hh));· intro y hy;exact jL (a8 hy g)
  have hA:∀ l,1≤l→∀ x∈i9 E l,∀ g:D,⁅x,g⁆∈i9 E (l+1):=by
   intro l hl;induction l,hl using Sd with
   | base=>
     refine adp 1 YI ?_
     have:=FO 1 YI
     have:=FO 2 (by omega)
     intro x hx h _
     rw[F5]at hx
     obtain ⟨ab,hab,rfl⟩:=hx
     obtain ⟨afy,ado⟩:=hP ab hab
     exact uO (i9 E 2) (i9 E 1) (i9 E 1) (a:=u ab.1) (b:=u ab.2) (c:=h) (CS (l8 _ _)) (hB 1 YI ab.1 (by omega)) (CS (l8 _ _)) (hB 1 YI ab.2 ado)
   | succ j hj ih=>
     refine adp (j+1) (by omega) ?_
     have:=FO 1 YI
     have:=FO (j+1) (by omega)
     have:=FO (j+1+1) (by omega)
     intro x hx h _
     obtain ⟨y,hy,bi,hbi,rfl⟩:=lX j hj x hx
     have hyM:y∈i9 E j:=ZL hy
     have hyl:y∈lcs D j:=KM j hj hy
     have h5b:∀ z∈i9 E 1,⁅z,y⁆∈i9 E (j+1+1):=by refine kR ?_ ?_;(· intro z hz;rw[F5]at hz;obtain ⟨cd,hcd,rfl⟩:=hz;obtain ⟨afO,adv⟩:=hP cd hcd;exact uO (i9 E (j+1+1)) (i9 E (j+1)) (i9 E (j+1)) (a:=u cd.1) (b:=u cd.2) (c:=y) (b7 (hB j hj cd.2 adv y hyM)) (hB (j+1) (by omega) cd.1 (by omega)) (hB j hj cd.1 (by omega) y hyM) (hB (j+1) (by omega) cd.2 adv));· have JM:l=1:=(by omega);exact jL (a9 (by omega) (d8 hz hyl))
     exact uO (i9 E (j+1+1)) (i9 E 1) (i9 E (j+1)) (a:=y) (b:=u bi) (c:=h) (CS (l8 _ _)) h5b (b7 (ih y hyM h)) (hB (j+1) (by omega) bi hbi)
  have GO:∀ l,1≤l→lcs D l≤ i9 E l:=by
   intro l hl;induction l,hl using Sd with
   | base=>exact CS
   | succ j hj ih=>
     rw[lcs_succ,YC]
     intro x hx g _
     exact hA j hj x (ih hx) g
  exact GO
lemma KZ (t:ℕ) (u:ℕ→D) (H1:Set D) (P:Set (ℕ×ℕ)) (E:ℕ→ Set D) (hP:∀ ab∈P,ab.1<ab.2∧ab.2<t) (F5:E 1=(λab:ℕ×ℕ=> ⁅u ab.1,u ab.2⁆) '' P) (lX:∀ w,1≤w→∀ x∈E (w+1),∃ y∈ZA (E w),∃ b<t,x =⁅y,u b⁆) (A9:ZA H1⊔lcs D 1=⊤) (hH1:∀ x∈H1,∀ y∈H1,⁅x,y⁆∈ZA (E 1)⊔lcs D 2) (hH2:∀ ab∈P,∀ k≤ab.2,⁅⁅u ab.1,u ab.2⁆,u k⁆∈ZA (E 2)⊔lcs D 3) (hH3:∀ w,2≤w→∀ x∈E w,∀ k<t,⁅x,u k⁆∈ZA (E (w+1))⊔lcs D (w+2)) (N:ℕ) (hN:lcs D N=⊥):∀ w,1≤w→lcs D w≤ZA (⋃ v∈Set.Ici w,E v):=by
  have hL:=Md t u H1 P E hP F5 lX A9 hH1 hH2 hH3
  have key:∀ d w,1≤w→N≤w+d→lcs D w≤ZA (⋃ v∈Set.Ici w,E v):=by
   intro d;induction d with
   | zero=>
     intro w _ hw
     calc lcs D w≤lcs D N:=a9 (by omega)
       _=⊥:=hN
       _≤_:=bot_le
   | succ d ih=>
     intro w hw hwd
     have h1:=ih (w+1) (by omega) (by omega)
     refine (hL w hw).trans (sup_le ?_ (h1.trans ?_))
     · exact ZW (Set.subset_biUnion_of_mem (u:=E) (P5.mpr YI))
     · refine ZW (Set.biUnion_subset_biUnion_left ?_);intro v hv;rw[P5]at hv⊢;omega
  intro w hw;exact key N w hw (by omega)
end Lie
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section StrictStmt
variable {G:Type u} [Group G]
def Wk (u:ℕ→G) (k:ℕ):Subgroup G:=ZA {x | ∃ a b,a<b∧b<k∧x =⁅u a,u b⁆}⊔lcs G 2
def F3 (u:ℕ→G) (t:ℕ):Prop:=∀ k,2≤k→k≤t→ Wk u (k - 1)≠Wk u k
lemma F3.tJ {u:ℕ→G} {t:ℕ} (h:F3 u t) {k:ℕ} (hk:1≤k) (rD:k+1≤t):Wk u k≠Wk u (k+1):=by have:=h (k+1) (by omega) rD;rw[XO]at this;exact this
end StrictStmt
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section RigidityAux
lemma Lg {m:ℕ} {C:Fin m→Prop} (h:∀ i:Fin m,(∀ j:Fin m,j.val< i.val→ C j)→ C i):∀ i,C i:=by
 have key:∀ n,∀ i:Fin m,i.val=n→ C i:=by
  intro n;induction n using UQ with
  | _ n ih=>
    intro i hi
    exact h i (λj hj=>ih j.val (by omega) j rfl)
 exact λi=>key _ i rfl
variable {D:Type u} [Group D]
end RigidityAux
section Diag
variable {G G':Type u} [Group G] [Group G'] {m:ℕ}
abbrev diagSub (X:Fin m→G) (X':Fin m→G'):Subgroup (G×G'):=ZA (ZF λi=> (X i,X' i))
def jK (X:Fin m→G) (X':Fin m→G') (i:Fin m):diagSub X X':=⟨(X i,X' i),ZD ⟨i,rfl⟩⟩
def qN (X:Fin m→G) (X':Fin m→G'):diagSub X X'→*G:=(Se G G').comp (diagSub X X').subtype
def qQ (X:Fin m→G) (X':Fin m→G'):diagSub X X'→*G':=(Sh G G').comp (diagSub X X').subtype
lemma pU (X:Fin m→G) (X':Fin m→G') (i:Fin m):qN X X' (jK X X' i)=X i:=rfl
lemma pJ (X:Fin m→G) (X':Fin m→G') (i:Fin m):qQ X X' (jK X X' i)=X' i:=rfl
lemma Qw (X:Fin m→G) (X':Fin m→G') {x y:diagSub X X'} (h1:qN X X' x =qN X X' y) (h2:qQ X X' x =qQ X X' y):x =y:=Zn (Vw h1 h2)
lemma JP (X:Fin m→G) (X':Fin m→G'):ZA (ZF (jK X X'))=⊤:=by have ae2:ZF (jK X X')=((↑):diagSub X X'→G×G') ⁻¹' (ZF λi=> (X i,X' i)):=(by ext x;constructor;(· exact ZW (Set.subset_biUnion_of_mem (u:=E) (P5.mpr YI));exact Set.mem_preimage.mpr ⟨i,rfl⟩);· exact ZW (Set.subset_biUnion_of_mem (u:=E) (P5.mpr YI));exact ⟨i,Zn hi⟩);rw[ae2];exact Subgroup.closure_closure_coe_preimage
lemma Qj (X:Fin m→G) (X':Fin m→G') (hX:ZA (ZF X)=⊤):Zu (qN X X'):=by intro y;have hy:y∈(diagSub X X').map (Se G G'):=(by rw[Xb, ← Wh];have hr :(⇑(Se G G')∘λi=> (X i,X' i))=X:=rfl;rw[hr,hX];exact ZQ y);obtain ⟨z,hz,rfl⟩:=Zp.mp hy;exact ⟨⟨z,hz⟩,rfl⟩
lemma NV (X:Fin m→G) (X':Fin m→G') (hX:ZA (ZF X')=⊤):Zu (qQ X X'):=by intro y;have hy:y∈(diagSub X X').map (Sh G G'):=(by rw[Xb, ← Wh];have hr :(⇑(Sh G G')∘λi=> (X i,X' i))=X':=rfl;rw[hr,hX];exact ZQ y);obtain ⟨z,hz,rfl⟩:=Zp.mp hy;exact ⟨⟨z,hz⟩,rfl⟩
end Diag
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section CoreFlag
variable {G:Type u} [Group G]
def d7 (N:Subgroup G) (u:ℕ→G) (k:ℕ):Subgroup G:=ZA {x | ∃ a b,a<b∧b<k∧x =⁅u a,u b⁆}⊔N
def cW (N:Subgroup G) (u:ℕ→G) (t:ℕ):Prop:=∀ k,2≤k→k≤t→d7 N u (k - 1)≠d7 N u k
lemma kO (N:Subgroup G) (u:ℕ→G) (k:ℕ):N≤d7 N u k:=by unfold d7;exact YA
lemma gP (N:Subgroup G) (u:ℕ→G) {a b k:ℕ} (hab:a<b) (pG:b<k):⁅u a,u b⁆∈d7 N u k:=by unfold d7;exact ZL (ZD ⟨a,b,hab,pG,rfl⟩)
lemma r5 (N:Subgroup G) {u:ℕ→G} {k:ℕ} {H:Subgroup G} (h3:N≤H) (h:∀ a b,a<b→ b<k→⁅u a,u b⁆∈H):d7 N u k≤H:=by unfold d7;refine sup_le ?_ h3;rw[ZE];rintro _ ⟨a,b,hab,pG,rfl⟩;exact h a b hab pG
lemma BJ (N:Subgroup G) (u:ℕ→G) {k l:ℕ} (hkl:k≤l):d7 N u k≤d7 N u l:=r5 N (kO N u l) λa b hab pG=>gP N u hab (by omega)
lemma tw (N:Subgroup G) (Eh:N≤lcs G 1) (u:ℕ→G) (k:ℕ):d7 N u k≤lcs G 1:=r5 N Eh λa b _ _=>a8 (n:=0) (ZQ (u a)) (u b)
lemma aaG (N:Subgroup G) (Jq:lcs G 2≤N) (Eh:N≤lcs G 1) (u:ℕ→G) (k:ℕ):(d7 N u k).Normal:=ew (n:=1) (Jq.trans (kO N u k)) (tw N Eh u k)
lemma Ek (N:Subgroup G) {u v:ℕ→G} {k:ℕ} (h:∀ i<k,u i=v i):d7 N u k≤d7 N v k:=r5 N (kO N v k) λa b hab pG=>by rw[h a (by omega),h b pG];exact gP N v hab pG
lemma Me (N:Subgroup G) {u v:ℕ→G} {k:ℕ} (h:∀ i<k,u i=v i):d7 N u k=d7 N v k:=le_antisymm (Ek N h) (Ek N λi hi=> (h i hi).symm)
lemma zQ (N:Subgroup G) {u:ℕ→G} {k:ℕ} (h:∀ a<k,⁅u a,u k⁆∈d7 N u k):d7 N u (k+1)≤d7 N u k:=by refine r5 N (kO N u k) ?_;intro a b hab pG;by_cases hb:b<k;(· exact gP N u hab hb);· exact gP N u hab hb;exact h a (by omega)
lemma w_ (N:Subgroup G) {u:ℕ→G} {k:ℕ} (h:d7 N u k≠d7 N u (k+1)):∃ a<k,⁅u a,u k⁆∉d7 N u k:=by by_contra hc;apply h;refine le_antisymm (BJ N u (show k≤k+1 by omega)) (zQ N ?_);intro a ha;by_contra hn;exact hc ⟨a,ha,hn⟩
lemma aaa (N:Subgroup G) (v:ℕ→G) (t:ℕ):d7 N v t≤⁅ZA (v '' ZI t),ZA (v '' ZI t)⁆⊔N:=r5 N YA λa b hab hbt=>ZL (Zv (ZD ⟨a,Y3.mpr (by omega),rfl⟩) (ZD ⟨b,Y3.mpr hbt,rfl⟩))
lemma r7 (N:Subgroup G) {u:ℕ→G} {t:ℕ} (h:∀ k,1≤k→k+1≤t→d7 N u k≠d7 N u (k+1)):cW N u t:=by intro k hk rD;obtain ⟨j,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;rw[XO];exact h j (by omega) rD
lemma cW.tJ {N:Subgroup G} {u:ℕ→G} {t:ℕ} (h:cW N u t) {k:ℕ} (hk:1≤k) (rD:k+1≤t):d7 N u k≠d7 N u (k+1):=by have:=h (k+1) (by omega) rD;rw[XO]at this;exact this
lemma Fz (N:Subgroup G) (u:ℕ→G):cW N u 0:=by intro k hk rD;omega
lemma qd {A B:Subgroup G} {z:G} (hB:z∈B) (hA:z∉A):A≠B:=by rintro rfl;exact hA hB
lemma Q0 (N:Subgroup G) {u:ℕ→G} {x y:G} (e0:u 0=x) (e1:u 1=y) (A5:⁅x,y⁆∉N):cW N u 2:=by apply r7;intro k hk rD;rw[show k=1 by omega];have hm:⁅u 0,u 1⁆∈d7 N u (1+1):=gP N u (by norm_num) (by norm_num);have h1:d7 N u 1≤N:=r5 N YI λa b hab hb=>(by exfalso;omega);rw[e0,e1]at hm;exact qd hm λh=>A5 (h1 h)
lemma KT (N:Subgroup G) {u u':ℕ→G} {t a:ℕ} {v:G} (hu:cW N u t) (ha:a<t) (e1:∀ i<t,u' i=u i) (e2:u' t=v) (hv:⁅u a,v⁆∉d7 N u t):cW N u' (t+1):=by have hW:∀ k≤t,d7 N u' k=d7 N u k:=(λk hk=>Me N λi hi=>e1 i (by omega));apply r7;intro k hk rD;rcases Xc k t with (ae9 | ae9);(· refine ZW (Set.biUnion_subset_biUnion_left ?_);exact hu.tJ hk (by omega));· rw[show k=t by omega,hW t YI];have hm:⁅u' a,u' t⁆∈d7 N u' (t+1):=gP N u' ha (by omega);rw[e1 a ha,e2]at hm;exact qd hm hv
lemma IU (N:Subgroup G) {u u':ℕ→G} {s:ℕ} {w y:G} (hu:cW N u (s+1)) (hcw:∀ a<s,⁅u a,w⁆∈d7 N u (s+1)) (e1:∀ i<s,u' i=u i) (e2:u' s=w) (e3:u' (s+1)=y) (F8:∃ a<s,⁅u a,w⁆∉d7 N u s) (Jj:⁅w,y⁆∉d7 N u (s+1)):cW N u' (s+1+1):=by have hW:∀ k≤ s,d7 N u' k=d7 N u k:=(λk hk=>Me N λi hi=>e1 i (by omega));have cT:d7 N u' (s+1)≤d7 N u (s+1):=(by refine r5 N (kO N u (s+1)) ?_;intro a b hab hb;by_cases L7:b<s;(· refine ZW (Set.biUnion_subset_biUnion_left ?_);exact gP N u hab (by omega));· refine ZW (Set.biUnion_subset_biUnion_left ?_);exact hcw a (by omega));apply r7;intro k hk rD;by_cases CY:k<s;(· refine ZW (Set.biUnion_subset_biUnion_left ?_);exact hu.tJ hk (by omega));· by_cases kV:k=s;(· rw[kV];obtain ⟨a,ha,w5⟩:=F8;have hm:⁅u' a,u' s⁆∈d7 N u' (s+1):=gP N u' ha (by omega);rw[e1 a ha,e2]at hm;rw[hW s YI];exact qd hm w5);· rw[kV];have hm:⁅u' s,u' (s+1)⁆∈d7 N u' (s+1+1):=gP N u' (by omega) (by omega);rw[e2,e3]at hm;exact qd hm λh=>Jj (cT h)
lemma Bw (N:Subgroup G) (hN:lcs G 2≤N) {H:Subgroup G} {u:ℕ→G} {t:ℕ} (ht:2≤t) (hu:cW N u t) (DN:∀ i<t,u i∈H) {x y:G} (hx:x∈H) (hy:y∈H) (A5:⁅x,y⁆∉d7 N u t):∃ u':ℕ→G,cW N u' (t+1)∧∀ i<t+1,u' i∈H:=by by_cases hc:∃ a<t,∃ v∈H,⁅u a,v⁆∉d7 N u t;(· intro z hz;refine ⟨λi=>if i<t then u i else v,?_,?_⟩;(· exact gP N u hab hb;(· intro i hi;exact if_pos hi);· intro i hi;exact if_neg (Ut t));· intro i hi;show (if i<t then u i else v)∈H;by_cases h:i<t;(· rw[if_pos h];exact DN i h);· by_cases kV:k=s;exact hv);· intro i hi;obtain ⟨s,rfl⟩:∃ s,t=s+1:=⟨t - 1,by omega⟩;obtain ⟨a0,NR,acH⟩:=w_ N (hu.tJ (k:=s) (by omega) YI);have hw:∃ w∈H,(∃ a<s,⁅u a,w⁆∉d7 N u s)∧⁅w,y⁆∉d7 N u (s+1):=(by by_cases pW:∃ a<s,⁅u a,x⁆∉d7 N u s;(· exact ⟨x,hx,pW,A5⟩);· exact ⟨x,hx,pW,A5⟩;(· have hax:⁅u a0,x⁆∈d7 N u s:=(by by_contra hn;exact pW ⟨a0,NR,hn⟩);rw[xW (hN.trans (kO N u s)) hax];exact acH);· have hax:⁅u a0,x⁆∈d7 N u s:=(by by_contra hn;exact pW ⟨a0,NR,hn⟩);exact A5);obtain ⟨w,hwH,F8,Jj⟩:=hw;refine ⟨λi=>if i<s then u i else if i=s then w else y,?_,?_⟩;(· have hax:⁅u a0,x⁆∈d7 N u s:=(by by_contra hn;exact pW ⟨a0,NR,hn⟩);(· intro i hi;exact if_pos hi);(· intro i hi;rw[if_neg (Ut s),if_pos rfl]);· intro i hi;rw[if_neg (show ¬ (s+1<s) by omega),if_neg (show ¬ (s+1=s) by omega)]);· intro i hi;show (if i<s then u i else if i=s then w else y)∈H;by_cases h1:i<s;(· rw[if_pos h1];exact DN i (by omega));· rw[if_neg h1];by_cases h2:i=s;(· rw[if_pos h2];exact hwH);· rw[if_neg h2];exact hy
lemma C9 (N M:Subgroup G) (Jq:lcs G 2≤N) (Eh:N≤lcs G 1) (hMN:∀ g m:G,m∈M→⁅g,m⁆∈N) (u:ℕ→G) (t:ℕ) (h:cW N u t) (ht:2≤t):∀ k<t,u k∉ZA (u '' ZI k)⊔M:=by intro k hk cO;rcases Yl k with (C5 | C5);(· subst C5;have cT:ZA (u '' ZI 0)⊔M≤M:=(by refine sup_le ?_ YI;rw[ZE];rintro _ ⟨i,hi,rfl⟩;exact absurd (Y3.mp hi) (Xt i));have h0:u 0∈M:= cT cO;refine h.tJ (k:=1) YI (by omega) (le_antisymm (BJ N u (show 1≤1+1 by omega)) (zQ N ?_));intro a ha;obtain rfl:a=0:=(by omega);exact kO N u 1 (b7 (hMN (u 1) (u 0) h0)));· subst C5;refine h.tJ (k:=k) (by omega) (by omega) (le_antisymm (BJ N u (show k≤k+1 by omega)) (zQ N ?_));intro a ha;have cT:ZA (u '' ZI k)⊔M≤zn (d7 N u k) (u a):=(by refine sup_le ?_ ?_;(· rw[ZE];rintro _ ⟨b,hb,rfl⟩;rw[Xm,m9];rcases UC a b with (hab | hab | hab);(· exact gP N u hab (Y3.mp hb));(· rw[hab,commutatorElement_self];exact (d7 N u k).one_mem);· rw[hab,commutatorElement_self]);· rw[if_neg h2];exact m9.mpr (kO N u k (hMN (u a) z hz)));exact m9.mp (cT cO)
lemma N6 (a b k k':G):a*k*(b*k')=a*b*(b⁻¹*k*b⁻¹⁻¹*k'):=by group
lemma Qn (a k:G):(a*k)⁻¹=a⁻¹*(a*k⁻¹*a⁻¹):=by group
def adh (K:Subgroup G) [hK:K.Normal] (x:G):Subgroup G where
  carrier :={g | ∃ e:ℤ,∃ k∈K,g=x^e *k}
  one_mem':=by show ∃ e:ℤ,∃ k∈K,(1:G)=x^e *k;exact ⟨0,1,K.one_mem,by simp⟩
  mul_mem':=by rintro _ _ ⟨e,k,hk,rfl⟩ ⟨f,k',kV,rfl⟩;show ∃ e':ℤ,∃ k''∈K,x^e *k*(x^f*k')=x^e'*k'';refine ⟨e+f,(x^f)⁻¹*k*(x^f)⁻¹⁻¹*k',K.mul_mem (hK.conj_mem k hk _) kV,?_⟩;rw[Ob];exact N6 _ _ _ _
  inv_mem':=by rintro _ ⟨e,k,hk,rfl⟩;show ∃ e':ℤ,∃ k''∈K,(x^e *k)⁻¹=x^e'*k'';refine ⟨-e,x^e *k⁻¹*(x^e)⁻¹,hK.conj_mem _ (K.inv_mem hk) _,?_⟩;rw[zpow_neg];exact Qn _ _
lemma Ie {K:Subgroup G} [K.Normal] {x g:G}:g∈adh K x↔∃ e:ℤ,∃ k∈K,g=x^e *k:=Vt
lemma zF {K:Subgroup G} [K.Normal] {x:G} {p:ℕ} (hp:0<p) (hx:x^p∈K) {g:G} (hg:g∈K⊔YY x):∃ e:ℕ,e<p∧∃ k∈K,g=x^e *k:=by
 have cT:K⊔YY x≤adh K x:=(by refine sup_le (λk hk=>Ie.mpr ⟨0,k,hk,by simp⟩) ?_;rw[Uw];exact Ie.mpr ⟨1,1,K.one_mem,by simp⟩);obtain ⟨e,k,hk,rfl⟩:=Ie.mp (cT hg);have hp':(0:ℤ)<p:=(by exact_mod_cast hp);obtain ⟨r,hr⟩:=Int.eq_ofNat_of_zero_le (Ot e hp'.ne');have hrp:r<p:=(by have:= ON e hp';rw[hr]at this;exact_mod_cast this);refine ⟨r,hrp,(x^p)^(e/(p:ℤ))*k,K.mul_mem (Oc hx _) hk,?_⟩;have he:e=(r :ℤ)+(p:ℤ)*(e/(p:ℤ)):=by rw[← hr];have:=Int.emod_add_mul_ediv e (p:ℤ);linarith
 calc x^e *k=x^((r :ℤ)+(p:ℤ)*(e/(p:ℤ)))*k:=by rw[← he]
   _=x^r*((x^p)^(e/(p:ℤ))*k):=by rw[Ob,Ty,Wr,Wr,UB]
variable [Finite G]
lemma sO {K:Subgroup G} [K.Normal] {x:G} {p:ℕ} (hp:0<p) (hx:x^p∈K):ZB (K⊔YY x:Subgroup G)≤p*ZB K:=by have cO:∀ q:Fin p×K,x^(q.1:ℕ)*(q.2:G)∈K⊔YY x:=(λq=>mul_mem (pow_mem (ZO (Xn x)) _) (ZL q.2.2));let f:Fin p×K→(K⊔YY x:Subgroup G):=(λq=> ⟨_,cO q⟩);have hf:Zu f:=(by rintro ⟨g,hg⟩;obtain ⟨e,he,k,hk,rfl⟩:=zF hp hx hg;exact ⟨(⟨e,he⟩,⟨k,hk⟩),rfl⟩);have h:=YV f hf;rwa[W2,(YD:ZB (Fin p)=Zy (Fin p)),Z4]at h
variable {p n:ℕ}
lemma C7 (hp:p.Prime) (hG:ZB G=p^n) {K L:Subgroup G} (cT:K≤L) (d6:K≠L):p*ZB K≤ZB L:=by have h2:ZB L∣p^n:=(by rw[← hG];exact YH L);have h1:ZB K∣ZB L:=W0 cT;obtain ⟨b, -,hb⟩:=(Yr hp).mp h2;obtain ⟨a, -,ha⟩:=(Yr hp).mp (h1.trans h2);have hab:a≤b:=(by rw[ha,hb]at h1;exact (WS hp.one_lt).mp h1);have afQ:a≠b:=(by rintro rfl;exact d6 (YZ cT (by rw[ha,hb])));rw[ha,hb, ← Vh];exact Zk hp.pos (by omega)
lemma s7 (hp:0<p) {M:Subgroup G} (hM2:lcs G 1≤M) (Mh:∀ g:G,g^p∈M) (x:ℕ→G):∀ j,ZB (ZA (x '' ZI j)⊔M:Subgroup G)≤p^j*ZB M:=by
 intro j;induction j with
 | zero=>
   have cT:ZA (x '' ZI 0)⊔M≤M:=by refine sup_le ?_ YI;rw[ZE];rintro _ ⟨i,hi,rfl⟩;exact absurd (Y3.mp hi) (Xt i)
   rw[XC,Ws]
   exact YK cT
 | succ j ih=>
   have:(ZA (x '' ZI j)⊔M).Normal:=sI (hM2.trans YA)
   have cT:ZA (x '' ZI (j+1))⊔M≤(ZA (x '' ZI j)⊔M)⊔YY (x j):=by refine sup_le ?_ (YA.trans Wq);rw[ZE];rintro _ ⟨i,hi,rfl⟩;have gJ:i<j+1:=Y3.mp hi;by_cases hij:i<j;(· exact ZL (ZL (ZD ⟨i,Y3.mpr hij,rfl⟩)));· rw[hab,commutatorElement_self];exact ZO (Xn (x j))
   have h1:=YK cT
   have h2:=sO (K:=ZA (x '' ZI j)⊔M) hp (ZO (Mh (x j)))
   have h3:p*ZB (ZA (x '' ZI j)⊔M:Subgroup G)≤p*(p^j*ZB M):=Zt YI ih
   have e:p*(p^j*ZB M)=p^(j+1)*ZB M:=by rw[Xq];ring
   rw[← e]
   exact h1.trans (h2.trans h3)
lemma tL (hp:p.Prime) (hG:ZB G=p^n) (M:Subgroup G) {v:ℕ→G}:
    ∀ t,(∀ k<t,v k∉ZA (v '' ZI k)⊔M)→
      p^t *ZB M≤ZB (ZA (v '' ZI t)⊔M:Subgroup G):=by
 intro t
 induction t with
 | zero=>
   intro _
   rw[XC,Ws]
   exact YK YA
 | succ t ih=>
   intro ju
   have h1:=ih λk hk=>ju k (by omega)
   have cT:ZA (v '' ZI t)⊔M≤ZA (v '' ZI (t+1))⊔M:=sup_le_sup_right (ZW (TI (Set.Iio_subset_Iio (Xd t)))) M
   have d6:ZA (v '' ZI t)⊔M≠ZA (v '' ZI (t+1))⊔M:=by intro h;apply ju t (Xh t);rw[h];exact ZL (ZD ⟨t,Y3.mpr (Xh t),rfl⟩)
   have h2:=C7 hp hG cT d6
   have h3:p*(p^t *ZB M)≤p*ZB (ZA (v '' ZI t)⊔M:Subgroup G):=Zt YI h1
   have e:p*(p^t *ZB M)=p^(t+1)*ZB M:=by rw[Xq];ring
   rw[← e]
   exact h3.trans h2
lemma J9 (hp:p.Prime) (hG:ZB G=p^n) {M:Subgroup G} (hM2:lcs G 1≤M) (Mh:∀ g:G,g^p∈M) (x:ℕ→G) (s:ℕ) {v:ℕ→G} {t:ℕ} (ju:∀ k<t,v k∉ZA (v '' ZI k)⊔M) (hvH:∀ i<t,v i∈ZA (x '' ZI s)):t≤ s:=by have h1:=tL hp hG M t ju;have h2:ZB (ZA (v '' ZI t)⊔M:Subgroup G)≤ZB (ZA (x '' ZI s)⊔M:Subgroup G):=(by refine YK (sup_le ?_ YA);rw[ZE];rintro _ ⟨i,hi,rfl⟩;exact ZL (hvH i (Y3.mp hi)));have h3:=s7 hp.pos hM2 Mh x s;have hc:0<ZB M:=XJ;by_contra hts;have h4:p^(s+1)≤p^t:=Zk hp.pos (by omega);have h6:0<p^s:=Y7 hp.pos s;rw[Xq]at h4;have h7:p^s*p*ZB M≤p^t *ZB M:=Zt h4 YI;have h8:p^s*2*ZB M≤p^s*p*ZB M:=Zt (Zt YI hp.two_le) YI;have h9:0<p^s*ZB M:=Nat.mul_pos h6 hc;linarith
lemma Kh (hp:p.Prime) (hG:ZB G=p^n) (N:Subgroup G) {u:ℕ→G} {t:ℕ} (hu:cW N u t):∀ k,1≤k→k≤t→p^(k - 1)*ZB N≤ZB (d7 N u k):=by
 intro k;induction k with
 | zero=>intro hk _; omega
 | succ j ih=>
   intro _ rD
   rcases Yl j with hj | hj
   · subst hj;rw[show 0+1 - 1=0 by omega,XC,Ws];exact YK (kO N u 1)
   · obtain ⟨i,rfl⟩:∃ i,j=i+1:=⟨j - 1,by omega⟩;have h1:=ih (by omega) (by omega);rw[show i+1 - 1=i by omega]at h1;have h2:=C7 hp hG (BJ N u (show i+1≤ i+1+1 by omega)) (hu.tJ (k:=i+1) (by omega) rD);rw[show i+1+1 - 1=i+1 by omega,Vh];have h3:p*(p^i*ZB N)≤p*ZB (d7 N u (i+1)):=Zt YI h1;rw[UB];exact h3.trans h2
omit [Finite G] in
lemma nT {N H W:Subgroup G} (dC:lcs G 1≤⁅H,H⁆⊔N) (hNW:N≤W) (hW:¬ lcs G 1≤W):∃ x∈H,∃ y∈H,⁅x,y⁆∉W:=by by_contra hc;apply hW;refine dC.trans (sup_le ?_ hNW);rw[YC];intro x hx y hy;by_contra hn;exact hc ⟨x,hx,y,hy,hn⟩
lemma Mb (hp:p.Prime) (hG:ZB G=p^n) (N M:Subgroup G)
    (Jq:lcs G 2≤N) (Eh:N≤lcs G 1) (hM2:lcs G 1≤M) (Mh:∀ g:G,g^p∈M)
    (hMN:∀ g m:G,m∈M→⁅g,m⁆∈N) (s:ℕ) (x:ℕ→G)
    (dC:lcs G 1≤⁅ZA (x '' ZI s),ZA (x '' ZI s)⁆⊔N)
    (oH:∀ t<s,∀ v:ℕ→G,(∀ i<t,v i∈ZA (x '' ZI s))→¬ lcs G 1≤⁅ZA (v '' ZI t),ZA (v '' ZI t)⁆⊔N):
    ∃ u:ℕ→G,(∀ i<s,u i∈ZA (x '' ZI s))∧
      cW N u s∧d7 N u s=lcs G 1∧
      (∀ k<s,u k∉ZA (u '' ZI k)⊔M)∧
      ZA (u '' ZI s)⊔M=ZA (x '' ZI s)⊔M∧
      (∀ k,1≤k→k≤ s→p^(k - 1)*ZB N≤ZB (d7 N u k)):=by
 have O5:s≤1→⁅ZA (x '' ZI s),ZA (x '' ZI s)⁆≤N:=by intro hs1;have:=ew (n:=1) Jq Eh;apply jd;rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩;have gJ:i<s:=Y3.mp hi;have nI:j<s:=Y3.mp hj;obtain rfl:i=0:=(by omega);obtain rfl:j=0:=(by omega);rw[commutatorElement_self];exact N.one_mem
 rcases (show s=0∨s=1∨2≤ s by omega) with hs | hs | hs
 · subst hs;refine ⟨x,λi hi=>absurd hi (Xt i),Fz N x,?_,λk hk=>absurd hk (Xt k),rfl,λk hk CY=>absurd CY (by omega)⟩;exact le_antisymm (tw N Eh x 0) (dC.trans (sup_le ((O5 (by omega)).trans (kO N x 0)) (kO N x 0)))
 · subst hs;exfalso;exact oH 0 (by omega) x (λi hi=>absurd hi (Xt i)) ((dC.trans (sup_le (O5 YI) YI)).trans YA)
 · subst hs;obtain ⟨u,hu,DN⟩:=stepA (s - 2) (by omega);rw[show s - 2+2=s by omega]at hu DN;have FU:lcs G 1≤d7 N u s:=(by by_contra hc;obtain ⟨a,ha,b,hb,hab⟩:=nT dC (kO N u s) hc;obtain ⟨u',o9,acI⟩:=Bw N Jq (by omega) hu DN ha hb hab;have:=J9 hp hG hM2 Mh x s (C9 N M Jq Eh hMN u' (s+1) o9 (by omega)) acI;omega);have ju:=C9 N M Jq Eh hMN u s hu (by omega);refine ⟨u,DN,hu,le_antisymm (tw N Eh u s) FU,ju,?_,Kh hp hG N hu⟩;have cT:ZA (u '' ZI s)⊔M≤ZA (x '' ZI s)⊔M:=(by refine sup_le ?_ YA;rw[ZE];rintro _ ⟨i,hi,rfl⟩;exact ZL (DN i (Y3.mp hi)));refine YZ cT ?_;exact (s7 hp.pos hM2 Mh x s).trans (tL hp hG M s ju)
end CoreFlag
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section CommForm
variable {G:Type u} [Group G]
abbrev bZ (p:ℕ) (G:Type u) [Group G]:Subgroup G:=ZA (ZF (λg:G=>g^p))⊔commutator G
abbrev pN (p:ℕ) (G:Type u) [Group G]:Subgroup G:=lcs G 2⊔ZA (ZF (λg:lcs G 1=> (g:G)^p))
lemma dG:commutator G=lcs G 1:=by rw[Wa];rfl
lemma cI (x y:G):⁅x,y⁆∈lcs G 1:=a8 (n:=0) (ZQ x) y
lemma dQ (p:ℕ):lcs G 2≤pN p G:=Wq
lemma j9 (p:ℕ):pN p G≤lcs G 1:=by refine sup_le (a9 (by norm_num)) ?_;rw[ZE];rintro _ ⟨g,rfl⟩;exact X4 _ g.2 p
lemma vk (p:ℕ):(pN p G).Normal:=ew (n:=1) (dQ p) (j9 p)
lemma A8 (g y:G) (n:ℕ):⁅g^n,y⁆*(⁅g,y⁆^n)⁻¹∈lcs G 2:=by
 induction n with
 | zero=>simp
 | succ n ih=>have hc:⁅g,⁅g^n,y⁆⁆∈lcs G 2:=bD (n:=1) g (cI _ _);have e:⁅g^(n+1),y⁆*(⁅g,y⁆^(n+1))⁻¹=⁅g,⁅g^n,y⁆⁆*(⁅g^n,y⁆*(⁅g,y⁆^n)⁻¹):=(by rw[Vh g n,g6,Xq];group);rw[e];exact Yw _ hc ih
lemma xQ (p:ℕ) (g y:G):⁅g^p,y⁆∈pN p G:=by have h1:=dQ p (A8 g y p);have h2:⁅g,y⁆^p∈pN p G:=(by refine (YA:_≤pN p G) (ZD ?_);exact ⟨⟨⁅g,y⁆,cI g y⟩,rfl⟩);have e:⁅g^p,y⁆=⁅g^p,y⁆*(⁅g,y⁆^p)⁻¹*⁅g,y⁆^p:=(by group);rw[e];exact Yw _ h1 h2
lemma o_ (p:ℕ) {φ:G} (hφ:φ∈bZ p G) (y:G):⁅φ,y⁆∈pN p G:=by
 haveI:=vk (G:=G) p;suffices h:bZ p G≤zn (pN p G) y from b7 (h hφ)
 refine sup_le ?_ ?_;(· rw[ZE];rintro _ ⟨g,rfl⟩;exact b7 (xQ p g y));· intro c hc;rw[dG]at hc;exact dQ p (bD (n:=1) y hc)
lemma w9 (p:ℕ) (x x' y:G)
    (h:x'*x⁻¹∈ZA (ZF (λg:G=>g^p))⊔commutator G):
    ⁅x',y⁆*⁅x,y⁆⁻¹∈
      lcs G 2⊔ZA (ZF (λg:lcs G 1=> (g:G)^p)):=by
  haveI:=vk (G:=G) p
  obtain ⟨φ,hφ,rfl⟩:∃ φ∈bZ p G,x'=φ*x:=⟨x'*x⁻¹,h,by group⟩
  have h1:⁅φ,⁅x,y⁆⁆∈pN p G:=dQ p (bD (n:=1) φ (cI _ _))
  have h2:⁅x,y⁆*⁅φ,y⁆*⁅x,y⁆⁻¹∈pN p G:=(vk (G:=G) p).conj_mem _ (o_ p hφ y) _
  have e:⁅φ*x,y⁆*⁅x,y⁆⁻¹=⁅φ,⁅x,y⁆⁆*(⁅x,y⁆*⁅φ,y⁆*⁅x,y⁆⁻¹):=by rw[g6];group
  rw[e]
  exact Yw _ h1 h2
lemma E9 (p:ℕ) (x y y':G)
    (h:y'*y⁻¹∈ZA (ZF (λg:G=>g^p))⊔commutator G):
    ⁅x,y'⁆*⁅x,y⁆⁻¹∈
      lcs G 2⊔ZA (ZF (λg:lcs G 1=> (g:G)^p)):=by
  have hu:=w9 p y y' x h
  have e:⁅x,y'⁆*⁅x,y⁆⁻¹=⁅y',x⁆⁻¹*(⁅y',x⁆*⁅y,x⁆⁻¹)⁻¹*⁅y',x⁆⁻¹⁻¹:=by rw[← commutatorElement_inv y' x, ← commutatorElement_inv y x];group
  rw[e]
  exact (vk (G:=G) p).conj_mem _ (Pd _ hu) _
lemma Fy (p:ℕ) (x x' y:G):
    ⁅x *x',y⁆*(⁅x,y⁆*⁅x',y⁆)⁻¹∈
      lcs G 2⊔ZA (ZF (λg:lcs G 1=> (g:G)^p)):=by
  have h1:⁅x,⁅x',y⁆⁆∈lcs G 2:=bD (n:=1) x (cI _ _)
  have h2:⁅⁅x',y⁆,⁅x,y⁆⁆∈lcs G 2:=a8 (n:=1) (cI _ _) _
  have e:⁅x*x',y⁆*(⁅x,y⁆*⁅x',y⁆)⁻¹=⁅x,⁅x',y⁆⁆*⁅⁅x',y⁆,⁅x,y⁆⁆:=by rw[g6];simp only[commutatorElement_def];group
  rw[e]
  exact dQ p (Yw _ h1 h2)
lemma Dv (p:ℕ) (x y y':G):
    ⁅x,y *y'⁆*(⁅x,y⁆*⁅x,y'⁆)⁻¹∈
      lcs G 2⊔ZA (ZF (λg:lcs G 1=> (g:G)^p)):=by
  have h1:⁅y,⁅x,y'⁆⁆∈lcs G 2:=bD (n:=1) y (cI _ _)
  have e:⁅x,y *y'⁆*(⁅x,y⁆*⁅x,y'⁆)⁻¹=⁅x,y⁆*⁅y,⁅x,y'⁆⁆*⁅x,y⁆⁻¹:=by rw[jT];group
  rw[e]
  exact (vk (G:=G) p).conj_mem _ (dQ p h1) _
lemma MW (p:ℕ):
    lcs G 1≤ZA (ZF (λxy:G×G=> ⁅xy.1,xy.2⁆))⊔
      (lcs G 2⊔ZA (ZF (λg:lcs G 1=> (g:G)^p))):=by
  show ⁅lcs G 0,⊤⁆≤_
  rw[YC]
  intro a _ b _
  exact ZL (ZD ⟨(a,b),rfl⟩)
end CommForm
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section BurnsideGeneral
variable {G:Type u} [Group G]
lemma o5 {H:Subgroup G} (h:commutator G≤H):H.Normal:=⟨λn hn g=>by
    have hc:⁅g,n⁆∈H:=h (by rw[Wa];intro c hc);have e:g*n*g⁻¹=⁅g,n⁆*n:=(by rw[commutatorElement_def];group);rw[e]
    exact H.mul_mem hc hn⟩
lemma Dj {M:Subgroup G} [M.Normal] (hM:IsCoatom M) (x:G⧸M):x =1∨YY x =⊤:=by obtain ⟨g,rfl⟩:=Z1 x;obtain ⟨K,hK⟩:∃ K:Subgroup G,K=Subgroup.comap (ZG M) (YY (g:G⧸M)):=⟨_,rfl⟩;have hMK:M≤K:=(by intro m hm;rw[hK,Zd,Yh,(Yb m).mpr hm];exact Ym _);have NY:g∈K:=(by rw[hK,Zd,Yh];exact Xn _);rcases eq_or_lt_of_le hMK with (h | h);(· left;rw[Yb,h];exact NY);· right;have hKt:=hM.2 K h;rw[Yn];intro y _;obtain ⟨y,rfl⟩:=Z1 y;have hy:y∈K:=(by rw[hKt];exact ZQ y);rw[hK,Zd,Yh]at hy;exact hy
lemma f9 (p:ℕ) (y:G):y^p∈bZ p G:=ZL (ZD ⟨y,rfl⟩)
abbrev abG (G:Type u) [Group G]:Subgroup (Abelianization G):=(frattini G).map ZH
abbrev jw (G:Type u) [Group G]:Type u:=Abelianization G⧸abG G
def dN (G:Type u) [Group G]:G→*jw G:=(ZG (abG G)).comp ZH
lemma j_:Zu (dN G):=by intro x;obtain ⟨a,rfl⟩:=Z1 x;obtain ⟨g,hg⟩:=Z1 (a:G⧸commutator G);refine ⟨g,?_⟩;rw[← hg];rfl
end BurnsideGeneral
section Burnside
variable {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Group G] [Finite G]
lemma M9 (hG:IsPGroup p G) {M:Subgroup G} (hM:IsCoatom M):M.Normal:=by have:=hG.isNilpotent;exact RJ M Group.normalizerCondition_of_isNilpotent hM
lemma Ly (hG:IsPGroup p G) {M:Subgroup G} (hM:IsCoatom M):bZ p G≤M:=by have:=M9 hG hM;have hQ:IsPGroup p (G⧸M):=hG.to_quotient M;have hnt:ZB (G⧸M)≠1:=(by intro h1;apply hM.1;rw[← Subgroup.index_eq_one];exact h1);have xB:p∣ZB (G⧸M):=hQ.card_eq_or_dvd.resolve_left hnt;obtain ⟨x,hx⟩:=exists_prime_orderOf_dvd_card' p xB;have Mj:x≠1:=(by intro h;rw[h,orderOf_one]at hx;exact hp.out.one_lt.ne hx);have hxt:YY x =⊤:=(Dj hM x).resolve_left Mj;have cZ:ZB (G⧸M)=p:=(by rw[← hx, ← Oj,hxt,Yq]);have wc:∀ a b:G⧸M,a*b=b*a:=(by intro a b;have ha:a∈YY x:=(by rw[hxt];exact ZQ a);have hb:b∈YY x:=(by rw[hxt];exact ZQ b);obtain ⟨i,rfl⟩:=Vz.mp ha;obtain ⟨j,rfl⟩:=Vz.mp hb;exact (Commute.zpow_zpow_self x i j).eq);refine sup_le ?_ ?_;(· rw[ZE];rintro _ ⟨g,rfl⟩;rw[Xm, ← Yb,VE, ← cZ];exact Tz);· rw[Wa,YC];intro a _ b _;have e:=Yd (ZG M) a b;simp only[Yh]at e;rw[← Yb,e,commutatorElement_eq_one_iff_mul_comm];exact wc _ _
lemma AR {g:G} (hg:g∉bZ p G):∃ H:Subgroup G,IsCoatom H∧g∉H:=by have:Finite (Subgroup G):=YM (λH:Subgroup G=> (H:Set G)) WR;obtain ⟨H,⟨hPH,hgH⟩,BG⟩:=(wellFounded_gt (α:=Subgroup G)).has_min {H:Subgroup G | bZ p G≤H∧g∉H} ⟨bZ p G,YI,hg⟩;have key:∀ K:Subgroup G,H<K→ g∈K:=(by intro K hK;by_contra NY;exact BG K ⟨hPH.trans hK.le,NY⟩ hK);have:H.Normal:= o5 (YA.trans hPH);refine ⟨H,⟨λh=>hgH (by rw[h]; exact ZQ g),λK hK=>?_⟩,hgH⟩;rw[Yn];intro y _;by_cases hyH:y∈H;(· exact hK.le hyH);· exact hK.le hyH;have hgs:=key _ f8;rw[Subgroup.mem_sup_of_normal_left]at hgs;obtain ⟨h,hh,z,hz,hhz⟩:=hgs;obtain ⟨k,rfl⟩:=Vz.mp hz;have NY:=key K hK;by_cases hpk:(p:ℤ)∣k;(· exfalso;obtain ⟨m,rfl⟩:=hpk;apply hgH;rw[← hhz];refine H.mul_mem hh (hPH ?_);rw[Ty,Wr];exact PN _ (f9 p y) m);· have hyk:y^k∈K:=(by have e:y^k=h⁻¹*g:=(by rw[← hhz];group);rw[e];exact K.mul_mem (K.inv_mem (hK.le hh)) NY);have hyp:y^(p:ℤ)∈K:=(by rw[Wr];exact hK.le (hPH (f9 p y)));have acx:Int.gcd k (p:ℤ)=1:=(by have hnd:¬ p∣k.natAbs:=(λh'=>hpk (Int.ofNat_dvd_left.mpr h'));have hc:Nat.Coprime p k.natAbs:=(Tn hp.out).mpr hnd;exact hc.symm);have e:y=(y^k)^(Int.gcdA k (p:ℤ))*(y^(p:ℤ))^(Int.gcdB k (p:ℤ)):=(by rw[← Ty, ← Ty, ← Ob, ← Int.gcd_eq_gcd_ab,acx,PO,zpow_one]);rw[e];exact K.mul_mem (K.zpow_mem hyk _) (K.zpow_mem hyp _)
lemma eD (hG:IsPGroup p G):frattini G=bZ p G:=by apply le_antisymm;(· exact hK.le hyH;by_contra hgn;obtain ⟨H,hH,hgH⟩:=AR hgn;exact hgH (frattini_le_coatom hH hg));· show bZ p G≤ ⨅ a∈{H:Subgroup G | IsCoatom H},a;exact le_iInf₂ λM hM=>Ly hG hM
lemma JG (hG:IsPGroup p G):(dN G).ker= frattini G:=by have hc:commutator G≤frattini G:=(by rw[eD hG];exact YA);rw[dN, ← Rk,Yc,UN,X6,sup_eq_left.mpr hc]
lemma e8 {s:Set G} (h:ZA s⊔frattini G=⊤):ZA s=⊤:=by have:Finite (Subgroup G):=YM (λH:Subgroup G=> (H:Set G)) WR;exact frattini_nongenerating h
lemma lJ (hG:IsPGroup p G):ZB (G⧸frattini G)=p^ZP G:=by
 classical
 have:NeZero p:=⟨hp.out.ne_zero⟩;have kC:=JG hG;have hpow:∀ x:Additive (jw G),p•x =0:=(by intro x;obtain ⟨g,hg⟩:=j_ (ZK x);have h1:ZK x^p=1:=(by rw[← hg, ← map_pow, ← Zm,kC,eD hG];exact f9 p g);show ZC (ZK x^p)=ZC 1;rw[h1]);have:Module (ZMod p) (Additive (jw G)):=Vi hpow;have:Finite (jw G):=Zl (dN G) j_;have:Finite (Additive (jw G)):=inferInstance;have:Module.Free (ZMod p) (Additive (jw G)):=Tu (ZMod p) (Additive (jw G));have:Yv (ZMod p) (Additive (jw G)):=inferInstance;have adN:ZB (G⧸frattini G)=ZB (Additive (jw G)):=(by have e:=Z9 (Xw (dN G) j_).toEquiv;rw[kC]at e;exact e);have cZ:ZB (Additive (jw G))=p^WU (ZMod p) (Additive (jw G)):=(by rw[YO (K:=ZMod p) (V:=Additive (jw G)),Xf]);rw[adN,cZ];congr 1;apply le_antisymm
 ·
   obtain ⟨S,hSc,hS⟩:=Sj G
   let T:Finset (Additive (jw G)):=S.image (λg=>ZC (dN G g))
   have oW :ZS (ZMod p) (T:Set (Additive (jw G)))=⊤:=by
    rw[Submodule.eq_top_iff'];intro v;obtain ⟨g,hg⟩:=j_ (ZK v)
    let K :Subgroup G:=
      { carrier :={x | ZC (dN G x)∈
          ZS (ZMod p) (T:Set (Additive (jw G)))}
        mul_mem':=λ{a b} ha hb=>by show ZC (dN G (a*b))∈ZS (ZMod p) (T:Set (Additive (jw G)));rw[YN,ofMul_mul];exact R8 _ ha hb
        one_mem':=by show ZC (dN G 1)∈ZS (ZMod p) (T:Set (Additive (jw G)));rw[WO,ofMul_one];exact XV _
        inv_mem':=λ{a} ha=>by
          show ZC (dN G a⁻¹)∈ZS (ZMod p) (T:Set (Additive (jw G)));rw[WA,ofMul_inv]
          exact R9 _ ha }
    have hK:ZA (S:Set G)≤K:=(by rw[ZE];intro x hx;exact Z3 (Yt.mpr (UF (λg:G=>ZC (dN G g)) hx)));have NY:g∈K:=hK (by rw[hS]; exact ZQ g);have hv:v=ZC (dN G g):=(by rw[hg,ofMul_toMul]);rw[hv];exact NY
   have h1:(T:Set (Additive (jw G))).finrank (ZMod p)≤T.card:= finrank_span_finset_le_card T
   unfold Set.finrank at h1
   rw[oW,TV]at h1
   exact h1.trans (Uz.trans hSc.le)
 ·
   let b:=Module.finBasis (ZMod p) (Additive (jw G))
   choose lift hlift using λi=>j_ (G:=G) (ZK (b i))
   let S:Finset G:=Zb.image lift
   have d5 :ZA (S:Set G)=⊤:=by
    apply e8;rw[Yn];intro x _
    let W :Submodule (ZMod p) (Additive (jw G)):=
      { carrier :={v | ∃ y∈ZA (S:Set G)⊔frattini G,
          ZC (dN G y)=v}
        add_mem':=by rintro _ _ ⟨y1,h1,rfl⟩ ⟨y2,h2,rfl⟩;exact ⟨y1*y2,Yw _ h1 h2,by rw[YN,ofMul_mul]⟩
        zero_mem':=⟨1,Ym _,by rw[WO,ofMul_one]⟩
        smul_mem':=by
          rintro c _ ⟨y,hy,rfl⟩;refine ⟨y^c.val,X4 _ hy _,?_⟩;conv_rhs=>rw[← PS c]
          rw[Uk,map_pow,ofMul_pow] }
    have hW:(⊤:Submodule (ZMod p) (Additive (jw G)))≤W:=(by rw[← b.span_eq,YJ];rintro _ ⟨i,rfl⟩;show ∃ y∈ZA (S:Set G)⊔frattini G,ZC (dN G y)=b i;refine ⟨lift i,ZL (ZD ?_),?_⟩;(· exact Yt.mpr (UF lift (Ze i)));· rw[hlift i,ofMul_toMul]);have cO:∃ y∈ZA (S:Set G)⊔frattini G,ZC (dN G y)=ZC (dN G x):=hW (XE (x:=ZC (dN G x)));obtain ⟨y,hy,hyx⟩:= cO;have aeK:dN G y=dN G x:=ZC.injective hyx;have hk:y⁻¹*x∈(dN G).ker :=(by rw[Zm,YN,WA,aeK,Od]);rw[kC]at hk;have e:x =y *(y⁻¹*x):=(by group);rw[e];exact Yw _ hy (ZO hk)
   calc Group.rank G≤S.card:=Group.rank_le d5
     _≤(Zb:Finset (Fin (WU (ZMod p) (Additive (jw G))))).card:=Uz
     _=_:=by rw[Y9,Z4]
lemma oR (hG:IsPGroup p G):ZB (G⧸bZ p G)=p^ZP G:=by rw[← lJ hG,eD hG]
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
lemma LX (K:Subgroup D):∀ (n:ℕ) (f:Fin n→D),(∀ i,f i∈K)→sprod n f∈K
  | 0,_,_=>by show (1:D)∈K;exact K.one_mem
  | n+1,f,h=>by show f 0*sprod n (λi=>f i.succ)∈K;exact K.mul_mem (h 0) (LX K n _ (λi=>h i.succ))
lemma Mo {E:Type v} [Group E] (φ:D→*E):∀ (n:ℕ) (f:Fin n→D),
    φ (sprod n f)=sprod n (λi=>φ (f i))
  | 0,_=>by show φ 1=1;exact WO φ
  | n+1,f=>by show φ (f 0*sprod n (λi=>f i.succ))=φ (f 0)*sprod n (λi=>φ (f i.succ));rw[YN,Mo φ n]
def gQ {n:ℕ} (X:Fin n→D) (e:Fin n→ℕ):D:=sprod n (λt=>X t^e t)
lemma aam {E:Type v} [Group E] (φ:D→*E) {n:ℕ} (X:Fin n→D) (e:Fin n→ℕ):φ (gQ X e)=gQ (λt=>φ (X t)) e:=by unfold gQ;rw[Mo];simp only[map_pow]
lemma wN {n:ℕ} (X:Fin n→D) (e:Fin n→ℕ) (T:Set (Fin n)) (h:∀ t,e t≠0→t∈T):gQ X e∈ZA (X '' T):=by unfold gQ;apply LX;intro t;show X t^e t∈_;by_cases ht:e t=0;(· rw[ht,XC];exact one_mem _);· rw[ht,XC];exact pow_mem cO _
lemma x9:∀ (n:ℕ) (f:Fin n→D),(∀ i,f i=1)→sprod n f=1
  | 0,_,_=>rfl
  | n+1,f,h=>by show f 0*sprod n (λi=>f i.succ)=1;rw[h 0,x9 n _ (λi=>h i.succ),Ws]
lemma DB:∀ (n:ℕ) (f:Fin n→D) (t:Fin n),(∀ i,i≠t→ f i=1)→
    sprod n f= f t
  | 0,_,t,_=>t.elim0
  | n+1,f,t,h=>by show f 0*sprod n (λi=>f i.succ)= f t;by_cases ht:t=0;(· rw[x9 n _ (λi=>h i.succ (by rw[ht]; exact Fin.succ_ne_zero i)),Uj,ht]);· rw[x9 n _ (λi=>h i.succ (by rw[ht]; exact Fin.succ_ne_zero i)),Uj,ht];rw[h 0 (λh0=>ht h0.symm),Ws];exact DB n _ t' (λi hi=>h i.succ (λh'=>hi (Fin.succ_injective _ h')))
lemma Mt:∀ (n:ℕ) (f g:Fin n→D),(∀ i j,f i≠1→ g j≠1→i<j)→
    sprod n f*sprod n g=sprod n (λi=>f i*g i)
  | 0,_,_,_=>by show (1:D)*1=1;rw[Ws]
  | n+1,f,g,h=>by show f 0*sprod n (λi=>f i.succ)*(g 0*sprod n (λi=>g i.succ))= f 0*g 0*sprod n (λi=>f i.succ*g i.succ);by_cases hg:g 0=1;(· rw[hg,Ws,Uj,UB];congr 1;exact Mt n _ _ (λi j hi hj=>TJ.mp (h _ _ hi hj)));· have hf:∀ i,f i=1:=(by intro i;by_contra hi;exact absurd (h i 0 hi hg) (Ou i));rw[x9 n _ (λi=>hf i.succ),hf 0];simp only[Ws];congr 1;congr 1;funext i;rw[hf i.succ,Ws]
lemma Lq {n:ℕ} (X:Fin n→D) (e1 e2:Fin n→ℕ) (h:∀ u v,e1 u≠0→e2 v≠0→u<v):gQ X e1*gQ X e2=gQ X (e1+e2):=by unfold gQ;rw[Mt];(· have hf:∀ i,f i=1:=(by intro i;by_contra hi;exact absurd (h i 0 hi hg) (Ou i));funext i;rw[V0,XI]);· intro i j hi hj;refine h i j (λh0=>hi ?_) (λh0=>hj ?_);(· simp only[h0,XC]);· simp only[h0,XC]
def delta {n:ℕ} (t:Fin n) (k:ℕ):Fin n→ℕ:=λu=>if u=t then k else 0
lemma Mr {n:ℕ} (X:Fin n→D) (t:Fin n) (k:ℕ):gQ X (delta t k)=X t^k:=by unfold gQ;rw[DB n _ t];(· simp only[h0,XC];rw[if_pos rfl]);· intro i hi;show X i^(if i=t then k else 0)=1;rw[if_neg hi,XC]
lemma ab8 {n:ℕ} (X:Fin n→D):gQ X (λ_=> 0)=1:=by unfold gQ;exact x9 n _ (λi=>XC _)
end SProd
section CardLe
variable {D:Type u} [Group D]
lemma qV (K:Subgroup D) (x:D) (q:ℕ) (hq:0<q) (tO:∀ y∈K,x*y *x⁻¹∈K) (hpow:x^q∈K) (S:Set D) (hS:S⊆insert x (K:Set D)):∀ z∈ZA S,∃ y∈K,∃ k:ℕ,z=y *x^k:=by
 have adQ:∀ m:ℕ,∀ y∈K,x^m*y *(x^m)⁻¹∈K:=by
  intro m;induction m with
  | zero=>intro y hy; simpa using hy
  | succ m ih=>
    intro y hy
    have:=tO _ (ih y hy)
    convert this using 1
    group
 intro z hz;induction hz using Subgroup.closure_induction_left with
 | one=>exact ⟨1,one_mem _,0,by simp⟩
 | mul_left g hg z hz ih=>
   obtain ⟨y,hy,k,rfl⟩:=ih
   rcases OO.mp (hS hg) with rfl | hg'
   · exact ⟨g*y *g⁻¹,tO y hy,k+1,by group⟩
   · exact ⟨g*y *g⁻¹,tO y hy,k+1,by group⟩
 | inv_mul_cancel g hg z hz ih=>
   obtain ⟨y,hy,k,rfl⟩:=ih
   rcases OO.mp (hS hg) with rfl | hg'
   · obtain ⟨q',rfl⟩:∃ q',q=q'+1:=⟨q - 1,by omega⟩;refine ⟨g^q'*((g^(q'+1))⁻¹*y)*(g^q')⁻¹,adQ q' _ (mul_mem (inv_mem hpow) hy),q'+k,?_⟩;group
   · exact ⟨g⁻¹*y,mul_mem (inv_mem hg') hy,k,by group⟩
lemma Dq [Finite D] (K:Subgroup D) (x:D) (q:ℕ) (hq:0<q) (tO:∀ y∈K,x*y *x⁻¹∈K) (hpow:x^q∈K) (S:Set D) (hS:S⊆insert x (K:Set D)):ZB (ZA S)≤ZB K*q:=by
 have key:∀ z∈ZA S,∃ yk:K×Fin q,z=(yk.1:D)*x^(yk.2:ℕ):=(by intro z hz;obtain ⟨y,hy,k,rfl⟩:=qV K x q hq tO hpow S hS z hz;refine ⟨(⟨y *(x^q)^(k/q),mul_mem hy (pow_mem hpow _)⟩,⟨k % q,VY _ hq⟩),?_⟩;show y *x^k=y *(x^q)^(k/q)*x^(k % q);rw[UB, ← WP, ← XI,W7]);choose F hF using key
 have eW:Zw (λz:ZA S=>F z.1 z.2):=by
   intro z z' h;have h':F z.1 z.2=F z'.1 z'.2:=h;apply Zn
   calc z.1=((F z.1 z.2).1:D)*x^((F z.1 z.2).2:ℕ):=hF _ _
     _=((F z'.1 z'.2).1:D)*x^((F z'.1 z'.2).2:ℕ):=by rw[h']
     _=z'.1:=(hF _ _).symm
 have hc:=Z7 _ eW;rwa[W2,Xx]at hc
lemma Jx (T:Set D) (x:D) (h:∀ z∈T,x*z*x⁻¹∈ZA T):∀ y∈ZA T,x*y *x⁻¹∈ZA T:=by intro y hy;have cT:ZA T≤(ZA T).comap (MulAut.conj x).toMonoidHom:=(by rw[ZE];intro z hz;exact h z hz);simpa using cT hy
lemma yJ [Finite D] {n:ℕ} (X:Fin n→D) (q:Fin n→ℕ)
    (hq:∀ t,0<q t) (prec:Fin n→Fin n→Prop)
    (O8:∀ t,¬ prec t t) (Qu:∀ t u,prec t u→¬ prec u t)
    (oH:∀ S:Finset (Fin n),S.Nonempty→∃ t∈S,∀ u∈S,u≠t→prec t u)
    (hpow:∀ t,X t^q t∈ZA (X '' {u | prec t u}))
    (tO:∀ t u,prec t u→X t *X u*(X t)⁻¹∈ZA (X '' {u | prec t u})):
    ∀ S:Finset (Fin n),(∀ t∈S,∀ u,prec t u→u∈S)→
      ZB (ZA (X '' (S:Set (Fin n))))≤∏ t∈S,q t:=by
  suffices h:∀ k,∀ S:Finset (Fin n),S.card=k→(∀ t∈S,∀ u,prec t u→u∈S)→ZB (ZA (X '' (S:Set (Fin n))))≤∏ t∈S,q t from λS hS=>h _ S rfl hS
  intro k
  induction k with
  | zero=>
    intro S hS _
    rw[PV.mp hS]
    simp
  | succ k ih=>
    intro S hS hup
    have d6:S.Nonempty:=SY.mp (by omega)
    obtain ⟨t,JO,JR⟩:= oH S d6
    have acB:∀ t'∈S.erase t,∀ u,prec t' u→u∈S.erase t:=by intro t' je u hu;have NA:=X7 je;have abX:=WE je;refine Wg.mpr ⟨?_,hup t' NA u hu⟩;rintro rfl;exact Qu _ _ (JR t' NA abX) hu
    have cZ:(S.erase t).card=k:=by rw[RK JO];omega
    have hK:=ih (S.erase t) cZ acB
    have acL:ZA (X '' {u | prec t u})≤ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))):=by apply ZW;rintro _ ⟨u,hu,rfl⟩;have o9:prec t u:=hu;refine ⟨u,?_,rfl⟩;rw[Yt];refine Wg.mpr ⟨?_,hup t JO u o9⟩;rintro rfl;exact O8 _ o9
    have adl:=Jx (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))) (X t) (by rintro _ ⟨u,hu,rfl⟩;rw[Yt]at hu;have qK:=WE hu;have huS:=X7 hu;exact acL (tO t u (JR u huS qK)))
    have hS':X '' (S:Set (Fin n))⊆
        insert (X t) ((ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))):
          Subgroup D):Set D):=by
     rintro _ ⟨u,hu,rfl⟩
     rw[Yt]at hu
     by_cases qK:u=t
     · obtain ⟨q',rfl⟩:∃ q',q=q'+1:=⟨q - 1,by omega⟩;exact RW _ _
     · exact acL (tO t u (JR u huS qK));rw[Yt];exact Wg.mpr ⟨qK,hu⟩
    have ad_:=Dq _ (X t) (q t) (hq t) adl (acL (hpow t)) _ hS'
    calc ZB (ZA (X '' (S:Set (Fin n))))
        ≤ZB (ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))))*q t:=ad_
      _≤(∏ u∈S.erase t,q u)*q t:=Za _ hK
      _=∏ u∈S,q u:=by rw[mul_comm,Ud S q JO]
lemma Kd [Finite D] {n:ℕ} (X:Fin n→D) (q:Fin n→ℕ)
    (prec:Fin n→Fin n→Prop) (Qu:∀ t u,prec t u→¬ prec u t)
    (oH:∀ S:Finset (Fin n),S.Nonempty→∃ t∈S,∀ u∈S,u≠t→prec t u)
    (hnot:∀ t k,0<k→k<q t→X t^k∉ZA (X '' {u | prec t u})):
    ∀ S:Finset (Fin n),(∀ t∈S,∀ u,prec t u→u∈S)→
      ∏ t∈S,q t≤ZB (ZA (X '' (S:Set (Fin n)))):=by
  suffices h:∀ k,∀ S:Finset (Fin n),S.card=k→(∀ t∈S,∀ u,prec t u→u∈S)→∏ t∈S,q t≤ZB (ZA (X '' (S:Set (Fin n)))) from λS hS=>h _ S rfl hS
  intro k
  induction k with
  | zero=>
    intro S hS _
    rw[PV.mp hS]
    simp
  | succ k ih=>
    intro S hS hup
    have d6:S.Nonempty:=SY.mp (by omega)
    obtain ⟨t,JO,JR⟩:= oH S d6
    have acB:∀ t'∈S.erase t,∀ u,prec t' u→u∈S.erase t:=by intro t' je u hu;have NA:=X7 je;have abX:=WE je;refine Wg.mpr ⟨?_,hup t' NA u hu⟩;rintro rfl;exact Qu _ _ (JR t' NA abX) hu
    have cZ:(S.erase t).card=k:=by rw[RK JO];omega
    have hK:=ih (S.erase t) cZ acB
    have hKL:ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n)))≤ZA (X '' (S:Set (Fin n))):=by apply ZW;rintro _ ⟨u,hu,rfl⟩;exact ⟨u,Yt.mpr (X7 (Yt.mp hu)),rfl⟩
    have hKs:ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n)))≤ZA (X '' {u | prec t u}):=by apply ZW;rintro _ ⟨u,hu,rfl⟩;have o9:=Yt.mp hu;exact ⟨u,JR u (X7 o9) (WE o9),rfl⟩
    have hxL:X t∈ZA (X '' (S:Set (Fin n))):=ZD ⟨t,Yt.mpr JO,rfl⟩
    have eW :Zw
        (fun yk:ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n)))×
            Fin (q t)=>
          (⟨(yk.1:D)*X t^(yk.2:ℕ),mul_mem (hKL yk.1.2) (pow_mem hxL _)⟩:
            ZA (X '' (S:Set (Fin n))))):=by
      intro a b h
      have heq:(a.1:D)*X t^(a.2:ℕ)=(b.1:D)*X t^(b.2:ℕ):= congrArg Y0 h
      have hkk:(a.2:ℕ)=b.2:=by by_contra d6;rcases Nat.lt_or_gt_of_ne d6 with (f8 | f8);(· have e1:X t^((b.2:ℕ) - a.2)=(b.1:D)⁻¹*a.1:=(by rw[pow_sub _ f8.le,eq_mul_inv_of_mul_eq heq];group);have cO:X t^((b.2:ℕ) - a.2)∈ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))):=(by rw[e1];exact mul_mem (inv_mem b.1.2) a.1.2);have vT:=b.2.isLt;exact hnot t _ (by omega) (by omega) (hKs cO));· have e1:X t^((b.2:ℕ) - a.2)=(b.1:D)⁻¹*a.1:=(by rw[pow_sub _ f8.le,eq_mul_inv_of_mul_eq heq];group);have cO:X t^((a.2:ℕ) - b.2)∈ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))):=(by rw[e1];exact mul_mem (inv_mem a.1.2) b.1.2);have ha2:=a.2.isLt;exact hnot t _ (by omega) (by omega) (hKs cO)
      have hy:(a.1:D)=b.1:=by rw[hkk]at heq;exact Wb heq
      exact Vw (Zn hy) (YQ hkk)
    have hc:=Z7 _ eW
    rw[W2,Xx]at hc
    calc ∏ u∈S,q u=(∏ u∈S.erase t,q u)*q t:=by
          rw[mul_comm,Ud S q JO]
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
def s4 (d:aO) (t k:Fin d.n):Prop:=(d.lv t=0∧d.lv k=0∧t<k)∨(d.lv t=1∧k.val≤(d.df t).2.val)∨(2≤d.lv t∧k.val<d.s)
structure r8 (d:aO):Prop where
  mono:∀ t u:Fin d.n,t≤u→d.lv t≤d.lv u
  zC:d.s≤d.n
  core:∀ t:Fin d.n,t.val<d.s→d.lv t=0
  y8:∀ t,1≤d.lv t→d.lv (d.df t).1+1=d.lv t
  k_:∀ t,1≤d.lv t→(d.df t).2.val<d.s
  pI:∀ t,d.lv t=1→(d.df t).1< (d.df t).2
structure Valid (d:aO):Prop extends r8 d where
  JJ:∀ t u,d.b t u≠0→d.prec t u
  Aw:∀ t k u,d.c t k u≠0→d.lv t<d.lv u
def Bounded (p:ℕ) (d:aO):Prop:=(∀ t u,d.b t u<p^d.a u)∧(∀ t k u,d.c t k u<p^d.a u)
lemma Gk (d:aO) (t:Fin d.n):¬ d.prec t t:=by unfold prec;omega
lemma Cj (d:aO) (t u:Fin d.n) (h:d.prec t u):¬ d.prec u t:=by unfold prec at *;omega
lemma GZ (d:aO) (S:Finset (Fin d.n)) (hS:S.Nonempty):∃ t∈S,∀ u∈S,u≠t→d.prec t u:=by obtain ⟨t0,ht0,ad2⟩:=RY S d.lv hS;have hT:(S.filter (λu=>d.lv u=d.lv t0)).Nonempty:=⟨t0,ZJ.mpr ⟨ht0,rfl⟩⟩;obtain ⟨t,htT,BG⟩:=W3 _ (λu:Fin d.n=>u.val) hT;obtain ⟨JO,htl⟩:=ZJ.mp htT;refine ⟨t,JO,λu huS qK=>?_⟩;have h1:=ad2 u huS;unfold prec;by_cases hl:d.lv u=d.lv t0;(· have h2:=BG u (ZJ.mpr ⟨huS,hl⟩);have h3:u.val≠t.val:=(λh=>qK (YQ h));right;constructor;(· omega);· have jN:u.val≤t.val:=h2;omega);· left;omega
end aO
structure iQ (p:ℕ) (d:aO) {G:Type u} [Group G] (X:Fin d.n→G):Prop where
  card:ZB G=p^(∑ t,d.a t)
  gen:ZA (ZF X)=⊤
  GQ:∀ t,1≤d.lv t→X t=⁅X (d.df t).1,X (d.df t).2⁆
  pow:∀ t,X t^(p^d.a t)=gQ X (d.b t)
  EZ:∀ t k,d.lv t=0→d.lv k=0→t<k→⁅X t,X k⁆=gQ X (d.c t k)
  Kw:∀ t k:Fin d.n,d.lv t=1→k.val≤(d.df t).2.val→⁅X t,X k⁆=gQ X (d.c t k)
  Ku:∀ t k:Fin d.n,2≤d.lv t→k.val<d.s→⁅X t,X k⁆=gQ X (d.c t k)
end Data
section CardData
variable {D:Type u} [Group D]
abbrev jf (d:aO) (Z:Fin d.n→D) (v:ℕ):Set D:=Z '' {t | d.lv t=v}
def dL (d:aO) (Z:Fin d.n→D) (k:ℕ):D:=if h:k<d.n then Z ⟨k,h⟩ else 1
lemma tQ (d:aO) (Z:Fin d.n→D) {k:ℕ} (h:k<d.n):dL d Z k=Z ⟨k,h⟩:=by unfold dL;rw[dif_pos h]
lemma LY (d:aO) (Z:Fin d.n→D) (k:Fin d.n):dL d Z k.val=Z k:=tQ d Z k.isLt
def Kq (d:aO):Set (ℕ×ℕ):={ab | ∃ t,d.lv t=1∧ab=((d.df t).1.val,(d.df t).2.val)}
lemma zz (d:aO) {ab:ℕ×ℕ}:ab∈Kq d↔∃ t,d.lv t=1∧ab=((d.df t).1.val,(d.df t).2.val):=Vt
lemma abn (d:aO) (hd:d.r8) (t:Fin d.n) (ht:1≤d.lv t):(d.df t).1.val<t.val:=by have h1:=hd.y8 t ht;by_contra afV;have h2:=hd.mono t (d.df t).1 (T7.mpr (by omega));omega
lemma oY (d:aO) (hd:d.r8) (Z:Fin d.n→D) (lV:∀ t,1≤d.lv t→Z t=⁅Z (d.df t).1,Z (d.df t).2⁆):∀ t,Z t∈lcs D (d.lv t):=by refine Lg ?_;intro t ih;by_cases h0:d.lv t=0;(· rw[h0,lcs_zero];exact ZQ _);· rw[h0,lcs_zero];have ad9:=ih (d.df t).1 (abn d hd t h1);rw[← hd.y8 t h1,lV t h1];exact a8 ad9 _
lemma CX (d:aO) (hd:d.r8) (Z:Fin d.n→D) (d5:ZA (ZF Z)=⊤) (hN:∃ N,lcs D N=⊥) (lV:∀ t,1≤d.lv t→Z t=⁅Z (d.df t).1,Z (d.df t).2⁆) (acr :∀ i k,d.lv i=0→d.lv k=0→⁅Z i,Z k⁆∈ZA (jf d Z 1)⊔lcs D 2) (acn:∀ t k:Fin d.n,d.lv t=1→k.val≤(d.df t).2.val→⁅Z t,Z k⁆∈ZA (jf d Z 2)⊔lcs D 3) (ab5:∀ t k:Fin d.n,2≤d.lv t→k.val<d.s→⁅Z t,Z k⁆∈ZA (jf d Z (d.lv t+1))⊔lcs D (d.lv t+2)):∀ w,1≤w→lcs D w≤ZA (Z '' {u | w≤d.lv u}):=by have kq:= oY d hd Z lV;have hu:∀ k:Fin d.n,dL d Z k.val=Z k:=LY d Z;have hP:∀ ab∈Kq d,ab.1<ab.2∧ab.2<d.s:=(by intro ab hab;obtain ⟨t,ht,rfl⟩:=(zz d).mp hab;exact ⟨XS.mp (hd.pI t ht),hd.k_ t (by omega)⟩);have F5:jf d Z 1=(λab:ℕ×ℕ=> ⁅dL d Z ab.1,dL d Z ab.2⁆) '' Kq d:=(by ext x;constructor;(· rintro ⟨t,ht,rfl⟩;have je:d.lv t=1:=ht;refine ⟨((d.df t).1.val,(d.df t).2.val),(zz d).mpr ⟨t,je,rfl⟩,?_⟩;show ⁅dL d Z (d.df t).1.val,dL d Z (d.df t).2.val⁆=Z t;rw[hu,hu,lV t (by omega)]);· rintro ⟨ab,hab,rfl⟩;obtain ⟨t,ht,rfl⟩:=(zz d).mp hab;refine ⟨t,ht,?_⟩;show Z t=⁅dL d Z (d.df t).1.val,dL d Z (d.df t).2.val⁆;rw[hu,hu];exact lV t (by omega));have lX:∀ w,1≤w→∀ x∈jf d Z (w+1),∃ y∈ZA (jf d Z w),∃ b<d.s,x =⁅y,dL d Z b⁆:=(by intro w hw x hx;obtain ⟨t,ht,rfl⟩:=hx;have je:d.lv t=w+1:=ht;have h1:1≤d.lv t:=(by omega);have ha:d.lv (d.df t).1=w:=(by have:=hd.y8 t h1; omega);refine ⟨Z (d.df t).1,ZD ⟨(d.df t).1,ha,rfl⟩,(d.df t).2.val,hd.k_ t h1,?_⟩;rw[hu];exact lV t h1);have A9:ZA (jf d Z 0)⊔lcs D 1=⊤:=(by rw[Yn, ← d5,ZE];rintro _ ⟨t,rfl⟩;by_cases h0:d.lv t=0;(· exact ZL (ZD ⟨t,h0,rfl⟩));· exact ZL (ZD ⟨t,h0,rfl⟩));have hH1:∀ x∈jf d Z 0,∀ y∈jf d Z 0,⁅x,y⁆∈ZA (jf d Z 1)⊔lcs D 2:=(by rintro _ ⟨i,hi,rfl⟩ _ ⟨k,hk,rfl⟩;exact acr i k hi hk);have hH2:∀ ab∈Kq d,∀ k≤ab.2,⁅⁅dL d Z ab.1,dL d Z ab.2⁆,dL d Z k⁆∈ZA (jf d Z 2)⊔lcs D 3:=(by intro ab hab k hk;obtain ⟨t,ht,rfl⟩:=(zz d).mp hab;have kV:k≤(d.df t).2.val:=hk;have CY:k<d.n:=(by have:=hd.k_ t (by omega);have:=hd.zC;omega);show ⁅⁅dL d Z (d.df t).1.val,dL d Z (d.df t).2.val⁆,dL d Z k⁆∈_;rw[hu,hu, ← lV t (by omega),tQ d Z CY];exact acn t ⟨k,CY⟩ ht kV);have hH3:∀ w,2≤w→∀ x∈jf d Z w,∀ k<d.s,⁅x,dL d Z k⁆∈ZA (jf d Z (w+1))⊔lcs D (w+2):=(by rintro w hw _ ⟨t,ht,rfl⟩ k hk;have je:d.lv t=w:=ht;have CY:k<d.n:=lt_of_lt_of_le hk hd.zC;rw[tQ d Z CY];have acG:=ab5 t ⟨k,CY⟩ (by omega) hk;rwa[je]at acG);obtain ⟨N,hN⟩:=hN;have Np:=KZ d.s (dL d Z) (jf d Z 0) (Kq d) (jf d Z) hP F5 lX A9 hH1 hH2 hH3 N hN;intro w hw;refine Wz (Np w hw) ?_;rw[ZE];intro x hx;simp only[Set.mem_iUnion,P5,exists_prop]at hx;obtain ⟨v,hv,t,ht,rfl⟩:=hx;have je:d.lv t=v:=ht;exact ZD ⟨t,(show w≤d.lv t by omega),rfl⟩
lemma J_ [Finite D] {p:ℕ} (hp:0<p) (d:aO) (hd:d.Valid) (Z:Fin d.n→D) (d5:ZA (ZF Z)=⊤) (hN:∃ N,lcs D N=⊥) (lV:∀ t,1≤d.lv t→Z t=⁅Z (d.df t).1,Z (d.df t).2⁆) (hpow:∀ t,Z t^(p^d.a t)∈ZA (Z '' {u | d.prec t u})) (hc0:∀ t k,d.lv t=0→d.lv k=0→t<k→⁅Z t,Z k⁆∈ZA (Z '' {u | d.lv t<d.lv u})) (l8:∀ t k:Fin d.n,d.lv t=1→k.val≤(d.df t).2.val→⁅Z t,Z k⁆∈ZA (Z '' {u | d.lv t<d.lv u})) (vP:∀ t k:Fin d.n,2≤d.lv t→k.val<d.s→⁅Z t,Z k⁆∈ZA (Z '' {u | d.lv t<d.lv u})):ZB D ≤p^(∑ t,d.a t):=by have kq:= oY d hd.tor8 Z lV;have qg:∀ (P Q:Fin d.n→Prop),(∀ u,P u→Q u)→ZA (Z '' {u | P u})≤ZA (Z '' {u | Q u}):=(λP Q h=>ZW (by rintro _ ⟨u,hu,rfl⟩; exact ⟨u,h u hu,rfl⟩));have Nq:∀ w,1≤w→ZA (Z '' {u | w≤d.lv u})≤ZA (jf d Z w)⊔lcs D (w+1):=(by intro w hw;rw[ZE];rintro _ ⟨t,ht,rfl⟩;have je:w≤d.lv t:=ht;rcases Xc w (d.lv t) with (afU | FU);(· exact ZO (a9 (D:=D) (show w+1≤d.lv t by omega) (kq t)));· exact ZO (a9 (D:=D) (show w+1≤d.lv t by omega) (kq t)));have acr :∀ i k,d.lv i=0→d.lv k=0→⁅Z i,Z k⁆∈ZA (jf d Z 1)⊔lcs D 2:=(by intro i k gJ kV;rcases UC i k with (hik | rfl | hki);(· exact ZO (a9 (D:=D) (show w+1≤d.lv t by omega) (kq t)));(· exact ZO (a9 (D:=D) (show w+1≤d.lv t by omega) (kq t));exact one_mem _);· exact ZO (a9 (D:=D) (show w+1≤d.lv t by omega) (kq t));exact inv_mem (Nq 1 YI (qg _ _ (λu hu=>by omega) (hc0 k i kV gJ hki))));have acn:∀ t k:Fin d.n,d.lv t=1→k.val≤(d.df t).2.val→⁅Z t,Z k⁆∈ZA (jf d Z 2)⊔lcs D 3:=(λt k ht hk=>Nq 2 (by omega) (qg _ _ (λu hu=>by omega) (l8 t k ht hk)));have ab5:∀ t k:Fin d.n,2≤d.lv t→k.val<d.s→⁅Z t,Z k⁆∈ZA (jf d Z (d.lv t+1))⊔lcs D (d.lv t+2):=(by intro t k ht hk;have acG:=Nq (d.lv t+1) (by omega) (qg _ _ (λu hu=>by omega) (vP t k ht hk));rwa[show d.lv t+1+1=d.lv t+2 by omega]at acG);have gd:=CX d hd.tor8 Z d5 hN lV acr acn ab5;have tO:∀ t u,d.prec t u→Z t *Z u*(Z t)⁻¹∈ZA (Z '' {u | d.prec t u}):=(by intro t u htu;have he:Z t *Z u*(Z t)⁻¹=⁅Z t,Z u⁆*Z u:=(by simp only[commutatorElement_def];group);rw[he];refine mul_mem ?_ (ZD ⟨u,htu,rfl⟩);have h1:=gd (d.lv u+1) (by omega) (bD (Z t) (kq u));refine qg _ _ (λu' o9=>?_) h1;have ae3:d.lv u+1≤d.lv u':= o9;have afj:d.lv t<d.lv u∨(d.lv t=d.lv u∧u.val<t.val):=htu;exact XD (by omega));have cZ:=yJ Z (λt=>p^d.a t) (λt=>Y7 hp _) d.prec d.Gk d.Cj d.GZ hpow tO Zb (λ_ _ _ _=>Ze _);have qv:∏ t∈(Zb:Finset (Fin d.n)),(λt=>p^d.a t) t=p^(∑ t,d.a t):=XG _ _ _;rw[Vd,RZ,d5,Yq]at cZ;exact cZ.trans (VG qv)
end CardData
section Rigid
variable {G G':Type u} [Group G] [Group G']
lemma Fe [Finite G] [Finite G'] [XR G] [XR G'] {p:ℕ} (hp:0<p) (d:aO) (hd:d.Valid) (X:Fin d.n→G) (X':Fin d.n→G') (h:iQ p d X) (h':iQ p d X'):ZB (diagSub X X')≤p^(∑ t,d.a t):=by
 have hF:∀ e,qN X X' (gQ (jK X X') e)=gQ X e:=(λe=>aam _ _ _);have hS:∀ e,qQ X X' (gQ (jK X X') e)=gQ X' e:=(λe=>aam _ _ _);have nU:∀ (x:diagSub X X') (e:Fin d.n→ℕ),qN X X' x =gQ X e→ qQ X X' x =gQ X' e→x =gQ (jK X X') e:=(by intro x e h1 h2;apply Qw X X';(· rw[h1,hF]);· rw[h2,hS]);refine J_ hp d hd (jK X X') (JP X X') ?_ ?_ ?_ ?_ ?_ ?_;(· exact Yk.mp inferInstance);· intro t ht;apply Qw X X';(· simp only[Yd,pU];exact h.GQ t ht);· simp only[Yd,pJ];exact h'.GQ t ht
 · exact Yk.mp inferInstance
   rw [nU (jK X X' t^(p^d.a t)) (d.b t) (by simp only[map_pow,pU]; exact h.pow t)
     (by simp only[map_pow,pJ]; exact h'.pow t)]
   exact wN _ _ _ (λu hu=>hd.JJ t u hu)
 · intro t k ht hk NU
   rw [nU ⁅jK X X' t,jK X X' k⁆ (d.c t k) (by simp only[Yd,pU]; exact h.EZ t k ht hk NU)
     (by simp only[Yd,pJ]; exact h'.EZ t k ht hk NU)]
   exact wN _ _ _ (λu hu=>hd.Aw t k u hu)
 · intro t k ht hk
   rw [nU ⁅jK X X' t,jK X X' k⁆ (d.c t k) (by simp only[Yd,pU]; exact h.Kw t k ht hk)
     (by simp only[Yd,pJ]; exact h'.Kw t k ht hk)]
   exact wN _ _ _ (λu hu=>hd.Aw t k u hu)
 · intro t k ht hk
   rw [nU ⁅jK X X' t,jK X X' k⁆ (d.c t k) (by simp only[Yd,pU]; exact h.Ku t k ht hk)
     (by simp only[Yd,pJ]; exact h'.Ku t k ht hk)]
   exact wN _ _ _ (λu hu=>hd.Aw t k u hu)
lemma MO {p:ℕ} (hp:p.Prime) [Finite G] [Finite G'] (d:aO) (hd:d.Valid) (X:Fin d.n→G) (X':Fin d.n→G') (h:iQ p d X) (h':iQ p d X'):Nonempty (G≃*G'):=by have:Fact p.Prime:=⟨hp⟩;have:XR G:=(Z8 h.card).isNilpotent;have:XR G':=(Z8 h'.card).isNilpotent;have hK:=Fe hp.pos d hd X X' h h';have vh:TB (qN X X'):=(Qj X X' h.gen).bijective_of_nat_card_le (by rw[h.card]; exact hK);have vT:TB (qQ X X'):=(NV X X' h'.gen).bijective_of_nat_card_le (by rw[h'.card]; exact hK);exact ⟨(Rm (qN X X') vh).symm.trans (Rm (qQ X X') vT)⟩
end Rigid
section Layers
variable {G:Type u} [Group G]
def jG (d:aO) (w j:ℕ):Set (Fin d.n):={u | w<d.lv u∨(w=d.lv u∧u.val<j)}
lemma d9 (d:aO) {w j:ℕ} {u:Fin d.n}:u∈jG d w j↔w<d.lv u∨(w=d.lv u∧u.val<j):=Vt
noncomputable def fD (p:ℕ) (d:aO) (X:Fin d.n→G) (t:Fin d.n):ℕ:=sInf {a:ℕ | X t^(p^a)∈ZA (X '' jG d (d.lv t) t.val)}
def CZ (p:ℕ) (d:aO) (X:Fin d.n→G) (w j:ℕ):Prop:=∀ z∈ZA (X '' jG d w j),∃ e:Fin d.n→ℕ,(∀ u,e u≠0→u∈jG d w j)∧(∀ u,e u<p^fD p d X u)∧z=gQ X e
variable {p m:ℕ} (d:aO) (X:Fin d.n→G)
lemma pO [Finite G] (hG:ZB G=p^m) (t:Fin d.n):X t^(p^fD p d X t)∈ZA (X '' jG d (d.lv t) t.val):=by have d6:{a:ℕ | X t^(p^a)∈ZA (X '' jG d (d.lv t) t.val)}.Nonempty:=(by refine ⟨m,?_⟩;show X t^(p^m)∈ZA (X '' jG d (d.lv t) t.val);rw[← hG,Tz];exact one_mem _);exact Wt d6
lemma aaQ [Finite G] (hp:p.Prime) (hG:ZB G=p^m) (t:Fin d.n) (k:ℕ) (C5:0<k) (hk:k<p^fD p d X t):X t^k∉ZA (X '' jG d (d.lv t) t.val):=by intro cO;have h2:X t^(p^m)∈ZA (X '' jG d (d.lv t) t.val):=(by rw[← hG,Tz];exact one_mem _);obtain ⟨e, -,he⟩:=(Yr hp).mp (Nat.gcd_dvd_right k (p^m));have h3:X t^(Nat.gcd k (p^m))∈ZA (X '' jG d (d.lv t) t.val):=(by have h4:X t^((Nat.gcd k (p^m):ℕ):ℤ)∈ZA (X '' jG d (d.lv t) t.val):=(by rw[OV,Ob,Ty,Ty,Wr,Wr];exact mul_mem (Oc cO _) (Oc h2 _));rwa[Wr]at h4);rw[he]at h3;have cT:fD p d X t≤e:=Wi h3;have xB:p^e∣k:=(by rw[← he];exact Nat.gcd_dvd_left k (p^m));have h5:p^e≤k:=Nat.le_of_dvd C5 xB;have h6:p^fD p d X t≤p^e:=Zk hp.pos cT;exact absurd (lt_of_lt_of_le (Vr h5 hk) h6) (Ut _)
lemma GC (kq:∀ t,X t∈lcs G (d.lv t)) (gd:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})) (w j:ℕ):(ZA (X '' jG d w j)).Normal:=by refine ew (n:=w) ?_ ?_;(· refine (gd (w+1) (by omega)).trans (ZW ?_);rintro _ ⟨u,hu,rfl⟩;exact ⟨u,XD hu,rfl⟩);· refine (gd (w+1) (by omega)).trans (ZW ?_);rintro _ ⟨u,hu,rfl⟩;have o9:=(d9 d).mp hu;exact a9 (D:=G) (show w≤d.lv u by omega) (kq u)
lemma Mv {w j w' j':ℕ} (h:jG d w j=jG d w' j') (H:CZ p d X w' j'):CZ p d X w j:=by unfold CZ at *;rw[h];exact H
lemma abK (hp:0<p) {w:ℕ} (j:ℕ) (h:∀ u:Fin d.n,d.lv u<w):CZ p d X w j:=by intro z hz;have adf:jG d w j= ∅ :=(by ext u;simp only[d9,UR,iff_false];have:=h u;omega);rw[adf,Set.image_empty,RM,WV]at hz;refine ⟨λ_=> 0,λu hu=> (hu rfl).elim,λu=>Y7 hp _,?_⟩;rw[hz,ab8]
lemma aci {w:ℕ} (H:CZ p d X (w+1) d.n):CZ p d X w 0:=by refine Mv d X ?_ H;ext u;simp only[d9];have:=u.isLt;constructor;(· intro h;omega);· intro h;omega
lemma acD [Finite G] (hp:p.Prime) (hG:ZB G=p^m) (hd:d.r8) (kq:∀ t,X t∈lcs G (d.lv t)) (gd:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})) {w j:ℕ} (hj:CZ p d X w j) (h0:CZ p d X w 0):CZ p d X w (j+1):=by
  have f8:∀ u v:Fin d.n,d.lv u<d.lv v→u<v:=(by intro u v h;by_contra hc;have:=hd.mono v u (not_lt.mp hc);omega);by_cases n7:∃ t:Fin d.n,t.val=j∧d.lv t=w;swap;(· refine Mv d X ?_ hj;ext u;simp only[d9];constructor;(· rintro (h | ⟨h1,h2⟩);(· exact XD h);· exact XD h;rcases Xc u.val j with (h3 | h3);(· exact h3);· exact h3);· exact XD h;(· exact XD h);· exact XD h);obtain ⟨t,rfl,rfl⟩:=n7;intro z hz;have hq:0<p^fD p d X t:=Y7 hp.pos _;have hK:=GC d X kq gd (d.lv t) t.val;have hS:X '' jG d (d.lv t) (t.val+1)⊆insert (X t) ((ZA (X '' jG d (d.lv t) t.val):Subgroup G):Set G):=(by rintro _ ⟨u,hu,rfl⟩;by_cases qK:u=t;(· rw[qK];exact RW _ _);· refine U8 _ (ZD ⟨u,?_,rfl⟩);have o9:=(d9 d).mp hu;have d6:u.val≠t.val:=(λh=>qK (YQ h));exact (d9 d).mpr (by omega));obtain ⟨y,hy,k,rfl⟩:=qV _ (X t) _ hq (λy hy=>hK.conj_mem y hy (X t)) (pO d X hG t) _ hS z hz
  obtain ⟨y',O2,k',kV,hyk⟩:∃ y'∈ZA (X '' jG d (d.lv t) t.val),
      ∃ k'<p^fD p d X t,y *X t^k=y'*X t^k':=
    ⟨y *(X t^(p^fD p d X t))^(k/p^fD p d X t),
      mul_mem hy (pow_mem (pO d X hG t) _),k % p^fD p d X t,VY _ hq,
      by rw[UB, ← WP, ← XI,W7]⟩
  rw[hyk];obtain ⟨e',Qy,aeL,rfl⟩:=hj y' O2;have oG:gQ X e'=gQ X (λu=>if d.lv u=d.lv t then e' u else 0)*gQ X (λu=>if d.lv u=d.lv t then 0 else e' u):=(by rw[Lq];(· congr 1;funext u;simp only[V0];split_ifs<;>simp);· intro u v hu hv;apply f8;have hu1:d.lv u=d.lv t:=(by by_contra hc;apply hu;show (if d.lv u=d.lv t then e' u else 0)=0;rw[if_neg hc]);have Nw:d.lv v≠d.lv t∧e' v≠0:=(by by_cases hc:d.lv v=d.lv t;(· exfalso;apply hv;show (if d.lv v=d.lv t then 0 else e' v)=0;rw[if_pos hc]);· exfalso;show (if d.lv v=d.lv t then 0 else e' v)=0;rw[if_neg hc,h0]);have:=(d9 d).mp (Qy v Nw.2);omega);have aen:gQ X (λu=>if d.lv u=d.lv t then 0 else e' u)∈ZA (X '' jG d (d.lv t) 0):=(by refine wN X _ _ (λv hv=>?_);have Nw:d.lv v≠d.lv t∧e' v≠0:=(by by_cases hc:d.lv v=d.lv t;(· exfalso;apply hv;show (if d.lv v=d.lv t then 0 else e' v)=0;rw[if_pos hc]);· exfalso;show (if d.lv v=d.lv t then 0 else e' v)=0;rw[if_neg hc,h0]);have:=(d9 d).mp (Qy v Nw.2);exact (d9 d).mpr (by omega));have hh:(X t^k')⁻¹*gQ X (λu=>if d.lv u=d.lv t then 0 else e' u)*X t^k'∈ZA (X '' jG d (d.lv t) 0):=(by have:=(GC d X kq gd (d.lv t) 0).conj_mem _ aen (X t^k')⁻¹;rwa[inv_inv]at this);obtain ⟨eH,hHS,hHb,hH⟩:=h0 _ hh;have h1:∀ u v,(λu=>if d.lv u=d.lv t then e' u else 0) u≠0→delta t k' v≠0→u<v:=(by intro u v hu hv;have hvt:v=t:=(by by_contra hc;apply hv;show (if v=t then k' else 0)=0;rw[if_neg hc]);have hu1:d.lv u=d.lv t∧e' u≠0:=(by by_cases hc:d.lv u=d.lv t;(· refine ⟨hc,λh0=>hu ?_⟩;show (if d.lv u=d.lv t then e' u else 0)=0;rw[if_pos hc,h0]);· refine ⟨hc,λh0=>hu ?_⟩;apply hu;show (if d.lv u=d.lv t then e' u else 0)=0;rw[if_neg hc]);have:=(d9 d).mp (Qy u hu1.2);rw[hvt,XS];omega);have h2:∀ u v,((λu=>if d.lv u=d.lv t then e' u else 0)+delta t k') u≠0→eH v≠0→u<v:=(by intro u v hu hv;apply f8;have L9:=(d9 d).mp (hHS v hv);have o9:d.lv u=d.lv t:=(by by_contra hc;have qK:u≠t:=(λh=>hc (by rw[h]));apply hu;simp only[V0,delta,if_neg hc,if_neg qK,add_zero]);omega);refine ⟨(λu=>if d.lv u=d.lv t then e' u else 0)+delta t k'+eH,?_,?_,?_⟩;(· intro u hu;rw[d9];by_cases h3:eH u=0;(· by_cases qK:u=t;(· right;rw[qK];exact ⟨rfl,by omega⟩);· right;by_cases hc:d.lv u=d.lv t;(· rw[if_pos hc]at hL;have:=(d9 d).mp (Qy u hL);omega);· rw[if_neg hc]at hL;exact absurd rfl hL);· by_cases qK:u=t;omega);(· intro u;show (if d.lv u=d.lv t then e' u else 0)+delta t k' u+eH u<p^fD p d X u;by_cases hc:d.lv u=d.lv t;(· have hH0:eH u=0:=(by by_contra d6;have:=(d9 d).mp (hHS u d6);omega);by_cases qK:u=t;(· have he0:e' u=0:=(by by_contra d6;have:=(d9 d).mp (Qy u d6);rw[qK]at this;omega);rw[if_pos hc,he0,hH0,qK];simpa[delta] using kV);· rw[if_pos hc,hH0];simpa[delta,qK] using aeL u);· have hH0:eH u=0:=(by by_contra d6;have:=(d9 d).mp (hHS u d6);omega);rw[if_neg hc];simpa[delta,qK] using hHb u);· intro u;group
lemma LO [Finite G] (hp:p.Prime) (hG:ZB G=p^m) (hd:d.r8) (kq:∀ t,X t∈lcs G (d.lv t)) (gd:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})):∀ w j,CZ p d X w j:=by
  obtain ⟨M,hM⟩:∃ M,∀ u:Fin d.n,d.lv u<M:=⟨Zb.sup d.lv+1,λu=>VL (Ol (Ze u))⟩
  have key:∀ k w,M≤w+k→∀ j,CZ p d X w j:=by
   intro k;induction k with
   | zero=>
     intro w hw j
     exact abK d X hp.pos j (λu=>lt_of_lt_of_le (hM u) (by omega))
   | succ k ih=>
     intro w hw
     have h0:CZ p d X w 0:=aci d X (ih (w+1) (by omega) d.n)
     intro j
     induction j with
     | zero=>exact h0
     | succ j ihj=>exact acD d X hp hG hd kq gd ihj h0
  exact λw j=>key M w (by omega) j
lemma K6 [Finite G] (hp:p.Prime) (hG:ZB G=p^m) (d5:ZA (ZF X)=⊤) (kq:∀ t,X t∈lcs G (d.lv t)) (gd:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})):ZB G=p^(∑ t,fD p d X t):=by have qv:∏ t∈(Zb:Finset (Fin d.n)),(λt=>p^fD p d X t) t=p^(∑ t,fD p d X t):=XG _ _ _;have tO:∀ t u,d.prec t u→X t *X u*(X t)⁻¹∈ZA (X '' {u | d.prec t u}):=(by intro t u htu;have he:X t *X u*(X t)⁻¹=⁅X t,X u⁆*X u:=(by simp only[commutatorElement_def];group);rw[he];refine mul_mem ?_ (ZD ⟨u,htu,rfl⟩);have h1:=gd (d.lv u+1) (by omega) (bD (X t) (kq u));refine ZW ?_ h1;rintro _ ⟨u',o9,rfl⟩;refine ⟨u',?_,rfl⟩;have ae3:d.lv u+1≤d.lv u':= o9;have afj:d.lv t<d.lv u∨(d.lv t=d.lv u∧u.val<t.val):=htu;exact XD (by omega));have cT:=yJ X (λt=>p^fD p d X t) (λt=>Y7 hp.pos _) d.prec d.Gk d.Cj d.GZ (λt=>pO d X hG t) tO Zb (λ_ _ _ _=>Ze _);have FU:=Kd X (λt=>p^fD p d X t) d.prec d.Cj d.GZ (λt k C5 hk=>aaQ d X hp hG t k C5 hk) Zb (λ_ _ _ _=>Ze _);rw[Vd,RZ,d5,Yq]at cT FU;rw[← qv];exact le_antisymm cT FU
lemma Nk [Finite G] (hp:p.Prime) (hG:ZB G=p^m) (hd:d.r8)
    (d5:ZA (ZF X)=⊤)
    (lV:∀ t,1≤d.lv t→X t=⁅X (d.df t).1,X (d.df t).2⁆)
    (gd:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})):
    ∃ (b:Fin d.n→Fin d.n→ℕ) (c:Fin d.n→Fin d.n→Fin d.n→ℕ),
      ({ d with a:= fD p d X,b:=b,c:= c }:aO).Valid∧
      ({ d with a:= fD p d X,b:=b,c:= c }:aO).Bounded p∧
      iQ p ({ d with a:= fD p d X,b:=b,c:= c }:aO) X:=by
  have kq:= oY d hd X lV
  have hnf:=LO d X hp hG hd kq gd
  have hb:∀ t,∃ e:Fin d.n→ℕ,(∀ u,e u≠0→d.prec t u)∧(∀ u,e u<p^fD p d X u)∧X t^(p^fD p d X t)=gQ X e:=λt=>hnf (d.lv t) t.val _ (pO d X hG t)
  have hc:∀ t k,∃ e:Fin d.n→ℕ,(∀ u,e u≠0→d.lv t<d.lv u)∧(∀ u,e u<p^fD p d X u)∧⁅X t,X k⁆=gQ X e:=by intro t k;have cO:⁅X t,X k⁆∈ZA (X '' jG d (d.lv t) 0):=(by have h1:=gd (d.lv t+1) (by omega) (a8 (kq t) (X k));refine ZW ?_ h1;rintro _ ⟨u,hu,rfl⟩;exact ⟨u,XD hu,rfl⟩);obtain ⟨e,he1,he2,he3⟩:=hnf _ _ _ cO;refine ⟨e,λu hu=>?_,he2,he3⟩;have:=(d9 d).mp (he1 u hu);omega
  choose b hb using hb
  choose c hc using hc
  refine ⟨b,c,?_,⟨λt u=> (hb t).2.1 u,λt k u=> (hc t k).2.1 u⟩,?_⟩
  · exact ⟨⟨hd.mono,hd.zC,hd.core,hd.y8,hd.k_,hd.pI⟩,λt u h=> (hb t).1 u h,λt k u h=> (hc t k).1 u h⟩
  · exact ⟨K6 d X hp hG d5 kq gd,d5,lV,λt=> (hb t).2.2,λt k _ _ _=> (hc t k).2.2,λt k _ _=> (hc t k).2.2,λt k _ _=> (hc t k).2.2⟩
end Layers
section Frattini
variable {G:Type u} [Group G]
def adx (A B:Subgroup G) [B.Normal] (p:ℕ)
    (hc:∀ x∈A,∀ y∈A,ZG B x*ZG B y=
      ZG B y *ZG B x):Subgroup (G⧸B) where
  carrier :={z | ∃ a∈A,z=ZG B a^p}
  mul_mem':=by rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩;show ∃ c∈A,ZG B a^p*ZG B b^p=ZG B c^p;refine ⟨a*b,A.mul_mem ha hb,?_⟩;rw[YN,Commute.mul_pow (hc a ha b hb) p]
  one_mem':=by show ∃ c∈A,(1:G⧸B)=ZG B c^p;exact ⟨1,A.one_mem,by rw[WO,one_pow]⟩
  inv_mem':=by rintro _ ⟨a,ha,rfl⟩;show ∃ c∈A,(ZG B a^p)⁻¹=ZG B c^p;exact ⟨a⁻¹,A.inv_mem ha,by rw[WA,inv_pow]⟩
lemma D4 [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) (A B:Subgroup G) [B.Normal] (ND:∀ x∈A,∀ y∈A,⁅x,y⁆∈B) (h:A≤B⊔ZA (ZF (λg:A=> (g:G)^p))):A≤B:=by
  classical
  have:Fact p.Prime:=⟨hp⟩;have:Finite (G⧸B):=Zl _ (YP B);have kC:∀ g:G,ZG B g=1↔g∈B:=λg=>(by rw[← Zm,Yc]);have hc:∀ x∈A,∀ y∈A,ZG B x*ZG B y=ZG B y *ZG B x:=(by intro x hx y hy;have h1:ZG B ⁅x,y⁆=1:=(kC _).mpr (ND x hx y hy);rw[Yd]at h1;exact commutatorElement_eq_one_iff_mul_comm.mp h1);have cT:A≤(adx A B p hc).comap (ZG B):=(by refine h.trans (sup_le ?_ ?_);(· intro b hb;show ∃ a'∈A,ZG B b=ZG B a' ^p;exact ⟨1,A.one_mem,by rw[WO,one_pow,(kC b).mpr hb]⟩);· intro b hb;rintro _ ⟨g,rfl⟩;show ∃ a'∈A,ZG B ((g:G)^p)=ZG B a' ^p;exact ⟨g,g.2,by rw[map_pow]⟩);have hAQ:∀ a∈A,∃ a'∈A,ZG B a=ZG B a' ^p:=(λa ha=>cT ha);have kF:Zu (λz:A.map (ZG B)=> (⟨(z:G⧸B)^p,pow_mem z.2 p⟩:A.map (ZG B))):=(by rintro ⟨y,hy⟩;obtain ⟨a,ha,rfl⟩:=Zp.mp hy;obtain ⟨a',vW,he⟩:=hAQ a ha;exact ⟨⟨ZG B a',V9 _ vW⟩,Zn he.symm⟩);have eW:=Finite.injective_iff_surjective.mpr kF;intro a ha;rw[← kC];by_contra d6;obtain ⟨k,hk⟩:=(Z8 hG).to_quotient B (ZG B a);have n7:∃ k,ZG B a^p^k=1:=⟨k,hk⟩;obtain ⟨k0,n6,oH⟩:∃ k0,ZG B a^p^k0=1∧∀ j<k0,ZG B a^p^j≠1:=⟨Nat.find n7,Nat.find_spec n7,λj hj=>Nat.find_min n7 hj⟩;have C5:k0≠0:=(by rintro rfl;rw[XC,pow_one]at n6;exact d6 n6);have hz:(ZG B a^p^(k0 - 1))^p=1:=(by rw[← WP, ← Xq,show k0 - 1+1=k0 by omega,n6]);have hzA:ZG B a^p^(k0 - 1)∈A.map (ZG B):=pow_mem (V9 _ ha) _;have heq:(⟨_,hzA⟩:A.map (ZG B))=⟨1,one_mem _⟩:=(by apply eW;apply Zn;show (ZG B a^p^(k0 - 1))^p=(1:G⧸B)^p;rw[hz,one_pow]);exact oH (k0 - 1) (by omega) (congrArg Y0 heq)
def dK (p:ℕ) (G:Type u) [Group G]:ℕ→ Subgroup G
  | 0=>bZ p G
  | w+1=>lcs G (w+2)⊔ZA (ZF (λg:lcs G (w+1)=> (g:G)^p))
lemma dE (p:ℕ):∀ w,lcs G (w+1)≤dK p G w
  | 0=>by show lcs G 1≤bZ p G;rw[← dG];exact YA
  | _+1=>Wq
lemma p7 (p:ℕ) (w:ℕ):dK p G (w+1)≤lcs G (w+1):=by show lcs G (w+2)⊔ZA (ZF (λg:lcs G (w+1)=> (g:G)^p))≤lcs G (w+1);refine sup_le (a9 (by omega)) ?_;rw[ZE];rintro _ ⟨g,rfl⟩;exact pow_mem g.2 p
lemma rT (p:ℕ):∀ (w:ℕ) (x:G),x∈lcs G w→x^p∈dK p G w
  | 0,x,_=>f9 p x
  | w+1,x,hx =>ZO (ZD ⟨⟨x,hx⟩,rfl⟩)
lemma j5 (p:ℕ) (w:ℕ) (T:Set G) (hT:T⊆lcs G w):(ZA T⊔dK p G w).Normal:=by rcases w with (_ | w);(· exact sI ((dE p 0).trans YA));· exact sI ((dE p 0).trans YA)
lemma B5 [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) (w:ℕ) (T:Set G) (hT:T⊆lcs G (w+1)) (h:lcs G (w+1)≤ZA T⊔dK p G (w+1)):lcs G (w+1)≤ZA T⊔lcs G (w+2):=by have hN:(ZA T⊔lcs G (w+2)).Normal:=ew (n:=w+1) YA (sup_le ((ZE _).mpr hT) (a9 (by omega)));refine D4 hp hG (lcs G (w+1)) _ ?_ ?_;(· intro x hx y hy;have h1:=d8 hx hy;exact ZO (a9 (D:=G) (show w+2≤w+1+(w+1)+1 by omega) h1));· rw[sup_assoc];exact h
lemma lQ [Finite G] {p:ℕ} (hp:0<p) (M:Subgroup G) (x:ℕ→G) (hN:∀ j,(ZA (x '' ZI j)⊔M).Normal) (Mh:∀ j,x j^p∈M):∀ j,ZB (ZA (x '' ZI j)⊔M:Subgroup G)≤p^j*ZB M:=by
 intro j;induction j with
 | zero=>
   have cT:ZA (x '' ZI 0)⊔M≤M:=by refine sup_le ?_ YI;rw[ZE];rintro _ ⟨i,hi,rfl⟩;exact absurd (Y3.mp hi) (Xt i)
   rw[XC,Ws]
   exact YK cT
 | succ j ih=>
   have:=hN j
   have cT:ZA (x '' ZI (j+1))⊔M≤(ZA (x '' ZI j)⊔M)⊔YY (x j):=by refine sup_le ?_ (YA.trans Wq);rw[ZE];rintro _ ⟨i,hi,rfl⟩;have gJ:i<j+1:=Y3.mp hi;by_cases hij:i<j;(· exact ZL (ZL (ZD ⟨i,Y3.mpr hij,rfl⟩)));· exact ZL (ZL (ZD ⟨i,Y3.mpr hij,rfl⟩));exact ZO (Xn (x j))
   have h1:=YK cT
   have h2:=sO (K:=ZA (x '' ZI j)⊔M) hp (ZO (Mh j))
   have h3:p*ZB (ZA (x '' ZI j)⊔M:Subgroup G)≤p*(p^j*ZB M):=Zt YI ih
   have e:p*(p^j*ZB M)=p^(j+1)*ZB M:=by rw[Xq];ring
   rw[← e]
   exact h1.trans (h2.trans h3)
end Frattini
section Greedy
variable {G:Type u} [Group G]
open Classical in
noncomputable def dD (c:ℕ→G) (K:Subgroup G):ℕ→Finset ℕ
  | 0=> ∅
  | j +1=>if c j∈ZA (c '' (dD c K j:Set ℕ))⊔K then dD c K j
      else insert j (dD c K j)
lemma rG (c:ℕ→G) (K:Subgroup G) (j:ℕ):
    (dD c K (j+1)=dD c K j∧c j∈ZA (c '' (dD c K j:Set ℕ))⊔K)∨
    (dD c K (j+1)=insert j (dD c K j)∧
      c j∉ZA (c '' (dD c K j:Set ℕ))⊔K):=by
 by_cases h:c j∈ZA (c '' (dD c K j:Set ℕ))⊔K
 · left;refine ⟨?_,h⟩;simp only[dD,if_pos h]
 · right;refine ⟨?_,h⟩;simp only[dD,if_neg h]
lemma qA (c:ℕ→G) (K:Subgroup G):∀ j,∀ i∈dD c K j,i<j
  | 0,i,hi=>by simp[dD]at hi
  | j+1,i,hi=>by rcases rG c K j with (⟨h, -⟩ | ⟨h, -⟩);(· rw[h]at hi;exact OW (qA c K j i hi));· rw[h,P6]at hi;rcases hi with (rfl | hi);(· exact Xh _);· exact Xh _
lemma rL (c:ℕ→G) (K:Subgroup G):
    ∀ d j i,i<j→(i∈dD c K (j+d)↔i∈dD c K j)
  | 0,_,_,_=>Vt
  | d+1,j,i,hij=>by rw[← rL c K d j i hij,show j+(d+1)=j+d+1 by omega];rcases rG c K (j+d) with (⟨h, -⟩ | ⟨h, -⟩);(· rw[h]);· rw[h,P6];constructor;(· rintro (h' | h');(· exact absurd h' (by omega));· exact h');· exact h'
lemma Mz (c:ℕ→G) (K:Subgroup G):
    ∀ j,∀ i<j,c i∈ZA (c '' (dD c K j:Set ℕ))⊔K
  | 0,i,hi=>absurd hi (Xt i)
  | j+1,i,hi=>by have qg:ZA (c '' (dD c K j:Set ℕ))⊔K≤ZA (c '' (dD c K (j+1):Set ℕ))⊔K:=(by refine sup_le_sup_right (ZW (TI ?_)) K;intro x hx;rcases rG c K j with (⟨h, -⟩ | ⟨h, -⟩);(· rw[h];exact hx);· rw[h];exact U8 _ hx);by_cases hij:i<j;(· exact qg (Mz c K j i hij));· exact qg (Mz c K j i hij);subst abi;rcases rG c K i with (⟨-,h'⟩ | ⟨h, -⟩);(· exact qg h');· exact qg h';rw[h,V5];exact RW _ _
lemma aaW (c:ℕ→G) (K:Subgroup G) {j i:ℕ} (hi:i∈dD c K j):c i∉ZA (c '' (dD c K i:Set ℕ))⊔K:=by have hij:=qA c K j i hi;obtain ⟨d,rfl⟩:∃ d,j=i+1+d:=⟨j - (i+1),by omega⟩;have h1:i∈dD c K (i+1):=(rL c K d (i+1) i (Xh i)).mp hi;rcases rG c K i with (⟨h, -⟩ | ⟨-,h'⟩);(· rw[h]at h1;exact absurd (qA c K i i h1) (Ut i));· exact h'
noncomputable def ez (S:Finset ℕ) (i:ℕ):ℕ:=
  if h:i<S.card then S.orderEmbOfFin rfl ⟨i,h⟩ else 0
lemma y3 (S:Finset ℕ) {i:ℕ} (h:i<S.card):ez S i∈S:=by unfold ez;rw[dif_pos h];exact Finset.orderEmbOfFin_mem S rfl _
lemma B4 (S:Finset ℕ) {i j:ℕ} (hij:i<j) (hj:j<S.card):ez S i<ez S j:=by unfold ez;rw[dif_pos (U7 hij hj),dif_pos hj];exact (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)
lemma abZ (S:Finset ℕ) {i j:ℕ} (hij:i≤j) (hj:j<S.card):ez S i≤ez S j:=by rcases Xc i j with (h | h);(· exact (B4 S h hj).le);· exact (B4 S h hj).le;subst abi;exact YI
lemma abC (S:Finset ℕ) {i j:ℕ} (hi:i<S.card) (hj:j<S.card) (h:ez S i=ez S j):i=j:=by rcases UC i j with (h' | h' | h');(· exact absurd h (B4 S h' hj).ne);(· exact h');· exact h'
lemma aa0 (S:Finset ℕ) {x:ℕ} (hx:x∈S):∃ i<S.card,ez S i=x:=by have hr :x∈ZF (S.orderEmbOfFin rfl):=(by rw[Vk];exact hx);obtain ⟨⟨i,hi⟩,rfl⟩:=hr;refine ⟨i,hi,?_⟩;unfold ez;rw[dif_pos hi]
structure lT (G:Type u) where
  r :ℕ
  x:ℕ→G
  l9:ℕ→ℕ
  gN:ℕ→ℕ
noncomputable def jY (c:ℕ→G) (K:Subgroup G) (N:ℕ) (pa co:ℕ→ℕ):lT G where
  r :=(dD c K N).card
  x:=λi=>if i< (dD c K N).card then c (ez (dD c K N) i) else 1
  l9:=λi=>pa (ez (dD c K N) i)
  gN:=λi=>co (ez (dD c K N) i)
variable (c:ℕ→G) (K:Subgroup G) (N:ℕ) (pa co:ℕ→ℕ)
lemma El {i:ℕ} (hi:i< (dD c K N).card):(jY c K N pa co).x i= c (ez (dD c K N) i):=if_pos hi
lemma QJ (i:ℕ):(jY c K N pa co).x i= c (ez (dD c K N) i)∨(jY c K N pa co).x i=1:=by by_cases hi:i< (dD c K N).card;(· exact XD (if_pos hi));· exact XU (if_neg hi)
lemma DZ {i i':ℕ} (hi:i< (dD c K N).card) (gJ:i'< i):ez (dD c K N) i'∈dD c K (ez (dD c K N) i):=by have h1:=B4 (dD c K N) gJ hi;have h2:=qA c K N _ (y3 _ hi);have h3:=y3 (dD c K N) (U7 gJ hi);have h4:=rL c K (N - ez (dD c K N) i) (ez (dD c K N) i) _ h1;rw[show ez (dD c K N) i+(N - ez (dD c K N) i)=N by omega]at h4;exact h4.mp h3
lemma wB {i:ℕ} (hi:i< (jY c K N pa co).r):(jY c K N pa co).x i∉ZA ((jY c K N pa co).x '' ZI i)⊔K:=by intro cO;have gJ:i< (dD c K N).card:=hi;rw[El c K N pa co gJ]at cO;apply aaW c K (y3 (dD c K N) gJ);refine (sup_le_sup_right (ZW ?_) K) cO;rintro _ ⟨i',QD,rfl⟩;have aas:i'< i:=QD;refine ⟨ez (dD c K N) i',DZ c K N gJ aas,?_⟩;exact (El c K N pa co (U7 aas gJ)).symm
lemma Ed {J:ℕ} (hJ:J≤N) {j:ℕ} (hj:j<J):
    c j∈ZA ((jY c K N pa co).x ''
      {i | i< (dD c K N).card∧ez (dD c K N) i<J})⊔K:=by
  refine (sup_le_sup_right (ZW ?_) K) (Mz c K J j hj)
  rintro _ ⟨y,hy,rfl⟩
  have hyJ:y<J:=qA c K J y hy
  have hyS:y∈dD c K N:=by have h1:=rL c K (N - J) J y hyJ;rw[show J+(N - J)=N by omega]at h1;exact h1.mpr hy
  obtain ⟨i,hi,rfl⟩:=aa0 _ hyS
  exact ⟨i,⟨hi,hyJ⟩,El c K N pa co hi⟩
lemma MA {j:ℕ} (hj:j<N):c j∈ZA ((jY c K N pa co).x '' ZI (jY c K N pa co).r)⊔K:=by refine (sup_le_sup_right (ZW ?_) K) (Ed c K N pa co YI hj);rintro _ ⟨i,⟨hi, -⟩,rfl⟩;exact ⟨i,hi,rfl⟩
end Greedy
section TheoremL
variable {G:Type u} [Group G]
def wY (s:ℕ) (u:ℕ→G):ℕ→ Set G
  | 0=> ∅
  | 1=> (λab:ℕ×ℕ=> ⁅u ab.1,u ab.2⁆) '' {ab | ab.1<ab.2∧ab.2<s}
  | w+2=> {x | ∃ y∈ZA (wY s u (w+1)),∃ b<s,x =⁅y,u b⁆}
lemma Iz (s:ℕ) (u:ℕ→G):∀ w,wY s u (w+1)⊆(lcs G (w+1):Set G)
  | 0=>by rintro _ ⟨ab, -,rfl⟩;exact cI _ _
  | w+1=>by rintro _ ⟨y,hy,b, -,rfl⟩;have O2:y∈lcs G (w+1):=(ZE _).mpr (Iz s u w) hy;exact a8 O2 _
lemma acg (s:ℕ) (u:ℕ→G) (H1:Set G) (A9:ZA H1⊔lcs G 1=⊤) (dC:lcs G 1≤ZA (wY s u 1)⊔lcs G 2):∀ w,1≤w→lcs G w≤ZA (wY s u w)⊔lcs G (w+1):=by refine Md s u H1 {ab | ab.1<ab.2∧ab.2<s} (wY s u) (λab hab=>hab) rfl ?_ A9 ?_ ?_ ?_;(· intro w hw x hx;obtain ⟨w',rfl⟩:∃ w',w=w'+1:=⟨w - 1,by omega⟩;exact hx);(· intro x _ y _;exact dC (cI x y));(· intro ab hab k hk;have kV:k<s:=Vr hk hab.2;refine ZL (ZD ?_);show ⁅⁅u ab.1,u ab.2⁆,u k⁆∈wY s u (0+2);exact ⟨⁅u ab.1,u ab.2⁆,ZD ⟨ab,hab,rfl⟩,k,kV,rfl⟩);· intro w hw x hx k hk;obtain ⟨w',rfl⟩:∃ w',w=w'+1:=⟨w - 1,by omega⟩;refine ZL (ZD ?_);show ⁅x,u k⁆∈wY s u (w'+2);exact ⟨x,ZD hx,k,hk,rfl⟩
end TheoremL
section Layers2
variable {G:Type u} [Group G]
def f7 (s w j:ℕ):ℕ:=if w=0 then j % s else j/s
def fO (s w j:ℕ):ℕ:=if w=0 then j/s else j % s
def dS (s:ℕ) (u:ℕ→G) (w:ℕ) (L:lT G) (j:ℕ):G:=
  if (w=0∧¬ f7 s w j<fO s w j)∨(w=1∧L.gN (f7 s w j)<fO s w j) then 1
  else ⁅L.x (f7 s w j),u (fO s w j)⁆
def cN (s w:ℕ) (L:lT G):ℕ:=if w=0 then s*s else L.r*s
lemma u7 {s j:ℕ}:f7 s 0 j=j % s:=if_pos rfl
lemma uu {s j:ℕ}:fO s 0 j=j/s:=if_pos rfl
lemma Ez {s:ℕ} {L:lT G}:cN s 0 L=s*s:=if_pos rfl
lemma LV {s w j:ℕ} (hw:w≠0):f7 s w j=j/s:=if_neg hw
lemma Lz {s w j:ℕ} (hw:w≠0):fO s w j=j % s:=if_neg hw
lemma acO {s w:ℕ} {L:lT G} (hw:w≠0):cN s w L=L.r*s:=if_neg hw
lemma abz (s:ℕ) (u:ℕ→G) (w:ℕ) (L:lT G) (j:ℕ) (h:¬ (w=0∧L.gN (j/s)<j % s)):dS s u (w+1) L j=⁅L.x (j/s),u (j % s)⁆:=by unfold dS;have hn:¬ ((w+1=0∧¬ f7 s (w+1) j<fO s (w+1) j)∨(w+1=1∧L.gN (f7 s (w+1) j)<fO s (w+1) j)):=(by rintro (h' | h');(· exact absurd h'.1 (by omega));· exact absurd h'.1 (by omega);obtain ⟨nZ,jN⟩:=h';exact h ⟨by omega,jN⟩);rw[if_neg hn,LV (show w+1≠0 by omega),Lz (show w+1≠0 by omega)]
lemma J8 (s:ℕ) (u:ℕ→G) (L:lT G) {j:ℕ} (h:j % s<j/s):dS s u 0 L j=⁅L.x (j % s),u (j/s)⁆:=by unfold dS;have hn:¬ (((0:ℕ)=0∧¬ f7 s 0 j<fO s 0 j)∨((0:ℕ)=1∧L.gN (f7 s 0 j)<fO s 0 j)):=(by rintro (h' | h');(· exact h'.2 (by rw[u7,uu]; exact h));· exact h'.2 (by rw[u7,uu]; exact h));rw[if_neg hn,u7,uu]
lemma aal {s A a b:ℕ} (ha:a<A) (hb:b<s):a*s+b<A*s:=lt_of_lt_of_le (Vm hb _) (by rw[← Nat.succ_mul]; exact Za _ ha)
lemma Ck {s a b:ℕ} (hb:b<s):(a*s+b)/s=a:=by rw[add_comm,Nat.add_mul_div_right _ _ (by omega:0<s),Nat.div_eq_of_lt hb,zero_add]
lemma Cc {s a b:ℕ} (hb:b<s):(a*s+b) % s=b:=by rw[add_comm,Nat.add_mul_mod_self_right,WD hb]
lemma MJ (s:ℕ) (u:ℕ→G) (hs:0<s) (w:ℕ) (L:lT G)
    (hr :w=0→s≤L.r) (K:Subgroup G) {i:ℕ}
    (hi:i< (jY (dS s u w L) K (cN s w L) (f7 s w) (fO s w)).r):
    (jY (dS s u w L) K (cN s w L) (f7 s w) (fO s w)).l9 i<L.r∧
    (jY (dS s u w L) K (cN s w L) (f7 s w) (fO s w)).gN i<s∧
    (w=0→(jY (dS s u w L) K (cN s w L) (f7 s w) (fO s w)).l9 i< (jY (dS s u w L) K (cN s w L) (f7 s w) (fO s w)).gN i)∧
    (jY (dS s u w L) K (cN s w L) (f7 s w) (fO s w)).x i=
      ⁅L.x ((jY (dS s u w L) K (cN s w L) (f7 s w) (fO s w)).l9 i),
        u ((jY (dS s u w L) K (cN s w L) (f7 s w) (fO s w)).gN i)⁆:=by
 have ju:=wB (dS s u w L) K (cN s w L) (f7 s w) (fO s w) hi
 have gJ:i< (dD (dS s u w L) K (cN s w L)).card:=hi
 have hj:=qA (dS s u w L) K (cN s w L) _ (y3 _ gJ)
 have hx:=El (dS s u w L) K (cN s w L) (f7 s w) (fO s w) gJ
 have d6:dS s u w L (ez (dD (dS s u w L) K (cN s w L)) i)≠1:=by intro h1;apply ju;rw[hx,h1];exact one_mem _
 have e1:(jY (dS s u w L) K (cN s w L) (f7 s w) (fO s w)).l9 i= f7 s w (ez (dD (dS s u w L) K (cN s w L)) i):=rfl
 have e2:(jY (dS s u w L) K (cN s w L) (f7 s w) (fO s w)).gN i= fO s w (ez (dD (dS s u w L) K (cN s w L)) i):=rfl
 rw[e1,e2,hx]
 generalize ez (dD (dS s u w L) K (cN s w L)) i=j at hj d6⊢
 have ads:¬ ((w=0∧¬ f7 s w j<fO s w j)∨(w=1∧L.gN (f7 s w j)<fO s w j)):=by intro hc;apply d6;unfold dS;rw[if_pos hc]
 have hcv:¬ (w=0∧¬ f7 s w j<fO s w j):=λhc=>ads (XD hc)
 have aeC:dS s u w L j=⁅L.x (f7 s w j),u (fO s w j)⁆:=by unfold dS;rw[if_neg ads]
 refine ⟨?_,?_,?_,aeC⟩
 · by_cases hw:w=0;(· subst hw;rw[u7];have h1:j % s<s:=VY _ hs;have h2:=hr rfl;omega);· rw[acO hw]at hj;rw[LV hw];exact (VT hs).mpr hj
 · by_cases hw:w=0;(· subst hw;rw[Ez]at hj;rw[uu];exact (VT hs).mpr hj);· rw[Lz hw];exact VY _ hs
 · intro hw;by_contra hc;exact hcv ⟨hw,hc⟩
lemma Qt (s:ℕ) (u:ℕ→G) (L:lT G) (K:Subgroup G) {i:ℕ}
    (hi:i< (jY (dS s u 1 L) K (cN s 1 L) (f7 s 1) (fO s 1)).r):
    ¬ L.gN ((jY (dS s u 1 L) K (cN s 1 L) (f7 s 1) (fO s 1)).l9 i)<
      (jY (dS s u 1 L) K (cN s 1 L) (f7 s 1) (fO s 1)).gN i:=by
 have ju:=wB (dS s u 1 L) K (cN s 1 L) (f7 s 1) (fO s 1) hi
 have gJ:i< (dD (dS s u 1 L) K (cN s 1 L)).card:=hi
 have hx:=El (dS s u 1 L) K (cN s 1 L) (f7 s 1) (fO s 1) gJ
 intro f8
 apply ju
 rw[hx]
 have hc:((1:ℕ)=0∧¬ f7 s 1 (ez (dD (dS s u 1 L) K (cN s 1 L)) i)<fO s 1 (ez (dD (dS s u 1 L) K (cN s 1 L)) i))∨((1:ℕ)=1∧L.gN (f7 s 1 (ez (dD (dS s u 1 L) K (cN s 1 L)) i))<fO s 1 (ez (dD (dS s u 1 L) K (cN s 1 L)) i)):=XU ⟨rfl,f8⟩
 have h1:dS s u 1 L (ez (dD (dS s u 1 L) K (cN s 1 L)) i)=1:=if_pos hc
 rw[h1]
 exact one_mem _
lemma zK (g y:G) (hg:g∈lcs G 1) (n:ℕ):⁅g^n,y⁆*(⁅g,y⁆^n)⁻¹∈lcs G 3:=by
 induction n with
 | zero=>simp
 | succ n ih=>have hc:⁅g,⁅g^n,y⁆⁆∈lcs G 3:=a9 (show 3≤1+(1+1)+1 by omega) (d8 hg (a8 (pow_mem hg n) y));have e:⁅g^(n+1),y⁆*(⁅g,y⁆^(n+1))⁻¹=⁅g,⁅g^n,y⁆⁆*(⁅g^n,y⁆*(⁅g,y⁆^n)⁻¹):=(by rw[Vh g n,g6,Xq];group);rw[e];exact Yw _ hc ih
lemma M6 (p:ℕ) (z:G) (hz:z∈dK p G 1) (g:G):⁅z,g⁆∈dK p G 2:=by haveI:(dK p G 2).Normal:=ew (n:=2) (dE p 2) (p7 p 1);have cT:dK p G 1≤zn (dK p G 2) g:=(by show lcs G 2⊔ZA (ZF (λy:lcs G 1=> (y:G)^p))≤_;refine sup_le ?_ ?_;(· intro x hx;exact m9.mpr (dE p 2 (bD g hx)));· rw[ZE];rintro _ ⟨y,rfl⟩;apply m9.mpr;apply b7;have h1:=zK (y:G) g y.2 p;have h2:⁅(y:G),g⁆^p∈dK p G 2:=rT p 2 _ (a8 y.2 g);have e:⁅(y:G)^p,g⁆=⁅(y:G)^p,g⁆*(⁅(y:G),g⁆^p)⁻¹*⁅(y:G),g⁆^p:=(by group);rw[e];exact Yw _ (dE p 2 h1) h2);exact b7 (m9.mp (cT hz))
noncomputable def aZ (p s:ℕ) (u:ℕ→G) (L0:lT G):ℕ→lT G
  | 0=>L0
  | w +1=>jY (dS s u w (aZ p s u L0 w)) (dK p G (w+1)) (cN s w (aZ p s u L0 w))
      (f7 s w) (fO s w)
variable (p s:ℕ) (u:ℕ→G) (L0:lT G)
lemma qI (w:ℕ):aZ p s u L0 (w+1)=jY (dS s u w (aZ p s u L0 w)) (dK p G (w+1)) (cN s w (aZ p s u L0 w)) (f7 s w) (fO s w):=rfl
lemma xT:aZ p s u L0 1=jY (dS s u 0 L0) (dK p G 1) (cN s 0 L0) (f7 s 0) (fO s 0):=rfl
lemma oK :∀ w i,(aZ p s u L0 w).x i∈lcs G w
  | 0,i=>by rw[lcs_zero];exact ZQ _
  | w + 1,i=>by
    rw[qI]
    rcases QJ (dS s u w (aZ p s u L0 w)) (dK p G (w+1))
        (cN s w (aZ p s u L0 w)) (f7 s w) (fO s w) i with h | h
    (· rw[h];unfold dS;split_ifs;(· exact one_mem _);· exact a8 (oK w _) _);· rw[h];exact one_mem _
lemma J7 (w:ℕ) {i:ℕ} (hi:i< (aZ p s u L0 (w+1)).r):
    (aZ p s u L0 (w+1)).x i∉
      ZA ((aZ p s u L0 (w+1)).x '' ZI i)⊔dK p G (w+1):=by
 rw[qI]at hi⊢
 exact wB _ _ _ _ _ hi
lemma m7 (hs:0<s) (kG:s≤L0.r) (w:ℕ) {i:ℕ}
    (hi:i< (aZ p s u L0 (w+1)).r):
    (aZ p s u L0 (w+1)).l9 i< (aZ p s u L0 w).r∧(aZ p s u L0 (w+1)).gN i<s∧
    (w=0→(aZ p s u L0 (w+1)).l9 i< (aZ p s u L0 (w+1)).gN i)∧
    (aZ p s u L0 (w+1)).x i=⁅(aZ p s u L0 w).x ((aZ p s u L0 (w+1)).l9 i),
      u ((aZ p s u L0 (w+1)).gN i)⁆:=by
 rw[qI]at hi⊢
 exact MJ s u hs w (aZ p s u L0 w) (λhw=>by subst hw; exact kG) _ hi
lemma A6 (hs:0<s) (w:ℕ) {a b:ℕ} (ha:a< (aZ p s u L0 (w+1)).r)
    (hb:b<s) (hw:¬ (w=0∧(aZ p s u L0 (w+1)).gN a<b)):
    ⁅(aZ p s u L0 (w+1)).x a,u b⁆∈ZA ((aZ p s u L0 (w+1+1)).x ''
      ZI (aZ p s u L0 (w+1+1)).r)⊔dK p G (w+1+1):=by
 have hj:a*s+b<cN s (w+1) (aZ p s u L0 (w+1)):=by rw[acO (show w+1≠0 by omega)];exact aal ha hb
 have hv:dS s u (w+1) (aZ p s u L0 (w+1)) (a*s+b)=⁅(aZ p s u L0 (w+1)).x a,u b⁆:=by have F9:¬ (w=0∧(aZ p s u L0 (w+1)).gN ((a*s+b)/s)< (a*s+b) % s):=(by rw[Ck hb,Cc hb];exact hw);rw[abz s u w _ _ F9,Ck hb,Cc hb]
 rw[← hv,qI p s u L0 (w+1)]
 exact MA _ _ _ _ _ hj
lemma aak {i:ℕ} (hi:i< (aZ p s u L0 2).r):(aZ p s u L0 2).gN i≤(aZ p s u L0 1).gN ((aZ p s u L0 2).l9 i):=not_lt.mp (Qt s u (aZ p s u L0 1) (dK p G 2) (i:=i) hi)
lemma m_ (hs:0<s) (k4:∀ a<s,L0.x a=u a) {k:ℕ} (hk:k≤ s)
    {a b:ℕ} (hab:a<b) (hb:b<k):
    ⁅u a,u b⁆∈ZA ((aZ p s u L0 1).x ''
      {i | i< (aZ p s u L0 1).r∧(aZ p s u L0 1).gN i<k})⊔dK p G 1:=by
  have L7:b<s:=lt_of_lt_of_le hb hk
  have has:a<s:=U7 hab L7
  have hJ:k*s≤ cN s 0 L0:=by rw[Ez];exact Za s hk
  have hj:b*s+a<k*s:=aal hb has
  have hv:dS s u 0 L0 (b*s+a)=⁅u a,u b⁆:=by
   rw [J8 s u L0 (j:=b*s+a) (by rw[Cc has,Ck has]; exact hab),
     Cc has,
     Ck has,k4 a has]
  rw[← hv,xT]
  refine (sup_le_sup_right (ZW ?_) _) (Ed (dS s u 0 L0) (dK p G 1) (cN s 0 L0) (f7 s 0) (fO s 0) hJ hj)
  rintro _ ⟨i,⟨hi,hik⟩,rfl⟩
  refine ⟨i,⟨hi,?_⟩,rfl⟩
  show fO s 0 (ez _ i)<k
  rw[uu]
  exact (VT hs).mpr hik
lemma MZ (hs:0<s) (kG:s≤L0.r) (k4:∀ a<s,L0.x a=u a):
    ∀ b,b<s→∀ a,a< (aZ p s u L0 1).r→⁅(aZ p s u L0 1).x a,u b⁆∈
      ZA ((aZ p s u L0 2).x '' ZI (aZ p s u L0 2).r)⊔dK p G 2:=by
 intro b
 induction b using UQ with
 | _ b ih =>
   intro hb a ha
   have hN:(ZA ((aZ p s u L0 2).x '' ZI (aZ p s u L0 2).r)⊔dK p G 2).Normal:=j5 p 2 _ (by rintro _ ⟨i, -,rfl⟩; exact oK p s u L0 2 i)
   by_cases hab:(aZ p s u L0 1).gN a<b
   · have hg:=m7 p s u L0 hs kG 0 ha;have hk:(aZ p s u L0 1).gN a<s:=hg.2.1;have hfk:(aZ p s u L0 1).l9 a< (aZ p s u L0 1).gN a:=hg.2.2.1 rfl;have hxa:(aZ p s u L0 1).x a=⁅L0.x ((aZ p s u L0 1).l9 a),u ((aZ p s u L0 1).gN a)⁆:=hg.2.2.2;rw[k4 ((aZ p s u L0 1).l9 a) (by omega)]at hxa;rw[hxa]
     have hKn:(ZA ((aZ p s u L0 1).x '' {i | i< (aZ p s u L0 1).r∧
         (aZ p s u L0 1).gN i<b+1})⊔dK p G 1).Normal:=
       j5 p 1 _ (by rintro _ ⟨i, -,rfl⟩; exact oK p s u L0 1 i)
     have hKM:∀ c,c<b→∀ z∈ZA ((aZ p s u L0 1).x '' {i |
         i< (aZ p s u L0 1).r∧(aZ p s u L0 1).gN i<b+1})⊔dK p G 1,
         ⁅z,u c⁆∈ZA ((aZ p s u L0 2).x '' ZI (aZ p s u L0 2).r)⊔
           dK p G 2:=by
       intro c hc
       haveI:=hN
       refine kR ?_ ?_
       · rintro _ ⟨i,⟨hi, -⟩,rfl⟩;exact ih c hc (by omega) i hi
       · intro z hz;exact ZO (M6 p z hz (u c))
     haveI:=hN;haveI:=hKn
     exact uO _ _ _
       (m_ p s u L0 hs k4 (show b+1≤ s by omega) hab (Xh b))
       (hKM _ (by omega))
       (b7 (m_ p s u L0 hs k4 (show b+1≤ s by omega)
         (show (aZ p s u L0 1).l9 a<b by omega) (Xh b)))
       (hKM _ hab)
   · have hg:=m7 p s u L0 hs kG 0 ha
lemma Qz [Finite G] {m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) (hs:0<s)
    (k4:∀ a<s,L0.x a=u a)
    (A9:ZA (L0.x '' ZI L0.r)⊔lcs G 1=⊤)
    (dC:lcs G 1≤ZA (wY s u 1)⊔lcs G 2) (kG:s≤L0.r):
    ∀ w,lcs G (w+1)≤ZA ((aZ p s u L0 (w+1)).x ''
      ZI (aZ p s u L0 (w+1)).r)⊔lcs G (w+2):=by
 have hT:=acg s u (L0.x '' ZI L0.r) A9 dC
 have gT:∀ w,(aZ p s u L0 (w+1)).x '' ZI (aZ p s u L0 (w+1)).r⊆(lcs G (w+1):Set G):=by rintro w _ ⟨i, -,rfl⟩;exact oK p s u L0 (w+1) i
 intro w
 induction w with
 | zero=>
   apply B5 hp hG 0 _ (gT 0)
   refine (hT 1 YI).trans (sup_le ?_ ((dE p 1).trans YA))
   rw[ZE]
   rintro _ ⟨ab,hab,rfl⟩
   have h1:=m_ p s u L0 hs k4 YI hab.1 hab.2
   exact (sup_le_sup_right (ZW (TI (λi hi=>hi.1))) _) h1
 | succ w ih =>
   apply B5 hp hG (w+1) _ (gT (w+1))
   have hN:=j5 p (w+1+1) ((aZ p s u L0 (w+1+1)).x '' ZI (aZ p s u L0 (w+1+1)).r) (gT (w+1))
   refine (hT (w+1+1) (by omega)).trans (sup_le ?_ ((dE p (w+1+1)).trans YA))
   rw[ZE]
   rintro _ ⟨y,hy,b,hb,rfl⟩
   have hy1:=ih ((ZE _).mpr (Iz s u w) hy)
   have cT : ZA ((aZ p s u L0 (w+1)).x '' ZI (aZ p s u L0 (w+1)).r)⊔
       lcs G (w+2)≤zn (ZA ((aZ p s u L0 (w+1+1)).x ''
         ZI (aZ p s u L0 (w+1+1)).r)⊔dK p G (w+1+1)) (u b):=by
    refine sup_le ?_ ?_
    · rw[ZE];rintro _ ⟨a,ha,rfl⟩
      have oW:⁅(aZ p s u L0 (w+1)).x a,u b⁆∈ZA
          ((aZ p s u L0 (w+1+1)).x '' ZI (aZ p s u L0 (w+1+1)).r)⊔
            dK p G (w+1+1):=by
       rcases Yl w with hw | hw
       · subst hw;exact MZ p s u L0 hs kG k4 b hb a ha
       · subst hw
      exact m9.mpr (b7 oW)
    · intro g hg;exact m9.mpr (ZO ((dE p (w+1+1)) (bD (u b) hg)))
   exact b7 (m9.mp (cT hy1))
end Layers2
section Layer0
noncomputable def JH (G:Type u) [Group G] [Finite G] (j:ℕ):G:=
  if h:j<ZB G then (WI G).symm ⟨j,h⟩ else 1
variable {G:Type u} [Group G] [Finite G]
lemma aac (g:G):∃ j<ZB G,JH G j=g:=by refine ⟨(WI G g).val,(WI G g).isLt,?_⟩;unfold JH;rw[dif_pos (WI G g).isLt];simp
noncomputable abbrev wJ (p s:ℕ) (u:ℕ→G):lT G:=jY (JH G) (ZA (u '' ZI s)⊔bZ p G) (ZB G) id id
noncomputable def gI (p s:ℕ) (u:ℕ→G):lT G where
  r :=s+(wJ p s u).r
  x:=λi=>if i<s then u i else (wJ p s u).x (i - s)
  l9:=id
  gN:=id
variable (p s:ℕ) (u:ℕ→G)
lemma ov {i:ℕ} (h:i<s):(gI p s u).x i=u i:=if_pos h
lemma DH {i:ℕ} (h:¬ i<s):(gI p s u).x i=(wJ p s u).x (i - s):=if_neg h
lemma aa8 (hu:∀ k<s,u k∉ZA (u '' ZI k)⊔bZ p G) {i:ℕ} (hi:i< (gI p s u).r):(gI p s u).x i∉ZA ((gI p s u).x '' ZI i)⊔bZ p G:=by by_cases Mc:i<s;(· rw[ov p s u Mc];intro cO;apply hu i Mc;refine (sup_le_sup_right (ZW ?_) _) cO;rintro _ ⟨i',gJ,rfl⟩;have QD:i'< i:=gJ;exact ⟨i',gJ,(ov p s u (U7 QD Mc)).symm⟩);· rw[DH p s u Mc];intro cO;have gJ:i - s< (wJ p s u).r :=(by have h1:i<s+(wJ p s u).r :=hi;omega);apply wB _ _ _ _ _ gJ;refine (sup_le ?_ ?_:_≤ZA ((wJ p s u).x '' ZI (i - s))⊔(ZA (u '' ZI s)⊔bZ p G)) cO;(· rw[ZE];rintro _ ⟨i',QD,rfl⟩;have aas:i'< i:=QD;by_cases h':i'<s;(· rw[ov p s u h'];exact ZO (ZL (ZD ⟨i',h',rfl⟩)));· rw[DH p s u h'];exact ZL (ZD ⟨i' - s,show i' - s< i - s by omega,rfl⟩));· exact YA.trans YA
lemma abA (g:G):g∈ZA ((gI p s u).x '' ZI (gI p s u).r)⊔bZ p G:=by obtain ⟨j,hj,rfl⟩:=aac g;have h1:=Ed (JH G) (ZA (u '' ZI s)⊔bZ p G) (ZB G) id id YI hj;refine (sup_le ?_ ?_:_≤ZA ((gI p s u).x '' ZI (gI p s u).r)⊔bZ p G) h1;(· exact YA.trans YA;rintro _ ⟨i,⟨hi, -⟩,rfl⟩;have gJ:i< (wJ p s u).r :=hi;refine ZL (ZD ⟨s+i,?_,?_⟩);(· show s+i<s+(wJ p s u).r;omega);· rw[DH p s u (by omega),show s+i - s=i by omega]);· refine sup_le ?_ YA;refine (ZW ?_).trans Wq;rintro _ ⟨k,hk,rfl⟩;have kV:k<s:=hk;exact ⟨k,show k<s+(wJ p s u).r by omega,ov p s u kV⟩
end Layer0
section Flat
variable {G:Type u} [Group G]
def aD (ℓ:ℕ→ℕ):ℕ→ℕ
  | 0=> 0
  | w+1=>aD ℓ w+ℓ w
lemma dO (ℓ:ℕ→ℕ) (w:ℕ):aD ℓ (w+1)=aD ℓ w+ℓ w:=rfl
lemma h_ (ℓ:ℕ→ℕ) {a b:ℕ} (h:a≤b):aD ℓ a≤aD ℓ b:=by
 induction b with
 | zero=>obtain rfl:a=0:=(by omega);exact YI
 | succ b ih=>rcases Xc a (b+1) with (h' | h');(· rw[dO];exact Wz (ih (by omega)) (VZ _ _));· rw[dO];exact YI
def e9 (ℓ:ℕ→ℕ) (L t:ℕ):ℕ:=Sl (λw=>aD ℓ w≤t) L
lemma Ee {ℓ:ℕ→ℕ} {L t w:ℕ} (hw:w≤L) (h1:aD ℓ w≤t) (h2:t<aD ℓ (w+1)):e9 ℓ L t=w:=by unfold e9;have cT:=Nat.le_findGreatest (P:=λw=>aD ℓ w≤t) hw h1;have n6:aD ℓ (Sl (λw=>aD ℓ w≤t) L)≤t:=Pe (P:=λw=>aD ℓ w≤t) hw h1;by_contra d6;have hgt:w+1≤Sl (λw=>aD ℓ w≤t) L:=(by omega);have:=h_ ℓ hgt;omega
lemma BT {ℓ:ℕ→ℕ} {L t:ℕ} (ht:t<aD ℓ (L+1)):aD ℓ (e9 ℓ L t)≤t∧t<aD ℓ (e9 ℓ L t+1)∧e9 ℓ L t≤L:=by have h1:aD ℓ (e9 ℓ L t)≤t:=Pe (P:=λw=>aD ℓ w≤t) (Z5 L) (Z5 t);have h3:e9 ℓ L t≤L:=Nat.findGreatest_le L;refine ⟨h1,?_,h3⟩;by_cases hL:e9 ℓ L t=L;(· rw[hL];exact ht);· rw[hL];exact not_le.mp h4
lemma acf {ℓ:ℕ→ℕ} {L t t':ℕ} (je:t'<aD ℓ (L+1)) (h:t≤t'):e9 ℓ L t≤e9 ℓ L t':=by have ht:t<aD ℓ (L+1):=Vr h je;obtain ⟨h1, -, -⟩:=BT ht;obtain ⟨-,jN, -⟩:=BT je;by_contra hc;have:=h_ ℓ (show e9 ℓ L t'+1≤e9 ℓ L t by omega);omega
def LR (n k:ℕ) (dflt:Fin n):Fin n:=if h:k<n then ⟨k,h⟩ else dflt
lemma Qk {n k:ℕ} (dflt:Fin n) (h:k<n):(LR n k dflt).val=k:=by unfold LR;rw[dif_pos h]
def bF (L:ℕ) (r :ℕ→ℕ) (w:ℕ):ℕ:=if w≤L then r w else 0
lemma lH {L:ℕ} {r :ℕ→ℕ} {w:ℕ} (h:w≤L):bF L r w=r w:=if_pos h
lemma aaS {L:ℕ} {r :ℕ→ℕ} {w:ℕ} (h:¬ w≤L):bF L r w=0:=if_neg h
lemma qE (L:ℕ) (r :ℕ→ℕ):aD (bF L r) 1=r 0:=by show aD (bF L r) 0+bF L r 0=r 0;rw[lH (Z5 L)];show 0+r 0=r 0;omega
lemma qL {L:ℕ} {r :ℕ→ℕ} {w i:ℕ} (hw:w≤L) (hi:i< r w):aD (bF L r) w+i<aD (bF L r) (L+1):=by have h1:aD (bF L r) (w+1)=aD (bF L r) w+r w:=(by rw[dO,lH hw]);have h2:=h_ (bF L r) (show w+1≤L+1 by omega);omega
lemma wM {L:ℕ} {r :ℕ→ℕ} {w i:ℕ} (hw:w≤L) (hi:i< r w):e9 (bF L r) L (aD (bF L r) w+i)=w:=by apply Ee hw (VZ _ _);rw[dO,lH hw];omega
lemma ED {L:ℕ} {r :ℕ→ℕ} {t:ℕ} (ht:t<aD (bF L r) (L+1)):
    e9 (bF L r) L t≤L∧aD (bF L r) (e9 (bF L r) L t)≤t∧
      t - aD (bF L r) (e9 (bF L r) L t)< r (e9 (bF L r) L t):=by
 obtain ⟨h1,h2,h3⟩:=BT ht
 refine ⟨h3,h1,?_⟩
 rw[dO,lH h3]at h2
 omega
def kZ (L:ℕ) (r :ℕ→ℕ) (pa co:ℕ→ℕ→ℕ) (t:Fin (aD (bF L r) (L+1))):
    Fin (aD (bF L r) (L+1))×Fin (aD (bF L r) (L+1)):=
  match e9 (bF L r) L t.val with
  | 0=> (t,t)
  | w +1=> (LR _ (aD (bF L r) w+pa (w+1) (t.val - aD (bF L r) (w+1))) t,
      LR _ (co (w+1) (t.val - aD (bF L r) (w+1))) t)
lemma QN (L:ℕ) (r :ℕ→ℕ) (pa co:ℕ→ℕ→ℕ) (t:Fin (aD (bF L r) (L+1)))
    {w:ℕ} (h:e9 (bF L r) L t.val=w+1):
    kZ L r pa co t=(LR _ (aD (bF L r) w+pa (w+1) (t.val - aD (bF L r) (w+1))) t,
      LR _ (co (w+1) (t.val - aD (bF L r) (w+1))) t):=by
 unfold kZ
 rw[h]
def fX (L:ℕ) (r :ℕ→ℕ) (xs:ℕ→ℕ→G) (t:Fin (aD (bF L r) (L+1))):G:=xs (e9 (bF L r) L t.val) (t.val - aD (bF L r) (e9 (bF L r) L t.val))
lemma CH (L:ℕ) (r :ℕ→ℕ) (xs:ℕ→ℕ→G) (t:Fin (aD (bF L r) (L+1))) {w:ℕ} (h:e9 (bF L r) L t.val=w):fX L r xs t=xs w (t.val - aD (bF L r) w):=by unfold fX;rw[h]
lemma Dx {L:ℕ} {r :ℕ→ℕ} (xs:ℕ→ℕ→G) {w i:ℕ} (hw:w≤L) (hi:i< r w):fX L r xs ⟨aD (bF L r) w+i,qL hw hi⟩=xs w i:=by rw[CH L r xs ⟨aD (bF L r) w+i,qL hw hi⟩ (wM hw hi)];show xs w (aD (bF L r) w+i - aD (bF L r) w)=xs w i;rw[Yj]
def c_ (s L:ℕ) (r :ℕ→ℕ) (pa co:ℕ→ℕ→ℕ):aO where
  n:=aD (bF L r) (L+1)
  s:=s
  lv:=λt=>e9 (bF L r) L t.val
  df:=kZ L r pa co
  a:=λ_=> 0
  b:=λ_ _=> 0
  c:=λ_ _ _=> 0
variable {s L:ℕ} {r :ℕ→ℕ} {xs:ℕ→ℕ→G} {pa co:ℕ→ℕ→ℕ}
lemma Kz (H0:s≤ r 0):s≤aD (bF L r) (L+1):=by have h1:=qE L r;have h2:=h_ (bF L r) (show 1≤L+1 by omega);omega
lemma qy (H0:s≤ r 0) (jC:∀ w i,i< r (w+1)→pa (w+1) i< r w) (jD:∀ w i,i< r (w+1)→ co (w+1) i<s) (t:Fin (aD (bF L r) (L+1))) {w:ℕ} (hw:e9 (bF L r) L t.val=w+1):w+1≤L∧t.val - aD (bF L r) (w+1)< r (w+1)∧((kZ L r pa co t).1).val=aD (bF L r) w+pa (w+1) (t.val - aD (bF L r) (w+1))∧((kZ L r pa co t).2).val= co (w+1) (t.val - aD (bF L r) (w+1)):=by obtain ⟨hL, -,hi⟩:=ED (r :=r) t.isLt;rw[hw]at hL hi;have hp:=jC w _ hi;have hc:=jD w _ hi;refine ⟨hL,hi,?_,?_⟩;(· rw[QN L r pa co t hw];exact Qk t (qL (show w≤L by omega) hp));· rw[QN L r pa co t hw];exact Qk t (lt_of_lt_of_le hc (Kz (L:=L) H0))
lemma wT (H0:s≤ r 0) (jC:∀ w i,i< r (w+1)→pa (w+1) i< r w) (jD:∀ w i,i< r (w+1)→ co (w+1) i<s) (H1:∀ i,i< r 1→pa 1 i<co 1 i):(c_ s L r pa co).r8:=by refine ⟨?_,Kz H0,?_,?_,?_,?_⟩;(· intro t v htv;exact acf v.isLt (T7.mp htv));(· intro t ht;have je:t.val<aD (bF L r) (0+1):=(by have h1:aD (bF L r) (0+1)=r 0:=qE L r;have h2:t.val<s:=ht;omega);exact Ee (Z5 L) (Z5 _) je);(· intro t ht;obtain ⟨w,hw⟩:∃ w,e9 (bF L r) L t.val=w+1:=⟨e9 (bF L r) L t.val - 1,by have:1≤e9 (bF L r) L t.val:=ht; omega⟩;obtain ⟨hL,hi,h1, -⟩:=qy (pa:=pa) (co:= co) H0 jC jD t hw;show e9 (bF L r) L ((kZ L r pa co t).1).val+1=e9 (bF L r) L t.val;rw[h1,hw,wM (show w≤L by omega) (jC w _ hi)]);(· intro t ht;obtain ⟨w,hw⟩:∃ w,e9 (bF L r) L t.val=w+1:=⟨e9 (bF L r) L t.val - 1,by have:1≤e9 (bF L r) L t.val:=ht; omega⟩;obtain ⟨-,hi, -,h2⟩:=qy (pa:=pa) (co:= co) H0 jC jD t hw;show ((kZ L r pa co t).2).val<s;rw[h2];exact jD w _ hi);· intro t ht;have hw:e9 (bF L r) L t.val=0+1:=ht;obtain ⟨-,hi,h1,h2⟩:=qy (pa:=pa) (co:= co) H0 jC jD t hw;show (kZ L r pa co t).1< (kZ L r pa co t).2;rw[XS,h1,h2];have h3:pa 1 (t.val - aD (bF L r) (0+1))<co 1 (t.val - aD (bF L r) (0+1)):=H1 _ hi;show 0+pa 1 (t.val - aD (bF L r) (0+1))<co 1 (t.val - aD (bF L r) (0+1));omega
lemma aa7 (H0:s≤ r 0) (jC:∀ w i,i< r (w+1)→pa (w+1) i< r w) (jD:∀ w i,i< r (w+1)→ co (w+1) i<s) (Hx:∀ w i,i< r (w+1)→xs (w+1) i=⁅xs w (pa (w+1) i),xs 0 (co (w+1) i)⁆) (t:Fin (aD (bF L r) (L+1))) (ht:1≤e9 (bF L r) L t.val):fX L r xs t=⁅fX L r xs (kZ L r pa co t).1,fX L r xs (kZ L r pa co t).2⁆:=by obtain ⟨w,hw⟩:∃ w,e9 (bF L r) L t.val=w+1:=⟨e9 (bF L r) L t.val - 1,by omega⟩;obtain ⟨hL,hi,h1,h2⟩:=qy (pa:=pa) (co:= co) H0 jC jD t hw;have hp:=jC w _ hi;have hc:=jD w _ hi;have e1:e9 (bF L r) L ((kZ L r pa co t).1).val=w:=(by rw[h1];exact wM (show w≤L by omega) hp);have e2:e9 (bF L r) L ((kZ L r pa co t).2).val=0:=(by rw[h2];have h3:aD (bF L r) (0+1)=r 0:=qE L r;exact Ee (Z5 L) (Z5 _) (by omega));have e0:aD (bF L r) 0=0:=rfl;rw[CH L r xs t hw,CH L r xs _ e1,CH L r xs _ e2,Hx w _ hi,h1,h2,Yj,e0,Um]
lemma Nz (h0:ZA (xs 0 '' ZI (r 0))=⊤):ZA (ZF (fX L r xs))=⊤:=by rw[Yn, ← h0,ZE];rintro _ ⟨i,hi,rfl⟩;exact ZD ⟨⟨_,qL (Z5 L) hi⟩,Dx xs (Z5 L) hi⟩
lemma Cd
    (HU:∀ w,w+1≤L→lcs G (w+1)≤ZA (xs (w+1) '' ZI (r (w+1)))⊔lcs G (w+2))
    (HL:lcs G (L+1)=⊥) (w:ℕ):
    lcs G (w+1)≤ZA (jf (c_ s L r pa co) (fX L r xs) (w+1))⊔
      lcs G (w+2):=by
 by_cases hw:w+1≤L
 · refine (HU w hw).trans (sup_le_sup_right (ZW ?_) _);rintro _ ⟨i,hi,rfl⟩;exact ⟨⟨_,qL hw hi⟩,wM hw hi,Dx xs hw hi⟩
 · exact ((a9 (D:=G) (show L+1≤w+1 by omega)).trans (VG HL)).trans bot_le
lemma abT (H0:s≤ r 0) (jC:∀ w i,i< r (w+1)→pa (w+1) i< r w) (jD:∀ w i,i< r (w+1)→ co (w+1) i<s) (H1:∀ i,i< r 1→pa 1 i<co 1 i) (Hx:∀ w i,i< r (w+1)→xs (w+1) i=⁅xs w (pa (w+1) i),xs 0 (co (w+1) i)⁆) (h0:ZA (xs 0 '' ZI (r 0))=⊤) (HU:∀ w,w+1≤L→lcs G (w+1)≤ZA (xs (w+1) '' ZI (r (w+1)))⊔lcs G (w+2)) (HL:lcs G (L+1)=⊥):∀ w,1≤w→lcs G w≤ZA (fX L r xs '' {v | w≤(c_ s L r pa co).lv v}):=by have hd:=wT (L:=L) H0 jC jD H1;have lV:∀ t,1≤(c_ s L r pa co).lv t→ fX L r xs t=⁅fX L r xs ((c_ s L r pa co).df t).1,fX L r xs ((c_ s L r pa co).df t).2⁆:=(λt ht=>aa7 H0 jC jD Hx t ht);have kq:= oY (c_ s L r pa co) hd (fX L r xs) lV;refine CX (c_ s L r pa co) hd (fX L r xs) (Nz h0) ⟨L+1,HL⟩ lV ?_ ?_ ?_;(· intro i k _ _;exact Cd HU HL 0 (cI _ _));(· intro t k ht _;have h1:=a8 (kq t) (fX L r xs k);rw[ht]at h1;exact Cd HU HL 1 h1);· intro t k _ _;exact Cd HU HL ((c_ s L r pa co).lv t) (a8 (kq t) _)
lemma aa1 (p:ℕ)
    (Ci:∀ w i,i< r w→xs w i∉ZA (xs w '' ZI i)⊔dK p G w)
    (t:Fin (aD (bF L r) (L+1))):
    fX L r xs t∉ZA (fX L r xs '' {v | (c_ s L r pa co).lv v=
      (c_ s L r pa co).lv t∧v<t})⊔dK p G ((c_ s L r pa co).lv t):=by
  obtain ⟨-, -,hi⟩:=ED (r :=r) t.isLt
  intro cO
  apply Ci _ _ hi
  rw[← CH L r xs t rfl]
  refine (sup_le_sup_right (ZW ?_) _) cO
  rintro _ ⟨v,⟨Nw,hv2⟩,rfl⟩
  have ad0:e9 (bF L r) L v.val=e9 (bF L r) L t.val:=Nw
  obtain ⟨-,hv3, -⟩:=ED (r :=r) v.isLt
  rw[ad0]at hv3
  have afN:v.val<t.val:=hv2
  refine ⟨v.val - aD (bF L r) (e9 (bF L r) L t.val),?_,(CH L r xs v ad0).symm⟩
  show v.val - aD (bF L r) (e9 (bF L r) L t.val)<t.val - aD (bF L r) (e9 (bF L r) L t.val)
  omega
lemma DK (u:ℕ→G) (H0:s≤ r 0) (Qd:∀ i<s,xs 0 i=u i) (t:Fin (aD (bF L r) (L+1))) (ht:t.val<s):fX L r xs t=u t.val:=by have h1:aD (bF L r) (0+1)=r 0:=qE L r;have h0:e9 (bF L r) L t.val=0:=Ee (Z5 L) (Z5 _) (by omega);rw[CH L r xs t h0];show xs 0 (t.val - 0)=u t.val;rw[Um];exact Qd _ ht
lemma wW (H0:s≤ r 0) (jC:∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jD:∀ w i,i< r (w+1)→ co (w+1) i<s)
    (t:Fin (aD (bF L r) (L+1))) (ht:e9 (bF L r) L t.val=1):
    1 ≤L∧r 0≤t.val∧t.val - r 0< r 1∧
      ((kZ L r pa co t).1).val=pa 1 (t.val - r 0)∧
      ((kZ L r pa co t).2).val= co 1 (t.val - r 0):=by
 have hw:e9 (bF L r) L t.val=0+1:=ht
 obtain ⟨hL,hi,h1,h2⟩:=qy (pa:=pa) (co:= co) H0 jC jD t hw
 obtain ⟨-,h3, -⟩:=ED (r :=r) t.isLt
 rw[hw]at h3
 have e:aD (bF L r) (0+1)=r 0:=qE L r
 rw[e]at hi h1 h2 h3
 refine ⟨hL,h3,hi,?_,h2⟩
 rw[h1]
 show 0+pa 1 (t.val - r 0)=pa 1 (t.val - r 0)
 omega
lemma abq (H0:s≤ r 0) (jC:∀ w i,i< r (w+1)→pa (w+1) i< r w) (jD:∀ w i,i< r (w+1)→ co (w+1) i<s) (BL:∀ i i',i≤ i'→i'< r 1→ co 1 i≤ co 1 i') (t t':Fin (aD (bF L r) (L+1))) (ht:e9 (bF L r) L t.val=1) (je:e9 (bF L r) L t'.val=1) (LZ:t≤t'):(kZ L r pa co t).2≤(kZ L r pa co t').2:=by obtain ⟨-,h3, -, -,h2⟩:=wW (pa:=pa) (co:= co) H0 jC jD t ht;obtain ⟨-,h3',gJ, -,jN⟩:=wW (pa:=pa) (co:= co) H0 jC jD t' je;rw[T7,h2,jN];have h4:t.val≤t'.val:=T7.mp LZ;exact BL _ _ (by omega) gJ
lemma ab7 (H0:s≤ r 0) (jC:∀ w i,i< r (w+1)→pa (w+1) i< r w) (jD:∀ w i,i< r (w+1)→ co (w+1) i<s) (IE:∀ i i',i< r 1→i'< r 1→pa 1 i=pa 1 i'→ co 1 i= co 1 i'→i=i') (t t':Fin (aD (bF L r) (L+1))) (ht:e9 (bF L r) L t.val=1) (je:e9 (bF L r) L t'.val=1) (h1:(kZ L r pa co t).1=(kZ L r pa co t').1) (h2:(kZ L r pa co t).2=(kZ L r pa co t').2):t=t':=by obtain ⟨-,h3,hi,e1,e2⟩:=wW (pa:=pa) (co:= co) H0 jC jD t ht;obtain ⟨-,h3',gJ,e1',e2'⟩:=wW (pa:=pa) (co:= co) H0 jC jD t' je;have hp:pa 1 (t.val - r 0)=pa 1 (t'.val - r 0):=(by rw[← e1, ← e1',h1]);have hc:co 1 (t.val - r 0)= co 1 (t'.val - r 0):=(by rw[← e2, ← e2',h2]);have h4:=IE _ _ hi gJ hp hc;exact YQ (by omega)
lemma ac_ (p:ℕ) (u:ℕ→G) (H0:s≤ r 0)
    (jC:∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jD:∀ w i,i< r (w+1)→ co (w+1) i<s) (H1:∀ i,i< r 1→pa 1 i<co 1 i)
    (Hx:∀ w i,i< r (w+1)→xs (w+1) i=⁅xs w (pa (w+1) i),xs 0 (co (w+1) i)⁆)
    (Qd:∀ i<s,xs 0 i=u i) (hL1:1≤L)
    (NC:∀ k≤ s,∀ a b,a<b→ b<k→⁅u a,u b⁆∈ZA (xs 1 '' {i | i< r 1∧co 1 i<k})⊔pN p G)
    {k:ℕ} (hk:k≤ s):
    d7 (pN p G) u k=ZA (fX L r xs '' {t | (c_ s L r pa co).lv t=1∧
      ((c_ s L r pa co).df t).2.val<k})⊔pN p G:=by
  apply le_antisymm
  · refine r5 (pN p G) YA ?_;intro a b hab hb;refine (sup_le_sup_right (ZW ?_) _) (NC k hk a b hab hb);rintro _ ⟨i,⟨hi,hik⟩,rfl⟩;have mC:=qL (L:=L) hL1 hi;have kq:=wM (L:=L) hL1 hi;refine ⟨⟨_,mC⟩,⟨kq,?_⟩,Dx xs hL1 hi⟩;obtain ⟨-, -, -, -,h2⟩:=wW (pa:=pa) (co:= co) H0 jC jD ⟨_,mC⟩ kq;show ((kZ L r pa co ⟨_,mC⟩).2).val<k;rw[h2];show co 1 (aD (bF L r) 1+i - r 0)<k;have e:aD (bF L r) 1+i - r 0=i:=(by rw[qE];omega);rw[e];exact hik
  · refine sup_le ?_ (kO _ u k);rw[ZE];rintro _ ⟨t,⟨ht1,NU⟩,rfl⟩;have afT:e9 (bF L r) L t.val=1:=ht1;have hd:=wT (L:=L) H0 jC jD H1;have f8:((kZ L r pa co t).1).val< ((kZ L r pa co t).2).val:=XS.mp (hd.pI t ht1);have LW:((kZ L r pa co t).2).val<s:=hd.k_ t (show 1≤e9 (bF L r) L t.val by omega)
    rw [aa7 H0 jC jD Hx t (by omega),DK u H0 Qd _ (U7 f8 LW),
      DK u H0 Qd _ LW]
    exact gP _ u f8 NU
lemma aad (p:ℕ) (u:ℕ→G) (iz:cW (pN p G) u s)
    (hWk:∀ k≤ s,d7 (pN p G) u k=ZA (fX L r xs '' {t |
      (c_ s L r pa co).lv t=1∧((c_ s L r pa co).df t).2.val<k})⊔pN p G)
    {k:ℕ} (CR:1≤k) (CY:k<s):
    ∃ t,(c_ s L r pa co).lv t=1∧((c_ s L r pa co).df t).2.val=k:=by
  by_contra hno
  push_neg at hno
  have acq:{t:Fin (aD (bF L r) (L+1)) | (c_ s L r pa co).lv t=1∧
      ((c_ s L r pa co).df t).2.val<k}={t | (c_ s L r pa co).lv t=1∧
      ((c_ s L r pa co).df t).2.val<k+1}:=by
    ext t
    simp only[UU]
    constructor
    · rintro ⟨h1,h2⟩;exact ⟨h1,by omega⟩
    · rintro ⟨h1,h2⟩;have h3:=hno t h1;exact ⟨h1,by omega⟩
  apply iz (k+1) (by omega) (by omega)
  rw[XO,hWk k (by omega),hWk (k+1) (by omega),acq]
  rfl
end Flat
section NormalForm
variable {G:Type u} [Group G]
lemma QE [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) (d:aO) (hd:d.r8) (X:Fin d.n→G) (d5:ZA (ZF X)=⊤) (kq:∀ t,X t∈lcs G (d.lv t)) (gd:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})):∀ g:G,∃ e:Fin d.n→ℕ,(∀ t,e t<p^fD p d X t)∧g=gQ X e:=by intro g;have hnf:=LO d X hp hG hd kq gd 0 d.n;have cO:g∈ZA (X '' jG d 0 d.n):=(by have cT:ZA (ZF X)≤ZA (X '' jG d 0 d.n):=(by apply ZW;rintro _ ⟨v,rfl⟩;refine ⟨v,?_,rfl⟩;rw[d9];rcases Yl (d.lv v) with (h | h);(· exact XU ⟨h.symm,v.isLt⟩);· exact XD h);rw[d5]at cT;exact cT (ZQ g));obtain ⟨e, -,he,rfl⟩:=hnf g cO;exact ⟨e,he,rfl⟩
lemma aaU [Finite G] {p:ℕ} (d:aO) (X:Fin d.n→G) (cZ:ZB G=p^(∑ t,d.a t)) (n7:∀ g:G,∃ e:Fin d.n→ℕ,(∀ t,e t<p^d.a t)∧g=gQ X e) (e e':Fin d.n→ℕ) (he:∀ t,e t<p^d.a t) (he':∀ t,e' t<p^d.a t) (h:gQ X e=gQ X e'):e=e':=by have kF:Zu (λf:(t:Fin d.n)→Fin (p^d.a t)=>gQ X (λt=> (f t:ℕ))):=(by intro g;obtain ⟨e0,he0,rfl⟩:=n7 g;exact ⟨λt=> ⟨e0 t,he0 t⟩,rfl⟩);have hc:ZB ((t:Fin d.n)→Fin (p^d.a t))=ZB G:=(by rw[P7,cZ];simp only[Xx];exact XG _ _ _);have eW:=(kF.bijective_of_nat_card_le (VG hc)).1;have h2:= @eW (λt=> ⟨e t,he t⟩) (λt=> ⟨e' t,he' t⟩) h;funext t;exact congrArg (λf:(t:Fin d.n)→Fin (p^d.a t)=> ((f t:Fin _):ℕ)) h2
end NormalForm
section SimsCore
variable {G:Type u} [Group G]
noncomputable def b8 (G:Type u) [Group G]:ℕ:=
  sInf {k | ∃ u:Fin k→G,
    lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔lcs G 2}
def B6 {k:ℕ} (x:Fin k→G) (i:ℕ):G:=if h:i<k then x ⟨i,h⟩ else 1
lemma aao {k:ℕ} (x:Fin k→G) {i:ℕ} (h:i<k):B6 x i=x ⟨i,h⟩:=dif_pos h
lemma wn {k:ℕ} (x:Fin k→G):ZF x =B6 x '' ZI k:=by ext y;constructor;(· rintro ⟨i,rfl⟩;exact ⟨i.val,i.isLt,aao x i.isLt⟩);· rintro ⟨i,rfl⟩;exact ⟨⟨i,hi⟩,(aao x hi).symm⟩
lemma N9 [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) {t:ℕ}
    (ht:t<b8 G) (v:ℕ→G):
    ¬ lcs G 1≤⁅ZA (v '' ZI t),ZA (v '' ZI t)⁆⊔
      pN p G:=by
 intro h
 have hB:(⁅ZA (v '' ZI t),ZA (v '' ZI t)⁆⊔lcs G 2).Normal:=by refine ew (n:=1) YA (sup_le ?_ (a9 (by omega)));exact YC.mpr (λx _ y _=>cI x y)
 have h2:lcs G 1≤⁅ZA (v '' ZI t),ZA (v '' ZI t)⁆⊔lcs G 2:=by refine D4 hp hG (lcs G 1) _ ?_ ?_;(· rintro ⟨i,rfl⟩;exact ZO (a9 (D:=G) (show 2≤1+1+1 by omega) (d8 hx hy)));· rw[sup_assoc];exact h
 have cT:b8 G≤t:=by apply Wi;refine ⟨λi=>v i,?_⟩;have e:ZF (λi:Fin t=>v i)=v '' ZI t:=(by ext x;constructor;(· rintro ⟨i,rfl⟩;exact ⟨i.val,i.isLt,rfl⟩);· rintro ⟨i,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩);rw[e];exact h2
 omega
lemma D7 [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) {s:ℕ} {u:ℕ→G} (hW:d7 (pN p G) u s=lcs G 1):lcs G 1≤ZA (wY s u 1)⊔lcs G 2:=by apply B5 hp hG 0 (wY s u 1) (Iz s u 0);refine (VG hW.symm).trans ?_;refine r5 (pN p G) YA ?_;intro a b hab hb;exact ZL (ZD ⟨(a,b),⟨hab,hb⟩,rfl⟩)
lemma FJ [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m)
    (w5:lcs G 1≠⊥):
    2 ≤ b8 G∧∃ u:ℕ→G,cW (pN p G) u (b8 G)∧
      d7 (pN p G) u (b8 G)=lcs G 1∧
      (∀ k<b8 G,u k∉ZA (u '' ZI k)⊔bZ p G)∧
      lcs G 1≤⁅ZA (u '' ZI (b8 G)),
        ZA (u '' ZI (b8 G))⁆⊔lcs G 2:=by
 have:Fact p.Prime:=⟨hp⟩
 have:XR G:=(Z8 hG).isNilpotent
 obtain ⟨N,hN⟩:∃ N,lcs G N=⊥:=Yk.mp inferInstance
 let e:Fin (ZB G)→G:=(WI G).symm
 have he:ZF e=W5:=TK _
 have d6:{k | ∃ u:Fin k→G,
     lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔
       lcs G 2}.Nonempty:=by
   refine ⟨ZB G,e,?_⟩
   rw[he,WJ]
   exact Wq
 obtain ⟨x,hx⟩:∃ x:Fin (b8 G)→G,lcs G 1≤⁅ZA (ZF x),ZA (ZF x)⁆⊔lcs G 2:=Wt d6
 have hs:2≤b8 G:=by
  by_contra f8;have hk:b8 G≤1:=(by omega);have O5:⁅ZA (ZF x),ZA (ZF x)⁆≤⊥:=(by refine jd ?_;rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩;have hij:i=j:=YQ (by have:=i.isLt; have:=j.isLt; omega);rw[hij,commutatorElement_self];exact one_mem _);have h12:lcs G 1≤lcs G 2:=Wz hx (sup_le (Wz O5 bot_le) YI)
  have acy:∀ n,lcs G 1≤lcs G (n+1):=by
   intro n;induction n with
   | zero=>exact YI
   | succ n ih=>
     refine Wz h12 ?_
     rw[lcs_succ 1,lcs_succ (n+1)]
     exact XK ih YI
  have tq:lcs G 1≤⊥:=(by rw[← hN];exact Wz (acy N) (a9 (by omega)));exact w5 (le_bot_iff.mp tq)
 have O9:lcs G 1≤⁅ZA (B6 x '' ZI (b8 G)),ZA (B6 x '' ZI (b8 G))⁆⊔pN p G:=by rw[← wn];exact hx.trans (UO (dQ p) _)
 obtain ⟨u, -,iz,hW,ju, -, -⟩:=Mb hp hG (pN p G) (bZ p G) (dQ p) (j9 p) (dE p 0) (f9 p) (λg m hm=>b7 (o_ p hm g)) (b8 G) (B6 x) O9 (λt ht v _=>N9 hp hG ht v)
 have dC:=D7 hp hG hW
 have wc:ZA (wY (b8 G) u 1)≤
     ⁅ZA (u '' ZI (b8 G)),
       ZA (u '' ZI (b8 G))⁆:=by
  rw[ZE]
  rintro _ ⟨ab,hab,rfl⟩
  exact Zv (ZD ⟨ab.1,U7 hab.1 hab.2,rfl⟩) (ZD ⟨ab.2,hab.2,rfl⟩)
 exact ⟨hs,u,iz,hW,ju,dC.trans (sup_le_sup_right wc _)⟩
end SimsCore
section aY
variable {G:Type u} [Group G]
structure aE (p:ℕ) (u:ℕ→G) (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ):Prop where
  core:∀ t:Fin d.n,t.val<d.s→X t=u t.val
  valid:d.Valid
  bounded:d.Bounded p
  fo:iQ p d X
  a_pos:∀ t,1≤d.a t
  HR:d.n≤∑ t,d.a t
  f4:∀ (t:Fin d.n) (w:ℕ),d.lv t=w↔aD r w≤t.val∧t.val<aD r w+r w
  lG:∀ w,p^r w*ZB (dK p G w)=ZB (lcs G w)
  Gp:∀ t,X t∉ZA (X '' {v | d.lv v=d.lv t∧v<t})⊔dK p G (d.lv t)
  y4:∀ w,lcs G w≤ZA (X '' {t | d.lv t=w})⊔lcs G (w+1)
  Ka:∀ t t',d.lv t=1→d.lv t'=1→t≤t'→(d.df t).2≤(d.df t').2
  My:∀ t t',d.lv t=1→d.lv t'=1→(d.df t).1=(d.df t').1→(d.df t).2=(d.df t').2→t=t'
  flag:∀ k≤d.s,d7 (pN p G) u k=ZA (X '' {t | d.lv t=1∧(d.df t).2.val<k})⊔pN p G
  IZ:∀ k,1≤k→k<d.s→∃ t,d.lv t=1∧(d.df t).2.val=k
  lN:∀ g:G,∃ e:Fin d.n→ℕ,(∀ t,e t<p^d.a t)∧g=gQ X e
  tZ:∀ e e':Fin d.n→ℕ,(∀ t,e t<p^d.a t)→(∀ t,e' t<p^d.a t)→ gQ X e=gQ X e'→e=e'
  LH:∀ w,1≤w→lcs G w≤ZA (X '' {t | w≤d.lv t})
  abJ:∀ (w j:ℕ),∀ z∈ZA (X '' jG d w j),∃ e:Fin d.n→ℕ,(∀ t,e t≠0→t∈jG d w j)∧(∀ t,e t<p^d.a t)∧z=gQ X e
  adS:∃ c,d.n=aD r c
  w3:∀ t,d.lv t=2→(d.df t).2.val≤(d.df (d.df t).1).2.val
lemma Jb [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) {s L:ℕ}
    {r :ℕ→ℕ} {xs:ℕ→ℕ→G} {pa co:ℕ→ℕ→ℕ} (u:ℕ→G)
    (H0:s≤ r 0) (jC:∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jD:∀ w i,i< r (w+1)→ co (w+1) i<s) (H1:∀ i,i< r 1→pa 1 i<co 1 i)
    (Hx:∀ w i,i< r (w+1)→xs (w+1) i=⁅xs w (pa (w+1) i),xs 0 (co (w+1) i)⁆)
    (Qd:∀ i<s,xs 0 i=u i) (h0:ZA (xs 0 '' ZI (r 0))=⊤)
    (HU:∀ w,w+1≤L→lcs G (w+1)≤ZA (xs (w+1) '' ZI (r (w+1)))⊔lcs G (w+2))
    (HL:lcs G (L+1)=⊥) (hL1:1≤L)
    (Ci:∀ w i,i< r w→xs w i∉ZA (xs w '' ZI i)⊔dK p G w)
    (E3:∀ w≤L,p^r w*ZB (dK p G w)=ZB (lcs G w))
    (NC:∀ k≤ s,∀ a b,a<b→ b<k→⁅u a,u b⁆∈ZA (xs 1 '' {i | i< r 1∧co 1 i<k})⊔pN p G)
    (BL:∀ i i',i≤ i'→i'< r 1→ co 1 i≤ co 1 i')
    (IE:∀ i i',i< r 1→i'< r 1→pa 1 i=pa 1 i'→ co 1 i= co 1 i'→i=i')
    (iz:cW (pN p G) u s) (Hw3:∀ i,i< r 2→ co 2 i≤ co 1 (pa 2 i)):
    ∃ (d:aO) (X:Fin d.n→G),d.s=s∧aE p u d X (bF L r)∧
      ∀ w i,w≤L→i< r w→dL d X (aD (bF L r) w+i)=xs w i:=by
  have hd:=wT (s:=s) (L:=L) H0 jC jD H1
  have lV:∀ t,1≤(c_ s L r pa co).lv t→ fX L r xs t=⁅fX L r xs ((c_ s L r pa co).df t).1,fX L r xs ((c_ s L r pa co).df t).2⁆:=λt ht=>aa7 H0 jC jD Hx t ht
  have d5:=Nz (L:=L) h0
  have gd:=abT (s:=s) (pa:=pa) (co:= co) H0 jC jD H1 Hx h0 HU HL
  have kq:= oY (c_ s L r pa co) hd (fX L r xs) lV
  obtain ⟨b,c,hv,hb,hr⟩:=Nk (c_ s L r pa co) (fX L r xs) hp hG hd d5 lV gd
  have ju:=aa1 (s:=s) (L:=L) (pa:=pa) (co:= co) p Ci
  have ha1:∀ t,1≤fD p (c_ s L r pa co) (fX L r xs) t:=by intro t;by_contra h0';have hz:fD p (c_ s L r pa co) (fX L r xs) t=0:=(by omega);have cO:=pO (c_ s L r pa co) (fX L r xs) hG t;rw[hz,XC,pow_one]at cO;apply ju t;refine (ZE _).mpr ?_ cO;rintro _ ⟨v,L9,rfl⟩;rcases (d9 (c_ s L r pa co)).mp L9 with (h | ⟨h1,h2⟩);(· exact ZO (dE p _ (a9 (D:=G) (show (c_ s L r pa co).lv t+1≤(c_ s L r pa co).lv v from h) (kq v))));· exact ZO (dE p _ (a9 (D:=G) (show (c_ s L r pa co).lv t+1≤(c_ s L r pa co).lv v from h) (kq v)))
  have hWk:∀ k≤ s,d7 (pN p G) u k=ZA (fX L r xs '' {t |
      (c_ s L r pa co).lv t=1∧((c_ s L r pa co).df t).2.val<k})⊔pN p G:=
    λk hk=>ac_ p u H0 jC jD H1 Hx Qd hL1 NC hk
  have n7:=QE hp hG (c_ s L r pa co) hd (fX L r xs) d5 kq gd
  have aeZ:=LO (c_ s L r pa co) (fX L r xs) hp hG hd kq gd
  have hw3:∀ t:Fin (c_ s L r pa co).n,(c_ s L r pa co).lv t=2→
      ((c_ s L r pa co).df t).2.val≤
        ((c_ s L r pa co).df ((c_ s L r pa co).df t).1).2.val:=by
   intro t ht
   have je:e9 (bF L r) L t.val=1+1:=ht
   obtain ⟨-,hi,h1,h2⟩:=qy (L:=L) (pa:=pa) (co:= co) H0 jC jD t je
   have JM:(c_ s L r pa co).lv ((c_ s L r pa co).df t).1+1=(c_ s L r pa co).lv t:=hd.y8 t (by omega)
   have ht1:e9 (bF L r) L ((kZ L r pa co t).1).val=0+1:=by have e:(c_ s L r pa co).lv ((c_ s L r pa co).df t).1=1:=(by omega);exact e
   obtain ⟨-, -, -,h4⟩:=qy (L:=L) (pa:=pa) (co:= co) H0 jC jD _ ht1
   have h5:((kZ L r pa co t).1).val - aD (bF L r) (0+1)=pa (1+1) (t.val - aD (bF L r) (1+1)):=by rw[h1];exact Yj _ _
   show ((kZ L r pa co t).2).val≤((kZ L r pa co (kZ L r pa co t).1).2).val
   rw[h4,h2,h5]
   exact Hw3 _ hi
  refine ⟨⟨(c_ s L r pa co).n,(c_ s L r pa co).s,(c_ s L r pa co).lv,(c_ s L r pa co).df,fD p (c_ s L r pa co) (fX L r xs),b,c⟩,fX L r xs,rfl,?_,λw i hw hi=>?_⟩
  refine { core:=λt ht=>DK u H0 Qd t ht valid:=hv bounded:=hb fo:=hr a_pos:=ha1 HR:=?_ f4:=?_ lG:=?_ Gp:=ju y4:=?_ Ka:=λt t' ht je LZ=>abq H0 jC jD BL t t' ht je LZ My:=λt t' ht je h1 h2=>ab7 H0 jC jD IE t t' ht je h1 h2 flag:=hWk IZ:=λk CR CY=>aad p u iz hWk CR CY lN:=n7 tZ:=λe e' he he' h=>aaU _ (fX L r xs) hr.card n7 e e' he he' h LH:=gd abJ:=λw j=>aeZ w j adS:=⟨L+1,rfl⟩ w3:=hw3 }
  · calc aD (bF L r) (L+1)=∑ _t:Fin (aD (bF L r) (L+1)),1:=by simp
      _≤∑ t,fD p (c_ s L r pa co) (fX L r xs) t:=YS (λt _=>ha1 t)
  · intro t w;constructor;(· exact ZO (dE p _ (a9 (D:=G) (show (c_ s L r pa co).lv t+1≤(c_ s L r pa co).lv v from h) (kq v)));have h':e9 (bF L r) L t.val=w:=h;obtain ⟨h1,h2, -⟩:=BT (ℓ:=bF L r) t.isLt;rw[h']at h1 h2;rw[dO]at h2;exact ⟨h1,h2⟩);· exact ZO (dE p _ (a9 (D:=G) (show (c_ s L r pa co).lv t+1≤(c_ s L r pa co).lv v from h) (kq v)));by_cases hw:w≤L;(· exact Ee hw h1 (lt_of_lt_of_eq h2 (dO (bF L r) w).symm));· exact Ee hw h1 (lt_of_lt_of_eq h2 (dO (bF L r) w).symm);have h3:=h_ (bF L r) (show L+1≤w by omega);have h4:t.val<aD (bF L r) (L+1):=t.isLt;omega
  · intro w
    by_cases hw:w≤L;(· rw[lH hw];exact E3 w hw);· rw[aaS hw,XC,Ws];obtain ⟨w',rfl⟩:∃ w',w=w'+1:=⟨w - 1,by omega⟩;have h1:lcs G (w'+1)=⊥:=le_bot_iff.mp ((a9 (D:=G) (show L+1≤w'+1 by omega)).trans (VG HL));have h2:dK p G (w'+1)=⊥:=le_bot_iff.mp ((p7 p w').trans (VG h1));rw[h1,h2]
  · intro w;rcases w with (_ | w);(· rw[lcs_zero, ← h0];refine le_sup_of_le_left (ZW ?_);rintro _ ⟨i,hi,rfl⟩;exact ⟨⟨_,qL (Z5 L) hi⟩,wM (Z5 L) hi,Dx xs (Z5 L) hi⟩);· rw[lcs_zero, ← h0]
  · show (if h:aD (bF L r) w+i<aD (bF L r) (L+1) then
        fX L r xs ⟨aD (bF L r) w+i,h⟩ else 1)=xs w i
    rw[dif_pos (qL hw hi)];exact Dx xs hw hi
noncomputable def gR [Finite G] (p s:ℕ) (u:ℕ→G) (w:ℕ):ℕ:=(aZ p s u (gI p s u) w).r
noncomputable def AS [Finite G] (p s:ℕ) (u:ℕ→G) (w i:ℕ):G:=(aZ p s u (gI p s u) w).x i
noncomputable def QH [Finite G] (p s:ℕ) (u:ℕ→G) (w i:ℕ):ℕ:=(aZ p s u (gI p s u) w).l9 i
noncomputable def A4 [Finite G] (p s:ℕ) (u:ℕ→G) (w i:ℕ):ℕ:=(aZ p s u (gI p s u) w).gN i
lemma q7 (p s:ℕ) (u:ℕ→G) (L0:lT G) (i:ℕ):(aZ p s u L0 1).gN i=ez (dD (dS s u 0 L0) (dK p G 1) (cN s 0 L0)) i/s:=by rw[xT];exact uu
lemma DS (p s:ℕ) (u:ℕ→G) (L0:lT G) (i:ℕ):(aZ p s u L0 1).l9 i=ez (dD (dS s u 0 L0) (dK p G 1) (cN s 0 L0)) i % s:=by rw[xT];exact u7
lemma v5 (p s:ℕ) (u:ℕ→G) (L0:lT G) {i i':ℕ} (h:i≤ i') (gJ:i'< (aZ p s u L0 1).r):(aZ p s u L0 1).gN i≤(aZ p s u L0 1).gN i':=by rw[q7,q7];have h1:i'< (dD (dS s u 0 L0) (dK p G 1) (cN s 0 L0)).card:=gJ;exact Nat.div_le_div_right (abZ _ h h1)
lemma D8 (p s:ℕ) (u:ℕ→G) (L0:lT G) {i i':ℕ} (hi:i< (aZ p s u L0 1).r) (gJ:i'< (aZ p s u L0 1).r) (hp:(aZ p s u L0 1).l9 i=(aZ p s u L0 1).l9 i') (hc:(aZ p s u L0 1).gN i=(aZ p s u L0 1).gN i'):i=i':=by rw[DS,DS]at hp;rw[q7,q7]at hc;have h1:=W7 (ez (dD (dS s u 0 L0) (dK p G 1) (cN s 0 L0)) i) s;have h2:=W7 (ez (dD (dS s u 0 L0) (dK p G 1) (cN s 0 L0)) i') s;rw[hp,hc]at h1;exact abC _ hi gJ (h1.symm.trans h2)
lemma I7 [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) {s:ℕ}
    (hs:2≤ s) (u:ℕ→G) (iz:cW (pN p G) u s)
    (hW:d7 (pN p G) u s=lcs G 1)
    (ju:∀ k<s,u k∉ZA (u '' ZI k)⊔bZ p G):
    ∃ (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ),d.s=s∧d.n≤ m∧
      r 0=ZP G∧aE p u d X r :=by
 have:Fact p.Prime:=⟨hp⟩
 have qM:IsPGroup p G:=Z8 hG
 have:XR G:=qM.isNilpotent
 have lL:0<s:=by omega
 have k4:∀ a<s,(gI p s u).x a=u a:=λa ha=>ov p s u ha
 have kG:s≤(gI p s u).r :=VZ s _
 have v8:ZA ((gI p s u).x '' ZI (gI p s u).r)=⊤:=by apply e8;rw[eD qM,Yn];intro g _;exact abA p s u g
 have dC:=D7 hp hG hW
 have hU:=Qz p s u (gI p s u) hp hG lL k4 (by rw[v8,Oe]) dC kG
 obtain ⟨N,hN⟩:∃ N,lcs G N=⊥:=Yk.mp inferInstance
 have hL:lcs G (N+1+1)=⊥:=le_bot_iff.mp (hN▸a9 (D:=G) (show N≤N+1+1 by omega))
 have Ci:∀ w i,i<gR p s u w→ AS p s u w i∉ZA (AS p s u w '' ZI i)⊔dK p G w:=by intro w i hi;rcases w with (_ | w);(· exact aa8 p s u ju hi);· exact aa8 p s u ju hi
 have Heq:∀ w,ZA (AS p s u w '' ZI (gR p s u w))⊔dK p G w=lcs G w:=by intro w;rcases w with (_ | w);(· show ZA ((gI p s u).x '' ZI (gI p s u).r)⊔bZ p G=lcs G 0;rw[v8,Oe,lcs_zero]);· apply le_antisymm;(· refine sup_le ?_ (p7 p w);rw[ZE];rintro _ ⟨i, -,rfl⟩;exact oK p s u (gI p s u) (w+1) i);· refine sup_le ?_ (p7 p w)
 have E3:∀ w,p^gR p s u w*ZB (dK p G w)=ZB (lcs G w):=by intro w;have cO:∀ i,AS p s u w i∈lcs G w:=(λi=>oK p s u (gI p s u) w i);have hN':∀ j,(ZA (AS p s u w '' ZI j)⊔dK p G w).Normal:=(λj=>j5 p w _ (by rintro _ ⟨i, -,rfl⟩; exact cO i));have h1:=tL hp hG (dK p G w) (v:=AS p s u w) (gR p s u w) (λk hk=>Ci w k hk);have h2:=lQ hp.pos (dK p G w) (AS p s u w) hN' (λj=>rT p w _ (cO j)) (gR p s u w);rw[Heq w]at h1 h2;exact le_antisymm h1 h2
 have aef:gR p s u 0=ZP G:=by have h1:p^gR p s u 0*ZB (bZ p G)=ZB (lcs G 0):=E3 0;have h2:=Xj (frattini G);rw[lJ qM,eD qM]at h2;have h3:ZB (lcs G 0)=ZB G:=(by rw[lcs_zero,Yq]);have h4:0<ZB (bZ p G):=XJ;have h6:p^gR p s u 0*ZB (bZ p G)=p^ZP G*ZB (bZ p G):=(by rw[← h2, ← h3,h1]);exact Zj hp.two_le (YF h4 h6)
 have jC:∀ w i,i<gR p s u (w+1)→QH p s u (w+1) i<gR p s u w:=λw i hi=> (m7 p s u (gI p s u) lL kG w hi).1
 have jD:∀ w i,i<gR p s u (w+1)→ A4 p s u (w+1) i<s:=λw i hi=> (m7 p s u (gI p s u) lL kG w hi).2.1
 have H1:∀ i,i<gR p s u 1→QH p s u 1 i<A4 p s u 1 i:=λi hi=> (m7 p s u (gI p s u) lL kG 0 hi).2.2.1 rfl
 have Hx:∀ w i,i<gR p s u (w+1)→ AS p s u (w+1) i=⁅AS p s u w (QH p s u (w+1) i),AS p s u 0 (A4 p s u (w+1) i)⁆:=by intro w i hi;obtain ⟨-,hc, -,he⟩:=m7 p s u (gI p s u) lL kG w hi;have e0:AS p s u 0 (A4 p s u (w+1) i)=u (A4 p s u (w+1) i):= ov p s u hc;rw[e0];exact he
 have NC:∀ k≤ s,∀ a b,a<b→ b<k→⁅u a,u b⁆∈ZA (AS p s u 1 '' {i | i<gR p s u 1∧A4 p s u 1 i<k})⊔pN p G:=λk hk a b hab hb=>m_ p s u (gI p s u) lL k4 hk hab hb
 have BL:∀ i i',i≤ i'→i'<gR p s u 1→ A4 p s u 1 i≤A4 p s u 1 i':=λi i' h gJ=>v5 p s u (gI p s u) h gJ
 have IE:∀ i i',i<gR p s u 1→i'<gR p s u 1→QH p s u 1 i=QH p s u 1 i'→ A4 p s u 1 i=A4 p s u 1 i'→i=i':=λi i' hi gJ hp' hc=>D8 p s u (gI p s u) hi gJ hp' hc
 have Hw3:∀ i,i<gR p s u 2→ A4 p s u 2 i≤A4 p s u 1 (QH p s u 2 i):=λi hi=>aak p s u (gI p s u) hi
 obtain ⟨d,X,p9,n6, -⟩:=Jb (L:=N+1) (r :=gR p s u) (xs:=AS p s u) (pa:=QH p s u) (co:=A4 p s u) hp hG u kG jC jD H1 Hx k4 v8 (λw _=>hU w) hL (by omega) Ci (λw _=>E3 w) NC BL IE iz Hw3
 refine ⟨d,X,bF (N+1) (gR p s u),p9,?_,?_,n6⟩
 · have h1:=n6.fo.card;rw[hG]at h1;have h2:=Zj hp.two_le h1;rw[h2];exact n6.HR
 · rw[lH (Z5 _)];exact aef
lemma q6 [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m)
    (w5:lcs G 1≠⊥):
    ∃ (u:ℕ→G) (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ),
      2≤b8 G∧d.s=b8 G∧
      lcs G 1≤⁅ZA (u '' ZI d.s),ZA (u '' ZI d.s)⁆⊔lcs G 2∧
      cW (pN p G) u d.s∧d7 (pN p G) u d.s=lcs G 1∧
      (∀ k<d.s,u k∉ZA (u '' ZI k)⊔bZ p G)∧
      d.n≤ m∧r 0=ZP G∧aE p u d X r :=by
 obtain ⟨bR,u,iz,hW,ju,dC⟩:=FJ hp hG w5
 obtain ⟨d,X,r,p9,bY,ael,n6⟩:=I7 hp hG bR u iz hW ju
 refine ⟨u,d,X,r,bR,p9,?_,?_,?_,?_,bY,ael,n6⟩
 · rw[p9];exact dC
 · rw[p9];exact iz
 · rw[p9];exact hW
 · rw[p9];exact ju
end aY
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
abbrev aR (c:ℕ) (r :Fin c→ℕ):Type:=Σ i:Fin c,Fin (r i)
abbrev kM (p c:ℕ) (r :Fin c→ℕ) (a:aR c r→ℕ):Type:=(k:aR c r)→(h:aR c r)→Fin (p^a h)
section PowerWordCount
variable (p:ℕ) {c:ℕ} {r :Fin c→ℕ} (a:aR c r→ℕ)
def kB (k h:aR c r) (x:ℕ):Prop:=k.1<h.1∨(h.1=k.1∧h.2.val<k.2.val∧p∣x)∨x =0
def oC (B:kM p c r a):Prop:=∀ k h,kB p k h (B k h).val
def BU (k h:aR c r):ℕ:=(if k.1<h.1 then a h else 0)+(if h.1=k.1∧h.2.val<k.2.val then a h - 1 else 0)
def sL (i:Fin c):ℕ:=∑ v:Fin (r i),a ⟨i,v⟩
def oM (i:Fin c):ℕ:=∑ u∈Zb.filter (λu=>i<u),sL a u
def qG:ℕ:=∑ i:Fin c,(r i* oM a i+∑ v:Fin (r i),(r i - 1 - v.val)*(a ⟨i,v⟩ - 1))
def oA:ℕ:=∑ i:Fin c,(r i* oM a i+(r i - 1)*(sL a i - r i))
lemma QQ (k h:aR c r):ZB {x:Fin (p^a h)//kB p k h x.val}≤p^BU a k h:=by
 unfold BU;by_cases h1:k.1<h.1
 · rw [lH (Z5 _)];rw[if_pos h1,if_neg h2,add_zero]
   calc ZB {x:Fin (p^a h)//kB p k h x.val}≤ZB (Fin (p^a h)):=
         Finite.card_subtype_le _
     _=p^a h:=Xx _
 · by_cases h2:h.1=k.1∧h.2.val<k.2.val
   · rw [if_neg h1,if_pos h2,zero_add];have xB:∀ x:{x:Fin (p^a h)//kB p k h x.val},p∣x.1.val:=(by intro x;have hx:=x.2;unfold kB at hx;rcases hx with (h' | ⟨_,_,hd⟩ | h0);(· exact absurd h' h1);(· exact hd);· exact hd;exact dvd_zero p);have f8:∀ x:{x:Fin (p^a h)//kB p k h x.val},x.1.val/p<p^(a h - 1):=(by intro x;have hx:x.1.val<p^a h:=x.1.isLt;rcases Yl (a h) with (ha | ha);(· have hp1:p^a h=1:=(by rw[ha,XC]);have k4:x.1.val=0:=(by omega);have e:a h - 1=0:=(by omega);rw[e,k4,Nat.zero_div,XC];exact Nat.one_pos);· have hp1:p^a h=1:=(by rw[ha,XC]);have pW:x.1.val<p*p^n:=(by rw[← Vh, ← hn];exact hx);have e:a h - 1=n:=(by omega);rw[e];exact Nat.div_lt_of_lt_mul pW);let f:{x:Fin (p^a h)//kB p k h x.val}→Fin (p^(a h - 1)):=λx => ⟨x.1.val/p,f8 x⟩
     have hf:Zw f:=by
      intro x y A5;have e:x.1.val/p=y.1.val/p:= congrArg SN A5;apply Zn;apply YQ
      calc x.1.val=x.1.val/p*p:=(OP (xB x)).symm
        _=y.1.val/p*p:=by rw[e]
        _=y.1.val:= OP (xB y)
     calc ZB {x:Fin (p^a h)//kB p k h x.val}≤ZB (Fin (p^(a h - 1))):=
           Z7 f hf
       _=p^(a h - 1):=Xx _
   · rw [p9];have h0:∀ x:{x:Fin (p^a h)//kB p k h x.val},x.1.val=0:=(by intro x;have hx:=x.2;unfold kB at hx;rcases hx with (h' | ⟨e1,e2,_⟩ | h0);(· exact absurd h' h1);(· exact (h2 ⟨e1,e2⟩).elim);· exact h0);have hf:Zw (λ_:{x:Fin (p^a h)//kB p k h x.val}=> ()):=by intro x y _;apply Zn;apply YQ;rw[h0 x,h0 y]
     calc ZB {x:Fin (p^a h)//kB p k h x.val}≤ZB Unit:=
           Z7 _ hf
       _=1:=Nat.card_unique
lemma E5:ZB {B:kM p c r a//oC p a B}≤p^(∑ k,∑ h,BU a k h):=by
 have e1:{B:kM p c r a//oC p a B}≃((k:aR c r)→{row:(h:aR c r)→Fin (p^a h)//∀ h,kB p k h (row h).val}):= @Equiv.subtypePiEquivPi (aR c r) (λ_=> (h:aR c r)→Fin (p^a h)) (λk row=> ∀ h,kB p k h (row h).val);have e2:∀ k:aR c r,{row:(h:aR c r)→Fin (p^a h)//∀ h,kB p k h (row h).val}≃((h:aR c r)→{x:Fin (p^a h)//kB p k h x.val}):=(λk=> @Equiv.subtypePiEquivPi (aR c r) (λh=>Fin (p^a h)) (λh x =>kB p k h x.val));rw[Z9 e1,P7]
 calc ∏ k,ZB {row:(h:aR c r)→Fin (p^a h)//∀ h,kB p k h (row h).val}
       =∏ k,∏ h,ZB {x:Fin (p^a h)//kB p k h x.val}:=by refine Tv rfl (λk _=>?_);rw[Z9 (e2 k),P7]
   _≤∏ k,∏ h,p^BU a k h:=U3 λk _=>U3 λh _=>QQ p a k h
   _=p^(∑ k,∑ h,BU a k h):=by simp only[XG]
lemma abo:∑ k,∑ h,BU a k h=qG a:=by
 unfold qG;rw[Tf];refine Z6 rfl (λi _=>?_);have hA:∑ h:aR c r,(if i<h.1 then a h else 0)= oM a i:=by rw[Tf];unfold oM sL;rw[Xo];refine Z6 rfl (λu _=>?_);by_cases hu:i<u;(· simp[hu]);· simp[hu]
 have hB:∀ j:Fin (r i),
     ∑ h:aR c r,(if h.1=i∧h.2.val<j.val then a h - 1 else 0)=
       ∑ v:Fin (r i),(if v.val<j.val then a ⟨i,v⟩ - 1 else 0):=by
   intro j
   rw[Tf,Fintype.sum_eq_single i]
   · simp
   · intro u hu;simp[hu]
 have afo:∀ j:Fin (r i),∑ h,BU a ⟨i,j⟩ h= oM a i+∑ v:Fin (r i),(if v.val<j.val then a ⟨i,v⟩ - 1 else 0):=(by intro j;rw[← hA, ← hB j, ← WG];rfl);rw[Z6 rfl λj _=>afo j,WG,XB,Y9,Z4,smul_eq_mul,OQ];congr 1;refine Z6 rfl (λv _=>?_);rw[← Xo,XB,smul_eq_mul];congr 1;rw[← Fin.card_Ioi (a:=v)];congr 1;ext j;simp
lemma B8 (ha:∀ k,1≤a k):qG a≤oA a:=by unfold qG oA;refine YS (λi _=>?_);have hs:∑ v:Fin (r i),(a ⟨i,v⟩ - 1)=sL a i - r i:=(by have h1:∑ v:Fin (r i),(a ⟨i,v⟩ - 1+1)=sL a i:=Z6 rfl (λv _=>V6 (ha _));rw[WG,XB,Y9,Z4,smul_eq_mul,Uj]at h1;omega);have h2:∑ v:Fin (r i),(r i - 1 - v.val)*(a ⟨i,v⟩ - 1)≤∑ v:Fin (r i),(r i - 1)*(a ⟨i,v⟩ - 1):=YS (λv _=>Zt (RV _ _) YI);rw[← OX,hs]at h2;exact Tj h2 _
lemma Jv:ZB {B:kM p c r a//oC p a B}≤p^qG a:=by rw[← abo];exact E5 p a
end PowerWordCount
section PowerWordGroup
variable {p:ℕ} [hp:Fact p.Prime]
lemma xg {Q:Type u} [Group Q] [Finite Q] (hQ:IsPGroup p Q) {n:ℕ} (y:Fin n→Q) (d5:ZA (ZF y)=⊤) (O8:∀ v,ZA (y '' {w | w≠v})≠⊤) (e:Fin n→ℕ) (he:(ZV λv=>y v^e v).prod∈frattini Q) (v:Fin n):p∣e v:=by by_contra hv;have kC:(dN Q).ker= frattini Q:=JG hQ;have qv:∏ w,(dN Q) (y w)^e w=1:=(by have h1:(dN Q) (ZV λv=>y v^e v).prod=1:=(by rw[← Zm,kC];exact he);rw[Ri,UG,Ov]at h1;simp only[TW,map_pow]at h1;exact h1);have hM:(dN Q) (y v)^e v∈(ZA (y '' {w | w≠v})).map (dN Q):=(by have h2:(dN Q) (y v)^e v*∏ w∈Zb.erase v,(dN Q) (y w)^e w=1:=(by rw[Ud Zb (λw=> (dN Q) (y w)^e w) (Ze v)];exact qv);have h3:∏ w∈Zb.erase v,(dN Q) (y w)^e w∈(ZA (y '' {w | w≠v})).map (dN Q):=(by refine prod_mem (λw hw=>?_);have cO:y w∈y '' {w | w≠v}:=⟨w,WE hw,rfl⟩;exact pow_mem (V9 (dN Q) (ZD cO)) _);rw[TE h2];exact inv_mem h3);have aeb:(dN Q) (y v)^p=1:=(by rw[← map_pow, ← Zm,kC,eD hQ];exact f9 p (y v));have acx:Nat.Coprime (e v) p:=Nat.Coprime.symm ((Tn hp.out).mpr hv);have hyM:(dN Q) (y v)∈(ZA (y '' {w | w≠v})).map (dN Q):=(by have e1:(dN Q) (y v)=((dN Q) (y v)^(e v:ℤ))^(Nat.gcdA (e v) p)*((dN Q) (y v)^(p:ℤ))^(Nat.gcdB (e v) p):=(by rw[← Ty, ← Ty, ← Ob, ← OV,Nat.Coprime.gcd_eq_one acx,PO,zpow_one]);rw[e1];refine mul_mem (Oc ?_ _) (Oc ?_ _);(· rw[Wr];exact hM);· rw[Wr];exact one_mem _);obtain ⟨s,hs,hsy⟩:=Zp.mp hyM;have hyK:y v∈ZA (y '' {w | w≠v})⊔frattini Q:=(by have hk:s⁻¹*y v∈frattini Q:=(by rw[← kC,Zm,YN,WA,hsy,Od]);have oG:y v=s*(s⁻¹*y v):=(by group);rw[oG];exact VR hs hk);have qC:ZA (y '' {w | w≠v})⊔frattini Q=⊤:=(by rw[Yn, ← d5,ZE];rintro _ ⟨w,rfl⟩;by_cases hw:w=v;(· rw[hw];exact hyK);· have cO:y w∈y '' {w | w≠v}:=⟨w,hw,rfl⟩;exact ZL (ZD cO));exact O8 v (e8 qC)
lemma z9 {H:Type u} [Group H] (N:Subgroup H) [N.Normal] [Finite (H⧸N)] (hQ:IsPGroup p (H⧸N)) {n:ℕ} (x:Fin n→H) (d5:ZA (ZF λv=> (x v:H⧸N))=⊤) (O8:∀ v,ZA ((λw=> (x w:H⧸N)) '' {w | w≠v})≠⊤) (j:Fin n) (A:ℕ) (hA:1≤A) (b:Fin n→ℕ) (z:H) (hz:z∈N) (nU:x j^p^A=(ZV λv=>x v^b v).prod*z) (v:Fin n):p∣b v:=by refine xg hQ (λv=> (x v:H⧸N)) d5 O8 b ?_ v;show (ZV λv=> (x v:H⧸N)^b v).prod∈frattini (H⧸N);have h1:((x j^p^A:H):H⧸N)=(((ZV λv=>x v^b v).prod:H):H⧸N):=(by rw[nU,QuotientGroup.mk_mul,(Yb z).mpr hz,Uj]);have h2:(((ZV λv=>x v^b v).prod:H):H⧸N)=(ZV λv=> (x v:H⧸N)^b v).prod:=(by rw[← Yh,Ri,UG];simp only[TW,Yh,VE]);rw[← h2, ← h1,VE,eD hQ];obtain ⟨A',rfl⟩:∃ A',A=A'+1:=⟨A - 1,by omega⟩;rw[show p^(A'+1)=p*p^A' from Vh p A',WP];exact pow_mem (f9 p _) _
abbrev fq (G:Type u) [Group G] (i:ℕ):Type u:=↥(lcs G i)⧸(lcs G (i+1)).subgroupOf (lcs G i)
structure k9 (p:ℕ) {G:Type u} [Group G] {c:ℕ} {r :Fin c→ℕ}
    (a:aR c r→ℕ) (g:aR c r→G) (B:kM p c r a):Prop where
  mem:∀ k,g k∈lcs G k.1
  gen:∀ i:Fin c,ZA (ZF λv:Fin (r i)=> (YB (⟨g ⟨i,v⟩,mem ⟨i,v⟩⟩:lcs G i):fq G i))=⊤
  irr :∀ (i:Fin c) (v:Fin (r i)),ZA ((λw:Fin (r i)=> (YB (⟨g ⟨i,w⟩,mem ⟨i,w⟩⟩:lcs G i):fq G i)) '' {w | w≠v})≠⊤
  pos:∀ k,1≤a k
  supp:∀ k h,¬ k.1<h.1→¬ (h.1=k.1∧h.2.val<k.2.val)→(B k h).val=0
  pow : ∀ (i:Fin c) (j:Fin (r i)),g ⟨i,j⟩^p^a ⟨i,j⟩=
      (ZV λv:Fin (r i)=>g ⟨i,v⟩^(B ⟨i,j⟩ ⟨i,v⟩).val).prod*
      (ZV λu:Fin c=>if i<u then
        (ZV λv:Fin (r u)=>g ⟨u,v⟩^(B ⟨i,j⟩ ⟨u,v⟩).val).prod else 1).prod
lemma m4 {G:Type u} [Group G] {c:ℕ} {r :Fin c→ℕ} (g:aR c r→G)
    (cO:∀ k,g k∈lcs G k.1) (b:aR c r→ℕ) (i:Fin c):
    (List.ofFn λu:Fin c=>if i<u then
      (ZV λv:Fin (r u)=>g ⟨u,v⟩^b ⟨u,v⟩).prod else 1).prod∈
        lcs G ((i:ℕ)+1):=by
  refine W8 _ λx hx =>?_
  rw[XH]at hx
  obtain ⟨u,rfl⟩:=hx
  dsimp only
  split_ifs with hu
  · refine W8 _ (λy hy=>?_);rw[XH]at hy;obtain ⟨v,rfl⟩:=hy;exact X4 _ (a9 (Nat.succ_le_of_lt (hu:(i:ℕ)<u)) (cO ⟨u,v⟩)) _
  · exact Ym _
lemma k9.KW {G:Type u} [Group G] [Finite G] (hG:IsPGroup p G) {c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G} {B:kM p c r a} (hd:k9 p a g B) (i:Fin c) (j v:Fin (r i)):p∣(B ⟨i,j⟩ ⟨i,v⟩).val:=by
 have hQ:IsPGroup p (fq G i):=(hG.to_subgroup _).to_quotient _;have gd:=m4 g hd.mem (λh=> (B ⟨i,j⟩ h).val) i
 have Np:(ZV λu:Fin c=>if i<u then
     (ZV λv:Fin (r u)=>g ⟨u,v⟩^(B ⟨i,j⟩ ⟨u,v⟩).val).prod else 1).prod∈
       lcs G i:=a9 (Xd _) gd
 have hz:(⟨_,Np⟩:lcs G i)∈(lcs G ((i:ℕ)+1)).subgroupOf (lcs G i):=ZU.mpr gd
 have nU:(⟨g ⟨i,j⟩,hd.mem ⟨i,j⟩⟩:lcs G i)^p^a ⟨i,j⟩=
     (ZV λw:Fin (r i)=>
       (⟨g ⟨i,w⟩,hd.mem ⟨i,w⟩⟩:lcs G i)^(B ⟨i,j⟩ ⟨i,w⟩).val).prod*⟨_,Np⟩:=by
   apply (lcs G i).subtype_injective
   rw[YN,map_pow,Ri,UG]
   simp only[TW,map_pow,Ue]
   exact hd.pow i j
 exact z9 ((lcs G ((i:ℕ)+1)).subgroupOf (lcs G i)) hQ (λw=> (⟨g ⟨i,w⟩,hd.mem ⟨i,w⟩⟩:lcs G i)) (hd.gen i) (hd.irr i) j (a ⟨i,j⟩) (hd.pos _) (λw=> (B ⟨i,j⟩ ⟨i,w⟩).val) _ hz nU v
lemma k9.ac7 {G:Type u} [Group G] [Finite G] (hG:IsPGroup p G) {c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G} {B:kM p c r a} (hd:k9 p a g B):oC p a B:=by rintro ⟨i,j⟩ ⟨u,v⟩;by_cases h1:i<u;(· exact XD h1);by_cases h2:u=i∧v.val<j.val;(· obtain ⟨hu,hv⟩:=h2;subst hu;exact XU (XD ⟨rfl,hv,hd.KW hG _ _ _⟩));· exact XU (XU (hd.supp ⟨i,j⟩ ⟨u,v⟩ h1 h2))
def lD (p c:ℕ) (r :Fin c→ℕ) (a:aR c r→ℕ):Set (kM p c r a):=
  {B | ∃ (G:Type) (_:Group G) (_:Finite G) (g:aR c r→G),
    IsPGroup p G∧k9 p a g B}
lemma Bb (c:ℕ) (r :Fin c→ℕ) (a:aR c r→ℕ):(lD p c r a).ncard≤p^qG a:=by
 have gT:lD p c r a⊆{B | oC p a B}:=by rintro B ⟨G,_,_,g,hG,hd⟩;exact hd.ac7 hG
 calc (lD p c r a).ncard≤{B | oC p a B}.ncard:=
       YW gT (Zr _)
   _=ZB {B:kM p c r a//oC p a B}:=(WB _).symm
   _≤p^qG a:=Jv p a
lemma K7 (c:ℕ) (r :Fin c→ℕ) (a:aR c r→ℕ) (ha:∀ k,1≤a k):(lD p c r a).ncard≤p^oA a:=(Bb c r a).trans (Zk hp.out.pos (B8 a ha))
lemma zR {Q:Type u} [Group Q] {n:ℕ} (y:Fin n→Q) (oH:∀ (m:ℕ) (z:Fin m→Q),ZA (ZF z)=⊤→n≤ m) (v:Fin n):ZA (y '' {w | w≠v})≠⊤:=by intro qC;obtain ⟨m,rfl⟩:∃ m,n=m+1:=⟨n - 1,by have:=v.isLt; omega⟩;have hr :ZF (y∘v.succAbove)=y '' {w | w≠v}:=(by rw[Wh,Fin.range_succAbove];ext w;simp);have h:= oH m (y∘v.succAbove) (by rw[hr]; exact qC);omega
lemma kA {M:Type*} [Monoid M] (n:ℕ):∀ (f:Fin n→M) (i:Fin n),(∀ u,u< i→ f u=1)→(ZV f).prod= f i*(ZV λu=>if i<u then f u else 1).prod:=by
  induction n with
  | zero=>intro f i; exact i.elim0
  | succ n ih=>
    intro f i hf;rcases Fin.eq_zero_or_eq_succ i with (rfl | ⟨i',rfl⟩);· simp[TD,Fin.succ_pos]
    · simp[TD,Fin.succ_pos];have hrec:=ih (λu=>f u.succ) i' (λu hu=>hf u.succ (TJ.mpr hu));rw[TD,RO,hf0,Ws,hrec];conv_rhs=>rw[TD,RO]
      simp[TJ,Ou]
section Bridge
variable {G:Type u} [Group G] {c:ℕ} {r :Fin c→ℕ}
def c9 (g:aR c r→G) (e:aR c r→ℕ) (u:Fin c):G:=(ZV λv:Fin (r u)=>g ⟨u,v⟩^e ⟨u,v⟩).prod
def jM (g:aR c r→G) (e:aR c r→ℕ):G:=(ZV λu:Fin c=>c9 g e u).prod
def Bn (g:aR c r→G) (i:Fin c) (j:ℕ):Subgroup G:=ZA {x | ∃ v:Fin (r i),v.val<j∧g ⟨i,v⟩=x}⊔lcs G ((i:ℕ)+1)
def Gt (i:Fin c) (j:ℕ) (e:aR c r→ℕ):Prop:=∀ h:aR c r,(h.1< i∨(h.1=i∧j≤h.2.val))→e h=0
structure oT (p:ℕ) (a:aR c r→ℕ) (g:aR c r→G) where
  coord:G→(h:aR c r)→Fin (p^a h)
  uniq:∀ e:(h:aR c r)→Fin (p^a h),coord (jM g λh=> (e h).val)=e
  sub:∀ (i:Fin c) (j:ℕ) (x:G),x∈Bn g i j→∃ e:(h:aR c r)→Fin (p^a h),Gt i j (λh=> (e h).val)∧jM g (λh=> (e h).val)=x
lemma oT.rF {p:ℕ} {a:aR c r→ℕ} {g:aR c r→G}
    (nf:oT p a g) (i:Fin c) (j:ℕ) (x:G) (hx:x∈Bn g i j):
    Gt i j (λh=> (nf.coord x h).val)∧
      jM g (λh=> (nf.coord x h).val)=x:=by
  obtain ⟨e,he,qv⟩:=nf.sub i j x hx
  have hc:nf.coord x =e:=by rw[← qv];exact nf.uniq e
  rw[hc]
  exact ⟨he,qv⟩
structure aY (p:ℕ) (a:aR c r→ℕ) (g:aR c r→G) where
  mem:∀ k,g k∈lcs G k.1
  gen:∀ i:Fin c,ZA (ZF λv:Fin (r i)=> (YB (⟨g ⟨i,v⟩,mem ⟨i,v⟩⟩:lcs G i):fq G i))=⊤
  minimum:∀ (i:Fin c) (n:ℕ) (y:Fin n→ fq G i),ZA (ZF y)=⊤→ r i≤n
  pos:∀ k,1≤a k
  rel:∀ (i:Fin c) (j:Fin (r i)),g ⟨i,j⟩^p^a ⟨i,j⟩∈Bn g i j.val
  nf:oT p a g
def aY.dH {p:ℕ} {a:aR c r→ℕ} {g:aR c r→G} (S:aY p a g):kM p c r a:=λk=>S.nf.coord (g k^p^a k)
lemma aY.DY {p:ℕ} {a:aR c r→ℕ} {g:aR c r→G}
    (S:aY p a g):k9 p a g S.dH where
  mem:=S.mem
  gen:=S.gen
  irr :=λi v=>zR _ (S.minimum i) v
  pos:=S.pos
  supp:=by rintro ⟨i,j⟩ ⟨u,v⟩ h1 h2;have hs:=(S.nf.rF i j.val _ (S.rel i j)).1;refine hs ⟨u,v⟩ ?_;have nZ:u≤ i:=not_lt.mp h1;rcases lt_or_eq_of_le nZ with (hu | hu);(· exact XD hu);· subst hu;exact XU ⟨rfl,not_lt.mp λhv=>h2 ⟨rfl,hv⟩⟩
  pow := by
    intro i j;obtain ⟨hs,qv⟩:=S.nf.rF i j.val _ (S.rel i j)
    show g ⟨i,j⟩^p^a ⟨i,j⟩=
      (ZV λv:Fin (r i)=>g ⟨i,v⟩^(S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) ⟨i,v⟩).val).prod*
      (List.ofFn λu:Fin c=>if i<u then
        (ZV λv:Fin (r u)=>
          g ⟨u,v⟩^(S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) ⟨u,v⟩).val).prod else 1).prod
    have hf:∀ u,u< i→ c9 g (λh=> (S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) h).val) u=1:=(by intro u hu;unfold c9;refine WC (λx hx =>?_);rw[XH]at hx;obtain ⟨v,rfl⟩:=hx;have h0:(S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) ⟨u,v⟩).val=0:=hs ⟨u,v⟩ (XD hu);show g ⟨u,v⟩^(S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) ⟨u,v⟩).val=1;rw[h0,XC]);have oG:=kA _ (λu=>c9 g (λh=> (S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) h).val) u) i hf;conv_lhs=>rw[← qv]
    exact oG
end Bridge
lemma aY.KV {G:Type} [Group G] [Finite G] (hG:IsPGroup p G) {c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G} (S:aY p a g):S.dH∈lD p c r a:=⟨G,inferInstance,inferInstance,g,hG,S.DY⟩
end PowerWordGroup
end OMA.SimsLite
namespace OMA.SimsLite
section DataCount
lemma zU {α β:Type*} {S:Set α} (D:Finset β) (F:α→β) (hF:∀ s∈S,F s∈D) (eW:WT F S):S.ncard≤D.card:=by have h:=YL (t:=(D:Set β)) F (λs hs=>Yt.2 (hF s hs)) eW D.finite_toSet;rwa[Xy]at h
lemma Cr {α β:Type*} {S:Set α} (D:Finset β) (P:α→β→Prop) (n7:∀ s∈S,∃ d∈D,P s d) (abe:∀ s₁∈S,∀ s₂∈S,∀ d,P s₁ d→P s₂ d→s₁=s₂):S.ncard≤D.card:=by
 classical
 rcases D.eq_empty_or_nonempty with (hD | ⟨d₀, -⟩);(· have hS:S= ∅ :=(by ext s;simp only[UR,iff_false];intro hs;obtain ⟨d,hd, -⟩:=n7 s hs;simp[hD]at hd);simp[hS]);· let F:α→β:=(λs=>if h:∃ d∈D,P s d then h.choose else d₀);have hF:∀ s∈S,F s∈D ∧P s (F s):=(by intro s hs;have h:=n7 s hs;simp only[F,dif_pos h];exact h.choose_spec);refine zU D F (λs hs=> (hF s hs).1) ?_;intro s₁ h₁ s₂ h₂ heq;have h₂':P s₂ (F s₁):=(by rw[heq];exact (hF s₂ h₂).2);exact abe s₁ h₁ s₂ h₂ (F s₁) (hF s₁ h₁).2 h₂'
lemma Dh {ι α:Type*} {β:ι→Type*} {S:Set α} (I:Finset ι) (D:∀ i,Finset (β i)) (P:∀ i,α→β i→Prop) (n7:∀ s∈S,∃ i∈I,∃ d∈D i,P i s d) (abe:∀ s₁∈S,∀ s₂∈S,∀ i d,P i s₁ d→P i s₂ d→s₁=s₂):S.ncard≤∑ i∈I,(D i).card:=by rw[← P8];refine Cr (I.sigma D) (λs x =>P x.1 s x.2) ?_ ?_;(· intro s hs;obtain ⟨i,hi,d,hd,h⟩:=n7 s hs;exact ⟨⟨i,d⟩,SH.2 ⟨hi,hd⟩,h⟩);· intro s hs;exact abe s₁ h₁ s₂ h₂ i d hP₁ hP₂
abbrev og (k n:ℕ):Type:={a:Fin k→Fin (n+1)//(∀ i,0< (a i).val)∧∑ i,(a i).val=n}
def og.toComp {k n:ℕ} (a:og k n):Composition n where
  blocks:=ZV (λi=> (a.1 i).val)
  blocks_pos:=by intro x hx;rw[List.mem_ofFn]at hx;obtain ⟨i,rfl⟩:=hx;exact a.2.1 i
  blocks_sum:=by rw[List.sum_ofFn];exact a.2.2
lemma og.qw (k n:ℕ):Zw (@og.toComp k n):=by intro a b h;have h2:ZV (λi=> (a.1 i).val)=ZV (λi=> (b.1 i).val):= congrArg Ra h;have h3:=P9 h2;apply Zn;funext i;exact YQ (congrFun h3 i)
lemma Bl (k n:ℕ):Zy (og k n)≤2^(n - 1):=(SO _ (og.qw k n)).trans_eq (composition_card n)
abbrev f5 (m c:ℕ):Type:={r :Fin c→Fin (m+1)//(∀ i,0< (r i).val)∧∑ i,(r i).val≤ m}
def f5.toComp {m c:ℕ} (r :f5 m c):Composition (m+1) where
  blocks:=ZV (λi=> (r.1 i).val) ++[m+1 - ∑ i,(r.1 i).val]
  blocks_pos:=by intro x hx;rw[List.mem_append,List.mem_ofFn,List.mem_singleton]at hx;rcases hx with (⟨i,rfl⟩ | rfl);(· exact r.2.1 i);· have:=r.2.2;omega
  blocks_sum:=by rw[List.sum_append,List.sum_ofFn,List.sum_singleton];have:=r.2.2;omega
lemma f5.qw (m c:ℕ):Zw (@f5.toComp m c):=by intro a b h;have h2:ZV (λi=> (a.1 i).val) ++[m+1 - ∑ i,(a.1 i).val]=ZV (λi=> (b.1 i).val) ++[m+1 - ∑ i,(b.1 i).val]:= congrArg Ra h;have h3:ZV (λi=> (a.1 i).val)=ZV (λi=> (b.1 i).val):=List.append_inj_left' h2 (by simp);have h4:=P9 h3;apply Zn;funext i;exact YQ (congrFun h4 i)
lemma Kb (m c:ℕ):Zy (f5 m c)≤2^m:=by have h:=SO _ (f5.qw m c);rw[composition_card,XO]at h;exact h
def f5.tot {m c:ℕ} (r :f5 m c):ℕ:=∑ i,(r.1 i).val
def f5.r2 {m c:ℕ} (r :f5 m c):ℕ:=∑ i∈Zb.filter (λi:Fin c=>i.val=1),(r.1 i).val
def f5.r3 {m c:ℕ} (r :f5 m c):ℕ:=∑ i∈Zb.filter (λi:Fin c=>2≤ i.val),(r.1 i).val
lemma f5.Qa {m c:ℕ} (r :f5 m c):r.r2+r.r3≤ m:=by have Cn:Disjoint (Zb.filter (λi:Fin c=>i.val=1)) (Zb.filter (λi:Fin c=>2≤ i.val)):=(by rw[Finset.disjoint_filter];intro i _ h1 h2;omega);unfold f5.r2 f5.r3;rw[← Finset.sum_union Cn];exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans r.2.2
lemma rE {ι:Type*} [Fintype ι] (f:ι→ℕ) (A B:ℕ) (hA:Zy ι≤A) (hB:∀ i,f i≤B):∑ i,f i≤A*B:=by
 calc ∑ i,f i≤∑ _i:ι,B:=YS (λi _=>hB i)
   _=Zy ι*B:=by simp
   _≤A*B:=Zt hA YI
abbrev Lr (m s r₂ R₃:ℕ):Type:=(Fin r₂→Fin (s - 1))×(Fin R₃→Fin m×Fin m)
lemma QO (m s r₂ R₃:ℕ):Zy (Lr m s r₂ R₃)=(s - 1)^r₂*(m*m)^R₃:=by simp only[Tk,Fintype.card_fun,Z4]
lemma JE (m s r₂ R₃:ℕ) (hs:s≤ m+1) (hr :r₂+R₃≤ m):Zy (Lr m s r₂ R₃)≤ m^(2*m):=by rw[QO];rcases Yl m with (rfl | hm);(· have h1:r₂=0:=(by omega);have h2:R₃=0:=(by omega);subst h1;subst h2;simp);· have h1:r₂=0:=by omega
lemma GF (R m:ℕ):Zy (og R m)≤2^(m - 1):=Bl R m
abbrev bC (m:ℕ):Type:=Σ c:Fin (m+1),Σ s:Fin (m+1),Σ r :f5 m c.val,og (s.val - 1) r.r2×Lr m s.val r.r2 r.r3×og r.tot m
lemma Ja (m:ℕ):
    Zy (bC m)≤
      (m+1)*((m+1)*(2^m*(2^(m - 1)*(m^(2*m)*2^(m - 1))))):=by
 rw[TN]
 refine rE _ _ _ (by simp) (λc=>?_)
 rw[TN]
 refine rE _ _ _ (by simp) (λs=>?_)
 rw[TN]
 refine rE _ _ _ (Kb m c.val) (λr=>?_)
 have hr :=r.Qa
 rw[Tk,Tk]
 refine Zt ?_ (Zt ?_ ?_)
 · exact (Bl _ _).trans (Zk (by norm_num) (by omega))
 · exact (Bl _ _).trans (Zk (by norm_num) (by omega))
 · exact GF r.tot m
lemma Dk (m:ℕ) (hm:1≤ m):Zy (bC m)≤(m+1)^(5*m+2):=by
 refine (Ja m).trans ?_;have h1:2^(m - 1)≤2^m:=Zk (by norm_num) (RV m 1);have h2:m^(2*m)≤(m+1)^(2*m):=XX (Xd m) _
 have h8:(8:ℕ)≤(m+1)^3:=by
  calc (8:ℕ)=2^3:=by norm_num
    _≤(m+1)^3:=XX (by omega) 3
 have h3:2^m*2^m*2^m≤(m+1)^(3*m):=by
  calc 2^m*2^m*2^m=(2*2*2)^m:=by rw[OU,OU]
    _=8^m:=by norm_num
    _≤((m+1)^3)^m:=XX h8 m
    _=(m+1)^(3*m):=by rw[← WP]
 calc (m+1)*((m+1)*(2^m*(2^(m - 1)*(m^(2*m)*2^(m - 1)))))
     ≤(m+1)*((m+1)*(2^m*(2^m*((m+1)^(2*m)*2^m)))):=Zt YI (Zt YI (Zt YI (Zt h1 (Zt h2 h1))))
   _=(m+1)^2*(2^m*2^m*2^m)*(m+1)^(2*m):=by ring
   _≤(m+1)^2*(m+1)^(3*m)*(m+1)^(2*m):=Zt (Zt YI h3) YI
   _=(m+1)^(5*m+2):=by ring
end DataCount
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section ListProd
lemma uL {D:Type u} [Group D]:∀ (n:ℕ) (f:Fin n→D),
    sprod n f=(ZV f).prod
  | 0,f=>by show (1:D)=(ZV f).prod;rw[RP,List.prod_nil]
  | n+1,f=>by show f 0*sprod n (λi=>f i.succ)=_;rw[uL n,TD,RO]
lemma LL {D:Type u} {n n':ℕ} (h:n=n') (F:ℕ→D):ZV (λt:Fin n=>F t.val)=ZV (λt:Fin n'=>F t.val):=by subst h;rfl
lemma Br {D:Type u} [Monoid D] (r :ℕ→ℕ) (F:ℕ→D):∀ c:ℕ,
    (List.ofFn λt:Fin (aD r c)=>F t.val).prod=(ZV λi:Fin c=> (ZV λv:Fin (r i.val)=>F (aD r i.val+v.val)).prod).prod
  | 0=>by show (ZV λt:Fin 0=>F t.val).prod=(ZV λi:Fin 0=> (ZV λv:Fin (r i.val)=>F (aD r i.val+v.val)).prod).prod;rw[RP,RP]
  | c + 1 =>by
    have hL:(ZV λt:Fin (aD r c+r c)=>F t.val)=
        (ZV λt:Fin (aD r c)=>F t.val) ++
          (ZV λv:Fin (r c)=>F (aD r c+v.val)):=by
      rw[List.ofFn_add]<;>rfl
    have hR:(ZV λi:Fin (c+1)=>
        (ZV λv:Fin (r i.val)=>F (aD r i.val+v.val)).prod)=
        (ZV λi:Fin c=>
          (ZV λv:Fin (r i.val)=>F (aD r i.val+v.val)).prod) ++
          [(ZV λv:Fin (r c)=>F (aD r c+v.val)).prod]:=by
      rw[List.ofFn_add]<;>rfl
    show (ZV λt:Fin (aD r c+r c)=>F t.val).prod=_;rw[hL,hR,OY,OY,Br r F c,List.prod_singleton]
def tP {D:Type u} [One D] {n:ℕ} (f:Fin n→D) (k:ℕ):D:=
  if h:k<n then f ⟨k,h⟩ else 1
lemma Ep {D:Type u} [One D] {n:ℕ} (f:Fin n→D) (t:Fin n):tP f t.val= f t:=by unfold tP;exact dif_pos t.isLt
end ListProd
section LayerQuot
variable {G:Type u} [Group G]
lemma Bk (i:ℕ) {N:ℕ} (x:Fin N→G) (hx:∀ v,x v∈lcs G i)
    (h:lcs G i≤ZA (ZF x)⊔lcs G (i+1)):
    ZA (ZF λv=>
      (YB (⟨x v,hx v⟩:lcs G i):fq G i))=⊤:=by
  set Y:=ZA (ZF λv=> (YB (⟨x v,hx v⟩:lcs G i):fq G i)) with hY
  have hK:lcs G i≤(Y.comap (ZG ((lcs G (i+1)).subgroupOf (lcs G i)))).map (lcs G i).subtype:=by refine h.trans (sup_le ?_ ?_);(· rw[ZE];rintro _ ⟨v,rfl⟩;exact ⟨⟨x v,hx v⟩,ZD ⟨v,rfl⟩,rfl⟩);· intro z hz;have Gv:z∈lcs G i:=a9 (Xd i) hz;refine ⟨⟨z,Gv⟩,?_,rfl⟩;show ZG ((lcs G (i+1)).subgroupOf (lcs G i)) ⟨z,Gv⟩∈Y;have h1:ZG ((lcs G (i+1)).subgroupOf (lcs G i)) ⟨z,Gv⟩=1:=(Yb _).mpr (ZU.mpr hz);rw[h1];exact Y.one_mem
  rw[Yn]
  rintro q -
  obtain ⟨z,rfl⟩:=Z1 q
  obtain ⟨z',Gv,hzz⟩:=hK z.2
  have hz2:z'=z:=Zn hzz
  rw[hz2]at Gv
  exact Gv
lemma vE (i:ℕ) {N:ℕ} (x:Fin N→lcs G i) (h:ZA (ZF λv=> (YB (x v):fq G i))=⊤):lcs G i≤ZA (ZF λv=> (x v:G))⊔lcs G (i+1):=by
  intro z hz;set M:=ZA (ZF λv=> (x v:G))⊔lcs G (i+1) with hM
  have cT:ZA (ZF λv=> (YB (x v):fq G i))≤
      (M.subgroupOf (lcs G i)).map
        (ZG ((lcs G (i+1)).subgroupOf (lcs G i))):=by
    rw[ZE]
    rintro _ ⟨v,rfl⟩
    exact ⟨x v,ZU.mpr (ZL (ZD ⟨v,rfl⟩)),rfl⟩
  rw[h]at cT;obtain ⟨z',Gv,hzz⟩:= cT (ZQ (YB (⟨z,hz⟩:lcs G i):fq G i));have aeI:(YB z':fq G i)=YB ⟨z,hz⟩:=hzz;have h2:z'⁻¹*⟨z,hz⟩∈(lcs G (i+1)).subgroupOf (lcs G i):=W6.mp aeI;have jN:((z'⁻¹*⟨z,hz⟩:lcs G i):G)∈lcs G (i+1):=ZU.mp h2;have afB:(z':G)∈M:=ZU.mp Gv;have h3:z=(z':G)*((z'⁻¹*⟨z,hz⟩:lcs G i):G):=(by simp);rw[h3];exact M.mul_mem afB (ZO jN)
lemma M7 [Finite G] {p:ℕ} (hp:p.Prime) (i R:ℕ) (cZ:p^R*ZB (dK p G i)=ZB (lcs G i)) (N:ℕ) (y:Fin N→ fq G i) (hy:ZA (ZF y)=⊤):R≤N:=by choose x hx using (λv=>Z1 (y v));have O2:ZA (ZF λv=> (YB (x v):fq G i))=⊤:=(by have e:(λv=> (YB (x v):fq G i))=y:= funext hx;rw[e];exact hy);have h1:=vE i x O2;have hxN:∀ j,tP (λv=> (x v:G)) j∈lcs G i:=(by intro j;unfold tP;split_ifs;(· exact (x _).2);· exact one_mem _);have wS:ZF (λv=> (x v:G))⊆tP (λv=> (x v:G)) '' ZI N:=(by rintro _ ⟨v,rfl⟩;exact ⟨v.val,v.isLt,Ep _ v⟩);have h2:lcs G i≤ZA (tP (λv=> (x v:G)) '' ZI N)⊔dK p G i:=h1.trans (sup_le_sup (ZW wS) (dE p i));have hN:∀ j,(ZA (tP (λv=> (x v:G)) '' ZI j)⊔dK p G i).Normal:=(λj=>j5 p i _ (by rintro _ ⟨k, -,rfl⟩; exact hxN k));have h3:=lQ hp.pos (dK p G i) (tP (λv=> (x v:G))) hN (λj=>rT p i _ (hxN j)) N;have h4:ZB (lcs G i)≤p^N*ZB (dK p G i):=(YK h2).trans h3;have h5:0<ZB (dK p G i):=XJ;rw[← cZ]at h4;have h6:p^R≤p^N:=Rb h4 h5;by_contra hRN;have e3:p^(N+1)≤p^R:=Zk hp.pos (by omega);have e1:p^(N+1)=p^N*p:=Xq p N;have e2:p^N*2≤p^N*p:=Vq _ hp.two_le;have e4:0<p^N:=Y7 hp.pos N;rw[e1]at e3;linarith
end LayerQuot
section Reindex
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
abbrev nC (r :ℕ→ℕ) (c:ℕ):Fin c→ℕ:=λi=>r i.val
lemma NZ {n:ℕ} (r :ℕ→ℕ) {c:ℕ} (hn:n=aD r c) (i:Fin c) (v:Fin (r i.val)):aD r i.val+v.val<n:=by have h1:=h_ r (show i.val+1≤ c from i.isLt);rw[dO]at h1;have h2:=v.isLt;omega
def BK {n:ℕ} (r :ℕ→ℕ) {c:ℕ} (hn:n=aD r c) (k:aR c (nC r c)):Fin n:=⟨aD r k.1.val+k.2.val,NZ r hn k.1 k.2⟩
lemma aE.Iq (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (k:aR c (nC r c)):d.lv (BK r hn k)=k.1.val:=(hS.f4 (BK r hn k) k.1.val).mpr ⟨VZ _ _,Vm k.2.isLt _⟩
lemma aE.Jr (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (t:Fin d.n):d.lv t<c:=by by_contra h;have h1:=h_ r (not_lt.mp h);have h2:=((hS.f4 t (d.lv t)).mp rfl).1;have h3:=t.isLt;omega
lemma aE.abH (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c):Zw (BK r hn):=by rintro ⟨i,v⟩ ⟨i',v'⟩ h;have e1:d.lv (BK r hn ⟨i,v⟩)=i.val:=hS.Iq hn ⟨i,v⟩;have e2:d.lv (BK r hn ⟨i',v'⟩)=i'.val:=hS.Iq hn ⟨i',v'⟩;rw[h]at e1;have h1:i=i':=YQ (e1.symm.trans e2);subst h1;have h3:aD r i.val+v.val=aD r i.val+v'.val:= congrArg SN h;have h2:v=v':=YQ (by omega);subst h2;rfl
lemma aE.aa3 (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c):Zu (BK r hn):=by
 intro t;obtain ⟨h1,h2⟩:=(hS.f4 t (d.lv t)).mp rfl
 refine ⟨⟨⟨d.lv t,hS.Jr hn t⟩,⟨t.val - aD r (d.lv t),
   show t.val - aD r (d.lv t)< r (d.lv t) by omega⟩⟩,?_⟩
 apply YQ;show aD r (d.lv t)+(t.val - aD r (d.lv t))=t.val;omega
noncomputable def aE.aV (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c):aR c (nC r c)≃Fin d.n:=T8 (BK r hn) ⟨hS.abH hn,hS.aa3 hn⟩
lemma aE.kD (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (k:aR c (nC r c)):d.lv (hS.aV hn k)=k.1.val:=hS.Iq hn k
lemma aE.pQ (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (k:aR c (nC r c)):(hS.aV hn k).val=aD r k.1.val+k.2.val:=rfl
lemma aE.Ld (hS:aE p u d X r) (t:Fin d.n):X t∈lcs G (d.lv t):= oY d hS.valid.tor8 X hS.fo.GQ t
lemma aE.adM (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (k:aR c (nC r c)):X (hS.aV hn k)∈lcs G k.1:=by have h:=hS.Ld (hS.aV hn k);rwa[hS.kD hn k]at h
lemma aE.zo (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (e:aR c (nC r c)→ℕ):jM (λk=>X (hS.aV hn k)) e=gQ X (λt=>e ((hS.aV hn).symm t)):=by
  have h1:gQ X (λt=>e ((hS.aV hn).symm t))=
      (ZV λt:Fin d.n=>
        tP (λt=>X t^e ((hS.aV hn).symm t)) t.val).prod:=by
    unfold gQ
    rw[uL]
    simp only[Ep]
  have key:∀ (i:Fin c) (v:Fin (r i.val)),
      tP (λt=>X t^e ((hS.aV hn).symm t)) (aD r i.val+v.val)=
        X (hS.aV hn ⟨i,v⟩)^e ⟨i,v⟩:=by
    intro i v
    have h:=Ep (λt=>X t^e ((hS.aV hn).symm t)) (hS.aV hn ⟨i,v⟩)
    refine h.trans ?_
    show X (hS.aV hn ⟨i,v⟩)^e ((hS.aV hn).symm (hS.aV hn ⟨i,v⟩))=_
    rw[UZ]
  rw[h1,LL hn,Br r _ c];unfold jM c9;simp only[key]
lemma aE.Jk (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (i:Fin c) (j:ℕ):
    ZA (X '' jG d i.val (aD r i.val+j))≤
      Bn (λk=>X (hS.aV hn k)) i j:=by
  rw[ZE]
  rintro _ ⟨t,ht,rfl⟩
  rcases (d9 d).mp ht with h | ⟨h1,h2⟩
  · exact ZO (a9 (show i.val+1≤d.lv t by omega) (hS.Ld t))
  · apply ZL;apply ZD;obtain ⟨⟨i',v'⟩,rfl⟩:=(hS.aV hn).surjective t;have hk:d.lv (hS.aV hn ⟨i',v'⟩)=i'.val:=hS.kD hn _;have hii:i'=i:=YQ (by omega);subst hii;have h3:aD r i'.val+v'.val<aD r i'.val+j:=h2;exact ⟨v',by omega,rfl⟩
lemma aE.abL (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (i:Fin c) (j:ℕ):
    Bn (λk=>X (hS.aV hn k)) i j≤
      ZA (X '' jG d i.val (aD r i.val+j)):=by
  refine sup_le ?_ ?_
  · rw[ZE];rintro _ ⟨v,hv,rfl⟩;apply ZD;refine ⟨hS.aV hn ⟨i,v⟩,?_,rfl⟩;refine (d9 d).mpr (XU ⟨(hS.kD hn ⟨i,v⟩).symm,?_⟩);show aD r i.val+v.val<aD r i.val+j;omega
  · refine (hS.LH (i.val+1) (by omega)).trans (ZW ?_);rintro _ ⟨t,ht,rfl⟩;have je:i.val+1≤d.lv t:=ht;exact ⟨t,(d9 d).mpr (XD (by omega)),rfl⟩
noncomputable def aE.toNF (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c):
    oT p (λk=>d.a (hS.aV hn k)) (λk=>X (hS.aV hn k)) where
  coord x h:=⟨XT (hS.lN x) (hS.aV hn h),(Yo (hS.lN x)).1 _⟩
  uniq e:=by funext h;apply YQ;obtain ⟨hb,hx⟩:=Yo (hS.lN (jM (λk=>X (hS.aV hn k)) λh=> (e h).val));have Jn:∀ t,(e ((hS.aV hn).symm t)).val<p^d.a t:=(by intro t;have h0:=(e ((hS.aV hn).symm t)).isLt;simpa only[Ry] using h0);have h2:=hS.tZ _ (λt=> (e ((hS.aV hn).symm t)).val) hb Jn (hx.symm.trans (hS.zo hn _));show XT (hS.lN (jM (λk=>X (hS.aV hn k)) λh=> (e h).val)) (hS.aV hn h)=(e h).val;rw[h2];show (e ((hS.aV hn).symm (hS.aV hn h))).val=(e h).val;rw[UZ]
  sub:=by intro i j x hx;obtain ⟨e0,Nm,hbd,k4⟩:=hS.abJ i.val (aD r i.val+j) x (hS.abL hn i j hx);refine ⟨λh=> ⟨e0 (hS.aV hn h),hbd (hS.aV hn h)⟩,?_,?_⟩;(· rintro ⟨i',v'⟩ hh;show e0 (hS.aV hn ⟨i',v'⟩)=0;by_contra d6;have hm:=(d9 d).mp (Nm _ d6);have hk:d.lv (hS.aV hn ⟨i',v'⟩)=i'.val:=hS.kD hn _;have hv:(hS.aV hn ⟨i',v'⟩).val=aD r i'.val+v'.val:=rfl;rcases hh with (h1 | ⟨h1,h2⟩);(· have nZ:i'.val< i.val:=h1;omega);· have nZ:i'=i:=h1;subst nZ;have jN:j≤v'.val:=h2;omega);· rw[hS.zo hn,k4];refine congrArg (gQ X) (funext λt=>?_);show e0 (hS.aV hn ((hS.aV hn).symm t))=e0 t;rw[Ry]
noncomputable def aE.toaY [Finite G] (hp:p.Prime) (hS:aE p u d X r)
    {c:ℕ} (hn:d.n=aD r c):
    aY p (λk=>d.a (hS.aV hn k)) (λk=>X (hS.aV hn k)) where
  mem:=hS.adM hn
  gen:=by intro i;refine Bk i.val (λv=>X (hS.aV hn ⟨i,v⟩)) (λv=>hS.adM hn ⟨i,v⟩) ?_;refine (hS.y4 i.val).trans (sup_le_sup_right (ZW ?_) _);rintro _ ⟨t,ht,rfl⟩;obtain ⟨⟨i',v'⟩,rfl⟩:=(hS.aV hn).surjective t;have hk:d.lv (hS.aV hn ⟨i',v'⟩)=i'.val:=hS.kD hn _;have je:d.lv (hS.aV hn ⟨i',v'⟩)=i.val:=ht;have hii:i'=i:=YQ (by omega);subst hii;exact ⟨v',rfl⟩
  minimum:=λi N y hy=>M7 hp i.val (r i.val) (hS.lG i.val) N y hy
  pos:=λk=>hS.a_pos _
  rel:=by intro i j;show X (hS.aV hn ⟨i,j⟩)^p^d.a (hS.aV hn ⟨i,j⟩)∈_;rw[hS.fo.pow (hS.aV hn ⟨i,j⟩)];refine hS.Jk hn i j.val (wN X _ _ λt ht=>?_);have hpr :=hS.valid.JJ _ t ht;have hk:d.lv (hS.aV hn ⟨i,j⟩)=i.val:=hS.kD hn _;have hv:(hS.aV hn ⟨i,j⟩).val=aD r i.val+j.val:=rfl;unfold aO.prec at hpr;refine (d9 d).mpr ?_;omega
  nf:=hS.toNF hn
end Reindex
section NatLemmas
lemma aaj (r :ℕ→ℕ):∀ c,(∀ w<c,1≤ r w)→ c≤aD r c
  | 0,_=>Z5 _
  | c+1,h=>by have h1:=aaj r c (λw hw=>h w (by omega));have h2:=h c (by omega);rw[dO];omega
lemma lB {r r':ℕ→ℕ} {c:ℕ} (h:∀ w<c,r w=r' w):
    ∀ w≤ c,aD r w=aD r' w
  | 0,_=>rfl
  | w+1,hw=>by rw[dO,dO,lB h w (by omega),h w (by omega)]
lemma n8 (r :ℕ→ℕ):∀ c,∑ i:Fin c,r i.val=aD r c
  | 0=>by rw[OZ];rfl
  | c+1=>by rw[Ph];simp only[Om,Fin.val_last];rw[n8 r c,dO]
lemma zA (r :ℕ→ℕ) (k:ℕ):∀ c,k≤ c→
    ∑ i:Fin c,(if k≤ i.val then r i.val else 0)=aD r c - aD r k
  | 0,hk=>by rw[OZ];have C5:k=0:=(by omega);subst C5;rfl
  | c+1,hk=>by rcases Xc k (c+1) with (f8 | FU);(· rw[Ph];simp only[Om,Fin.val_last];rw[zA r k c (by omega),if_pos (show k≤ c by omega),dO];have:=h_ r (show k≤ c by omega);omega);· rw[Ph];subst kV;have hz:∀ i:Fin (c+1),(if c+1≤ i.val then r i.val else 0)=0:=(λi=>if_neg (by have:=i.isLt; omega));rw[Finset.sum_eq_zero (λi _=>hz i),Nat.sub_self]
lemma jZ (f:ℕ→ℕ) (R:ℕ) (hf:∀ i j,i≤j→j<R→ f i≤f j) (k j:ℕ) (hj:j<R):f j<k↔j< ((ZT R).filter (λi=>f i<k)).card:=by constructor;(· intro h;have gT:ZT (j+1)⊆(ZT R).filter (λi=>f i<k):=(by intro i hi;rw[Zz]at hi;rw[ZJ,Zz];exact ⟨by omega,Vr (hf i j (by omega) hj) h⟩);have h1:=Vf gT;rw[Xp]at h1;omega);· intro h;by_contra hk;have kV:k≤f j:=not_lt.mp hk;have gT:(ZT R).filter (λi=>f i<k)⊆ZT j:=(by intro i hi;rw[ZJ,Zz]at hi;rw[Zz];by_contra hij;have h2:=hf j i (by omega) hi.1;omega);have h1:=Vf gT;rw[Xp]at h1;omega
lemma qJ (f:ℕ→ℕ) (R k:ℕ):
    ((ZT R).filter (λi=>f i<k)).card=
      ∑ b∈ZT k,((ZT R).filter (λi=>f i=b)).card:=by
  have o4:∀ i∈(ZT R).filter (λi=>f i<k),f i∈ZT k:=by intro i hi;rw[ZJ]at hi;exact Zz.mpr hi.2
  rw[W9 o4]
  refine Z6 rfl λb hb=>?_
  rw[Finset.filter_filter]
  congr 1
  apply PX
  intro i _
  rw[Zz]at hb
  constructor
  · rw[hS.zo hn,k4];exact h
  · intro h;exact ⟨by omega,h⟩
lemma xP (f g:ℕ→ℕ) (R:ℕ) (hf:∀ i j,i≤j→j<R→ f i≤f j) (hg:∀ i j,i≤j→j<R→ g i≤g j) (oI:∀ k,((ZT R).filter (λi=>f i=k)).card=((ZT R).filter (λi=>g i=k)).card) (j:ℕ) (hj:j<R):f j=g j:=by have hA:∀ k,((ZT R).filter (λi=>f i<k)).card=((ZT R).filter (λi=>g i<k)).card:=(by intro k;rw[qJ,qJ];exact Z6 rfl λb _=>oI b);have h1:=(jZ f R hf (f j+1) j hj).mp (Xh _);rw[hA]at h1;have nZ:=(jZ g R hg (f j+1) j hj).mpr h1;have h2:=(jZ g R hg (g j+1) j hj).mp (Xh _);rw[← hA]at h2;have jN:=(jZ f R hf (g j+1) j hj).mpr h2;omega
end NatLemmas
section DataBridge
instance Ql (d:aO) (t k:Fin d.n):Decidable (d.s4 t k):=by unfold aO.s4;infer_instance
def aO.normalize (d:aO):aO where
  n:=d.n
  s:=d.s
  lv:=d.lv
  df:=λt=>if 1≤d.lv t then d.df t else (t,t)
  a:=d.a
  b:=d.b
  c:=λt k v=>if d.s4 t k then d.c t k v else 0
lemma aO.IT {d:aO} (hd:d.Valid) (t k v:Fin d.n) (h:(if d.s4 t k then d.c t k v else 0)≠0):d.lv t<d.lv v:=by split_ifs at h with hr;(· exact hd.Aw t k v h);· exact absurd rfl h
lemma aO.JT {d:aO} (hd:d.Valid):d.normalize.Valid where
  mono:=hd.mono
  zC:=hd.zC
  core:=hd.core
  y8:=λt ht=>by have e:d.normalize.df t=d.df t:=if_pos ht;rw[e];exact hd.y8 t ht
  k_:=λt ht=>by have e:d.normalize.df t=d.df t:=if_pos ht;rw[e];exact hd.k_ t ht
  pI:=λt ht=>by have je:d.lv t=1:=ht;have e:d.normalize.df t=d.df t:=if_pos (show 1≤d.lv t by omega);rw[e];exact hd.pI t ht
  JJ:=hd.JJ
  Aw:=λt k v h=>aO.IT hd t k v h
lemma aO.uh {G:Type u} [Group G] {p:ℕ} {d:aO}
    {X:Fin d.n→G} (h:iQ p d X):iQ p d.normalize X where
  card:=h.card
  gen:=h.gen
  GQ:=λt ht=>by have e:d.normalize.df t=d.df t:=if_pos ht;rw[e];exact h.GQ t ht
  pow:=h.pow
  EZ:=λt k ht hk NU=>by have hrec:d.s4 t k:=XD ⟨ht,hk,NU⟩;have e2:d.normalize.c t k=d.c t k:= funext (λv=>if_pos hrec);rw[e2];exact h.EZ t k ht hk NU
  Kw:=λt k ht hk=>by have je:d.lv t=1:=ht;have e:d.normalize.df t=d.df t:=if_pos (show 1≤d.lv t by omega);rw[e]at hk;have hrec:d.s4 t k:=XU (XD ⟨ht,hk⟩);have e2:d.normalize.c t k=d.c t k:= funext (λv=>if_pos hrec);rw[e2];exact h.Kw t k ht hk
  Ku:=λt k ht hk=>by have hrec:d.s4 t k:=XU (XU ⟨ht,hk⟩);have e2:d.normalize.c t k=d.c t k:= funext (λv=>if_pos hrec);rw[e2];exact h.Ku t k ht hk
lemma aO.normalize_eq {d1 d2:aO} (hn:d1.n=d2.n) (hs:d1.s=d2.s) (kq:∀ i (h1:i<d1.n) (h2:i<d2.n),d1.lv ⟨i,h1⟩=d2.lv ⟨i,h2⟩) (lV:∀ i (h1:i<d1.n) (h2:i<d2.n),1≤d1.lv ⟨i,h1⟩→(d1.df ⟨i,h1⟩).1.val=(d2.df ⟨i,h2⟩).1.val∧(d1.df ⟨i,h1⟩).2.val=(d2.df ⟨i,h2⟩).2.val) (ha:∀ i (h1:i<d1.n) (h2:i<d2.n),d1.a ⟨i,h1⟩=d2.a ⟨i,h2⟩) (hb:∀ i j (h1:i<d1.n) (nZ:j<d1.n) (h2:i<d2.n) (jN:j<d2.n),d1.b ⟨i,h1⟩ ⟨j,nZ⟩=d2.b ⟨i,h2⟩ ⟨j,jN⟩) (hc:∀ i j k (h1:i<d1.n) (nZ:j<d1.n) (acs:k<d1.n) (h2:i<d2.n) (jN:j<d2.n) (ab0:k<d2.n),(if d1.s4 ⟨i,h1⟩ ⟨j,nZ⟩ then d1.c ⟨i,h1⟩ ⟨j,nZ⟩ ⟨k,acs⟩ else 0)=(if d2.s4 ⟨i,h2⟩ ⟨j,jN⟩ then d2.c ⟨i,h2⟩ ⟨j,jN⟩ ⟨k,ab0⟩ else 0)):d1.normalize=d2.normalize:=by
  obtain ⟨n1,s1,lv1,df1,a1,b1,c1⟩:=d1;obtain ⟨n2,s2,lv2,df2,a2,b2,c2⟩:=d2;have hn':n1=n2:=hn;subst hn';have hs':s1=s2:=hs;subst hs';have elv:lv1=lv2:= funext (λt=>kq t.val t.isLt t.isLt);subst elv;have ea:a1=a2:= funext (λt=>ha t.val t.isLt t.isLt);subst ea;have eb:b1=b2:= funext (λt=>funext λk=>hb t.val k.val t.isLt k.isLt t.isLt k.isLt);subst eb;have edf:(λt=>if 1≤lv1 t then df1 t else (t,t))=(λt=>if 1≤lv1 t then df2 t else (t,t)):=by funext t;by_cases h:1≤lv1 t;(· rw[if_pos h,if_pos h];have h':=lV t.val t.isLt t.isLt h;exact Vw (YQ h'.1) (YQ h'.2));· rw[if_neg h,if_neg h]
  have ec:(λt k v=>if aO.s4 ⟨n1,s1,lv1,df1,a1,b1,c1⟩ t k then c1 t k v
      else 0)=(λt k v=>if aO.s4 ⟨n1,s1,lv1,df2,a1,b1,c2⟩ t k then c2 t k v
      else 0):=by
    funext t k v
    exact hc t.val k.val v.val t.isLt k.isLt v.isLt t.isLt k.isLt v.isLt
  show aO.mk n1 s1 lv1 (λt=>if 1≤lv1 t then df1 t else (t,t)) a1 b1 (λt k v=>if aO.s4 ⟨n1,s1,lv1,df1,a1,b1,c1⟩ t k then c1 t k v else 0)=aO.mk n1 s1 lv1 (λt=>if 1≤lv1 t then df2 t else (t,t)) a1 b1 (λt k v=>if aO.s4 ⟨n1,s1,lv1,df2,a1,b1,c2⟩ t k then c2 t k v else 0);rw[edf,ec]
lemma aab {G H:Type u} [Group G] [Group H] [Finite G] [Finite H] {p:ℕ} (hp:p.Prime) (D1 D2:aO) (e:D1=D2) (hv:D1.Valid) (Y1:Fin D1.n→G) (Y2:Fin D2.n→H) (k1:iQ p D1 Y1) (k2:iQ p D2 Y2):Nonempty (G≃*H):=by subst e;exact MO hp D1 hv Y1 Y2 k1 k2
def cQ (d:aO) (r :ℕ→ℕ) (j:ℕ):ℕ:=
  if h:aD r 1+j<d.n then (d.df ⟨aD r 1+j,h⟩).2.val else 0
def vF (d:aO) (r :ℕ→ℕ) (j:ℕ):ℕ:=
  if h:aD r 1+j<d.n then (d.df ⟨aD r 1+j,h⟩).1.val else 0
def tD (d:aO) (r :ℕ→ℕ) (j:ℕ):ℕ×ℕ:=
  if h:aD r 2+j<d.n then ((d.df ⟨aD r 2+j,h⟩).1.val,(d.df ⟨aD r 2+j,h⟩).2.val)
  else (0,0)
def l6 (d:aO) (j:ℕ):ℕ:=if h:j<d.n then d.a ⟨j,h⟩ else 0
def u6 (d:aO) (i j:ℕ):ℕ:=
  if h:i<d.n∧j<d.n then d.b ⟨i,h.1⟩ ⟨j,h.2⟩ else 0
def jr (d:aO) (i j k:ℕ):ℕ:=
  if h:i<d.n∧j<d.n∧k<d.n then
    (if d.s4 ⟨i,h.1⟩ ⟨j,h.2.1⟩ then d.c ⟨i,h.1⟩ ⟨j,h.2.1⟩ ⟨k,h.2.2⟩ else 0)
  else 0
def oP (d:aO) (r :ℕ→ℕ) (k:ℕ):ℕ:=((ZT (r 1)).filter (λj=>cQ d r j=k+1)).card
lemma k8 (d:aO) (r :ℕ→ℕ) (t:Fin d.n) (j:ℕ) (hj:aD r 1+j=t.val):cQ d r j=(d.df t).2.val:=by have h:aD r 1+j<d.n:=(by have:=t.isLt; omega);unfold cQ;rw[dif_pos h];have e:(⟨aD r 1+j,h⟩:Fin d.n)=t:=YQ hj;rw[e]
lemma tK (d:aO) (r :ℕ→ℕ) (t:Fin d.n) (j:ℕ) (hj:aD r 1+j=t.val):vF d r j=(d.df t).1.val:=by have h:aD r 1+j<d.n:=(by have:=t.isLt; omega);unfold vF;rw[dif_pos h];have e:(⟨aD r 1+j,h⟩:Fin d.n)=t:=YQ hj;rw[e]
lemma aah (d:aO) (r :ℕ→ℕ) (t:Fin d.n) (j:ℕ) (hj:aD r 2+j=t.val):tD d r j=((d.df t).1.val,(d.df t).2.val):=by have h:aD r 2+j<d.n:=(by have:=t.isLt; omega);unfold tD;rw[dif_pos h];have e:(⟨aD r 2+j,h⟩:Fin d.n)=t:=YQ hj;rw[e]
lemma z5 {d:aO} {m:ℕ} (hsum:∑ t,d.a t=m) (t:Fin d.n):d.a t≤ m:=by rw[← hsum];exact Finset.single_le_sum (f:=d.a) (λt _=>Z5 _) (Ze t)
lemma adn {d:aO} {m:ℕ} (hsum:∑ t,d.a t=m) (j:ℕ):l6 d j≤ m:=by unfold l6;split_ifs with h;(· exact z5 hsum _);· exact Z5 _
lemma adX {d:aO} {p m:ℕ} (hp:0<p) (hb:d.Bounded p) (hsum:∑ t,d.a t=m) (i j:ℕ):u6 d i j<p^m:=by unfold u6;split_ifs with h;(· exact lt_of_lt_of_le (hb.1 _ _) (Zk hp (z5 hsum _)));· exact Y7 hp m
lemma ac8 {d:aO} {p m:ℕ} (hp:0<p) (hb:d.Bounded p) (hsum:∑ t,d.a t=m) (i j k:ℕ):jr d i j k<p^m:=by unfold jr;split_ifs;(· exact lt_of_lt_of_le (hb.2 _ _ _) (Zk hp (z5 hsum _)));(· exact Y7 hp m);· exact Y7 hp m
lemma aan (d:aO) (r :ℕ→ℕ) {m:ℕ} (bY:d.n≤ m) (hm:0< m) (j:ℕ):(tD d r j).1< m∧(tD d r j).2< m:=by unfold tD;split_ifs with h;(· exact ⟨lt_of_lt_of_le (d.df ⟨aD r 2+j,h⟩).1.isLt bY,lt_of_lt_of_le (d.df ⟨aD r 2+j,h⟩).2.isLt bY⟩);· exact ⟨lt_of_lt_of_le (d.df ⟨aD r 2+j,h⟩).1.isLt bY,lt_of_lt_of_le (d.df ⟨aD r 2+j,h⟩).2.isLt bY⟩
abbrev bU (p m:ℕ):Type:=Σ D:bC m,(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))×(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))
def rdC {p m:ℕ} (D:bU p m):ℕ:=D.1.1.val
def rdS {p m:ℕ} (D:bU p m):ℕ:=D.1.2.1.val
def rdR {p m:ℕ} (D:bU p m) (i:ℕ):ℕ:=
  if h:i<D.1.1.val then (D.1.2.2.1.1 ⟨i,h⟩).val else 0
def aaX {p m:ℕ} (D:bU p m) (k:ℕ):ℕ:=
  if h:k<D.1.2.1.val - 1 then (D.1.2.2.2.1.1 ⟨k,h⟩).val else 0
def rdF {p m:ℕ} (D:bU p m) (j:ℕ):ℕ:=
  if h:j<D.1.2.2.1.r2 then (D.1.2.2.2.2.1.1 ⟨j,h⟩).val else 0
def rdP {p m:ℕ} (D:bU p m) (j:ℕ):ℕ×ℕ:=
  if h:j<D.1.2.2.1.r3 then
    ((D.1.2.2.2.2.1.2 ⟨j,h⟩).1.val,(D.1.2.2.2.2.1.2 ⟨j,h⟩).2.val)
  else (0,0)
def rdA {p m:ℕ} (D:bU p m) (j:ℕ):ℕ:=
  if h:j<D.1.2.2.1.tot then (D.1.2.2.2.2.2.1 ⟨j,h⟩).val else 0
def rdB {p m:ℕ} (D:bU p m) (i j:ℕ):ℕ:=
  if h:i<D.1.2.2.1.tot∧j<D.1.2.2.1.tot then (D.2.1 ⟨i,h.1⟩ ⟨j,h.2⟩).val else 0
def abm {p m:ℕ} (D:bU p m) (i j k:ℕ):ℕ:=
  if h:i<D.1.2.2.1.tot∧j<D.1.2.2.1.tot∧k<D.1.2.2.1.tot then
    (D.2.2 ⟨i,h.1⟩ ⟨j,h.2.1⟩ ⟨k,h.2.2⟩).val
  else 0
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
lemma aE.aa_ (hS:aE p u d X r):∃ c,aD r c=d.n:=by obtain ⟨c,hc⟩:=hS.adS;exact ⟨c,hc.symm⟩
noncomputable def aE.nL (hS:aE p u d X r):ℕ:=Nat.find hS.aa_
lemma aE.iE (hS:aE p u d X r):aD r hS.nL=d.n:=Nat.find_spec hS.aa_
lemma aE.adK (hS:aE p u d X r) {w:ℕ} (hw:w<hS.nL):aD r w≠d.n:=Nat.find_min hS.aa_ hw
lemma aE.Qv [Finite G] (hp:p.Prime) (hS:aE p u d X r):∀ w<hS.nL,0< r w:=by
 intro w hw;by_contra h0;have kG:r w=0:=(by omega);have f8:aD r w<d.n:=(by have h1:=h_ r hw.le;have h2:=hS.adK hw;rw[hS.iE]at h1;omega);have h4:(⟨aD r w,f8⟩:Fin d.n).val=aD r w:=rfl;have hw0:w<d.lv ⟨aD r w,f8⟩:=(by obtain ⟨h1,h2⟩:=(hS.f4 ⟨aD r w,f8⟩ (d.lv ⟨aD r w,f8⟩)).mp rfl;by_contra cT;have aeX:d.lv ⟨aD r w,f8⟩≤w:=not_lt.mp cT;rcases lt_or_eq_of_le aeX with (hl | he);(· have h3:=h_ r (show d.lv ⟨aD r w,f8⟩+1≤w by omega);rw[dO]at h3;omega);· rw[he,kG]at h2;omega);have gT:lcs G w≤lcs G (w+1):=by refine (hS.y4 w).trans (sup_le ?_ YI);rw[ZE];rintro _ ⟨t,ht,rfl⟩;exfalso;have:=(hS.f4 t w).mp ht;omega
 have aem:∀ k,lcs G (w+k)=lcs G w:=by
  intro k;induction k with
  | zero=>rfl
  | succ k ih=>
    rw[show w+(k+1)=(w+k)+1 from rfl,lcs_succ,ih, ← lcs_succ]
    exact le_antisymm (a9 (Xd w)) gT
 have:Fact p.Prime:=⟨hp⟩;have qM:IsPGroup p G:=Z8 hS.fo.card;have:XR G:=qM.isNilpotent;obtain ⟨N,hN⟩:∃ N,lcs G N=⊥:=Yk.mp inferInstance;have tq:lcs G w=⊥:=(by rw[← aem N];exact le_bot_iff.mp ((a9 (Nat.le_add_left N w)).trans (VG hN)));have hX:X ⟨aD r w,f8⟩=1:=(by have h:=a9 hw0.le (hS.Ld ⟨aD r w,f8⟩);rw[tq]at h;exact WV.mp h);apply hS.Gp ⟨aD r w,f8⟩;rw[hX];exact one_mem _
lemma aE.adw (hS:aE p u d X r) (w:ℕ) (hw:w<hS.nL):r w≤d.n:=by have h1:=h_ r (show w+1≤hS.nL from hw);rw[dO,hS.iE]at h1;omega
lemma aE.adc [Finite G] (hp:p.Prime) (hS:aE p u d X r):hS.nL≤d.n:=by have h:=aaj r hS.nL (λw hw=>hS.Qv hp w hw);rw[hS.iE]at h;exact h
lemma aE.t7 (hS:aE p u d X r) (bR:2≤d.s):1<hS.nL:=by obtain ⟨t,ht, -⟩:=hS.IZ 1 YI (by omega);have:=hS.Jr hS.iE.symm t;omega
lemma aE.Gd (hS:aE p u d X r) (bR:2≤d.s):aD r 2≤d.n:=by have h:=h_ r (show 2≤hS.nL from hS.t7 bR);rw[hS.iE]at h;exact h
lemma aE.qH (hS:aE p u d X r) (bR:2≤d.s) (j:ℕ) (hj:j< r 1):∃ h:aD r 1+j<d.n,d.lv ⟨aD r 1+j,h⟩=1:=by have h2:=hS.Gd bR;have e:aD r 2=aD r 1+r 1:=dO r 1;exact ⟨by omega,(hS.f4 _ 1).mpr ⟨VZ _ _,Vm hj _⟩⟩
lemma aE.jO (hS:aE p u d X r) (bR:2≤d.s) (j:ℕ) (hj:j< r 1):1≤ cQ d r j∧cQ d r j<d.s:=by obtain ⟨h,hl⟩:=hS.qH bR j hj;rw[k8 d r ⟨aD r 1+j,h⟩ j rfl];have h1:(d.df ⟨aD r 1+j,h⟩).1.val< (d.df ⟨aD r 1+j,h⟩).2.val:=hS.valid.pI _ hl;exact ⟨by omega,hS.valid.k_ _ (by omega)⟩
lemma aE.E0 (hS:aE p u d X r) (bR:2≤d.s) (j:ℕ) (hj:j< r 1):vF d r j<d.s - 1:=by obtain ⟨h,hl⟩:=hS.qH bR j hj;rw[tK d r ⟨aD r 1+j,h⟩ j rfl];have h1:(d.df ⟨aD r 1+j,h⟩).1.val< (d.df ⟨aD r 1+j,h⟩).2.val:=hS.valid.pI _ hl;have h2:=hS.valid.k_ ⟨aD r 1+j,h⟩ (by omega);omega
lemma aE.yT (hS:aE p u d X r) (bR:2≤d.s) (i j:ℕ) (hij:i≤j) (hj:j< r 1):cQ d r i≤ cQ d r j:=by obtain ⟨h1,JM⟩:=hS.qH bR i (by omega);obtain ⟨h2,hl2⟩:=hS.qH bR j hj;rw[k8 d r ⟨aD r 1+i,h1⟩ i rfl,k8 d r ⟨aD r 1+j,h2⟩ j rfl];exact hS.Ka _ _ JM hl2 (show aD r 1+i≤aD r 1+j by omega)
lemma aE.abS (hS:aE p u d X r) (k:ℕ) (hk:k<d.s - 1):0<oP d r k:=by obtain ⟨t,ht,Gb⟩:=hS.IZ (k+1) (by omega) (by omega);obtain ⟨a1,a2⟩:=(hS.f4 t 1).mp ht;apply SY.mpr;refine ⟨t.val - aD r 1,ZJ.mpr ⟨Zz.mpr (by omega),?_⟩⟩;rw[k8 d r t (t.val - aD r 1) (by omega)];exact Gb
lemma ach (d:aO) (r :ℕ→ℕ) (k:ℕ):oP d r k≤ r 1:=(Rz _ _).trans (Xp _).le
lemma aE.abQ (hS:aE p u d X r) (bR:2≤d.s):∑ k∈ZT (d.s - 1),oP d r k=r 1:=by have o4:∀ j∈ZT (r 1),cQ d r j - 1∈ZT (d.s - 1):=(by intro j hj;rw[Zz]at hj⊢;have:=hS.jO bR j hj;omega);have h:=W9 o4;rw[Xp]at h;rw[h];refine Z6 rfl (λk _=>?_);unfold oP;congr 1;apply PX;intro j hj;have:=hS.jO bR j (Zz.mp hj);constructor;(· intro e;omega);· intro e;omega
noncomputable def aE.gz [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (bY:d.n≤ m):f5 m hS.nL:=
  ⟨fun i=> ⟨r i.val,by have:=hS.adw i.val i.isLt; omega⟩,
    fun i=>hS.Qv hp i.val i.isLt,by
      show ∑ i:Fin hS.nL,r i.val≤ m;rw[n8,hS.iE]
      exact bY⟩
lemma aE.nP [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ} (bY:d.n≤ m):(hS.gz hp bY).tot=d.n:=by unfold f5.tot;show ∑ i:Fin hS.nL,r i.val=d.n;rw[n8,hS.iE]
lemma aE.oO [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ} (bY:d.n≤ m) (bR:2≤d.s):(hS.gz hp bY).r2=r 1:=by unfold f5.r2;show ∑ i∈Zb.filter (λi:Fin hS.nL=>i.val=1),r i.val=r 1;have cO:(⟨1,hS.t7 bR⟩:Fin hS.nL)∈Zb.filter (λi:Fin hS.nL=>i.val=1):=ZJ.mpr ⟨Ze _,rfl⟩;exact Finset.sum_eq_single_of_mem _ cO (λb hb d6=>absurd (YQ (ZJ.mp hb).2) d6)
lemma aE.aat [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ} (bY:d.n≤ m) (bR:2≤d.s):(hS.gz hp bY).r3=d.n - aD r 2:=by unfold f5.r3;show ∑ i∈Zb.filter (λi:Fin hS.nL=>2≤ i.val),r i.val=d.n - aD r 2;rw[Xo,zA r 2 hS.nL (hS.t7 bR),hS.iE]
noncomputable def aE.ac6 [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (bY:d.n≤ m) (bR:2≤d.s):og (d.s - 1) (hS.gz hp bY).r2:=
  ⟨fun k=> ⟨oP d r k.val,by
      rw[hS.oO hp bY bR]
      exact VL (ach d r k.val)⟩,
    fun k=>hS.abS k.val k.isLt,by
      show ∑ k:Fin (d.s - 1),oP d r k.val=_;rw[hS.oO hp bY bR,XL (λk=>oP d r k) (d.s - 1)]
      exact hS.abQ bR⟩
noncomputable def aE.aeu [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ} (bY:d.n≤ m) (bR:2≤d.s):Fin (hS.gz hp bY).r2→Fin (d.s - 1):=λj=> ⟨vF d r j.val,hS.E0 bR j.val (lt_of_lt_of_eq j.isLt (hS.oO hp bY bR))⟩
noncomputable def aE.afc [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (bY:d.n≤ m) (bR:2≤d.s):Fin (hS.gz hp bY).r3→Fin m×Fin m:=
  fun j=> (⟨(tD d r j.val).1,(aan d r bY (by have:=hS.valid.zC; omega) j.val).1⟩,
    ⟨(tD d r j.val).2,(aan d r bY (by have:=hS.valid.zC; omega) j.val).2⟩)
noncomputable def aE.afx [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ} (bY:d.n≤ m) (hsum:∑ t,d.a t=m):og (hS.gz hp bY).tot m:=⟨λj=> ⟨l6 d j.val,VL (adn hsum j.val)⟩,λj=>by
      have hj:j.val<d.n:=lt_of_lt_of_eq j.isLt (hS.nP hp bY);show 0<l6 d j.val;unfold l6;rw[dif_pos hj];exact hS.a_pos _,by
      show ∑ j:Fin (hS.gz hp bY).tot,l6 d j.val=m;rw[XL (λj=>l6 d j),hS.nP hp bY, ← XL (λj=>l6 d j)];have e:∀ t:Fin d.n,l6 d t.val=d.a t:=λt=>(by unfold l6;exact dif_pos t.isLt);simp only[e]
      exact hsum⟩
noncomputable def aE.lA [Finite G] (hp:p.Prime) (hS:aE p u d X r) (m:ℕ) (bY:d.n≤ m)
    (bR:2≤d.s) (hsum:∑ t,d.a t=m):bU p m:=
  ⟨⟨⟨hS.nL,by have:=hS.adc hp; omega⟩,⟨d.s,by have:=hS.valid.zC; omega⟩,
      hS.gz hp bY,hS.ac6 hp bY bR,(hS.aeu hp bY bR,hS.afc hp bY bR),
      hS.afx hp bY hsum⟩,
    (λi j=> ⟨u6 d i.val j.val,adX hp.pos hS.bounded hsum _ _⟩,λi j k=> ⟨jr d i.val j.val k.val,ac8 hp.pos hS.bounded hsum _ _ _⟩)⟩
section Readback
variable [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ} (bY:d.n≤ m) (bR:2≤d.s) (hsum:∑ t,d.a t=m)
lemma aE.KX:rdC (hS.lA hp m bY bR hsum)=hS.nL:=rfl
lemma aE.Lc:rdS (hS.lA hp m bY bR hsum)=d.s:=rfl
lemma aE.EH (i:ℕ):rdR (hS.lA hp m bY bR hsum) i=dite (i<hS.nL) (λ_=>r i) (λ_=> 0):=rfl
lemma aE.Dz (k:ℕ):aaX (hS.lA hp m bY bR hsum) k=dite (k<d.s - 1) (λ_=>oP d r k) (λ_=> 0):=rfl
lemma aE.KY (j:ℕ):rdF (hS.lA hp m bY bR hsum) j=dite (j< (hS.gz hp bY).r2) (λ_=>vF d r j) (λ_=> 0):=rfl
lemma aE.aae (j:ℕ):rdP (hS.lA hp m bY bR hsum) j=tD d r j:=by have e:rdP (hS.lA hp m bY bR hsum) j=dite (j< (hS.gz hp bY).r3) (λ_=> ((tD d r j).1,(tD d r j).2)) (λ_=> (0,0)):=rfl;rw[e,hS.aat hp bY bR];have h2:=hS.Gd bR;split_ifs with h;(· rfl);· have h':¬ (aD r 2+j<d.n):=(by omega);unfold tD;rw[dif_neg h']
lemma aE.EW (j:ℕ):rdA (hS.lA hp m bY bR hsum) j=l6 d j:=by have e:rdA (hS.lA hp m bY bR hsum) j=dite (j< (hS.gz hp bY).tot) (λ_=>l6 d j) (λ_=> 0):=rfl;rw[e,hS.nP hp bY];split_ifs with h;(· rfl);· have h':¬ (aD r 2+j<d.n):=(by omega);rw[dif_neg h]
lemma aE.EY (i j:ℕ):rdB (hS.lA hp m bY bR hsum) i j=u6 d i j:=by have e:rdB (hS.lA hp m bY bR hsum) i j=dite (i< (hS.gz hp bY).tot∧j< (hS.gz hp bY).tot) (λ_=>u6 d i j) (λ_=> 0):=rfl;rw[e,hS.nP hp bY];split_ifs with h;(· rfl);· unfold u6;rw[dif_neg h]
lemma aE.Ij (i j k:ℕ):abm (hS.lA hp m bY bR hsum) i j k=jr d i j k:=by have e:abm (hS.lA hp m bY bR hsum) i j k=dite (i< (hS.gz hp bY).tot∧j< (hS.gz hp bY).tot∧k< (hS.gz hp bY).tot) (λ_=>jr d i j k) (λ_=> 0):=rfl;rw[e,hS.nP hp bY];split_ifs with h;(· rfl);· unfold jr;rw[dif_neg h]
end Readback
lemma aE.Dl {G₁ G₂:Type u} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂] {p m:ℕ} (hp:p.Prime) {u₁:ℕ→G₁} {d₁:aO} {X₁:Fin d₁.n→G₁} {r₁:ℕ→ℕ} {u₂:ℕ→G₂} {d₂:aO} {X₂:Fin d₂.n→G₂} {r₂:ℕ→ℕ} (jR:aE p u₁ d₁ X₁ r₁) (lW:aE p u₂ d₂ X₂ r₂) (oE:d₁.n≤ m) (o8:2≤d₁.s) (mL:∑ t,d₁.a t=m) (oN:d₂.n≤ m) (pL:2≤d₂.s) (mK:∑ t,d₂.a t=m) (heq:jR.lA hp m oE o8 mL=lW.lA hp m oN pL mK):d₁.normalize=d₂.normalize:=by
 have hc:jR.nL=lW.nL:=(by have h:= congrArg rdC heq;rwa[jR.KX hp oE o8 mL,lW.KX hp oN pL mK]at h);have hs:d₁.s=d₂.s:=(by have h:= congrArg rdS heq;rwa[jR.Lc hp oE o8 mL,lW.Lc hp oN pL mK]at h);have hr :∀ i<jR.nL,r₁ i=r₂ i:=(by intro i hi;have hi2:i<lW.nL:=(by rw[← hc]; exact hi);have h:= congrFun (congrArg rdR heq) i;rw[jR.EH hp oE o8 mL,lW.EH hp oN pL mK,dif_pos hi,dif_pos hi2]at h;exact h);have yQ:∀ w≤jR.nL,aD r₁ w=aD r₂ w:=lB hr;have hn:d₁.n=d₂.n:=(by rw[← jR.iE, ← lW.iE, ← hc];exact yQ _ YI);have h1c:1<jR.nL:=jR.t7 o8;have gC:r₁ 1=r₂ 1:=hr 1 h1c;have hf1:aD r₁ 1=aD r₂ 1:=yQ 1 h1c.le;have hf2:aD r₁ 2=aD r₂ 2:=yQ 2 h1c;have kq:∀ i (h1:i<d₁.n) (h2:i<d₂.n),d₁.lv ⟨i,h1⟩=d₂.lv ⟨i,h2⟩:=(by intro i h1 h2;have hw:=jR.Jr jR.iE.symm ⟨i,h1⟩;obtain ⟨e1,e2⟩:=(jR.f4 ⟨i,h1⟩ (d₁.lv ⟨i,h1⟩)).mp rfl;rw[yQ _ hw.le,hr _ hw]at e2;rw[yQ _ hw.le]at e1;exact ((lW.f4 ⟨i,h2⟩ (d₁.lv ⟨i,h1⟩)).mpr ⟨e1,e2⟩).symm);have hA:l6 d₁=l6 d₂:=(by funext j;have h:= congrFun (congrArg rdA heq) j;rwa[jR.EW hp oE o8 mL,lW.EW hp oN pL mK]at h);have hB:u6 d₁=u6 d₂:=(by funext i j;have h:= congrFun (congrFun (congrArg rdB heq) i) j;rwa[jR.EY hp oE o8 mL,lW.EY hp oN pL mK]at h);have hCm:jr d₁=jr d₂:=(by funext i j k;have h:= congrFun (congrFun (congrFun (congrArg abm heq) i) j) k;rwa[jR.Ij hp oE o8 mL,lW.Ij hp oN pL mK]at h);have hP:tD d₁ r₁=tD d₂ r₂:=(by funext j;have h:= congrFun (congrArg rdP heq) j;rwa[jR.aae hp oE o8 mL,lW.aae hp oN pL mK]at h);have hPa:∀ j< r₁ 1,vF d₁ r₁ j=vF d₂ r₂ j:=(by intro j hj;have u9:j< (jR.gz hp oE).r2:=(by rw[jR.oO hp oE o8]; exact hj);have Bz:j< (lW.gz hp oN).r2:=(by rw[lW.oO hp oN pL, ← gC]; exact hj);have h:= congrFun (congrArg rdF heq) j;rw[jR.KY hp oE o8 mL,lW.KY hp oN pL mK,dif_pos u9,dif_pos Bz]at h;exact h);have oI:∀ k,((ZT (r₁ 1)).filter (λj=>cQ d₁ r₁ j=k)).card=((ZT (r₁ 1)).filter (λj=>cQ d₂ r₂ j=k)).card:=(by intro k;by_cases hk:1≤k∧k<d₁.s;(· have CR:k - 1<d₁.s - 1:=(by omega);have hk2:k - 1<d₂.s - 1:=(by omega);have h:= congrFun (congrArg aaX heq) (k - 1);rw[jR.Dz hp oE o8 mL,lW.Dz hp oN pL mK,dif_pos CR,dif_pos hk2]at h;unfold oP at h;rw[← gC,show k - 1+1=k by omega]at h;exact h);· have e1:(ZT (r₁ 1)).filter (λj=>cQ d₁ r₁ j=k)= ∅ :=WX.mpr λj hj=>(by have:=jR.jO o8 j (Zz.mp hj);omega);have e2:(ZT (r₁ 1)).filter (λj=>cQ d₂ r₂ j=k)= ∅ :=WX.mpr λj hj=>(by have nI:j< r₂ 1:=(by rw[← gC]; exact Zz.mp hj);have:=lW.jO pL j nI;omega);rw[e1,e2]);have adZ:∀ i j,i≤j→j< r₁ 1→ cQ d₂ r₂ i≤ cQ d₂ r₂ j:=(λi j hij hj=>lW.yT pL i j hij (by rw[← gC]; exact hj));have Gb:∀ j< r₁ 1,cQ d₁ r₁ j= cQ d₂ r₂ j:=λj hj=>xP _ _ _ (λi j hij hj=>jR.yT o8 i j hij hj) adZ oI j hj
 have lV:∀ i (h1:i<d₁.n) (h2:i<d₂.n),1≤d₁.lv ⟨i,h1⟩→
     (d₁.df ⟨i,h1⟩).1.val=(d₂.df ⟨i,h2⟩).1.val∧
       (d₁.df ⟨i,h1⟩).2.val=(d₂.df ⟨i,h2⟩).2.val:=by
  intro i h1 h2 hl
  by_cases hw:d₁.lv ⟨i,h1⟩=1
  · obtain ⟨a1,a2⟩:=(jR.f4 ⟨i,h1⟩ 1).mp hw;have a1':aD r₁ 1≤ i:=a1;have a2':i<aD r₁ 1+r₁ 1:=a2;have ej1:aD r₁ 1+(i - aD r₁ 1)=(⟨i,h1⟩:Fin d₁.n).val:=(by show aD r₁ 1+(i - aD r₁ 1)=i;omega);have ej2:aD r₂ 1+(i - aD r₁ 1)=(⟨i,h2⟩:Fin d₂.n).val:=(by show aD r₂ 1+(i - aD r₁ 1)=i;omega);have hj:i - aD r₁ 1< r₁ 1:=(by omega);constructor;(· rw[← tK d₁ r₁ ⟨i,h1⟩ _ ej1, ← tK d₂ r₂ ⟨i,h2⟩ _ ej2];exact hPa _ hj);· rw[← tK d₁ r₁ ⟨i,h1⟩ _ ej1, ← tK d₂ r₂ ⟨i,h2⟩ _ ej2];exact Gb _ hj
  · have FU:2≤d₁.lv ⟨i,h1⟩:=(by omega);have a1:=((jR.f4 ⟨i,h1⟩ (d₁.lv ⟨i,h1⟩)).mp rfl).1;have a1':aD r₁ (d₁.lv ⟨i,h1⟩)≤ i:=a1;have a3:=h_ r₁ FU;have ej1:aD r₁ 2+(i - aD r₁ 2)=(⟨i,h1⟩:Fin d₁.n).val:=(by show aD r₁ 2+(i - aD r₁ 2)=i;omega);have ej2:aD r₂ 2+(i - aD r₁ 2)=(⟨i,h2⟩:Fin d₂.n).val:=(by show aD r₂ 2+(i - aD r₁ 2)=i;omega);have e:= congrFun hP (i - aD r₁ 2);rw[aah d₁ r₁ ⟨i,h1⟩ _ ej1,aah d₂ r₂ ⟨i,h2⟩ _ ej2]at e;exact SI.inj e
 refine aO.normalize_eq hn hs kq lV ?_ ?_ ?_;(· intro i h1 h2;have e:= congrFun hA i;unfold l6 at e;rwa[dif_pos h1,dif_pos h2]at e);(· intro i j h1 nZ h2 jN;have e:= congrFun (congrFun hB i) j;unfold u6 at e;rwa[dif_pos (TY h1 nZ),dif_pos (TY h2 jN)]at e);· intro i j h1 nZ h2 jN;have e:= congrFun (congrFun (congrFun hCm i) j) k;unfold jr at e;rwa[dif_pos (TY h1 (TY nZ acs)),dif_pos (TY h2 (TY jN ab0))]at e
def dW {p:ℕ} (hp:p.Prime) (m:ℕ) (G:Type u) [Group G] [Finite G] (D:bU p m):Prop:=∃ (u:ℕ→G) (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ) (hS:aE p u d X r) (bY:d.n≤ m) (bR:2≤d.s) (hsum:∑ t,d.a t=m),hS.lA hp m bY bR hsum=D
lemma Kt {G:Type u} [Group G] [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) (w5:lcs G 1≠⊥):∃ D:bU p m,dW hp m G D:=by obtain ⟨u,d,X,r,bR,p9, -, -, -, -,bY, -,hS⟩:=q6 hp hG w5;have hsum:∑ t,d.a t=m:=(by have h1:=hS.fo.card;rw[hG]at h1;exact (Zj hp.two_le h1).symm);have La:2≤d.s:=(by rw[p9]; exact bR);exact ⟨_,u,d,X,r,hS,bY,La,hsum,rfl⟩
lemma z8 {G H:Type u} [Group G] [Finite G] [Group H] [Finite H] {p m:ℕ} (hp:p.Prime) {D:bU p m} (hG:dW hp m G D) (hH:dW hp m H D):Nonempty (G≃*H):=by obtain ⟨u₁,d₁,X₁,r₁,jR,oE,o8,mL,e₁⟩:=hG;obtain ⟨u₂,d₂,X₂,r₂,lW,oN,pL,mK,e₂⟩:=hH;exact aab hp d₁.normalize d₂.normalize (aE.Dl hp jR lW oE o8 mL oN pL mK (e₁.trans e₂.symm)) (aO.JT jR.valid) X₁ X₂ (aO.uh jR.fo) (aO.uh lW.fo)
end DataBridge
section FiberCount
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
lemma aE.tM (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (k:aR c (nC r c)):l6 d (aD r k.1.val+k.2.val)=d.a (hS.aV hn k):=by unfold l6;exact dif_pos (hS.aV hn k).isLt
lemma aE.FK (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (k k':aR c (nC r c)):
    u6 d (aD r k.1.val+k.2.val) (aD r k'.1.val+k'.2.val)=
      d.b (hS.aV hn k) (hS.aV hn k'):=by
 unfold u6
 exact dif_pos ⟨(hS.aV hn k).isLt,(hS.aV hn k').isLt⟩
lemma aE.o7 [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (k k':aR c (nC r c)):((hS.toaY hp hn).dH k k').val=d.b (hS.aV hn k) (hS.aV hn k'):=by have hx:=Yo (hS.lN (X (hS.aV hn k)^p^d.a (hS.aV hn k)));have h2:=hS.tZ _ (d.b (hS.aV hn k)) hx.1 (λt=>hS.bounded.1 _ t) (hx.2.symm.trans (hS.fo.pow _));show XT (hS.lN (X (hS.aV hn k)^p^d.a (hS.aV hn k))) (hS.aV hn k')=_;rw[h2]
lemma aE.v7 [Finite G] (hp:p.Prime) (hS:aE p u d X r)
    {c:ℕ} (hn:d.n=aD r c) (k k':aR c (nC r c)):
    u6 d (hS.aV hn k).val (hS.aV hn k').val=
      ((hS.toaY hp hn).dH k k').val:=by
 rw[hS.o7 hp hn]
 exact hS.FK hn k k'
lemma vN (r :ℕ→ℕ):∀ c i,i<aD r c→∃ w<c,∃ v< r w,i=aD r w+v
  | 0,i,h=>absurd h (by show ¬ i<0; omega)
  | c+1,i,h=>by by_cases hi:i<aD r c;(· obtain ⟨w,hw,v,hv,e⟩:=vN r c i hi;exact ⟨w,by omega,v,hv,e⟩);· rw[dO]at h;exact ⟨c,by omega,i - aD r c,by omega,by omega⟩
def qo {n q:ℕ} (B:Fin n→Fin n→Fin q) (i j:ℕ):ℕ:=
  if h:i<n∧j<n then (B ⟨i,h.1⟩ ⟨j,h.2⟩).val else 0
lemma Mm {n q:ℕ} (B:Fin n→Fin n→Fin q) (i j:Fin n):qo B i.val j.val=(B i j).val:=by unfold qo;rw[dif_pos ⟨i.isLt,j.isLt⟩]
def aW {m:ℕ} (D:bC m) (i:ℕ):ℕ:=
  if h:i<D.1.val then (D.2.2.1.1 ⟨i,h⟩).val else 0
def qW {m:ℕ} (D:bC m) (j:ℕ):ℕ:=
  if h:j<D.2.2.1.tot then (D.2.2.2.2.2.1 ⟨j,h⟩).val else 0
abbrev aF {m:ℕ} (D:bC m):Fin D.1.val→ℕ:=nC (aW D) D.1.val
def cP {m:ℕ} (D:bC m):aR D.1.val (aF D)→ℕ:=λk=>qW D (aD (aW D) k.1.val+k.2.val)
lemma QC {m:ℕ} (D:bC m):D.2.2.1.tot=aD (aW D) D.1.val:=by unfold f5.tot;rw[← n8];refine Z6 rfl (λi _=>?_);unfold aW;rw[dif_pos i.isLt]
lemma Mw {m:ℕ} (D:bC m) (k:aR D.1.val (aF D)):aD (aW D) k.1.val+k.2.val<D.2.2.1.tot:=NZ (aW D) (QC D) k.1 k.2
lemma Ec {m:ℕ} (D:bC m) (k:aR D.1.val (aF D)):1≤ cP D k:=by show 1≤qW D (aD (aW D) k.1.val+k.2.val);unfold qW;rw[dif_pos (Mw D k)];exact D.2.2.2.2.2.2.1 _
def zj {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (D:bC m):Set (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):={B | ∃ G∈T,∃ C,dW hp m G (⟨D,(B,C)⟩:bU p m)}
lemma Lk {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (hT:∀ G∈T,ZB G=p^m∧lcs G 1≠⊥):(Y6 (Zi FiniteGrp.{0}) '' T).Finite:=by
 have gT:∀ D:bU p m,Set.Subsingleton {s | ∃ G∈T,
     Y6 (Zi FiniteGrp.{0}) G=s∧
       dW hp m G D}:=by
   intro D
   rintro s₁ ⟨G₁,hG₁,rfl,h₁⟩ s₂ ⟨G₂,hG₂,rfl,h₂⟩
   obtain ⟨e⟩:=z8 hp h₁ h₂
   exact OF ⟨VJ (PY e)⟩
 refine Set.Finite.subset (Set.finite_iUnion λD:bU p m=> (gT D).finite) ?_;rintro s ⟨G,hG,rfl⟩;obtain ⟨D,hD⟩:=Kt hp (hT G hG).1 (hT G hG).2;exact Set.mem_iUnion.mpr ⟨D,G,hG,rfl,hD⟩
lemma Jt {m:ℕ} (hp:p.Prime) {H:Type u} [Group H] [Finite H] {D:bC m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (hc:dW hp m H (⟨D,(B,C)⟩:bU p m)):
    ∃ (u :ℕ→H) (d:aO) (X:Fin d.n→H) (r :ℕ→ℕ) (hS:aE p u d X r),
      D.1.val=hS.nL∧(∀ i<hS.nL,aW D i=r i)∧(∀ j,qW D j=l6 d j)∧
        D.2.2.1.tot=d.n∧(∀ i j,qo B i j=u6 d i j):=by
 obtain ⟨u,d,X,r,hS,bY,bR,hsum,e⟩:=hc
 refine ⟨u,d,X,r,hS,(congrArg rdC e).symm,?_,?_,?_,?_⟩
 · intro i hi;have h:= congrFun (congrArg rdR e) i;rw[hS.EH hp bY bR hsum,dif_pos hi]at h;exact h.symm
 · intro j;have h:= congrFun (congrArg rdA e) j;rw[hS.EW hp bY bR hsum]at h;exact h.symm
 · intro i hi;exact h.symm.trans (hS.nP hp bY)
 · intro i j;have h:= congrFun (congrFun (congrArg rdB e) i) j;rw[hS.EY hp bY bR hsum]at h;exact h.symm
lemma G9 {m:ℕ} (hp:p.Prime) {H:Type u} [Group H] [Finite H] {D:bC m} {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} (hc:dW hp m H (⟨D,(B,C)⟩:bU p m)) (i j:ℕ) (hj:j<D.2.2.1.tot):qo B i j<p^qW D j:=by obtain ⟨u,d,X,r,hS, -, -,hA,aey,hB⟩:=Jt hp hc;rw[hB,hA];rw[aey]at hj;unfold u6 l6;rw[dif_pos hj];split_ifs with h;(· exact hS.bounded.1 _ _);· exact Y7 hp.pos _
def aaO {m:ℕ} (oF:0<p) (D:bC m)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):
    kM p D.1.val (aF D) (cP D):=
  fun k h=>if f8:qo B (aD (aW D) k.1.val+k.2.val)
      (aD (aW D) h.1.val+h.2.val)<p^cP D h then ⟨_,f8⟩
    else ⟨0,Y7 oF _⟩
lemma pC {m:ℕ} (hp:p.Prime) {H:Type u} [Group H] [Finite H]
    {D:bC m} {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (hc:dW hp m H (⟨D,(B,C)⟩:bU p m)) (k h:aR D.1.val (aF D)):
    (aaO hp.pos D B k h).val=
      qo B (aD (aW D) k.1.val+k.2.val) (aD (aW D) h.1.val+h.2.val):=by
 have f8:qo B (aD (aW D) k.1.val+k.2.val) (aD (aW D) h.1.val+h.2.val)<p^cP D h:=G9 hp hc _ _ (Mw D h)
 simp only[aaO,dif_pos f8]
lemma H_ {c c':ℕ} {r :Fin c→ℕ} {r':Fin c'→ℕ} {a:aR c r→ℕ} {a':aR c' r'→ℕ} {B:kM p c r a} {B':kM p c' r' a'} (hc:c= c') (hr :∀ i:Fin c,r i=r' (TP hc i)) (ha:∀ (i:Fin c) (v:Fin (r i)),a ⟨i,v⟩=a' ⟨TP hc i,TP (hr i) v⟩) (hB:∀ (i:Fin c) (v:Fin (r i)) (i':Fin c) (v':Fin (r i')),(B ⟨i,v⟩ ⟨i',v'⟩).val=(B' ⟨TP hc i,TP (hr i) v⟩ ⟨TP hc i',TP (hr i') v'⟩).val) (h:B∈lD p c r a):B'∈lD p c' r' a':=by subst hc;have er :r=r':= funext hr;subst er;have ea:a=a':= funext (λk=>ha k.1 k.2);subst ea;have eB:B=B':= funext (λk=>funext λk'=>YQ (hB k.1 k.2 k'.1 k'.2));subst eB;exact h
lemma DQ {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (D:bC m):(zj hp T D).ncard≤(lD p D.1.val (aF D) (cP D)).ncard:=by
 have:Fact p.Prime:=⟨hp⟩;refine YL (aaO hp.pos D) ?_ ?_ (Zr _);· rintro B ⟨G, -,C,hc⟩;obtain ⟨u,d,X,r,hS,l8,hR,hA, -,hBf⟩:=Jt hp hc;have hn:d.n=aD r hS.nL:=hS.iE.symm;have hG:IsPGroup p G:=Z8 hS.fo.card;have cO:=(hS.toaY hp hn).KV hG;refine H_ l8.symm ?_ ?_ ?_ cO;(· intro i;exact (hR i.val i.isLt).symm);(· intro i v;show d.a (hS.aV hn ⟨i,v⟩)=qW D (aD (aW D) i.val+v.val);rw[hA,lB hR i.val i.isLt.le];exact (hS.tM hn ⟨i,v⟩).symm);· intro i v i' v';rw[hS.o7 hp hn,pC hp hc];show _=qo B (aD (aW D) i.val+v.val) (aD (aW D) i'.val+v'.val);rw[hBf,lB hR i.val i.isLt.le,lB hR i'.val i'.isLt.le];exact (hS.FK hn ⟨i,v⟩ ⟨i',v'⟩).symm
 · rintro B₁ ⟨G₁, -,C₁,hc₁⟩ B₂ ⟨G₂, -,C₂,hc₂⟩ heq
   have acy:∀ k k':aR D.1.val (aF D),
       qo B₁ (aD (aW D) k.1.val+k.2.val) (aD (aW D) k'.1.val+k'.2.val)=
         qo B₂ (aD (aW D) k.1.val+k.2.val) (aD (aW D) k'.1.val+k'.2.val):=by
    intro k k'
    have h:= congrArg SN (congrFun (congrFun heq k) k')
    rw[pC hp hc₁,pC hp hc₂]at h
    exact h
   funext i j;apply YQ;obtain ⟨w,hw,v,hv,ei⟩:=vN (aW D) D.1.val i.val (lt_of_lt_of_eq i.isLt (QC D));obtain ⟨w',F9,v',L9,ej⟩:=vN (aW D) D.1.val j.val (lt_of_lt_of_eq j.isLt (QC D));have h2:qo B₁ (aD (aW D) w+v) (aD (aW D) w'+v')=qo B₂ (aD (aW D) w+v) (aD (aW D) w'+v'):=acy ⟨⟨w,hw⟩,⟨v,hv⟩⟩ ⟨⟨w',F9⟩,⟨v',L9⟩⟩;rw[← ei, ← ej,Mm,Mm]at h2;exact h2
end FiberCount
end OMA.SimsLite
namespace OMA.SimsLite.Alt2
open Module Matrix
section Defs
variable {F:Type*} [Field F] {R M:ℕ}
def kN (A:Matrix (Fin R) (Fin R) F):Prop:=(∀ i,A i i=0)∧∀ i j,A j i= -A i j
variable (R) in
abbrev uW:Type:={p:Fin R×Fin R//p.1<p.2}
lemma Q1 (R:ℕ):Zy (uW R)=R.choose 2:=by
 have h1:Zy (uW R)=
     ∑ j:Fin R,∑ i:Fin R,if i<j then 1 else 0:=by
   rw[R4,Pk,Fintype.sum_prod_type,OQ]
 have h2:∀ j:Fin R,(∑ i:Fin R,if i<j then 1 else 0)=(j:ℕ):=(by intro j;rw[← Pk,Finset.filter_gt_eq_Iio,Fin.card_Iio]);have h3:∑ j:Fin R,(j:ℕ)=∑ i∈ZT R,i:=XL (λi=>i) R;rw[h1,Z6 rfl (λj _=>h2 j),h3,Nat.choose_two_right, ← Finset.sum_range_id_mul_two,Nat.mul_div_cancel _ (by norm_num)]
def Jw (x y:Fin R→F):Matrix (Fin R) (Fin R) F→ₗ[F] F where
  toFun A:=x ⬝ᵥ (A*ᵥ y)
  map_add' A B:=by rw[Matrix.add_mulVec,dotProduct_add]
  map_smul' c A:=by rw[Matrix.smul_mulVec,dotProduct_smul,OC]
lemma lw (x y:Fin R→F) (A:Matrix (Fin R) (Fin R) F):Jw x y A=x ⬝ᵥ (A*ᵥ y):=rfl
lemma aaP (A:Matrix (Fin R) (Fin R) F) (i j:Fin R):Jw (Y4 i 1) (Y4 j 1) A=A i j:=by simp[Jw,dotProduct,Matrix.mulVec,U9]
lemma m6 {A:Matrix (Fin R) (Fin R) F} (hA:kN A) (x:Fin R→F):Jw x x A=0:=by rw[lw,Matrix.dot_mulVec_eq_sum_sum];have e:∑ j,∑ i,x i*A i j*x j=∑ p:Fin R×Fin R,x p.2*A p.2 p.1*x p.1:=(Fintype.sum_prod_type' (λj i=>x i*A i j*x j)).symm;rw[e];apply Finset.sum_ninvolution (λp=> (p.2,p.1));(· rintro ⟨j,i⟩;show x i*A i j*x j+x j*A j i*x i=0;rw[hA.2 i j];ring);(· rintro ⟨j,i⟩ d6 heq;have hij:i=j:= congrArg Ve heq;apply d6;show x i*A i j*x j=0;rw[hij,hA.1 j];ring);(· rintro ⟨j,i⟩ d6 heq;exact Ze _);· rintro ⟨j,i⟩ d6 heq;rfl
def abj (β:Fin M→Matrix (Fin R) (Fin R) F) (U:Submodule F (Fin R→F)):Set (Fin M→F):={w | ∃ x∈U,∃ y∈U,w=λk=>Jw x y (β k)}
def g4 (β:Fin M→Matrix (Fin R) (Fin R) F) (U:Submodule F (Fin R→F)):Prop:=ZS F (abj β U)=⊤
noncomputable def kP (β:Fin M→Matrix (Fin R) (Fin R) F):ℕ:=sInf {d | ∃ U:Submodule F (Fin R→F),finrank F U=d∧g4 β U}
end Defs
section Duality
variable {F:Type*} [Field F] {R M:ℕ}
lemma wQ (β:Fin M→Matrix (Fin R) (Fin R) F) {U:Submodule F (Fin R→F)} {d:ℕ} (hU:finrank F U=d) (hg:g4 β U):kP β≤d:=Wi ⟨U,hU,hg⟩
lemma QX (β:Fin M→Matrix (Fin R) (Fin R) F) (hg:g4 β ⊤):kP β≤R:=wQ β (by rw[TV,VF]) hg
lemma AG (β:Fin M→Matrix (Fin R) (Fin R) F) (hg:g4 β ⊤):∃ U:Submodule F (Fin R→F),finrank F U=kP β∧g4 β U:=Wt (s:={d | ∃ U:Submodule F (Fin R→F),finrank F U=d∧g4 β U}) ⟨R,⊤,by rw[TV,VF],hg⟩
end Duality
section N2
open Classical in
noncomputable def N2 (r1 r2 s:ℕ):ℕ:=(Zb.filter (λβ:Fin r2→Matrix (Fin r1) (Fin r1) (ZMod 2)=> (∀ k,kN (β k))∧g4 β ⊤∧kP β=s)).card
end N2
section Lemma27
variable {F:Type*} [Field F]
lemma Ea (n k:ℕ):
    {U :Submodule F (Fin n→F) | finrank F U=k}⊆
      ZF (λv:Fin k→(Fin n→F)=>ZS F (ZF v)):=by
  intro U hU
  let B:=WZ F U hU
  refine ⟨λi=> (B i:Fin n→F),?_⟩
  have h:= congrArg (OH U.subtype) B.span_eq
  rw[R5,SZ, ← Wh]at h
  exact h
end Lemma27
section Grass
variable {F:Type*} [Field F] {n:ℕ}
lemma Da (U:Submodule F (Fin n→F)):
    ∃ S:Finset (Fin n),S.card= finrank F U∧
      (∀ v∈U,(∀ i∈S,v i=0)→v=0)∧
      (∀ w:S→F,∃ v∈U,∀ i:S,v i=w i):=by
 classical
 let P:Finset (Fin n)→Prop:=λS=> ∀ v∈U,(∀ i∈S,v i=0)→v=0
 have d6:(Zb.filter P).Nonempty:=⟨Zb,ZJ.2 ⟨Ze _,λv _ hv=>funext λi=>hv i (Ze i)⟩⟩
 obtain ⟨S,hS,oH⟩:=RY (Zb.filter P) Finset.card d6
 have hPS:P S:=(ZJ.1 hS).2
 let L:U→ₗ[F] (S→F):=(LinearMap.funLeft F F (λi:S=> (i:Fin n))).comp U.subtype
 have eW:Zw L:=by rw[← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'];intro v hv;apply Zn;exact hPS v v.2 (λi hi=>congrFun hv ⟨i,hi⟩)
 have kF:Zu L:=by
  rw[← LinearMap.range_eq_top];by_contra acp;obtain ⟨φ,hφ0,hφ⟩:=Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 acp)
  obtain ⟨c,key⟩:∃ c:S→F,∀ w,φ w=∑ i,c i*w i:=
    ⟨λi=>φ (λj=>if i=j then 1 else 0),λw=>by rw[LinearMap.pi_apply_eq_sum_univ φ w];exact Z6 rfl (λi _=>by rw[smul_eq_mul,mul_comm])⟩
  have hc:c≠0:=(by intro h0;apply hφ0;exact LinearMap.ext λw=>by rw[key w,h0]; simp);obtain ⟨i0,hi0⟩:∃ i0,c i0≠0:=(by by_contra h;push_neg at h;exact hc (funext h));have nU:∀ v∈U,∑ i:S,c i*v i=0:=(by intro v hv;have:=WK.1 (hφ (LinearMap.mem_range_self L ⟨v,hv⟩));rw[key]at this;exact this);have hP':P (S.erase (i0:Fin n)):=(by intro v hv hz;apply hPS v hv;have hv0:v i0=0:=(by have h1:=nU v hv;rw[U4 i0]at h1;(· exact (mul_eq_zero.1 h1).resolve_left hi0);(· intro b _ hb;rw[hz b (Wg.2 ⟨λh=>hb (Zn h),b.2⟩),mul_zero]);· intro b _ hb;exact absurd (Ze _) h);intro i hi;by_cases h:i=(i0:Fin n);(· rw[h];exact hv0);· exact hz i (Wg.2 ⟨h,hi⟩));have h1:= oH (S.erase (i0:Fin n)) (ZJ.2 ⟨Ze _,hP'⟩);have h2:=Finset.card_erase_lt_of_mem i0.2;omega
 refine ⟨S,?_,hPS,λw=>?_⟩
 · have e:=(LinearEquiv.ofBijective L ⟨eW,kF⟩).finrank_eq;rw[Module.finrank_fintype_fun_eq_card,Wd]at e;exact e.symm
 · rintro B₁ ⟨G₁, -,C₁,hc₁⟩ B₂ ⟨G₂, -,C₂,hc₂⟩ heq;exact ⟨v,v.2,λi=>congrFun hv i⟩
lemma B3 [Finite F] (k:ℕ):
    {U :Submodule F (Fin n→F) | finrank F U=k}.ncard≤
      2^n*ZB F^(k*(n - k)):=by
  classical
  have aek:∀ U:{U:Submodule F (Fin n→F)//finrank F U=k},
      ∃ S:Finset (Fin n),∃ _:S.card=k,∃ u:Fin n→(Fin n→F),
        (∀ i,u i∈U.1)∧(∀ i∈S,∀ j∈S,u i j=if j=i then 1 else 0)∧
        (∀ v∈U.1,(∀ i∈S,v i=0)→v=0):=by
    intro U
    obtain ⟨S,hS,eW,kF⟩:=Da U.1
    choose u' aeM o9 using λi:S=>kF (Y4 i 1)
    refine ⟨S,hS.trans U.2,λi=>if h:i∈S then u' ⟨i,h⟩ else 0,?_,?_,eW⟩
    · intro i;by_cases h:i∈S;(· dsimp only;rw[dif_pos h];exact aeM _);· dsimp only;rw[dif_neg h];exact U.1.zero_mem
    · intro i hi j hj;dsimp only;rw[dif_pos hi,o9 ⟨i,hi⟩ ⟨j,hj⟩];simp[U9]
  choose S hS u hu acA eW using aek
  have hc:∀ U,((S U)ᶜ).card=n - k:=λU=>by rw[Finset.card_compl,Z4,hS U]
  let code:{U:Submodule F (Fin n→F)//finrank F U=k}→Finset (Fin n)×(Fin k→Fin (n - k)→F):=λU=> (S U,λa b=>u U ((S U).orderEmbOfFin (hS U) a) (((S U)ᶜ).orderEmbOfFin (hc U) b))
  have ad1:∀ (T T':Finset (Fin n)) {m:ℕ} (h:T.card=m) (h':T'.card=m),T=T'→∀ a,T.orderEmbOfFin h a=T'.orderEmbOfFin h' a:=by rintro T _ m h h' rfl a;rfl
  have cT:∀ U U',code U= code U'→U.1≤U'.1:=by
   intro U U' h;have hSS:S U=S U':= congrArg Ve h;have h2:= congrArg Pq h
   have huu:∀ i∈S U,u U i=u U' i:=by
    intro i hi;funext j;by_cases hj:j∈S U;· rw[acA U i hi j hj,acA U' i (hSS▸hi) j (hSS▸hj)]
    · have hjc:j∈(S U)ᶜ:=Finset.mem_compl.2 hj;obtain ⟨b,hb⟩:j∈ZF ((S U)ᶜ.orderEmbOfFin (hc U)):=(by rw[Vk];exact hjc);obtain ⟨a,ha⟩:i∈ZF ((S U).orderEmbOfFin (hS U)):=(by rw[Vk];exact hi);have h3:= congrFun (congrFun h2 a) b;simp only[code]at h3
      rw [← ad1 _ _ (hS U) (hS U') hSS a, ← ad1 _ _ (hc U) (hc U') (by rw[hSS]) b,ha,
        hb]at h3
      exact h3
   intro v hv
   have hw:v - ∑ i∈S U,v i•u U i=0:=by
    apply eW U _ (sub_mem hv (sum_mem (λi _=>Vg _ _ (hu U i))));intro j hj
    have hsum:∑ i∈S U,v i*u U i j=∑ i∈S U,if j=i then v i else 0:=
      Z6 rfl (λi hi=>by rw[acA U i hi j hj]; split_ifs<;>simp)
    simp only[Sa,OI,T9,smul_eq_mul];rw[hsum,Finset.sum_ite_eq,if_pos hj,sub_self]
   have L9:v=∑ i∈S U,v i•u U i:=sub_eq_zero.1 hw;rw[L9];exact sum_mem (λi hi=>by rw[huu i hi]; exact Vg _ _ (hu U' i))
  have aeh:Zw code:=by intro U U' h;exact Zn (le_antisymm (cT U U' h) (cT U' U h.symm))
  rw[← WB]
  calc Nat.card {U:Submodule F (Fin n→F) | finrank F U=k}
      =ZB {U:Submodule F (Fin n→F)//finrank F U=k}:=rfl
    _≤ZB (Finset (Fin n)×(Fin k→Fin (n - k)→F)):=Z7 code aeh
    _=2^n*ZB F^(k*(n - k)):=by rw[W2,Xz,Xz,Xx,Xx,YD (α:=Finset (Fin n)),Fintype.card_finset,Z4, ← WP,mul_comm (n - k) k]
end Grass
section Lemma27ii
variable {F:Type*} [Field F] {R:ℕ}
lemma acd {A:Matrix (Fin R) (Fin R) F} (hA:kN A) (x y:Fin R→F):Jw x y A= -Jw y x A:=by have h:=m6 hA (x+y);have hx:=m6 hA x;have hy:=m6 hA y;rw[lw,OD,dotProduct_add,Oi,Oi]at h;rw[lw]at hx hy;rw[lw,lw];linear_combination h - hx - hy
end Lemma27ii
section Lemma81
variable {F:Type*} [Field F] {R:ℕ}
end Lemma81
section SimsBounds
variable {F:Type*} [Field F] {R M:ℕ}
def jB (β:Fin M→Matrix (Fin R) (Fin R) F):(Fin R→F)→ₗ[F] (Fin R→F)→ₗ[F] (Fin M→F):= OJ F (λx y k=>Jw x y (β k)) (λx x' y=>by funext k; simp[lw,Oi]) (λc x y=>by funext k; simp[lw,smul_dotProduct]) (λx y y'=>by funext k; simp[lw,OD,dotProduct_add]) (λc x y=>by funext k; simp[lw,Matrix.mulVec_smul,dotProduct_smul])
lemma aaV (β:Fin M→Matrix (Fin R) (Fin R) F) (x y:Fin R→F):jB β x y=λk=>Jw x y (β k):=rfl
lemma Nc (β:Fin M→Matrix (Fin R) (Fin R) F) {U:Submodule F (Fin R→F)} {x y:Fin R→F} (hx:x∈U) (hy:y∈U):jB β x y∈abj β U:=⟨x,hx,y,hy,rfl⟩
lemma abP (β:Fin M→Matrix (Fin R) (Fin R) F) (hA:∀ k,kN (β k)) (x:Fin R→F):jB β x x =0:=by funext k;exact m6 (hA k) x
lemma abE (β:Fin M→Matrix (Fin R) (Fin R) F) (hA:∀ k,kN (β k)) (x y:Fin R→F):jB β y x = -jB β x y:=by funext k;exact acd (hA k) y x
lemma zO (β:Fin M→Matrix (Fin R) (Fin R) F) (hA:∀ k,kN (β k))
    {s:ℕ} (v:Fin s→(Fin R→F)):
    abj β (ZS F (ZF v))⊆
      ZS F (ZF (λq:uW s=>jB β (v q.1.1) (v q.1.2))):=by
  set S:=ZS F (ZF (λq:uW s=>jB β (v q.1.1) (v q.1.2)))
  have h1:∀ i j,jB β (v i) (v j)∈S:=by intro i j;rcases UC i j with (h | h | h);(· exact Z3 ⟨⟨(i,j),h⟩,rfl⟩);(· exact Z3 ⟨⟨(i,j),h⟩,rfl⟩;exact S.zero_mem);· exact Z3 ⟨⟨(i,j),h⟩,rfl⟩;exact S.neg_mem (Z3 ⟨⟨(j,i),h⟩,rfl⟩)
  have h2:∀ j,∀ x∈ZS F (ZF v),jB β x (v j)∈S:=by intro j x hx;have cT:ZS F (ZF v)≤S.comap ((jB β).flip (v j)):=(by rw[YJ];rintro _ ⟨i,rfl⟩;exact h1 i j);exact cT hx
  rintro w ⟨x,hx,y,hy,rfl⟩
  have cT:ZS F (ZF v)≤S.comap (jB β x):=by rw[YJ];rintro _ ⟨j,rfl⟩;exact h2 j x hx
  exact cT hy
lemma Bc (β:Fin M→Matrix (Fin R) (Fin R) F) (hA:∀ k,kN (β k)) (hg:g4 β ⊤):M≤(kP β).choose 2:=by obtain ⟨U,hU,hgU⟩:=AG β hg;obtain ⟨v,hv⟩:=Ea (F:=F) R (kP β) hU;have L9:ZS F (ZF v)=U:=hv;have gT:=zO β hA v;rw[L9]at gT;have qC:ZS F (ZF (λq:uW (kP β)=>jB β (v q.1.1) (v q.1.2)))=⊤:=(by apply top_unique;unfold g4 at hgU;rw[← hgU];exact YJ.2 gT);have h1:finrank F (ZS F (ZF (λq:uW (kP β)=>jB β (v q.1.1) (v q.1.2))))≤Zy (uW (kP β)):= finrank_range_le_card (λq:uW (kP β)=>jB β (v q.1.1) (v q.1.2));rw[qC,TV,VF,Q1]at h1;exact h1
def eo (β:Fin M→Matrix (Fin R) (Fin R) F) (u:ℕ→(Fin R→F)) (k:ℕ):Submodule F (Fin M→F):=ZS F {w | ∃ a b,a<b∧b<k∧w=jB β (u a) (u b)}
def kJ (β:Fin M→Matrix (Fin R) (Fin R) F) (u:ℕ→(Fin R→F)) (t:ℕ):Prop:=∀ k,1≤k→k<t→eo β u k≠eo β u (k+1)
lemma lM (β:Fin M→Matrix (Fin R) (Fin R) F) (u:ℕ→(Fin R→F)) {a b k:ℕ} (hab:a<b) (pG:b<k):jB β (u a) (u b)∈eo β u k:=Z3 ⟨a,b,hab,pG,rfl⟩
lemma F6 (β:Fin M→Matrix (Fin R) (Fin R) F) (u:ℕ→(Fin R→F)) {k l:ℕ} (hkl:k≤l):eo β u k≤eo β u l:=by apply Submodule.span_mono;rintro _ ⟨a,b,hab,pG,rfl⟩;exact ⟨a,b,hab,by omega,rfl⟩
lemma qO (β:Fin M→Matrix (Fin R) (Fin R) F) {u:ℕ→(Fin R→F)} {k:ℕ} {S:Submodule F (Fin M→F)} (h:∀ a b,a<b→ b<k→jB β (u a) (u b)∈S):eo β u k≤S:=by rw[eo,YJ];rintro _ ⟨a,b,hab,pG,rfl⟩;exact h a b hab pG
lemma DX (β:Fin M→Matrix (Fin R) (Fin R) F) {u u':ℕ→(Fin R→F)} {k:ℕ} (h:∀ i<k,u i=u' i):eo β u k=eo β u' k:=by apply le_antisymm;(· refine qO β (λa b hab pG=>?_);rw[h a (by omega),h b pG];exact lM β u' hab pG);· refine qO β (λa b hab pG=>?_);rw[← h a (by omega), ← h b pG];exact lM β u hab pG
lemma aaI (β:Fin M→Matrix (Fin R) (Fin R) F) (u:ℕ→(Fin R→F)):eo β u 1=⊥:=by refine le_antisymm ?_ bot_le;refine qO β (λa b hab hb=>?_);exact absurd hab (by omega)
lemma Ao (β:Fin M→Matrix (Fin R) (Fin R) F) {u:ℕ→(Fin R→F)} {s:ℕ} (h:eo β u s≠eo β u (s+1)):∃ a<s,jB β (u a) (u s)∉eo β u s:=by by_contra hc;push_neg at hc;apply h;apply le_antisymm (F6 β u (Xd s));refine qO β (λa b hab hb=>?_);by_cases L7:b<s;(· exact lM β u hab L7);· exact lM β u hab L7;exact hc a (by omega)
lemma FI (β:Fin M→Matrix (Fin R) (Fin R) F) {u:ℕ→(Fin R→F)} {t:ℕ} (hu:kJ β u t):∀ k,1≤k→k≤t→k - 1≤finrank F (eo β u k):=by
 intro k;induction k with
 | zero=>intro h; exact absurd h (by norm_num)
 | succ k ih=>
   intro _ rD
   rcases Yl k with hk | hk
   · subst hk;simp
   · have h1:=ih hk (by omega);have f8:eo β u k<eo β u (k+1):=lt_of_le_of_ne (F6 β u (Xd k)) (hu k hk (by omega));have h2:=Submodule.finrank_lt_finrank_of_lt f8;omega
lemma wP (β:Fin M→Matrix (Fin R) (Fin R) F) {u:ℕ→(Fin R→F)} {t:ℕ} (hu:kJ β u t) (ht:1≤t):t≤M+1:=by have h1:=FI β hu t ht YI;have h2:=Rd (eo β u t);rw[VF]at h2;omega
lemma Lx (β:Fin M→Matrix (Fin R) (Fin R) F) {u:ℕ→(Fin R→F)} {t:ℕ} (ht:2≤t) (hu:kJ β u t) {x y:Fin R→F} (A5:jB β x y∉eo β u t):∃ u':ℕ→(Fin R→F),kJ β u' (t+1):=by by_cases hc:∃ a<t,∃ v,jB β (u a) v∉eo β u t;(· obtain ⟨a,ha,v,hv⟩:=hc;set u':ℕ→(Fin R→F):=(λi=>if i<t then u i else v with o9);have hW:∀ k≤t,eo β u' k=eo β u k:=(λk hk=>DX β λi hi=> (if_pos (show i<t by omega):u' i=u i));refine ⟨u',λk CR rD =>?_⟩;rcases Xc k t with (hk | hk);(· rw[hW k hk.le,hW (k+1) (by omega)];exact hu k CR hk);· rw[show k=t by omega,hW t YI];intro heq;apply hv;have hm:=lM β u' ha (show t<t+1 by omega);have e1:u' a=u a:=if_pos ha;have e2:u' t=v:=if_neg (Ut t);rw[e1,e2, ← heq]at hm;exact hm);· have hc':∀ a<t,∀ v,jB β (u a) v∈eo β u t:=λa ha v=>(by by_contra hn;exact hc ⟨a,ha,v,hn⟩);obtain ⟨s,rfl⟩:∃ s,t=s+1:=⟨t - 1,by omega⟩;obtain ⟨a0,NR,acH⟩:=Ao β (hu s (by omega) (by omega));have hw:∃ w,(∃ a<s,jB β (u a) w∉eo β u s)∧jB β w y∉eo β u (s+1):=(by by_cases pW:∃ a<s,jB β (u a) x∉eo β u s;(· exact ⟨x,pW,A5⟩);· push_neg at pW;refine ⟨u s+x,⟨a0,NR,?_⟩,?_⟩;(· rw[map_add,Submodule.add_mem_iff_left _ (pW a0 NR)];exact acH);· rw[map_add,Wf,Submodule.add_mem_iff_right _ (hc' s (by omega) y)];exact A5);obtain ⟨w,F8,Jj⟩:=hw;set u':ℕ→(Fin R→F):=(λi=>if i<s then u i else if i=s then w else y with o9);have e1:∀ i<s,u' i=u i:=(λi hi=>if_pos hi);have e2:u' s=w:=(by show (if s<s then u s else if s=s then w else y)=w;rw[if_neg (Ut s),if_pos rfl]);have e3:u' (s+1)=y:=(by show (if s+1<s then u (s+1) else if s+1=s then w else y)=y;rw[if_neg (show ¬ (s+1<s) by omega),if_neg (show ¬ (s+1=s) by omega)]);have hW:∀ k≤ s,eo β u' k=eo β u k:=(λk hk=>DX β λi hi=>e1 i (by omega));have cT:eo β u' (s+1)≤eo β u (s+1):=(by refine qO β (λa b hab hb=>?_);by_cases L7:b<s;(· rw[e1 a (by omega),e1 b L7];exact lM β u hab (by omega));· rw[e1 a (by omega),e1 b L7];exact hc' a (by omega) w);refine ⟨u',λk CR rD =>?_⟩;by_cases CY:k<s;(· rw[hW k (by omega),hW (k+1) (by omega)];exact hu k CR (by omega));· by_cases kV:k=s;(· rw[kV,hW s YI];obtain ⟨a,ha,w5⟩:=F8;intro heq;apply w5;have hm:=lM β u' ha (show s<s+1 by omega);rw[e1 a ha,e2, ← heq]at hm;exact hm);· rw[show k=s+1 by omega];intro heq;apply Jj;have hm:=lM β u' (show s<s+1 by omega) (show s+1<s+1+1 by omega);rw[e2,e3, ← heq]at hm;exact cT hm
lemma uq (β:Fin M→Matrix (Fin R) (Fin R) F) (hg:g4 β ⊤) {S:Submodule F (Fin M→F)} (hS:S≠⊤):∃ x y,jB β x y∉S:=by by_contra hc;push_neg at hc;apply hS;apply top_unique;unfold g4 at hg;rw[← hg,YJ];rintro _ ⟨x, -,y, -,rfl⟩;exact hc x y
lemma Fh (β:Fin M→Matrix (Fin R) (Fin R) F) (hg:g4 β ⊤)
    (hM:1≤M):∃ u:ℕ→(Fin R→F),∃ t,kJ β u t∧2≤t∧
      eo β u t=⊤:=by
 have d6:(⊥:Submodule F (Fin M→F))≠⊤:=by intro h;have cO:(Y4 (⟨0,hM⟩:Fin M) (1:F):Fin M→F)∈(⊥:Submodule F (Fin M→F)):=(by rw[h];exact XE);rw[WL]at cO;have:= congrFun cO ⟨0,hM⟩;simp at this
 obtain ⟨x0,y0,h0⟩:=uq β hg d6
 have step:∀ j,∃ u:ℕ→(Fin R→F),∃ t,kJ β u t∧2≤t∧(eo β u t=⊤∨j+2≤t):=by
  intro j;induction j with
  | zero=>
    set u:ℕ→(Fin R→F):=λi=>if i=0 then x0 else y0 with hu
    refine ⟨u,2,λk CR hk2=>?_,YI,XU (by norm_num)⟩
    rw[show k=1 by omega,aaI]
    intro heq
    apply h0
    have hm:=lM β u (show 0<1 by norm_num) (show 1<1+1 by norm_num)
    have e0:u 0=x0:=if_pos rfl
    have e1:u 1=y0:=if_neg (by norm_num)
    rw[e0,e1, ← heq]at hm
    exact hm
  | succ j ih=>
    obtain ⟨u,t,hu,ht,hor⟩:=ih
    by_cases qC:eo β u t=⊤
    · exact ⟨u,t,hu,ht,XD qC⟩
    · have hj:j+2≤t:=hor.resolve_left qC;obtain ⟨x,y,A5⟩:=uq β hg qC;obtain ⟨u',o9⟩:=Lx β ht hu A5;exact ⟨u',t+1,o9,by omega,XU (by omega)⟩
 obtain ⟨u,t,hu,ht,hor⟩:=step M
 rcases hor with h | h
 · exact ⟨u,t,hu,ht,h⟩
 · exact ⟨u,t,hu,ht,XD qC⟩;omega
lemma LI (β:Fin M→Matrix (Fin R) (Fin R) F) (hg:g4 β ⊤):kP β≤M+1:=by rcases Yl M with (hM | hM);(· exact ⟨u,t,hu,ht,XD qC⟩;have tq:g4 β ⊥:=(by unfold g4;apply Yn.2;intro w _;rw[Subsingleton.elim w 0];exact XV _);have:=wQ β (U:=⊥) (d:=0) (by simp) tq;omega);· have hj:j+2≤t:=hor.resolve_left qC;set U:Submodule F (Fin R→F):=ZS F (ZF (λi:Fin t=>u i));have acU:∀ i<t,u i∈U:=(λi hi=>Z3 ⟨⟨i,hi⟩,rfl⟩);have hgU:g4 β U:=(by unfold g4;apply top_unique;rw[← qC];refine qO β (λa b hab hb=>?_);exact Z3 (Nc β (acU a (by omega)) (acU b hb)));have h1:=wQ β rfl hgU;have h2:finrank F U≤Zy (Fin t):= finrank_range_le_card (λi:Fin t=>u i);have h3:=wP β hu (by omega);rw[Z4]at h2;omega
end SimsBounds
section GrassLower
variable {F:Type*} [Field F] {n k:ℕ}
end GrassLower
section SubgroupCount
variable {G:Type*} [Group G]
end SubgroupCount
section Transport
variable {F V W:Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] {r1 r2:ℕ}
def jz (B:V→ₗ[F] V→ₗ[F] W) (U:Submodule F V):Prop:=ZS F {w | ∃ x∈U,∃ y∈U,w=B x y}=⊤
noncomputable def x7 (B:V→ₗ[F] V→ₗ[F] W):ℕ:=sInf {d | ∃ U:Submodule F V,finrank F U=d∧jz B U}
noncomputable def g9 (B:V→ₗ[F] V→ₗ[F] W) (bV:Basis (Fin r1) F V) (bW:Basis (Fin r2) F W):Fin r2→Matrix (Fin r1) (Fin r1) F:=λk i j=>bW.repr (B (bV i) (bV j)) k
lemma equivFun_symm_single (b:Basis (Fin r1) F V) (i:Fin r1):b.equivFun.symm (Y4 i 1)=b i:=by rw[Basis.equivFun_symm_apply];simp[U9]
lemma C6 (B:V→ₗ[F] V→ₗ[F] W) (bV:Basis (Fin r1) F V)
    (bW:Basis (Fin r2) F W) (x y:Fin r1→F):
    jB (g9 B bV bW) x y=
      bW.equivFun (B (bV.equivFun.symm x) (bV.equivFun.symm y)):=by
 have h :jB (g9 B bV bW)=
     (B.compl₁₂ bV.equivFun.symm.toLinearMap bV.equivFun.symm.toLinearMap).compr₂
       bW.equivFun.toLinearMap:=by
  refine LinearMap.ext_basis (UJ F (Fin r1)) (UJ F (Fin r1)) λi j=>?_
  show jB (g9 B bV bW) (UJ F (Fin r1) i) (UJ F (Fin r1) j)=bW.equivFun (B (bV.equivFun.symm (UJ F (Fin r1) i)) (bV.equivFun.symm (UJ F (Fin r1) j)))
  rw[Oo,Oo,equivFun_symm_single,equivFun_symm_single,aaV]
  funext k
  rw[aaP,Basis.equivFun_apply]
  rfl
 rw[h]
 rfl
lemma Ls (B:V→ₗ[F] V→ₗ[F] W) (hB:∀ x,B x x =0) (bV:Basis (Fin r1) F V) (bW:Basis (Fin r2) F W) (k:Fin r2):kN (g9 B bV bW k):=by refine ⟨λi=>?_,λi j=>?_⟩;(· show bW.repr (B (bV i) (bV i)) k=0;rw[hB,map_zero,Finsupp.zero_apply]);· show bW.repr (B (bV i) (bV i)) k=0;show bW.repr (B (bV j) (bV i)) k= -bW.repr (B (bV i) (bV j)) k;rw[h2,map_neg,Finsupp.neg_apply]
lemma GR (bV:Basis (Fin r1) F V) (U:Submodule F V):(U.map bV.equivFun.toLinearMap).map bV.equivFun.symm.toLinearMap=U:=by rw[← Submodule.map_comp];convert Submodule.map_id U;ext v;simp
lemma nS (B:V→ₗ[F] V→ₗ[F] W) (bV:Basis (Fin r1) F V) (bW:Basis (Fin r2) F W) (U:Submodule F (Fin r1→F)):g4 (g9 B bV bW) U↔jz B (U.map bV.equivFun.symm.toLinearMap):=by
 set U':=U.map bV.equivFun.symm.toLinearMap with JS;set S:Set W:={w | ∃ x∈U',∃ y∈U',w=B x y} with hS;have hv:abj (g9 B bV bW) U=bW.equivFun.toLinearMap '' S:=(by ext w;constructor;(· rintro ⟨x,hx,y,hy,rfl⟩;refine ⟨B (bV.equivFun.symm x) (bV.equivFun.symm y),⟨_,Wj hx,_,Wj hy,rfl⟩,?_⟩;exact (C6 B bV bW x y).symm);· rintro ⟨x,hx,y,hy,rfl⟩;obtain ⟨x,hx,rfl⟩:=Xk.1 pW;obtain ⟨y,hy,rfl⟩:=Xk.1 O2;exact ⟨x,hx,y,hy,(C6 B bV bW x y).symm⟩);unfold g4 jz;rw[hv,Submodule.span_image]
 first
   | exact Sm
   | rw[Sm (Ro _),LinearEquiv.ker,sup_bot_eq]
lemma KI (B:V→ₗ[F] V→ₗ[F] W) (bV:Basis (Fin r1) F V) (bW:Basis (Fin r2) F W):kP (g9 B bV bW)=x7 B:=by
 unfold kP x7;congr 1;ext d;constructor
 · rintro ⟨U,hU,hg⟩
   exact ⟨U.map bV.equivFun.symm.toLinearMap,by rw[Vc,hU],
     (nS B bV bW U).1 hg⟩
 · rintro ⟨U,hU,hg⟩;refine ⟨U'.map bV.equivFun.toLinearMap,by rw[Vc,JS],?_⟩;rw[nS,GR];exact hg
lemma x6 (B:V→ₗ[F] V→ₗ[F] W) (bV:Basis (Fin r1) F V) (bW:Basis (Fin r2) F W):g4 (g9 B bV bW) ⊤↔jz B ⊤:=by rw[nS,Submodule.map_top,Ro]
end Transport
end OMA.SimsLite.Alt2
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section jQ
variable {p:ℕ} {H:Type u} [Group H]
abbrev kS (p:ℕ) (H:Type u) [Group H] (K:Subgroup H):Subgroup (Abelianization H):=K.map ZH⊔(powMonoidHom p:Abelianization H→*Abelianization H).range
abbrev jQ (p:ℕ) (H:Type u) [Group H] (K:Subgroup H):Type u:=Abelianization H⧸kS p H K
def A7 (p:ℕ) (H:Type u) [Group H] (K:Subgroup H):H→*jQ p H K:=(ZG (kS p H K)).comp ZH
lemma kd (K:Subgroup H):Zu (A7 p H K):=by intro x;obtain ⟨a,rfl⟩:=Z1 x;obtain ⟨g,hg⟩:=Z1 (a:H⧸commutator H);refine ⟨g,?_⟩;rw[← hg];rfl
lemma abt (K:Subgroup H) (x:jQ p H K):x^p=1:=by obtain ⟨a,rfl⟩:=Z1 x;rw[← VE,Yb];exact ZO (Uq.mpr ⟨a,rfl⟩)
lemma BX {K:Subgroup H} (h1:commutator H≤K) (h2:∀ g:H,g^p∈K):(A7 p H K).ker=K:=by have cT:(powMonoidHom p:Abelianization H→*Abelianization H).range≤K.map ZH:=(by rintro _ ⟨a,rfl⟩;obtain ⟨g,hg⟩:=Z1 (a:H⧸commutator H);refine Zp.mpr ⟨g^p,h2 g,?_⟩;rw[map_pow];rw[← hg];rfl);have hK:kS p H K=K.map ZH:=sup_eq_left.mpr cT;rw[A7, ← Rk,Yc,hK,UN,X6,sup_eq_left.mpr h1]
lemma JN {K:Subgroup H} (h1:commutator H≤K) (h2:∀ g:H,g^p∈K):ZB (jQ p H K)=K.index:=by have e:=Z9 (Xw (A7 p H K) (kd K)).toEquiv;rw[BX h1 h2]at e;exact e.symm
variable [hp:Fact p.Prime]
lemma QS (K:Subgroup H) (x:Additive (jQ p H K)):p•x =0:=by show ZC (ZK x^p)=ZC 1;rw[abt]
instance adC (K:Subgroup H):Module (ZMod p) (Additive (jQ p H K)):=letI:NeZero p:=⟨hp.out.ne_zero⟩ Vi (QS K)
lemma jE (K:Subgroup H) (c:ZMod p) (x:Additive (jQ p H K)):c•x = c.val•x:=by
 have:NeZero p:=⟨hp.out.ne_zero⟩;conv_lhs=>rw[← PS c]
 exact Uk (ZMod p) c.val x
lemma jq [Finite H] (K:Subgroup H):ZB (jQ p H K)=p^WU (ZMod p) (Additive (jQ p H K)):=by have:Finite (jQ p H K):=Zl _ (kd K);have:Finite (Additive (jQ p H K)):=inferInstance;have:Module.Free (ZMod p) (Additive (jQ p H K)):=Tu (ZMod p) (Additive (jQ p H K));have:Yv (ZMod p) (Additive (jQ p H K)):=inferInstance;have h:=YO (K:=ZMod p) (V:=Additive (jQ p H K));rw[Xf]at h;exact h
end jQ
section Frame0
variable (p:ℕ) (G:Type u) [Group G]
abbrev VQ:Type u:=jQ p G (bZ p G)
abbrev WQ:Type u:=jQ p (lcs G 1) ((pN p G).subgroupOf (lcs G 1))
def b9:G→*VQ p G:=A7 p G (bZ p G)
def jF:lcs G 1→*WQ p G:=A7 p (lcs G 1) ((pN p G).subgroupOf (lcs G 1))
def cw {G:Type u} [Group G] (g h:G):lcs G 1:=⟨⁅g,h⁆,cI g h⟩
variable {p G}
lemma cV:Zu (b9 p G):=kd _
lemma l7:Zu (jF p G):=kd _
lemma ow:commutator G≤bZ p G:=YA
lemma lZ:commutator (lcs G 1)≤(pN p G).subgroupOf (lcs G 1):=by rw[Wa,YC];intro a _ b _;rw[ZU];show ⁅(a:G),(b:G)⁆∈pN p G;exact dQ p (a8 (n:=1) a.2 (b:G))
lemma l5 (g:lcs G 1):g^p∈(pN p G).subgroupOf (lcs G 1):=by rw[ZU];have e:((g^p:lcs G 1):G)=(g:G)^p:=map_pow (lcs G 1).subtype g p;rw[e];exact ZO (ZD ⟨g,rfl⟩)
lemma A3:(b9 p G).ker=bZ p G:=BX ow (f9 p)
lemma EI:(jF p G).ker=(pN p G).subgroupOf (lcs G 1):=BX lZ l5
lemma wL {g g':G}:b9 p G g=b9 p G g'↔g*g'⁻¹∈bZ p G:=by rw[← S7, ← WA, ← YN, ← Zm,A3]
lemma DE {a b:lcs G 1} (h:(a:G)*(b:G)⁻¹∈pN p G):jF p G a=jF p G b:=by have hk:a*b⁻¹∈(jF p G).ker :=(by rw[EI,ZU];exact h);rw[Zm,YN,WA,S7]at hk;exact hk
lemma qu {a:lcs G 1} (h:(a:G)∈pN p G):jF p G a=1:=by rw[← Zm,EI,ZU];exact h
lemma yZ:ZB (VQ p G)=(bZ p G).index:=JN ow (f9 p)
lemma yP:ZB (WQ p G)=((pN p G).subgroupOf (lcs G 1)).index:=JN lZ l5
noncomputable def o3 (v:VQ p G):G:=Function.surjInv cV v
lemma y6 (v:VQ p G):b9 p G (o3 v)=v:=Function.surjInv_eq cV v
noncomputable def lR (v w:VQ p G):WQ p G:=jF p G (cw (o3 v) (o3 w))
lemma oQ (g h:G):lR (b9 p G g) (b9 p G h)=jF p G (cw g h):=by show jF p G (cw (o3 (b9 p G g)) (o3 (b9 p G h)))=jF p G (cw g h);apply DE;have hg:o3 (b9 p G g)*g⁻¹∈bZ p G:=wL.mp (y6 _);have hh:o3 (b9 p G h)*h⁻¹∈bZ p G:=wL.mp (y6 _);have e1:=w9 p g (o3 (b9 p G g)) (o3 (b9 p G h)) hg;have e2:=E9 p g h (o3 (b9 p G h)) hh;have e3:=Yw _ e1 e2;rw[UB,inv_mul_cancel_left]at e3;exact e3
lemma Nd (v v' w:VQ p G):lR (v*v') w=lR v w*lR v' w:=by obtain ⟨g,rfl⟩:= cV v;obtain ⟨g',rfl⟩:= cV v';obtain ⟨h,rfl⟩:= cV w;have e:b9 p G g*b9 p G g'=b9 p G (g*g'):=(YN _ _ _).symm;rw[e,oQ,oQ,oQ, ← YN];apply DE;exact Fy p g g' h
lemma LJ (v w w':VQ p G):lR v (w*w')=lR v w*lR v w':=by obtain ⟨g,rfl⟩:= cV v;obtain ⟨h,rfl⟩:= cV w;obtain ⟨h',rfl⟩:= cV w';have e:b9 p G h*b9 p G h'=b9 p G (h*h'):=(YN _ _ _).symm;rw[e,oQ,oQ,oQ, ← YN];apply DE;exact Dv p g h h'
lemma aby (v:VQ p G):lR v v=1:=by obtain ⟨g,rfl⟩:= cV v;have e:cw g g=1:=Zn (commutatorElement_self g);rw[oQ,e,WO]
lemma N8:ZA (ZF (λvw:VQ p G×VQ p G=>lR vw.1 vw.2))=⊤:=by
  have h1:ZA (ZF (λxy:G×G=> ⁅xy.1,xy.2⁆))≤
      ((ZA (ZF (λvw:VQ p G×VQ p G=>lR vw.1 vw.2))).comap
        (jF p G)).map (lcs G 1).subtype:=by
    rw[ZE]
    rintro _ ⟨⟨x,y⟩,rfl⟩
    refine Zp.mpr ⟨cw x y,?_,rfl⟩
    rw[Zd, ← oQ]
    exact ZD ⟨(b9 p G x,b9 p G y),rfl⟩
  have h2:pN p G≤
      ((ZA (ZF (λvw:VQ p G×VQ p G=>lR vw.1 vw.2))).comap
        (jF p G)).map (lcs G 1).subtype:=by
    intro n hn
    refine Zp.mpr ⟨⟨n,j9 p hn⟩,?_,rfl⟩
    rw[Zd,qu (a:=⟨n,j9 p hn⟩) hn]
    exact Ym _
  have h3:=(MW (G:=G) p).trans (sup_le h1 h2);rw[Yn];intro w _;obtain ⟨a,rfl⟩:=l7 w;obtain ⟨b,hb,hba⟩:=Zp.mp (h3 a.2);have e:b=a:=Zn hba;rw[← e];exact hb
section Lin
variable [hp:Fact p.Prime]
noncomputable def lY (v w:Additive (VQ p G)):Additive (WQ p G):=ZC (lR (ZK v) (ZK w))
lemma zg (v v' w:Additive (VQ p G)):lY (v+v') w=lY v w+lY v' w:=by show ZC (lR (ZK v*ZK v') (ZK w))=ZC (lR (ZK v) (ZK w)*lR (ZK v') (ZK w));rw[Nd]
lemma xO (v w w':Additive (VQ p G)):lY v (w+w')=lY v w+lY v w':=by show ZC (lR (ZK v) (ZK w*ZK w'))=ZC (lR (ZK v) (ZK w)*lR (ZK v) (ZK w'));rw[LJ]
lemma GJ (c:ZMod p) (v w:Additive (VQ p G)):lY (c•v) w= c•lY v w:=by rw[jE,jE];exact map_nsmul (Rq (λv=>lY v w) (λa b=>zg a b w)) c.val v
lemma Fp (c:ZMod p) (v w:Additive (VQ p G)):lY v (c•w)= c•lY v w:=by rw[jE,jE];exact map_nsmul (Rq (λw=>lY v w) (λa b=>xO v a b)) c.val w
noncomputable def cD:Additive (VQ p G)→ₗ[ZMod p] Additive (VQ p G)→ₗ[ZMod p] Additive (WQ p G):= OJ (ZMod p) lY zg GJ xO Fp
lemma D6 (v w:Additive (VQ p G)):cD v w=ZC (lR (ZK v) (ZK w)):=rfl
lemma uY (g h:G):
    cD (ZC (b9 p G g)) (ZC (b9 p G h))=
      ZC (jF p G (cw g h)):=by
 rw[D6]
 exact congrArg ZC (oQ g h)
lemma FZ (v:Additive (VQ p G)):cD v v=0:=by rw[D6,aby];rfl
lemma Q6:
    ZS (ZMod p)
      (ZF (λvw:Additive (VQ p G)×Additive (VQ p G)=>cD vw.1 vw.2))=⊤:=by
  let T:Submodule (ZMod p) (Additive (WQ p G)):=ZS (ZMod p) (ZF (λvw:Additive (VQ p G)×Additive (VQ p G)=>cD vw.1 vw.2))
  let K :Subgroup (WQ p G):=
    { carrier :={w | ZC w∈T}
      mul_mem':=λ{a b} ha hb=>by have vW:ZC a∈T:=ha;have Jn:ZC b∈T:=hb;exact R8 T vW Jn
      one_mem':=by have h0:(0:Additive (WQ p G))∈T:=XV T;exact h0
      inv_mem':=λ{a} ha=>by
        have vW:ZC a∈T:=ha;have h1: - ZC a∈T:=R9 T vW
        exact h1 }
  have cT:ZA (ZF (λvw:VQ p G×VQ p G=>lR vw.1 vw.2))≤K:=by rw[ZE];rintro _ ⟨⟨v,w⟩,rfl⟩;show ZC (lR v w)∈ZS (ZMod p) (ZF (λvw:Additive (VQ p G)×Additive (VQ p G)=>cD vw.1 vw.2));exact Z3 ⟨(ZC v,ZC w),rfl⟩
  rw[Yn]
  intro x _
  have hx:ZK x∈K:= cT (by rw[N8]; exact ZQ _)
  exact hx
noncomputable def r2 (p:ℕ) [Fact p.Prime] (G:Type u) [Group G]:ℕ:=WU (ZMod p) (Additive (WQ p G))
end Lin
end Frame0
section Frame
variable {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Group G] [Finite G]
lemma g8 {a b:ℕ} (hp2:2≤p) (h:p^a≤p^b):a≤b:=by by_contra hc;push_neg at hc;have h1:p^(b+1)≤p^a:=Zk (by omega) hc;have h2:0<p^b:=Xl (S8 _ (by omega));rw[Xq]at h1;nlinarith
lemma Bq (hG:IsPGroup p G):ZB (VQ p G)=p^ZP G:=by rw[yZ];exact oR hG
lemma Mx (hG:IsPGroup p G):WU (ZMod p) (Additive (VQ p G))=ZP G:=by have h1:=jq (p:=p) (bZ p G);rw[Bq hG]at h1;exact (Zj hp.out.two_le h1).symm
lemma abr :ZB (WQ p G)=p^r2 p G:=jq _
lemma yW:ZB (lcs G 1)=ZB (pN p G)*p^r2 p G:=by have h1:=Zq ((pN p G).subgroupOf (lcs G 1));have h2:=Z9 (XQ (j9 (G:=G) p)).toEquiv;have h3:((pN p G).subgroupOf (lcs G 1)).index =p^r2 p G:=(by rw[← abr (p:=p) (G:=G)];exact yP.symm);rw[h3,h2]at h1;exact h1.symm
lemma Dt:
    (bZ p (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))).comap
      (ZG ((lcs G 2).subgroupOf (lcs G 1)))=(pN p G).subgroupOf (lcs G 1):=by
 have hKN:(lcs G 2).subgroupOf (lcs G 1)≤(pN p G).subgroupOf (lcs G 1):=by intro a ha;rw[ZU]at ha⊢;exact dQ p ha
 apply le_antisymm
 · have h1:bZ p (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))≤
       ((pN p G).subgroupOf (lcs G 1)).map
         (ZG ((lcs G 2).subgroupOf (lcs G 1))):=by
     refine sup_le ?_ ?_
     · rw[ZE];rintro _ ⟨q,rfl⟩;obtain ⟨a,rfl⟩:=YP ((lcs G 2).subgroupOf (lcs G 1)) q;exact Zp.mpr ⟨a^p,l5 a,map_pow _ a p⟩
     · rw[Wa,YC];intro q1 _ q2 _;obtain ⟨a,rfl⟩:=YP ((lcs G 2).subgroupOf (lcs G 1)) q1;obtain ⟨b,rfl⟩:=YP ((lcs G 2).subgroupOf (lcs G 1)) q2;refine Zp.mpr ⟨⁅a,b⁆,?_,Yd _ a b⟩;exact lZ (Zv (ZQ a) (ZQ b))
   refine (Subgroup.comap_mono h1).trans ?_;rw[UN,Yc];exact sup_le YI hKN
 · intro a ha;rw[ZU]at ha;have h2:pN p G≤((bZ p (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))).comap (ZG ((lcs G 2).subgroupOf (lcs G 1)))).map (lcs G 1).subtype:=(by refine sup_le ?_ ?_;(· intro n hn;have hn1:n∈lcs G 1:=a9 (by norm_num) hn;refine Zp.mpr ⟨⟨n,hn1⟩,?_,rfl⟩;rw[Zd];have e:ZG ((lcs G 2).subgroupOf (lcs G 1)) ⟨n,hn1⟩=1:=(by rw[Yh,Yb,ZU];exact hn);rw[e];exact Ym _);· intro n hn;rintro _ ⟨g,rfl⟩;refine Zp.mpr ⟨g^p,?_,map_pow (lcs G 1).subtype g p⟩;rw[Zd,map_pow];exact f9 p _);obtain ⟨b,hb,hba⟩:=Zp.mp (h2 ha);have e:b=a:=Zn hba;rw[← e];exact hb
lemma nY (hG:IsPGroup p G):ZP (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))=r2 p G:=by have hQ:IsPGroup p (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1)):=(hG.to_subgroup (lcs G 1)).to_quotient _;have h1:(bZ p (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))).index =p^ZP (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1)):= oR hQ;have h2:((pN p G).subgroupOf (lcs G 1)).index =p^r2 p G:=(by rw[← yP,abr]);rw[← Dt,Ww _ (YP _),h1]at h2;exact Zj hp.out.two_le h2
lemma abM (hG:IsPGroup p G):lcs G 1≤frattini G:=by rw[eD hG, ← dG (G:=G)];exact YA
lemma NL (hG:IsPGroup p G) (H:Subgroup G):lcs G 1≤⁅H,H⁆⊔pN p G↔⁅H,H⁆⊔lcs G 2=lcs G 1:=by
 have O5:⁅H,H⁆≤lcs G 1:=XK le_top le_top;have h21:lcs G 2≤lcs G 1:=a9 (by norm_num);constructor;· intro h;refine le_antisymm (sup_le O5 h21) ?_;have hP:IsPGroup p (lcs G 1):=hG.to_subgroup (lcs G 1);have hS:lcs G 1≤((⁅H,H⁆⊔lcs G 2).subgroupOf (lcs G 1)⊔frattini (lcs G 1)).map (lcs G 1).subtype:=(by rw[eD hP];refine h.trans (sup_le ?_ (sup_le ?_ ?_));(· intro x hx;refine Zp.mpr ⟨⟨x,O5 hx⟩,ZL ?_,rfl⟩;rw[ZU];exact ZL hx);(· intro x hx;refine Zp.mpr ⟨⟨x,h21 hx⟩,ZL ?_,rfl⟩;rw[ZU];exact ZO hx);· intro x hx;rintro _ ⟨g,rfl⟩;exact Zp.mpr ⟨g^p,ZO (f9 p g),map_pow (lcs G 1).subtype g p⟩);have hL:(⁅H,H⁆⊔lcs G 2).subgroupOf (lcs G 1)⊔frattini (lcs G 1)=⊤:=(by rw[Yn];intro a _;obtain ⟨b,hb,hba⟩:=Zp.mp (hS a.2);have e:b=a:=Zn hba;rw[← e];exact hb);have hLt:(⁅H,H⁆⊔lcs G 2).subgroupOf (lcs G 1)=⊤:=(by have h3:=e8 (s:=(((⁅H,H⁆⊔lcs G 2).subgroupOf (lcs G 1):Subgroup (lcs G 1)):Set (lcs G 1))) (by rw[Uv]; exact hL);rwa[Uv]at h3);intro x hx;have cO:(⟨x,hx⟩:lcs G 1)∈(⁅H,H⁆⊔lcs G 2).subgroupOf (lcs G 1):=(by rw[hLt];exact ZQ _);exact ZU.mp cO
 · intro h
   calc lcs G 1=⁅H,H⁆⊔lcs G 2:=h.symm
     _≤⁅H,H⁆⊔pN p G:=UO (dQ p) _
lemma Et (T:Finset G):∃ x:ℕ→G,x '' ZI T.card=(T:Set G):=by refine ⟨λi=>if h:i<T.card then ((T.equivFin.symm ⟨i,h⟩:T):G) else 1,?_⟩;ext y;constructor;(· rintro ⟨i,hi,rfl⟩;have gJ:i<T.card:=hi;dsimp only;rw[dif_pos gJ];exact (T.equivFin.symm ⟨i,gJ⟩).2);· intro hy;have hj:=(T.equivFin ⟨y,hy⟩).2;refine ⟨(T.equivFin ⟨y,hy⟩:ℕ),hj,?_⟩;dsimp only;rw[dif_pos hj,Fin.eta,UZ]
lemma nV (H:Subgroup G):∃ x:ℕ→G,ZA (x '' ZI (ZP H))=H:=by
 classical
 obtain ⟨T,Kp,hTg⟩:=Sj H;have cZ:(T.image Y0).card=ZP H:=(by rw[XM T Subtype.val_injective,Kp]);obtain ⟨x,hx⟩:=Et (T.image Y0);refine ⟨x,?_⟩;rw[← cZ,hx];apply le_antisymm;(· rw[ZE];intro y hy;obtain ⟨z, -,rfl⟩:=X8.mp hy;exact z.2);· intro h hh;have h1:ZA (T:Set H)≤(ZA ((T.image Y0:Finset G):Set G)).comap H.subtype:=(by rw[ZE];intro z hz;exact ZD (Yt.mpr (UF Y0 hz)));have h2:(⟨h,hh⟩:H)∈ZA (T:Set H):=(by rw[hTg];exact ZQ _);exact h1 h2
lemma wA (v:ℕ→G) (t:ℕ):ZP (ZA (v '' ZI t))≤t:=by
 classical
 have e:v '' ZI t=(((ZT t).image v:Finset G):Set G):=(by rw[SJ,Finset.coe_range]);rw[R6 (congrArg ZA e)];exact (Subgroup.rank_closure_finset_le_card _).trans (Uz.trans (Xp t).le)
noncomputable def s1 (p:ℕ) (G:Type u) [Group G]:ℕ:=Yf p (lcs G 1).index
noncomputable def kH (p:ℕ) (G:Type u) [Group G] [Finite G]:ℕ:=s1 p G - ZP G
lemma o6 (hG:IsPGroup p G):(lcs G 1).index =p^s1 p G:=by obtain ⟨n,hn⟩:=IsPGroup.iff_card.mp hG;have hd:(lcs G 1).index∣p^n:=(by rw[← hn];exact Subgroup.index_dvd_card (lcs G 1));obtain ⟨k, -,hk⟩:=(Yr hp.out).mp hd;rw[s1,hk,Nat.log_pow hp.out.one_lt]
lemma aaJ (hG:IsPGroup p G):ZP G≤ s1 p G:=by have hd:(frattini G).index∣(lcs G 1).index:=Subgroup.index_dvd_of_le (abM hG);have hi:(frattini G).index =p^ZP G:=lJ hG;rw[hi,o6 hG]at hd;exact g8 hp.out.two_le (Nat.le_of_dvd (Xl (S8 _ hp.out.ne_zero)) hd)
lemma qB (hG:IsPGroup p G):(lcs G 1).index =p^(ZP G+kH p G):=by rw[o6 hG,kH,VN (aaJ hG)]
end Frame
end OMA.SimsLite
namespace OMA.SimsLite.Alt2
open Module
universe u
section Bridge
variable {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Group G]
def N5 (H:Subgroup G):AddSubgroup (Additive (VQ p G)) where
  carrier :={x | ∃ h∈H,ZC (b9 p G h)=x}
  add_mem':=by rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩;exact ⟨a*b,H.mul_mem ha hb,by rw[YN]; rfl⟩
  zero_mem':=⟨1,H.one_mem,by rw[WO]; rfl⟩
  neg_mem':=by rintro _ ⟨a,ha,rfl⟩;exact ⟨a⁻¹,H.inv_mem ha,by rw[WA]; rfl⟩
def abF (K:Subgroup G):AddSubgroup (Additive (WQ p G)) where
  carrier :={w | ∃ a:lcs G 1,(a:G)∈K∧ZC (jF p G a)=w}
  add_mem':=by rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩;exact ⟨a*b,K.mul_mem ha hb,by rw[YN]; rfl⟩
  zero_mem':=⟨1,K.one_mem,by rw[WO]; rfl⟩
  neg_mem':=by rintro _ ⟨a,ha,rfl⟩;exact ⟨a⁻¹,K.inv_mem ha,by rw[WA]; rfl⟩
def aaL (U:Submodule (ZMod p) (Additive (VQ p G))):Subgroup G where
  carrier :={g | ZC (b9 p G g)∈U}
  mul_mem':=by intro a b ha hb;show ZC (b9 p G (a*b))∈U;rw[YN];exact U.add_mem ha hb
  one_mem':=by show ZC (b9 p G 1)∈U;rw[WO];exact U.zero_mem
  inv_mem':=by intro a ha;show ZC (b9 p G a⁻¹)∈U;rw[WA];exact U.neg_mem ha
def aeW (S:Submodule (ZMod p) (Additive (WQ p G))):Subgroup G where
  carrier :={g | ∃ hg:g∈lcs G 1,ZC (jF p G ⟨g,hg⟩)∈S}
  mul_mem':=by rintro a b ⟨ha,hSa⟩ ⟨hb,hSb⟩;refine ⟨(lcs G 1).mul_mem ha hb,?_⟩;show ZC (jF p G (⟨a,ha⟩*⟨b,hb⟩))∈S;rw[YN];exact S.add_mem hSa hSb
  one_mem':=by refine ⟨(lcs G 1).one_mem,?_⟩;show ZC (jF p G 1)∈S;rw[WO];exact S.zero_mem
  inv_mem':=by rintro a ⟨ha,hSa⟩;refine ⟨(lcs G 1).inv_mem ha,?_⟩;show ZC (jF p G (⟨a,ha⟩⁻¹))∈S;rw[WA];exact S.neg_mem hSa
lemma yA {k:ℕ} (u:Fin k→G)
    (dC:lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔lcs G 2):
    jz (cD (p:=p) (G:=G))
      (ZS (ZMod p) (ZF (λi=>ZC (b9 p G (u i))))):=by
  set U:=ZS (ZMod p) (ZF (λi=>ZC (b9 p G (u i))))
  set S:=ZS (ZMod p) {w | ∃ x∈U,∃ y∈U,w= cD (p:=p) (G:=G) x y}
  have hHU:ZA (ZF u)≤aaL U:=by rw[ZE];rintro _ ⟨i,rfl⟩;exact Z3 ⟨i,rfl⟩
  have cT:⁅ZA (ZF u),ZA (ZF u)⁆⊔lcs G 2≤aeW S:=by refine sup_le ?_ ?_;(· rw[YC];intro g hg h hh;refine ⟨cI g h,?_⟩;show ZC (jF p G (cw g h))∈S;rw[← uY];exact Z3 ⟨ZC (b9 p G g),hHU hg,ZC (b9 p G h),hHU hh,rfl⟩);· rw[YC];have hg1:g∈lcs G 1:=(dQ p).trans (j9 p) hg;refine ⟨hg1,?_⟩;rw[qu (a:=⟨g,hg1⟩) (dQ p hg)];exact S.zero_mem
  show S=⊤
  rw[Yn]
  intro w _
  obtain ⟨a,ha⟩:=l7 (p:=p) (G:=G) (ZK w)
  obtain ⟨h,hS⟩:= cT (dC a.2)
  have e:w=ZC (jF p G a):=by rw[ha];rfl
  rw[e]
  exact hS
lemma zS [Finite G] (hG:IsPGroup p G) {d:ℕ} (v:Fin d→ Additive (VQ p G)) (hU:jz (cD (p:=p) (G:=G)) (ZS (ZMod p) (ZF v))):b8 G≤d:=by set U:=ZS (ZMod p) (ZF v);set x:Fin d→G:=(λi=>o3 (ZK (v i)));set H:=ZA (ZF x);set K:=⁅H,H⁆⊔pN p G;have hUP:U≤Tw p (N5 (p:=p) H):=(by rw[YJ];rintro _ ⟨i,rfl⟩;refine ⟨x i,ZD ⟨i,rfl⟩,?_⟩;show ZC (b9 p G (o3 (ZK (v i))))=v i;rw[y6];rfl);have hT:(⊤:Submodule (ZMod p) (Additive (WQ p G)))≤Tw p (abF (p:=p) K):=(by unfold jz at hU;rw[← hU,YJ];rintro _ ⟨a,ha,b,hb,rfl⟩;have vW:a∈N5 (p:=p) H:=hUP ha;have Jn:b∈N5 (p:=p) H:=hUP hb;obtain ⟨g,hg,rfl⟩:=vW;obtain ⟨h,hh,rfl⟩:=Jn;exact ⟨cw g h,ZL (Zv hg hh),(uY g h).symm⟩);have dC:lcs G 1≤K:=(by intro g hg;have hw:ZC (jF p G ⟨g,hg⟩)∈abF (p:=p) K:=hT XE;obtain ⟨a,haK,heq⟩:=hw;have afr :jF p G a=jF p G ⟨g,hg⟩:= congrArg ZK heq;have hk:(⟨g,hg⟩*a⁻¹:lcs G 1)∈(jF p G).ker :=(by rw[Zm,YN,WA, ← afr,mul_inv_cancel]);rw[EI,ZU]at hk;have kV:g*(a:G)⁻¹∈pN p G:=hk;have e:g=g*(a:G)⁻¹*a:=(by group);rw[e];exact K.mul_mem (ZO kV) haK);apply Wi;exact ⟨x,((NL hG H).1 dC).ge⟩
lemma t8:jz (cD (p:=p) (G:=G)) ⊤:=by
 have e :ZF (λvw:Additive (VQ p G)×Additive (VQ p G)=>cD vw.1 vw.2)=
     {w | ∃ x∈(⊤:Submodule (ZMod p) (Additive (VQ p G))),
       ∃ y∈(⊤:Submodule (ZMod p) (Additive (VQ p G))),w= cD (p:=p) (G:=G) x y}:=by
   ext w
   constructor
   · rintro ⟨⟨x,y⟩,rfl⟩;exact ⟨x,XE,y,XE,rfl⟩
   · rintro ⟨x, -,y, -,rfl⟩;exact ⟨(x,y),rfl⟩
 have h:=Q6 (p:=p) (G:=G);rw[e]at h;exact h
lemma LD [Finite G] (U:Submodule (ZMod p) (Additive (VQ p G))):∃ v:Fin (finrank (ZMod p) U)→ Additive (VQ p G),ZS (ZMod p) (ZF v)=U:=by have:Finite (VQ p G):=Zl _ cV;have:Finite (Additive (VQ p G)):=inferInstance;have:Finite U:=inferInstance;have:Yv (ZMod p) U:=inferInstance;let B:=WZ (ZMod p) U rfl;refine ⟨λi=> (B i:Additive (VQ p G)),?_⟩;have h:= congrArg (OH U.subtype) B.span_eq;rw[R5,SZ, ← Wh]at h;exact h
lemma w8 [Finite G] (hG:IsPGroup p G):x7 (cD (p:=p) (G:=G))=b8 G:=by
 apply le_antisymm
 · have d6:{k | ∃ u:Fin k→G,
       lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔
         lcs G 2}.Nonempty:=by
     let e:Fin (ZB G)→G:=(WI G).symm
     have he:ZF e=W5:=TK _
     refine ⟨ZB G,e,?_⟩
     rw[he,WJ]
     exact Wq
   obtain ⟨u,hu⟩:=Wt d6;have hg:=yA (p:=p) u hu;have h1:x7 (cD (p:=p) (G:=G))≤finrank (ZMod p) (ZS (ZMod p) (ZF (λi=>ZC (b9 p G (u i))))):=Wi ⟨_,rfl,hg⟩;have h2:finrank (ZMod p) (ZS (ZMod p) (ZF (λi=>ZC (b9 p G (u i)))))≤Zy (Fin (b8 G)):= finrank_range_le_card (λi=>ZC (b9 p G (u i)));rw[Z4]at h2;exact h1.trans h2
 · have qC:jz (cD (p:=p) (G:=G)) ⊤:=t8
   have d6:{d | ∃ U:Submodule (ZMod p) (Additive (VQ p G)),finrank (ZMod p) U=d∧
       jz (cD (p:=p) (G:=G)) U}.Nonempty:=⟨_,⊤,rfl,qC⟩
   obtain ⟨U,hU,hg⟩:=Wt d6;obtain ⟨v,hv⟩:=LD (p:=p) U;rw[← hv]at hg;have:=zS hG v hg;exact this.trans hU.le
lemma s6 [Finite G] (hG:IsPGroup p G) {r1 r2:ℕ}
    (bV:Basis (Fin r1) (ZMod p) (Additive (VQ p G)))
    (bW:Basis (Fin r2) (ZMod p) (Additive (WQ p G))):
    (∀ k,kN (g9 (cD (p:=p) (G:=G)) bV bW k))∧
      g4 (g9 (cD (p:=p) (G:=G)) bV bW) ⊤∧
      kP (g9 (cD (p:=p) (G:=G)) bV bW)=b8 G:=by
 refine ⟨Ls _ (λx =>FZ (p:=p) (G:=G) x) bV bW,?_,?_⟩
 · have qC:jz (cD (p:=p) (G:=G)) ⊤:=t8;exact t8
 · rw[KI,w8 hG]
lemma AQ [Finite G] (hG:IsPGroup p G):
    ∃ β:Fin (r2 p G)→Matrix (Fin (ZP G)) (Fin (ZP G)) (ZMod p),
      (∀ k,kN (β k))∧g4 β ⊤∧kP β=b8 G:=by
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yv (ZMod p) (Additive (VQ p G)):=inferInstance
 have:Finite (WQ p G):=Zl _ l7
 have:Finite (Additive (WQ p G)):=inferInstance
 have:Yv (ZMod p) (Additive (WQ p G)):=inferInstance
 let bV:=WZ (ZMod p) (Additive (VQ p G)) (Mx (p:=p) (G:=G) hG)
 let bW:=WZ (ZMod p) (Additive (WQ p G)) (rfl:finrank (ZMod p) (Additive (WQ p G))=r2 p G)
 exact ⟨_,s6 hG bV bW⟩
lemma J6 [Finite G] (hG:IsPGroup p G):b8 G≤ r2 p G+1∧r2 p G≤(b8 G).choose 2∧b8 G≤ZP G:=by obtain ⟨β,hA,hg,hs⟩:=AQ hG;refine ⟨?_,?_,?_⟩;(· rw[← hs];exact LI β hg);(· rw[← hs];exact Bc β hA hg);· rw[← hs];exact QX β hg
end Bridge
end OMA.SimsLite.Alt2
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section BrCount
lemma Kk {α β:Type*} [Finite β] (S:Set α) (f:α→β) (M:ℕ) (hM:∀ b,(S∩f ⁻¹' {b}).ncard≤M):S.ncard≤ZB β *M:=by
 classical
 have:=SD β;rcases S.finite_or_infinite with hS | hS
 · rw [Set.ncard_eq_toFinset_card S hS,W9 (f:= f) (t:=Zb) (by intro x _; simp)]
   calc ∑ b:β,(hS.toFinset.filter (λa=>f a=b)).card≤∑ _b:β,M:=by
         refine YS λb _=>?_
         have h1:((hS.toFinset.filter (λa=>f a=b):Finset α):Set α)=S∩f ⁻¹' {b}:=by ext a;simp
         rw[← Xy,h1]
         exact hM b
     _=ZB β *M:=by simp
 · rw[Set.ncard_eq_toFinset_card S hS,W9 (f:= f) (t:=Zb) (by intro x _; simp)];exact Z5 _
lemma j4 {α β:Type*} (S:Set α) (f:α→β) (M:ℕ) (hM:∀ b,(S∩f ⁻¹' {b}).ncard≤M):S.ncard≤(f '' S).ncard*M:=by
 classical
 rcases S.finite_or_infinite with hS | hS
 · rw [Set.ncard_eq_toFinset_card S hS,Finset.card_eq_sum_card_image f hS.toFinset];have r4:(f '' S).ncard=(hS.toFinset.image f).card:=(by rw[← Xy,SJ,Set.Finite.coe_toFinset]);rw[r4]
   calc ∑ b∈hS.toFinset.image f,(hS.toFinset.filter (λa=>f a=b)).card
       ≤∑ _b∈hS.toFinset.image f,M:=by refine YS (λb _=>?_);have h1:((hS.toFinset.filter (λa=>f a=b):Finset α):Set α)=S∩f ⁻¹' {b}:=(by ext a;simp);rw[← Xy,h1];exact hM b
     _=(hS.toFinset.image f).card*M:=by simp
 · rw[Set.ncard_eq_toFinset_card S hS,Finset.card_eq_sum_card_image f hS.toFinset];exact Z5 _
lemma jh {α β:Type*} [Finite β] (S:Set α) (f:α→β) (hf:WT f S):S.ncard≤ZB β:=by have h:=YL (t:=(W5:Set β)) f (λ_ _=>PZ _) hf;rwa[Set.ncard_univ]at h
lemma i8 {p a b:ℕ} (hp:1<p) (h:p^a≤p^b):a≤b:=by by_contra hc;push_neg at hc;have h1:p^(b+1)≤p^a:=Zk (by omega) hc;have h2:0<p^b:=Xl (S8 _ (by omega));rw[Xq]at h1;nlinarith
lemma vQ {p n a c:ℕ} (hp:p.Prime) (ha:a∣p^n) (hc:c∣p^n) (hac:a∣c) (d6:a≠c):p*a≤ c:=by obtain ⟨i, -,rfl⟩:=(Yr hp).1 ha;obtain ⟨j, -,rfl⟩:=(Yr hp).1 hc;have hij:i≤j:=(WS hp.one_lt).1 hac;have abi:i≠j:=(λh=>d6 (by rw[h]));rw[← Vh];exact Zk hp.pos (by omega)
lemma Lj {M N:Type*} [Group M] [Group N] [Finite M] {p s b:ℕ} (hp:p.Prime) (f:M→*N) (hM:ZB M=p^s) (hb:p^b≤ZB f.range):ZB f.ker≤p^(s - b):=by have h1:ZB f.ker*ZB f.range=p^s:=(by have e:=Z9 (QuotientGroup.quotientKerEquivRange f).toEquiv;rw[← e, ← hM];exact Zq f.ker);obtain ⟨k, -,hk⟩:=(Yr hp).1 (⟨_,h1.symm⟩:ZB f.ker∣p^s);obtain ⟨j, -,hj⟩:=(Yr hp).1 (⟨ZB f.ker,by rw[mul_comm]; exact h1.symm⟩:ZB f.range∣p^s);rw[hk,hj, ← XI]at h1;have hkj:k+j=s:=Zj hp.two_le h1;rw[hj]at hb;have hbj:b≤j:=i8 hp.one_lt hb;rw[hk];exact Zk hp.pos (by omega)
end BrCount
section BrSub
variable {L:Type*} [CommGroup L]
lemma tj [Finite L] (H K:Subgroup L):ZB ↥(H⊔K)≤ZB H*ZB K:=by rw[← W2];refine YV (λq:H×K=> (⟨(q.1:L)*q.2,VR q.1.2 q.2.2⟩:↥(H⊔K))) ?_;rintro ⟨x,hx⟩;obtain ⟨y,hy,z,hz,rfl⟩:=Pt.mp hx;exact ⟨(⟨y,hy⟩,⟨z,hz⟩),rfl⟩
end BrSub
section BrSubCount
lemma pZ {L:Type*} [Group L] [Finite L]:{H:Subgroup L | ZB H=1}.ncard≤1:=by
  have gT:{H:Subgroup L | ZB H=1}⊆{⊥}:=by intro H hH;exact Subgroup.eq_bot_of_card_eq H hH
  calc _≤({⊥}:Set (Subgroup L)).ncard:=YW gT (Set.finite_singleton _)
    _=1:=Set.ncard_singleton _
lemma pH {L:Type*} [Group L] [Finite L] {p e b:ℕ} (hp:p.Prime) (hL:ZB L=p^e) (hb:e<b):{H:Subgroup L | ZB H=p^b}.ncard=0:=by have he:{H:Subgroup L | ZB H=p^b}= ∅ :=(by ext H;simp only[UU,UR,iff_false];intro hH;have h:=YH H;rw[hH,hL]at h;have:=(WS hp.one_lt).1 h;omega);rw[he,Y8]
lemma Cz {p:ℕ} (hp:p.Prime) (e:ℕ):
    ∀ (L:Type u) [CommGroup L] [Finite L],ZB L=p^e→∀ b:ℕ,
      {H:Subgroup L | ZB H=p^b}.ncard≤p^(b*(e+1 - b)):=by
  haveI:=Fact.mk hp
  induction e with
  | zero=>
    intro L _ _ hL b
    rcases Yl b with rfl | hb
    · simpa using pZ (L:=L)
    · rw[pH hp hL hb];exact Z5 _
  | succ e ih=>
    intro L _ _ hL b
    rcases Yl b with rfl | Gw
    · simpa using pZ (L:=L)
    rcases Xc (e+1) b with hbe | hbe
    · rw[pH hp hL hbe];exact Z5 _
    obtain ⟨c,rfl⟩:∃ c,b= c+1:=⟨b - 1,by omega⟩
    obtain ⟨d,rfl⟩:∃ d,e= c+d:=⟨e - c,by omega⟩
    classical
    haveI:Finite (Subgroup L):=YM (λH:Subgroup L=> (H:Set L)) WR
    obtain ⟨M,hM⟩:=Sylow.exists_subgroup_card_pow_prime p (show p^(c+d)∣ZB L by rw[hL]; exact pow_dvd_pow p (Xd _))
    haveI:Finite (Subgroup M):=YM (λH:Subgroup M=> (H:Set M)) WR
    have hMi:M.index =p:=by have h:=Zq M;rw[hM,hL,Xq]at h;exact Xr (Y7 hp.pos _) h
    have ad3:M≠⊤:=by intro h;rw[h,Subgroup.index_top]at hMi;exact hp.one_lt.ne hMi
    obtain ⟨t,htM⟩:∃ t,t∉M:=by by_contra d6;push_neg at d6;exact ad3 (Yn.2 λx _=>d6 x)
    set S1:={H:Subgroup L | ZB H=p^(c+1)∧H≤M} with Qm
    set S2:={H:Subgroup L | ZB H=p^(c+1)∧¬ H≤M} with O6
    have oG:{H:Subgroup L | ZB H=p^(c+1)}=S1∪S2:=by ext H;simp only[Qm,O6,Set.mem_union,UU];tauto
    have h1:S1.ncard≤p^((c+1)*(c+d+1 - (c+1))):=by refine Wz ?_ (ih M hM (c+1));refine YL (λH=>H.subgroupOf M) ?_ ?_ (Zr _);(· rintro H ⟨hH,O4⟩;show ZB (H.subgroupOf M)=p^(c+1);rw[← hH];exact Z9 (XQ O4).toEquiv);· rintro H ⟨hH,O4⟩;have:=RB.1 he;rwa[inf_of_le_left O4,inf_of_le_left aeB]at this
    have aaf:∀ H∈S2,ZB ↥(M⊓H)=p^c:=by rintro H ⟨hH,O4⟩;have xB:M.relIndex H∣p:=hMi▸Subgroup.relIndex_dvd_index_of_normal (H:=M) (K:=H);have d6:M.relIndex H≠1:=(λh1=>O4 (Subgroup.relIndex_eq_one.1 h1));have nU:M.relIndex H=p:=((Nat.dvd_prime hp).1 xB).resolve_left d6;have l8:=Zq (M⊓H);have vP:=SP (inf_le_right:M⊓H≤H);rw[Subgroup.inf_relIndex_right (H:=M) (K:=H),nU]at vP;have hc3:=Zq H;rw[hH]at hc3;rw[← vP,hL]at l8;have hi:H.index≠0:=TZ;have e1:(ZB ↥(M⊓H)*p)*H.index =(p^c*p)*H.index:=(by rw[← Xq,hc3,hL, ← l8];ring);have e2:=YF (Xl hi) e1;exact YF hp.pos e2
    have n7:∀ H∈S2,∃ y,y∈H∧t⁻¹*y∈M:=by rintro H ⟨hH,O4⟩;have cT:M≤H⊔M:=YA;have d6:M≠H⊔M:=(λh=>O4 (Wq.trans h.symm.le));have afA:ZB M≠ZB ↥(H⊔M):=(λh=>d6 (YZ cT h.symm.le));have hp1:=vQ hp (n:= c+d+1) (by rw[← hL]; exact YH _) (by rw[← hL]; exact YH _) (W0 cT) afA;have qC:H⊔M=⊤:=(by refine YZ le_top ?_;rw[Yq,hL,Xq, ← hM,mul_comm];exact hp1);have ht:t∈H⊔M:=(by rw[qC];exact ZQ t);obtain ⟨y,hy,z,hz,hyz⟩:=Pt.1 ht;refine ⟨y,hy,?_⟩;have e:t⁻¹*y=z⁻¹:=(by rw[← hyz];group);rw[e];exact inv_mem hz
    let ch:Subgroup L→ L:=λH=>PH (λy=>y∈H∧t⁻¹*y∈M)
    have hch:∀ H∈S2,ch H∈H∧t⁻¹*ch H∈M:=λH hH=>RD (n7 H hH)
    let f:Subgroup L→ Subgroup M:=λH=> (M⊓H).subgroupOf M
    have oI:∀ a:Subgroup M,(S2∩f ⁻¹' {a}).ncard≤p^d:=by
     intro a;rcases (S2∩f ⁻¹' {a}).eq_empty_or_nonempty with (he | ⟨H0,hH0,afg⟩);(· rw[he,Y8];exact Z5 _);obtain ⟨K,hK⟩:∃ K:Subgroup L,K=M⊓H0:=⟨_,rfl⟩;have hKc:ZB K=p^c:=(by rw[hK];exact aaf H0 hH0);have hKM:K≤M:=(by rw[hK];exact inf_le_left);have hfK:∀ H∈S2∩f ⁻¹' {a},M⊓H=K:=(by rintro H ⟨-,hHa⟩;have e:f H= f H0:=(show f H=a from hHa).trans (show f H0=a from afg).symm;have e2:=RB.1 e;rw[inf_of_le_left inf_le_left,inf_of_le_left inf_le_left]at e2;rw[hK];exact e2);have QI:ZB ↥(M.map (ZG K))=p^d:=(by have e:=Subgroup.relIndex_ker (K:=M) (f:=ZG K);rw[Yc]at e;have vP:=SP hKM;rw[e,hMi]at vP;have l8:=Zq K;rw[hKc, ← vP,hL]at l8;have h3:p^c*(ZB ↥(M.map (ZG K))*p)=p^c*(p^d*p):=(by rw[l8];ring);exact YF hp.pos (Xr (Y7 hp.pos c) h3));let Φ:Subgroup L→ L⧸K:=(λH=> ((t⁻¹*ch H:L):L⧸K));have o4:∀ H∈S2∩f ⁻¹' {a},Φ H∈((M.map (ZG K):Subgroup (L⧸K)):Set (L⧸K)):=(by intro H hH;exact Zp.2 ⟨t⁻¹*ch H,(hch H hH.1).2,rfl⟩);have eW:WT Φ (S2∩f ⁻¹' {a}):=by intro H hH H' hH' hΦ;obtain ⟨hy1, -⟩:=hch H hH.1;obtain ⟨aeJ,ae6⟩:=hch H' hH'.1;have adz:ZB H=p^(c+1):=hH.1.1;have aai:ZB H'=p^(c+1):=hH'.1.1;have hKH:K≤H:=(by rw[← hfK H hH];exact inf_le_right);have aeG:K≤H':=(by rw[← hfK H' hH'];exact inf_le_right);have hq:(ch H)⁻¹*ch H'∈K:=(by have h0:=W6.1 hΦ;have e:(t⁻¹*ch H)⁻¹*(t⁻¹*ch H')=(ch H)⁻¹*ch H':=(by group);rwa[e]at h0);have hcH:ch H'∈H:=(by have e:ch H'= ch H*((ch H)⁻¹*ch H'):=(by group);rw[e];exact mul_mem hy1 (hKH hq));have aer :ch H'∉K:=(by intro hc;have hcM:ch H'∈M:=hKM hc;apply htM;have e:t= ch H'*(t⁻¹*ch H')⁻¹:=(by group);rw[e];exact mul_mem hcM (inv_mem ae6));obtain ⟨J,hJ⟩:∃ J:Subgroup L,J=K⊔YY (ch H'):=⟨_,rfl⟩;have hJH:J≤H:=(by rw[hJ];exact sup_le hKH (Uw.2 hcH));have afa:J≤H':=(by rw[hJ];exact sup_le aeG (Uw.2 aeJ));have hKJ:K≤J:=(by rw[hJ];exact Wq);have aeQ:ZB K≠ZB J:=(by intro h;have h':=YZ hKJ h.symm.le;apply aer;rw[h',hJ];exact ZO (Xn _));have hpJ:=vQ hp (n:= c+d+1) (by rw[← hL]; exact YH _) (by rw[← hL]; exact YH _) (W0 hKJ) aeQ;have aeT:J=H':=(by refine YZ afa ?_;rw[aai,Xq, ← hKc,mul_comm];exact hpJ);have aeY:H'≤H:=(by rw[← aeT];exact hJH);exact (YZ aeY (by rw[adz,aai])).symm
     calc (S2∩f ⁻¹' {a}).ncard
         ≤((M.map (ZG K):Subgroup (L⧸K)):Set (L⧸K)).ncard:=YL Φ o4 eW (Zr _)
       _=p^d:=by rw[← WB]; exact QI
    have r4:(f '' S2).ncard≤p^(c*(c+d+1 - c)):=by refine Wz (YW ?_ (Zr _)) (ih M hM c);rintro _ ⟨H,hH,rfl⟩;show ZB ((M⊓H).subgroupOf M)=p^c;rw[← aaf H hH];exact Z9 (XQ inf_le_left).toEquiv
    have h2:S2.ncard≤(f '' S2).ncard*p^d:=j4 S2 f _ oI
    have e1:c+d+1 - (c+1)=d:=by omega
    have e2:c+d+1 - c=d+1:=by omega
    have e3:c+d+1+1 - (c+1)=d+1:=by omega
    rw[e1]at h1
    rw[e2]at r4
    rw[e3,oG]
    calc (S1∪S2).ncard≤S1.ncard+S2.ncard:=SF _ _
      _≤p^((c+1)*d)+p^(c*(d+1))*p^d:=Nat.add_le_add h1 (h2.trans (Za _ r4))
      _≤p^(c*d+ c+d)+p^(c*d+ c+d):=by refine Nat.add_le_add (Zk hp.pos ?_) (VG ?_);(· rw[add_mul,Ws];omega);· rw[← XI];congr 1<;>ring
      _=2*p^(c*d+ c+d):=by ring
      _≤p*p^(c*d+ c+d):=Za _ hp.two_le
      _=p^((c+1)*(d+1)):=by rw[← Vh];congr 1;ring
end BrSubCount
section BrProp42
variable {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
lemma D3 {X:Type*} [Finite X] (T:Set X) (x0:X) (k4:x0∈T) (s:ℕ):{κ:Fin s→X | ∀ k,κ k∈T}.ncard≤T.ncard^s:=by
  classical
  let F:(Fin s→X)→(Fin s→T):=(λκ k=>if h:κ k∈T then ⟨κ k,h⟩ else ⟨x0,k4⟩);have eW:WT F {κ:Fin s→X | ∀ k,κ k∈T}:=by intro κ hκ κ' hκ' he;funext k;have CR:κ k∈T:=hκ k;have hk2:κ' k∈T:=hκ' k;have e:= congrArg Y0 (congrFun he k);have e1:((F κ k:T):X)=κ k:=(by show ((if h:κ k∈T then (⟨κ k,h⟩:T) else ⟨x0,k4⟩:T):X)=κ k;rw[dif_pos CR]);have e2:((F κ' k:T):X)=κ' k:=(by show ((if h:κ' k∈T then (⟨κ' k,h⟩:T) else ⟨x0,k4⟩:T):X)=κ' k;rw[dif_pos hk2]);rw[← e1, ← e2];exact e
  calc _≤ZB (Fin s→T):=jh _ F eW
    _=T.ncard^s:=by rw[Xz,Xx,WB]
lemma Ac [Finite L2] [Finite L3] {p s3 n b:ℕ} (hp:p.Prime) (jS:ZB L3=p^s3) (hb:b≤ s3) (y:Fin n→ L2) (hy:ZA (ZF y)=⊤):{φ:L2→*L3 | ZB φ.range≤p^b}.ncard≤p^(b*(n+s3+1 - b)):=by
  classical
  haveI:=Fact.mk hp;haveI:Finite (Subgroup L3):=YM (λH:Subgroup L3=> (H:Set L3)) WR;set S:={φ:L2→*L3 | ZB φ.range≤p^b} with aaD;have hext:∀ φ∈S,∃ K:Subgroup L3,ZB K=p^b∧φ.range≤K:=(by intro φ hφ;have hφ':ZB φ.range≤p^b:=hφ;obtain ⟨k, -,hk⟩:=(Yr hp).1 (show ZB φ.range∣p^s3 by rw[← jS]; exact YH _);rw[hk]at hφ';have hkb:k≤b:=i8 hp.one_lt hφ';exact Sylow.exists_subgroup_card_pow_prime_le p (show p^b∣ZB L3 by rw[jS]; exact pow_dvd_pow p hb) φ.range hk hkb);let f:(L2→*L3)→ Subgroup L3:=(λφ=>PH (λK:Subgroup L3=>ZB K=p^b∧φ.range≤K));have hf:∀ φ∈S,ZB (f φ)=p^b∧φ.range≤f φ:=λφ hφ=>RD (hext φ hφ)
  have hM:∀ K:Subgroup L3,(S∩f ⁻¹' {K}).ncard≤(p^b)^n:=by
   intro K;rcases (S∩f ⁻¹' {K}).eq_empty_or_nonempty with (he | ⟨φ0,hφ0S,hφ0K⟩);· rw[he,Y8];exact Z5 _
   · have hK:ZB K=p^b:=(by have h0:=(hf φ0 hφ0S).1;rwa[show f φ0=K from hφ0K]at h0);have cO:∀ φ∈S∩f ⁻¹' {K},∀ i,φ (y i)∈K:=by rintro φ ⟨hφS,hφK⟩ i;have hφK':f φ=K:=hφK;rw[← hφK'];exact (hf φ hφS).2 ⟨y i,rfl⟩
     let F:(L2→*L3)→(Fin n→K):=λφ i=>
       if h:φ (y i)∈K then ⟨φ (y i),h⟩ else 1
     have eW:WT F (S∩f ⁻¹' {K}):=by intro φ hφ ψ hψ afh;apply XZ hy;rintro _ ⟨i,rfl⟩;have h1:= congrFun afh i;have h2:((F φ i:K):L3)=φ (y i):=(by show ((if h:φ (y i)∈K then (⟨φ (y i),h⟩:K) else 1:K):L3)=φ (y i);rw[dif_pos (cO φ hφ i)]);have h3:((F ψ i:K):L3)=ψ (y i):=(by show ((if h:ψ (y i)∈K then (⟨ψ (y i),h⟩:K) else 1:K):L3)=ψ (y i);rw[dif_pos (cO ψ hψ i)]);rw[← h2, ← h3,h1]
     calc (S∩f ⁻¹' {K}).ncard≤ZB (Fin n→K):=jh _ F eW
       _=ZB K^n:=by rw[Xz,Xx]
       _=(p^b)^n:=by rw[hK]
  have r4:(f '' S).ncard≤p^(b*(s3+1 - b)):=by refine Wz (YW ?_ (Zr _)) (Cz hp s3 L3 jS b);rintro _ ⟨φ,hφ,rfl⟩;exact (hf φ hφ).1
  calc S.ncard≤(f '' S).ncard*(p^b)^n:=j4 S f _ hM
    _≤p^(b*(s3+1 - b))*(p^b)^n:=Za _ r4
    _=p^(b*(n+s3+1 - b)):=by rw[← WP, ← XI];congr 1;obtain ⟨d,rfl⟩:∃ d,s3=b+d:=⟨s3 - b,by omega⟩;rw[show b+d+1 - b=d+1 by omega,show n+(b+d)+1 - b=n+d+1 by omega];ring
lemma abO [Finite L2] [Finite L3] {p s3 n b:ℕ} (hp:p.Prime)
    (jS:ZB L3=p^s3) (hb:b≤ s3) (y:Fin n→ L2)
    (hy:ZA (ZF y)=⊤) (s:ℕ):
    {κ :Fin s→(L2→*L3) | ∀ k,ZB (κ k).range≤p^b}.ncard≤
      p^(s*(b*(n+s3+1 - b))):=by
  haveI:Finite (L2→*L3):=YM (λf:L2→*L3=> (f:L2→ L3)) Yx
  have h1:(1:L2→*L3)∈{φ:L2→*L3 | ZB φ.range≤p^b}:=by show ZB (1:L2→*L3).range≤p^b;rw[MonoidHom.range_one,VA];exact Nat.one_le_pow _ _ hp.pos
  calc _ ≤{φ:L2→*L3 | ZB φ.range≤p^b}.ncard^s:=
        D3 {φ:L2→*L3 | ZB φ.range≤p^b} 1 h1 s
    _≤(p^(b*(n+s3+1 - b)))^s:=XX (Ac hp jS hb y hy) s
    _=p^(s*(b*(n+s3+1 - b))):=by rw[← WP,mul_comm]
end BrProp42
section BrBracket
variable {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
abbrev iw (β:L1→*L1→*L2):Prop:=∀ x,β x x =1
abbrev f6 (β1:L1→*L1→*L2) (β2:L2→*L1→*L3):Prop:=∀ x y z,β2 (β1 x y) z*β2 (β1 y z) x*β2 (β1 z x) y=1
lemma iJ {β:L1→*L1→*L2} (hA:iw β) (x y:L1):β y x =(β x y)⁻¹:=by have h:=hA (x*y);simp only[YN,XF,hA x,hA y,Ws,Uj]at h;exact TE h
lemma n5 (β:L1→*L1→*L2) (x y:L1) (n:ℕ):β (x^n) y=(β x y)^n:=by have h:=map_pow (β.flip y) x n;simpa[YG] using h
lemma KO (C:Subgroup L1) {β1 β1':L1→*L1→*L2} {β2 β2':L2→*L1→*L3} (hA:iw β1) (C4:iw β1') (hJ:f6 β1 β2) (hJ':f6 β1' β2') (d5:ZA {w | ∃ u∈C,∃ v∈C,β1 u v=w}=⊤) (h1:∀ x,∀ u∈C,β1 x u=β1' x u) (h2:∀ z,∀ u∈C,β2 z u=β2' z u):β2=β2':=by have key:∀ w∈{w | ∃ u∈C,∃ v∈C,β1 u v=w},β2 w=β2' w:=(by rintro _ ⟨u,hu,v,hv,rfl⟩;ext x;have e1:=hJ u v x;have e2:=hJ' u v x;have a1:β1 v x =β1' v x:=(by rw[iJ hA x v,iJ C4 x v,h1 x v hv]);have a2:β2 (β1 v x) u=β2' (β1' v x) u:=(by rw[a1,h2 _ u hu]);have a3:β2 (β1 x u) v=β2' (β1' x u) v:=(by rw[h1 x u hu,h2 _ v hv]);have a4:β1' u v=β1 u v:=(h1 u v hv).symm;rw[a2,a3]at e1;rw[a4]at e2;exact Wb (Wb (e1.trans e2.symm)));exact XZ d5 key
lemma GW (C:Subgroup L1) {κ:L2→*L1→*L3} {β β0:L1→*L1→*L2} {β2 β20:L2→*L1→*L3} (hA:iw β) (CS:iw β0) (hJ:f6 β β2) (hJ0:f6 β0 β20) (d5:ZA {w | ∃ u∈C,∃ v∈C,β u v=w}=⊤) (hκ:∀ z,∀ u∈C,β2 z u=κ z u) (hκ0:∀ z,∀ u∈C,β20 z u=κ z u) (Nr :∀ x,∀ u∈C,β x u=β0 x u) {h:L1} (hh:h∈C) (x y:L1):κ (β x y) h=κ (β0 x y) h:=by have h22:β2=β20:=KO C hA CS hJ hJ0 d5 Nr (λz u hu=> (hκ z u hu).trans (hκ0 z u hu).symm);have e1:=hJ x y h;have e2:=hJ0 x y h;have b1:β y h=β0 y h:=Nr y h hh;have b2:β h x =β0 h x:=(by rw[iJ hA x h,iJ CS x h,Nr x h hh]);rw[b1,b2,h22]at e1;rw[← hκ _ h hh, ← hκ0 _ h hh,h22];exact Wb (Wb (e1.trans e2.symm))
lemma MU {ι:Type*} {g:ι→ L1} (hg:ZA (ZF g)=⊤) {Cidx:Set ι} {β β':L1→*L1→*L2} (hA:iw β) (C4:iw β') (Pc:Finset (ι×ι)) (CJ:∀ i,∀ j∈Cidx,i=j∨(i,j)∈Pc∨(j,i)∈Pc) (hP:∀ q∈Pc,β (g q.1) (g q.2)=β' (g q.1) (g q.2)):∀ x,∀ u∈ZA (g '' Cidx),β x u=β' x u:=by have d5:∀ j∈Cidx,β.flip (g j)=β'.flip (g j):=(by intro j hj;apply XZ hg;rintro _ ⟨i,rfl⟩;simp only[YG];rcases CJ i j hj with (rfl | h | h);(· exact (hA _).trans (C4 _).symm);(· exact hP _ h);· exact hP _ h);intro x u hu;have cT:ZA (g '' Cidx)≤(β x).eqLocus (β' x):=(by rw[ZE];rintro _ ⟨j,hj,rfl⟩;show β x (g j)=β' x (g j);have:= congrArg (λφ:L1→*L2=>φ x) (d5 j hj);simpa[YG] using this);exact cT hu
lemma Ju {ι:Type*} {g:ι→ L1} (hg:ZA (ZF g)=⊤) {Cidx:Set ι} {β β':L1→*L1→*L2} (hA:iw β) (C4:iw β') (Po:Finset (ι×ι)) (Cv:∀ i j,i∉Cidx→j∉Cidx→i=j∨(i,j)∈Po∨(j,i)∈Po) (hC:∀ x,∀ u∈ZA (g '' Cidx),β x u=β' x u) (FN:∀ q∈Po,β (g q.1) (g q.2)=β' (g q.1) (g q.2)):β=β':=by have hgi:∀ i,β (g i)=β' (g i):=(by intro i;apply XZ hg;rintro _ ⟨j,rfl⟩;by_cases hj:j∈Cidx;(· exact hC _ _ (ZD ⟨j,hj,rfl⟩));· by_cases hi:i∈Cidx;(· rw[iJ hA (g j) (g i),iJ C4 (g j) (g i),hC _ _ (ZD ⟨i,hi,rfl⟩)]);· rw[iJ hA (g j) (g i),iJ C4 (g j) (g i),hC _ _ (ZD ⟨i,hi,rfl⟩)];(· exact (hA _).trans (C4 _).symm);(· exact FN _ h);· exact FN _ h);apply XZ hg;rintro _ ⟨i,rfl⟩;exact hgi i
lemma Q8 {L:Type*} [Group L] {K:Subgroup L} {x:L} [Decidable (x∈K)] (h:x∈K):((if hp:x∈K then (⟨x,hp⟩:K) else 1:K):L)=x:=by rw[dif_pos h]
lemma ME [Finite L2] {ι:Type*} [DecidableEq ι] (g:ι→ L1)
    (hg:ZA (ZF g)=⊤) (Cidx:Set ι) (κ:L2→*L1→*L3) {h:L1}
    (hh:h∈ZA (g '' Cidx)) (Pc Po D:Finset (ι×ι))
    (CJ:∀ i,∀ j∈Cidx,i=j∨(i,j)∈Pc∨(j,i)∈Pc)
    (Cv:∀ i j,i∉Cidx→j∉Cidx→i=j∨(i,j)∈Po∨(j,i)∈Po)
    (v:ι×ι→ L2):
    {β1 : L1→*L1→*L2 | iw β1∧
        ZA {w | ∃ u∈ZA (g '' Cidx),
          ∃ u'∈ZA (g '' Cidx),β1 u u'=w}=⊤∧
        (∃ β2:L2→*L1→*L3,(∀ z,∀ u∈ZA (g '' Cidx),β2 z u=κ z u)∧f6 β1 β2)∧
        ∀ q∈D,β1 (g q.1) (g q.2)=v q}.ncard≤
      ZB L2^(Pc \ D).card*ZB (κ.flip h).ker^Po.card:=by
  classical
  set C:=ZA (g '' Cidx) with acT
  set S :={β1:L1→*L1→*L2 | iw β1∧
        ZA {w | ∃ u∈C,∃ u'∈C,β1 u u'=w}=⊤∧
        (∃ β2:L2→*L1→*L3,(∀ z,∀ u∈C,β2 z u=κ z u)∧f6 β1 β2)∧
        ∀ q∈D,β1 (g q.1) (g q.2)=v q} with aaD
  let fc:(L1→*L1→*L2)→(↥(Pc \ D)→ L2):=λβ q=>β (g q.1.1) (g q.1.2)
  have oI : ∀ a,(S∩fc ⁻¹' {a}).ncard≤ZB (κ.flip h).ker^Po.card:=by
   intro a;rcases (S∩fc ⁻¹' {a}).eq_empty_or_nonempty with (he | ⟨β0,hβ0S,hβ0a⟩);· rw[he,Y8];exact Z5 _
   · obtain ⟨CS, -,⟨β20,hκ0,hJ0⟩,hD0⟩:=hβ0S;have hβ0a':fc β0=a:=hβ0a;have Jp:∀ β∈S∩fc ⁻¹' {a},∀ x,∀ u∈C,β x u=β0 x u:=(by rintro β ⟨⟨hA, -, -,hD⟩,hβa⟩;have hβa':fc β=a:=hβa;apply MU hg hA CS Pc CJ;intro q hq;by_cases hqD:q∈D;(· rw[hD q hqD,hD0 q hqD]);· rw[hD q hqD,hD0 q hqD];exact congrFun (hβa'.trans hβ0a'.symm) ⟨q,hq'⟩);have kC:∀ β∈S∩fc ⁻¹' {a},∀ x y,β x y/β0 x y∈(κ.flip h).ker :=by intro β hβ x y;obtain ⟨⟨hA,d5,⟨β2,hκ,hJ⟩, -⟩, -⟩:=id hβ;rw[Zm,map_div,YG,YG,GW C hA CS hJ hJ0 d5 hκ hκ0 (Jp β hβ) hh x y,div_self']
     let F:(L1→*L1→*L2)→(↥Po→(κ.flip h).ker):=λβ q=>
       if hq:β (g q.1.1) (g q.1.2)/β0 (g q.1.1) (g q.1.2)∈(κ.flip h).ker then
         ⟨_,hq⟩ else 1
     have hv:∀ β∈S∩fc ⁻¹' {a},∀ q:↥Po,((F β q:(κ.flip h).ker):L2)=β (g q.1.1) (g q.1.2)/β0 (g q.1.1) (g q.1.2):=(by intro β hβ q;exact Q8 (kC β hβ _ _));have eW:WT F (S∩fc ⁻¹' {a}):=by intro β hβ β' hβ' hF;have hpo:∀ q∈Po,β (g q.1) (g q.2)=β' (g q.1) (g q.2):=(by intro q hq;have e:= congrArg Y0 (congrFun hF ⟨q,hq⟩);rw[hv β hβ ⟨q,hq⟩,hv β' hβ' ⟨q,hq⟩]at e;exact div_left_inj.mp e);obtain ⟨⟨hA, -⟩, -⟩:=id hβ;obtain ⟨⟨C4, -⟩, -⟩:=id hβ';exact Ju hg hA C4 Po Cv (λx u hu=> (Jp β hβ x u hu).trans (Jp β' hβ' x u hu).symm) hpo
     calc (S∩fc ⁻¹' {a}).ncard≤ZB (↥Po→(κ.flip h).ker):=
           jh _ F eW
       _=ZB (κ.flip h).ker^Po.card:=by rw[Xz,YD (α:=↥Po),Wd]
  calc S.ncard≤ZB (↥(Pc \ D)→ L2)*ZB (κ.flip h).ker^Po.card:=
        Kk S fc _ oI
    _=ZB L2^(Pc \ D).card*ZB (κ.flip h).ker^Po.card:=by rw[Xz,YD (α:=↥(Pc \ D)),Wd]
lemma abx [Finite L2] {ι:Type*} [DecidableEq ι] {p s2 b:ℕ} (hp:p.Prime)
    (lX:ZB L2=p^s2) (g:ι→ L1)
    (hg:ZA (ZF g)=⊤) (Cidx:Set ι) (κ:L2→*L1→*L3) {h:L1}
    (hh:h∈ZA (g '' Cidx)) (hb:p^b≤ZB (κ.flip h).range)
    (Pc Po D:Finset (ι×ι))
    (CJ:∀ i,∀ j∈Cidx,i=j∨(i,j)∈Pc∨(j,i)∈Pc)
    (Cv:∀ i j,i∉Cidx→j∉Cidx→i=j∨(i,j)∈Po∨(j,i)∈Po)
    (v:ι×ι→ L2):
    {β1 : L1→*L1→*L2 | iw β1∧
        ZA {w | ∃ u∈ZA (g '' Cidx),
          ∃ u'∈ZA (g '' Cidx),β1 u u'=w}=⊤∧
        (∃ β2:L2→*L1→*L3,(∀ z,∀ u∈ZA (g '' Cidx),β2 z u=κ z u)∧f6 β1 β2)∧
        ∀ q∈D,β1 (g q.1) (g q.2)=v q}.ncard≤
      p^(s2*(Pc \ D).card+(s2 - b)*Po.card):=by
  refine Wz (ME g hg Cidx κ hh Pc Po D CJ Cv v) ?_
  rw[lX,XI,WP,WP]
  exact Vq _ (XX (Lj hp _ lX hb) _)
lemma v6 (s:ℕ):∀ r :ℕ,
    ((ZT r×ˢ ZT r).filter (λq:ℕ×ℕ=>q.1<q.2∧s≤q.1)).card=(r - s).choose 2
  | 0=>by simp
  | r + 1 =>by
    classical
    have oG:(ZT (r+1)×ˢ ZT (r+1)).filter
          (λq:ℕ×ℕ=>q.1<q.2∧s≤q.1)=
        (ZT r×ˢ ZT r).filter (λq:ℕ×ℕ=>q.1<q.2∧s≤q.1)∪
          (Pw s r).image (λi=> (i,r)):=by
      ext ⟨i,j⟩
      simp only[ZJ,XN,Zz,Finset.mem_union,X8,Oa,SI.injEq]
      constructor
      · rintro ⟨⟨hi,hj⟩,hij,hsi⟩;by_cases ko:j< r;(· exact XD ⟨⟨by omega,ko⟩,hij,hsi⟩);· exact XD ⟨⟨by omega,ko⟩,hij,hsi⟩
      · rintro (⟨⟨hi,hj⟩,hij,hsi⟩ | ⟨a,⟨hsa,har⟩,rfl,rfl⟩);(· exact ⟨⟨by omega,by omega⟩,hij,hsi⟩);· exact ⟨⟨by omega,by omega⟩,hij,hsi⟩
    have Cn:Disjoint ((ZT r×ˢ ZT r).filter (λq:ℕ×ℕ=>q.1<q.2∧s≤q.1)) ((Pw s r).image (λi=> (i,r))):=(by rw[PI];rintro ⟨i,j⟩ h1 h2;simp only[ZJ,XN,Zz,X8,Oa,SI.injEq]at h1 h2;obtain ⟨a, -, -,hj⟩:=h2;omega);have eW:Zw (λi:ℕ=> (i,r)):=(λa b h=> (SI.inj h).1);have hu:=Finset.card_union_add_card_inter ((ZT r×ˢ ZT r).filter (λq:ℕ×ℕ=>q.1<q.2∧s≤q.1)) ((Pw s r).image (λi=> (i,r)));rw[Finset.disjoint_iff_inter_eq_empty.1 Cn,OE,add_zero]at hu;rw[oG,hu,v6 s r,XM _ eW,Nat.card_Ico];rcases Xc r s with (h | h);(· rw[show r - s=0 by omega,show r+1 - s=0 by omega,SU]);· rw[show r - s=0 by omega,show r+1 - s=0 by omega,SU]
lemma kv (r s:ℕ):
    ((Zb:Finset (Fin r×Fin r)).filter
      (λq=>q.1<q.2∧¬ (q.1:ℕ)<s)).card=(r - s).choose 2:=by
  classical
  rw[← v6 s r]
  have eW:Zw (λq:Fin r×Fin r=> ((q.1:ℕ),(q.2:ℕ))):=by intro q1 q2 h;simp only[SI.injEq]at h;exact Vw (YQ h.1) (YQ h.2)
  rw[← XM _ eW]
  congr 1
  ext ⟨i,j⟩
  simp only[X8,ZJ,Ze,true_and,XN,Zz,SI.injEq]
  constructor
  · rintro ⟨q,⟨h1,h2⟩,rfl,rfl⟩;exact ⟨⟨q.1.2,q.2.2⟩,h1,not_lt.1 h2⟩
  · rintro ⟨⟨hi,hj⟩,hij,hsi⟩;exact ⟨(⟨i,hi⟩,⟨j,hj⟩),⟨hij,not_lt.2 hsi⟩,rfl,rfl⟩
lemma ML [Finite L2] {p r s s2 b:ℕ} (hp:p.Prime)
    (lX:ZB L2=p^s2) (g:Fin r→ L1)
    (hg:ZA (ZF g)=⊤) (κ:L2→*L1→*L3) {h:L1}
    (hh:h∈ZA (g '' {j | (j:ℕ)<s}))
    (hb:p^b≤ZB (κ.flip h).range) (D:Finset (Fin r×Fin r))
    (hD:∀ q∈D,q.1<q.2∧(q.1:ℕ)<s) (v:Fin r×Fin r→ L2):
    {β1 : L1→*L1→*L2 | iw β1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β1 u u'=w}=⊤∧
        (∃ β2:L2→*L1→*L3,(∀ z,∀ u∈ZA (g '' {j | (j:ℕ)<s}),β2 z u=κ z u)∧f6 β1 β2)∧
        ∀ q∈D,β1 (g q.1) (g q.2)=v q}.ncard≤
      p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=by
  classical
  set T:=(Zb:Finset (Fin r×Fin r)).filter (λq=>q.1<q.2) with q9
  set Pc:=T.filter (λq=> (q.1:ℕ)<s) with DA
  set Po:=T.filter (λq=> ¬ (q.1:ℕ)<s) with Jy
  have CJ:∀ i,∀ j∈{j:Fin r | (j:ℕ)<s},i=j∨(i,j)∈Pc∨(j,i)∈Pc:=by intro i j hj;have nI:(j:ℕ)<s:=hj;rcases UC i j with (hij | hij | hij);(· refine XU (XD ?_);rw[DA,q9,ZJ,ZJ];exact ⟨⟨Ze _,hij⟩,Nat.lt_trans (show (i:ℕ)<j from hij) nI⟩);(· exact XD hij);· refine XU (XU ?_);rw[DA,q9,ZJ,ZJ];exact ⟨⟨Ze _,hij⟩,nI⟩
  have Cv:∀ i j,i∉{j:Fin r | (j:ℕ)<s}→j∉{j:Fin r | (j:ℕ)<s}→i=j∨(i,j)∈Po∨(j,i)∈Po:=by intro i j hi hj;have gJ:¬ (i:ℕ)<s:=hi;have nI:¬ (j:ℕ)<s:=hj;rcases UC i j with (hij | hij | hij);(· refine XU (XD ?_);rw[Jy,q9,ZJ,ZJ];exact ⟨⟨Ze _,hij⟩,gJ⟩);(· exact XD hij);· refine XU (XU ?_);rw[Jy,q9,ZJ,ZJ];exact ⟨⟨Ze _,hij⟩,nI⟩
  have main:=abx hp lX g hg {j:Fin r | (j:ℕ)<s} κ hh hb Pc Po D CJ Cv v
  refine Wz main (Zk hp.pos ?_)
  have Kp:T.card=r.choose 2:=by have h0:=kv r 0;rw[Um]at h0;rw[← h0,q9];congr 1;ext q;simp
  have hT:Pc.card+Po.card=r.choose 2:=by rw[DA,Jy,U5,Kp]
  have FN:Po.card=(r - s).choose 2:=by rw[← kv r s,Jy,q9];congr 1;ext q;simp
  have aav:D⊆Pc:=by intro q hq;rw[DA,q9,ZJ,ZJ];exact ⟨⟨Ze _,(hD q hq).1⟩,(hD q hq).2⟩
  have hsd:(Pc \ D).card+D.card=Pc.card:=Xg aav
  have wS:ZB (κ.flip h).range≤ZB L2:=YV _ (κ.flip h).rangeRestrict_surjective
  have L7:b≤ s2:=i8 hp.one_lt (hb.trans (wS.trans lX.le))
  have key:∀ a o b c:ℕ,(b+ c)*a+ c* o≤(a+ o)*(b+ c) - o*b:=by intro a o b c;have e:(a+ o)*(b+ c)= o*b+((b+ c)*a+ c* o):=(by ring);rw[e,Yj]
  have e1:r.choose 2 - D.card=(Pc \ D).card+Po.card:=by omega
  rw[e1, ← FN]
  obtain ⟨c,hc⟩:∃ c,s2=b+ c:=⟨s2 - b,by omega⟩
  rw[hc,Yj]
  exact key _ _ _ _
lemma ada [Finite L1] [Finite L2] [Finite L3] {p r s s2 s3 n b:ℕ} (hp:p.Prime)
    (kT:s≤ r) (lX:ZB L2=p^s2) (jS:ZB L3=p^s3) (y:Fin n→ L2)
    (hy:ZA (ZF y)=⊤) (g:Fin r→ L1)
    (hg:ZA (ZF g)=⊤) (D:Finset (Fin r×Fin r))
    (hD:∀ q∈D,q.1<q.2∧(q.1:ℕ)<s) (v:Fin r×Fin r→ L2):
    {β : (L1→*L1→*L2)×(L2→*L1→*L3) | iw β.1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
        f6 β.1 β.2∧
        (∀ j:Fin r,(j:ℕ)<s→ZB (β.2.flip (g j)).range≤p^b)∧
        (∃ h∈ZA (g '' {j | (j:ℕ)<s}),p^b≤ZB (β.2.flip h).range)∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q}.ncard≤
      p ^(s*(b*(n+s3+1 - b)))*
        p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=by
  classical
  haveI:Finite (L2→*L3):=YM (λf:L2→*L3=> (f:L2→ L3)) Yx
  haveI:Finite (L1→*L2):=YM (λf:L1→*L2=> (f:L1→ L2)) Yx
  haveI:Finite (L1→*L1→*L2):=YM (λf:L1→*L1→*L2=> (f:L1→(L1→*L2))) Yx
  set C:=ZA (g '' {j | (j:ℕ)<s}) with acT
  let c:Fin s→ L1:=λk=>g (Rg kT k)
  set BR :={β:(L1→*L1→*L2)×(L2→*L1→*L3) | iw β.1∧
        ZA {w | ∃ u∈C,∃ u'∈C,β.1 u u'=w}=⊤∧
        f6 β.1 β.2∧
        (∀ j:Fin r,(j:ℕ)<s→ZB (β.2.flip (g j)).range≤p^b)∧
        (∃ h∈C,p^b≤ZB (β.2.flip h).range)∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q} with hBR
  rcases BR.eq_empty_or_nonempty with hBe | ⟨β1,hβ1⟩
  · rw[hBe,Y8];exact Z5 _
  have afv:b≤ s3:=by obtain ⟨-, -, -, -,⟨h1, -,vh⟩, -⟩:=id hβ1;have hr :ZB (β1.2.flip h1).range≤ZB L3:=SX (H:=(β1.2.flip h1).range);exact i8 hp.one_lt (vh.trans (hr.trans jS.le))
  let ρ:(L1→*L1→*L2)×(L2→*L1→*L3)→(Fin s→(L2→*L3)):=λβ k=>β.2.flip (c k)
  have r4:(ρ '' BR).ncard≤p^(s*(b*(n+s3+1 - b))):=by refine Wz (YW ?_ (Zr _)) (abO hp jS afv y hy s (b:=b));rintro _ ⟨β,hβ,rfl⟩ k;obtain ⟨-, -, -,ae_, -⟩:=id hβ;exact ae_ (Rg kT k) (by simp)
  have oI : ∀ a,(BR∩ρ ⁻¹' {a}).ncard≤p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=by
   intro a;rcases (BR∩ρ ⁻¹' {a}).eq_empty_or_nonempty with (he | ⟨β0,hβ0,hβ0a⟩);· rw[he,Y8];exact Z5 _
   · obtain ⟨-, -, -, -,⟨h0,hh0,Gw⟩, -⟩:=id hβ0;have hβ0a':ρ β0=a:=hβ0a;have hsl:∀ β∈BR∩ρ ⁻¹' {a},∀ z,∀ u∈C,β.2 z u=β0.2 z u:=by rintro β ⟨-,hβa⟩ z u hu;have hβa':ρ β=a:=hβa;have d5:∀ j:Fin r,(j:ℕ)<s→β.2.flip (g j)=β0.2.flip (g j):=(by intro j hj;have e:= congrFun (hβa'.trans hβ0a'.symm) ⟨(j:ℕ),hj⟩;change β.2.flip (c ⟨(j:ℕ),hj⟩)=β0.2.flip (c ⟨(j:ℕ),hj⟩) at e;have e2:c ⟨(j:ℕ),hj⟩=g j:= congrArg g (YQ rfl);rw[e2]at e;exact e);have cT:C≤(β.2 z).eqLocus (β0.2 z):=(by rw[acT,ZE];rintro _ ⟨j,hj,rfl⟩;show β.2 z (g j)=β0.2 z (g j);have:= congrArg (λφ:L2→*L3=>φ z) (d5 j hj);simpa[YG] using this);exact cT hu
     let S43:Set (L1→*L1→*L2):={β1 | iw β1∧
       ZA {w | ∃ u∈C,∃ u'∈C,β1 u u'=w}=⊤∧
       (∃ β2:L2→*L1→*L3,(∀ z,∀ u∈C,β2 z u=β0.2 z u)∧f6 β1 β2)∧
       ∀ q∈D,β1 (g q.1) (g q.2)=v q}
     have o4:∀ β∈BR∩ρ ⁻¹' {a},Ve β∈S43:=(by intro β hβ;obtain ⟨⟨hA,d5,hJ, -, -,hDv⟩, -⟩:=id hβ;exact ⟨hA,d5,⟨β.2,hsl β hβ,hJ⟩,hDv⟩);have eW:WT Ve (BR∩ρ ⁻¹' {a}):=by intro β hβ β' hβ' h1;obtain ⟨⟨hA,d5,hJ, -⟩, -⟩:=id hβ;obtain ⟨⟨C4, -,hJ', -⟩, -⟩:=id hβ';have nZ:β.1=β'.1:=h1;have h2:β.2=β'.2:=KO C hA C4 hJ hJ' d5 (λx u _=>by rw[nZ]) (λz u hu=> (hsl β hβ z u hu).trans (hsl β' hβ' z u hu).symm);exact Vw nZ h2
     calc (BR∩ρ ⁻¹' {a}).ncard≤S43.ncard:=
           YL Ve o4 eW (Zr _)
       _≤_:=ML hp lX g hg β0.2 hh0 Gw D hD v
  calc BR.ncard≤(ρ '' BR).ncard*p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=
        j4 BR ρ _ oI
    _≤p^(s*(b*(n+s3+1 - b)))*p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=Za _ r4
end BrBracket
section BrBreadth
variable {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
noncomputable def jA (p:ℕ) (κ:L2→*L1→*L3) (C:Subgroup L1):ℕ:=sSup {k | ∃ u∈C,p^k≤ZB (κ.flip u).range}
lemma t9 [Finite L3] (p:ℕ) (κ:L2→*L1→*L3) (C:Subgroup L1):{k | ∃ u∈C,p^k≤ZB (κ.flip u).range}.Nonempty:=⟨0,show ∃ u∈C,p^0≤ZB (κ.flip u).range from ⟨1,C.one_mem,by rw[XC]; exact XJ⟩⟩
lemma vO [Finite L3] {p s3:ℕ} (hp:p.Prime) (jS:ZB L3=p^s3) (κ:L2→*L1→*L3) (C:Subgroup L1):∀ k∈{k | ∃ u∈C,p^k≤ZB (κ.flip u).range},k≤ s3:=by rintro k ⟨u, -,hk⟩;exact i8 hp.one_lt (hk.trans ((SX (H:=(κ.flip u).range)).trans jS.le))
lemma Ak [Finite L3] {p s3:ℕ} (hp:p.Prime) (jS:ZB L3=p^s3) (κ:L2→*L1→*L3) (C:Subgroup L1):∃ h∈C,p^jA p κ C≤ZB (κ.flip h).range:=Nat.sSup_mem (t9 p κ C) ⟨s3,vO hp jS κ C⟩
lemma Jm [Finite L3] {p s3:ℕ} (hp:p.Prime) (jS:ZB L3=p^s3) (κ:L2→*L1→*L3) (C:Subgroup L1):jA p κ C≤ s3:= csSup_le (t9 p κ C) (vO hp jS κ C)
lemma oL [Finite L3] {p s3:ℕ} (hp:p.Prime) (jS:ZB L3=p^s3) (κ:L2→*L1→*L3) (C:Subgroup L1) {u:L1} (hu:u∈C):ZB (κ.flip u).range≤p^jA p κ C:=by obtain ⟨k, -,hk⟩:=(Yr hp).1 (show ZB (κ.flip u).range∣p^s3 by rw[← jS]; exact YH _);rw[hk];exact Zk hp.pos (le_csSup ⟨s3,vO hp jS κ C⟩ (show ∃ v∈C,p^k≤ZB (κ.flip v).range from ⟨u,hu,hk.ge⟩))
lemma Ky [Finite L2] [Finite L3] {p s2 s3:ℕ} (hp:p.Prime) (lX:ZB L2=p^s2) (jS:ZB L3=p^s3) (κ:L2→*L1→*L3) (C:Subgroup L1):jA p κ C≤ s2:=by obtain ⟨h, -,hh⟩:=Ak hp jS κ C;have hr :ZB (κ.flip h).range≤ZB L2:=YV _ (κ.flip h).rangeRestrict_surjective;exact i8 hp.one_lt (hh.trans (hr.trans lX.le))
lemma Bd {L:Type*} [CommGroup L] [Finite L] {ι:Type*} (H:ι→ Subgroup L) (M:ℕ):∀ I:Finset ι,(∀ i∈I,ZB (H i)≤M)→ZB ↥(I.sup H)≤M^I.card:=by
 classical
 intro I;refine X5 I ?_ ?_;(· obtain ⟨-, -, -, -,⟨h0,hh0,Gw⟩, -⟩:=id hβ0;rw[Finset.sup_empty,VA,OE,XC]);· intro a I ha ih hM;rw[Finset.sup_insert,RG,if_neg ha,Xq,mul_comm];exact (tj _ _).trans (Zt (hM a (Finset.mem_insert_self a I)) (ih λi hi=>hM i (Finset.mem_insert_of_mem hi)))
lemma IL [Finite L3] {p r s s3:ℕ} (hp:p.Prime) (kT:s≤ r) (jS:ZB L3=p^s3) (κ:L2→*L1→*L3) (g:Fin r→ L1) (B9:ZA {w | ∃ z,∃ u∈ZA (g '' {j | (j:ℕ)<s}),κ z u=w}=⊤):s3≤ s*jA p κ (ZA (g '' {j | (j:ℕ)<s})):=by
  classical
  let c:Fin s→ L1:=(λk=>g (Rg kT k));have hc:∀ j:Fin r,∀ hj:(j:ℕ)<s,c ⟨(j:ℕ),hj⟩=g j:=(λj hj=>congrArg g (YQ rfl));have sw:(⊤:Subgroup L3)≤Zb.sup (λk=> (κ.flip (c k)).range):=(by rw[← B9,ZE];rintro _ ⟨z,u,hu,rfl⟩;have cT:ZA (g '' {j | (j:ℕ)<s})≤(Zb.sup (λk=> (κ.flip (c k)).range)).comap (κ z):=(by rw[ZE];rintro _ ⟨j,hj,rfl⟩;rw[Xm,Zd];have nI:(j:ℕ)<s:=hj;have cO:κ z (g j)∈(κ.flip (c ⟨(j:ℕ),nI⟩)).range:=(by rw[hc j nI];exact ⟨z,YG _ _ _⟩);exact Ol (f:=λk=> (κ.flip (c k)).range) (b:=⟨(j:ℕ),nI⟩) (Ze _) cO);exact cT hu);have cZ:ZB L3≤(p^jA p κ (ZA (g '' {j | (j:ℕ)<s})))^s:=(by have h1:=Bd (λk=> (κ.flip (c k)).range) (p^jA p κ (ZA (g '' {j | (j:ℕ)<s}))) Zb (λk _=>oL hp jS κ _ (ZD ⟨Rg kT k,by simp,rfl⟩));rw[Y9,Z4]at h1;rw[← Yq (G:=L3)];exact (YK sw).trans h1);rw[jS, ← WP]at cZ;have h2:=i8 hp.one_lt cZ;rw[mul_comm]at h2;exact h2
lemma GD [Finite L2] [Finite L3] {p r s s2 s3:ℕ} (hp:p.Prime) (kT:s≤ r) (lX:ZB L2=p^s2) (jS:ZB L3=p^s3) (κ:L2→*L1→*L3) (g:Fin r→ L1) (B9:ZA {w | ∃ z,∃ u∈ZA (g '' {j | (j:ℕ)<s}),κ z u=w}=⊤):s3≤ s*jA p κ (ZA (g '' {j | (j:ℕ)<s}))∧jA p κ (ZA (g '' {j | (j:ℕ)<s}))≤ min s2 s3:=⟨IL hp kT jS κ g B9,le_min (Ky hp lX jS κ _) (Jm hp jS κ _)⟩
lemma r6 [Finite L1] [Finite L2] [Finite L3]:Finite ((L1→*L1→*L2)×(L2→*L1→*L3)):=by haveI:Finite (L1→*L2):=YM (λf:L1→*L2=> (f:L1→ L2)) Yx;haveI:Finite (L1→*L3):=YM (λf:L1→*L3=> (f:L1→ L3)) Yx;haveI:Finite (L1→*L1→*L2):=YM (λf:L1→*L1→*L2=> (f:L1→(L1→*L2))) Yx;haveI:Finite (L2→*L1→*L3):=YM (λf:L2→*L1→*L3=> (f:L2→(L1→*L3))) Yx;infer_instance
lemma Jh [Finite L1] [Finite L2] [Finite L3] {p r s s2 s3 n b:ℕ}
    (hp:p.Prime) (kT:s≤ r) (lX:ZB L2=p^s2) (jS:ZB L3=p^s3)
    (y:Fin n→ L2) (hy:ZA (ZF y)=⊤) (g:Fin r→ L1)
    (hg:ZA (ZF g)=⊤) (D:Finset (Fin r×Fin r))
    (hD:∀ q∈D,q.1<q.2∧(q.1:ℕ)<s) (v:Fin r×Fin r→ L2):
    {β : (L1→*L1→*L2)×(L2→*L1→*L3) | iw β.1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
        f6 β.1 β.2∧
        jA p β.2 (ZA (g '' {j | (j:ℕ)<s}))=b∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q}.ncard≤
      p ^(s*(b*(n+s3+1 - b)))*
        p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=by
  have:=r6 (L1:=L1) (L2:=L2) (L3:=L3)
  refine Wz (YW ?_ (Zr _)) (ada hp kT lX jS y hy g hg D hD v)
  rintro β ⟨hA,d5,hJ,hb,hDv⟩
  refine ⟨hA,d5,hJ,?_,?_,hDv⟩
  · intro j hj;rw[← hb];exact oL hp jS β.2 _ (ZD ⟨j,hj,rfl⟩)
  · rw[← hb];exact Ak hp jS β.2 _
lemma nW {ι α:Type*} [DecidableEq ι] (I:Finset ι) (T:ι→ Set α):(⋃ i∈I,T i).ncard≤∑ i∈I,(T i).ncard:=by refine X5 I ?_ ?_;(· simp);· intro a J ha ih;rw[RH,Tx ha];exact (SF _ _).trans (Tj ih _)
lemma Q9 [Finite L1] [Finite L2] [Finite L3] {p r s s2 s3 n:ℕ}
    (hp:p.Prime) (kT:s≤ r) (lX:ZB L2=p^s2) (jS:ZB L3=p^s3)
    (y:Fin n→ L2) (hy:ZA (ZF y)=⊤) (g:Fin r→ L1)
    (hg:ZA (ZF g)=⊤) (D:Finset (Fin r×Fin r))
    (hD:∀ q∈D,q.1<q.2∧(q.1:ℕ)<s) (v:Fin r×Fin r→ L2):
    {β : (L1→*L1→*L2)×(L2→*L1→*L3) | iw β.1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
        f6 β.1 β.2∧
        ZA {w | ∃ z,∃ u∈ZA (g '' {j | (j:ℕ)<s}),β.2 z u=w}=⊤∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q}.ncard≤
      ∑ b ∈(ZT (min s2 s3+1)).filter (λb=>s3≤ s*b),
        p ^(s*(b*(n+s3+1 - b)))*
          p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=by
  classical
  have:=r6 (L1:=L1) (L2:=L2) (L3:=L3)
  set I:=(ZT (min s2 s3+1)).filter (λb=>s3≤ s*b) with hI
  obtain ⟨T,hT⟩:∃ T:ℕ→ Set ((L1→*L1→*L2)×(L2→*L1→*L3)),T=λb=>
    {β | iw β.1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
        f6 β.1 β.2∧
        jA p β.2 (ZA (g '' {j | (j:ℕ)<s}))=b∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q}:=⟨_,rfl⟩
  have gT :{β:(L1→*L1→*L2)×(L2→*L1→*L3) | iw β.1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
        f6 β.1 β.2∧
        ZA {w | ∃ z,∃ u∈ZA (g '' {j | (j:ℕ)<s}),β.2 z u=w}=⊤∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q}⊆ ⋃ b∈I,T b:=by
    rintro β ⟨hA,d5,hJ,B9,hDv⟩
    obtain ⟨h51,oH⟩:=GD hp kT lX jS β.2 g B9
    refine U6.2 ⟨jA p β.2 (ZA (g '' {j | (j:ℕ)<s})),?_,?_⟩
    · rw[hI,ZJ,Zz];exact ⟨VL oH,h51⟩
    · rw[hT];exact ⟨hA,d5,hJ,rfl,hDv⟩
  calc _≤(⋃ b∈I,T b).ncard:=YW gT (Zr _)
    _≤∑ b∈I,(T b).ncard:=nW I T
    _≤_:=YS λb _=>by rw[hT];exact Jh hp kT lX jS y hy g hg D hD v
lemma KJ {Γ:Type*} [Finite Γ] {ι:Type*} [DecidableEq ι] {p m3:ℕ} (hΓ:ZB Γ=p^m3) (P D:Finset (ι×ι)) (hDP:D⊆P) (c0:ι×ι→Γ):{c:ι×ι→Γ | ∀ q,q∉P \ D→ c q= c0 q}.ncard≤p^((P.card - D.card)*m3):=by
  classical
  let F:(ι×ι→Γ)→(↥(P \ D)→Γ):=(λc q=>c q.1);have eW:WT F {c:ι×ι→Γ | ∀ q,q∉P \ D→ c q= c0 q}:=(by intro c hc c' hc' he;funext q;by_cases hq:q∈P \ D;(· intro a J ha ih);· rw[hc q hq,hc' q hq]);have hk:(P \ D).card=P.card - D.card:=by have:=Xg hDP;omega
  calc _≤ZB (↥(P \ D)→Γ):=jh _ F eW
    _=p^((P.card - D.card)*m3):=by rw[Xz,YD (α:=↥(P \ D)),Wd,hk,hΓ, ← WP];ring
lemma sP {Γ:Type*} [Finite Γ] {p r m3:ℕ} (hΓ:ZB Γ=p^m3)
    (D:Finset (Fin r×Fin r)) (hD:∀ q∈D,q.1<q.2) (c0:Fin r×Fin r→Γ):
    {c :Fin r×Fin r→Γ | ∀ q,q∉(Zb.filter (λq:Fin r×Fin r=>q.1<q.2)) \ D→
      c q= c0 q}.ncard≤p^((r.choose 2 - D.card)*m3):=by
  classical
  have Kp:(Zb.filter (λq:Fin r×Fin r=>q.1<q.2)).card=r.choose 2:=by have h0:=kv r 0;rw[Um]at h0;rw[← h0];congr 1;ext q;simp
  have hDP:D⊆Zb.filter (λq:Fin r×Fin r=>q.1<q.2):=by intro q hq;rw[ZJ];exact ⟨Ze _,hD q hq⟩
  have h:=KJ hΓ _ D hDP c0
  rwa[Kp]at h
end BrBreadth
section BrLemma61
variable {L1 L2:Type*} [CommGroup L1] [CommGroup L2]
def zV {A B:Type*} [CommGroup A] [CommGroup B] (γ:A→*A→*B) (S:Subgroup A):Subgroup B:=ZA {w | ∃ a∈S,∃ b∈S,γ a b=w}
lemma Dr {A B:Type*} [CommGroup A] [CommGroup B] [Finite A] [Finite B] {p k:ℕ} (hp:p.Prime) (γ:A→*A→*B) (hA:iw γ) (hk:ZB A=p^k):ZB (ZA {w | ∃ a b:A,γ a b=w})≤p^k.choose 2:=by
  classical
  haveI:=SD A
  have main:∀ T:Finset A,∀ j,ZB (ZA (T:Set A))=p^j→ZB (zV γ (ZA (T:Set A)))≤p^j.choose 2:=by
   intro T;refine X5 T ?_ ?_;· intro j _;have tq:zV γ (ZA ((∅ :Finset A):Set A))=⊥:=(by rw[eq_bot_iff,zV,ZE];rintro _ ⟨a,ha,b, -,rfl⟩;simp only[Finset.coe_empty,RM,WV]at ha;rw[ha,WO,Ur];exact Ym _);rw[tq,VA];exact Nat.one_le_pow _ _ hp.pos
   · intro x T _ ih j hj;set S':=ZA (T:Set A) with afJ;set S:=ZA ((insert x T:Finset A):Set A) with aaD;have hS:S=ZA {x}⊔S':=(by rw[aaD,V5,Set.insert_eq,RQ]);have aeF:ZB S'∣p^k:=(by rw[← hk];exact YH S');obtain ⟨j', -,nI⟩:=(Yr hp).1 aeF;have IH:=ih j' nI;have cT:S'≤S:=(by rw[hS]; exact YA);by_cases heq:S'=S;· rw[← heq,nI]at hj;have F7:j'=j:=Zj hp.two_le hj;rw[← heq, ← F7];exact IH
     · have d6:ZB S'≠ZB S:=(λh'=>heq (YZ cT h'.symm.le));have xB:=W0 cT;rw[nI,hj]at xB;rw[nI,hj]at d6;have h1:j'≤j:=(WS hp.one_lt).1 xB;have h2:j'≠j:=(λh'=>d6 (by rw[h']));have f8:j'+1≤j:=(by omega);let R:=S'.map (γ.flip x);set Qs:=zV γ S'⊔R with hQs;have f1:∀ b∈S,γ x b∈Qs:=(by have hc:S≤Qs.comap (γ x):=(by rw[hS];refine sup_le ?_ ?_;(· rw[ZE,UK];show γ x x∈Qs;rw[hA x];exact Ym _);· intro b' Jn;show γ x b'∈Qs;rw[iJ hA b' x];exact ZO (Pd _ (Zp.2 ⟨b',Jn,YG _ _ _⟩)));exact λb hb=>hc hb);have f2:∀ a'∈S',∀ b∈S,γ a' b∈Qs:=(by intro a' vW;have hc:S≤Qs.comap (γ a'):=(by rw[hS];refine sup_le ?_ ?_;(· rw[ZE,UK];show γ a' x∈Qs;exact ZO (Zp.2 ⟨a',vW,YG _ _ _⟩));· intro b' Jn;show γ a' b'∈Qs;exact ZL (ZD ⟨a',vW,b',Jn,rfl⟩));exact λb hb=>hc hb);have f3:∀ b∈S,S≤Qs.comap (γ.flip b):=(by intro b hb;rw[hS];refine sup_le ?_ ?_;(· rw[ZE,UK];show γ.flip b x∈Qs;rw[YG];exact f1 b hb);· intro a' vW;show γ.flip b a'∈Qs;rw[YG];exact f2 a' vW b hb);have gT:zV γ S≤Qs:=(by rw[zV,ZE];rintro _ ⟨a,ha,b,hb,rfl⟩;have:= f3 b hb ha;rw[Zd,YG]at this;exact this);have hR:ZB R≤ZB S':=YV _ (MonoidHom.subgroupMap_surjective (γ.flip x) S')
       calc ZB (zV γ S)≤ZB ↥Qs:=YK gT
         _≤ZB (zV γ S')*ZB R:=tj _ _
         _≤p^j'.choose 2*p^j':=Zt IH (hR.trans nI.le)
         _=p^(j'+1).choose 2:=by rw[TA,TQ,XI,mul_comm]
         _≤p^j.choose 2:=Zk hp.pos (Nat.choose_le_choose 2 f8)
  have key:=main Zb k (by rw[Vd,WJ,
    Yq,hk])
  have e:zV γ (ZA ((Zb:Finset A):Set A))=ZA {w | ∃ a b:A,γ a b=w}:=(by rw[Vd,WJ,zV];congr 1;ext w;simp);rw[← e];exact key
lemma abd [Finite L1] [Finite L2] {p δ:ℕ} (hp:p.Prime) (β:L1→*L1→*L2) (hA:iw β) (d5:ZA (ZF (λq:L1×L1=>β q.1 q.2))=⊤) (hd:ZB (powMonoidHom p:L1→*L1).range=p^δ):ZB (powMonoidHom p:L2→*L2).range≤p^δ.choose 2:=by
  classical
  set P:=(powMonoidHom p:L1→*L1).range with hP;have aaN:∀ a:P,∃ x:L1,x^p=(a:L1):=λa=>(by obtain ⟨x,hx⟩:=Uq.1 a.2;exact ⟨x,hx⟩);let r :P→ L1:=(λa=>XT (aaN a));have hr :∀ a,r a^p=(a:L1):=(λa=>Yo (aaN a));have afz:∀ k:L1,k^p=1→∀ b:P,β k (b:L1)=1:=(by intro k hk b;obtain ⟨y,hy⟩:=aaN b;rw[← hy,map_pow, ← n5,hk,WO,Ur]);let γ:P→*P→*L2:=Wl (λa=> (β (r a)).comp P.subtype) (by intro a a';ext b;simp only[Y5,Ue,XF];have hk:(r (a*a')*(r a*r a')⁻¹)^p=1:=(by rw[OU,inv_pow,OU,hr,hr,hr];simp);have h0:=afz _ hk b;simp only[YN,WA,XF,MonoidHom.inv_apply]at h0;exact S7.mp h0);have hγ:∀ a b:P,γ a b=β (r a) (b:L1):=λa b=>rfl
  have hAγ:iw γ:=by
   intro a;rw[hγ];conv_lhs=>rw[← hr a]
   rw[map_pow,hA (r a),one_pow]
  have hQ:(powMonoidHom p:L2→*L2).range≤ZA {w | ∃ a b:P,γ a b=w}:=by
    have h1:ZA (ZF (λq:L1×L1=>β q.1 q.2))≤(ZA {w | ∃ a b:P,γ a b=w}).comap (powMonoidHom p):=by
      rw[ZE];rintro _ ⟨⟨x,y⟩,rfl⟩;show powMonoidHom p (β x y)∈ZA {w | ∃ a b:P,γ a b=w};rw[powMonoidHom_apply];apply ZD;let ax:P:=⟨x^p,x,rfl⟩;let ay:P:=⟨y^p,y,rfl⟩;refine ⟨ax,ay,?_⟩;have e1:r ax^p=x^p:=hr ax
      calc γ ax ay=β (r ax) (y^p):=rfl
        _=(β (r ax) y)^p:=map_pow _ _ _
        _=β (r ax^p) y:=(n5 β _ y p).symm
        _=β (x^p) y:=by rw[e1]
        _=(β x y)^p:=n5 β x y p
    rw[d5]at h1;rintro _ ⟨z,rfl⟩;exact h1 (ZQ z)
  calc ZB (powMonoidHom p:L2→*L2).range
      ≤ZB (ZA {w | ∃ a b:P,γ a b=w}):=YK hQ
    _≤p^δ.choose 2:=Dr hp γ hAγ hd
lemma Fd {L:Type*} [CommGroup L] [Finite L] {n:ℕ} (hn:0<n) (acz:∀ z:L,z^n=1) (T:Finset L) (hT:ZA (T:Set L)=⊤):ZB L≤n^T.card:=by
 classical
 have main:∀ T:Finset L,ZB (ZA (T:Set L))≤n^T.card:=(by intro T;refine X5 T ?_ ?_;(· simp);· intro x T hx ih;rw[V5,Set.insert_eq,RQ,RG,if_neg hx,Xq,mul_comm];refine Wz (tj _ _) (Zt ?_ ih);rw[← Subgroup.zpowers_eq_closure,Oj];exact orderOf_le_of_pow_eq_one hn (acz x));have h:=main T;rwa[hT,Yq]at h
lemma acF [Finite L1] [Finite L2] {p δ:ℕ} (hp:p.Prime) (β:L1→*L1→*L2) (d5:ZA (ZF (λq:L1×L1=>β q.1 q.2))=⊤) (hd:ZB (powMonoidHom p:L1→*L1).range=p^δ) (T:Finset L2) (hT:ZA (T:Set L2)=⊤):ZB L2≤p^((δ+1)*T.card):=by have hx:∀ x:L1,x^(p^(δ+1))=1:=(by intro x;have h1:(⟨x^p,x,rfl⟩:(powMonoidHom p:L1→*L1).range)^ZB (powMonoidHom p:L1→*L1).range=1:=Tz;rw[hd]at h1;have h2:= congrArg Y0 h1;simp only[V7,RU]at h2;rw[Vh,WP];exact h2);have hz:∀ z:L2,z^(p^(δ+1))=1:=(by have cT:ZA (ZF (λq:L1×L1=>β q.1 q.2))≤(powMonoidHom (p^(δ+1)):L2→*L2).ker :=(by rw[ZE];rintro _ ⟨⟨x,y⟩,rfl⟩;show (β x y)^(p^(δ+1))=1;rw[← n5,hx,WO,Ur]);rw[d5]at cT;intro z;exact (Zm).1 (cT (ZQ z)));have h:=Fd (Xl (S8 _ hp.ne_zero)) hz T hT;rwa[← WP]at h
end BrLemma61
section BrGroup
variable {G:Type u} [Group G]
lemma yF {H:Type*} [Group H] (N:Subgroup H) [N.Normal] {x y:H} (h:x*y⁻¹∈N):ZG N x =ZG N y:=by have h1:ZG N (x*y⁻¹)=1:=(by rw[← Zm,Yc];exact h);rw[YN,WA]at h1;exact S7.mp h1
lemma DJ {A B:Subgroup G} [(B.subgroupOf A).Normal] (h:∀ x∈A,∀ y∈A,⁅x,y⁆∈B) (a b:A⧸B.subgroupOf A):a*b=b*a:=by obtain ⟨x,rfl⟩:=YP (B.subgroupOf A) a;obtain ⟨y,rfl⟩:=YP (B.subgroupOf A) b;rw[← YN, ← YN];apply yF;rw[ZU];show (x:G)*(y:G)*((y:G)*(x:G))⁻¹∈B;have e:(x:G)*(y:G)*((y:G)*(x:G))⁻¹=⁅(x:G),(y:G)⁆:=(by simp only[commutatorElement_def];group);rw[e];exact h _ x.2 _ y.2
variable (G) in
def g5:Type u:=lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1)
variable (G) in
def po:Type u:=lcs G 2⧸(lcs G 3).subgroupOf (lcs G 2)
noncomputable instance g5.instCommGroup:CommGroup (g5 G):={ (inferInstance:Group (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))) with mul_comm:=DJ (A:=lcs G 1) (B:=lcs G 2) (λx hx y hy=>a9 (by norm_num) (d8 hx hy)) }
noncomputable instance po.instCommGroup:CommGroup (po G):={ (inferInstance:Group (lcs G 2⧸(lcs G 3).subgroupOf (lcs G 2))) with mul_comm:=DJ (A:=lcs G 2) (B:=lcs G 3) (λx hx y hy=>a9 (by norm_num) (d8 hx hy)) }
instance g5.instFinite [Finite G]:Finite (g5 G):=inferInstanceAs (Finite (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1)))
instance po.instFinite [Finite G]:Finite (po G):=inferInstanceAs (Finite (lcs G 2⧸(lcs G 3).subgroupOf (lcs G 2)))
variable (G) in
noncomputable def gG:lcs G 1→*g5 G:=ZG ((lcs G 2).subgroupOf (lcs G 1))
variable (G) in
noncomputable def jU:lcs G 2→*po G:=ZG ((lcs G 3).subgroupOf (lcs G 2))
lemma n3:Zu (gG G):=YP ((lcs G 2).subgroupOf (lcs G 1))
lemma j7 (w:lcs G 1):gG G w=1↔(w:G)∈lcs G 2:=by have hk:(gG G).ker=(lcs G 2).subgroupOf (lcs G 1):=Yc ((lcs G 2).subgroupOf (lcs G 1));rw[← Zm,hk,ZU]
lemma j3 (w:lcs G 2):jU G w=1↔(w:G)∈lcs G 3:=by have hk:(jU G).ker=(lcs G 3).subgroupOf (lcs G 2):=Yc ((lcs G 3).subgroupOf (lcs G 2));rw[← Zm,hk,ZU]
lemma J5 {a b:lcs G 1} (h:(a:G)*(b:G)⁻¹∈lcs G 2):gG G a=gG G b:=by have h1:gG G (a*b⁻¹)=1:=(j7 _).2 h;rw[YN,WA]at h1;exact S7.mp h1
lemma JZ {a b:lcs G 2} (h:(a:G)*(b:G)⁻¹∈lcs G 3):jU G a=jU G b:=by have h1:jU G (a*b⁻¹)=1:=(j3 _).2 h;rw[YN,WA]at h1;exact S7.mp h1
def vX (w:lcs G 1) (y:G):lcs G 2:=⟨⁅(w:G),y⁆,a8 w.2 y⟩
lemma Fk (x y z:G):gG G (cw x (y *z))=gG G (cw x y)*gG G (cw x z):=by
 rw[← YN];apply J5;show ⁅x,y *z⁆*(⁅x,y⁆*⁅x,z⁆)⁻¹∈lcs G 2;rw[jT];have hc:⁅y,⁅x,z⁆⁆∈lcs G 2:=bD y (bD (n:=0) x (ZQ z))
 have e:⁅x,y⁆*⁅y,⁅x,z⁆⁆*⁅x,z⁆*(⁅x,y⁆*⁅x,z⁆)⁻¹=
     ⁅x,y⁆*⁅y,⁅x,z⁆⁆*⁅x,y⁆⁻¹:=by group
 rw[e];exact Tm inferInstance _ hc _
lemma G7 (x x' y:G):gG G (cw (x*x') y)=gG G (cw x y)*gG G (cw x' y):=by rw[mul_comm (gG G (cw x y)), ← YN];apply J5;show ⁅x*x',y⁆*(⁅x',y⁆*⁅x,y⁆)⁻¹∈lcs G 2;rw[g6];have e:⁅x,⁅x',y⁆⁆*⁅x',y⁆*⁅x,y⁆*(⁅x',y⁆*⁅x,y⁆)⁻¹=⁅x,⁅x',y⁆⁆:=(by group);rw[e];exact bD x (bD (n:=0) x' (ZQ y))
lemma DU (w:lcs G 1) (y z:G):jU G (vX w (y *z))=jU G (vX w y)*jU G (vX w z):=by
 rw[← YN];apply JZ;show ⁅(w:G),y *z⁆*(⁅(w:G),y⁆*⁅(w:G),z⁆)⁻¹∈lcs G 3;rw[jT];have hc:⁅y,⁅(w:G),z⁆⁆∈lcs G 3:=bD y (a8 w.2 z)
 have e:⁅(w:G),y⁆*⁅y,⁅(w:G),z⁆⁆*⁅(w:G),z⁆*(⁅(w:G),y⁆*⁅(w:G),z⁆)⁻¹=
     ⁅(w:G),y⁆*⁅y,⁅(w:G),z⁆⁆*⁅(w:G),y⁆⁻¹:=by group
 rw[e];exact Tm inferInstance _ hc _
lemma FH (w w':lcs G 1) (y:G):jU G (vX (w*w') y)=jU G (vX w y)*jU G (vX w' y):=by
 rw[mul_comm (jU G (vX w y)), ← YN];apply JZ;show ⁅(w:G)*(w':G),y⁆*(⁅(w':G),y⁆*⁅(w:G),y⁆)⁻¹∈lcs G 3;rw[g6]
 have e:⁅(w:G),⁅(w':G),y⁆⁆*⁅(w':G),y⁆*⁅(w:G),y⁆*
     (⁅(w':G),y⁆*⁅(w:G),y⁆)⁻¹=⁅(w:G),⁅(w':G),y⁆⁆:=by group
 rw[e];exact bD (w:G) (a8 w'.2 y)
noncomputable def w6 (x:G):G→*g5 G:=Wl (λy=>gG G (cw x y)) (λy z=>Fk x y z)
noncomputable def xd (w:lcs G 1):G→*po G:=Wl (λy=>jU G (vX w y)) (λy z=>DU w y z)
lemma aau (x x':G):w6 (x*x')=w6 x*w6 x':=by ext y;rw[XF];exact G7 x x' y
lemma aax (w w':lcs G 1):xd (w*w')=xd w*xd w':=by ext y;rw[XF];exact FH w w' y
lemma Gz {A:Type*} [CommGroup A] (f f':G→*A):YU (f*f')=YU f*YU f':=by apply SK;ext y;simp only[Y5,XF,Abelianization.lift_apply_of]
variable (G) in
noncomputable def BW:Abelianization G→*Abelianization G→*g5 G:=
  Abelianization.lift (Wl (λx =>YU (w6 x)) (λx x'=>by show YU (w6 (x*x'))=YU (w6 x)*YU (w6 x');rw[aau,Gz]))
variable (G) in
noncomputable def G8:g5 G→*Abelianization G→*po G:=
  QuotientGroup.lift ((lcs G 2).subgroupOf (lcs G 1))
    (MonoidHom.mk' (λw=>YU (xd w)) (λw w'=>by show YU (xd (w*w'))=YU (xd w)*YU (xd w');rw[aau,Gz]))
    (by intro w hw;rw[Zm];apply SK;ext y;show jU G (vX w y)=1;rw[j3];rw[ZU]at hw;exact a8 hw y)
lemma Bp (x y:G):BW G (ZH x) (ZH y)=gG G (cw x y):=rfl
lemma rO (w:lcs G 1) (z:G):G8 G (gG G w) (ZH z)=jU G (vX w z):=rfl
lemma jI:Zu (ZH:G→*Abelianization G):=λa=>QuotientGroup.induction_on a λx => ⟨x,rfl⟩
instance ac9 [Finite G]:Finite (Abelianization G):=Zl _ jI
lemma Ny:iw (BW G):=by intro a;obtain ⟨x,rfl⟩:=jI a;rw[Bp,j7];show ⁅x,x⁆∈lcs G 2;rw[commutatorElement_self];exact Ym _
lemma D5:
    ZA (ZF (λq:Abelianization G×Abelianization G=>
      BW G q.1 q.2))=⊤:=by
  set K:=ZA (ZF (λq:Abelianization G×Abelianization G=>BW G q.1 q.2)) with hK
  have hcw:∀ a b:G,cw a b∈K.comap (gG G):=by intro a b;rw[Zd];exact ZD ⟨(ZH a,ZH b),rfl⟩
  have cT:commutator G≤(K.comap (gG G)).map (lcs G 1).subtype:=by rw[commutator_eq_closure,ZE];rintro _ ⟨a,b,rfl⟩;exact Zp.2 ⟨cw a b,hcw a b,rfl⟩
  rw[Yn]
  intro q _
  obtain ⟨w,rfl⟩:=n3 q
  have hw:(w:G)∈commutator G:=by rw[dG];exact w.2
  obtain ⟨w',F9,hww⟩:=Zp.1 (cT hw)
  have:w'=w:=Zn hww
  rw[← this]
  exact F9
lemma NW (a b c:G):⁅⁅a,b⁆,b*c*b⁻¹⁆*⁅⁅b,c⁆,c*a*c⁻¹⁆*⁅⁅c,a⁆,a*b*a⁻¹⁆=1:=by simp only[commutatorElement_def];group
lemma qz {w:G} (hw:w∈lcs G 1) (y z:G):⁅w,z⁆*⁅w,y *z*y⁻¹⁆⁻¹∈lcs G 3:=by
 have e:y *z*y⁻¹=⁅y,z⁆*z:=(by simp only[commutatorElement_def];group);rw[e,jT];have h1:⁅w,⁅y,z⁆⁆∈lcs G 3:=d8 (a:=1) (b:=1) hw (cI y z);have h2:⁅⁅y,z⁆,⁅w,z⁆⁆∈lcs G 3:=a9 (show 3≤1+2+1 by norm_num) (d8 (a:=1) (b:=2) (cI y z) (a8 hw z))
 have e2:⁅w,z⁆*(⁅w,⁅y,z⁆⁆*⁅⁅y,z⁆,⁅w,z⁆⁆*⁅w,z⁆)⁻¹=
     ⁅⁅y,z⁆,⁅w,z⁆⁆⁻¹*⁅w,⁅y,z⁆⁆⁻¹:=by group
 rw[e2];exact mul_mem (inv_mem h2) (inv_mem h1)
lemma aaR:f6 (BW G) (G8 G):=by intro a b c;obtain ⟨x,rfl⟩:=jI a;obtain ⟨y,rfl⟩:=jI b;obtain ⟨z,rfl⟩:=jI c;rw[Bp,Bp,Bp,rO,rO,rO, ← YN, ← YN,j3];show ⁅⁅x,y⁆,z⁆*⁅⁅y,z⁆,x⁆*⁅⁅z,x⁆,y⁆∈lcs G 3;have h1:=qz (cI x y) y z;have h2:=qz (cI y z) z x;have h3:=qz (cI z x) x y;have key:ZG (lcs G 3) (⁅⁅x,y⁆,z⁆*⁅⁅y,z⁆,x⁆*⁅⁅z,x⁆,y⁆)=1:=(by rw[YN,YN,yF _ h1,yF _ h2,yF _ h3, ← YN, ← YN,NW,WO]);rwa[← Zm,Yc]at key
variable {p:ℕ} [hp:Fact p.Prime] [Finite G]
lemma y7:ZB (lcs G 1)=ZB (lcs G 2)*ZB (g5 G):=by have h1:=Zq ((lcs G 2).subgroupOf (lcs G 1));have h2:=Z9 (XQ (a9 (D:=G) (show 1≤2 by norm_num))).toEquiv;rw[h2]at h1;exact h1.symm
lemma abb (hG:IsPGroup p G):ZB (powMonoidHom p:g5 G→*g5 G).range *p^r2 p G=ZB (g5 G):=by have hQ:IsPGroup p (g5 G):=(hG.to_subgroup (lcs G 1)).to_quotient _;have h1:(bZ p (g5 G)).index =p^ZP (g5 G):= oR hQ;have h2:ZP (g5 G)=r2 p G:=nY hG;have h3:bZ p (g5 G)=(powMonoidHom p:g5 G→*g5 G).range:=(by apply le_antisymm;(· refine sup_le ?_ ?_;(· rw[ZE];rintro _ ⟨g,rfl⟩;exact ⟨g,rfl⟩);· rw[Wa,YC];intro g1 _ g2 _;rw[commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm g1 g2)];exact Ym _);· refine sup_le ?_ ?_;exact ZL (ZD ⟨g,rfl⟩));rw[h3,h2]at h1;rw[← h1];exact Zq _
lemma FQ (hG:IsPGroup p G):
    ZB (powMonoidHom p:Abelianization G→*Abelianization G).range=
      p^kH p G:=by
 have hK:kS p G (bZ p G)=(powMonoidHom p:Abelianization G→*Abelianization G).range:=by apply le_antisymm _ YA;refine sup_le ?_ YI;rw[Subgroup.map_sup];refine sup_le ?_ ?_;(· rw[Xb,ZE];rintro _ ⟨_,⟨g,rfl⟩,rfl⟩;exact ⟨ZH g,(map_pow ZH g p).symm⟩);· rw[Subgroup.map_le_iff_le_comap];intro x hx;rw[Zd];have h1:ZH x =1:=(by rw[← Zm,X6];exact hx);rw[h1];exact Ym _
 have hV:(kS p G (bZ p G)).index =p^ZP G:=Bq hG
 have hAb:ZB (Abelianization G)=p^(ZP G+kH p G):=by rw[← qB hG, ← dG];rfl
 have h1:=Zq (kS p G (bZ p G))
 rw[hV,hAb,hK,XI,mul_comm (p^ZP G)]at h1
 exact YF (Xl (S8 _ hp.out.ne_zero)) h1
lemma GK (hG:IsPGroup p G):ZB (lcs G 1)≤ZB (lcs G 2)*p^(r2 p G+(kH p G).choose 2):=by have h61:=abd hp.out (BW G) Ny D5 (FQ hG);rw[y7, ← abb hG,XI,mul_comm (p^r2 p G)];exact Vq _ (Za _ h61)
lemma Lm (hG:IsPGroup p G):ZB (lcs G 1)≤ZB (lcs G 2)*p^(r2 p G*(kH p G+1)):=by obtain ⟨T,Kp,hT⟩:=Sj (g5 G);have h:=acF hp.out (BW G) D5 (FQ hG) T hT;have hr :ZP (g5 G)=r2 p G:=nY hG;rw[Kp,hr,mul_comm]at h;rw[y7];exact Vq _ h
end BrGroup
section BrTransport
variable {G:Type u} [Group G] {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
noncomputable def r9 (e1:Abelianization G≃*L1) (e2:g5 G≃*L2):L1→*L1→*L2:=
  MonoidHom.mk' (λx => (e2.toMonoidHom.comp (BW G (e1.symm x))).comp e1.symm.toMonoidHom) (λx x'=>by ext z;simp[Y5,XF,YN])
noncomputable def vH (e1:Abelianization G≃*L1) (e2:g5 G≃*L2) (e3:po G≃*L3):
    L2→*L1→*L3:=
  MonoidHom.mk' (λx => (e3.toMonoidHom.comp (G8 G (e2.symm x))).comp e1.symm.toMonoidHom) (λx x'=>by ext z;simp[Y5,XF,YN])
variable (e1:Abelianization G≃*L1) (e2:g5 G≃*L2) (e3:po G≃*L3)
lemma q8 (x y:L1):r9 e1 e2 x y=e2 (BW G (e1.symm x) (e1.symm y)):=rfl
lemma rH (z:L2) (x:L1):vH e1 e2 e3 z x =e3 (G8 G (e2.symm z) (e1.symm x)):=rfl
lemma Ew (a b:G):r9 e1 e2 (e1 (ZH a)) (e1 (ZH b))=e2 (gG G (cw a b)):=by rw[q8,Yz,Yz,Bp]
lemma aag (w:lcs G 1) (c:G):vH e1 e2 e3 (e2 (gG G w)) (e1 (ZH c))=e3 (jU G (vX w c)):=by rw[rH,Yz,Yz,rO]
lemma ab1:iw (r9 e1 e2):=by intro x;rw[q8,Ny,WO]
lemma JX:f6 (r9 e1 e2) (vH e1 e2 e3):=by intro x y z;rw[q8,q8,q8,rH,rH,rH,Yz,Yz,Yz, ← YN e3, ← YN e3,aaR (G:=G) (e1.symm x) (e1.symm y) (e1.symm z),WO]
lemma Nh {G':Type u} [Group G'] (e1':Abelianization G'≃*L1) (e2':g5 G'≃*L2) (hT:r9 e1 e2=r9 e1' e2') {ι:Type*} (a:ι→G) (a':ι→G') (ha:∀ i,e1 (ZH (a i))=e1' (ZH (a' i))) (j k:ι):e2 (gG G (cw (a j) (a k)))=e2' (gG G' (cw (a' j) (a' k))):=by rw[← Ew e1 e2, ← Ew e1' e2',hT,ha j,ha k]
lemma Ni {G':Type u} [Group G'] (e1':Abelianization G'≃*L1) (e2':g5 G'≃*L2) (e3':po G'≃*L3) (hT:vH e1 e2 e3=vH e1' e2' e3') (w:lcs G 1) (w':lcs G' 1) (hw:e2 (gG G w)=e2' (gG G' w')) (c:G) (c':G') (hc:e1 (ZH c)=e1' (ZH c')):e3 (jU G (vX w c))=e3' (jU G' (vX w' c')):=by rw[← aag e1 e2 e3, ← aag e1' e2' e3',hT,hw,hc]
end BrTransport
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section CNT3Defs
def eO (m r1 r2 s lam m2 m3 r3:ℕ):Set FiniteGrp.{0}:=
  {G | ZB G=2^m∧
    (⊤:Subgroup G).lowerCentralSeries 2≠⊥∧
    (⊤:Subgroup G).lowerCentralSeries 3=⊥∧
    ZP G=r1∧
    Group.rank ((⊤:Subgroup G).lowerCentralSeries 1⧸((⊤:Subgroup G).lowerCentralSeries 2).subgroupOf ((⊤:Subgroup G).lowerCentralSeries 1))=r2∧
    sInf {k | ∃ H:Subgroup G,(⊤:Subgroup G).lowerCentralSeries 1=
      ⁅H,H⁆⊔(⊤:Subgroup G).lowerCentralSeries 2∧ZP H=k}=s∧
    ((⊤:Subgroup G).lowerCentralSeries 1).index =2^(r1+lam)∧
    ZB ((⊤:Subgroup G).lowerCentralSeries 1)=2^m2∧
    ZB ((⊤:Subgroup G).lowerCentralSeries 2)=2^m3∧
    ZP ((⊤:Subgroup G).lowerCentralSeries 2)=r3}
def fG (m r1 r2 s lam m2 m3 r3:ℕ):Set (Quotient (Zi FiniteGrp.{0})):=Y6 (Zi FiniteGrp.{0}) '' eO m r1 r2 s lam m2 m3 r3
def lP (r1 r2 r3 lam m2 m3:ℕ):ℕ:=(r1*m2+(r1 - 1)*lam)+(r2*m3+(r2 - 1)*(m2 - m3 - r2))+(r3 - 1)*(m3 - r3)
noncomputable def lO (r1 r2 s m2 m3 b2:ℕ):ℝ:=((r1.choose 2:ℝ) - r2)*m2+(b2:ℝ)*((s:ℝ)*((r2:ℝ)+m3 - b2+1) - ((r1 - s).choose 2:ℝ))
def y5 (r1 r2 s lam m2 m3:ℕ):Prop:=2≤ s∧s≤ r1∧s - 1≤ r2∧r2≤ s.choose 2∧m2 - m3 - r2≤lam.choose 2∧m2 - m3≤ r2*(lam+1)
def L6:Prop:=∀ m r1 r2 s lam m2 m3 r3:ℕ,¬ y5 r1 r2 s lam m2 m3→ fG m r1 r2 s lam m2 m3 r3= ∅
end CNT3Defs
section CNT3Bridge
variable (G:Type u) [Group G] [Finite G]
noncomputable def zE:ℕ:=sInf {k | ∃ H:Subgroup G,lcs G 1=⁅H,H⁆⊔lcs G 2∧ZP H=k}
lemma Ih (H:Subgroup G):⁅H,H⁆⊔lcs G 2≤lcs G 1:=by refine sup_le ?_ (a9 (by norm_num));rw[← dG,Wa];exact XK le_top le_top
lemma AO:zE G=b8 G:=by
 apply le_antisymm
 · have d6:{k | ∃ u:Fin k→G,
       lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔
         lcs G 2}.Nonempty:=by
     let e:Fin (ZB G)→G:=(WI G).symm
     have he:ZF e=W5:=TK _
     refine ⟨ZB G,e,?_⟩
     rw[he,WJ]
     exact Wq
   obtain ⟨u,hu⟩:=Wt d6;have cO:ZP (ZA (ZF u))∈{k | ∃ H:Subgroup G,lcs G 1=⁅H,H⁆⊔lcs G 2∧ZP H=k}:=⟨_,le_antisymm hu (Ih G _),rfl⟩;have h1:=Wi cO;have h2:=(R6 (congrArg ZA (wn u))).le.trans (wA (B6 u) _);unfold zE b8;exact h1.trans h2
 · have aeV:{k | ∃ H:Subgroup G,lcs G 1=⁅H,H⁆⊔lcs G 2∧ZP H=k}.Nonempty:=⟨_,⊤,(sup_eq_left.mpr (a9 (by norm_num):lcs G 2≤lcs G 1)).symm,rfl⟩;obtain ⟨H,hH,hk⟩:=Wt aeV;obtain ⟨x,hx⟩:=nV H;unfold zE b8;apply Wi;refine ⟨λi=>x i.val,?_⟩
   have e:ZF (λi:Fin (sInf {k | ∃ H:Subgroup G,
       lcs G 1=⁅H,H⁆⊔lcs G 2∧ZP H=k})=>x i.val)=
       x '' ZI (ZP H):=by
     rw[hk]
     ext y
     constructor
     · rintro ⟨i,rfl⟩;exact ⟨i.val,i.isLt,rfl⟩
     · rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩
   rw[e,hx];exact hH.le
variable {G}
lemma AH [Fact (Xi 2)] (hG:IsPGroup 2 G):ZP (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))=r2 2 G:=nY hG
lemma wZ [Fact (Xi 2)] (hG:IsPGroup 2 G) (lam:ℕ):(lcs G 1).index =2^(ZP G+lam)↔kH 2 G=lam:=by
 constructor
 · intro h;have h':=(qB hG).symm.trans h;have:=Zj (UE 2) h';omega
 · rintro rfl;exact qB hG
end CNT3Bridge
section CNT3Mem
variable {m r1 r2 s lam m2 m3 r3:ℕ}
lemma jv [Fact (Xi 2)] (G:FiniteGrp.{0}):
    G ∈ eO m r1 r2 s lam m2 m3 r3↔
      ZB G=2^m∧lcs G 2≠⊥∧lcs G 3=⊥∧ZP G=r1∧OMA.SimsLite.r2 2 G=r2∧
        b8 G=s∧kH 2 G=lam∧ZB (lcs G 1)=2^m2∧
        ZB (lcs G 2)=2^m3∧ZP (lcs G 2)=r3:=by
 unfold eO
 constructor
 · have aeV:{k | ∃ H:Subgroup G,lcs G 1=⁅H,H⁆⊔lcs G 2∧ZP H=k}.Nonempty:=⟨_,⊤,(sup_eq_left.mpr (a9 (by norm_num):lcs G 2≤lcs G 1)).symm,rfl⟩;have hp:IsPGroup 2 G:=Z8 hc;refine ⟨hc,h3,h4,gC,(AH hp).symm.trans qP,(AO G).symm.trans hs,?_,s5,Gh,hr3⟩;have h:(lcs G 1).index =2^(ZP G+lam):=(by rw[gC];exact Iw);exact (wZ hp lam).mp h
 · rintro ⟨hc,h3,h4,gC,qP,hs,hl,s5,Gh,hr3⟩;have hp:IsPGroup 2 G:=Z8 hc;refine ⟨hc,h3,h4,gC,(AH hp).trans qP,(AO G).trans hs,?_,s5,Gh,hr3⟩;have h:=(wZ hp lam).mpr hl;rw[gC]at h;exact h
lemma uZ {G:FiniteGrp.{0}} (hG:G∈eO m r1 r2 s lam m2 m3 r3):m=r1+lam+m2:=by obtain ⟨hc, -, -, -, -, -,Iw,s5, -, -⟩:=hG;have h:=Zq ((⊤:Subgroup G).lowerCentralSeries 1);rw[Iw,s5,hc, ← XI]at h;have:=Zj (UE 2) h;omega
lemma oz:(fG m r1 r2 s lam m2 m3 r3).Finite:=by unfold fG;refine Lk (m:=m) ZM _ ?_;intro G hG;refine ⟨hG.1,?_⟩;intro h;apply hG.2.1;rw[eq_bot_iff, ← h];exact a9 (by norm_num)
end CNT3Mem
section L6
lemma zY [Fact (Xi 2)] {G:Type u} [Group G] [Finite G] {m:ℕ}
    (cZ:ZB G=2^m) (h3:lcs G 2≠⊥):
    2 ≤b8 G∧b8 G≤ZP G∧b8 G - 1≤ r2 2 G∧
      r2 2 G≤(b8 G).choose 2∧
      ZB (lcs G 1)≤ZB (lcs G 2)*2^(r2 2 G+(kH 2 G).choose 2)∧
      ZB (lcs G 1)≤ZB (lcs G 2)*2^(r2 2 G*(kH 2 G+1)):=by
 have hG:IsPGroup 2 G:=Z8 cZ
 have w5:lcs G 1≠⊥:=by intro h;apply h3;rw[eq_bot_iff, ← h];exact a9 (by norm_num)
 obtain ⟨u,d,X,r,bR, -⟩:=q6 ZM cZ w5
 obtain ⟨h1,h2,h3'⟩:=Alt2.J6 (p:=2) hG
 exact ⟨bR,h3',by omega,h2,GK hG,Lm hG⟩
variable {m r1 r2 s lam m2 m3 r3:ℕ}
lemma xZ {G:FiniteGrp.{0}} (hG:G∈eO m r1 r2 s lam m2 m3 r3):y5 r1 r2 s lam m2 m3:=by have:Fact (Xi 2):=⟨ZM⟩;have hG':=(jv G).mp hG;obtain ⟨hc,h3, -,gC,qP,hs,hl,s5,Gh, -⟩:=hG';obtain ⟨c1,c2,c3,c4,c5,c6⟩:=zY hc h3;rw[hs]at c1 c2 c3 c4;rw[gC]at c2;rw[qP]at c3 c4 c5 c6;rw[hl]at c5 c6;rw[s5,Gh, ← XI]at c5 c6;have e5:= OMA.SimsLite.g8 (p:=2) (UE 2) c5;have e6:= OMA.SimsLite.g8 (p:=2) (UE 2) c6;refine ⟨c1,c2,c3,c4,?_,?_⟩<;>omega
end L6
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section Mult3Defs
def fF (m r1 r2 s lam m2 m3 r3 z k:ℕ):Set FiniteGrp.{0}:=
  {G | G∈eO m r1 r2 s lam m2 m3 r3∧
    ∃ H:Subgroup G,(⊤:Subgroup G).lowerCentralSeries 1=⁅H,H⁆⊔(⊤:Subgroup G).lowerCentralSeries 2∧ZP H=s∧Nat.card {g:G//∀ h∈H,⁅g,h⁆∈(⊤:Subgroup G).lowerCentralSeries 2⊔ZA (ZF (λx:(⊤:Subgroup G).lowerCentralSeries 1=> (x:G)^2))}*2^r1=2^k*ZB G∧∃ A B:Subgroup G,(⊤:Subgroup G).lowerCentralSeries 1≤A∧(⊤:Subgroup G).lowerCentralSeries 1≤B∧A⊓B=(⊤:Subgroup G).lowerCentralSeries 1∧A⊔B=⊤∧H≤B∧(∀ a∈A,a^2∈(⊤:Subgroup G).lowerCentralSeries 1)∧ZB A=2^z*2^m2}
def i7 (m r1 r2 s lam m2 m3 r3 z k:ℕ):Set (Quotient (Zi FiniteGrp.{0})):=Y6 (Zi FiniteGrp.{0}) '' fF m r1 r2 s lam m2 m3 r3 z k
end Mult3Defs
section Mult3Bridge
variable {m r1 r2 s lam m2 m3 r3 z k:ℕ}
lemma lK:fF m r1 r2 s lam m2 m3 r3 z k⊆eO m r1 r2 s lam m2 m3 r3:=λ_ hG=>hG.1
lemma s8:i7 m r1 r2 s lam m2 m3 r3 z k⊆fG m r1 r2 s lam m2 m3 r3:=TI lK
lemma Dm:(i7 m r1 r2 s lam m2 m3 r3 z k).Finite:= oz.subset s8
end Mult3Bridge
namespace Mult3
open Module
section CoreCent
variable {F V W:Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
def dV (B:V→ₗ[F] V→ₗ[F] W) (U:Submodule F V):Submodule F V where
  carrier :={v | ∀ u∈U,B v u=0}
  add_mem':=by intro a b ha hb u hu;rw[map_add,Wf,ha u hu,hb u hu,add_zero]
  zero_mem':=by intro u _;rw[map_zero,LinearMap.zero_apply]
  smul_mem':=by intro c a ha u hu;rw[map_smul,Rh,ha u hu,smul_zero]
lemma oq {B:V→ₗ[F] V→ₗ[F] W} {U:Submodule F V} {v:V}:v∈dV B U↔∀ u∈U,B v u=0:=Vt
lemma zH (B:V→ₗ[F] V→ₗ[F] W) (hB:∀ x,B x x =0) (x y:V):B x y= - B y x:=by have h:=hB (x+y);simp only[map_add,Wf,hB,zero_add,add_zero]at h;exact eq_neg_of_add_eq_zero_right h
lemma Ds [FiniteDimensional F V] (B:V→ₗ[F] V→ₗ[F] W) (hB:∀ x,B x x =0) (U:Submodule F V) (hU:Alt2.jz B U) (oH:∀ U':Submodule F V,Alt2.jz B U'→ finrank F U≤finrank F U'):dV B U⊓U=⊥:=by rw[eq_bot_iff];intro v hv;rw[WL];by_contra hv0;obtain ⟨hvK,hvU⟩:=WM.mp hv;have adJ:= oq.mp hvK;have aeE:(⟨v,hvU⟩:U)≠0:=(by intro h;apply hv0;have:= congrArg Y0 h;exact this);obtain ⟨C,hC⟩:=Wm (F ∙ (⟨v,hvU⟩:U));have Cw:finrank F (F ∙ (⟨v,hvU⟩:U))+finrank F C= finrank F U:=Wn hC;rw[finrank_span_singleton aeE]at Cw;have JS:finrank F (C.map U.subtype)= finrank F C:=Submodule.finrank_map_subtype_eq U C;have acZ:∀ c∈C.map U.subtype,c∈U:=(by intro c hc;obtain ⟨c', -,rfl⟩:=Xk.mp hc;exact c'.2);have adG:∀ x∈U,∃ a:F,∃ c∈C.map U.subtype,x =a•v+ c:=(by intro x hx;have cO:(⟨x,hx⟩:U)∈(F ∙ (⟨v,hvU⟩:U))⊔C:=(by rw[hC.sup_eq_top];exact XE);obtain ⟨y,hy,c,hc,hyc⟩:=TU.mp cO;obtain ⟨a,rfl⟩:=Submodule.mem_span_singleton.mp hy;refine ⟨a,(c:V),Wj hc,?_⟩;have:= congrArg Y0 hyc;rw[Submodule.coe_add,Submodule.coe_smul]at this;exact this.symm);have hsk:∀ y∈U,B y v=0:=(by intro y hy;rw[zH B hB y v,adJ y hy,neg_zero]);have hG':Alt2.jz B (C.map U.subtype):=(by unfold Alt2.jz at hU⊢;rw[Yn, ← hU,YJ];rintro w ⟨x,hx,y,hy,rfl⟩;obtain ⟨a,c1,l8,rfl⟩:=adG x hx;obtain ⟨b,c2,vP,rfl⟩:=adG y hy;have e:B (a•v+ c1) (b•v+ c2)=B c1 c2:=(by simp only[map_add,map_smul,Wf,Rh,hB v,adJ c2 (acZ c2 vP),hsk c1 (acZ c1 l8),smul_zero,zero_add,add_zero]);rw[e];exact Z3 ⟨c1,l8,c2,vP,rfl⟩);have:= oH _ hG';omega
end CoreCent
section Prop131
variable {F V W:Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
def Aa (B:V→ₗ[F] V→ₗ[F] W) {s z:ℕ} (u:Fin s→V) (x:Fin z→V):Fin z→Fin s→ W:=λl j=>B (u j) (x l)
lemma z4 (B:V→ₗ[F] V→ₗ[F] W) (hB:∀ x,B x x =0) {s z:ℕ} (u:Fin s→V) {x y:Fin z→V} (h:Aa B u x =Aa B u y) (l:Fin z):x l - y l∈dV B (ZS F (ZF u)):=by rw[oq];have cT:ZS F (ZF u)≤WH (B (x l - y l)):=(by rw[YJ];rintro _ ⟨j,rfl⟩;have hj:B (u j) (x l)=B (u j) (y l):= congrFun (congrFun h l) j;show B (x l - y l) (u j)=0;rw[zH B hB (x l - y l) (u j),map_sub,hj,sub_self,neg_zero]);intro w hw;exact WK.mp (cT hw)
lemma jP {α β:Type*} [Finite α] (f:α→β) (M:ℕ) (h:∀ a:α,ZB {a':α//f a'= f a}≤M):ZB α≤ZB (ZF f)*M:=by
 classical
 have:=SD α;have h1:=Finset.card_le_mul_card_image (f:= f) (Zb:Finset α) M (by intro b hb;obtain ⟨a, -,rfl⟩:=X8.mp hb;have e:(Zb.filter λx =>f x = f a).card=ZB {a':α//f a'= f a}:=(by rw[YD,R4]);rw[e];exact h a);have e2:ZB (ZF f)=(Zb.image f).card:=(by rw[show ZF f=((Zb.image f:Finset β):Set β) by rw[SJ,Vd,RZ],WB,;Xy]);rw[Y9, ← YD]at h1;rw[e2,mul_comm];exact h1
lemma Lb {q:ℕ} (hq:2≤q) (z:ℕ):q^(z*(z - 1))≤∏ i:Fin z,(q^z - q^(i:ℕ)):=by
 have key:∀ A B X:ℕ,2*X≤A→B≤X→X≤A - B:=(by intro A B X h1 h2;omega);have hi:∀ i∈(Zb:Finset (Fin z)),q^(z - 1)≤q^z - q^(i:ℕ):=by intro i _;have h1:q^(i:ℕ)≤q^(z - 1):=Zk (by omega) (by omega);have h2:q^z=q*q^(z - 1):=(by rw[← Vh];congr 1;have:=i.2;omega);have h3:2*q^(z - 1)≤q*q^(z - 1):=Za _ hq;exact key _ _ _ (h2▸h3) h1
 calc q ^(z*(z - 1))=∏ _i:Fin z,q^(z - 1):=by
       rw[Finset.prod_const,Y9,Z4, ← WP,mul_comm]
   _≤∏ i:Fin z,(q^z - q^(i:ℕ)):=U3 hi
lemma M8 [Fintype F] [Finite V] (Z:Submodule F V):
    ZB F^(finrank F Z*(finrank F Z - 1))≤
      ZB {x:Fin (finrank F Z)→Z//LinearIndependent F x}:=by
 rw[card_linearIndependent (K:=F) (V:=Z) (k:= finrank F Z) YI,YD]
 exact Lb (Fintype.one_lt_card) _
lemma JL [Fintype F] [Finite V] [FiniteDimensional F V]
    (B:V→ₗ[F] V→ₗ[F] W) (hB:∀ x,B x x =0) {s:ℕ} (u:Fin s→V)
    (Z:Submodule F V):
    Nat.card F^(finrank F Z*(finrank F Z - 1))≤
      ZB (ZF (λx:{x:Fin (finrank F Z)→Z//LinearIndependent F x}=>
        Aa B u (λl=> (x.1 l:V))))*
        ZB F^(finrank F Z*finrank F (dV B (ZS F (ZF u)))):=by
  set K:=dV B (ZS F (ZF u))
  set f:=λx:{x:Fin (finrank F Z)→Z//LinearIndependent F x}=>Aa B u (λl=> (x.1 l:V))
  have oI :∀ a,ZB {a'//f a'= f a}≤ZB F^(finrank F Z*finrank F K):=by
   intro a;let g:{a'//f a'= f a}→(Fin (finrank F Z)→K):=(λy l=> ⟨(y.1.1 l:V) - (a.1 l:V),z4 B hB u y.2 l⟩);have hg:Zw g:=by intro y y' KB;apply Zn;apply Zn;funext l;have h1:= congrArg Y0 (congrFun KB l);have h2:(y.1.1 l:V)=(y'.1.1 l:V):=sub_left_injective h1;exact Zn h2
   calc Nat.card {a'//f a'= f a}≤ZB (Fin (finrank F Z)→K):=
         Z7 g hg
     _=ZB F^(finrank F Z*finrank F K):=by rw[Xz,Xx,YO (K:=F) (V:=K), ← WP,mul_comm]
  exact (M8 Z).trans (jP f _ oI)
end Prop131
section Rem64
variable {F X Y:Type*} [Field F] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
end Rem64
section Cor141
lemma QG {ι α:Type*} [DecidableEq α] (S:Finset ι) (P:ι→Finset α) (Cn:∀ x∈S,∀ y∈S,x≠y→Disjoint (P x) (P y)) (E:Finset α) (gT:∀ i∈S,P i⊆E) (T:ℕ) (hT:∀ i∈S,T≤(P i).card):S.card*T≤E.card:=by
 calc S.card*T=∑ _i∈S,T:=by rw[XB,smul_eq_mul]
   _≤∑ i∈S,(P i).card:=YS hT
   _=(S.biUnion P).card:=(Finset.card_biUnion Cn).symm
   _≤E.card:=Vf (Finset.biUnion_subset.mpr gT)
lemma E4 (r1 r2 s z k:ℝ):(k*(r1 - k) - s*k*r2) - (z^2 - z*k)= - z^2+k*(r1+z - k - s*r2):=by ring
end Cor141
end Mult3
namespace Mult3
open Module
section GroupCore
variable {p:ℕ} [Fact p.Prime] {G:Type u} [Group G]
def bT {k:ℕ} (u:Fin k→G):Submodule (ZMod p) (Additive (VQ p G)):=ZS (ZMod p) (ZF (λi=>ZC (b9 p G (u i))))
lemma B7 (x:Additive (VQ p G)):cD (p:=p) (G:=G) x x =0:=FZ x
lemma yI {k:ℕ} (u:Fin k→G) {h:G} (hh:h∈ZA (ZF u)):ZC (b9 p G h)∈bT (p:=p) u:=by have cT:ZA (ZF u)≤Alt2.aaL (p:=p) (bT (p:=p) u):=(by rw[ZE];rintro _ ⟨i,rfl⟩;exact Z3 ⟨i,rfl⟩);exact cT hh
lemma x5 {k:ℕ} (u:Fin k→G) (g:G):
    (∀ h∈ZA (ZF u),⁅g,h⁆∈pN p G)↔
      ZC (b9 p G g)∈dV (cD (p:=p) (G:=G)) (bT (p:=p) u):=by
 constructor
 · intro hg;rw[oq];have cT:bT (p:=p) u≤WH (cD (p:=p) (G:=G) (ZC (b9 p G g))):=(by unfold bT;rw[YJ];rintro _ ⟨i,rfl⟩;show ZC (b9 p G (u i))∈WH (cD (p:=p) (G:=G) (ZC (b9 p G g)));rw[WK,uY,qu (a:= cw g (u i)) (hg (u i) (ZD ⟨i,rfl⟩))];rfl);intro w hw;exact WK.mp (cT hw)
 · intro hg h hh;have h0:=(oq.mp hg) _ (yI (p:=p) u hh);rw[uY]at h0;have h1:jF p G (cw g h)=1:= congrArg ZK h0;have h2:cw g h∈(jF p G).ker :=Zm.mpr h1;rw[EI,ZU]at h2;exact h2
lemma jo [Finite G] (hG:IsPGroup p G) {k:ℕ} (u:Fin k→G)
    (dC:lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔lcs G 2) (hk:k=b8 G):
    dV (cD (p:=p) (G:=G)) (bT (p:=p) u)⊓bT (p:=p) u=⊥∧
      finrank (ZMod p) (bT (p:=p) u)=k:=by
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yv (ZMod p) (Additive (VQ p G)):=inferInstance
 have d5:Alt2.jz (cD (p:=p) (G:=G)) (bT (p:=p) u):=Alt2.yA (p:=p) u dC
 have adu:∀ U':Submodule (ZMod p) (Additive (VQ p G)),Alt2.jz (cD (p:=p) (G:=G)) U'→k≤finrank (ZMod p) U':=by intro U' JS;rw[hk, ← Alt2.w8 (p:=p) hG];exact Wi ⟨U',rfl,JS⟩
 have hup:finrank (ZMod p) (bT (p:=p) u)≤k:=by have h2:finrank (ZMod p) (bT (p:=p) u)≤Zy (Fin k):= finrank_range_le_card (λi=>ZC (b9 p G (u i)));rw[Z4]at h2;exact h2
 have heq:finrank (ZMod p) (bT (p:=p) u)=k:=le_antisymm hup (adu _ d5)
 refine ⟨Ds _ B7 _ d5 ?_,heq⟩
 intro U' JS
 rw[heq]
 exact adu U' JS
lemma wC [Finite G] (hG:IsPGroup p G) {k:ℕ} (u:Fin k→G)
    (dC:lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔lcs G 2) (hk:k=b8 G):
    finrank (ZMod p) (dV (cD (p:=p) (G:=G)) (bT (p:=p) u))+b8 G≤
      ZP G:=by
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yv (ZMod p) (Additive (VQ p G)):=inferInstance
 obtain ⟨tq,Cw⟩:=jo hG u dC hk
 have h:=Yp (dV (cD (p:=p) (G:=G)) (bT (p:=p) u)) (bT (p:=p) u)
 rw[tq,finrank_bot,Cw]at h
 have h2:=Rd (dV (cD (p:=p) (G:=G)) (bT (p:=p) u)⊔bT (p:=p) u)
 rw[Mx hG]at h2
 omega
def QP {k:ℕ} (u:Fin k→G):Subgroup (VQ p G) where
  carrier :={x | ZC x∈dV (cD (p:=p) (G:=G)) (bT (p:=p) u)}
  mul_mem':=by intro a b ha hb;exact (dV (cD (p:=p) (G:=G)) (bT (p:=p) u)).add_mem ha hb
  one_mem':=(dV (cD (p:=p) (G:=G)) (bT (p:=p) u)).zero_mem
  inv_mem':=by intro a ha;exact (dV (cD (p:=p) (G:=G)) (bT (p:=p) u)).neg_mem ha
lemma pj [Finite G] (hG:IsPGroup p G) {k:ℕ} (u:Fin k→G):
    Nat.card {g:G//∀ h∈ZA (ZF u),⁅g,h⁆∈pN p G}*
        p^ZP G=
      p ^finrank (ZMod p) (dV (cD (p:=p) (G:=G)) (bT (p:=p) u))*
        ZB G:=by
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yv (ZMod p) (Additive (VQ p G)):=inferInstance
 set KS:=QP (p:=p) u
 have e1:ZB {g:G//∀ h∈ZA (ZF u),⁅g,h⁆∈pN p G}=ZB (KS.comap (b9 p G)):=Z9 (Equiv.subtypeEquivRight (q:=λg=>g∈KS.comap (b9 p G)) (λg=> (x5 (p:=p) u g).trans Vt))
 have e2:=Zq (KS.comap (b9 p G))
 have e3:(KS.comap (b9 p G)).index =KS.index:=Ww (H:=KS) cV
 have e4:=Zq KS
 rw[Bq hG]at e4
 let eK:KS≃dV (cD (p:=p) (G:=G)) (bT (p:=p) u):={ toFun:=λx => ⟨ZC x.1,x.2⟩ invFun:=λx => ⟨ZK x.1,x.2⟩ left_inv:=λ_=>rfl right_inv:=λ_=>rfl }
 have e5:ZB KS=p^finrank (ZMod p) (dV (cD (p:=p) (G:=G)) (bT (p:=p) u)):=by rw[Z9 eK,YO (K:=ZMod p),Xf]
 rw[e1, ← e4,e5, ← e2,e3]
 ring
end GroupCore
section Mult3Group
variable {m r1 r2 s lam m2 m3 r3 z k:ℕ}
lemma H7 {G:FiniteGrp.{0}} (hG:G∈fF m r1 r2 s lam m2 m3 r3 z k):k+s≤ r1:=by have:Fact (Xi 2):=⟨ZM⟩;obtain ⟨hc,H,hH,FL,hK, -⟩:=hG;obtain ⟨cZ, -, -,gC, -,hs, -⟩:=(jv G).mp hc;have hP:IsPGroup 2 G:=Z8 cZ;obtain ⟨x,hx⟩:=nV H;let u:Fin s→G:=(λi=>x i.val);have hu:ZA (ZF u)=H:=(by have e:ZF u=x '' ZI (ZP H):=(by rw[FL];ext y;constructor;(· rintro ⟨i,rfl⟩;exact ⟨i.val,i.isLt,rfl⟩);· rintro ⟨i,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩);rw[e,hx]);have dC:lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔lcs G 2:=(by rw[hu];exact hH.le);have kV:=wC hP u dC hs.symm;have t5:=pj hP u;rw[hu,gC]at t5;have heq:2^k*ZB G=2^finrank (ZMod 2) (dV (cD (p:=2) (G:=G)) (bT (p:=2) u))*ZB G:=hK.symm.trans t5;have mC:0<ZB G:=XJ;have h2:=YF mC heq;have h3:=Zj (UE 2) h2;rw[gC,hs]at kV;omega
end Mult3Group
section Summand
variable {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Group G]
lemma jW:Zu (ZH:G→*Abelianization G):=by intro x;obtain ⟨g,hg⟩:=Z1 (x:G⧸commutator G);exact ⟨g,hg⟩
lemma jV {g:G}:ZH g=1↔g∈lcs G 1:=by rw[← Zm,X6,dG]
lemma qU {g:G} (hg:g∈lcs G 1):b9 p G g=1:=by rw[← Zm,A3];exact ow (p:=p) (G:=G) (by rw[dG]; exact hg)
lemma uj:ZB (Abelianization G)=(lcs G 1).index:=(rfl:ZB (Abelianization G)=(commutator G).index).trans (congrArg Subgroup.index dG)
abbrev lU (p:ℕ) (G:Type u) [Group G]:Subgroup (Abelianization G):=(powMonoidHom p:Abelianization G→*Abelianization G).ker
lemma aap (x:lU p G):(x:Abelianization G)^p=1:=Zm.mp x.2
lemma abN (x:Additive (lU p G)):p•x =0:=by show ZC (ZK x^p)=ZC 1;have h:ZK x^p=1:=Zn (by rw[V7,RU];exact aap _);rw[h]
instance aes:Module (ZMod p) (Additive (lU p G)):=letI:NeZero p:=⟨hp.out.ne_zero⟩ Vi abN
def eJ:Additive (lU p G)→ₗ[ZMod p] Additive (VQ p G):=AddMonoidHom.toZModLinearMap p (MonoidHom.toAdditive ((ZG (kS p G (bZ p G))).comp (lU p G).subtype))
lemma QY (x:Additive (lU p G)):eJ x =ZC (ZG (kS p G (bZ p G)) ((ZK x:lU p G):Abelianization G)):=rfl
lemma Nu {w:Additive (lU p G)} {g:G} (h:((ZK w:lU p G):Abelianization G)=ZH g):eJ w=ZC (b9 p G g):=(QY w).trans (congrArg (λy=>ZC (ZG (kS p G (bZ p G)) y)) h)
def kQ (Z:Submodule (ZMod p) (Additive (lU p G))):Subgroup (Abelianization G) where
  carrier :={x | ∃ w∈Z,((ZK w:lU p G):Abelianization G)=x}
  mul_mem':=by rintro _ _ ⟨w1,h1,rfl⟩ ⟨w2,h2,rfl⟩;exact ⟨w1+w2,Z.add_mem h1 h2,rfl⟩
  one_mem':=⟨0,Z.zero_mem,rfl⟩
  inv_mem':=by rintro _ ⟨w,h,rfl⟩;exact ⟨-w,Z.neg_mem h,rfl⟩
lemma oZ {Z:Submodule (ZMod p) (Additive (lU p G))} {x:Abelianization G}:x∈kQ Z↔∃ w∈Z,((ZK w:lU p G):Abelianization G)=x:=Vt
def aaM (C:Submodule (ZMod p) (Additive (VQ p G))):Subgroup (VQ p G) where
  carrier :={v | ZC v∈C}
  mul_mem':=by intro a b ha hb;exact C.add_mem ha hb
  one_mem':=C.zero_mem
  inv_mem':=by intro a ha;exact C.neg_mem ha
lemma CQ {C:Submodule (ZMod p) (Additive (VQ p G))} {v:VQ p G}:v∈aaM C↔ZC v∈C:=Vt
def Bm (K:Subgroup G):Submodule (ZMod p) (Additive (VQ p G)) where
  carrier :={x | ∃ b∈K,ZC (b9 p G b)=x}
  add_mem':=by rintro _ _ ⟨b1,h1,rfl⟩ ⟨b2,h2,rfl⟩;exact ⟨b1*b2,K.mul_mem h1 h2,by rw[YN,ofMul_mul]⟩
  zero_mem':=⟨1,K.one_mem,by rw[WO,ofMul_one]⟩
  smul_mem':=by rintro c _ ⟨b,hb,rfl⟩;refine ⟨b^c.val,K.pow_mem hb _,?_⟩;rw[jE,map_pow,ofMul_pow]
lemma rJ {K:Subgroup G} {x:Additive (VQ p G)}:x∈Bm (p:=p) K↔∃ b∈K,ZC (b9 p G b)=x:=Vt
lemma I8 [Finite G]:ZB (Abelianization G)=ZB (VQ p G)*ZB (kS p G (bZ p G)):=Xj _
lemma GU [Finite G]:ZB (Abelianization G)≤ZB (kS p G (bZ p G))*ZB (lU p G):=by have:Finite (Abelianization G):=Zl _ jW;have h:=jP (λx:Abelianization G=>x^p) (ZB (lU p G)) (by intro a;let g:{a':Abelianization G// a' ^p=a^p}→lU p G:=(λy=> ⟨y.1*a⁻¹,by rw[Zm,powMonoidHom_apply,OU,inv_pow,y.2,mul_inv_cancel]⟩);have hg:Zw g:=(by intro y y' KB;apply Zn;have h1:y.1*a⁻¹=y'.1*a⁻¹:= congrArg Y0 KB;exact Wb h1);exact Z7 g hg);have gT:ZF (λx:Abelianization G=>x^p)⊆((kS p G (bZ p G):Subgroup (Abelianization G)):Set (Abelianization G)):=(by rintro _ ⟨x,rfl⟩;exact ZO (Uq.mpr ⟨x,rfl⟩));have hr :ZB (ZF (λx:Abelianization G=>x^p))≤ZB ((kS p G (bZ p G):Subgroup (Abelianization G)):Set (Abelianization G)):=Nat.card_mono (Zr _) gT;exact h.trans (Za _ hr)
lemma Fw [Finite G]:ZB (WH (eJ (p:=p) (G:=G)))≤ZB (kS p G (bZ p G)):=by have:Finite (Abelianization G):=Zl _ jW;let g:WH (eJ (p:=p) (G:=G))→kS p G (bZ p G):=(λw=> ⟨((Additive.toMul w.1:lU p G):Abelianization G),by have h0:eJ (p:=p) (G:=G) w.1=0:=WK.mp w.2;have h1:((((ZK w.1:lU p G):Abelianization G)):Abelianization G⧸kS p G (bZ p G))=1:= congrArg ZK h0;exact (Yb _).mp h1⟩);have hg:Zw g:=(by intro w w' h;apply Zn;have h1:((ZK w.1:lU p G):Abelianization G)=((ZK w'.1:lU p G):Abelianization G):= congrArg (λx:kS p G (bZ p G)=> (x:Abelianization G)) h;exact ZK.injective (Zn h1));exact Z7 g hg
lemma qX [Finite G] (H:Subgroup G) {s:ℕ} (FL:ZP H=s):∃ u:Fin s→G,ZA (ZF u)=H:=by obtain ⟨x,hx⟩:=nV H;refine ⟨λi=>x i.val,?_⟩;have e:ZF (λi:Fin s=>x i.val)=x '' ZI (ZP H):=(by rw[FL];ext y;constructor;(· rintro ⟨i,rfl⟩;exact ⟨i.val,i.isLt,rfl⟩);· rintro ⟨i,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩);rw[e,hx]
lemma K9 [Finite G] (hG:IsPGroup p G)
    (U:Submodule (ZMod p) (Additive (VQ p G))) {r1 lam t:ℕ} (gC:ZP G=r1)
    (Iw:(lcs G 1).index =p^(r1+lam)) (hU:finrank (ZMod p) U≤t):
    ∃ A B:Subgroup G,lcs G 1≤A∧lcs G 1≤B∧A⊓B=lcs G 1∧A⊔B=⊤∧
      (∀ g:G,ZC (b9 p G g)∈U→ g∈B)∧(∀ a∈A,a^p∈lcs G 1)∧
      ∃ z:ℕ,r1≤z+t+lam∧ZB A=p^z*ZB (lcs G 1):=by
 have:Finite (Abelianization G):=Zl _ jW
 have:Finite (VQ p G):=Zl _ cV
 have hp2:2≤p:=hp.out.two_le
 have aaZ:0<p:=hp.out.pos
 have hQ:ZB (Abelianization G)=p^(r1+lam):=uj.trans Iw
 have hV:ZB (VQ p G)=p^r1:=by rw[Bq hG,gC]
 have hK:ZB (kS p G (bZ p G))=p^lam:=by have h:=I8 (p:=p) (G:=G);rw[hQ,hV,XI]at h;exact (Xr (Y7 aaZ _) h).symm
 have hX:p^r1≤ZB (Additive (lU p G)):=by have h:=GU (p:=p) (G:=G);rw[hQ,hK,XI,mul_comm (p^r1)]at h;exact Nat.le_of_mul_le_mul_left h (Y7 aaZ _)
 have hfX:ZB (Additive (lU p G))=p^finrank (ZMod p) (Additive (lU p G)):=by rw[YO (K:=ZMod p),Xf]
 have hrX:r1≤finrank (ZMod p) (Additive (lU p G)):=by rw[hfX]at hX;exact g8 hp2 hX
 obtain ⟨Z,hZ⟩:=Wm (U.comap (eJ (p:=p) (G:=G)))
 have hZT:=Wn hZ
 have adr :ZB (U.comap (eJ (p:=p) (G:=G)))≤ZB U*ZB (WH (eJ (p:=p) (G:=G))):=by have h:=jP (λx:U.comap (eJ (p:=p) (G:=G))=>eJ x.1) (Nat.card (WH (eJ (p:=p) (G:=G)))) (by intro a;let g:{a':U.comap (eJ (p:=p) (G:=G))//eJ a'.1=eJ a.1}→ WH (eJ (p:=p) (G:=G)):=(λy=> ⟨y.1.1 - a.1,by rw[WK,map_sub,y.2,sub_self]⟩);have hg:Zw g:=(by intro y y' KB;have h1:y.1.1 - a.1=y'.1.1 - a.1:= congrArg Y0 KB;exact Zn (Zn (sub_left_injective h1)));exact Z7 g hg);have gT:ZF (λx:U.comap (eJ (p:=p) (G:=G))=>eJ x.1)⊆(U:Set (Additive (VQ p G))):=(by rintro _ ⟨x,rfl⟩;exact x.2);have hr :ZB (ZF (λx:U.comap (eJ (p:=p) (G:=G))=>eJ x.1))≤ZB (U:Set (Additive (VQ p G))):=Nat.card_mono (Zr _) gT;exact h.trans (Za _ hr)
 have hfT:ZB (U.comap (eJ (p:=p) (G:=G)))=p^finrank (ZMod p) (U.comap (eJ (p:=p) (G:=G))):=by rw[YO (K:=ZMod p),Xf]
 have hfU:ZB U=p^finrank (ZMod p) U:=by rw[YO (K:=ZMod p),Xf]
 have JS:ZB U≤p^t:=by rw[hfU];exact Zk aaZ hU
 have afP:finrank (ZMod p) (U.comap (eJ (p:=p) (G:=G)))≤t+lam:=by have h1:ZB (U.comap (eJ (p:=p) (G:=G)))≤p^t *p^lam:=adr.trans (Zt JS ((Fw (p:=p) (G:=G)).trans hK.le));rw[hfT, ← XI]at h1;exact g8 hp2 h1
 have hz:r1≤finrank (ZMod p) Z+t+lam:=by omega
 have ac0:∀ w∈Z,eJ (p:=p) (G:=G) w∈U→w=0:=by intro w hw hwU;have cO:w∈U.comap (eJ (p:=p) (G:=G))⊓Z:=WM.mpr ⟨hwU,hw⟩;rw[hZ.inf_eq_bot,WL]at cO;exact cO
 have hZU:Z.map (eJ (p:=p) (G:=G))⊓U=⊥:=by rw[eq_bot_iff];intro v hv;obtain ⟨Nw,hv2⟩:=WM.mp hv;obtain ⟨w,hw,rfl⟩:=Xk.mp Nw;rw[ac0 w hw hv2,map_zero];exact XV _
 obtain ⟨C0,L8⟩:=Wm (Z.map (eJ (p:=p) (G:=G))⊔U)
 have sw:Z.map (eJ (p:=p) (G:=G))⊔(U⊔C0)=⊤:=by rw[← sup_assoc];exact L8.sup_eq_top
 have afm:Z.map (eJ (p:=p) (G:=G))⊓(U⊔C0)=⊥:=by have d1:=Yp (Z.map (eJ (p:=p) (G:=G))) U;rw[hZU,finrank_bot]at d1;have d2:=Wn L8;have d3:=Yp U C0;have d4:=Yp (Z.map (eJ (p:=p) (G:=G))) (U⊔C0);rw[sw,TV]at d4;rw[← Submodule.finrank_eq_zero];omega
 have hA1:lcs G 1≤(kQ Z).comap ZH:=by intro g hg;exact Zd.mpr (oZ.mpr ⟨0,Z.zero_mem,(jV.mpr hg).symm⟩)
 have hB1:lcs G 1≤(aaM (U⊔C0)).comap (b9 p G):=by intro g hg;apply Zd.mpr;apply CQ.mpr;rw[qU hg,ofMul_one];exact XV _
 refine ⟨(kQ Z).comap ZH,(aaM (U⊔C0)).comap (b9 p G),hA1,hB1,?_,?_,?_,?_,finrank (ZMod p) Z,hz,?_⟩
 ·
   refine le_antisymm ?_ (le_inf hA1 hB1)
   intro g hg
   obtain ⟨hgA,hgB⟩:=Py.mp hg
   obtain ⟨w,hw,hwg⟩:= oZ.mp (Zd.mp hgA)
   have hψ:eJ w=ZC (b9 p G g):=Nu hwg
   have aeD:ZC (b9 p G g)∈U⊔C0:=CQ.mp (Zd.mp hgB)
   have hψC:eJ w∈U⊔C0:=by rw[hψ];exact aeD
   have cO:eJ w∈Z.map (eJ (p:=p) (G:=G))⊓(U⊔C0):=WM.mpr ⟨Wj hw,hψC⟩
   rw[afm,WL]at cO
   have hw0:w=0:=ac0 w hw (by rw[cO]; exact U.zero_mem)
   have h1:ZH g=1:=by have h2:=hwg;subst hw0;exact h2.symm
   exact jV.mp h1
 ·
   rw[Yn]
   intro g _
   have hv:ZC (b9 p G g)∈Z.map (eJ (p:=p) (G:=G))⊔(U⊔C0):=by rw[sw];exact XE
   obtain ⟨y,hy,c,hc,hyc⟩:=TU.mp hv
   obtain ⟨w,hw,rfl⟩:=Xk.mp hy
   obtain ⟨a,ha⟩:=jW ((ZK w:lU p G):Abelianization G)
   have haA:a∈(kQ Z).comap ZH:=Zd.mpr (oZ.mpr ⟨w,hw,ha.symm⟩)
   have hψ:eJ w=ZC (b9 p G a):=Nu ha.symm
   have e:ZC (b9 p G (a⁻¹*g))= c:=by rw[YN,WA,ofMul_mul,ofMul_inv, ← hψ, ← hyc,neg_add_cancel_left]
   have hb:a⁻¹*g∈(aaM (U⊔C0)).comap (b9 p G):=by apply Zd.mpr;apply CQ.mpr;rw[e];exact hc
   have hm:=VR haA hb
   rwa[mul_inv_cancel_left]at hm
 ·
   intro g hg
   exact Zd.mpr (CQ.mpr (RI hg))
 ·
   intro a ha
   obtain ⟨w, -,hwa⟩:= oZ.mp (Zd.mp ha)
   apply jV.mp
   rw[map_pow, ← hwa]
   exact aap _
 ·
   have hZQ:ZB (kQ Z)=ZB Z:=by symm;apply Z9;refine T8 (λw:Z=> (⟨((ZK w.1:lU p G):Abelianization G),oZ.mpr ⟨w.1,w.2,rfl⟩⟩:kQ Z)) ⟨?_,?_⟩;(· intro w w' h;have h1:((ZK w.1:lU p G):Abelianization G)=((ZK w'.1:lU p G):Abelianization G):= congrArg (λx:kQ Z=> (x:Abelianization G)) h;exact Zn (ZK.injective (Zn h1)));· intro w w' h;obtain ⟨w,hw,rfl⟩:= oZ.mp hx;exact ⟨⟨w,hw⟩,rfl⟩
   have hZc:ZB Z=p^finrank (ZMod p) Z:=by rw[YO (K:=ZMod p),Xf]
   have e1:=Zq ((kQ Z).comap ZH)
   have e2:((kQ Z).comap ZH).index =(kQ Z).index:=Ww (H:=kQ Z) jW
   have e3:=Zq (kQ Z)
   have e4:=Zq (lcs G 1)
   have hcQ:=uj (G:=G)
   have:Finite (Abelianization G⧸kQ Z):=Zl (λx:Abelianization G=> (x:Abelianization G⧸kQ Z)) Z1
   have mC:0< (kQ Z).index:=Xl TZ
   rw[e2]at e1
   rw[← hZc, ← hZQ]
   apply YF mC
   rw[e1, ← e4, ← hcQ, ← e3]
   ring
lemma DM {A B:Subgroup G} (hB:lcs G 1≤B) (sw:A⊔B=⊤) (Nv:∀ a∈A,a^p∈lcs G 1):bZ p G≤B:=by have hcB:commutator G≤B:=(by rw[dG];exact hB);have:B.Normal:= o5 hcB;refine sup_le ?_ hcB;rw[ZE];rintro _ ⟨g,rfl⟩;have hg:g∈A⊔B:=(by rw[sw];exact ZQ g);obtain ⟨a,ha,b,hb,rfl⟩:=Subgroup.mem_sup_of_normal_right.mp hg;have h1:ZH ((a*b)^p*(b^p)⁻¹)=1:=(by rw[YN,WA,map_pow,map_pow,YN,OU, ← map_pow ZH a p,jV.mpr (Nv a ha),Ws,mul_inv_cancel]);have h2:(a*b)^p*(b^p)⁻¹∈B:=hB (jV.mp h1);have h3:=B.mul_mem h2 (B.pow_mem hb p);rwa[S9]at h3
lemma K_ [Finite G] (hG:IsPGroup p G) {A B:Subgroup G} (ND:A⊓B=lcs G 1) (hB:lcs G 1≤B) (sw:A⊔B=⊤) (Nv:∀ a∈A,a^p∈lcs G 1) (U:Submodule (ZMod p) (Additive (VQ p G))) (hUB:∀ x∈U,∃ b∈B,ZC (b9 p G b)=x) {z:ℕ} (hz:ZB A=p^z*ZB (lcs G 1)):z+finrank (ZMod p) U≤ZP G:=by
 have:Finite (VQ p G):=Zl _ cV;have hp2:2≤p:=hp.out.two_le;have hΦ:=DM hB sw Nv;have key:∀ a∈A,∀ b∈B,b9 p G a=b9 p G b→a∈lcs G 1:=by intro a ha b hb hab;have h1:a*b⁻¹∈B:=hΦ (wL.mp hab);have h2:a∈B:=(by have h3:=B.mul_mem h1 hb;rwa[S9]at h3);rw[← ND];exact Py.mpr ⟨ha,h2⟩
 have abR:ZB A≤
     ZB (ZF (λa:A=>ZC (b9 p G (a:G))))*
       ZB (lcs G 1):=by
   apply jP
   intro a
   let g:{a':A//ZC (b9 p G (a':G))=ZC (b9 p G (a:G))}→lcs G 1:=λy=> ⟨(y.1:G)*(a:G)⁻¹,key _ (A.mul_mem y.1.2 (A.inv_mem a.2)) 1 B.one_mem (by rw[WO,YN,WA,S7];exact ZC.injective y.2)⟩
   have hg:Zw g:=by intro y y' KB;have h1:(y.1:G)*(a:G)⁻¹=(y'.1:G)*(a:G)⁻¹:= congrArg Y0 KB;exact Zn (Zn (Wb h1))
   exact Z7 g hg
 have hR:p^z≤ZB (ZF (λa:A=>ZC (b9 p G (a:G)))):=by rw[hz]at abR;exact Rb abR XJ
 have eW:Zw
     (fun q:ZF (λa:A=>ZC (b9 p G (a:G)))×U=>
       (q.1:Additive (VQ p G))+(q.2:Additive (VQ p G))):=by
   rintro ⟨⟨x,a,rfl⟩,y⟩ ⟨⟨x',a',rfl⟩,y'⟩ h
   have h':ZC (b9 p G (a:G))+(y:Additive (VQ p G))=ZC (b9 p G (a':G))+(y':Additive (VQ p G)):=h
   have hd:ZC (b9 p G (a:G)) - ZC (b9 p G (a':G))=(y':Additive (VQ p G)) - y:=by rw[sub_eq_sub_iff_add_eq_add,h',add_comm]
   have hd':ZC (b9 p G ((a:G)*(a':G)⁻¹))=(y':Additive (VQ p G)) - y:=by rw[YN,WA,ofMul_mul,ofMul_inv, ← sub_eq_add_neg];exact hd
   obtain ⟨b,hb,hbe⟩:=hUB _ (U.sub_mem y'.2 y.2)
   have hpa:b9 p G ((a:G)*(a':G)⁻¹)=b9 p G b:=ZC.injective (hd'.trans hbe.symm)
   have h1:=key _ (A.mul_mem a.2 (A.inv_mem a'.2)) b hb hpa
   have h2:b9 p G ((a:G)*(a':G)⁻¹)=1:=qU h1
   have haa:b9 p G (a:G)=b9 p G (a':G):=by rw[YN,WA,S7]at h2;exact h2
   have hxa:ZC (b9 p G (a:G))=ZC (b9 p G (a':G)):= congrArg ZC haa
   have KB:(y:Additive (VQ p G))=y':=by rw[hxa]at h';exact add_left_cancel h'
   exact Vw (Zn hxa) (Zn KB)
 have cZ:=Z7 _ eW;rw[W2]at cZ;have hUc:ZB U=p^finrank (ZMod p) U:=(by rw[YO (K:=ZMod p),Xf]);have hVc:ZB (Additive (VQ p G))=p^ZP G:=Bq hG;rw[hUc,hVc]at cZ;have h3:p^(z+finrank (ZMod p) U)≤p^ZP G:=(by rw[XI];exact (Za _ hR).trans cZ);exact g8 hp2 h3
end Summand
section Mult3Cover
variable {m r1 r2 s lam m2 m3 r3 z k:ℕ}
lemma GG {G:FiniteGrp.{0}} (hG:G∈fF m r1 r2 s lam m2 m3 r3 z k):z+s≤ r1:=by have:Fact (Xi 2):=⟨ZM⟩;obtain ⟨hc,H,hH,FL, -,A,B, -,hB,ND,sw,hHB,Nv,hAc⟩:=hG;obtain ⟨cZ, -, -,gC, -,hs, -,s5, -⟩:=(jv G).mp hc;have hP:IsPGroup 2 G:=Z8 cZ;obtain ⟨u,hu⟩:=qX H FL;have dC:lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔lcs G 2:=(by rw[hu];exact hH.le);have Cw:=(jo hP u dC hs.symm).2;have cT:bT (p:=2) u≤Bm (p:=2) B:=(by unfold bT;rw[YJ];rintro _ ⟨i,rfl⟩;exact (rJ (p:=2) (K:=B)).mpr ⟨u i,hHB (by rw[← hu]; exact ZD ⟨i,rfl⟩),rfl⟩);have hUB:∀ x∈bT (p:=2) u,∃ b∈B,ZC (b9 2 G b)=x:=(λx hx =>rJ.mp (cT hx));have hz:ZB A=2^z*ZB (lcs G 1):=hAc.trans (congrArg (λx =>2^z*x) s5.symm);have h:=K_ hP ND hB sw Nv (bT (p:=2) u) hUB hz;rw[Cw,gC]at h;exact h
lemma Ho {G:FiniteGrp.{0}} (hG:G∈eO m r1 r2 s lam m2 m3 r3) (H:Subgroup G) (hH:(⊤:Subgroup G).lowerCentralSeries 1=⁅H,H⁆⊔(⊤:Subgroup G).lowerCentralSeries 2) (FL:ZP H=s):∃ z k:ℕ,r1≤z+s+lam∧z+s≤ r1∧G∈fF m r1 r2 s lam m2 m3 r3 z k:=by have:Fact (Xi 2):=⟨ZM⟩;have hG0:=hG;obtain ⟨cZ, -, -,gC, -, -,Iw,s5, -, -⟩:=hG;have hP:IsPGroup 2 G:=Z8 cZ;obtain ⟨u,hu⟩:=qX H FL;have ace:finrank (ZMod 2) (bT (p:=2) u)≤ s:=(by have h2:finrank (ZMod 2) (bT (p:=2) u)≤Zy (Fin s):= finrank_range_le_card (λi=>ZC (b9 2 G (u i)));rw[Z4]at h2;exact h2);obtain ⟨A,B,hA,hB,ND,sw,hUB,Nv,z,hz,hAc⟩:=K9 hP (bT (p:=2) u) gC Iw ace;have hHB:H≤B:=(by intro h hh;apply hUB;exact yI (p:=2) u (by rw[hu]; exact hh));have t5:=pj hP u;rw[hu,gC]at t5;have cO:G∈fF m r1 r2 s lam m2 m3 r3 z (finrank (ZMod 2) (dV (cD (p:=2) (G:=G)) (bT (p:=2) u))):=⟨hG0,H,hH,FL,t5,A,B,hA,hB,ND,sw,hHB,Nv,hAc.trans (congrArg (λx =>2^z*x) s5)⟩;exact ⟨z,_,hz,GG cO,cO⟩
lemma BZ {G:FiniteGrp.{0}} (hG:G∈eO m r1 r2 s lam m2 m3 r3):∃ z k:ℕ,r1≤z+s+lam∧z+s≤ r1∧G∈fF m r1 r2 s lam m2 m3 r3 z k:=by
 have d6:{k | ∃ H:Subgroup G,(⊤:Subgroup G).lowerCentralSeries 1=
     ⁅H,H⁆⊔(⊤:Subgroup G).lowerCentralSeries 2∧ZP H=k}.Nonempty:=
   ⟨_,⊤,(sup_eq_left.mpr (a9 (by norm_num):lcs G 2≤lcs G 1)).symm,rfl⟩
 obtain ⟨H,hH,hk⟩:=Wt d6;have hG0:=hG;obtain ⟨-, -, -, -, -,hs, -⟩:=hG0;exact Ho hG H hH (hk.trans hs)
end Mult3Cover
end Mult3
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section NSer
variable {G:Type u} [Group G]
structure afF (F:ℕ→ Subgroup G):Prop where
  normal:∀ i,(F i).Normal
  succ_le:∀ i,F (i+1)≤F i
  afD:∀ a b,⁅F a,F b⁆≤F (a+b+1)
variable {F:ℕ→ Subgroup G}
lemma Qc (g:G):g∈lcs G 0:=by rw[lcs_zero];exact ZQ g
abbrev grK (F:ℕ→ Subgroup G) (i:ℕ):Subgroup (F i):=(F (i+1)).subgroupOf (F i)
abbrev GrL (F:ℕ→ Subgroup G) (i:ℕ):Type u:=Additive (jQ 0 (F i) (grK F i))
instance aei [Finite G] (F:ℕ→ Subgroup G) (i:ℕ):Finite (GrL F i):=by have:Finite (jQ 0 (F i) (grK F i)):=Zl _ (kd (p:=0) (grK F i));exact inferInstanceAs (Finite (Additive (jQ 0 (F i) (grK F i))))
section Remark26
variable {p:ℕ}
end Remark26
lemma aY.sK {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G} (S:aY p a g) (i:Fin c) (j v:Fin (r i)) (h:j.val≤v.val):(S.dH ⟨i,j⟩ ⟨i,v⟩).val=0:=S.DY.supp ⟨i,j⟩ ⟨i,v⟩ (Ut _) (λh'=> (not_lt.mpr h) h'.2)
lemma s9 {i n:ℕ} (X:Fin n→G) (hX:∀ v,X v∈lcs G i) (d5:ZA (ZF λv=> (YB (⟨X v,hX v⟩:lcs G i):fq G i))=⊤):lcs G i≤ZA (ZF X)⊔lcs G (i+1):=by
  intro x hx;have QI:(ZA (ZF λv=> (⟨X v,hX v⟩:lcs G i))).map (ZG ((lcs G (i+1)).subgroupOf (lcs G i)))=⊤:=by rw[Xb, ← Wh];exact d5
  have cO:ZG ((lcs G (i+1)).subgroupOf (lcs G i)) (⟨x,hx⟩:lcs G i)∈
      (ZA (ZF λv=> (⟨X v,hX v⟩:lcs G i))).map
        (ZG ((lcs G (i+1)).subgroupOf (lcs G i))):=by
    rw[QI]
    exact ZQ _
  obtain ⟨y,hy,hyx⟩:=Zp.mp cO;rw[Yh,Yh,W6,ZU]at hyx;have cT:(ZA (ZF λv=> (⟨X v,hX v⟩:lcs G i))).map (lcs G i).subtype≤ZA (ZF X):=(by rw[Xb,ZE];rintro _ ⟨_,⟨v,rfl⟩,rfl⟩;exact ZD ⟨v,rfl⟩);have hyc:(y:G)∈ZA (ZF X):= cT ⟨y,hy,rfl⟩;have e:x =(y:G)*((y⁻¹*⟨x,hx⟩:lcs G i):G):=(by simp);rw[e];exact VR hyc hyx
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
lemma aaT {β1:L1→*L1→*L2} {β2:L2→*L1→*L3} (hJ:f6 β1 β2) (C:Subgroup L1) (ad4:ZA {w | ∃ u∈C,∃ v∈C,β1 u v=w}=⊤) (B9:ZA {w | ∃ z x,β2 z x =w}=⊤):ZA {w | ∃ z,∃ u∈C,β2 z u=w}=⊤:=by set K:=ZA {w | ∃ z,∃ u∈C,β2 z u=w} with hK;have hx:∀ x:L1,∀ z:L2,β2 z x∈K:=(by intro x;have cT:ZA {w | ∃ u∈C,∃ v∈C,β1 u v=w}≤K.comap (β2.flip x):=(by rw[ZE];rintro _ ⟨u,hu,v,hv,rfl⟩;rw[Xm,Zd,YG];have e:=hJ u v x;have hA:β2 (β1 v x) u∈K:=ZD ⟨_,u,hu,rfl⟩;have hB:β2 (β1 x u) v∈K:=ZD ⟨_,v,hv,rfl⟩;have e':β2 (β1 u v) x =(β2 (β1 v x) u*β2 (β1 x u) v)⁻¹:=(by rw[UB]at e;exact TE e);rw[e'];exact K.inv_mem (K.mul_mem hA hB));rw[ad4]at cT;intro z;have h:= cT (ZQ z);rwa[Zd,YG]at h);rw[Yn, ← B9,ZE];rintro _ ⟨z,x,rfl⟩;exact hx x z
lemma oB (G:Type u) [Group G]:Zu (jU G):=YP ((lcs G 3).subgroupOf (lcs G 2))
lemma KQ (G:Type u) [Group G]:ZA {w | ∃ z x,G8 G z x =w}=⊤:=by set K:=ZA {w | ∃ z x,G8 G z x =w} with hK;have cT:⁅lcs G 1,(⊤:Subgroup G)⁆≤(K.comap (jU G)).map (lcs G 2).subtype:=(by rw[Subgroup.commutator_def,ZE];rintro _ ⟨w,hw,y, -,rfl⟩;refine Zp.2 ⟨vX ⟨w,hw⟩ y,?_,rfl⟩;rw[Zd, ← rO];exact ZD ⟨_,_,rfl⟩);rw[Yn];intro q _;obtain ⟨w,rfl⟩:= oB G q;obtain ⟨w',F9,hww⟩:=Zp.1 (cT w.2);have:w'=w:=Zn hww;rw[← this];exact F9
end LfCore
section LfTransport
lemma GA {G:Type u} [Group G] {L1:Type*} [CommGroup L1]
    (e1:Abelianization G≃*L1) {r s:ℕ} (X:Fin r→G) {a:G}
    (ha:a∈ZA (X '' {j | (j:ℕ)<s})):
    e1 (ZH a)∈
      ZA ((λj=>e1 (ZH (X j))) '' {j | (j:ℕ)<s}):=by
  have cT:ZA (X '' {j | (j:ℕ)<s})≤
      (ZA ((λj=>e1 (ZH (X j))) '' {j | (j:ℕ)<s})).comap
        (e1.toMonoidHom.comp ZH):=by
    rw[ZE]
    rintro _ ⟨j,hj,rfl⟩
    rw[Xm,Zd]
    exact ZD ⟨j,hj,rfl⟩
  exact Zd.mp (cT ha)
lemma Eo {G:Type u} [Group G] {L1 L2:Type*} [CommGroup L1] [CommGroup L2]
    (e1:Abelianization G≃*L1) (e2:g5 G≃*L2) {r s:ℕ} (X:Fin r→G)
    (dC:lcs G 1≤⁅ZA (X '' {j | (j:ℕ)<s}),
      ZA (X '' {j | (j:ℕ)<s})⁆⊔lcs G 2):
    Subgroup.closure {w | ∃ u∈ZA
        ((λj=>e1 (ZH (X j))) '' {j | (j:ℕ)<s}),
      ∃ u'∈ZA ((λj=>e1 (ZH (X j))) '' {j | (j:ℕ)<s}),
        r9 e1 e2 u u'=w}=⊤:=by
  set K :=ZA {w | ∃ u∈ZA
        ((λj=>e1 (ZH (X j))) '' {j | (j:ℕ)<s}),
      ∃ u'∈ZA ((λj=>e1 (ZH (X j))) '' {j | (j:ℕ)<s}),r9 e1 e2 u u'=w} with hK
  have hM:lcs G 1≤(K.comap (e2.toMonoidHom.comp (gG G))).map (lcs G 1).subtype:=by refine dC.trans (sup_le ?_ ?_);(· rw[YC];intro a ha b hb;refine Zp.2 ⟨cw a b,?_,rfl⟩;rw[Zd,Y5];have e:e2.toMonoidHom (gG G (cw a b))=r9 e1 e2 (e1 (ZH a)) (e1 (ZH b)):=(Ew e1 e2 a b).symm;rw[e];exact ZD ⟨_,GA e1 X ha,_,GA e1 X hb,rfl⟩);· intro x hx;have Mj:x∈lcs G 1:=a9 (by norm_num) hx;refine Zp.2 ⟨⟨x,Mj⟩,?_,rfl⟩;rw[Zd,Y5];have h1:gG G ⟨x,Mj⟩=1:=(j7 _).2 hx;rw[h1,WO];exact K.one_mem
  rw[Yn]
  intro q _
  obtain ⟨w,hw⟩:=n3 (e2.symm q)
  obtain ⟨w',F9,hww⟩:=Zp.1 (hM w.2)
  have ae1:w'=w:=Zn hww
  rw[ae1,Zd,Y5,hw]at F9
  simpa using F9
lemma Qb {G:Type u} [Group G] {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3] (e1:Abelianization G≃*L1) (e2:g5 G≃*L2) (e3:po G≃*L3):ZA {w | ∃ z x,vH e1 e2 e3 z x =w}=⊤:=by have cT:ZA {w | ∃ z x,G8 G z x =w}≤(ZA {w | ∃ z x,vH e1 e2 e3 z x =w}).comap e3.toMonoidHom:=(by rw[ZE];rintro _ ⟨z,x,rfl⟩;rw[Xm,Zd];refine ZD ⟨e2 z,e1 x,?_⟩;simp[rH]);rw[KQ G]at cT;rw[Yn];intro q _;have h:= cT (ZQ (e3.symm q));rw[Zd]at h;simpa using h
lemma NG {G:Type u} [Group G] {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2]
    [CommGroup L3] (e1:Abelianization G≃*L1) (e2:g5 G≃*L2) (e3:po G≃*L3)
    {r s:ℕ} (X:Fin r→G)
    (dC:lcs G 1≤⁅ZA (X '' {j | (j:ℕ)<s}),
      ZA (X '' {j | (j:ℕ)<s})⁆⊔lcs G 2):
    Subgroup.closure {w | ∃ z,∃ u∈ZA
        ((λj=>e1 (ZH (X j))) '' {j | (j:ℕ)<s}),
      vH e1 e2 e3 z u=w}=⊤:=
  aaT (JX e1 e2 e3) _ (Eo e1 e2 X dC) (Qb e1 e2 e3)
def EU {L1 L2:Type*} [CommGroup L1] [CommGroup L2] (L3:Type*) [CommGroup L3] {r :ℕ}
    (s:ℕ) (g:Fin r→ L1) (D:Finset (Fin r×Fin r)) (v:Fin r×Fin r→ L2):
    Set ((L1→*L1→*L2)×(L2→*L1→*L3)):=
  {β | iw β.1∧
    ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
      ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
    f6 β.1 β.2∧
    ZA {w | ∃ z,∃ u∈ZA (g '' {j | (j:ℕ)<s}),β.2 z u=w}=⊤∧
    ∀ q∈D,β.1 (g q.1) (g q.2)=v q}
lemma aar {G:Type u} [Group G] {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2]
    [CommGroup L3] (e1:Abelianization G≃*L1) (e2:g5 G≃*L2) (e3:po G≃*L3)
    {r s:ℕ} (X:Fin r→G) (g:Fin r→ L1) (hg:∀ j,e1 (ZH (X j))=g j)
    (dC:lcs G 1≤⁅ZA (X '' {j | (j:ℕ)<s}),
      ZA (X '' {j | (j:ℕ)<s})⁆⊔lcs G 2)
    (D:Finset (Fin r×Fin r)) (v:Fin r×Fin r→ L2)
    (hv:∀ q∈D,e2 (gG G (cw (X q.1) (X q.2)))=v q):
    (r9 e1 e2,vH e1 e2 e3)∈EU L3 s g D v:=by
  have hgX:g=λj=>e1 (ZH (X j)):= funext λj=> (hg j).symm
  subst hgX
  rw[EU,UU]
  refine ⟨ab1 e1 e2,Eo e1 e2 X dC,JX e1 e2 e3,NG e1 e2 e3 X dC,λq hq=>?_⟩
  show r9 e1 e2 (e1 (ZH (X q.1))) (e1 (ZH (X q.2)))=v q
  rw[Ew]
  exact hv q hq
end LfTransport
section LfPresent
def lC {n:ℕ} (p:ℕ) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ) (j:Fin n):Fin n→ℤ:=
  λi=>if i=j then (p:ℤ)^a j else if i<j then -(b j i:ℤ) else 0
def iO {n:ℕ} (p:ℕ) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ):AddSubgroup (Fin n→ℤ):=AddSubgroup.closure (ZF (lC p a b))
lemma aa5 {n p:ℕ} (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ) (j:Fin n):lC p a b j j=(p:ℤ)^a j:=by unfold lC;rw[if_pos rfl]
lemma QZ {n p:ℕ} (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ) {i j:Fin n} (h:j< i):lC p a b j i=0:=by unfold lC;rw[if_neg h.ne',if_neg (not_lt.mpr h.le)]
lemma abw {n p:ℕ} (hp:0<p) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ)
    (x :Fin n→ℤ):∃ w:Fin n→ℤ,(∀ j,0≤w j∧w j< (p:ℤ)^a j)∧
      x - w∈iO p a b:=by
 have key:∀ k:ℕ,∃ w:Fin n→ℤ,
     (∀ j:Fin n,n≤(j:ℕ)+k→0≤w j∧w j< (p:ℤ)^a j)∧
       x - w∈iO p a b:=by
  intro k
  induction k with
  | zero=>
    refine ⟨x,λj hj=>absurd hj (by have:=j.isLt; omega),?_⟩
    rw[sub_self]
    exact (iO p a b).zero_mem
  | succ k ih=>
    obtain ⟨w,hw,hx⟩:=ih
    by_cases hk:k<n
    · obtain ⟨jk,ae8⟩:∃ jk:Fin n,(jk:ℕ)=n - 1 - k:=⟨⟨n - 1 - k,by omega⟩,rfl⟩;have acR:(0:ℤ)< (p:ℤ)^a jk:=Y7 (by exact_mod_cast hp) _;obtain ⟨q,hq⟩:∃ q:ℤ,q=w jk/(p:ℤ)^a jk:=⟨_,rfl⟩;refine ⟨w - q•lC p a b jk,λj hj=>?_,?_⟩;(· by_cases F7:j=jk;(· rw[F7];have e:(w - q•lC p a b jk) jk=w jk % (p:ℤ)^a jk:=(by rw[Sa,T9,aa5,smul_eq_mul,hq];have h:=Int.mul_ediv_add_emod (w jk) ((p:ℤ)^a jk);linear_combination -h);rw[e];exact ⟨Ot _ acR.ne',ON _ acR⟩);· rw[F7];have f8:jk<j:=XS.mpr (by omega);have h0:(w - q•lC p a b jk) j=w j:=(by rw[Sa,T9,QZ a b f8,smul_zero,sub_zero]);rw[h0];exact hw j (by omega));· by_cases F7:j=jk;rw[e];have cO:lC p a b jk∈iO p a b:=AddSubgroup.subset_closure ⟨jk,rfl⟩;exact (iO p a b).add_mem hx (zsmul_mem cO q)
    · obtain ⟨jk,ae8⟩:∃ jk:Fin n,(jk:ℕ)=n - 1 - k:=⟨⟨n - 1 - k,by omega⟩,rfl⟩
 obtain ⟨w,hw,hx⟩:=key n
 exact ⟨w,λj=>hw j (by omega),hx⟩
lemma Gm {n p:ℕ} (hp:0<p) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ):
    Zu (λe:(j:Fin n)→Fin (p^a j)=>
      (ZR (λj=> ((e j:ℕ):ℤ)):(Fin n→ℤ)⧸iO p a b)):=by
    intro q
    obtain ⟨x,rfl⟩:=Uh q
    obtain ⟨w,hw,hxw⟩:=abw hp a b x
    have adk:∀ j,((w j).toNat:ℤ)=w j:=λj=>Int.toNat_of_nonneg (hw j).1
    have f8:∀ j,(w j).toNat<p^a j:=by intro j;have h1:((w j).toNat:ℤ)< ((p^a j:ℕ):ℤ):=(by rw[adk j,Nat.cast_pow];exact (hw j).2);exact_mod_cast h1
    refine ⟨λj=> ⟨(w j).toNat,f8 j⟩,?_⟩
    have acC:(λj=> (((w j).toNat:ℕ):ℤ))=w:= funext adk
    show ZR (λj=> (((w j).toNat:ℕ):ℤ))=ZR x
    rw[acC,Ow]
    have e: -w+x =x - w:=by abel
    rw[e]
    exact hxw
lemma nO {n p:ℕ} (a:Fin n→ℕ):ZB ((j:Fin n)→Fin (p^a j))=p^∑ j,a j:=by rw[YD,OL];simp only[Z4];rw[XG]
lemma n9 {n p:ℕ} (hp:0<p) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ):
    Finite ((Fin n→ℤ)⧸iO p a b)∧
      ZB ((Fin n→ℤ)⧸iO p a b)≤p^∑ j,a j:=by
 have kF:=Gm hp a b
 refine ⟨Zl _ kF,?_⟩
 rw[← nO (p:=p) a]
 exact YV _ kF
variable {L:Type*} [CommGroup L]
def j6 {n:ℕ} (y:Fin n→ L):(Fin n→ℤ)→+Additive L where
  toFun x:=∑ j,x j•ZC (y j)
  map_zero':=by simp
  map_add' x x':=by simp only[V0,add_smul,WG]
lemma zL {n:ℕ} (y:Fin n→ L) (x:Fin n→ℤ):j6 y x =∑ j,x j•ZC (y j):=rfl
lemma rS {n:ℕ} (y:Fin n→ L) (j:Fin n):j6 y (Y4 j 1)=ZC (y j):=by rw[zL,U4 j];(· simp);(· intro i _ hi;simp[hi]);· intro h;exact absurd (Ze j) h
lemma abu {n p:ℕ} (y:Fin n→ L) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ) (j:Fin n):
    j6 y (lC p a b j)=((p:ℤ)^a j)•ZC (y j) -
      ∑ i∈Zb.filter (λi=>i<j),(b j i:ℤ)•ZC (y i):=by
  have hpt:∀ i,lC p a b j i•ZC (y i)=
      (if i=j then ((p:ℤ)^a i)•ZC (y i) else 0) -
        (if i<j then (b j i:ℤ)•ZC (y i) else 0):=by
    intro i
    unfold lC
    by_cases h1:i=j
    · subst h1;simp
    · by_cases h2:i<j;(· simp[h1,h2]);· simp[h1,h2]
  rw[zL,Z6 rfl (λi _=>hpt i),Rr,Finset.sum_ite_eq',if_pos (Ze j),Xo]
lemma Fj {n p:ℕ} (y:Fin n→ L) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ) (j:Fin n) (nU:(p^a j)•ZC (y j)=∑ i∈Zb.filter (λi=>i<j),b j i•ZC (y i)):j6 y (lC p a b j)=0:=by rw[abu, ← Nat.cast_pow,natCast_zsmul];simp only[natCast_zsmul];rw[nU,sub_self]
lemma MY [Finite L] {n p:ℕ} (hp:0<p) (a:Fin n→ℕ)
    (b:Fin n→Fin n→ℕ) (y:Fin n→ L) (hy:ZA (ZF y)=⊤)
    (hL:ZB L=p^∑ j,a j) (nU:∀ j,j6 y (lC p a b j)=0):
    ∃ φ :((Fin n→ℤ)⧸iO p a b)≃+Additive L,
      (∀ j,φ (ZR (Y4 j 1))=ZC (y j))∧
        ∀ x,φ (ZR x)=j6 y x:=by
 have cT:iO p a b≤(j6 y).ker :=by rw[iO,AddSubgroup.closure_le];rintro _ ⟨j,rfl⟩;exact AddMonoidHom.mem_ker.2 (nU j)
 let φ:= Ox (iO p a b) (j6 y) cT
 have hs :∀ z:L,∃ x,j6 y x =ZC z:=by
  let T :Subgroup L:=
    { carrier :={z | ∃ x,j6 y x =ZC z}
      mul_mem':=by rintro z z' ⟨x,hx⟩ ⟨x',pW⟩;exact ⟨x+x',by rw[map_add,hx,pW,ofMul_mul]⟩
      one_mem':=⟨0,by rw[map_zero,ofMul_one]⟩
      inv_mem':=by
        rintro z ⟨x,hx⟩
        exact ⟨-x,by rw[map_neg,hx,ofMul_inv]⟩ }
  have hT:ZA (ZF y)≤T:=(by rw[ZE];rintro _ ⟨j,rfl⟩;exact ⟨Y4 j 1,rS y j⟩);rw[hy]at hT;intro z;obtain ⟨x,hx⟩:=hT (ZQ z);exact ⟨x,hx⟩
 have kF:Zu φ:=by intro z;obtain ⟨x,hx⟩:=hs (ZK z);exact ⟨ZR x,hx⟩
 obtain ⟨GO,cZ⟩:=n9 hp a b
 have hLA:ZB L=ZB (Additive L):=Z9 ZC
 have acu:TB φ:=by refine (Te φ).2 ⟨kF,le_antisymm ?_ ?_⟩;(· rw[← hLA,hL];exact cZ);· rw[← hLA,hL]
 refine ⟨AddEquiv.ofBijective φ acu,λj=>?_,λx =>rfl⟩
 have h1:φ (ZR (Y4 j 1))=j6 y (Y4 j 1):=rfl
 show φ (ZR (Y4 j 1))=ZC (y j)
 rw[h1,rS]
lemma JQ {n p:ℕ} (hp:0<p) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ)
    (φ:((Fin n→ℤ)⧸iO p a b)≃+Additive L) (hL:ZB L=p^∑ j,a j)
    (e e':Fin n→ℕ) (he:∀ j,e j<p^a j) (he':∀ j,e' j<p^a j)
    (h :(ZR (λj=> (e j:ℤ)):(Fin n→ℤ)⧸iO p a b)=
      ZR (λj=> (e' j:ℤ))):e=e':=by
  have cZ:ZB ((j:Fin n)→Fin (p^a j))=ZB ((Fin n→ℤ)⧸iO p a b):=by rw[nO, ← hL];exact (Z9 (ZC:L≃ Additive L)).trans (Z9 φ.toEquiv).symm
  have acu:=(Te _).2 ⟨Gm hp a b,cZ⟩
  have key:(λj=> (⟨e j,he j⟩:Fin (p^a j)))=λj=> ⟨e' j,he' j⟩:=acu.1 h
  funext j
  exact congrArg SN (congrFun key j)
end LfPresent
section LfSimsLift
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G}
lemma aY.vq (S:aY p a g) (i:Fin c) {x:G} (hx:x∈lcs G i):x∈Bn g i (r i):=by have h:=s9 (λv:Fin (r i)=>g ⟨i,v⟩) (λv=>S.mem ⟨i,v⟩) (S.gen i) hx;have qg:ZA (ZF λv:Fin (r i)=>g ⟨i,v⟩)≤ZA {x | ∃ v:Fin (r i),v.val< r i∧g ⟨i,v⟩=x}:=(by apply ZW;rintro _ ⟨v,rfl⟩;exact ⟨v,v.isLt,rfl⟩);exact sup_le_sup_right qg (lcs G ((i:ℕ)+1)) h
lemma aY.oD (S:aY p a g) (i:Fin c) {x:G}
    (hx:x∈lcs G i):
    x = c9 g (λh=> (S.nf.coord x h).val) i*
      (ZV λu:Fin c=>
        if i<u then c9 g (λh=> (S.nf.coord x h).val) u else 1).prod:=by
  obtain ⟨Nm,qv⟩:=S.nf.rF i (r i) x (S.vq i hx)
  refine qv.symm.trans (kA c (c9 g λh=> (S.nf.coord x h).val) i λu hu=>?_)
  unfold c9
  refine WC λz hz=>?_
  rw[XH]at hz
  obtain ⟨v,rfl⟩:=hz
  have h0:(S.nf.coord x ⟨u,v⟩).val=0:=Nm ⟨u,v⟩ (XD hu)
  show g ⟨u,v⟩^(S.nf.coord x ⟨u,v⟩).val=1
  rw[h0,XC]
def xG (hp:0<p) (i:Fin c) (e:Fin (r i)→ℕ) (he:∀ v,e v<p^a ⟨i,v⟩)
    (dc:(h:aR c r)→Fin (p^a h)):(h:aR c r)→Fin (p^a h)
  | ⟨i',v⟩=>if hh:i'=i then ⟨e (hh▸v),by subst hh; exact he v⟩
      else if i< i' then dc ⟨i',v⟩ else ⟨0,Y7 hp _⟩
lemma Q3 (hp:0<p) (i:Fin c) (e:Fin (r i)→ℕ) (he:∀ v,e v<p^a ⟨i,v⟩) (dc:(h:aR c r)→Fin (p^a h)) (v:Fin (r i)):(xG hp i e he dc ⟨i,v⟩).val=e v:=by rw[xG,dif_pos rfl];try rfl
lemma abI (hp:0<p) (i:Fin c) (e:Fin (r i)→ℕ) (he:∀ v,e v<p^a ⟨i,v⟩) (dc:(h:aR c r)→Fin (p^a h)) {u:Fin c} (hu:u< i) (v:Fin (r u)):(xG hp i e he dc ⟨u,v⟩).val=0:=by rw[xG,dif_neg hu.ne,if_neg (not_lt.mpr hu.le)]
lemma abV (hp:0<p) (i:Fin c) (e:Fin (r i)→ℕ) (he:∀ v,e v<p^a ⟨i,v⟩) (dc:(h:aR c r)→Fin (p^a h)) {u:Fin c} (hu:i<u) (v:Fin (r u)):xG hp i e he dc ⟨u,v⟩=dc ⟨u,v⟩:=by rw[xG,dif_neg hu.ne',if_pos hu]
lemma aY.Bh (S:aY p a g) (hp:0<p) (i:Fin c) (e:Fin (r i)→ℕ) (he:∀ v,e v<p^a ⟨i,v⟩) {d:G} (hd:d∈lcs G ((i:ℕ)+1)) (hlast:(i:ℕ)+1<c∨lcs G ((i:ℕ)+1)=⊥) (v:Fin (r i)):(S.nf.coord ((ZV λw=>g ⟨i,w⟩^e w).prod*d) ⟨i,v⟩).val=e v:=by
  have hdi:d∈lcs G i:=a9 (Xd _) hd;have adi:jM g (λh=> (S.nf.coord d h).val)=d:=(S.nf.rF i (r i) d (S.vq i hdi)).2;have hdc:∀ h:aR c r,h.1≤ i→(S.nf.coord d h).val=0:=(by rcases hlast with (h1 | tq);(· intro h hh;have sw:=(S.nf.rF ⟨(i:ℕ)+1,h1⟩ (r ⟨(i:ℕ)+1,h1⟩) d (S.vq ⟨(i:ℕ)+1,h1⟩ hd)).1;exact sw h (XD (XS.mpr (VL (T7.mp hh)))));· have hd1:d=1:=(by rw[tq]at hd;exact WV.mp hd);intro h _;have hZ:jM g (λh=> ((⟨0,Y7 hp _⟩:Fin (p^a h)):ℕ))=1:=(by unfold jM;refine WC (λz hz=>?_);rw[XH]at hz;obtain ⟨u,rfl⟩:=hz;unfold c9;refine WC (λz hz=>?_);rw[XH]at hz;obtain ⟨w,rfl⟩:=hz;exact XC _);have hu:S.nf.coord (jM g (λh=> ((⟨0,Y7 hp _⟩:Fin (p^a h)):ℕ)))=(λh=> ⟨0,Y7 hp _⟩:=S.nf.uniq _);rw[hZ, ← hd1]at hu;rw[hu]);obtain ⟨E,hE⟩:∃ E,E=xG hp i e he (S.nf.coord d):=⟨_,rfl⟩;have hEi:∀ w,(E ⟨i,w⟩).val=e w:=(by intro w;rw[hE];exact Q3 hp i e he _ w);have afn:∀ u,u< i→∀ w,(E ⟨u,w⟩).val=0:=(by intro u hu w;rw[hE];exact abI hp i e he _ hu w);have aev:∀ u,i<u→∀ w,E ⟨u,w⟩=S.nf.coord d ⟨u,w⟩:=(by intro u hu w;rw[hE];exact abV hp i e he _ hu w);have hs:=kA c (c9 g λh=> (E h).val) i λu hu=>(by unfold c9;refine WC (λz hz=>?_);rw[XH]at hz;obtain ⟨w,rfl⟩:=hz;show g ⟨u,w⟩^(E ⟨u,w⟩).val=1;rw[afn u hu w,XC]);have hd':=kA c (c9 g λh=> (S.nf.coord d h).val) i λu hu=>(by unfold c9;refine WC (λz hz=>?_);rw[XH]at hz;obtain ⟨w,rfl⟩:=hz;show g ⟨u,w⟩^(S.nf.coord d ⟨u,w⟩).val=1;rw[hdc ⟨u,w⟩ hu.le,XC]);have vh:c9 g (λh=> (S.nf.coord d h).val) i=1:=(by unfold c9;refine WC (λz hz=>?_);rw[XH]at hz;obtain ⟨w,rfl⟩:=hz;show g ⟨i,w⟩^(S.nf.coord d ⟨i,w⟩).val=1;rw[hdc ⟨i,w⟩ YI,XC]);have hbi:c9 g (λh=> (E h).val) i=(ZV λw=>g ⟨i,w⟩^e w).prod:=by simp only[c9,hEi]
  have gd:(ZV λu:Fin c=>
        if i<u then c9 g (λh=> (E h).val) u else 1).prod=
      (ZV λu:Fin c=>
        if i<u then c9 g (λh=> (S.nf.coord d h).val) u else 1).prod:=by
    congr 2
    funext u
    by_cases hu:i<u
    · rw[if_pos hu,if_pos hu];simp only[c9,aev u hu]
    · rw[if_pos hu,if_pos hu]
  have hdd:d=(ZV λu:Fin c=>
        if i<u then c9 g (λh=> (S.nf.coord d h).val) u else 1).prod:=by
    have h2:=adi.symm.trans hd'
    rwa[vh,Ws]at h2
  have aep :jM g (λh=> (E h).val)=(ZV λw=>g ⟨i,w⟩^e w).prod*d:=by
    calc jM g (λh=> (E h).val)
        = c9 g (λh=> (E h).val) i*(ZV λu:Fin c=>
          if i<u then c9 g (λh=> (E h).val) u else 1).prod:=hs
      _=_:=by rw[hbi,gd, ← hdd]
  have hu:=S.nf.uniq E;rw[aep]at hu;rw[hu];exact hEi v
lemma aY.C8 (S:aY p a g) (hp:0<p) (i:Fin c) (hlast:(i:ℕ)+1<c∨lcs G ((i:ℕ)+1)=⊥):ZB (fq G i)=p^∑ v:Fin (r i),a ⟨i,v⟩:=by
 have hB:∀ e:(v:Fin (r i))→Fin (p^a ⟨i,v⟩),(ZV λw=>g ⟨i,w⟩^(e w).val).prod∈lcs G i:=λe=>W8 _ λz hz=>by rw[XH]at hz;obtain ⟨w,rfl⟩:=hz;exact X4 _ (S.mem ⟨i,w⟩) _
 let β:((v:Fin (r i))→Fin (p^a ⟨i,v⟩))→ fq G i:=(λe=>YB (⟨(ZV λw=>g ⟨i,w⟩^(e w).val).prod,hB e⟩:lcs G i));have eW:Zw β:=by intro e e' hee;have aeA:(YB (⟨(ZV λw=>g ⟨i,w⟩^(e w).val).prod,hB e⟩:lcs G i):fq G i)=YB (⟨(ZV λw=>g ⟨i,w⟩^(e' w).val).prod,hB e'⟩:lcs G i):=hee;have h1:=ZU.mp (W6.mp aeA);have hd:((ZV λw=>g ⟨i,w⟩^(e w).val).prod)⁻¹*(ZV λw=>g ⟨i,w⟩^(e' w).val).prod∈lcs G ((i:ℕ)+1):=h1;funext v;apply YQ;have l8:=S.Bh hp i (λw=> (e w).val) (λw=> (e w).isLt) hd hlast v;have vP:=S.Bh hp i (λw=> (e' w).val) (λw=> (e' w).isLt) (Ym _) hlast v;beta_reduce at l8 vP;rw[Uj]at vP;rw[mul_inv_cancel_left]at l8;exact l8.symm.trans vP
 have kF : Zu β:=by
  intro q;obtain ⟨⟨x,hx⟩,rfl⟩:=Z1 q;refine ⟨λw=>S.nf.coord x ⟨i,w⟩,?_⟩;show (YB _:fq G i)=YB _;rw[W6,ZU];have hl:=S.oD i hx;have gd:=m4 g S.mem (λh=> (S.nf.coord x h).val) i;show (c9 g (λh=> (S.nf.coord x h).val) i)⁻¹*x∈lcs G ((i:ℕ)+1)
  have e1 : (c9 g (λh=> (S.nf.coord x h).val) i)⁻¹*x =
      (ZV λu:Fin c=>if i<u then
        c9 g (λh=> (S.nf.coord x h).val) u else 1).prod:=by
    calc _ = (c9 g (λh=> (S.nf.coord x h).val) i)⁻¹*
          (c9 g (λh=> (S.nf.coord x h).val) i*(ZV λu:Fin c=>
            if i<u then c9 g (λh=> (S.nf.coord x h).val) u else 1).prod):=by
          rw[← hl]
      _=_:=inv_mul_cancel_left _ _
  rw[e1];exact gd
 rw[← Z9 (T8 β ⟨eW,kF⟩),YD,OL];simp only[Z4];rw[XG]
lemma IQ {K:Subgroup G} {M:Type*} [Monoid M] (π:K→*M) {n:ℕ} (f:Fin n→G) (hf:∀ v,f v∈K) (h:(ZV f).prod∈K):π ⟨(ZV f).prod,h⟩=(ZV λv=>π ⟨f v,hf v⟩).prod:=by have e:(⟨(ZV f).prod,h⟩:K)=(ZV λv=> (⟨f v,hf v⟩:K)).prod:=(by apply Zn;rw[SubmonoidClass.coe_list_prod,UG];try rfl);rw[e,Ri,UG];try rfl
lemma aY.p8 (S:aY p a g) (i:Fin c) {L:Type*} [CommGroup L] (π:lcs G i→*L) (kC:∀ x:lcs G i,(x:G)∈lcs G ((i:ℕ)+1)→π x =1) (e:Fin (r i)→ℕ) {d:G} (hd:d∈lcs G ((i:ℕ)+1)) {x:G} (hx:x∈lcs G i) (Dw:x =(ZV λv=>g ⟨i,v⟩^e v).prod*d):π ⟨x,hx⟩=∏ v,π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩^e v:=by have hf:∀ v,g ⟨i,v⟩^e v∈lcs G i:=(λv=>X4 _ (S.mem ⟨i,v⟩) _);have hB:(ZV λv=>g ⟨i,v⟩^e v).prod∈lcs G i:=W8 _ λz hz=>(by rw[XH]at hz;obtain ⟨v,rfl⟩:=hz;exact hf v);have hdi:d∈lcs G i:=a9 (Xd _) hd;have e1:(⟨x,hx⟩:lcs G i)=⟨_,hB⟩*⟨d,hdi⟩:=Zn Dw;rw[e1,YN,kC ⟨d,hdi⟩ hd,Uj,IQ π _ hf hB,Ov];refine Tv rfl (λv _=>?_);rw[← map_pow];exact congrArg π (Zn (by simp))
lemma aY.abD (S:aY p a g) (i:Fin c) {L:Type*} [CommGroup L]
    (π:lcs G i→*L) (kC:∀ x:lcs G i,(x:G)∈lcs G ((i:ℕ)+1)→π x =1)
    (j:Fin (r i)):
    π ⟨g ⟨i,j⟩,S.mem ⟨i,j⟩⟩^(p^a ⟨i,j⟩)=
      ∏ v∈Zb.filter (λv:Fin (r i)=>v<j),
        π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩^(S.dH ⟨i,j⟩ ⟨i,v⟩).val:=by
  have hpow:=S.DY.pow i j
  have gd:=m4 g S.mem (λh=> (S.dH ⟨i,j⟩ h).val) i
  have cO:g ⟨i,j⟩^p^a ⟨i,j⟩∈lcs G i:=X4 _ (S.mem ⟨i,j⟩) _
  have hb:=S.p8 i π kC (λv=> (S.dH ⟨i,j⟩ ⟨i,v⟩).val) gd cO hpow
  rw[← map_pow]
  have e1:(⟨g ⟨i,j⟩,S.mem ⟨i,j⟩⟩:lcs G i)^(p^a ⟨i,j⟩)=⟨_,cO⟩:=Zn (V7 _ _)
  rw[e1,hb,Finset.prod_filter]
  refine Tv rfl λv _=>?_
  by_cases hv:v<j
  · rw[if_pos hv]
  · rw[if_pos hv]
lemma aY.vG (S:aY p a g) (hp:0<p) (i:Fin c) (hlast:(i:ℕ)+1<c∨lcs G ((i:ℕ)+1)=⊥) {L:Type*} [CommGroup L] (π:lcs G i→*L) (hπ:Zu π) (kC:∀ x:lcs G i,π x =1↔(x:G)∈lcs G ((i:ℕ)+1)):ZB L=p^∑ v:Fin (r i),a ⟨i,v⟩:=by have adP:π.ker=(lcs G ((i:ℕ)+1)).subgroupOf (lcs G i):=(by ext x;rw[Zm,ZU,kC]);rw[← S.C8 hp i hlast];exact (Z9 ((QuotientGroup.quotientMulEquivOfEq adP).symm.trans (Xw π hπ)).toEquiv).symm
lemma aY.tA (S:aY p a g) (hp:0<p) (i:Fin c)
    (hlast:(i:ℕ)+1<c∨lcs G ((i:ℕ)+1)=⊥) {L:Type*} [CommGroup L] [Finite L]
    (π:lcs G i→*L) (hπ:Zu π)
    (kC:∀ x:lcs G i,π x =1↔(x:G)∈lcs G ((i:ℕ)+1))
    (b:Fin (r i)→Fin (r i)→ℕ) (hb:∀ j v,(S.dH ⟨i,j⟩ ⟨i,v⟩).val=b j v):
    ∃ φ :((Fin (r i)→ℤ)⧸iO p (λv=>a ⟨i,v⟩) b)≃+Additive L,
      ∀ x:Fin (r i)→ℤ,φ (ZR x)=
        j6 (λv=>π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩) x:=by
  have acP:∀ x:lcs G i,(x:G)∈lcs G ((i:ℕ)+1)→π x =1:=λx hx => (kC x).2 hx
  have d5:ZA (ZF λv=>π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩)=⊤:=by rw[Yn];intro z _;obtain ⟨⟨x,hx⟩,rfl⟩:=hπ z;rw[S.p8 i π acP (λv=> (S.nf.coord x ⟨i,v⟩).val) (m4 g S.mem (λh=> (S.nf.coord x h).val) i) hx (S.oD i hx)];exact Subgroup.prod_mem _ λv _=>X4 _ (ZD (SG v)) _
  have cZ:=S.vG hp i hlast π hπ kC
  have nU:∀ j,j6 (λv=>π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩) (lC p (λv=>a ⟨i,v⟩) b j)=0:=by intro j;apply Fj;beta_reduce;rw[← ofMul_pow,S.abD i π acP j,ofMul_prod];simp only[ofMul_pow,hb]
  obtain ⟨φ, -,hφ⟩:=MY hp _ b _ d5 cZ nU
  exact ⟨φ,hφ⟩
lemma aY.rW (S:aY p a g) (i:Fin c) {L:Type*}
    [CommGroup L] (π:lcs G i→*L)
    (kC:∀ x:lcs G i,(x:G)∈lcs G ((i:ℕ)+1)→π x =1)
    (b:Fin (r i)→Fin (r i)→ℕ)
    (φ:((Fin (r i)→ℤ)⧸iO p (λv=>a ⟨i,v⟩) b)≃+Additive L)
    (hφ:∀ x:Fin (r i)→ℤ,φ (ZR x)=j6 (λv=>π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩) x) {x:G} (hx:x∈lcs G i):
    φ (ZR (λv=> ((S.nf.coord x ⟨i,v⟩:ℕ):ℤ)))=
      ZC (π ⟨x,hx⟩):=by
  rw[hφ,zL,S.p8 i π kC (λv=> (S.nf.coord x ⟨i,v⟩).val) (m4 g S.mem (λh=> (S.nf.coord x h).val) i) hx (S.oD i hx),ofMul_prod]
  simp only[ofMul_pow,natCast_zsmul]
lemma aY.MQ [Finite G] (S:aY p a g) (hp:0<p) (h0:0<c)
    (hlast:1<c∨lcs G 1=⊥) (b:Fin (r ⟨0,h0⟩)→Fin (r ⟨0,h0⟩)→ℕ)
    (hb:∀ j v,(S.dH ⟨⟨0,h0⟩,j⟩ ⟨⟨0,h0⟩,v⟩).val=b j v):
    ∃ φ :((Fin (r ⟨0,h0⟩)→ℤ)⧸iO p (λv=>a ⟨⟨0,h0⟩,v⟩) b)≃+
        Additive (Abelianization G),
      ∀ x,φ (ZR x)=j6 (λv=>
        (ZH.comp (lcs G 0).subtype) ⟨g ⟨⟨0,h0⟩,v⟩,S.mem ⟨⟨0,h0⟩,v⟩⟩) x:=by
  refine S.tA hp ⟨0,h0⟩ hlast (ZH.comp (lcs G 0).subtype) ?_ ?_ b hb
  · intro z;obtain ⟨x,rfl⟩:=jI z;exact ⟨⟨x,Qc x⟩,rfl⟩
  · intro x;rw[Y5,Ue, ← Zm,X6,dG];try exact Vt
lemma aY.Nj [Finite G] (S:aY p a g) (hp:0<p) (h1:1<c) (hlast:2<c∨lcs G 2=⊥) (b:Fin (r ⟨1,h1⟩)→Fin (r ⟨1,h1⟩)→ℕ) (hb:∀ j v,(S.dH ⟨⟨1,h1⟩,j⟩ ⟨⟨1,h1⟩,v⟩).val=b j v):∃ φ:((Fin (r ⟨1,h1⟩)→ℤ)⧸iO p (λv=>a ⟨⟨1,h1⟩,v⟩) b)≃+Additive (g5 G),∀ x,φ (ZR x)=j6 (λv=>gG G ⟨g ⟨⟨1,h1⟩,v⟩,S.mem ⟨⟨1,h1⟩,v⟩⟩) x:=S.tA hp ⟨1,h1⟩ hlast (gG G) n3 (λx =>j7 x) b hb
lemma aY.M4 [Finite G] (S:aY p a g) (hp:0<p) (h2:2<c) (hlast:3<c∨lcs G 3=⊥) (b:Fin (r ⟨2,h2⟩)→Fin (r ⟨2,h2⟩)→ℕ) (hb:∀ j v,(S.dH ⟨⟨2,h2⟩,j⟩ ⟨⟨2,h2⟩,v⟩).val=b j v):∃ φ:((Fin (r ⟨2,h2⟩)→ℤ)⧸iO p (λv=>a ⟨⟨2,h2⟩,v⟩) b)≃+Additive (po G),∀ x,φ (ZR x)=j6 (λv=>jU G ⟨g ⟨⟨2,h2⟩,v⟩,S.mem ⟨⟨2,h2⟩,v⟩⟩) x:=S.tA hp ⟨2,h2⟩ hlast (jU G) (oB G) (λx =>j3 x) b hb
end LfSimsLift
section LfFiber
variable {p:ℕ}
def jt {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (D:bC m) (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):Set (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):={C | ∃ G∈T,dW hp m G (⟨D,(B,C)⟩:bU p m)}
end LfFiber
section LfLead
def dM {Q L:Type*} [AddCommGroup Q] [CommGroup L] (φ:Q≃+Additive L):
    L≃*Multiplicative Q where
  toFun x:=Zo (φ.symm (ZC x))
  invFun y:=ZK (φ (UA y))
  left_inv x:=by simp
  right_inv y:=by simp
  map_mul' x y:=by show Zo (φ.symm (ZC x+ZC y))=_;exact (congrArg Zo (map_add φ.symm _ _)).trans (ofAdd_add _ _)
lemma NX {Q L:Type*} [AddCommGroup Q] [CommGroup L] (φ:Q≃+Additive L) (x:L):dM φ x =Zo (φ.symm (ZC x)):=rfl
lemma yD {Q L:Type*} [AddCommGroup Q] [CommGroup L] (φ:Q≃+Additive L) {x:L} {q:Q} (h:φ q=ZC x):dM φ x =Zo q:=by rw[NX, ← h,AddEquiv.symm_apply_apply]
abbrev kW {n:ℕ} (p:ℕ) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ):Type:=(Fin n→ℤ)⧸iO p a b
lemma Lv {n:ℕ} (x:Fin n→ℤ) (j:Fin n):Y4 j (x j)=x j•(Y4 j (1:ℤ):Fin n→ℤ):=by funext i;by_cases h:i=j;(· subst h;simp);· subst h
lemma vZ {n:ℕ} (p:ℕ) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ):
    ZA (ZF λj:Fin n=>
      Zo (ZR (Y4 j (1:ℤ)):kW p a b))=⊤:=by
  rw[Yn]
  rintro z -
  obtain ⟨x,hx⟩:=Uh (UA z)
  have hz:z=Zo (ZR x:kW p a b):=by rw[hx];rfl
  rw[hz]
  have key:∀ s:Finset (Fin n),Zo
      (ZR (∑ j∈s,Y4 j (x j)):kW p a b)∈
      ZA (ZF λj:Fin n=>
        Zo (ZR (Y4 j (1:ℤ)):kW p a b)):=by
    intro s
    refine X5 s ?_ ?_
    · rw[OM,Oy,ofAdd_zero];exact Ym _
    · intro j s hj ih;rw[Tx hj,Oz,ofAdd_add];refine Yw _ ?_ ih;rw[Lv x j,O0,ofAdd_zsmul];exact PN _ (ZD (SG j)) _
  have h:=key Zb
  rwa[Finset.univ_sum_single]at h
lemma Ej {n p:ℕ} {a:Fin n→ℕ} {b:Fin n→Fin n→ℕ} {L:Type*} [CommGroup L] (φ:kW p a b≃+Additive L) {N:ℕ} (hL:ZB L=N):ZB (Multiplicative (kW p a b))=N:=by rw[← hL,Z9 (UA:Multiplicative (kW p a b)≃_),Z9 φ.toEquiv];exact Z9 ZK
abbrev aP {c:ℕ} (h2:2<c):Fin c:=⟨0,by omega⟩
abbrev a7 {c:ℕ} (h2:2<c):Fin c:=⟨1,by omega⟩
abbrev cE {c:ℕ} (h2:2<c):Fin c:=⟨2,h2⟩
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G}
def aY.jg (S:aY p a g) (h2:2<c):Fin (r (aP h2))→Fin (r (aP h2))→Fin (r (a7 h2))→ℕ:=λj k v=> (S.nf.coord ⁅g ⟨aP h2,j⟩,g ⟨aP h2,k⟩⁆ ⟨a7 h2,v⟩).val
def aY.l_ (S:aY p a g) (h2:2<c):Fin (r (a7 h2))→Fin (r (aP h2))→Fin (r (cE h2))→ℕ:=λj k v=> (S.nf.coord ⁅g ⟨a7 h2,j⟩,g ⟨aP h2,k⟩⁆ ⟨cE h2,v⟩).val
structure aY.k7 (S:aY p a g) (h2:2<c)
    (b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ)
    (b1:Fin (r (a7 h2))→Fin (r (a7 h2))→ℕ)
    (b2:Fin (r (cE h2))→Fin (r (cE h2))→ℕ) where
  φ1:kW p (λv=>a ⟨aP h2,v⟩) b0≃+Additive (Abelianization G)
  φ2:kW p (λv=>a ⟨a7 h2,v⟩) b1≃+Additive (g5 G)
  φ3:kW p (λv=>a ⟨cE h2,v⟩) b2≃+Additive (po G)
  aeo:∀ x,φ1 (ZR x)=j6 (λv=> (ZH.comp (lcs G 0).subtype) ⟨g ⟨aP h2,v⟩,S.mem ⟨aP h2,v⟩⟩) x
  acK:∀ x,φ2 (ZR x)=j6 (λv=>gG G ⟨g ⟨a7 h2,v⟩,S.mem ⟨a7 h2,v⟩⟩) x
  aea:∀ x,φ3 (ZR x)=j6 (λv=>jU G ⟨g ⟨cE h2,v⟩,S.mem ⟨cE h2,v⟩⟩) x
  acN:ZB (g5 G)=p^∑ v,a ⟨a7 h2,v⟩
  acS:ZB (po G)=p^∑ v,a ⟨cE h2,v⟩
lemma aY.vY [Finite G] (S:aY p a g) (hp:0<p) (h2:2<c) (hlast:3<c∨lcs G 3=⊥) (b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ) (b1:Fin (r (a7 h2))→Fin (r (a7 h2))→ℕ) (b2:Fin (r (cE h2))→Fin (r (cE h2))→ℕ) (Gw:∀ j v,(S.dH ⟨aP h2,j⟩ ⟨aP h2,v⟩).val=b0 j v) (vh:∀ j v,(S.dH ⟨a7 h2,j⟩ ⟨a7 h2,v⟩).val=b1 j v) (vT:∀ j v,(S.dH ⟨cE h2,j⟩ ⟨cE h2,v⟩).val=b2 j v):Nonempty (S.k7 h2 b0 b1 b2):=by obtain ⟨φ1,h1⟩:=S.MQ hp (by omega) (XD (by omega)) b0 Gw;obtain ⟨φ2,jN⟩:=S.Nj hp (by omega) (XD h2) b1 vh;obtain ⟨φ3,h3⟩:=S.M4 hp h2 hlast b2 vT;have c2:=S.vG hp (a7 h2) (XD (show (1:ℕ)+1<c by omega)) (gG G) n3 (λx =>j7 x);have c3:=S.vG hp (cE h2) hlast (jU G) (oB G) (λx =>j3 x);exact ⟨⟨φ1,φ2,φ3,h1,jN,h3,c2,c3⟩⟩
variable {S:aY p a g} {h2:2<c} {b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ} {b1:Fin (r (a7 h2))→Fin (r (a7 h2))→ℕ} {b2:Fin (r (cE h2))→Fin (r (cE h2))→ℕ}
lemma aY.k7.N7 (I:S.k7 h2 b0 b1 b2) (v:Fin (r (aP h2))):dM I.φ1 (ZH (g ⟨aP h2,v⟩))=Zo (ZR (Y4 v (1:ℤ))):=yD _ ((I.aeo _).trans (rS _ v))
lemma aY.k7.abB (I:S.k7 h2 b0 b1 b2) (v:Fin (r (a7 h2))):dM I.φ2 (gG G ⟨g ⟨a7 h2,v⟩,S.mem ⟨a7 h2,v⟩⟩)=Zo (ZR (Y4 v (1:ℤ))):=yD _ ((I.acK _).trans (rS _ v))
lemma aY.k7.Io (I:S.k7 h2 b0 b1 b2) {x:G} (hx:x∈lcs G 1):dM I.φ2 (gG G ⟨x,hx⟩)=Zo (ZR (λv=> ((S.nf.coord x ⟨a7 h2,v⟩:ℕ):ℤ))):=yD _ (S.rW (a7 h2) (gG G) (λy hy=> (j7 y).2 hy) b1 I.φ2 I.acK hx)
lemma aY.k7.N4 (I:S.k7 h2 b0 b1 b2) {x:G} (hx:x∈lcs G 2):dM I.φ3 (jU G ⟨x,hx⟩)=Zo (ZR (λv=> ((S.nf.coord x ⟨cE h2,v⟩:ℕ):ℤ))):=yD _ (S.rW (cE h2) (jU G) (λy hy=> (j3 y).2 hy) b2 I.φ3 I.aea hx)
variable {G':Type u} [Group G'] {g':aR c r→G'} {S':aY p a g'}
lemma aY.aaY (hp:0<p) (I:S.k7 h2 b0 b1 b2) (I':S'.k7 h2 b0 b1 b2) (hT1:r9 (dM I.φ1) (dM I.φ2)=r9 (dM I'.φ1) (dM I'.φ2)) (hT2:vH (dM I.φ1) (dM I.φ2) (dM I.φ3)=vH (dM I'.φ1) (dM I'.φ2) (dM I'.φ3)):S.jg h2=S'.jg h2∧S.l_ h2=S'.l_ h2:=by have ha:∀ i,dM I.φ1 (ZH (g ⟨aP h2,i⟩))=dM I'.φ1 (ZH (g' ⟨aP h2,i⟩)):=(λi=> (I.N7 i).trans (I'.N7 i).symm);constructor;(· funext j k;have hc:=Nh (dM I.φ1) (dM I.φ2) (dM I'.φ1) (dM I'.φ2) hT1 (λi=>g ⟨aP h2,i⟩) (λi=>g' ⟨aP h2,i⟩) ha j k;have hc':=((I.Io (cw (g ⟨aP h2,j⟩) (g ⟨aP h2,k⟩)).2).symm.trans hc).trans (I'.Io (cw (g' ⟨aP h2,j⟩) (g' ⟨aP h2,k⟩)).2);exact JQ hp _ b1 I.φ2 I.acN (S.jg h2 j k) (S'.jg h2 j k) (λv=> (S.nf.coord ⁅g ⟨aP h2,j⟩,g ⟨aP h2,k⟩⁆ ⟨a7 h2,v⟩).isLt) (λv=> (S'.nf.coord ⁅g' ⟨aP h2,j⟩,g' ⟨aP h2,k⟩⁆ ⟨a7 h2,v⟩).isLt) (Zo.injective hc'));· funext j k;have hw:dM I.φ2 (gG G ⟨g ⟨a7 h2,j⟩,S.mem ⟨a7 h2,j⟩⟩)=dM I'.φ2 (gG G' ⟨g' ⟨a7 h2,j⟩,S'.mem ⟨a7 h2,j⟩⟩):=(I.abB j).trans (I'.abB j).symm;have hc:=Ni (dM I.φ1) (dM I.φ2) (dM I.φ3) (dM I'.φ1) (dM I'.φ2) (dM I'.φ3) hT2 _ _ hw (g ⟨aP h2,k⟩) (g' ⟨aP h2,k⟩) (ha k);have hc':=((I.N4 (vX ⟨g ⟨a7 h2,j⟩,S.mem ⟨a7 h2,j⟩⟩ (g ⟨aP h2,k⟩)).2).symm.trans hc).trans (I'.N4 (vX ⟨g' ⟨a7 h2,j⟩,S'.mem ⟨a7 h2,j⟩⟩ (g' ⟨aP h2,k⟩)).2);exact JQ hp _ b2 I.φ3 I.acS (S.l_ h2 j k) (S'.l_ h2 j k) (λv=> (S.nf.coord ⁅g ⟨a7 h2,j⟩,g ⟨aP h2,k⟩⁆ ⟨cE h2,v⟩).isLt) (λv=> (S'.nf.coord ⁅g' ⟨a7 h2,j⟩,g' ⟨aP h2,k⟩⁆ ⟨cE h2,v⟩).isLt) (Zo.injective hc')
end LfLead
section LfLeadCount
variable {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ}
lemma xh (hp:p.Prime) (h2:2<c)
    (b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ)
    (b1:Fin (r (a7 h2))→Fin (r (a7 h2))→ℕ)
    (b2:Fin (r (cE h2))→Fin (r (cE h2))→ℕ) {s:ℕ} (hs:s≤ r (aP h2))
    (D:Finset (Fin (r (aP h2))×Fin (r (aP h2))))
    (hD:∀ q∈D,q.1<q.2∧(q.1:ℕ)<s)
    (w:Fin (r (aP h2))×Fin (r (aP h2))→Fin (r (a7 h2))→ℕ)
    (Λ:Set ((Fin (r (aP h2))→Fin (r (aP h2))→Fin (r (a7 h2))→ℕ)×(Fin (r (a7 h2))→Fin (r (aP h2))→Fin (r (cE h2))→ℕ)))
    (hΛ:∀ x∈Λ,∃ (G:Type u) (_:Group G) (_:Finite G) (g:aR c r→G) (S:aY p a g),(∀ j v,(S.dH ⟨aP h2,j⟩ ⟨aP h2,v⟩).val=b0 j v)∧(∀ j v,(S.dH ⟨a7 h2,j⟩ ⟨a7 h2,v⟩).val=b1 j v)∧(∀ j v,(S.dH ⟨cE h2,j⟩ ⟨cE h2,v⟩).val=b2 j v)∧(3<c∨lcs G 3=⊥)∧lcs G 1≤⁅ZA ((λj=>g ⟨aP h2,j⟩) '' {j | (j:ℕ)<s}),ZA ((λj=>g ⟨aP h2,j⟩) '' {j | (j:ℕ)<s})⁆⊔lcs G 2∧(∀ q∈D,S.jg h2 q.1 q.2=w q)∧x =(S.jg h2,S.l_ h2)):
    Λ.ncard≤∑ β∈(ZT (min (∑ v,a ⟨a7 h2,v⟩) (∑ v,a ⟨cE h2,v⟩)+1)).filter
        (λβ=> (∑ v,a ⟨cE h2,v⟩)≤ s*β),
      p ^ (s*(β *(r (a7 h2)+(∑ v,a ⟨cE h2,v⟩)+1 - β)))*
        p ^(((r (aP h2)).choose 2 - D.card)*(∑ v,a ⟨a7 h2,v⟩) -
          (r (aP h2) - s).choose 2*β):=by
  classical
  have oF:=hp.pos
  have:Finite (kW p (λv=>a ⟨aP h2,v⟩) b0):=(n9 oF _ b0).1
  have:Finite (kW p (λv=>a ⟨a7 h2,v⟩) b1):=(n9 oF _ b1).1
  have:Finite (kW p (λv=>a ⟨cE h2,v⟩) b2):=(n9 oF _ b2).1
  have:Finite (Multiplicative (kW p (λv=>a ⟨aP h2,v⟩) b0)):=Sb _ Zo
  have:Finite (Multiplicative (kW p (λv=>a ⟨a7 h2,v⟩) b1)):=Sb _ Zo
  have:Finite (Multiplicative (kW p (λv=>a ⟨cE h2,v⟩) b2)):=Sb _ Zo
  rcases Λ.eq_empty_or_nonempty with hE | ⟨x0,k4⟩
  · rw[hE,Y8];exact Z5 _
  obtain ⟨G0,_,_,g0,S0,Gw,vh,vT,hl, -, -, -⟩:=hΛ x0 k4
  obtain ⟨I0⟩:=S0.vY oF h2 hl b0 b1 b2 Gw vh vT
  have lX:=Ej I0.φ2 I0.acN
  have jS:=Ej I0.φ3 I0.acS
  have:=r6 (L1:=Multiplicative (kW p (λv=>a ⟨aP h2,v⟩) b0)) (L2:=Multiplicative (kW p (λv=>a ⟨a7 h2,v⟩) b1)) (L3:=Multiplicative (kW p (λv=>a ⟨cE h2,v⟩) b2))
  let gg:Fin (r (aP h2))→Multiplicative (kW p (λv=>a ⟨aP h2,v⟩) b0):=λj=>Zo (ZR (Y4 j (1:ℤ)))
  let yy:Fin (r (a7 h2))→Multiplicative (kW p (λv=>a ⟨a7 h2,v⟩) b1):=λj=>Zo (ZR (Y4 j (1:ℤ)))
  let vv:Fin (r (aP h2))×Fin (r (aP h2))→Multiplicative (kW p (λv=>a ⟨a7 h2,v⟩) b1):=λq=>Zo (ZR (λv=> ((w q v:ℕ):ℤ)))
  obtain ⟨R,hR⟩:∃ R:((Fin (r (aP h2))→Fin (r (aP h2))→Fin (r (a7 h2))→ℕ)×(Fin (r (a7 h2))→Fin (r (aP h2))→Fin (r (cE h2))→ℕ))→((Multiplicative (kW p (λv=>a ⟨aP h2,v⟩) b0)→*Multiplicative (kW p (λv=>a ⟨aP h2,v⟩) b0)→*Multiplicative (kW p (λv=>a ⟨a7 h2,v⟩) b1))×(Multiplicative (kW p (λv=>a ⟨a7 h2,v⟩) b1)→*Multiplicative (kW p (λv=>a ⟨aP h2,v⟩) b0)→*Multiplicative (kW p (λv=>a ⟨cE h2,v⟩) b2)))→Prop,R=λx β=> ∃ (G:Type u) (_:Group G) (g:aR c r→G) (S:aY p a g) (I:S.k7 h2 b0 b1 b2),x =(S.jg h2,S.l_ h2)∧β=(r9 (dM I.φ1) (dM I.φ2),vH (dM I.φ1) (dM I.φ2) (dM I.φ3)):=⟨_,rfl⟩
  have acC:∀ x x' β,R x β→R x' β→x =x':=by intro x x' β h h';rw[hR]at h h';obtain ⟨G,_,g,S,I,rfl,rfl⟩:=h;obtain ⟨G',_,g',S',I',rfl,hβ⟩:=h';obtain ⟨h1,jN⟩:=SI.inj hβ;obtain ⟨e1,e2⟩:=aY.aaY oF I I' h1 jN;rw[e1,e2]
  have n7:∀ x∈Λ,∃ β,β∈EU (Multiplicative (kW p (λv=>a ⟨cE h2,v⟩) b2)) s gg D vv∧R x β:=by intro x hx;obtain ⟨G,_,_,g,S,Gw,vh,vT,hl,dC,hDw,rfl⟩:=hΛ x hx;obtain ⟨I⟩:=S.vY oF h2 hl b0 b1 b2 Gw vh vT;refine ⟨_,aar (dM I.φ1) (dM I.φ2) (dM I.φ3) (λj=>g ⟨aP h2,j⟩) gg (λj=>I.N7 j) dC D vv (λq hq=>?_),?_⟩;swap;(· rw[hR];exact ⟨G,inferInstance,g,S,I,rfl,rfl⟩);refine (I.Io (cw (g ⟨aP h2,q.1⟩) (g ⟨aP h2,q.2⟩)).2).trans ?_;show _=Zo (ZR (λv=> ((w q v:ℕ):ℤ)));rw[← hDw q hq];rfl
  let F:=λx =>if h:x∈Λ then XT (n7 x h) else 1
  have hF:∀ x (h:x∈Λ),F x =XT (n7 x h):=λx h=>dif_pos h
  have o4:∀ x∈Λ,F x∈EU (Multiplicative (kW p (λv=>a ⟨cE h2,v⟩) b2)) s gg D vv:=λx h=>by rw[hF x h];exact (Yo (n7 x h)).1
  have eW:WT F Λ:=by intro x hx x' pW he;refine acC x x' (F x) ?_ ?_;(· rw[hF x hx];exact (Yo (n7 x hx)).2);· rw[he,hF x' pW];exact (Yo (n7 x' pW)).2
  refine (YL F o4 eW (Zr _)).trans ?_
  exact Q9 hp hs lX jS yy (vZ p _ b1) gg (vZ p _ b0) D hD vv
end LfLeadCount
section LfFlat
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
lemma aE.Nb [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (t k:Fin d.n) (hrec:d.s4 t k) (k':aR c (nC r c)):((hS.toaY hp hn).nf.coord ⁅X t,X k⁆ k').val=d.c t k (hS.aV hn k'):=by have wc:⁅X t,X k⁆=gQ X (d.c t k):=(by rcases hrec with (⟨h1,h2,h3⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩);(· exact hS.fo.EZ t k h1 h2 h3);(· exact hS.fo.EZ t k h1 h2 h3);· exact hS.fo.EZ t k h1 h2 h3);have hx:=Yo (hS.lN ⁅X t,X k⁆);have h2:=hS.tZ _ (d.c t k) hx.1 (λv=>hS.bounded.2 t k v) (hx.2.symm.trans wc);show XT (hS.lN ⁅X t,X k⁆) (hS.aV hn k')=_;rw[h2]
lemma aE.wR [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ}
    (hn:d.n=aD r c) (k1 k2 k3:aR c (nC r c))
    (hrec:d.s4 (hS.aV hn k1) (hS.aV hn k2)):
    jr d (hS.aV hn k1).val (hS.aV hn k2).val (hS.aV hn k3).val=
      ((hS.toaY hp hn).nf.coord
        ⁅X (hS.aV hn k1),X (hS.aV hn k2)⁆ k3).val:=by
 unfold jr
 rw[dif_pos (show _∧_∧_ from ⟨(hS.aV hn k1).isLt,(hS.aV hn k2).isLt,(hS.aV hn k3).isLt⟩)]
 refine (if_pos ?_).trans ?_
 · exact hrec
 · exact hrec
lemma aE.KR (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (h0:0<c)
    (dC:lcs G 1≤⁅ZA (u '' ZI d.s),ZA (u '' ZI d.s)⁆⊔lcs G 2):
    d.s ≤ r 0∧lcs G 1≤⁅ZA ((λj:Fin (nC r c ⟨0,h0⟩)=>
        X (hS.aV hn ⟨⟨0,h0⟩,j⟩)) '' {j | (j:ℕ)<d.s}),
      ZA ((λj:Fin (nC r c ⟨0,h0⟩)=>
        X (hS.aV hn ⟨⟨0,h0⟩,j⟩)) '' {j | (j:ℕ)<d.s})⁆⊔lcs G 2:=by
  have e0:aD r 0=0:=rfl
  have hsn:=hS.valid.zC
  have kT:d.s≤ r 0:=by rcases Yl d.s with (h | h);(· omega);· have hl:=hS.valid.core ⟨d.s - 1,by omega⟩ (show d.s - 1<d.s by omega);have:=((hS.f4 ⟨d.s - 1,by omega⟩ 0).mp hl).2;rw[e0]at this;show d.s≤ r 0;have h':d.s - 1< r 0:=(by simpa using this);omega
  have hX:∀ (k:ℕ) (hk:k<d.s) (hkr :k<nC r c ⟨0,h0⟩),X (hS.aV hn ⟨⟨0,h0⟩,⟨k,hkr⟩⟩)=u k:=by intro k hk hkr;have hv:hS.aV hn ⟨⟨0,h0⟩,⟨k,hkr⟩⟩=⟨k,by omega⟩:=(by apply YQ;rw[hS.pQ hn];show aD r 0+k=k;rw[e0,zero_add]);rw[hv];exact hS.core ⟨k,by omega⟩ hk
  have acq:u '' ZI d.s=(λj:Fin (nC r c ⟨0,h0⟩)=>X (hS.aV hn ⟨⟨0,h0⟩,j⟩)) '' {j | (j:ℕ)<d.s}:=by ext z;constructor;(· rintro ⟨k,hk,rfl⟩;have kV:k<d.s:=hk;exact ⟨⟨k,show k< r 0 by omega⟩,kV,hX k kV _⟩);· rintro ⟨k,hk,rfl⟩;have nI:(j:ℕ)<d.s:=hj;exact ⟨j.val,nI,(hX j.val nI j.isLt).symm⟩
  rw[acq]at dC
  exact ⟨kT,dC⟩
lemma aE.w7 [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (h2:2<c) (j k:Fin (nC r c (aP h2))) (vV:j<k) (v:Fin (nC r c (a7 h2))):jr d (hS.aV hn ⟨aP h2,j⟩).val (hS.aV hn ⟨aP h2,k⟩).val (hS.aV hn ⟨a7 h2,v⟩).val=(hS.toaY hp hn).jg h2 j k v:=hS.wR hp hn _ _ _ (XD ⟨hS.kD hn _,hS.kD hn _,by
    rw[XS,hS.pQ hn,hS.pQ hn]
    exact Vm vV _⟩)
lemma aE.IG [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (h2:2<c) (j:Fin (nC r c (a7 h2))) (k:Fin (nC r c (aP h2))) (hk:(k:ℕ)≤(d.df (hS.aV hn ⟨a7 h2,j⟩)).2.val) (v:Fin (nC r c (cE h2))):jr d (hS.aV hn ⟨a7 h2,j⟩).val (hS.aV hn ⟨aP h2,k⟩).val (hS.aV hn ⟨cE h2,v⟩).val=(hS.toaY hp hn).l_ h2 j k v:=hS.wR hp hn _ _ _ (XU (XD ⟨hS.kD hn _,by
    rw[hS.pQ hn];show 0+(k:ℕ)≤_
    omega⟩))
end LfFlat
section LfCBGen
lemma Q2 (d:aO) (t k w:Fin d.n) (hrec:d.s4 t k):jr d t.val k.val w.val=d.c t k w:=by unfold jr;rw[dif_pos ⟨t.isLt,k.isLt,w.isLt⟩];exact if_pos hrec
lemma aa9 {p:ℕ} (oF:0<p) {d:aO} (hb:d.Bounded p) (i j k:ℕ):jr d i j k<p^l6 d k:=by unfold jr l6;by_cases h:i<d.n∧j<d.n∧k<d.n;(· rw[dif_pos h,dif_pos h.2.2];split_ifs;(· exact hb.2 _ _ _);· exact Y7 oF _);· exact Y7 oF _;exact Y7 oF _
end LfCBGen
section LfCBGroup
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
lemma aE.wO (hS:aE p u d X r):
    lcs G 1≤⁅ZA (u '' ZI d.s),ZA (u '' ZI d.s)⁆⊔
      lcs G 2:=by
 refine (hS.y4 1).trans (sup_le_sup_right ?_ _)
 rw[ZE]
 rintro _ ⟨t,ht,rfl⟩
 have je:d.lv t=1:=ht
 have lV:=hS.fo.GQ t (by omega)
 have h1:(d.df t).1< (d.df t).2:=hS.valid.pI t je
 have h2:((d.df t).2:ℕ)<d.s:=hS.valid.k_ t (by omega)
 have hf:((d.df t).1:ℕ)<d.s:=U7 (XS.mp h1) h2
 rw[Xm,lV,hS.core _ hf,hS.core _ h2]
 exact Zv (ZD ⟨_,hf,rfl⟩) (ZD ⟨_,h2,rfl⟩)
lemma aE.JK (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (hc:1≤ c):lcs G c=⊥:=by rw[eq_bot_iff];refine (hS.LH c hc).trans ?_;rw[ZE];rintro _ ⟨t,ht,rfl⟩;exfalso;have h1:=hS.Jr hn t;have h2:c≤d.lv t:=ht;omega
lemma aE.v9 (hS:aE p u d X r) (hn:d.n=aD r 3) {i j k:ℕ}
    (h:jr d i j k≠0):
    (i < j∧j<aD r 1∧aD r 1≤k∧k<aD r 3)∨
      (aD r 1≤ i∧i<aD r 2∧j<aD r 1∧j≤ cQ d r (i - aD r 1)∧
        aD r 2≤k∧k<aD r 3):=by
 unfold jr at h
 by_cases hr :i<d.n∧j<d.n∧k<d.n
 swap
 · rw[dif_neg hr]at h;exact absurd rfl h
 rw[dif_pos hr]at h
 by_cases hrec:d.s4 ⟨i,hr.1⟩ ⟨j,hr.2.1⟩
 swap
 · have hl:=hS.valid.core ⟨d.s - 1,by omega⟩ (show d.s - 1<d.s by omega);exact absurd rfl h
 rw[if_pos hrec]at h
 have Nm:=hS.valid.Aw _ _ _ h
 have hk3:=hS.Jr hn ⟨k,hr.2.2⟩
 obtain ⟨ki1, -⟩:=(hS.f4 ⟨k,hr.2.2⟩ (d.lv ⟨k,hr.2.2⟩)).mp rfl
 have ki1':aD r (d.lv ⟨k,hr.2.2⟩)≤k:=ki1
 have e01:aD r 1=aD r 0+r 0:=dO r 0
 have e12:aD r 2=aD r 1+r 1:=dO r 1
 have e0:aD r 0=0:=rfl
 have hkn:k<aD r 3:=by rw[← hn]; exact hr.2.2
 rcases hrec with ⟨h1,h2,h3⟩ | ⟨h1,h2⟩ | ⟨h1, -⟩
 · left;obtain ⟨-,j2⟩:=(hS.f4 ⟨j,hr.2.1⟩ 0).mp h2;have j2':j<aD r 0+r 0:=j2;have CR:aD r 1≤aD r (d.lv ⟨k,hr.2.2⟩):=h_ r (by omega);have h3':i<j:=h3;exact ⟨h3',by omega,by omega,hkn⟩
 · right;obtain ⟨i1,i2⟩:=(hS.f4 ⟨i,hr.1⟩ 1).mp h1;have i1':aD r 1≤ i:=i1;have i2':i<aD r 1+r 1:=i2;have hlk:d.lv ⟨k,hr.2.2⟩=2:=(by omega);rw[hlk]at ki1';have Gb:=k8 d r ⟨i,hr.1⟩ (i - aD r 1) (by show aD r 1+(i - aD r 1)=i; omega);have LW:=hS.valid.k_ ⟨i,hr.1⟩ (by omega);have hc0:=hS.valid.core (d.df ⟨i,hr.1⟩).2 LW;obtain ⟨-,c2⟩:=(hS.f4 _ 0).mp hc0;have c2':((d.df ⟨i,hr.1⟩).2:ℕ)<aD r 0+r 0:= c2;have jN:j≤((d.df ⟨i,hr.1⟩).2:ℕ):=h2;refine ⟨i1',by omega,by omega,?_,ki1',hkn⟩;rw[Gb];exact jN
 · exfalso;omega
lemma aE.Nt (hp:p.Prime) (hS:aE p u d X r) (t:Fin d.n)
    (hl:d.lv t=1) (k:ℕ):
    jr d (d.df t).1.val (d.df t).2.val k=if k=t.val then 1 else 0:=by
  have f8:(d.df t).1< (d.df t).2:=hS.valid.pI t hl
  have LW:((d.df t).2:ℕ)<d.s:=hS.valid.k_ t (by omega)
  have hl0:d.lv (d.df t).1=0:=by have:=hS.valid.y8 t (by omega);omega
  have adR:d.lv (d.df t).2=0:=hS.valid.core _ LW
  have wc:=hS.fo.EZ _ _ hl0 adR f8
  have lV:=hS.fo.GQ t (by omega)
  have hbd:∀ v,delta t 1 v<p^d.a v:=by intro v;unfold delta;split_ifs;(· exact one_lt_pow' hp.one_lt (by have:=hS.a_pos v; omega));· exact Y7 hp.pos _
  have heq:=hS.tZ (d.c (d.df t).1 (d.df t).2) (delta t 1) (λv=>hS.bounded.2 _ _ v) hbd (wc.symm.trans (lV.symm.trans (by rw[Mr,pow_one])))
  by_cases hk:k<d.n
  · show jr d (d.df t).1.val (d.df t).2.val (⟨k,hk⟩:Fin d.n).val=_;rw[Q2 d (d.df t).1 (d.df t).2 ⟨k,hk⟩ (XD ⟨hl0,adR,f8⟩),heq];show (if (⟨k,hk⟩:Fin d.n)=t then 1 else 0)=_;by_cases rD:k=t.val;(· rw[if_pos (YQ rD:(⟨k,hk⟩:Fin d.n)=t),if_pos rD]);· rw[if_pos (YQ rD:(⟨k,hk⟩:Fin d.n)=t),if_pos rD]
  · have h1:jr d (d.df t).1.val (d.df t).2.val k=0:=(by unfold jr;rw[dif_neg (λh'=>hk h'.2.2)]);rw[h1,if_neg (by have:=t.isLt; omega)]
lemma aE.J4 (hp:p.Prime) (hS:aE p u d X r) (bR:2≤d.s) {j:ℕ}
    (hj:j< r 1) (k:ℕ):
    jr d (vF d r j) (cQ d r j) k=if k=aD r 1+j then 1 else 0:=by
  obtain ⟨h,hl⟩:=hS.qH bR j hj
  rw[tK d r ⟨aD r 1+j,h⟩ j rfl,k8 d r ⟨aD r 1+j,h⟩ j rfl]
  exact hS.Nt hp ⟨aD r 1+j,h⟩ hl k
lemma aE.qZ (hS:aE p u d X r) (bR:2≤d.s) {j:ℕ} (hj:j< r 1):vF d r j<cQ d r j:=by obtain ⟨h,hl⟩:=hS.qH bR j hj;rw[tK d r ⟨aD r 1+j,h⟩ j rfl,k8 d r ⟨aD r 1+j,h⟩ j rfl];exact hS.valid.pI _ hl
lemma aE.zD (hS:aE p u d X r) (bR:2≤d.s) {j j':ℕ} (hj:j< r 1) (nI:j'< r 1) (h1:vF d r j=vF d r j') (h2:cQ d r j= cQ d r j'):j=j':=by obtain ⟨h,hl⟩:=hS.qH bR j hj;obtain ⟨h',hl'⟩:=hS.qH bR j' nI;rw[tK d r ⟨aD r 1+j,h⟩ j rfl,tK d r ⟨aD r 1+j',h'⟩ j' rfl]at h1;rw[k8 d r ⟨aD r 1+j,h⟩ j rfl,k8 d r ⟨aD r 1+j',h'⟩ j' rfl]at h2;have e:=hS.My _ _ hl hl' (YQ h1) (YQ h2);have e':aD r 1+j=aD r 1+j':= congrArg SN e;omega
lemma aE.aa4 [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ}
    (hn:d.n=aD r c) (h2:2<c) (r':Fin c→ℕ) (hr :∀ i:Fin c,r i.val=r' i)
    (a':aR c r'→ℕ) (ha:∀ k:aR c r',a' k=l6 d (aD r k.1.val+k.2.val)):
    ∃ (g':aR c r'→G) (S:aY p a' g'),
      (∀ (i:Fin c) (j v:Fin (r' i)),(S.dH ⟨i,j⟩ ⟨i,v⟩).val=u6 d (aD r i.val+j.val) (aD r i.val+v.val))∧
      (∀ (j k:Fin (r' (aP h2))) (v:Fin (r' (a7 h2))),j<k→ S.jg h2 j k v=jr d (aD r 0+j.val) (aD r 0+k.val) (aD r 1+v.val))∧
      (∀ (j:Fin (r' (a7 h2))) (k:Fin (r' (aP h2))) (v:Fin (r' (cE h2))),k.val≤ cQ d r j.val→ S.l_ h2 j k v=jr d (aD r 1+j.val) (aD r 0+k.val) (aD r 2+v.val))∧
      lcs G 1≤⁅ZA ((λj=>g' ⟨aP h2,j⟩) '' {j | (j:ℕ)<d.s}),
        ZA ((λj=>g' ⟨aP h2,j⟩) '' {j | (j:ℕ)<d.s})⁆⊔lcs G 2:=by
  have hr':nC r c=r':= funext hr
  subst hr'
  have vW:a'=λk=>d.a (hS.aV hn k):= funext λk=> (ha k).trans (hS.tM hn k)
  subst vW
  refine ⟨λk=>X (hS.aV hn k),hS.toaY hp hn,λi j v=>?_,λj k v vV=>?_,λj k v hk=>?_,?_⟩
  · exact (hS.v7 hp hn ⟨i,j⟩ ⟨i,v⟩).symm
  · exact (hS.v7 hp hn ⟨i,j⟩ ⟨i,v⟩).symm
  · exact (hS.v7 hp hn ⟨i,j⟩ ⟨i,v⟩).symm;exact (hS.IG hp hn h2 j k kV v).symm
  · exact (hS.v7 hp hn ⟨i,j⟩ ⟨i,v⟩).symm
end LfCBGroup
section LfCBCount
def k5 {p m:ℕ} (D:bC m)
    (C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)) (i j k:ℕ):ℕ:=
  if h:i<D.2.2.1.tot∧j<D.2.2.1.tot∧k<D.2.2.1.tot then
    (C ⟨i,h.1⟩ ⟨j,h.2.1⟩ ⟨k,h.2.2⟩).val
  else 0
def adg {p m:ℕ} (D:bC m) (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))
    (i j:ℕ):ℕ:=
  if h:i<D.2.2.1.tot∧j<D.2.2.1.tot then (B ⟨i,h.1⟩ ⟨j,h.2⟩).val else 0
def ad5 {m:ℕ} (D:bC m) (k:ℕ):ℕ:=
  if h:k<D.2.1.val - 1 then (D.2.2.2.1.1 ⟨k,h⟩).val else 0
def dY {m:ℕ} (D:bC m) (j:ℕ):ℕ:=
  if h:j<D.2.2.1.r2 then (D.2.2.2.2.1.1 ⟨j,h⟩).val else 0
lemma QK {p m:ℕ} (D:bC m) (C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)) (i j k:Fin D.2.2.1.tot):k5 D C i.val j.val k.val=(C i j k).val:=by unfold k5;rw[dif_pos ⟨i.isLt,j.isLt,k.isLt⟩]
lemma aE.k6 {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO}
    {X:Fin d.n→G} {r :ℕ→ℕ} [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (bY:d.n≤ m) (bR:2≤d.s) (hsum:∑ t,d.a t=m) {D:bC m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e:hS.lA hp m bY bR hsum=⟨D,(B,C)⟩):
    hS.nL=D.1.val∧d.s=D.2.1.val∧(∀ i<hS.nL,r i=aW D i)∧l6 d=qW D ∧
      k5 D C=jr d∧adg D B=u6 d∧(∀ k<d.s - 1,oP d r k=ad5 D k)∧
      (∀ j< r 1,vF d r j=dY D j):=by
 refine ⟨(hS.KX hp bY bR hsum).symm.trans (congrArg rdC e),(hS.Lc hp bY bR hsum).symm.trans (congrArg rdS e),λi hi=>?_,?_,?_,?_,λk hk=>?_,λj hj=>?_⟩
 · have h:= congrFun (congrArg rdR e) i;rw[hS.EH hp bY bR hsum,dif_pos hi]at h;exact h
 · funext j;exact (hS.EW hp bY bR hsum j).symm.trans (congrFun (congrArg rdA e) j)
 · funext i j k;exact ((hS.Ij hp bY bR hsum i j k).symm.trans (congrFun (congrFun (congrFun (congrArg abm e) i) j) k)).symm
 · funext i j k;exact ((hS.EY hp bY bR hsum i j).symm.trans (congrFun (congrFun (congrArg rdB e) i) j)).symm
 · funext j;rw[hS.Dz hp bY bR hsum,dif_pos hk]at h;exact h
 · have h:= congrFun (congrArg rdF e) j
   rw [hS.KY hp bY bR hsum,dif_pos (show j< (hS.gz hp bY).r2 by
     rw[hS.oO hp bY bR]; exact hj)]at h
   exact h
lemma z6 {G₁ G₂:Type u} [Group G₁] [Group G₂] {p:ℕ} {u₁:ℕ→G₁} {d₁:aO} {X₁:Fin d₁.n→G₁} {r₁:ℕ→ℕ} {u₂:ℕ→G₂} {d₂:aO} {X₂:Fin d₂.n→G₂} {r₂:ℕ→ℕ} (jR:aE p u₁ d₁ X₁ r₁) (lW:aE p u₂ d₂ X₂ r₂) (o8:2≤d₁.s) (hs:d₁.s=d₂.s) (gC:r₁ 1=r₂ 1) (oI:∀ k<d₁.s - 1,oP d₁ r₁ k= oP d₂ r₂ k):∀ j< r₁ 1,cQ d₁ r₁ j= cQ d₂ r₂ j:=by have pL:2≤d₂.s:=(by omega);have aec:∀ k,((ZT (r₁ 1)).filter (λj=>cQ d₁ r₁ j=k)).card=((ZT (r₁ 1)).filter (λj=>cQ d₂ r₂ j=k)).card:=(by intro k;by_cases hk:1≤k∧k<d₁.s;(· have h:= oI (k - 1) (by omega);unfold oP at h;rw[← gC,show k - 1+1=k by omega]at h;exact h);· have h:= oI (k - 1) (by omega);have e2:(ZT (r₁ 1)).filter (λj=>cQ d₂ r₂ j=k)= ∅ :=WX.mpr λj hj=>(by have nI:j< r₂ 1:=(by rw[← gC]; exact Zz.mp hj);have:=lW.jO pL j nI;omega);rw[e1,e2]);intro j hj;exact xP _ _ _ (λi j hij hj=>jR.yT o8 i j hij hj) (λi j hij hj=>lW.yT pL i j hij (by rw[← gC]; exact hj)) aec j hj
abbrev kL {m:ℕ} (D:bC m) (h2:2<D.1.val):Type:=(Fin (aF D (aP h2))→Fin (aF D (aP h2))→Fin (aF D (a7 h2))→ℕ)×(Fin (aF D (a7 h2))→Fin (aF D (aP h2))→Fin (aF D (cE h2))→ℕ)
abbrev EO (p:ℕ) {m:ℕ} (D:bC m) (h2:2<D.1.val):Type:=(v:Fin (aF D (cE h2)))→Fin (p^cP D ⟨cE h2,v⟩)
def jX {p m:ℕ} (D:bC m) (h2:2<D.1.val) (C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):kL D h2:=(λj k v=>k5 D C (aD (aW D) 0+j.val) (aD (aW D) 0+k.val) (aD (aW D) 1+v.val),λj k v=>k5 D C (aD (aW D) 1+j.val) (aD (aW D) 0+k.val) (aD (aW D) 2+v.val))
def q5 {p m:ℕ} (oF:0<p) (D:bC m) (h2:2<D.1.val) (C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):Fin (aF D (aP h2))×Fin (aF D (aP h2))→EO p D h2:=λq v=> ⟨k5 D C (aD (aW D) 0+q.1.val) (aD (aW D) 0+q.2.val) (aD (aW D) 2+v.val) % p^cP D ⟨cE h2,v⟩,VY _ (Y7 oF _)⟩
def nQ {m:ℕ} (D:bC m) (h2:2<D.1.val) (co:ℕ→ℕ) (x:kL D h2):
    kL D h2:=
  (fun j k v=>if j<k then x.1 j k v else 0,
    λj k v=>if k.val≤ co j.val then x.2 j k v else 0)
def gW {m:ℕ} (D:bC m) (h2:2<D.1.val) (f co:ℕ→ℕ):Finset (Fin (aF D (aP h2))×Fin (aF D (aP h2))):=Zb.filter (λq=> ∃ j:Fin (aF D (a7 h2)),q.1.val= f j.val∧q.2.val= co j.val)
def DO {m:ℕ} (D:bC m) (h2:2<D.1.val) (f co:ℕ→ℕ)
    (q:Fin (aF D (aP h2))×Fin (aF D (aP h2))) (v:Fin (aF D (a7 h2))):ℕ:=
  if q.1.val= f v.val∧q.2.val= co v.val then 1 else 0
def i6 {p m:ℕ} (D:bC m) (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)) (i:Fin D.1.val) (j v:Fin (aF D i)):ℕ:=adg D B (aD (aW D) i.val+j.val) (aD (aW D) i.val+v.val)
def y9 (p:ℕ) {m:ℕ} (D:bC m) (h2:2<D.1.val)
    (b0:Fin (aF D (aP h2))→Fin (aF D (aP h2))→ℕ)
    (b1:Fin (aF D (a7 h2))→Fin (aF D (a7 h2))→ℕ)
    (b2:Fin (aF D (cE h2))→Fin (aF D (cE h2))→ℕ)
    (Dp:Finset (Fin (aF D (aP h2))×Fin (aF D (aP h2))))
    (w:Fin (aF D (aP h2))×Fin (aF D (aP h2))→Fin (aF D (a7 h2))→ℕ):
    Set (kL D h2):=
  {x | (∃ (G:Type) (_:Group G) (_:Finite G) (g:aR D.1.val (aF D)→G)
      (S:aY p (cP D) g),
      (∀ j v,(S.dH ⟨aP h2,j⟩ ⟨aP h2,v⟩).val=b0 j v)∧
      (∀ j v,(S.dH ⟨a7 h2,j⟩ ⟨a7 h2,v⟩).val=b1 j v)∧
      (∀ j v,(S.dH ⟨cE h2,j⟩ ⟨cE h2,v⟩).val=b2 j v)∧
      (3<D.1.val∨lcs G 3=⊥)∧
      lcs G 1≤⁅ZA ((λj=>g ⟨aP h2,j⟩) '' {j | (j:ℕ)<D.2.1.val}),ZA ((λj=>g ⟨aP h2,j⟩) '' {j | (j:ℕ)<D.2.1.val})⁆⊔lcs G 2∧
      (∀ q∈Dp,S.jg h2 q.1 q.2=w q)∧
      x =(S.jg h2,S.l_ h2))∧
    (∀ j k v,x.1 j k v<p^cP D ⟨a7 h2,v⟩)∧
    (∀ j k v,x.2 j k v<p^cP D ⟨cE h2,v⟩)}
def l4 (p:ℕ) {m:ℕ} (oF:0<p) (D:bC m) (h2:2<D.1.val)
    (Dp:Finset (Fin (aF D (aP h2))×Fin (aF D (aP h2)))):
    Set (Fin (aF D (aP h2))×Fin (aF D (aP h2))→EO p D h2):=
  {c | ∀ q,q∉(Zb.filter
      (λq:Fin (aF D (aP h2))×Fin (aF D (aP h2))=>q.1<q.2)) \ Dp→
    c q=λ_=> ⟨0,Y7 oF _⟩}
structure D9 (p:ℕ) {m:ℕ} (oF:0<p) (D:bC m) (h2:2<D.1.val)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)) (co:ℕ→ℕ)
    (C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):Prop where
  zero:∀ i j k,k5 D C i j k≠0→(i<j∧j<aD (aW D) 1∧aD (aW D) 1≤k∧k<aD (aW D) 3)∨(aD (aW D) 1≤ i∧i<aD (aW D) 2∧j<aD (aW D) 1∧aD (aW D) 2≤k∧k<aD (aW D) 3)
  bd:∀ i j k,k5 D C i j k<p^qW D k
  adL:∃ x∈y9 p D h2 (i6 D B (aP h2)) (i6 D B (a7 h2)) (i6 D B (cE h2)) (gW D h2 (dY D) co) (DO D h2 (dY D) co),jX D h2 C=nQ D h2 co x
  LH:q5 oF D h2 C∈l4 p oF D h2 (gW D h2 (dY D) co)
lemma aE.aaq {G:Type} [Group G] [Finite G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ} (hp:p.Prime) (hS:aE p u d X r) {m:ℕ} (bY:d.n≤ m) (bR:2≤d.s) (hsum:∑ t,d.a t=m) {D:bC m} {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} (e:hS.lA hp m bY bR hsum=⟨D,(B,C)⟩) (h2:2<D.1.val) (h3:D.1.val=3) (co:ℕ→ℕ) (Gb:∀ j< r 1,cQ d r j= co j):D9 p hp.pos D h2 B co C:=by
 obtain ⟨cf1,cf2,cf3,cf4,cf5,cf6, -,cf8⟩:=hS.k6 hp bY bR hsum e;have hn:d.n=aD r D.1.val:=(by rw[← cf1]; exact hS.iE.symm);have yQ:∀ w≤D.1.val,aD r w=aD (aW D) w:=lB (λw hw=>cf3 w (by rw[cf1]; exact hw));have hn3:d.n=aD r 3:=(by rw[hn,h3]);have f1:=yQ 1 (by omega);have f2:=yQ 2 (by omega);have f3:=yQ 3 (by omega);have e0:aD r 0=0:=rfl;have e0':aD (aW D) 0=0:=rfl;have e01:aD r 1=aD r 0+r 0:=dO r 0;have e12:aD r 2=aD r 1+r 1:=dO r 1;have kG:r 0=aW D 0:= cf3 0 (by rw[cf1]; omega);have gC:r 1=aW D 1:= cf3 1 (by rw[cf1]; omega);obtain ⟨g',S,hpw,JM,hl2,dC⟩:=hS.aa4 hp hn h2 (aF D) (λi=>cf3 i.val (by rw[cf1]; exact i.isLt)) (cP D) (λk=>by show qW D (aD (aW D) k.1.val+k.2.val)=_;funext j);have acJ:∀ (i:Fin D.1.val) (j v:Fin (aF D i)),(S.dH ⟨i,j⟩ ⟨i,v⟩).val=i6 D B i j v:=(by intro i j v;rw[hpw, ← cf6];unfold i6;rw[yQ _ i.isLt.le]);refine ⟨λi j k h=>?_,λi j k=>?_,⟨(S.jg h2,S.l_ h2),⟨⟨G,inferInstance,inferInstance,g',S,acJ (aP h2),acJ (a7 h2),acJ (cE h2),?_,?_,?_,rfl⟩,λj k v=>Fin.isLt _,λj k v=>Fin.isLt _⟩,?_⟩,?_⟩
 ·
   rw[cf5]at h
   have hz:=hS.v9 hn3 h
   rw[f1,f2,f3]at hz
   rcases hz with ⟨a1,a2,a3,a4⟩ | ⟨b1,b2,b3, -,b5,b6⟩
   · exact XD ⟨a1,a2,a3,a4⟩
   · exact XD ⟨a1,a2,a3,a4⟩
 ·
   rw[cf5, ← cf4]
   exact aa9 hp.pos hS.bounded i j k
 ·
   have hb:=hS.JK hn (by omega)
   rw[h3]at hb
   exact XU hb
 ·
   rw[← cf2]
   exact dC
 ·
   intro q hq
   obtain ⟨j,u9,Bz⟩:=(ZJ.mp hq).2
   have ko:j.val< r 1:=by have:j.val<aW D 1:=j.isLt;omega
   rw[← cf8 _ ko]at u9
   rw[← Gb _ ko]at Bz
   have f8:q.1<q.2:=by show q.1.val<q.2.val;rw[u9,Bz];exact hS.qZ bR ko
   funext v
   have hv:v.val< r 1:=by have:v.val<aW D 1:=v.isLt;omega
   rw[JM q.1 q.2 v f8,e0,XP,XP,u9,Bz,hS.J4 hp bR ko]
   unfold DO
   rw[u9,Bz, ← cf8 _ hv, ← Gb _ hv]
   by_cases hvj:v.val=j.val
   · rw[if_pos (by omega),if_pos ⟨by rw[hvj],by rw[hvj]⟩]
   · rw[if_neg (by omega),if_neg];rintro ⟨nZ,jN⟩;exact hvj (hS.zD bR hv ko nZ.symm jN.symm)
 ·
   refine Vw (funext λj=>funext λk=>funext λv=>?_) (funext λj=>funext λk=>funext λv=>?_)
   · show k5 D C (aD (aW D) 0+j.val) (aD (aW D) 0+k.val)
         (aD (aW D) 1+v.val)=if j<k then S.jg h2 j k v else 0
     rw[cf5,e0', ← f1];split_ifs with vV;(· rw[JM j k v vV,e0]);· by_contra d6;have hj0:j.val<aW D 0:=j.isLt;rcases hS.v9 hn3 d6 with (⟨a1, -⟩ | ⟨b1, -⟩);(· exact vV (by show j.val<k.val; omega));· exact vV (by show j.val<k.val; omega)
   · show k5 D C (aD (aW D) 1+j.val) (aD (aW D) 0+k.val)
         (aD (aW D) 2+v.val)=if k.val≤ co j.val then S.l_ h2 j k v else 0
     have u9:j.val< r 1:=(by have:j.val<aW D 1:=j.isLt;omega);rw[cf5,e0', ← f1, ← f2, ← Gb j.val u9];split_ifs with hk;(· rw[hl2 j k v hk,e0]);· by_contra d6;have C5:k.val<aW D 0:=k.isLt;rcases hS.v9 hn3 d6 with (⟨a1,a2, -, -⟩ | ⟨-, -, -,b4, -, -⟩);(· omega);· rw[Yj]at b4;exact hk (by omega)
 ·
   simp only[l4,Set.mem_ofPred_eq]
   intro q hq
   funext v
   apply YQ
   have hz:jr d q.1.val q.2.val (aD r 2+v.val)=0:=by by_cases f8:q.1<q.2;(· rw[Yj]at b4;obtain ⟨j,u9,Bz⟩:=(ZJ.mp hqD).2;have ko:j.val< r 1:=(by have:j.val<aW D 1:=j.isLt;omega);rw[u9,Bz, ← cf8 _ ko, ← Gb _ ko,hS.J4 hp bR ko,if_neg (by omega)]);· by_contra d6;have hq0:q.1.val<aW D 0:=q.1.isLt;rcases hS.v9 hn3 d6 with (⟨a1, -⟩ | ⟨b1, -⟩);(· exact f8 a1);· exact f8 a1
   show k5 D C (aD (aW D) 0+q.1.val) (aD (aW D) 0+q.2.val) (aD (aW D) 2+v.val) % p^cP D ⟨cE h2,v⟩=0
   rw[cf5,e0',XP,XP, ← f2,hz,Nat.zero_mod]
lemma I9 {p m:ℕ} (oF:0<p) {D:bC m} (h2:2<D.1.val) {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} {co:ℕ→ℕ} {C C':Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} (hC:D9 p oF D h2 B co C) (hC':D9 p oF D h2 B co C') (h1:jX D h2 C=jX D h2 C') (h3:q5 oF D h2 C=q5 oF D h2 C'):C=C':=by
 have e0:aD (aW D) 0=0:=rfl;have e01:aD (aW D) 1=aD (aW D) 0+aW D 0:=dO _ 0;have e12:aD (aW D) 2=aD (aW D) 1+aW D 1:=dO _ 1;have e23:aD (aW D) 3=aD (aW D) 2+aW D 2:=dO _ 2;have K1:∀ j0 k0 v (hj:j0<aW D 0) (hk:k0<aW D 0) (hv:v<aW D 1),k5 D C (aD (aW D) 0+j0) (aD (aW D) 0+k0) (aD (aW D) 1+v)=k5 D C' (aD (aW D) 0+j0) (aD (aW D) 0+k0) (aD (aW D) 1+v):=(λj0 k0 v hj hk hv=>congrFun (congrFun (congrFun (congrArg Ve h1) (⟨j0,hj⟩:Fin (aF D (aP h2)))) (⟨k0,hk⟩:Fin (aF D (aP h2)))) (⟨v,hv⟩:Fin (aF D (a7 h2))));have K2:∀ j0 k0 v (hj:j0<aW D 1) (hk:k0<aW D 0) (hv:v<aW D 2),k5 D C (aD (aW D) 1+j0) (aD (aW D) 0+k0) (aD (aW D) 2+v)=k5 D C' (aD (aW D) 1+j0) (aD (aW D) 0+k0) (aD (aW D) 2+v):=(λj0 k0 v hj hk hv=>congrFun (congrFun (congrFun (congrArg Pq h1) (⟨j0,hj⟩:Fin (aF D (a7 h2)))) (⟨k0,hk⟩:Fin (aF D (aP h2)))) (⟨v,hv⟩:Fin (aF D (cE h2))));have K3:∀ j0 k0 v (hj:j0<aW D 0) (hk:k0<aW D 0) (hv:v<aW D 2),k5 D C (aD (aW D) 0+j0) (aD (aW D) 0+k0) (aD (aW D) 2+v) % p^qW D (aD (aW D) 2+v)=k5 D C' (aD (aW D) 0+j0) (aD (aW D) 0+k0) (aD (aW D) 2+v) % p^qW D (aD (aW D) 2+v):=λj0 k0 v hj hk hv=>congrArg SN (congrFun (congrFun h3 ((⟨j0,hj⟩:Fin (aF D (aP h2))),(⟨k0,hk⟩:Fin (aF D (aP h2))))) (⟨v,hv⟩:Fin (aF D (cE h2))))
 have key:∀ i j k,k5 D C i j k=k5 D C' i j k:=by
  intro i j k;by_cases h0:k5 D C i j k=0∧k5 D C' i j k=0;· rw[h0.1,h0.2]
  have hz:(i<j∧j<aD (aW D) 1∧aD (aW D) 1≤k∧k<aD (aW D) 3)∨
      (aD (aW D) 1≤ i∧i<aD (aW D) 2∧j<aD (aW D) 1∧
        aD (aW D) 2≤k∧k<aD (aW D) 3):=by
   rcases not_and_or.mp h0 with h | h
   · exact hC.zero i j k h
   · exact hC'.zero i j k h
  rcases hz with (⟨a1,a2,a3,a4⟩ | ⟨b1,b2,b3,b4,b5⟩);(· exact hC'.zero i j k h;(· have:=K1 i j (k - aD (aW D) 1) (by omega) (by omega) (by omega);rwa[e0,XP,XP,VN a3]at this);· have:=K1 i j (k - aD (aW D) 1) (by omega) (by omega) (by omega);rw[e0,XP,XP,VN (show aD (aW D) 2≤k by omega)]at this;rwa[WD (hC.bd i j k),WD (hC'.bd i j k)]at this);· exact hC'.zero i j k h;rwa[e0,XP,VN b1,VN b4]at this
 funext i j k;apply YQ;rw[← QK D C i j k, ← QK D C' i j k];exact key _ _ _
lemma zB {p m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0})
    (D:bC m) (h2:2<D.1.val) (h3:D.1.val=3)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):
    (jt hp T D B).ncard≤
      (∑ β ∈(ZT (min (∑ v,cP D ⟨a7 h2,v⟩)
          (∑ v,cP D ⟨cE h2,v⟩)+1)).filter
          (λβ=> (∑ v,cP D ⟨cE h2,v⟩)≤D.2.1.val*β),
        p^(D.2.1.val*(β *(aF D (a7 h2)+(∑ v,cP D ⟨cE h2,v⟩)+1 - β)))*p^(((aF D (aP h2)).choose 2 - aF D (a7 h2))*(∑ v,cP D ⟨a7 h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β))*
        p ^(((aF D (aP h2)).choose 2 - aF D (a7 h2))*
          ∑ v,cP D ⟨cE h2,v⟩):=by
  rcases (jt hp T D B).eq_empty_or_nonempty with hE | ⟨C0,L8⟩
  · rw[hE,Y8];exact Z5 _
  obtain ⟨G0, -,u0,d0,X0,r0,nF,ab4,lL,aaw,e0⟩:=L8
  obtain ⟨c1,c2,c3, -, -, -,c7,c8⟩:=nF.k6 hp ab4 lL aaw e0
  have hn0:d0.n=aD r0 D.1.val:=by rw[← c1]; exact nF.iE.symm
  have GS:r0 0=aW D 0:= c3 0 (by rw[c1]; omega)
  have acE:r0 1=aW D 1:= c3 1 (by rw[c1]; omega)
  have abW:=(nF.KR hn0 (by omega) nF.wO).1
  have wI:∀ C∈jt hp T D B,D9 p hp.pos D h2 B (cQ d0 r0) C:=by rintro C ⟨G, -,u,d,X,r,hS,bY,bR,hsum,e⟩;obtain ⟨g1,g2,g3, -, -, -,g7, -⟩:=hS.k6 hp bY bR hsum e;refine hS.aaq hp bY bR hsum e h2 h3 _ (z6 hS nF bR (g2.trans c2.symm) ?_ ?_);(· rw[if_pos (by omega),if_pos ⟨by rw[hvj],by rw[hvj]⟩]);· intro k hk;rw[g7 k hk,c7 k (by rw[c2, ← g2]; exact hk)]
  have ko:∀ j:Fin (aF D (a7 h2)),j.val< r0 1:=λj=>by have:j.val<aW D 1:=j.isLt;omega
  have Gi:∀ q∈gW D h2 (dY D) (cQ d0 r0),q.1<q.2∧(q.1:ℕ)<D.2.1.val:=by intro q hq;obtain ⟨j,u9,Bz⟩:=(ZJ.mp hq).2;rw[← c8 _ (ko j)]at u9;refine ⟨?_,?_⟩;(· show q.1.val<q.2.val;rw[u9,Bz];exact nF.qZ lL (ko j));· rw[u9, ← c2];have:=nF.E0 lL j.val (ko j);omega
  have vh:∀ j:Fin (aF D (a7 h2)),dY D j.val<aF D (aP h2):=by intro j;show dY D j.val<aW D 0;rw[← c8 _ (ko j), ← GS];have:=nF.E0 lL j.val (ko j);omega
  have vT:∀ j:Fin (aF D (a7 h2)),cQ d0 r0 j.val<aF D (aP h2):=by intro j;show cQ d0 r0 j.val<aW D 0;rw[← GS];have:=nF.jO lL j.val (ko j);omega
  obtain ⟨F,hF⟩:∃ F:Fin (aF D (a7 h2))→Fin (aF D (aP h2))×Fin (aF D (aP h2)),∀ j,(F j).1.val=dY D j.val∧(F j).2.val= cQ d0 r0 j.val:=⟨λj=> (⟨_,vh j⟩,⟨_,vT j⟩),λj=> ⟨rfl,rfl⟩⟩
  have aaA:Zw F:=by intro j j' F7;have e1:dY D j.val=dY D j'.val:=(by rw[← (hF j).1, ← (hF j').1,F7]);have e2:cQ d0 r0 j.val= cQ d0 r0 j'.val:=(by rw[← (hF j).2, ← (hF j').2,F7]);rw[← c8 _ (ko j), ← c8 _ (ko j')]at e1;exact YQ (nF.zD lL (ko j) (ko j') e1 e2)
  have r4:gW D h2 (dY D) (cQ d0 r0)=Zb.image F:=by ext q;simp only[gW,ZJ,Ze,true_and,X8];constructor;(· rintro ⟨j,h1,jN⟩;exact ⟨j,Vw (YQ ((hF j).1.trans h1.symm)) (YQ ((hF j).2.trans jN.symm))⟩);· rintro ⟨j,h1,jN⟩;exact ⟨j,(hF j).1,(hF j).2⟩
  have z7:(gW D h2 (dY D) (cQ d0 r0)).card=aF D (a7 h2):=by rw[r4,XM _ aaA,Y9,Z4]
  have acQ:=xh (p:=p) (c:=D.1.val) (r :=aF D) (a:= cP D) hp h2 (i6 D B (aP h2)) (i6 D B (a7 h2)) (i6 D B (cE h2)) (s:=D.2.1.val) (by show D.2.1.val≤aW D 0; rw[← c2, ← GS]; exact abW) (gW D h2 (dY D) (cQ d0 r0)) Gi (DO D h2 (dY D) (cQ d0 r0)) (y9 p D h2 (i6 D B (aP h2)) (i6 D B (a7 h2)) (i6 D B (cE h2)) (gW D h2 (dY D) (cQ d0 r0)) (DO D h2 (dY D) (cQ d0 r0))) (λx hx =>hx.1)
  rw[z7]at acQ
  have Jg:=sP (Γ:=EO p D h2) (nO (p:=p) (λv:Fin (aF D (cE h2))=>cP D ⟨cE h2,v⟩)) (gW D h2 (dY D) (cQ d0 r0)) (λq hq=> (Gi q hq).1) (λ_ _=> ⟨0,Y7 hp.pos _⟩)
  rw[z7]at Jg
  have hΛfin:(y9 p D h2 (i6 D B (aP h2)) (i6 D B (a7 h2)) (i6 D B (cE h2)) (gW D h2 (dY D) (cQ d0 r0)) (DO D h2 (dY D) (cQ d0 r0))).Finite:=by
   refine (Oq (λy:(Fin (aF D (aP h2))→Fin (aF D (aP h2))→
       (v:Fin (aF D (a7 h2)))→Fin (p^cP D ⟨a7 h2,v⟩))×
       (Fin (aF D (a7 h2))→Fin (aF D (aP h2))→
         (v:Fin (aF D (cE h2)))→Fin (p^cP D ⟨cE h2,v⟩))=>
       ((λj k v=> (y.1 j k v).val,λj k v=> (y.2 j k v).val):kL D h2))).subset ?_
   rintro x ⟨-,Mj,hx2⟩;exact ⟨(λj k v=> ⟨x.1 j k v,Mj j k v⟩,λj k v=> ⟨x.2 j k v,hx2 j k v⟩),rfl⟩
  have eW:WT (λC=> (jX D h2 C,q5 hp.pos D h2 C)) (jt hp T D B):=by intro C hC C' hC' he;exact I9 hp.pos h2 (wI C hC) (wI C' hC') (congrArg Ve he) (congrArg Pq he)
  have o4:∀ C∈jt hp T D B,(λC=> (jX D h2 C,q5 hp.pos D h2 C)) C∈
      (nQ D h2 (cQ d0 r0) '' y9 p D h2 (i6 D B (aP h2)) (i6 D B (a7 h2))
        (i6 D B (cE h2)) (gW D h2 (dY D) (cQ d0 r0))
        (DO D h2 (dY D) (cQ d0 r0)))×ˢ
        l4 p hp.pos D h2 (gW D h2 (dY D) (cQ d0 r0)):=by
    intro C hC
    obtain ⟨x,hx,Dw⟩:=(wI C hC).adL
    show (jX D h2 C,q5 hp.pos D h2 C)∈_
    exact O1 ⟨x,hx,Dw.symm⟩ (wI C hC).LH
  calc (jt hp T D B).ncard
      ≤((nQ D h2 (cQ d0 r0) '' y9 p D h2 (i6 D B (aP h2)) (i6 D B (a7 h2)) (i6 D B (cE h2)) (gW D h2 (dY D) (cQ d0 r0)) (DO D h2 (dY D) (cQ d0 r0)))×ˢ l4 p hp.pos D h2 (gW D h2 (dY D) (cQ d0 r0))).ncard:=YL _ o4 eW ((hΛfin.image (nQ D h2 (cQ d0 r0))).prod (Zr _))
    _=(nQ D h2 (cQ d0 r0) '' y9 p D h2 (i6 D B (aP h2)) (i6 D B (a7 h2)) (i6 D B (cE h2)) (gW D h2 (dY D) (cQ d0 r0)) (DO D h2 (dY D) (cQ d0 r0))).ncard*(l4 p hp.pos D h2 (gW D h2 (dY D) (cQ d0 r0))).ncard:=Set.ncard_prod
    _≤(y9 p D h2 (i6 D B (aP h2)) (i6 D B (a7 h2)) (i6 D B (cE h2)) (gW D h2 (dY D) (cQ d0 r0)) (DO D h2 (dY D) (cQ d0 r0))).ncard*(l4 p hp.pos D h2 (gW D h2 (dY D) (cQ d0 r0))).ncard:=Za _ (OT hΛfin)
    _≤_:=Zt acQ Jg
end LfCBCount
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section LfsTransport
variable {G:Type u} [Group G] {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
end LfsTransport
section LfsIdent
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G} {S:aY p a g} {h2:2<c} {b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ} {b1:Fin (r (a7 h2))→Fin (r (a7 h2))→ℕ} {b2:Fin (r (cE h2))→Fin (r (cE h2))→ℕ}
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
def sD {m:ℕ} (r1 r2 s m2 m3:ℕ) (D:bC m):Prop:=∃ h2:2<D.1.val,D.1.val=3∧D.2.1.val=s∧aF D (aP h2)=r1∧aF D (a7 h2)=r2∧(∑ v,cP D ⟨a7 h2,v⟩)=m2 - m3∧(∑ v,cP D ⟨cE h2,v⟩)=m3
def gX (s m2 m3:ℕ):Finset ℕ:=(ZT (min (m2 - m3) m3+1)).filter (λβ=>m3≤ s*β)
def gO (r1 r2 s m2 m3 b2:ℕ):ℕ:=2^(s*(b2*(r2+m3+1 - b2)))*2^((r1.choose 2 - r2)*(m2 - m3) - (r1 - s).choose 2*b2)*2^((r1.choose 2 - r2)*m3)
def acX:Prop:=∀ m r1 r2 s lam m2 m3 r3:ℕ,∀ G∈eO m r1 r2 s lam m2 m3 r3,∃ D:bU 2 m,dW ZM m G D ∧sD r1 r2 s m2 m3 D.1∧oA (cP D.1)≤lP r1 r2 r3 lam m2 m3
def ade:Prop:=∃ C0:ℝ,∀ m:ℕ,1≤ m→(Zy (bC m):ℝ)≤(2:ℝ)^(C0*m*((Yf 2 m:ℝ)+1))
end CNT3MainDefs
section CNT3MainArith
lemma Gq {s m2 m3 β:ℕ}:β∈gX s m2 m3↔β≤ min (m2 - m3) m3∧m3≤ s*β:=by unfold gX;rw[ZJ,Zz,Nat.lt_add_one_iff]
lemma x8 (s m2 m3:ℕ):(gX s m2 m3).card≤ min (m2 - m3) m3+1:=(Rz _ _).trans (Xp _).le
lemma rP (n:ℕ):(n+1).choose 2=n+n.choose 2:=by have h:=TA n 1;rw[TQ]at h;exact h
lemma zP (a b:ℕ):a.choose 2+b.choose 2≤(a+b).choose 2:=by
 induction b with
 | zero=>rw[SU,Nat.choose_eq_zero_of_lt (by norm_num:0<2),SU]
 | succ b ih=>rw[← Nat.add_assoc,rP (a+b),rP b];omega
lemma pD (e:ℕ):((2^e:ℕ):ℝ)=(2:ℝ)^(e:ℝ):=by rw[Xv];norm_cast
lemma K5 {r1 r2 s m2 m3 β:ℕ} (kT:s≤ r1) (qP:r2≤ s.choose 2) (Qo:m3≤ m2) (vT:β≤ m2 - m3) (hb3:β≤ m3):(gO r1 r2 s m2 m3 β:ℝ)=(2:ℝ)^(lO r1 r2 s m2 m3 β):=by
 have hK:(r1 - s).choose 2+s.choose 2≤ r1.choose 2:=(by have:=zP (r1 - s) s;rwa[V6 kT]at this);have hC:r2≤ r1.choose 2:=(by omega);have hKb:(r1 - s).choose 2*β≤(r1.choose 2 - r2)*(m2 - m3):=Zt (by omega) vT;have vh:β≤ r2+m3+1:=by omega
 have e :gO r1 r2 s m2 m3 β=2^(s*(β *(r2+m3+1 - β))+
     ((r1.choose 2 - r2)*(m2 - m3) - (r1 - s).choose 2*β)+
       (r1.choose 2 - r2)*m3):=by
  unfold gO
  rw[XI,XI]
 rw[e,pD];congr 1;unfold lO;push_cast[Vv hKb,Vv hC,Vv Qo,Vv vh];ring
lemma HW {I:Finset ℕ} {n:ℕ} (hI:I.card≤n+1) (g e:ℕ→ℝ) (b:ℕ) (hg:∀ β∈I,g β≤(2:ℝ)^(e β)) (hb:∀ β∈I,e β≤e b):∑ β∈I,g β≤((n:ℝ)+1)*(2:ℝ)^(e b):=by
 calc ∑ β∈I,g β≤∑ _β∈I,(2:ℝ)^(e b):=YS λβ h=>
       (hg β h).trans (VK (by norm_num) (hb β h))
   _=(I.card:ℝ)*(2:ℝ)^(e b):=by rw[XB,nsmul_eq_mul]
   _≤((n:ℝ)+1)*(2:ℝ)^(e b):=by gcongr;exact_mod_cast hI
lemma aa2 {N m n PW:ℕ} {C0 E:ℝ} (hD:∀ m:ℕ,1≤ m→(Zy (bC m):ℝ)≤(2:ℝ)^(C0*m*((Yf 2 m:ℝ)+1))) (hm:1≤ m) (hn:n≤ m) (hN:1≤N) (h:(N:ℝ)≤(Zy (bC m):ℝ)*2^PW*(((n:ℝ)+1)*(2:ℝ)^E)):R7 2 (N:ℝ)≤(C0+1)*(m:ℝ)*((Yf 2 m:ℝ)+1)+(PW:ℝ)+E:=by
 have h1:=hD m hm;have h2n:n+1≤2^(Yf 2 m+1):=(by have h':m<2^(Yf 2 m+1):=UL (by norm_num) m;omega);have hL:(n:ℝ)+1≤(2:ℝ)^((Yf 2 m:ℝ)+1):=(by have h':((n+1:ℕ):ℝ)≤((2^(Yf 2 m+1):ℕ):ℝ):=(by exact_mod_cast h2n);rw[pD]at h';push_cast at h';exact h');have afb:(2:ℝ)^PW=(2:ℝ)^(PW:ℝ):=(Xv 2 PW).symm;have ad6:(0:ℝ)<N:=(by exact_mod_cast hN);have hm':(1:ℝ)≤ m:=(by exact_mod_cast hm);have A9:(0:ℝ)≤(Yf 2 m:ℝ):=VB _;rw[Real.logb_le_iff_le_rpow (by norm_num) ad6]
 calc (N :ℝ)≤(Zy (bC m):ℝ)*2^PW*(((n:ℝ)+1)*(2:ℝ)^E):=h
   _≤(2:ℝ)^(C0*m*((Yf 2 m:ℝ)+1))*(2:ℝ)^(PW:ℝ)*((2:ℝ)^((Yf 2 m:ℝ)+1)*(2:ℝ)^E):=by rw[afb];gcongr
   _ = (2 :ℝ)^(C0*m*((Yf 2 m:ℝ)+1)+(PW:ℝ)+(((Yf 2 m:ℝ)+1)+E)):=by
       rw [← UH (by norm_num), ← UH (by norm_num),
         ← UH (by norm_num)]
   _≤(2:ℝ)^((C0+1)*(m:ℝ)*((Yf 2 m:ℝ)+1)+(PW:ℝ)+E):=by apply VK (by norm_num);nlinarith[mul_nonneg (sub_nonneg.mpr hm') A9]
lemma ac5:ade:=by
 refine ⟨7,λm hm=>?_⟩;have h1:=Dk m hm;have f8:m<2^(Yf 2 m+1):=UL (by norm_num) m;have h2:(m+1)^(5*m+2)≤2^((Yf 2 m+1)*(5*m+2)):=(by rw[WP];exact XX (by omega) _);have h3:(Yf 2 m+1)*(5*m+2)≤7*m*(Yf 2 m+1):=(by rw[Nat.mul_comm (Yf 2 m+1)];exact Za _ (by omega));have h4:Zy (bC m)≤2^(7*m*(Yf 2 m+1)):=h1.trans (h2.trans (Zk (by norm_num) h3))
 calc (Zy (bC m):ℝ)≤((2^(7*m*(Yf 2 m+1)):ℕ):ℝ):=by
       exact_mod_cast h4
   _=(2:ℝ)^((7:ℝ)*m*((Yf 2 m:ℝ)+1)):=by rw[pD];congr 1;norm_num
end CNT3MainArith
section CNT3MainCount
variable {m r1 r2 s lam m2 m3 r3:ℕ}
lemma Lh (D:bC m) (hL:sD r1 r2 s m2 m3 D)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)):
    (jt ZM (eO m r1 r2 s lam m2 m3 r3) D B).ncard≤
      ∑ β∈gX s m2 m3,gO r1 r2 s m2 m3 β:=by
 obtain ⟨h2,h3,hs,gC,qP,bR,QF⟩:=hL
 have h:=zB ZM (eO m r1 r2 s lam m2 m3 r3) D h2 h3 B
 rw[bR,QF,gC,qP]at h
 refine h.trans (VG ?_)
 rw[hs,S6]
 rfl
lemma JY (hPW:acX) (d6:(eO m r1 r2 s lam m2 m3 r3).Nonempty):
    1 ≤ m∧s≤ r1∧r2≤ s.choose 2∧m3≤ m2∧r2≤ m2 - m3∧
      (gX s m2 m3).Nonempty∧1≤(fG m r1 r2 s lam m2 m3 r3).ncard:=by
 obtain ⟨G,hG⟩:=d6
 have hm:=uZ hG
 obtain ⟨c1,c2, -,c4, -, -⟩:=xZ hG
 have:Fact (Xi 2):=⟨ZM⟩
 obtain ⟨-, -, -, -, -, -, -,s5,Gh, -⟩:=(jv G).mp hG
 have Qo:m3≤ m2:=by have cT:ZB (lcs G 2)≤ZB (lcs G 1):=YK (a9 (by norm_num));rw[s5,Gh]at cT;exact g8 (p:=2) (UE 2) cT
 obtain ⟨Df,rV,hL, -⟩:=hPW m r1 r2 s lam m2 m3 r3 G hG
 have aet:r2≤ m2 - m3:=by obtain ⟨h2, -, -, -,qP,bR, -⟩:=hL;have hsum:∑ _v:Fin (aF Df.1 (a7 h2)),1≤∑ v,cP Df.1 ⟨a7 h2,v⟩:=YS (λv _=>Ec Df.1 _);have cZ:∑ _v:Fin (aF Df.1 (a7 h2)),(1:ℕ)=aF Df.1 (a7 h2):=(by rw[XB,Y9,Z4,smul_eq_mul,Uj]);omega
 have hC:Df.2.2∈jt ZM (eO m r1 r2 s lam m2 m3 r3) Df.1 Df.2.1:=⟨G,hG,rV⟩
 have hA:=Lh (lam:=lam) (r3:=r3) Df.1 hL Df.2.1
 have mC:0< (jt ZM (eO m r1 r2 s lam m2 m3 r3) Df.1 Df.2.1).ncard:=(Set.ncard_pos (Zr _)).mpr ⟨Df.2.2,hC⟩
 have O7:(gX s m2 m3).Nonempty:=by rcases Finset.eq_empty_or_nonempty (gX s m2 m3) with (h | h);(· rw[h,OM]at hA;omega);· exact h
 have KM:1≤(fG m r1 r2 s lam m2 m3 r3).ncard:=(Set.ncard_pos oz).mpr ⟨_,G,hG,rfl⟩
 exact ⟨by omega,c2,c4,Qo,aet,O7,KM⟩
end CNT3MainCount
section CNT3MainThm
end CNT3MainThm
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section C3PWArith
lemma Fv {c:ℕ} {r :Fin c→ℕ} (a:aR c r→ℕ) (hc:c=3)
    (R0 R1 R2 S0 S1 S2:ℕ)
    (hr :∀ i:Fin c,r i=if i.val=0 then R0 else if i.val=1 then R1 else R2)
    (hs:∀ i:Fin c,sL a i=if i.val=0 then S0 else if i.val=1 then S1 else S2):
    oA a=(R0*(S1+S2)+(R0 - 1)*(S0 - R0))+(R1*S2+(R1 - 1)*(S1 - R1))+
      (R2 - 1)*(S2 - R2):=by
  subst hc
  have kG:r 0=R0:=by simp +decide [hr]
  have gC:r 1=R1:=by simp +decide [hr]
  have qP:r 2=R2:=by simp +decide [hr]
  have lL:sL a 0=S0:=by simp +decide [hs]
  have hs1:sL a 1=S1:=by simp +decide [hs]
  have bR:sL a 2=S2:=by simp +decide [hs]
  have hm0:oM a 0=S1+S2:=by unfold oM;rw[Xo,V8];simp +decide [hs1,bR]
  have hm1:oM a 1=S2:=by unfold oM;rw[Xo,V8];simp +decide [bR]
  have s5:oM a 2=0:=by unfold oM;rw[Xo,V8];simp +decide
  unfold oA
  simp only[V8,hm0,hm1,s5,lL,hs1,bR,kG,gC,qP]
  ring
end C3PWArith
section C3Layer
lemma oa {H:Type u} [Group H] (i:ℕ):ZB (fq H i)*ZB (lcs H (i+1))=ZB (lcs H i):=by have h1:=Zq ((lcs H (i+1)).subgroupOf (lcs H i));have h2:=Z9 (XQ (a9 (Xd i):lcs H (i+1)≤lcs H i)).toEquiv;rw[h2]at h1;rw[mul_comm];exact h1
lemma oc {p m:ℕ} (hp:p.Prime) {H:Type u} [Group H] [Finite H] {D:bC m} {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} (hc:dW hp m H (⟨D,(B,C)⟩:bU p m)) (i:Fin D.1.val) (hlast:i.val+1<D.1.val∨lcs H (i.val+1)=⊥):ZB (fq H i.val)=p^sL (cP D) i:=by obtain ⟨u,d,X,r,hS,bY,bR,hsum,e⟩:=hc;obtain ⟨c1, -,c3,c4, -⟩:=hS.k6 hp bY bR hsum e;have hn:d.n=aD r hS.nL:=hS.iE.symm;have hi:i.val<hS.nL:=(by rw[c1]; exact i.isLt);have hl:i.val+1<hS.nL∨lcs H (i.val+1)=⊥:=(by rw[c1]; exact hlast);have h:=(hS.toaY hp hn).C8 hp.pos ⟨i.val,hi⟩ hl;refine h.trans ?_;congr 1;show ∑ v:Fin (r i.val),d.a (hS.aV hn ⟨⟨i.val,hi⟩,v⟩)=∑ v:Fin (aW D i.val),qW D (aD (aW D) i.val+v.val);have e1:∑ v:Fin (r i.val),d.a (hS.aV hn ⟨⟨i.val,hi⟩,v⟩)=∑ v:Fin (r i.val),l6 d (aD r i.val+v.val):=Z6 rfl (λv _=> (hS.tM hn ⟨⟨i.val,hi⟩,v⟩).symm);rw[e1,XL (λv=>l6 d (aD r i.val+v)) (r i.val),XL (λv=>qW D (aD (aW D) i.val+v)) (aW D i.val),c3 i.val hi,lB (c:=i.val) (λw hw=>c3 w (by omega)) i.val YI,c4]
end C3Layer
section C3Ranks
variable {G:Type u} [Group G] [Finite G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
lemma aE.ab2 (hp:p.Prime) (hS:aE p u d X r) (bR:2≤d.s) (h3:lcs G 2≠⊥) (h4:lcs G 3=⊥):hS.nL=3:=by
 have h1:=hS.t7 bR;rcases Xc hS.nL 4 with (f8 | FU);· rcases (show hS.nL=2∨hS.nL=3 by omega) with (h | h);(· exfalso;have hb:=hS.JK hS.iE.symm (by omega);rw[h]at hb;exact h3 hb);· exfalso
 · rcases (show hS.nL=2∨hS.nL=3 by omega) with (h | h);have mC:=hS.Qv hp 3 (by omega);have cZ:=hS.lG 3;rw[h4,VA]at cZ;have hK:1≤ZB (dK p G 3):=XJ
   have hP:p≤p^r 3:=by
    calc p=p^1:=(pow_one p).symm
      _≤p^r 3:=Zk hp.pos mC
   have hm:=Zt hP hK;rw[Uj,cZ]at hm;have:=hp.two_le;omega
lemma aE.ab_ (hp:p.Prime) (hS:aE p u d X r):r 0=ZP G:=by have:Fact p.Prime:=⟨hp⟩;have qM:IsPGroup p G:=Z8 hS.fo.card;have h1:p^r 0*ZB (bZ p G)=ZB (lcs G 0):=hS.lG 0;have h2:=Xj (frattini G);rw[lJ qM,eD qM]at h2;have h3:ZB (lcs G 0)=ZB G:=(by rw[lcs_zero,Yq]);have h4:0<ZB (bZ p G):=XJ;have h6:p^r 0*ZB (bZ p G)=p^ZP G*ZB (bZ p G):=(by rw[← h2, ← h3,h1]);exact Zj hp.two_le (YF h4 h6)
lemma aE.acj [hp:Fact p.Prime] (hS:aE p u d X r):r 1=r2 p G:=by have h1:p^r 1*ZB (pN p G)=ZB (lcs G 1):=hS.lG 1;have h2:ZB (lcs G 1)=ZB (pN p G)*p^r2 p G:=yW;have h4:0<ZB (pN p G):=XJ;have h6:p^r 1*ZB (pN p G)=p^r2 p G*ZB (pN p G):=(by rw[h1,h2,mul_comm]);exact Zj hp.out.two_le (YF h4 h6)
omit [Finite G] in
lemma tB (h4:lcs G 3=⊥):commutator (lcs G 2)=⊥:=by rw[eq_bot_iff,Wa,YC];intro x _ y _;rw[WV];have h:⁅(x:G),(y:G)⁆∈lcs G 3:=a8 x.2 (y:G);rw[h4,WV]at h;have e:((⁅x,y⁆:lcs G 2):G)=⁅(x:G),(y:G)⁆:=(by simp only[commutatorElement_def,Subgroup.coe_mul,Subgroup.coe_inv]);exact Zn (e.trans h)
lemma aE.ab3 (hp:p.Prime) (hS:aE p u d X r) (h4:lcs G 3=⊥):r 2=ZP (lcs G 2):=by
 have:Fact p.Prime:=⟨hp⟩;have qM:IsPGroup p G:=Z8 hS.fo.card;have hK:IsPGroup p (lcs G 2):=qM.to_subgroup _;have wc:=tB h4;have QI:(bZ p (lcs G 2)).map (lcs G 2).subtype=dK p G 2:=(by show (ZA (ZF (λg:lcs G 2=>g^p))⊔commutator (lcs G 2)).map (lcs G 2).subtype=lcs G 3⊔ZA (ZF (λg:lcs G 2=> (g:G)^p));rw[wc,sup_bot_eq,h4,bot_sup_eq,Xb, ← Wh];refine congrArg ZA (congrArg ZF ?_);funext g;exact map_pow (lcs G 2).subtype g p);have l8:ZB ((bZ p (lcs G 2)).map (lcs G 2).subtype)=ZB (bZ p (lcs G 2)):=(Z9 (Subgroup.equivMapOfInjective _ _ (lcs G 2).subtype_injective).toEquiv).symm;rw[QI]at l8;have h1:p^r 2*ZB (dK p G 2)=ZB (lcs G 2):=hS.lG 2;have h2:=Zq (bZ p (lcs G 2));have h3:(bZ p (lcs G 2)).index =p^ZP (lcs G 2):= oR hK;rw[h3]at h2;have h5:0<ZB (bZ p (lcs G 2)):=XJ
 have h6:p^r 2*ZB (bZ p (lcs G 2))=
     p^ZP (lcs G 2)*ZB (bZ p (lcs G 2)):=
   calc p^r 2*ZB (bZ p (lcs G 2))=p^r 2*ZB (dK p G 2):=by rw[l8]
     _=ZB (lcs G 2):=h1
     _=ZB (bZ p (lcs G 2))*p^ZP (lcs G 2):=h2.symm
     _=p^ZP (lcs G 2)*ZB (bZ p (lcs G 2)):=mul_comm _ _
 exact Zj hp.two_le (YF h5 h6)
omit [Finite G] in
lemma aE.K4 (hS:aE p u d X r):b8 G≤d.s:=by unfold b8;apply Wi;refine ⟨λi:Fin d.s=>u i.val,?_⟩;have e:ZF (λi:Fin d.s=>u i.val)=u '' ZI d.s:=(by ext y;constructor;(· rintro ⟨i,rfl⟩;exact ⟨i.val,i.isLt,rfl⟩);· rintro ⟨i,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩);rw[e];exact hS.wO
end C3Ranks
section CNT3Codes
variable {m r1 r2 s lam m2 m3 r3:ℕ}
noncomputable def jc (m r1 r2 s lam m2 m3 r3:ℕ):Finset (bC m):=by
 classical
 exact Zb.filter (λD =>D.2.1.val=s∧∃ G∈eO m r1 r2 s lam m2 m3 r3,∃ x:(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m))×(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)),dW ZM m G (⟨D,x⟩:bU 2 m))
lemma vI {D:bC m}:
    D ∈ jc m r1 r2 s lam m2 m3 r3↔D.2.1.val=s∧∃ G∈eO m r1 r2 s lam m2 m3 r3,
      ∃ x:(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m))×
        (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)),
        dW ZM m G (⟨D,x⟩:bU 2 m):=by
 simp only[jc,ZJ,Ze,true_and]
lemma adb:∀ G∈eO m r1 r2 s lam m2 m3 r3,∃ D:bU 2 m,dW ZM m G D ∧D.1∈jc m r1 r2 s lam m2 m3 r3:=by intro G hG;have:Fact (Xi 2):=⟨ZM⟩;have Qg:b8 G=s:=((jv G).mp hG).2.2.2.2.2.1;have w5:lcs G 1≠⊥:=(by intro h;apply hG.2.1;rw[eq_bot_iff, ← h];exact a9 (by norm_num));obtain ⟨u,d,X,r,bR,p9, -, -, -, -,bY, -,hS⟩:=q6 ZM hG.1 w5;have hsum:∑ t,d.a t=m:=(by have h1:=hS.fo.card;rw[hG.1]at h1;exact (Zj (UE 2) h1).symm);have La:2≤d.s:=(by rw[p9]; exact bR);have hc:dW ZM m G (hS.lA ZM m bY La hsum):=⟨u,d,X,r,hS,bY,La,hsum,rfl⟩;have hDs:(hS.lA ZM m bY La hsum).1.2.1.val=s:=p9.trans Qg;exact ⟨_,hc,vI.mpr ⟨hDs,G,hG,(hS.lA ZM m bY La hsum).2,hc⟩⟩
lemma zv {G:FiniteGrp.{0}} (hG:G∈eO m r1 r2 s lam m2 m3 r3)
    {D:bC m} {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)}
    (hc:dW ZM m G (⟨D,(B,C)⟩:bU 2 m)):
    D.1.val=3∧aW D 0=r1∧aW D 1=r2∧aW D 2=r3∧s≤D.2.1.val∧m3≤ m2∧
      (∀ h:0<D.1.val,sL (cP D) ⟨0,h⟩=r1+lam)∧
      (∀ h:1<D.1.val,sL (cP D) ⟨1,h⟩=m2 - m3)∧
      (∀ h:2<D.1.val,sL (cP D) ⟨2,h⟩=m3):=by
 have:Fact (Xi 2):=⟨ZM⟩
 obtain ⟨cZ,h3,h4,gC,qP,hs, -,s5,Gh,hr3⟩:=(jv G).mp hG
 have hm:=uZ hG
 have hc':=hc
 obtain ⟨u,d,X,r,hS,bY,bR,hsum,e⟩:=hc
 obtain ⟨c1,c2,c3, -⟩:=hS.k6 ZM bY bR hsum e
 have hnL:=hS.ab2 ZM bR h3 h4
 have hD3:D.1.val=3:= c1.symm.trans hnL
 have L1:∀ h:1<D.1.val,sL (cP D) ⟨1,h⟩+m3=m2:=by intro h;have a1:ZB (fq G 1)=2^sL (cP D) ⟨1,h⟩:= oc ZM hc' ⟨1,h⟩ (XD (show 1+1<D.1.val by omega));have a2:ZB (fq G 1)*ZB (lcs G 2)=ZB (lcs G 1):= oa 1;rw[a1,s5,Gh, ← XI]at a2;exact Zj (UE 2) a2
 have h1D:1<D.1.val:=by omega
 have aex:m3≤ m2:=by have:=L1 h1D;omega
 refine ⟨hD3,?_,?_,?_,?_,aex,?_,?_,?_⟩
 · rw[← c3 0 (by omega),hS.ab_ ZM,gC]
 · rw[← c3 0 (by omega),hS.ab_ ZM,gC]
 · rw[← c3 0 (by omega),hS.ab_ ZM,gC]
 · rw[← c2, ← hs];exact hS.K4
 · intro h;have a1:ZB (fq G 0)=2^sL (cP D) ⟨0,h⟩:= oc ZM hc' ⟨0,h⟩ (XD (show 0+1<D.1.val by omega));have a2:ZB (fq G 0)*ZB (lcs G 1)=ZB (lcs G 0):= oa 0;rw[a1,s5,lcs_zero,Yq,cZ, ← XI]at a2;have:=Zj (UE 2) a2;omega
 · intro h;have:=L1 h;omega
 · intro h;have a1:ZB (fq G 2)=2^sL (cP D) ⟨2,h⟩:= oc ZM hc' ⟨2,h⟩ (XU h4);have a2:ZB (fq G 2)*ZB (lcs G 3)=ZB (lcs G 2):= oa 2;rw[a1,h4,VA,Uj,Gh]at a2;exact Zj (UE 2) a2
lemma mD {D:bC m} (hD:D∈jc m r1 r2 s lam m2 m3 r3):
    D.1.val=3∧aW D 0=r1∧aW D 1=r2∧aW D 2=r3∧D.2.1.val=s∧m3≤ m2∧
      (∀ h:0<D.1.val,sL (cP D) ⟨0,h⟩=r1+lam)∧
      (∀ h:1<D.1.val,sL (cP D) ⟨1,h⟩=m2 - m3)∧
      (∀ h:2<D.1.val,sL (cP D) ⟨2,h⟩=m3):=by
 obtain ⟨hDs,G,hG,⟨B,C⟩,hc⟩:=vI.mp hD
 obtain ⟨a1,a2,a3,a4, -,a6⟩:=zv hG hc
 exact ⟨a1,a2,a3,a4,hDs,a6⟩
lemma Db {D:bC m} (hD:D∈jc m r1 r2 s lam m2 m3 r3)
    (h2:2<D.1.val):
    aF D (aP h2)=r1∧aF D (a7 h2)=r2∧aF D (cE h2)=r3∧
      D.2.1.val=s∧m3≤ m2∧
      ∑ v,cP D ⟨aP h2,v⟩=r1+lam∧∑ v,cP D ⟨a7 h2,v⟩=m2 - m3∧
      ∑ v,cP D ⟨cE h2,v⟩=m3:=by
 obtain ⟨-,hR0,hR1,hR2,hs,hm,nF,Qm,O6⟩:=mD hD
 exact ⟨hR0,hR1,hR2,hs,hm,nF (by omega),Qm (by omega),O6 h2⟩
lemma Km {D:bC m} (hD:D∈jc m r1 r2 s lam m2 m3 r3):oA (cP D)=lP r1 r2 r3 lam m2 m3:=by obtain ⟨h3,hR0,hR1,hR2, -,hm,nF,Qm,O6⟩:=mD hD;rw[Fv (cP D) h3 r1 r2 r3 (r1+lam) (m2 - m3) m3 ?_ ?_];(· unfold lP;rw[V6 hm,Yj]);(· rintro ⟨i,hi⟩;have:i<3:=(by omega);interval_cases i;(· show aW D 0=_;simp[hR0]);(· show aW D 1=_;simp[hR1]);· show aW D 2=_;simp[hR2]);· unfold lP;have:i<3:=(by omega);interval_cases i;(· rw[nF hi];simp);(· rw[nF hi];simp);· rw[O6 hi];simp
lemma aaB {D:bC m} (hD:D∈jc m r1 r2 s lam m2 m3 r3):oA (cP D)≤lP r1 r2 r3 lam m2 m3:=(Km hD).le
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
def EE {r n:ℕ} {M:Type*} [Neg M] [Zero M] (y:Fin r→Fin r→Fin n→M):
    Fin n→Matrix (Fin r) (Fin r) M:=
  λv j k=>if j<k then y j k v else if k<j then -y k j v else 0
def gY (p:ℕ) {r n:ℕ} (x:Fin r→Fin r→Fin n→ℕ):Fin n→Matrix (Fin r) (Fin r) (ZMod p):=EE (λj k v=> (x j k v:ZMod p))
lemma Nl {r n:ℕ} {M:Type*} [Neg M] [Zero M] {y y':Fin r→Fin r→Fin n→M} (h:∀ j k,j<k→∀ v,y j k v=y' j k v):EE y=EE y':=by funext v;ext j k;show (if j<k then y j k v else if k<j then -y k j v else 0)=(if j<k then y' j k v else if k<j then -y' k j v else 0);split_ifs with h1 h2;(· exact h j k h1 v);(· rw[h k j h2 v]);· rw[h k j h2 v]
lemma Fn {F:Type*} [Field F] {r n:ℕ} (y:Fin r→Fin r→Fin n→F) (M:Fin n→Matrix (Fin r) (Fin r) F) (hA:∀ v,Alt2.kN (M v)) (h:∀ j k,j<k→∀ v,M v j k=y j k v):EE y=M:=by funext v;ext j k;show (if j<k then y j k v else if k<j then -y k j v else 0)=M v j k;split_ifs with h1 h2;(· exact (h j k h1 v).symm);(· rw[(hA v).2 k j,h k j h2 v]);· rw[(hA v).2 k j,h k j h2 v];subst vV;exact ((hA v).1 _).symm
lemma MH (p:ℕ) {m:ℕ} (D:bC m) (h2:2<D.1.val) (co:ℕ→ℕ) (x:kL D h2):gY p (nQ D h2 co x).1=gY p x.1:=Nl λj k vV v=>by show (((if j<k then x.1 j k v else 0:ℕ)):ZMod p)=_;rw[if_pos vV]
end CbtTup
section CbtLead
variable {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ}
end CbtLead
section CbtBasis
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G}
lemma aY.aaC [hp:Fact p.Prime] [Finite G] (S:aY p a g)
    (h0:0<c) (kG:p^r ⟨0,h0⟩*ZB (bZ p G)=ZB G):
    ∃ bV:Basis (Fin (r ⟨0,h0⟩)) (ZMod p) (Additive (VQ p G)),
      ∀ j,bV j=ZC (b9 p G (g ⟨⟨0,h0⟩,j⟩)):=by
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yv (ZMod p) (Additive (VQ p G)):=inferInstance
 let w:Fin (r ⟨0,h0⟩)→ Additive (VQ p G):=λj=>ZC (b9 p G (g ⟨⟨0,h0⟩,j⟩))
 have key :∀ x:G,ZC (b9 p G x)∈ZS (ZMod p) (ZF w):=by
  intro x;have hx:x∈lcs G ((⟨0,h0⟩:Fin c):ℕ):=ZQ x
  have hb:=S.p8 ⟨0,h0⟩ ((b9 p G).comp (lcs G ((⟨0,h0⟩:Fin c):ℕ)).subtype)
    (λy hy=>by show b9 p G (y:G)=1;refine (Zm).1 ?_;rw[A3];exact dE p 0 hy)
    (λv=> (S.nf.coord x ⟨⟨0,h0⟩,v⟩).val)
    (m4 g S.mem (λh=> (S.nf.coord x h).val) ⟨0,h0⟩) hx
    (S.oD ⟨0,h0⟩ hx)
  have e :ZC (b9 p G x)=∑ v,(S.nf.coord x ⟨⟨0,h0⟩,v⟩).val•w v:=by
   calc Additive.ofMul (b9 p G x)=ZC
         ((b9 p G).comp (lcs G ((⟨0,h0⟩:Fin c):ℕ)).subtype ⟨x,hx⟩):=rfl
     _=ZC (∏ v:Fin (r ⟨0,h0⟩),(b9 p G).comp (lcs G ((⟨0,h0⟩:Fin c):ℕ)).subtype ⟨g ⟨⟨0,h0⟩,v⟩,S.mem ⟨⟨0,h0⟩,v⟩⟩^(S.nf.coord x ⟨⟨0,h0⟩,v⟩).val):= congrArg ZC hb
     _=_:=by rw[ofMul_prod];exact Z6 rfl λv _=>ofMul_pow _ _
  rw[e];exact sum_mem λv _=>nsmul_mem (Z3 (SG (f:=w) v):w v∈ZS (ZMod p) (ZF w)) _
 have oW:⊤≤ZS (ZMod p) (ZF w):=by intro y _;obtain ⟨x,hx⟩:= cV (p:=p) (G:=G) (ZK y);have e:y=ZC (b9 p G x):=(by rw[hx];rfl);rw[e];exact key x
 have cZ:Zy (Fin (r ⟨0,h0⟩))=WU (ZMod p) (Additive (VQ p G)):=by rw[Z4];have h1:=jq (p:=p) (bZ p G);rw[yZ (p:=p) (G:=G)]at h1;have h3:=Zq (bZ p G);rw[h1, ← kG,mul_comm (p^r ⟨0,h0⟩)]at h3;have mC:0<ZB (bZ p G):=XJ;exact (Zj hp.out.two_le (Xr mC h3)).symm
 refine ⟨basisOfTopLeSpanOfCardEqFinrank w oW cZ,λj=>?_⟩
 rw[Rj]
end CbtBasis
section CbtTuple
variable {G:Type} [Group G] [Finite G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
end CbtTuple
section CbtBrDef
variable {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
end CbtBrDef
section CbtReal
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G} {S:aY p a g} {h2:2<c} {b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ} {b1:Fin (r (a7 h2))→Fin (r (a7 h2))→ℕ} {b2:Fin (r (cE h2))→Fin (r (cE h2))→ℕ}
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
lemma acY:acX:=by intro m r1 r2 s lam m2 m3 r3 G hG;obtain ⟨D,hc,hD⟩:=adb G hG;have h3:D.1.1.val=3:=(mD hD).1;have h2:2<D.1.1.val:=(by omega);obtain ⟨gC,qP, -,hs, -, -,bR,QF⟩:=Db hD h2;exact ⟨D,hc,⟨h2,h3,hs,gC,qP,bR,QF⟩,aaB hD⟩
variable {m r1 r2 s lam m2 m3 r3:ℕ}
end CNT3Final
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
section Mult3FinalDefs
abbrev mO:Type 1:=(m k:ℕ)→FiniteGrp.{0}→ bU 2 m→Prop
abbrev EK {m:ℕ} (D:bC m):Type:=Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)
def nJ (F:mO) (m r1 r2 s m2 m3 r3 k:ℕ) (D:bC m) (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)):Set (EK D):={C | ∃ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,F m k G (⟨D,(B,C)⟩:bU 2 m)}
def LG (F:mO):Prop:=∃ C:ℕ,∀ m r1 r2 s m2 m3 r3 k:ℕ,∀ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,(∀ x:bU 2 m,F m k G x→dW ZM m G x∧x.1.2.1.val=s)∧2^((r1 - s)^2)≤{x:bU 2 m | F m k G x}.ncard*2^((r1 - s)*k+C*m)
def Ln (F:mO):Prop:=∃ C:ℕ,∀ m r1 r2 s m2 m3 r3 k:ℕ,∀ D:bC m,sD r1 r2 s m2 m3 D→∀ B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m),∃ S:ℕ→ Set (EK D),nJ F m r1 r2 s m2 m3 r3 k D B⊆ ⋃ β∈gX s m2 m3,S β∧∀ β∈gX s m2 m3,(S β).ncard*2^(s*k*r2)≤gO r1 r2 s m2 m3 β *2^(k*(r1 - k)+C*m)
def QW:Prop:=∃ C:ℝ,∀ m r1 r2 s m2 m3 r3:ℕ,(eO m r1 r2 s 0 m2 m3 r3).Nonempty→∃ b2 k:ℕ,m3≤ s*b2∧b2≤ m2 - m3∧b2≤ m3∧k≤ r1 - s∧Real.logb 2 ((fG m r1 r2 s 0 m2 m3 r3).ncard:ℝ)≤C*(m:ℝ)*((Yf 2 m:ℝ)+1)+(lP r1 r2 r3 0 m2 m3:ℝ)+lO r1 r2 s m2 m3 b2 - ((r1 - s:ℕ):ℝ)^2+(k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2)
end Mult3FinalDefs
namespace Mult3
section M3FDecomp
variable {m r1 r2 s m2 m3 r3:ℕ}
lemma acl {lam z k:ℕ} {G:FiniteGrp.{0}} (hG:G∈fF m r1 r2 s lam m2 m3 r3 z k):k≤ r1 - s:=by have:=H7 hG;omega
lemma abh {G:FiniteGrp.{0}} (hG:G∈eO m r1 r2 s 0 m2 m3 r3):∃ k:ℕ,k≤ r1 - s∧G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k:=by obtain ⟨z,k,h1,h2,hz⟩:=BZ hG;have Gv:z=r1 - s:=(by omega);rw[Gv]at hz;exact ⟨k,acl hz,hz⟩
lemma zX:
    (fG m r1 r2 s 0 m2 m3 r3).ncard≤
      ∑ k∈ZT (r1 - s+1),(i7 m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard:=by
 have gT:fG m r1 r2 s 0 m2 m3 r3⊆ ⋃ k∈ZT (r1 - s+1),i7 m r1 r2 s 0 m2 m3 r3 (r1 - s) k:=by rintro _ ⟨G,hG,rfl⟩;obtain ⟨k,hk,hGk⟩:=abh hG;exact U6.2 ⟨k,Zz.2 (by omega),G,hGk,rfl⟩
 have GO:(⋃ k∈ZT (r1 - s+1),i7 m r1 r2 s 0 m2 m3 r3 (r1 - s) k).Finite:= oz.subset (Set.iUnion₂_subset λk _=>s8)
 exact (YW gT GO).trans (nW _ _)
end M3FDecomp
end Mult3
section M3FBook
lemma zG {β:Type*} [Fintype β] (T:Set FiniteGrp.{0})
    (hT:(Y6 (Zi FiniteGrp.{0}) '' T).Finite)
    (R:FiniteGrp.{0}→β→Prop)
    (Qr :∀ G∈T,∀ H∈T,∀ d,R G d→R H d→Nonempty (G≃*H)) (M:ℕ)
    (hM:∀ G∈T,M≤{d | R G d}.ncard):
    (Y6 (Zi FiniteGrp.{0}) '' T).ncard*M≤
      {d | ∃ G∈T,R G d}.ncard:=by
  classical
  let P:Quotient (Zi FiniteGrp.{0})→Finset β:=λq=>Zb.filter (λd=> ∃ G∈T,Y6 (Zi FiniteGrp.{0}) G=q∧R G d)
  have Cn:∀ x∈hT.toFinset,∀ y∈hT.toFinset,x≠y→Disjoint (P x) (P y):=by intro x _ y _ A5;rw[PI];intro d hdx hdy;simp only[P,ZJ,Ze,true_and]at hdx hdy;obtain ⟨G,hG,rfl,hGd⟩:=hdx;obtain ⟨H,hH,rfl,hHd⟩:=hdy;apply A5;obtain ⟨e⟩:=Qr G hG H hH d hGd hHd;exact OF ⟨VJ (PY e)⟩
  have gT:∀ q∈hT.toFinset,P q⊆(Zr {d | ∃ G∈T,R G d}).toFinset:=by intro q _ d hd;simp only[P,ZJ,Ze,true_and]at hd;obtain ⟨G,hG, -,hGd⟩:=hd;rw[Sz];exact ⟨G,hG,hGd⟩
  have hTq:∀ q∈hT.toFinset,M≤(P q).card:=by
   intro q hq;rw[Sz]at hq;obtain ⟨G,hG,rfl⟩:=hq;refine (hM G hG).trans ?_
   calc {d | R G d}.ncard≤((P (Y6 (Zi FiniteGrp.{0})
         G):Finset β):Set β).ncard:=by
         refine YW (λd hd=>?_) (Finset.finite_toSet _)
         exact Yt.2 (ZJ.2 ⟨Ze _,G,hG,rfl,hd⟩)
     _=_:=Xy _
  have h:=Mult3.QG hT.toFinset P Cn _ gT M hTq
  rw[Yy _ hT,Yy _ (Zr _)]
  exact h
lemma DG {β:Type*} [Fintype β] (T:Set FiniteGrp.{0})
    (hT:(Y6 (Zi FiniteGrp.{0}) '' T).Finite)
    (R:FiniteGrp.{0}→β→Prop)
    (Qr :∀ G∈T,∀ H∈T,∀ d,R G d→R H d→Nonempty (G≃*H)) (M:ℝ)
    (hM:∀ G∈T,M≤({d | R G d}.ncard:ℝ)):
    ((Y6 (Zi FiniteGrp.{0}) '' T).ncard:ℝ)*M≤
      ({d | ∃ G∈T,R G d}.ncard:ℝ):=by
  rcases lt_or_ge M 0 with hM0 | hM0
  · have h1:((Y6 (Zi FiniteGrp.{0}) '' T).ncard:ℝ)*M≤ 0:=mul_nonpos_of_nonneg_of_nonpos (VB _) hM0.le;exact h1.trans (VB _)
  · have h:=zG T hT R Qr ⌈M⌉₊ (λG hG=>Nat.ceil_le.mpr (hM G hG))
    have h':((Y6 (Zi FiniteGrp.{0}) '' T).ncard:ℝ)*
        (⌈M⌉₊ :ℝ)≤({d | ∃ G∈T,R G d}.ncard:ℝ):=by exact_mod_cast h
    exact (Os (Nat.le_ceil M) (VB _)).trans h'
variable {m r1 r2 s lam m2 m3 r3:ℕ}
lemma aaH {D:bC m} (hD:D∈jc m r1 r2 s lam m2 m3 r3):sD r1 r2 s m2 m3 D:=by have h3:D.1.val=3:=(mD hD).1;have h2:2<D.1.val:=(by omega);obtain ⟨gC,qP, -,hs, -, -,bR,QF⟩:=Db hD h2;exact ⟨h2,h3,hs,gC,qP,bR,QF⟩
noncomputable def nD (m r1 r2 s m2 m3 r3:ℕ):Finset (Σ D:bC m,(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m))):=(jc m r1 r2 s 0 m2 m3 r3).sigma (λD => (Zr (zj ZM (eO m r1 r2 s 0 m2 m3 r3) D)).toFinset)
lemma K8:(nD m r1 r2 s m2 m3 r3).card≤Zy (bC m)*2^lP r1 r2 r3 0 m2 m3:=by
 have:Fact (Xi 2):=⟨ZM⟩;unfold nD;rw[P8]
 have hD:∀ D∈jc m r1 r2 s 0 m2 m3 r3,
     (Zr (zj ZM (eO m r1 r2 s 0 m2 m3 r3) D)).toFinset.card≤
       2^lP r1 r2 r3 0 m2 m3:=by
  intro D hD
  rw[← Yy, ← Km hD]
  exact (DQ ZM _ D).trans (K7 D.1.val (aF D) (cP D) (Ec D))
 refine (YS hD).trans ?_;rw[XB,smul_eq_mul];exact Za _ (Finset.card_le_univ _)
lemma GI (F:mO) {k:ℕ}
    (abY:∀ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,∀ x:bU 2 m,F m k G x→dW ZM m G x∧x.1.2.1.val=s):
    {x : bU 2 m | ∃ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,F m k G x}.ncard≤
      ∑ i∈nD m r1 r2 s m2 m3 r3,
        (Zr (nJ F m r1 r2 s m2 m3 r3 k i.1 i.2)).toFinset.card:=by
  refine Dh (β:=λi=>EK i.1) (nD m r1 r2 s m2 m3 r3) (λi=> (Zr (nJ F m r1 r2 s m2 m3 r3 k i.1 i.2)).toFinset) (λi x c=>x =(⟨i.1,(i.2,c)⟩:bU 2 m)) ?_ ?_
  · intro x hx;obtain ⟨G,hG,hF⟩:=hx;obtain ⟨rV,hs⟩:=abY G hG x hF;have hGc:=lK hG;have cO:(⟨x.1,x.2.1⟩:Σ D:bC m,(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)))∈nD m r1 r2 s m2 m3 r3:=(by unfold nD;rw[SH];exact ⟨vI.2 ⟨hs,G,hGc,x.2,rV⟩,(Zr _).mem_toFinset.2 ⟨G,hGc,x.2.2,rV⟩⟩);exact ⟨⟨x.1,x.2.1⟩,cO,x.2.2,(Zr _).mem_toFinset.2 ⟨G,hG,hF⟩,rfl⟩
  · intro x1 _ x2 _ i c h1 h2;exact h1.trans h2.symm
lemma En (F:mO) {k:ℕ}
    (abY:∀ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,∀ x:bU 2 m,F m k G x→dW ZM m G x∧x.1.2.1.val=s)
    (M:ℝ) (hM0:0≤M)
    (hM:∀ D∈jc m r1 r2 s 0 m2 m3 r3,∀ B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m),((nJ F m r1 r2 s m2 m3 r3 k D B).ncard:ℝ)≤M):
    ({x:bU 2 m | ∃ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,F m k G x}.ncard:ℝ)≤
      (Zy (bC m):ℝ)*2^lP r1 r2 r3 0 m2 m3*M:=by
  have h1:=GI F abY
  have cT:∀ i∈nD m r1 r2 s m2 m3 r3,((Zr (nJ F m r1 r2 s m2 m3 r3 k i.1 i.2)).toFinset.card:ℝ)≤M:=by intro i hi;rw[← Yy];have gJ:i.1∈jc m r1 r2 s 0 m2 m3 r3:=(by unfold nD at hi;exact (SH.1 hi).1);exact hM i.1 gJ i.2
  have h2:(∑ i∈nD m r1 r2 s m2 m3 r3,
      ((Zr (nJ F m r1 r2 s m2 m3 r3 k i.1 i.2)).toFinset.card:ℝ))≤
        ((nD m r1 r2 s m2 m3 r3).card:ℝ)*M:=by
   refine (YS cT).trans (VG ?_)
   rw[XB,nsmul_eq_mul]
  have h3:((nD m r1 r2 s m2 m3 r3).card:ℝ)≤(Zy (bC m):ℝ)*2^lP r1 r2 r3 0 m2 m3:=by exact_mod_cast K8
  have nZ:({x:bU 2 m | ∃ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,
      F m k G x}.ncard:ℝ)≤∑ i∈nD m r1 r2 s m2 m3 r3,
        ((Zr (nJ F m r1 r2 s m2 m3 r3 k i.1 i.2)).toFinset.card:ℝ):=by
    exact_mod_cast h1
  exact nZ.trans (h2.trans (mul_le_mul_of_nonneg_right h3 hM0))
end M3FBook
section M3FAssembly
lemma abl {x a:ℝ} {u v:ℕ} (h:x*(2:ℝ)^u≤(2:ℝ)^a*(2:ℝ)^v):x≤(2:ℝ)^(a+(v:ℝ) - (u:ℝ)):=by
 rw [Ru (by norm_num),UH (by norm_num),Xv,
   Xv,le_div_iff₀ (by positivity)]
 exact h
lemma MS {n a b:ℕ} (h:2^a≤n*2^b):(2:ℝ)^((a:ℝ) - (b:ℝ))≤(n:ℝ):=by
 rw [Ru (by norm_num),Xv,Xv,
   div_le_iff₀ (by positivity)]
 exact_mod_cast h
variable {m r1 r2 s m2 m3 r3:ℕ}
lemma Ip (F:mO) {Cs Cm k b2:ℕ}
    (hS:∀ D:bC m,sD r1 r2 s m2 m3 D→∀ B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m),∃ S:ℕ→ Set (EK D),nJ F m r1 r2 s m2 m3 r3 k D B⊆ ⋃ β∈gX s m2 m3,S β∧∀ β∈gX s m2 m3,(S β).ncard*2^(s*k*r2)≤gO r1 r2 s m2 m3 β *2^(k*(r1 - k)+Cs*m))
    (hM:∀ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,(∀ x:bU 2 m,F m k G x→dW ZM m G x∧x.1.2.1.val=s)∧2^((r1 - s)^2)≤{x:bU 2 m | F m k G x}.ncard*2^((r1 - s)*k+Cm*m))
    (kT:s≤ r1) (acw:r2≤ s.choose 2) (Qo:m3≤ m2) (hk:k≤ r1 - s)
    (BG:∀ β∈gX s m2 m3,lO r1 r2 s m2 m3 β≤lO r1 r2 s m2 m3 b2):
    ((i7 m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard:ℝ)≤
      (Fintype.card (bC m):ℝ)*2^lP r1 r2 r3 0 m2 m3*
        ((((min (m2 - m3) m3:ℕ):ℝ)+1)*(2:ℝ)^(lO r1 r2 s m2 m3 b2+
          ((Cs+Cm:ℕ):ℝ)*m - ((r1 - s:ℕ):ℝ)^2+
            (k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2))):=by
  have hkr :k≤ r1:=by omega
  have oI :∀ D∈jc m r1 r2 s 0 m2 m3 r3,∀ B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→
      Fin (2^m),((nJ F m r1 r2 s m2 m3 r3 k D B).ncard:ℝ)≤
        (((min (m2 - m3) m3:ℕ):ℝ)+1)*(2:ℝ)^(lO r1 r2 s m2 m3 b2+
          ((k*(r1 - k)+Cs*m:ℕ):ℝ) - ((s*k*r2:ℕ):ℝ)):=by
   intro D hD B
   obtain ⟨S,CJ,hSb⟩:=hS D (aaH hD) B
   have h1:(nJ F m r1 r2 s m2 m3 r3 k D B).ncard≤∑ β∈gX s m2 m3,(S β).ncard:=(YW CJ (Zr _)).trans (nW _ _)
   have nZ:((nJ F m r1 r2 s m2 m3 r3 k D B).ncard:ℝ)≤
       ∑ β∈gX s m2 m3,((S β).ncard:ℝ):=by exact_mod_cast h1
   refine nZ.trans (HW (x8 s m2 m3) (λβ=> ((S β).ncard:ℝ))
     (fun β=>lO r1 r2 s m2 m3 β+((k*(r1 - k)+Cs*m:ℕ):ℝ) - ((s*k*r2:ℕ):ℝ)) b2 (λβ hβ=>?_) (λβ hβ=>by
         show lO r1 r2 s m2 m3 β+_ - _≤lO r1 r2 s m2 m3 b2+_ - _
         linarith[BG β hβ]))
   obtain ⟨hβa, -⟩:=Gq.mp hβ
   have eA:=K5 (β:=β) kT acw Qo (le_min_iff.mp hβa).1 (le_min_iff.mp hβa).2
   have h2:((S β).ncard:ℝ)*(2:ℝ)^(s*k*r2)≤(gO r1 r2 s m2 m3 β:ℝ)*(2:ℝ)^(k*(r1 - k)+Cs*m):=by exact_mod_cast hSb β hβ
   rw[eA]at h2
   exact abl h2
  have hX:=En F (λG hG=> (hM G hG).1) _ (by positivity) oI
  have Qr :∀ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,∀ H∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,∀ d,F m k G d→F m k H d→Nonempty (G≃*H):=λG hG H hH d hGd hHd=>z8 ZM ((hM G hG).1 d hGd).1 ((hM H hH).1 d hHd).1
  have hmul:=DG (fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k) Dm (F m k) Qr ((2:ℝ)^((((r1 - s)^2:ℕ):ℝ) - (((r1 - s)*k+Cm*m:ℕ):ℝ))) (λG hG=>MS (hM G hG).2)
  have mC:(0:ℝ)< (2:ℝ)^((((r1 - s)^2:ℕ):ℝ) - (((r1 - s)*k+Cm*m:ℕ):ℝ)):=Real.rpow_pos_of_pos (by norm_num) _
  have hNk:((i7 m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard:ℝ)≤
      (Fintype.card (bC m):ℝ)*2^lP r1 r2 r3 0 m2 m3*
        ((((min (m2 - m3) m3:ℕ):ℝ)+1)*(2:ℝ)^(lO r1 r2 s m2 m3 b2+((k*(r1 - k)+Cs*m:ℕ):ℝ) - ((s*k*r2:ℕ):ℝ)))/
        (2:ℝ)^((((r1 - s)^2:ℕ):ℝ) - (((r1 - s)*k+Cm*m:ℕ):ℝ)):=by
   rw[le_div_iff₀ mC]
   exact hmul.trans hX
  refine hNk.trans (VG ?_)
  have hE:=Mult3.E4 (r1:ℝ) r2 s ((r1:ℝ) - s) k
  have acz:lO r1 r2 s m2 m3 b2+((k*(r1 - k)+Cs*m:ℕ):ℝ) -
      ((s*k*r2:ℕ):ℝ) - ((((r1 - s)^2:ℕ):ℝ) - (((r1 - s)*k+Cm*m:ℕ):ℝ))=
      lO r1 r2 s m2 m3 b2+((Cs+Cm:ℕ):ℝ)*m - ((r1 - s:ℕ):ℝ)^2+
        (k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2):=by
   push_cast[Vv hkr,Vv kT]
   linear_combination hE
  have oG:∀ a b:ℝ,(2:ℝ)^(a - b)=(2:ℝ)^a/(2:ℝ)^b:=λa b=>Ru (by norm_num) a b
  rw[← acz,oG (lO r1 r2 s m2 m3 b2+((k*(r1 - k)+Cs*m:ℕ):ℝ) - ((s*k*r2:ℕ):ℝ))]
  ring
lemma ab9 (F:mO) (hS:Ln F) (hM:LG F):QW:=by
 obtain ⟨Cs,hCs⟩:=hS;obtain ⟨Cm,hCm⟩:=hM;obtain ⟨C0,L8⟩:=ac5;refine ⟨C0+1+(((Cs+Cm:ℕ):ℝ)+1),λm r1 r2 s m2 m3 r3 d6=>?_⟩;obtain ⟨hm,kT,acw,Qo, -,O7,hN⟩:=JY acY d6;obtain ⟨b2,vT,BG⟩:=W3 (gX s m2 m3) (λβ=>lO r1 r2 s m2 m3 β) O7;obtain ⟨adA,aeP⟩:=Gq.mp vT;obtain ⟨k0,C5,aeg⟩:=W3 (ZT (r1 - s+1)) (λk:ℕ=> (k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2)) ⟨0,Zz.2 (by omega)⟩;have aeR:k0≤ r1 - s:=(by rw[Zz]at C5;omega);refine ⟨b2,k0,aeP,(le_min_iff.mp adA).1,(le_min_iff.mp adA).2,aeR,?_⟩;have afS:=uZ d6.some_mem;set n:=min (m2 - m3) m3 with hn;set P:ℝ:=(Zy (bC m):ℝ)*2^lP r1 r2 r3 0 m2 m3*((n:ℝ)+1) with hP;set Ψ:ℕ→ℝ:=(λk=>lO r1 r2 s m2 m3 b2+((Cs+Cm:ℕ):ℝ)*m - ((r1 - s:ℕ):ℝ)^2+(k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2) with hΨ);have hP0:0≤P:=by rw[hP];positivity
 have pG :∀ k∈ZT (r1 - s+1),((i7 m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard:ℝ)≤P*(2:ℝ)^(Ψ k0):=by
  intro k hk;have kV:k≤ r1 - s:=(by rw[Zz]at hk;omega);have h:=Ip F (hCs m r1 r2 s m2 m3 r3 k) (hCm m r1 r2 s m2 m3 r3 k) kT acw Qo kV (b2:=b2) BG;have hk2:(k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2)≤(k0:ℝ)*(2*(r1:ℝ) - s - k0 - (s:ℝ)*r2):=aeg k hk;have qg:(2:ℝ)^(Ψ k)≤(2:ℝ)^(Ψ k0):=by apply VK (by norm_num);simp only[hΨ];linarith[hk2]
  calc ((i7 m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard:ℝ)≤P*(2:ℝ)^(Ψ k):=by
        rw[hP,UB _ ((n:ℝ)+1)]
        exact h
    _≤P*(2:ℝ)^(Ψ k0):= Os qg hP0
 have hsum:((fG m r1 r2 s 0 m2 m3 r3).ncard:ℝ)≤∑ k∈ZT (r1 - s+1),((i7 m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard:ℝ):=(by exact_mod_cast (Mult3.zX (m:=m) (r1:=r1) (r2:=r2) (s:=s) (m2:=m2) (m3:=m3) (r3:=r3)));have aaK:((fG m r1 r2 s 0 m2 m3 r3).ncard:ℝ)≤((r1 - s+1:ℕ):ℝ)*(P*(2:ℝ)^(Ψ k0)):=(by refine hsum.trans ((YS pG).trans (VG ?_));rw[XB,Xp,nsmul_eq_mul]);have hz2:((r1 - s+1:ℕ):ℝ)≤(2:ℝ)^((Yf 2 m:ℝ)+1):=by have h':m<2^(Yf 2 m+1):=UL (by norm_num) m;have h'':r1 - s+1≤2^(Yf 2 m+1):=(by omega);have e:(2:ℝ)^((Yf 2 m:ℝ)+1)=(2:ℝ)^(Yf 2 m+1):=(by rw[← Xv,Nat.cast_add,PO]);rw[e];exact_mod_cast h''
 have adW:((fG m r1 r2 s 0 m2 m3 r3).ncard:ℝ)≤
     (Zy (bC m):ℝ)*2^lP r1 r2 r3 0 m2 m3*
       (((n:ℝ)+1)*(2:ℝ)^(Ψ k0+((Yf 2 m:ℝ)+1))):=by
  refine aaK.trans ?_
  calc ((r1 - s+1:ℕ):ℝ)*(P*(2:ℝ)^(Ψ k0))
      ≤(2:ℝ)^((Yf 2 m:ℝ)+1)*(P*(2:ℝ)^(Ψ k0)):=mul_le_mul_of_nonneg_right hz2 (mul_nonneg hP0 (Real.rpow_nonneg (by norm_num) _))
    _=_:=by rw[UH (by norm_num) (Ψ k0) ((Yf 2 m:ℝ)+1),hP];ring
 have bY:n≤ m:=(by omega);have GO:=aa2 L8 hm bY hN adW;have hm':(1:ℝ)≤ m:=(by exact_mod_cast hm);have A9:(0:ℝ)≤(Yf 2 m:ℝ):=VB _;have hCC:(0:ℝ)≤((Cs+Cm:ℕ):ℝ):=VB _
 have key:((Cs+Cm:ℕ):ℝ)*m+((Yf 2 m:ℝ)+1)≤(((Cs+Cm:ℕ):ℝ)+1)*m*((Yf 2 m:ℝ)+1):=by
  nlinarith[mul_nonneg (mul_nonneg hCC (by linarith:(0:ℝ)≤ m)) A9,
    mul_nonneg (sub_nonneg.mpr hm') (by linarith:(0:ℝ)≤(Yf 2 m:ℝ)+1)]
 simp only[hΨ]at GO;linarith[GO,key]
end M3FAssembly
section M3FRedA
open CategoryTheory
lemma MG (F:mO) (hSv:Ln F) (hMt:LG F):
  ∃ C : ℝ, ∀ m r1 r2 s s1 m2 m3 r3:ℕ,∀ S:Set FiniteGrp.{0},
    S = {G :FiniteGrp.{0} | ZB G=2^m∧
        (⊤:Subgroup G).lowerCentralSeries 2≠⊥∧
        (⊤:Subgroup G).lowerCentralSeries 3=⊥∧
        ZP G=r1∧
        Group.rank ((⊤:Subgroup G).lowerCentralSeries 1⧸((⊤:Subgroup G).lowerCentralSeries 2).subgroupOf ((⊤:Subgroup G).lowerCentralSeries 1))=r2∧
        sInf {k | ∃ H:Subgroup G,(⊤:Subgroup G).lowerCentralSeries 1=
          ⁅H,H⁆⊔(⊤:Subgroup G).lowerCentralSeries 2∧ZP H=k}=s∧
        ((⊤:Subgroup G).lowerCentralSeries 1).index =2^s1∧
        ZB ((⊤:Subgroup G).lowerCentralSeries 1)=2^m2∧
        ZB ((⊤:Subgroup G).lowerCentralSeries 2)=2^m3∧
        ZP ((⊤:Subgroup G).lowerCentralSeries 2)=r3}→
    s1=r1→(s - 1).choose 2≤ r2→ S.Nonempty→
    ∃ b2 k:ℕ,m3≤ s*b2∧b2≤ m2 - m3∧b2≤ m3∧k≤ r1 - s∧
      Real.logb 2 ((Y6 (isIsomorphicSetoid FiniteGrp.{0}) '' S).ncard:ℝ)≤
        C*(m:ℝ)*((Yf 2 m:ℝ)+1)+
        ((r1*m2+(r1 - 1)*(s1 - r1)+(r2*m3+(r2 - 1)*(m2 - m3 - r2))+(r3 - 1)*(m3 - r3):ℕ):ℝ)+
        (((r1.choose 2:ℝ) - r2)*m2+(b2:ℝ)*((s:ℝ)*((r2:ℝ)+m3 - b2+1) - ((r1 - s).choose 2:ℝ))) -
        ((r1 - s:ℕ):ℝ)^2+(k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2):=by
  obtain ⟨C,hC⟩:=ab9 F hSv hMt
  refine ⟨C,λm r1 r2 s s1 m2 m3 r3 S hS hs1 _ d6=>?_⟩
  have adT:S=eO m r1 r2 s 0 m2 m3 r3:=by rw[hS,hs1,eO,SU]
  have acp:(eO m r1 r2 s 0 m2 m3 r3).Nonempty:=by rw[← adT];exact d6
  obtain ⟨b2,k,h1,h2,h3,h4,acv⟩:=hC m r1 r2 s m2 m3 r3 acp
  refine ⟨b2,k,h1,h2,h3,h4,?_⟩
  have e1:fG m r1 r2 s 0 m2 m3 r3=Y6 (isIsomorphicSetoid FiniteGrp.{0}) '' S:=by unfold fG;rw[adT]
  rw[e1]at acv
  rw[hs1,Nat.sub_self]
  unfold lP lO at acv
  exact acv
end M3FRedA
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
open Module
universe u
section M3tPivot
variable {F:Type*} [Field F] {n:ℕ}
def oX (s:ℕ):(Fin n→F)→ₗ[F] (Fin n→F) where
  toFun w:=λt=>if s≤t.val then w t else 0
  map_add':=by intro a b;funext t;simp only[V0];split_ifs<;>simp
  map_smul':=by intro c a;funext t;simp only[T9,smul_eq_mul,OC];split_ifs<;>simp
lemma mJ (s:ℕ) (w:Fin n→F) (t:Fin n):
    oX (F:=F) s w t=if s≤t.val then w t else 0:=rfl
lemma Fo (s:ℕ) (K:Submodule F (Fin n→F))
    (hK:∀ w∈K,(∀ t:Fin n,s≤t.val→w t=0)→w=0):
    ∃ P:Finset (Fin n),P.card= finrank F K∧(∀ t∈P,s≤t.val)∧
      ∀ t∈P,∃ w∈K,∀ t'∈P,w t'=if t'=t then 1 else 0:=by
  classical
  set f:= oX (F:=F) (n:=n) s with hf
  have eW:Zw (f.comp K.subtype):=by intro a b hab;apply Zn;have h:=hK ((a:Fin n→F) - b) (K.sub_mem a.2 b.2) (λt ht=>by have h1:= congrFun hab t;have e1:(f.comp K.subtype) a t=(a:Fin n→F) t:=(by show oX s (a:Fin n→F) t=_;rw[mJ,if_pos ht]);have e2:(f.comp K.subtype) b t=(b:Fin n→F) t:=(by show oX s (b:Fin n→F) t=_;rw[mJ,if_pos ht]);rw[e1,e2]at h1;rw[Sa,h1,sub_self]);exact sub_eq_zero.mp h
  have Cw:finrank F (Pz (f.comp K.subtype))= finrank F K:=LinearMap.finrank_range_of_inj eW
  obtain ⟨S,hS, -,kF⟩:=Alt2.Da (Pz (f.comp K.subtype))
  have abk:∀ t∈S,s≤t.val:=by intro t ht;by_contra f8;obtain ⟨v,hv,hvt⟩:=kF (λi=>if i=⟨t,ht⟩ then 1 else 0);obtain ⟨w,rfl⟩:=Rw.mp hv;have h1:=hvt ⟨t,ht⟩;rw[if_pos rfl]at h1;have h2:(f.comp K.subtype) w t=0:=(by show oX s (w:Fin n→F) t=0;rw[mJ,if_neg f8]);exact zero_ne_one (h2.symm.trans h1)
  refine ⟨S,hS.trans Cw,abk,λt ht=>?_⟩
  obtain ⟨v,hv,hvt⟩:=kF (λi=>if i=⟨t,ht⟩ then 1 else 0)
  obtain ⟨w,rfl⟩:=Rw.mp hv
  refine ⟨w,w.2,λt' je=>?_⟩
  have h1:=hvt ⟨t',je⟩
  have h2:(f.comp K.subtype) w t'=(w:Fin n→F) t':=by show oX s (w:Fin n→F) t'=_;rw[mJ,if_pos (abk t' je)]
  rw[← h2]
  refine h1.trans ?_
  by_cases LZ:t'=t
  · rw[if_pos (Zn LZ),if_pos LZ]
  · rw[if_pos (Zn LZ),if_pos LZ]
lemma BH {V:Type*} [AddCommGroup V] [Module F V] [Finite V]:Finite (Submodule F V):=YM (λq:Submodule F V=>λx:V=>x∈q) (λ_ _ hpq=>SetLike.ext λx =>Iff.of_eq (congrFun hpq x))
end M3tPivot
section M3tKC
def Cu (p:ℕ) {r1 r2:ℕ} (s:ℕ) (K:Submodule (ZMod p) (Fin r1→ZMod p)) (M:Fin r2→Matrix (Fin r1) (Fin r1) (ZMod p)):Prop:=∀ w∈K,∀ j:Fin r1,(j:ℕ)<s→∀ v,∑ t,M v j t *w t=0
def jp (r1 s:ℕ):Finset (Fin r1×Fin r1):=Zb.filter (λq=>q.1<q.2∧(q.1:ℕ)<s)
lemma mo {r1 s:ℕ} {q:Fin r1×Fin r1}:q∈jp r1 s↔q.1<q.2∧(q.1:ℕ)<s:=by unfold jp;rw[ZJ];exact ⟨λh=>h.2,λh=> ⟨Ze _,h⟩⟩
lemma Q4 (r1 s:ℕ):(jp r1 s).card+(r1 - s).choose 2=r1.choose 2:=by
 classical
 set T:=(Zb:Finset (Fin r1×Fin r1)).filter (λq=>q.1<q.2) with q9;have Kp:T.card=r1.choose 2:=(by have h0:=kv r1 0;rw[Um]at h0;rw[← h0,q9];congr 1;ext q;simp);have hPc:jp r1 s=T.filter (λq=> (q.1:ℕ)<s):=(by ext q;rw[mo,q9,ZJ,ZJ];simp);have FN:(T.filter (λq=> ¬ (q.1:ℕ)<s)).card=(r1 - s).choose 2:=(by rw[← kv r1 s,q9];congr 1;ext q;simp);rw[hPc, ← FN,U5,Kp]
lemma m8 (p:ℕ) {r n:ℕ} (x:Fin r→Fin r→Fin n→ℕ) (v:Fin n)
    (j k:Fin r):gY p x v j k=
      if j<k then ((x j k v:ℕ):ZMod p) else if k<j then -((x k j v:ℕ):ZMod p) else 0:=
  rfl
variable {p:ℕ} [hpf:Fact p.Prime]
lemma aaF {r1 r2 s:ℕ} {K:Submodule (ZMod p) (Fin r1→ZMod p)} {P:Finset (Fin r1)} (hP:∀ t∈P,s≤t.val) {x x':Fin r1→Fin r1→Fin r2→ℕ} (hx:Cu p s K (gY p x)) (pW:Cu p s K (gY p x')) (Jp:∀ j t',(j,t')∈jp r1 s→t'∉P→x j t'=x' j t') {t:Fin r1} (ht:t∈P) {w:Fin r1→ZMod p} (hwK:w∈K) (hw:∀ t'∈P,w t'=if t'=t then 1 else 0) {j:Fin r1} (hj:(j:ℕ)<s) (v:Fin r2):((x j t v:ℕ):ZMod p)=((x' j t v:ℕ):ZMod p):=by have e1:=hx w hwK j hj v;have e2:=pW w hwK j hj v;have hst:=hP t ht;have hjt:j<t:=XS.mpr (by omega);have key:∑ t',(gY p x v j t' - gY p x' v j t')*w t'=(gY p x v j t - gY p x' v j t)*w t:=(by refine U4 t (λt' _ je=>?_) (λh=>absurd (Ze t) h);by_cases htP:t'∈P;(· rw[hw t' htP,if_neg je,mul_zero]);· rw[hw t' htP,if_neg je,mul_zero];rw[hc,sub_self,zero_mul]);have hsum:∑ t',(gY p x v j t' - gY p x' v j t')*w t'=0:=(by simp only[sub_mul,Rr];rw[e1,e2,sub_self]);rw[key,hw t ht,if_pos rfl,Uj,sub_eq_zero,m8,m8,if_pos hjt,if_pos hjt]at hsum;exact hsum
lemma KG {y a:ℕ} (ha:1≤a) (hy:y<p^a):y/p<p^(a - 1):=by rw[VT hpf.out.pos, ← Xq,V6 ha];exact hy
lemma M5 {r1 r2 s:ℕ} (hs:s≤ r1) (a:Fin r2→ℕ) (ha:∀ v,1≤a v)
    (K:Submodule (ZMod p) (Fin r1→ZMod p))
    (hK:∀ w∈K,(∀ t:Fin r1,s≤t.val→w t=0)→w=0)
    (Dp:Finset (Fin r1×Fin r1)) (Gi:∀ q∈Dp,q.1<q.2∧(q.2:ℕ)<s)
    (wD:Fin r1×Fin r1→Fin r2→ℕ)
    (Λ:Set (Fin r1→Fin r1→Fin r2→ℕ))
    (hΛ:∀ x∈Λ,Cu p s K (gY p x)∧(∀ j k v,x j k v<p^a v)∧∀ q∈Dp,x q.1 q.2=wD q):
    ((fun x:Fin r1→Fin r1→Fin r2→ℕ=>λq:↥(jp r1 s)=>x q.1.1 q.1.2) '' Λ).ncard*
        p^(s*finrank (ZMod p) K*r2)≤
      p^((∑ v,a v)*((jp r1 s).card - Dp.card)):=by
  classical
  obtain ⟨P,hPc,FN,hPw⟩:=Fo (F:=ZMod p) s K hK
  choose! wv aew hwv using hPw
  set Pc:=jp r1 s with DA
  set Sc:Finset (Fin r1):=Zb.filter (λj:Fin r1=> (j:ℕ)<s) with adq
  set Pv:Finset (Fin r1×Fin r1):=Sc×ˢ P with adU
  set A:=(Pc \ Pv) \ Dp with acW
  have ac2:Pv⊆Pc:=by intro q hq;obtain ⟨h1,h2⟩:=XN.mp hq;have hj:((q.1:Fin r1):ℕ)<s:=(ZJ.mp h1).2;have ht:=FN q.2 h2;exact mo.mpr ⟨XS.mpr (by omega),hj⟩
  have ad7:Dp⊆Pc \ Pv:=by intro q hq;obtain ⟨h1,h2⟩:=Gi q hq;refine X9.mpr ⟨mo.mpr ⟨h1,by have:=XS.mp h1; omega⟩,?_⟩;intro hv;have:=FN q.2 (XN.mp hv).2;omega
  have adI:Sc.card=s:=by have e:Sc=(Zb:Finset (Fin s)).map (Fin.castLEEmb hs):=(by ext j;rw[adq,ZJ,Finset.mem_map];constructor;(· rintro ⟨-,hj⟩;exact ⟨⟨j,hj⟩,Ze _,YQ rfl⟩);· rintro ⟨-,hj⟩;exact ⟨Ze _,i.isLt⟩);rw[e,Finset.card_map,Y9,Z4]
  have ac4:Pv.card=s*finrank (ZMod p) K:=by rw[adU,Finset.card_product,adI,hPc]
  have afH:A.card+Dp.card+Pv.card=Pc.card:=by have h1:=Xg ad7;have h2:=Xg ac2;rw[acW];omega
  have aeN:∀ q∈A,q∈Pc:=λq hq=> (X9.mp (X9.mp hq).1).1
  let ψ:=λx:Fin r1→Fin r1→Fin r2→ℕ=>λq:↥Pc=>x q.1.1 q.1.2
  let Φ:(↥Pc→Fin r2→ℕ)→(↥A→(v:Fin r2)→Fin (p^a v))×(↥Pv→(v:Fin r2)→Fin (p^(a v - 1))):=λy=> (λq v=> ⟨y ⟨q.1,aeN q.1 q.2⟩ v % p^a v,VY _ (Y7 hpf.out.pos _)⟩,λq v=> ⟨(y ⟨q.1,ac2 q.2⟩ v/p) % p^(a v - 1),VY _ (Y7 hpf.out.pos _)⟩)
  have eW:WT Φ (ψ '' Λ):=by rintro _ ⟨x,hx,rfl⟩ _ ⟨x',pW,rfl⟩ hΦ;obtain ⟨hkx,hbx,hdx⟩:=hΛ x hx;obtain ⟨aeH,adD,afe⟩:=hΛ x' pW;have aez:∀ q (hq:q∈A),x q.1 q.2=x' q.1 q.2:=(by intro q hq;funext v;have h:= congrArg (λF=> ((F.1 ⟨q,hq⟩ v:Fin _):ℕ)) hΦ;simp only[Φ,ψ]at h;rwa[WD (hbx _ _ _),WD (adD _ _ _)]at h);have Jp:∀ j t',(j,t')∈Pc→t'∉P→x j t'=x' j t':=(by intro j t' hq je;by_cases hD:(j,t')∈Dp;(· exact (hdx _ hD).trans (afe _ hD).symm);· refine aez (j,t') ?_;rw[acW,X9,X9];exact ⟨⟨hq,λhv=>je (XN.mp hv).2⟩,hD⟩);funext q v;show x q.1.1 q.1.2 v=x' q.1.1 q.1.2 v;have adY:=mo.mp q.2;by_cases hqv:q.1∈Pv;(· have ht:q.1.2∈P:=(XN.mp hqv).2;have adt:=aaF FN hkx aeH Jp ht (aew _ ht) (hwv _ ht) adY.2 v;rw[ZMod.natCast_eq_natCast_iff']at adt;have aco:= congrArg (λF=> ((F.2 ⟨q.1,hqv⟩ v:Fin _):ℕ)) hΦ;simp only[Φ,ψ]at aco;rw[WD (KG (ha v) (hbx _ _ _)),WD (KG (ha v) (adD _ _ _))]at aco;rw[← W7 (x q.1.1 q.1.2 v) p, ← W7 (x' q.1.1 q.1.2 v) p,aco,adt]);· refine congrFun (Jp q.1.1 q.1.2 q.2 (λht=>hqv ?_)) v;exact XN.mpr ⟨ZJ.mpr ⟨Ze _,adY.2⟩,ht⟩
  have cT:=YL Φ (λ_ _=>PZ _) eW (Zr (W5:Set ((↥A→(v:Fin r2)→Fin (p^a v))×(↥Pv→(v:Fin r2)→Fin (p^(a v - 1))))))
  rw[Set.ncard_univ,W2,Xz,Xz,nO,nO,YD (α:=↥A),Wd,YD (α:=↥Pv),Wd]at cT
  have acV:∑ v,(a v - 1)+r2=∑ v,a v:=by
   have e1:∑ v,a v=∑ v,((a v - 1)+1):=
     Z6 rfl λv _=>by have:=ha v; omega
   rw[e1,WG];simp
  have qP:r2≤∑ v,a v:=by omega
  calc (ψ '' Λ).ncard*p^(s*finrank (ZMod p) K*r2)
      ≤((p^∑ v,a v)^A.card*(p^∑ v,(a v - 1))^Pv.card)*p^(s*finrank (ZMod p) K*r2):=Za _ cT
    _=p^((∑ v,a v)*(Pc.card - Dp.card)):=by rw[← WP, ← WP, ← XI, ← XI];congr 1;have e2:Pc.card - Dp.card=A.card+s*finrank (ZMod p) K:=(by omega);have e3:∑ v,(a v - 1)=∑ v,a v - r2:=(by omega);rw[e2,ac4,e3];obtain ⟨c,hc⟩:∃ c,∑ v,a v=r2+ c:=⟨∑ v,a v - r2,by omega⟩;rw[hc,Yj];ring
end M3tKC
section M3tSaving
variable {p:ℕ}
def e7 {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (D:bC m) (h2:2<D.1.val) (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)) (K:Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p)):Set (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):={C | C∈jt hp T D B∧Cu p D.2.1.val K (gY p (jX D h2 C).1)}
lemma aay (s2 r2 Pc X β:ℕ) (h1:r2≤Pc) (h2:β≤ s2):s2*(Pc - r2)+((Pc+X - Pc)*s2 - X*β)=(Pc+X - r2)*s2 - X*β:=by obtain ⟨e,rfl⟩:=PL h1;obtain ⟨c,rfl⟩:=PL h2;have e1:r2+e+X - (r2+e)=X:=(by omega);have e2:r2+e - r2=e:=(by omega);have e3:r2+e+X - r2=e+X:=(by omega);have e4:X*(β+ c) - X*β=X*c:=(by rw[show X*(β+ c)=X*c+X*β by ring,XO]);have e5:(e+X)*(β+ c) - X*β=e *(β+ c)+X*c:=(by rw[show (e+X)*(β+ c)=e *(β+ c)+X*c+X*β by ring,XO]);rw[e1,e2,e3,e4,e5];ring
lemma wX {m :ℕ} [Fact p.Prime] (hp:p.Prime) (T:Set FiniteGrp.{0})
    (D:bC m) (h2:2<D.1.val) (h3:D.1.val=3)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))
    (K:Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p))
    (hK:∀ w∈K,(∀ t:Fin (aF D (aP h2)),D.2.1.val≤t.val→w t=0)→w=0):
    (e7 hp T D h2 B K).ncard*
        p^(D.2.1.val*finrank (ZMod p) K*aF D (a7 h2))≤
      (∑ β ∈(ZT (min (∑ v,cP D ⟨a7 h2,v⟩)
          (∑ v,cP D ⟨cE h2,v⟩)+1)).filter
          (λβ=> (∑ v,cP D ⟨cE h2,v⟩)≤D.2.1.val*β),
        p^(D.2.1.val*(β *(aF D (a7 h2)+(∑ v,cP D ⟨cE h2,v⟩)+1 - β)))*p^(((aF D (aP h2)).choose 2 - aF D (a7 h2))*(∑ v,cP D ⟨a7 h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β))*
        p ^(((aF D (aP h2)).choose 2 - aF D (a7 h2))*
          ∑ v,cP D ⟨cE h2,v⟩):=by
  classical
  rcases (e7 hp T D h2 B K).eq_empty_or_nonempty with hE | ⟨C0,L8⟩
  · rw[hE,Y8,Pa];exact Z5 _
  obtain ⟨G0, -,u0,d0,X0,r0,nF,ab4,lL,aaw,e0⟩:=L8.1
  obtain ⟨c1,c2,c3, -, -, -,c7,c8⟩:=nF.k6 hp ab4 lL aaw e0
  have hn0:d0.n=aD r0 D.1.val:=by rw[← c1]; exact nF.iE.symm
  have GS:r0 0=aW D 0:= c3 0 (by rw[c1]; omega)
  have acE:r0 1=aW D 1:= c3 1 (by rw[c1]; omega)
  have abW:=(nF.KR hn0 (by omega) nF.wO).1
  have kT:D.2.1.val≤aF D (aP h2):=by show D.2.1.val≤aW D 0;rw[← c2, ← GS];exact abW
  have wI:∀ C∈jt hp T D B,D9 p hp.pos D h2 B (cQ d0 r0) C:=by rintro C ⟨G, -,u,d,X,r,hS,bY,bR,hsum,e⟩;obtain ⟨g1,g2,g3, -, -, -,g7, -⟩:=hS.k6 hp bY bR hsum e;refine hS.aaq hp bY bR hsum e h2 h3 _ (z6 hS nF bR (g2.trans c2.symm) ?_ ?_);(· rw[g3 1 (by rw[g1]; omega),acE]);· intro k hk;rw[g7 k hk,c7 k (by rw[c2, ← g2]; exact hk)]
  have ko:∀ j:Fin (aF D (a7 h2)),j.val< r0 1:=λj=>by have:j.val<aW D 1:=j.isLt;omega
  have Gi:∀ q∈gW D h2 (dY D) (cQ d0 r0),q.1<q.2∧(q.2:ℕ)<D.2.1.val:=by intro q hq;obtain ⟨j,u9,Bz⟩:=(ZJ.mp hq).2;rw[← c8 _ (ko j)]at u9;refine ⟨?_,?_⟩;(· show q.1.val<q.2.val;rw[u9,Bz];exact nF.qZ lL (ko j));· rw[Bz, ← c2];exact (nF.jO lL j.val (ko j)).2
  have vh:∀ j:Fin (aF D (a7 h2)),dY D j.val<aF D (aP h2):=by intro j;show dY D j.val<aW D 0;rw[← c8 _ (ko j), ← GS];have:=nF.E0 lL j.val (ko j);omega
  have vT:∀ j:Fin (aF D (a7 h2)),cQ d0 r0 j.val<aF D (aP h2):=by intro j;show cQ d0 r0 j.val<aW D 0;rw[← GS];have:=nF.jO lL j.val (ko j);omega
  obtain ⟨F,hF⟩:∃ F:Fin (aF D (a7 h2))→Fin (aF D (aP h2))×Fin (aF D (aP h2)),∀ j,(F j).1.val=dY D j.val∧(F j).2.val= cQ d0 r0 j.val:=⟨λj=> (⟨_,vh j⟩,⟨_,vT j⟩),λj=> ⟨rfl,rfl⟩⟩
  have aaA:Zw F:=by intro j j' F7;have e1:dY D j.val=dY D j'.val:=(by rw[← (hF j).1, ← (hF j').1,F7]);have e2:cQ d0 r0 j.val= cQ d0 r0 j'.val:=(by rw[← (hF j).2, ← (hF j').2,F7]);rw[← c8 _ (ko j), ← c8 _ (ko j')]at e1;exact YQ (nF.zD lL (ko j) (ko j') e1 e2)
  have r4:gW D h2 (dY D) (cQ d0 r0)=Zb.image F:=by ext q;simp only[gW,ZJ,Ze,true_and,X8];constructor;(· rintro ⟨j,h1,jN⟩;exact ⟨j,Vw (YQ ((hF j).1.trans h1.symm)) (YQ ((hF j).2.trans jN.symm))⟩);· rintro ⟨j,h1,jN⟩;exact ⟨j,(hF j).1,(hF j).2⟩
  have z7:(gW D h2 (dY D) (cQ d0 r0)).card=aF D (a7 h2):=by rw[r4,XM _ aaA,Y9,Z4]
  set Λ:=y9 p D h2 (i6 D B (aP h2)) (i6 D B (a7 h2)) (i6 D B (cE h2)) (gW D h2 (dY D) (cQ d0 r0)) (DO D h2 (dY D) (cQ d0 r0)) with hΛdef
  set ΛK:Set (kL D h2):={x | x∈Λ∧Cu p D.2.1.val K (gY p x.1)} with hΛKdef
  set M:=∑ β∈(ZT (min (∑ v,cP D ⟨a7 h2,v⟩) (∑ v,cP D ⟨cE h2,v⟩)+1)).filter (λβ=> (∑ v,cP D ⟨cE h2,v⟩)≤D.2.1.val*β),p^(D.2.1.val*(β *(aF D (a7 h2)+(∑ v,cP D ⟨cE h2,v⟩)+1 - β)))*p^(((aF D (aP h2)).choose 2 - (jp (aF D (aP h2)) D.2.1.val).card)*(∑ v,cP D ⟨a7 h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β) with hM
  have oI:∀ y,(ΛK∩(λx:kL D h2=>λq:↥(jp (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2) ⁻¹' {y}).ncard≤M:=by intro y;refine xh (p:=p) (c:=D.1.val) (r :=aF D) (a:= cP D) hp h2 (i6 D B (aP h2)) (i6 D B (a7 h2)) (i6 D B (cE h2)) (s:=D.2.1.val) kT (jp (aF D (aP h2)) D.2.1.val) (λq hq=>mo.mp hq) (λq v=>if h:q∈jp (aF D (aP h2)) D.2.1.val then y ⟨q,h⟩ v else 0) _ (λx hx =>?_);have hy:(λq:↥(jp (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2)=y:=hx.2;obtain ⟨G,iG,iF,g,S,Gw,afl,ae0,hl,dC, -,Dw⟩:=hx.1.1.1;refine ⟨G,iG,iF,g,S,Gw,afl,ae0,hl,dC,λq hq=>?_,Dw⟩;funext v;show S.jg h2 q.1 q.2 v=(if h:q∈jp (aF D (aP h2)) D.2.1.val then y ⟨q,h⟩ v else 0);rw[dif_pos hq, ← hy];show S.jg h2 q.1 q.2 v=x.1 q.1 q.2 v;rw[Dw]
  have aaE:=j4 ΛK (λx:kL D h2=>λq:↥(jp (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2) M oI
  have ac1:=M5 (p:=p) kT (λv=>cP D ⟨a7 h2,v⟩) (λv=>Ec D _) K hK (gW D h2 (dY D) (cQ d0 r0)) Gi (DO D h2 (dY D) (cQ d0 r0)) (Ve '' ΛK) (by rintro _ ⟨x,hx,rfl⟩;obtain ⟨⟨⟨G,iG,iF,g,S, -, -, -, -, -,hDw,Dw⟩,hbd, -⟩,hkc⟩:=hx;refine ⟨hkc,hbd,λq hq=>?_⟩;rw[← hDw q hq,Dw])
  have hψ:(λx:kL D h2=>
      λq:↥(jp (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2) '' ΛK=
      (fun x:Fin (aF D (aP h2))→Fin (aF D (aP h2))→Fin (aF D (a7 h2))→ℕ=>
        λq:↥(jp (aF D (aP h2)) D.2.1.val)=>x q.1.1 q.1.2) '' (Ve '' ΛK):=by
    rw[Set.image_image]
  rw[← hψ,z7]at ac1
  have adH:=Q4 (aF D (aP h2)) D.2.1.val
  have aav:gW D h2 (dY D) (cQ d0 r0)⊆jp (aF D (aP h2)) D.2.1.val:=λq hq=>mo.mpr ⟨(Gi q hq).1,by have:=XS.mp (Gi q hq).1;have:=(Gi q hq).2;omega⟩
  have aed:aF D (a7 h2)≤(jp (aF D (aP h2)) D.2.1.val).card:=by rw[← z7];exact Vf aav
  have hΛK :ΛK.ncard*p^(D.2.1.val*finrank (ZMod p) K*aF D (a7 h2))≤
      ∑ β ∈(ZT (min (∑ v,cP D ⟨a7 h2,v⟩)
          (∑ v,cP D ⟨cE h2,v⟩)+1)).filter
          (λβ=> (∑ v,cP D ⟨cE h2,v⟩)≤D.2.1.val*β),
        p ^(D.2.1.val*(β *(aF D (a7 h2)+(∑ v,cP D ⟨cE h2,v⟩)+1 - β)))*
          p ^ (((aF D (aP h2)).choose 2 - aF D (a7 h2))*
              (∑ v,cP D ⟨a7 h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β):=by
    calc ΛK.ncard*p^(D.2.1.val*finrank (ZMod p) K*aF D (a7 h2))
        ≤(((λx:kL D h2=>λq:↥(jp (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2) '' ΛK).ncard*M)*p^(D.2.1.val*finrank (ZMod p) K*aF D (a7 h2)):=Za _ aaE
      _=(((λx:kL D h2=>λq:↥(jp (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2) '' ΛK).ncard*p^(D.2.1.val*finrank (ZMod p) K*aF D (a7 h2)))*M:=by ring
      _≤p^((∑ v,cP D ⟨a7 h2,v⟩)*((jp (aF D (aP h2)) D.2.1.val).card - aF D (a7 h2)))*M:=Za _ ac1
      _=_:=by rw[hM,OX];refine Z6 rfl (λβ hβ=>?_);obtain ⟨hβ1, -⟩:=ZJ.mp hβ;have hβs2:β≤∑ v,cP D ⟨a7 h2,v⟩:=(by have:=Zz.mp hβ1;have:=min_le_left (∑ v,cP D ⟨a7 h2,v⟩) (∑ v,cP D ⟨cE h2,v⟩);omega);rw[mul_left_comm, ← XI];congr 2;have hC:(aF D (aP h2)).choose 2=(jp (aF D (aP h2)) D.2.1.val).card+(aF D (aP h2) - D.2.1.val).choose 2:=adH.symm;rw[hC];exact aay _ _ _ _ _ aed hβs2
  have Jg:=sP (Γ:=EO p D h2) (nO (p:=p) (λv:Fin (aF D (cE h2))=>cP D ⟨cE h2,v⟩)) (gW D h2 (dY D) (cQ d0 r0)) (λq hq=> (Gi q hq).1) (λ_ _=> ⟨0,Y7 hp.pos _⟩)
  rw[z7]at Jg
  have hΛfin:ΛK.Finite:=by
   refine (Oq (λy:(Fin (aF D (aP h2))→Fin (aF D (aP h2))→
       (v:Fin (aF D (a7 h2)))→Fin (p^cP D ⟨a7 h2,v⟩))×
       (Fin (aF D (a7 h2))→Fin (aF D (aP h2))→
         (v:Fin (aF D (cE h2)))→Fin (p^cP D ⟨cE h2,v⟩))=>
       ((λj k v=> (y.1 j k v).val,λj k v=> (y.2 j k v).val):kL D h2))).subset ?_
   rintro x ⟨⟨-,Mj,hx2⟩, -⟩;exact ⟨(λj k v=> ⟨x.1 j k v,Mj j k v⟩,λj k v=> ⟨x.2 j k v,hx2 j k v⟩),rfl⟩
  have eW:WT (λC=> (jX D h2 C,q5 hp.pos D h2 C)) (e7 hp T D h2 B K):=by intro C hC C' hC' he;exact I9 hp.pos h2 (wI C hC.1) (wI C' hC'.1) (congrArg Ve he) (congrArg Pq he)
  have o4:∀ C∈e7 hp T D h2 B K,
      (λC=> (jX D h2 C,q5 hp.pos D h2 C)) C∈
      (nQ D h2 (cQ d0 r0) '' ΛK)×ˢ
        l4 p hp.pos D h2 (gW D h2 (dY D) (cQ d0 r0)):=by
    intro C hC
    obtain ⟨x,hx,Dw⟩:=(wI C hC.1).adL
    have hkc:Cu p D.2.1.val K (gY p x.1):=by have h:=hC.2;rw[Dw,MH]at h;exact h
    show (jX D h2 C,q5 hp.pos D h2 C)∈_
    exact O1 ⟨x,⟨hx,hkc⟩,Dw.symm⟩ (wI C hC.1).LH
  have hCB:(e7 hp T D h2 B K).ncard≤ΛK.ncard*
      (l4 p hp.pos D h2 (gW D h2 (dY D) (cQ d0 r0))).ncard:=
    calc (e7 hp T D h2 B K).ncard
        ≤((nQ D h2 (cQ d0 r0) '' ΛK)×ˢ l4 p hp.pos D h2 (gW D h2 (dY D) (cQ d0 r0))).ncard:=YL _ o4 eW ((hΛfin.image (nQ D h2 (cQ d0 r0))).prod (Zr _))
      _=(nQ D h2 (cQ d0 r0) '' ΛK).ncard*(l4 p hp.pos D h2 (gW D h2 (dY D) (cQ d0 r0))).ncard:=Set.ncard_prod
      _≤ΛK.ncard*(l4 p hp.pos D h2 (gW D h2 (dY D) (cQ d0 r0))).ncard:=Za _ (OT hΛfin)
  calc (e7 hp T D h2 B K).ncard*
        p^(D.2.1.val*finrank (ZMod p) K*aF D (a7 h2))
      ≤(ΛK.ncard*(l4 p hp.pos D h2 (gW D h2 (dY D) (cQ d0 r0))).ncard)*p^(D.2.1.val*finrank (ZMod p) K*aF D (a7 h2)):=Za _ hCB
    _=(ΛK.ncard*p^(D.2.1.val*finrank (ZMod p) K*aF D (a7 h2)))*
          (l4 p hp.pos D h2 (gW D h2 (dY D) (cQ d0 r0))).ncard:=by ring
    _≤_:=Zt hΛK Jg
end M3tSaving
section M3tBasis
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G}
lemma aY.aaz [hp:Fact p.Prime] [Finite G] (S:aY p a g)
    (h1:1<c) (gC:p^r ⟨1,h1⟩*ZB (pN p G)=ZB (lcs G 1)):
    ∃ bW : Basis (Fin (r ⟨1,h1⟩)) (ZMod p) (Additive (WQ p G)),
      (∀ v,bW v=ZC (jF p G ⟨g ⟨⟨1,h1⟩,v⟩,S.mem ⟨⟨1,h1⟩,v⟩⟩))∧
      ∀ (x :G) (hx:x∈lcs G 1) (v:Fin (r ⟨1,h1⟩)),
        bW.repr (ZC (jF p G ⟨x,hx⟩)) v=
          ((S.nf.coord x ⟨⟨1,h1⟩,v⟩:ℕ):ZMod p):=by
 have:Finite (WQ p G):=Zl _ l7
 have:Finite (Additive (WQ p G)):=inferInstance
 have:Yv (ZMod p) (Additive (WQ p G)):=inferInstance
 let w:Fin (r ⟨1,h1⟩)→ Additive (WQ p G):=λv=>ZC (jF p G ⟨g ⟨⟨1,h1⟩,v⟩,S.mem ⟨⟨1,h1⟩,v⟩⟩)
 have key:∀ (x:G) (hx:x∈lcs G 1),ZC (jF p G ⟨x,hx⟩)=∑ v,((S.nf.coord x ⟨⟨1,h1⟩,v⟩:ℕ):ZMod p)•w v:=by
  intro x hx;have hb:=S.p8 ⟨1,h1⟩ (jF p G) (λy hy=>qu (dQ p hy)) (λv=> (S.nf.coord x ⟨⟨1,h1⟩,v⟩).val) (m4 g S.mem (λh=> (S.nf.coord x h).val) ⟨1,h1⟩) hx (S.oD ⟨1,h1⟩ hx)
  calc Additive.ofMul (jF p G ⟨x,hx⟩)=ZC (∏ v:Fin (r ⟨1,h1⟩),
        jF p G ⟨g ⟨⟨1,h1⟩,v⟩,S.mem ⟨⟨1,h1⟩,v⟩⟩^(S.nf.coord x ⟨⟨1,h1⟩,v⟩).val):=
        congrArg ZC hb
    _=∑ v,((S.nf.coord x ⟨⟨1,h1⟩,v⟩:ℕ):ZMod p)•w v:=by rw[ofMul_prod];exact Z6 rfl λv _=> (ofMul_pow _ _).trans (Uk (ZMod p) _ _).symm
 have oW:⊤≤ZS (ZMod p) (ZF w):=by intro y _;obtain ⟨⟨x,hxm⟩,hx⟩:=l7 (p:=p) (G:=G) (ZK y);have e:y=ZC (jF p G ⟨x,hxm⟩):=(by rw[hx];rfl);rw[e,key x hxm];exact sum_mem λv _=>Vg _ _ (Z3 ⟨v,rfl⟩)
 have cZ:Zy (Fin (r ⟨1,h1⟩))=WU (ZMod p) (Additive (WQ p G)):=by rw[Z4];have h:=yW (p:=p) (G:=G);rw[← gC,mul_comm (p^r ⟨1,h1⟩)]at h;have mC:0<ZB (pN p G):=XJ;exact Zj hp.out.two_le (Xr mC h)
 have hbw:∀ v,basisOfTopLeSpanOfCardEqFinrank w oW cZ v=w v:=λv=>by rw[Rj]
 refine ⟨basisOfTopLeSpanOfCardEqFinrank w oW cZ,hbw,λx hx v=>?_⟩
 have hs:(∑ v,((S.nf.coord x ⟨⟨1,h1⟩,v⟩:ℕ):ZMod p)•w v)=
     ∑ v,((S.nf.coord x ⟨⟨1,h1⟩,v⟩:ℕ):ZMod p)•basisOfTopLeSpanOfCardEqFinrank w oW cZ v:=
   Z6 rfl λv _=>by rw[hbw v]
 rw[key x hx,hs,Basis.repr_sum_self]
end M3tBasis
section M3tReindex
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
lemma aE.Z_ [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ}
    (hn:d.n=aD r c) (h2:2<c) (r':Fin c→ℕ) (hr :∀ i:Fin c,r i.val=r' i)
    (a':aR c r'→ℕ) (ha:∀ k:aR c r',a' k=l6 d (aD r k.1.val+k.2.val)):
    ∃ (g':aR c r'→G) (S:aY p a' g'),
      (∀ (i:Fin c) (j v:Fin (r' i)),(S.dH ⟨i,j⟩ ⟨i,v⟩).val=u6 d (aD r i.val+j.val) (aD r i.val+v.val))∧
      (∀ (j k:Fin (r' (aP h2))) (v:Fin (r' (a7 h2))),j<k→ S.jg h2 j k v=jr d (aD r 0+j.val) (aD r 0+k.val) (aD r 1+v.val))∧
      (∀ k:aR c r',g' k=dL d X (aD r k.1.val+k.2.val)):=by
 have hr':nC r c=r':= funext hr
 subst hr'
 have vW:a'=λk=>d.a (hS.aV hn k):= funext λk=> (ha k).trans (hS.tM hn k)
 subst vW
 refine ⟨λk=>X (hS.aV hn k),hS.toaY hp hn,λi j v=>?_,λj k v vV=>?_,λk=>?_⟩
 · exact (hS.v7 hp hn ⟨i,j⟩ ⟨i,v⟩).symm
 · exact (hS.v7 hp hn ⟨i,j⟩ ⟨i,v⟩).symm
 · show X (hS.aV hn k)=_;rw[← hS.pQ hn k,LY]
end M3tReindex
section M3tTuple
variable {G:Type} [Group G] [Finite G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
lemma aE.Eb [Fact p.Prime] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (bY:d.n≤ m) (bR:2≤d.s) (hsum:∑ t,d.a t=m) {D:bC m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e:hS.lA hp m bY bR hsum=⟨D,(B,C)⟩) (h2:2<D.1.val) (hG:IsPGroup p G):
    ∃ (bV:Basis (Fin (aF D (aP h2))) (ZMod p) (Additive (VQ p G)))
      (bW:Basis (Fin (aF D (a7 h2))) (ZMod p) (Additive (WQ p G)))
      (hw:∀ v:Fin (aF D (a7 h2)),dL d X (aW D 0+v.val)∈lcs G 1),
      (∀ j:Fin (aF D (aP h2)),bV j=ZC (b9 p G (dL d X j.val)))∧
      (∀ v,bW v=ZC (jF p G ⟨dL d X (aW D 0+v.val),hw v⟩))∧
      gY p (jX D h2 C).1=Alt2.g9 (cD (p:=p) (G:=G)) bV bW:=by
 obtain ⟨cf1, -,cf3,cf4,cf5,cf6, -, -⟩:=hS.k6 hp bY bR hsum e
 have hn:d.n=aD r D.1.val:=by rw[← cf1]; exact hS.iE.symm
 have yQ:∀ w≤D.1.val,aD r w=aD (aW D) w:=lB (λw hw=>cf3 w (by rw[cf1]; exact hw))
 have f1:=yQ 1 (by omega)
 have e0:aD r 0=0:=rfl
 have e0':aD (aW D) 0=0:=rfl
 have f1r :aD r 1=aW D 0:=by rw[dO,e0,XP];exact cf3 0 (by rw[cf1]; omega)
 obtain ⟨g',S, -,JM,hg'⟩:=hS.Z_ hp hn h2 (aF D) (λi=>cf3 i.val (by rw[cf1]; exact i.isLt)) (cP D) (λk=>by show qW D (aD (aW D) k.1.val+k.2.val)=_;rw[cf4,yQ _ k.1.isLt.le])
 have hg0:∀ j:Fin (aF D (aP h2)),g' ⟨aP h2,j⟩=dL d X j.val:=by intro j;rw[hg' ⟨aP h2,j⟩];show dL d X (aD r 0+j.val)=_;rw[e0,XP]
 have hg1:∀ v:Fin (aF D (a7 h2)),g' ⟨a7 h2,v⟩=dL d X (aW D 0+v.val):=by intro v;rw[hg' ⟨a7 h2,v⟩];show dL d X (aD r 1+v.val)=_;rw[f1r]
 have kG:p^aF D ⟨0,by omega⟩*ZB (bZ p G)=ZB G:=by have h:=hS.lG 0;rw[cf3 0 (by rw[cf1]; omega),lcs_zero,Yq]at h;exact h
 have gC:p^aF D ⟨1,by omega⟩*ZB (pN p G)=ZB (lcs G 1):=by have h:=hS.lG 1;rw[cf3 1 (by rw[cf1]; omega)]at h;exact h
 obtain ⟨bW,afk,hbW⟩:=S.aaz (by omega) gC
 obtain ⟨bV,hbV⟩:=S.aaC (by omega) kG
 have aej:∀ j k:Fin (aF D (aP h2)),j<k→∀ v:Fin (aF D (a7 h2)),(jX D h2 C).1 j k v=S.jg h2 j k v:=by intro j k vV v;rw[JM j k v vV];show k5 D C (aD (aW D) 0+j.val) (aD (aW D) 0+k.val) (aD (aW D) 1+v.val)=_;rw[cf5,e0', ← f1,e0]
 have hM:=Alt2.s6 hG bV bW
 have heq:gY p (jX D h2 C).1=Alt2.g9 (cD (p:=p) (G:=G)) bV bW:=by refine Fn _ _ hM.1 (λj k vV v=>?_);show bW.repr (cD (bV j) (bV k)) v=(((jX D h2 C).1 j k v:ℕ):ZMod p);rw[hbV j,hbV k,uY];refine (hbW _ (cw (g' ⟨aP h2,j⟩) (g' ⟨aP h2,k⟩)).2 v).trans ?_;rw[aej j k vV v];rfl
 have hw:∀ v:Fin (aF D (a7 h2)),dL d X (aW D 0+v.val)∈lcs G 1:=by intro v;rw[← hg1 v];exact S.mem ⟨a7 h2,v⟩
 refine ⟨bV,bW,hw,λj=>?_,λv=>?_,heq⟩
 · rw[hbV j];show ZC (b9 p G (g' ⟨aP h2,j⟩))=_;rw[hg0 j]
 · rw[afk v];exact congrArg (λy:lcs G 1=>ZC (jF p G y)) (Zn (hg1 v))
lemma aE.adV [Fact p.Prime] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (bY:d.n≤ m) (bR:2≤d.s) (hsum:∑ t,d.a t=m) {D:bC m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e:hS.lA hp m bY bR hsum=⟨D,(B,C)⟩) (h2:2<D.1.val) (hG:IsPGroup p G)
    (kT:d.s=b8 G):
    ∃ K:Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p),
      finrank (ZMod p) K= finrank (ZMod p) (Mult3.dV (cD (p:=p) (G:=G)) (Mult3.bT (p:=p) (λj:Fin d.s=>u j.val)))∧
      (∀ w∈K,(∀ t:Fin (aF D (aP h2)),D.2.1.val≤t.val→w t=0)→w=0)∧
      Cu p D.2.1.val K (gY p (jX D h2 C).1):=by
  have:Finite (VQ p G):=Zl _ cV
  have:Finite (Additive (VQ p G)):=inferInstance
  have:Yv (ZMod p) (Additive (VQ p G)):=inferInstance
  obtain ⟨bV,bW, -,hbV, -,heq⟩:=hS.Eb hp bY bR hsum e h2 hG
  obtain ⟨-,cf2, -⟩:=hS.k6 hp bY bR hsum e
  set U:=Mult3.bT (p:=p) (λj:Fin d.s=>u j.val) with afK
  set KC:=Mult3.dV (cD (p:=p) (G:=G)) U with afI
  have hUb:∀ j:Fin (aF D (aP h2)),j.val<D.2.1.val→ bV j∈U:=by intro j hj;have hjs:j.val<d.s:=(by rw[cf2]; exact hj);have hjn:j.val<d.n:=lt_of_lt_of_le hjs hS.valid.zC;rw[hbV j,tQ d X hjn,hS.core ⟨j.val,hjn⟩ hjs];exact Z3 ⟨⟨j.val,hjs⟩,rfl⟩
  have wS:ZF (λj:Fin d.s=>u j.val)=u '' ZI d.s:=by ext z;constructor;(· rintro ⟨j,rfl⟩;exact ⟨j.val,j.isLt,rfl⟩);· rintro ⟨j,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩
  have dC:lcs G 1≤⁅ZA (ZF (λj:Fin d.s=>u j.val)),ZA (ZF (λj:Fin d.s=>u j.val))⁆⊔lcs G 2:=by rw[wS];exact hS.wO
  have tq:=(Mult3.jo (p:=p) hG (λj:Fin d.s=>u j.val) dC kT).1
  refine ⟨KC.map (bV.equivFun:Additive (VQ p G)≃ₗ[ZMod p] _).toLinearMap,Vc _ _,λw hw abk=>?_,λw hw j hj v=>?_⟩
  · obtain ⟨x,hx,rfl⟩:=Xk.mp hw;have hxU:x∈U:=(by have pW:x =∑ t,bV.equivFun x t•bV t:=(bV.sum_equivFun x).symm;rw[pW];refine Submodule.sum_mem _ (λt _=>?_);by_cases ht:D.2.1.val≤t.val;(· have h0:bV.equivFun x t=0:=abk t ht;rw[h0,zero_smul];exact XV _);· exact Vg _ _ (hUb t (by omega)));have k4:x∈KC⊓U:=WM.mpr ⟨hx,hxU⟩;rw[tq,WL]at k4;rw[k4,map_zero]
  · obtain ⟨x,hx,rfl⟩:=Xk.mp hw
    have key:∀ y:Additive (VQ p G),bW.repr (cD (p:=p) (G:=G) (bV j) y) v=∑ t,Alt2.g9 (cD (p:=p) (G:=G)) bV bW v j t *bV.equivFun y t:=by
     intro y;conv_lhs=>rw[← bV.sum_equivFun y]
     rw[map_sum,map_sum];simp only[map_smul,Finsupp.coe_finsetSum,OI,Finsupp.smul_apply,smul_eq_mul,Alt2.g9];exact Z6 rfl λt _=>mul_comm _ _
    rw[heq];show ∑ t,Alt2.g9 (cD (p:=p) (G:=G)) bV bW v j t *bV.equivFun x t=0;rw[← key x];have h0:cD (p:=p) (G:=G) x (bV j)=0:=(Mult3.oq.mp hx) _ (hUb j hj);rw[Mult3.zH _ Mult3.B7 (bV j) x,h0,neg_zero,map_zero,Finsupp.coe_zero,Pi.zero_apply]
end M3tTuple
section M3tStrat
variable {p:ℕ}
def ady {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (D:bC m) (h2:2<D.1.val)
    (k:ℕ):
    Set ((Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))×(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))):=
  {y | y.1∈zj hp T D ∧∃ K:Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p),
    finrank (ZMod p) K=k∧
    (∀ w∈K,(∀ t:Fin (aF D (aP h2)),D.2.1.val≤t.val→w t=0)→w=0)∧
    y.2∈e7 hp T D h2 y.1 K}
lemma BV {ι α:Type*} [DecidableEq ι] (I:Finset ι) (S:ι→ Set α):(⋃ i∈I,S i).ncard≤∑ i∈I,(S i).ncard:=by refine X5 I ?_ ?_;(· obtain ⟨x,hx,rfl⟩:=Xk.mp hw);· intro a J ha ih;rw[RH,Tx ha];exact (SF _ _).trans (Tj ih _)
lemma aE.LQ {m:ℕ} [Fact p.Prime] (hp:p.Prime) (T:Set FiniteGrp.{0})
    {G:FiniteGrp.{0}} (hGT:G∈T) (hG:IsPGroup p G) {u:ℕ→G} {d:aO}
    {X:Fin d.n→G} {r :ℕ→ℕ} (hS:aE p u d X r)
    (bY:d.n≤ m) (bR:2≤d.s) (hsum:∑ t,d.a t=m) {D:bC m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e:hS.lA hp m bY bR hsum=⟨D,(B,C)⟩) (h2:2<D.1.val)
    (kT:b8 G=D.2.1.val):
    (B, C)∈ady hp T D h2 (finrank (ZMod p) (Mult3.dV (cD (p:=p) (G:=G))
        (Mult3.bT (p:=p) (λj:Fin d.s=>u j.val)))):=by
  obtain ⟨-,cf2, -⟩:=hS.k6 hp bY bR hsum e
  have rV:dW hp m G (⟨D,(B,C)⟩:bU p m):=⟨u,d,X,r,hS,bY,bR,hsum,e⟩
  obtain ⟨K,hKk,hK,hkc⟩:=hS.adV hp bY bR hsum e h2 hG (cf2.trans kT.symm)
  exact ⟨⟨G,hGT,C,rV⟩,K,hKk,hK,⟨G,hGT,rV⟩,hkc⟩
end M3tStrat
section M3tMult
variable {p:ℕ}
lemma AN [Fact p.Prime] (hp:p.Prime) {G:Type} [Group G] [Finite G]
    (hG:IsPGroup p G) {u₁:ℕ→G} {d₁:aO} {X₁:Fin d₁.n→G} {r₁:ℕ→ℕ}
    {u₂:ℕ→G} {d₂:aO} {X₂:Fin d₂.n→G} {r₂:ℕ→ℕ}
    (jR:aE p u₁ d₁ X₁ r₁) (lW:aE p u₂ d₂ X₂ r₂) {m:ℕ}
    (oE:d₁.n≤ m) (o8:2≤d₁.s) (mL:∑ t,d₁.a t=m)
    (oN:d₂.n≤ m) (pL:2≤d₂.s) (mK:∑ t,d₂.a t=m) {D:bC m}
    {B₁ B₂:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e₁:jR.lA hp m oE o8 mL=⟨D,(B₁,C)⟩)
    (e₂:lW.lA hp m oN pL mK=⟨D,(B₂,C)⟩) (h2:2<D.1.val)
    (hW:∀ v<aW D 1,dL d₁ X₁ (aW D 0+v)=dL d₂ X₂ (aW D 0+v))
    {j t:ℕ} (hj:j<aW D 0) (ht:t<aW D 0):
    cD (p:=p) (G:=G) (ZC (b9 p G (dL d₁ X₁ j)))
        (ZC (b9 p G (dL d₁ X₁ t)))=
      cD (p:=p) (G:=G) (ZC (b9 p G (dL d₂ X₂ j)))
        (ZC (b9 p G (dL d₂ X₂ t))):=by
 obtain ⟨bV₁,bW₁,hw₁,adB,ae4,afi⟩:=jR.Eb hp oE o8 mL e₁ h2 hG
 obtain ⟨bV₂,bW₂,hw₂,adO,aeU,afu⟩:=lW.Eb hp oN pL mK e₂ h2 hG
 have hbW:∀ v,bW₁ v=bW₂ v:=by intro v;rw[ae4 v,aeU v];exact congrArg (λy:lcs G 1=>ZC (jF p G y)) (Zn (hW v.val v.isLt))
 let jj:Fin (aF D (aP h2)):=⟨j,hj⟩
 let tt:Fin (aF D (aP h2)):=⟨t,ht⟩
 have h1:cD (p:=p) (G:=G) (bV₁ jj) (bV₁ tt)=∑ v,gY p (jX D h2 C).1 v jj tt•bW₁ v:=by rw[afi];exact (bW₁.sum_repr _).symm
 have jN:cD (p:=p) (G:=G) (bV₂ jj) (bV₂ tt)=∑ v,gY p (jX D h2 C).1 v jj tt•bW₂ v:=by rw[afu];exact (bW₂.sum_repr _).symm
 have e1:bV₁ jj=ZC (b9 p G (dL d₁ X₁ j)):=adB jj
 have e2:bV₁ tt=ZC (b9 p G (dL d₁ X₁ t)):=adB tt
 have e3:bV₂ jj=ZC (b9 p G (dL d₂ X₂ j)):=adO jj
 have e4:bV₂ tt=ZC (b9 p G (dL d₂ X₂ t)):=adO tt
 rw[e1,e2]at h1
 rw[e3,e4]at jN
 rw[h1,jN]
 exact Z6 rfl λv _=>by rw[hbW v]
end M3tMult
section M3tDiv
variable {p:ℕ}
end M3tDiv
section M3tFamily
variable {G:Type u} [Group G]
lemma Ll (p s:ℕ) (u:ℕ→G) {L0 L0':lT G} (hs:0<s) (h:∀ a<s,L0.x a=L0'.x a) (w:ℕ):aZ p s u L0 (w+1)=aZ p s u L0' (w+1):=by
 induction w with
 | zero=>show aZ p s u L0 1=aZ p s u L0' 1;rw[xT,xT];have hc:dS s u 0 L0=dS s u 0 L0':=(by funext j;unfold dS;have e1:f7 s 0 j=j % s:=u7;rw[e1,h (j % s) (VY _ hs)];by_cases hc:j % s<fO s 0 j<;>simp[hc]);rw[hc,Ez,Ez]
 | succ w ih=>rw[qI p s u L0 (w+1),qI p s u L0' (w+1),ih]
lemma Er [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m)
    {s:ℕ} (hs:2≤ s) (u:ℕ→G) (iz:cW (pN p G) u s)
    (hW:d7 (pN p G) u s=lcs G 1) (L0:lT G) (k4:∀ a<s,L0.x a=u a)
    (kG:s≤L0.r) (v8:ZA (L0.x '' ZI L0.r)=⊤)
    (aa6:∀ i<L0.r,L0.x i∉ZA (L0.x '' ZI i)⊔bZ p G):
    ∃ (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ),d.s=s∧d.n≤ m∧∑ t,d.a t=m∧
      r 0=L0.r∧r 1=(aZ p s u L0 1).r∧aE p u d X r∧
      (∀ i<L0.r,dL d X i=L0.x i)∧
      (∀ v< (aZ p s u L0 1).r,dL d X (L0.r+v)=(aZ p s u L0 1).x v):=by
 have:Fact p.Prime:=⟨hp⟩
 have qM:IsPGroup p G:=Z8 hG
 have:XR G:=qM.isNilpotent
 have lL:0<s:=by omega
 have dC:=D7 hp hG hW
 have hU:=Qz p s u L0 hp hG lL k4 (by rw[v8,Oe]) dC kG
 obtain ⟨N,hN⟩:∃ N,lcs G N=⊥:=Yk.mp inferInstance
 have hL:lcs G (N+1+1)=⊥:=le_bot_iff.mp (hN▸a9 (D:=G) (show N≤N+1+1 by omega))
 have Ci:∀ w i,i< (aZ p s u L0 w).r→(aZ p s u L0 w).x i∉ZA ((aZ p s u L0 w).x '' ZI i)⊔dK p G w:=by intro w i hi;rcases w with (_ | w);(· exact aa6 i hi);· exact J7 p s u L0 w hi
 have Heq:∀ w,ZA ((aZ p s u L0 w).x '' ZI (aZ p s u L0 w).r)⊔dK p G w=lcs G w:=by intro w;rcases w with (_ | w);(· show ZA (L0.x '' ZI L0.r)⊔bZ p G=lcs G 0;rw[v8,Oe,lcs_zero]);· apply le_antisymm;(· refine sup_le ?_ (p7 p w);rw[ZE];rintro _ ⟨i, -,rfl⟩;exact oK p s u L0 (w+1) i);· refine sup_le ?_ (p7 p w)
 have E3:∀ w,p^(aZ p s u L0 w).r*ZB (dK p G w)=ZB (lcs G w):=by intro w;have cO:∀ i,(aZ p s u L0 w).x i∈lcs G w:=(λi=>oK p s u L0 w i);have hN':∀ j,(ZA ((aZ p s u L0 w).x '' ZI j)⊔dK p G w).Normal:=(λj=>j5 p w _ (by rintro _ ⟨i, -,rfl⟩; exact cO i));have h1:=tL hp hG (dK p G w) (v:=(aZ p s u L0 w).x) (aZ p s u L0 w).r (λk hk=>Ci w k hk);have h2:=lQ hp.pos (dK p G w) (aZ p s u L0 w).x hN' (λj=>rT p w _ (cO j)) (aZ p s u L0 w).r;rw[Heq w]at h1 h2;exact le_antisymm h1 h2
 have jC:∀ w i,i< (aZ p s u L0 (w+1)).r→(aZ p s u L0 (w+1)).l9 i< (aZ p s u L0 w).r :=λw i hi=> (m7 p s u L0 lL kG w hi).1
 have jD:∀ w i,i< (aZ p s u L0 (w+1)).r→(aZ p s u L0 (w+1)).gN i<s:=λw i hi=> (m7 p s u L0 lL kG w hi).2.1
 have H1:∀ i,i< (aZ p s u L0 1).r→(aZ p s u L0 1).l9 i< (aZ p s u L0 1).gN i:=λi hi=> (m7 p s u L0 lL kG 0 hi).2.2.1 rfl
 have Hx:∀ w i,i< (aZ p s u L0 (w+1)).r→(aZ p s u L0 (w+1)).x i=
     ⁅(aZ p s u L0 w).x ((aZ p s u L0 (w+1)).l9 i),
       (aZ p s u L0 0).x ((aZ p s u L0 (w+1)).gN i)⁆:=by
  intro w i hi
  obtain ⟨-,hc, -,he⟩:=m7 p s u L0 lL kG w hi
  have e0:(aZ p s u L0 0).x ((aZ p s u L0 (w+1)).gN i)=u ((aZ p s u L0 (w+1)).gN i):=k4 _ hc
  rw[e0]
  exact he
 have NC:∀ k≤ s,∀ a b,a<b→ b<k→⁅u a,u b⁆∈ZA ((aZ p s u L0 1).x '' {i | i< (aZ p s u L0 1).r∧(aZ p s u L0 1).gN i<k})⊔pN p G:=λk hk a b hab hb=>m_ p s u L0 lL k4 hk hab hb
 have BL:∀ i i',i≤ i'→i'< (aZ p s u L0 1).r→(aZ p s u L0 1).gN i≤(aZ p s u L0 1).gN i':=λi i' h gJ=>v5 p s u L0 h gJ
 have IE:∀ i i',i< (aZ p s u L0 1).r→i'< (aZ p s u L0 1).r→(aZ p s u L0 1).l9 i=(aZ p s u L0 1).l9 i'→(aZ p s u L0 1).gN i=(aZ p s u L0 1).gN i'→i=i':=λi i' hi gJ hp' hc=>D8 p s u L0 hi gJ hp' hc
 have Hw3:∀ i,i< (aZ p s u L0 2).r→(aZ p s u L0 2).gN i≤(aZ p s u L0 1).gN ((aZ p s u L0 2).l9 i):=λi hi=>aak p s u L0 hi
 obtain ⟨d,X,p9,n6,mC⟩:=Jb (L:=N+1) (r :=λw=> (aZ p s u L0 w).r) (xs:=λw i=> (aZ p s u L0 w).x i) (pa:=λw i=> (aZ p s u L0 w).l9 i) (co:=λw i=> (aZ p s u L0 w).gN i) hp hG u kG jC jD H1 Hx k4 v8 (λw _=>hU w) hL (by omega) Ci (λw _=>E3 w) NC BL IE iz Hw3
 have hsum:∑ t,d.a t=m:=by have h1:=n6.fo.card;rw[hG]at h1;exact (Zj hp.two_le h1).symm
 refine ⟨d,X,bF (N+1) (λw=> (aZ p s u L0 w).r),p9,?_,hsum,?_,?_,n6,?_,?_⟩
 · rw[← hsum];exact n6.HR
 · refine sup_le ?_ (p7 p w)
 · rw[← hsum]
 · intro i hi;have h:=mC 0 i (Z5 _) hi;have e:∀ q:ℕ→ℕ,aD q 0+i=i:=(λq=>XP i);rw[e]at h;exact h
 · intro v hv;have h:=mC 1 v (by omega) hv;rw[qE]at h;exact h
def j8 (s z:ℕ) (u y:ℕ→G):lT G where
  r :=s+z
  x:=λi=>if i<s then u i else y (i - s)
  l9:=id
  gN:=id
lemma m5 {s z:ℕ} {u y:ℕ→G} {i:ℕ} (h:i<s):(j8 s z u y).x i=u i:=if_pos h
lemma tW {s z:ℕ} {u y:ℕ→G} (l:ℕ):(j8 s z u y).x (s+l)=y l:=by show (if s+l<s then u (s+l) else y (s+l - s))=y l;rw[if_neg (by omega),Yj]
lemma U_ [Finite G] {p:ℕ} [Fact p.Prime] (qM:IsPGroup p G) {s:ℕ} (u:ℕ→G)
    (ju:∀ k<s,u k∉ZA (u '' ZI k)⊔bZ p G)
    (Z:Submodule (ZMod p) (Additive (VQ p G)))
    (hZ:Z⊓Mult3.bT (p:=p) (λj:Fin s=>u j.val)=⊥)
    (KE:Z⊔Mult3.bT (p:=p) (λj:Fin s=>u j.val)=⊤)
    (z:ℕ) (hz:finrank (ZMod p) Z=z) (x:Fin z→Z) (hx:LinearIndependent (ZMod p) x)
    (y:ℕ→G)
    (hy:∀ l (hl:l<z),ZC (b9 p G (y l))=((x ⟨l,hl⟩:Z):Additive (VQ p G))):
    Subgroup.closure ((j8 s z u y).x '' ZI (j8 s z u y).r)=⊤∧
      ∀ i< (j8 s z u y).r,(j8 s z u y).x i∉
        ZA ((j8 s z u y).x '' ZI i)⊔bZ p G:=by
  have:Finite (VQ p G):=Zl _ cV
  have:Finite (Additive (VQ p G)):=inferInstance
  have:Yv (ZMod p) (Additive (VQ p G)):=inferInstance
  have ad8:∀ g∈bZ p G,ZC (b9 p G g)=0:=by intro g hg;have h:g∈(b9 p G).ker :=(by rw[A3]; exact hg);rw[Zm.mp h];rfl
  constructor
  · apply e8;rw[eD qM,Yn];intro g _;have ace:Mult3.bT (p:=p) (λj:Fin s=>u j.val)≤Mult3.Bm (p:=p) (ZA ((j8 s z u y).x '' ZI (j8 s z u y).r)):=(by unfold Mult3.bT;rw[YJ];rintro _ ⟨j,rfl⟩;refine Mult3.rJ.mpr ⟨u j.val,ZD ⟨j.val,?_,m5 j.isLt⟩,rfl⟩;show j.val<s+z;have:=j.isLt;omega);have oW:ZS (ZMod p) (ZF x)=⊤:=hx.span_eq_top_of_card_eq_finrank' (by rw[Z4,hz])
    have afw:Z≤Mult3.Bm (p:=p) (ZA ((j8 s z u y).x '' ZI (j8 s z u y).r)):=by
     intro v hv
     have h1:ZS (ZMod p) (ZF x)≤(Mult3.Bm (p:=p)
         (ZA ((j8 s z u y).x '' ZI (j8 s z u y).r))).comap
           Z.subtype:=by
      rw[YJ]
      rintro _ ⟨l,rfl⟩
      refine Submodule.mem_comap.mpr (Mult3.rJ.mpr ⟨y l.val,ZD ⟨s+l.val,?_,tW l.val⟩,hy l.val l.isLt⟩)
      show s+l.val<s+z
      have:=l.isLt
      omega
     have h2:(⟨v,hv⟩:Z)∈ZS (ZMod p) (ZF x):=(by rw[oW];exact XE);exact h1 h2
    have hv:ZC (b9 p G g)∈Mult3.Bm (p:=p) (ZA ((j8 s z u y).x '' ZI (j8 s z u y).r)):=(by have h0:ZC (b9 p G g)∈Z⊔Mult3.bT (p:=p) (λj:Fin s=>u j.val):=(by rw[KE];exact XE);exact (sup_le afw ace) h0);obtain ⟨b,hb,hbg⟩:=Mult3.rJ.mp hv;have hpe:b9 p G g=b9 p G b:=(congrArg ZK hbg).symm;rw[wL]at hpe;rw[← S9 g b];exact Yw _ (ZO hpe) (ZL hb)
  · intro i hi cO;have gJ:i<s+z:=hi;by_cases Mc:i<s;(· have r4:(j8 s z u y).x '' ZI i=u '' ZI i:=Set.image_congr (λj hj=>m5 (U7 (Y3.mp hj) Mc));rw[m5 Mc,r4]at cO;exact ju i Mc cO);· have r4:(j8 s z u y).x '' ZI i=u '' ZI i:=Set.image_congr (λj hj=>m5 (U7 (Y3.mp hj) Mc));have hl:l<z:=(by omega);rw[tW]at cO;obtain ⟨Wv,hWv⟩:∃ Wv:Submodule (ZMod p) (Additive (VQ p G)),Wv=Mult3.bT (p:=p) (λj:Fin s=>u j.val)⊔ZS (ZMod p) ((λl':Fin z=> ((x l':Z):Additive (VQ p G))) '' {l' | l'.val<l}):=⟨_,rfl⟩;have cT:ZA ((j8 s z u y).x '' ZI (s+l))⊔bZ p G≤Alt2.aaL (p:=p) Wv:=(by refine sup_le ?_ ?_;(· rw[ZE];rintro _ ⟨j,hj,rfl⟩;have nI:j<s+l:=hj;show ZC (b9 p G ((j8 s z u y).x j))∈Wv;rw[hWv];by_cases hjs:j<s;(· rw[m5 hjs];exact RI (Z3 ⟨⟨j,hjs⟩,rfl⟩));· rw[m5 hjs];have hl':l'<z:=(by omega);rw[tW,hy l' hl'];exact Submodule.mem_sup_right (Z3 ⟨⟨l',hl'⟩,show l'<l by omega,rfl⟩));· intro g hg;show ZC (b9 p G g)∈Wv;rw[ad8 g hg];exact Wv.zero_mem);have h1:((x ⟨l,hl⟩:Z):Additive (VQ p G))∈Wv:=(by rw[← hy l hl];exact cT cO);rw[hWv]at h1;obtain ⟨a,ha,b,hb,hab⟩:=TU.mp h1;have hbZ:b∈Z:=(by refine (YJ.mpr ?_) hb;rintro _ ⟨l', -,rfl⟩;exact (x l').2);have haZ:a∈Z:=(by rw[eq_sub_of_add_eq hab];exact Z.sub_mem (x ⟨l,hl⟩).2 hbZ);have NR:a=0:=(by have h0:a∈Z⊓Mult3.bT (p:=p) (λj:Fin s=>u j.val):=WM.mpr ⟨haZ,ha⟩;rw[hZ,WL]at h0;exact h0);rw[NR,zero_add]at hab;have hli:LinearIndependent (ZMod p) (λl':Fin z=> ((x l':Z):Additive (VQ p G))):=hx.map' Z.subtype (Submodule.ker_subtype Z);apply hli.notMem_span_image (s:={l':Fin z | l'.val<l}) (x:=⟨l,hl⟩) (by simp);have h2:((x ⟨l,hl⟩:Z):Additive (VQ p G))∈ZS (ZMod p) ((λl':Fin z=> ((x l':Z):Additive (VQ p G))) '' {l' | l'.val<l}):=hab▸hb;exact h2
lemma JI [Finite G] {p m:ℕ} [Fact p.Prime] (hp:p.Prime)
    (hG:ZB G=p^m) {s:ℕ} (hs:2≤ s) (u:ℕ→G)
    (iz:cW (pN p G) u s) (hW:d7 (pN p G) u s=lcs G 1)
    (ju:∀ k<s,u k∉ZA (u '' ZI k)⊔bZ p G)
    (Z:Submodule (ZMod p) (Additive (VQ p G)))
    (hZ:Z⊓Mult3.bT (p:=p) (λj:Fin s=>u j.val)=⊥)
    (KE:Z⊔Mult3.bT (p:=p) (λj:Fin s=>u j.val)=⊤)
    (x:Fin (finrank (ZMod p) Z)→Z) (hx:LinearIndependent (ZMod p) x):
    ∃ (d :aO) (X:Fin d.n→G) (r :ℕ→ℕ),d.s=s∧d.n≤ m∧∑ t,d.a t=m∧
      r 0=s+finrank (ZMod p) Z∧r 1=(aZ p s u (gI p s u) 1).r∧aE p u d X r∧
      (∀ j<s,dL d X j=u j)∧
      (∀ l:Fin (finrank (ZMod p) Z),ZC (b9 p G (dL d X (s+l.val)))=((x l:Z):Additive (VQ p G)))∧
      (∀ v< (aZ p s u (gI p s u) 1).r,
        dL d X (s+finrank (ZMod p) Z+v)=(aZ p s u (gI p s u) 1).x v):=by
  have qM:IsPGroup p G:=Z8 hG
  obtain ⟨y,hy⟩:∃ y:ℕ→G,∀ l (hl:l<finrank (ZMod p) Z),
      ZC (b9 p G (y l))=((x ⟨l,hl⟩:Z):Additive (VQ p G)):=
    ⟨fun l=>if h:l<finrank (ZMod p) Z then
        o3 (ZK ((x ⟨l,h⟩:Z):Additive (VQ p G))) else 1,λl hl=>by
      dsimp only
      rw[dif_pos hl,y6,ofMul_toMul]⟩
  obtain ⟨v8,aa6⟩:=U_ qM u ju Z hZ KE (finrank (ZMod p) Z) rfl x hx y hy
  obtain ⟨d,X,r,p9,bY,hsum,kG,gC,hS,acM,aee⟩:=Er hp hG hs u iz hW (j8 s (finrank (ZMod p) Z) u y) (λa ha=>m5 ha) (by show s≤ s+_; omega) v8 aa6
  have abf:aZ p s u (j8 s (finrank (ZMod p) Z) u y) 1=aZ p s u (gI p s u) 1:=Ll p s u (by omega) (λa ha=>by rw[m5 ha,ov p s u ha]) 0
  refine ⟨d,X,r,p9,bY,hsum,kG,gC.trans (by rw[abf]),hS,λj hj=>?_,
    λl=>?_,λv hv=>?_⟩
  · rw[acM j (by show j<s+_; omega),m5 hj]
  · rw[acM (s+l.val) (by show s+l.val<s+_; have:=l.isLt; omega),tW];exact hy l.val l.isLt
  · rw[acM j (by show j<s+_; omega),m5 hj];rw[abf]at h;exact h
end M3tFamily
section M3tFull
variable {p:ℕ}
lemma Dd [Fact p.Prime] (hp:p.Prime) {G:Type} [Group G] [Finite G]
    (hG:IsPGroup p G) {m s:ℕ} (u:Fin s→G) (Z:Submodule (ZMod p) (Additive (VQ p G)))
    (z0:ℕ) (y:ℕ→G)
    (F:{x:Fin (finrank (ZMod p) Z)→Z//LinearIndependent (ZMod p) x}→ bU p m)
    (hF:∀ x,∃ (u':ℕ→G) (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ) (hS:aE p u' d X r) (bY:d.n≤ m) (bR:2≤d.s) (hsum:∑ t,d.a t=m),hS.lA hp m bY bR hsum=F x∧2< (F x).1.1.val∧s≤aW (F x).1 0∧z0+finrank (ZMod p) Z≤aW (F x).1 0∧(∀ j:Fin s,dL d X j.val=u j)∧(∀ l:Fin (finrank (ZMod p) Z),ZC (b9 p G (dL d X (z0+l.val)))=((x.1 l:Z):Additive (VQ p G)))∧∀ v<aW (F x).1 1,dL d X (aW (F x).1 0+v)=y v):
    Nat.card (ZMod p)^(finrank (ZMod p) Z*(finrank (ZMod p) Z - 1))≤
      ZB (ZF F)*ZB (ZMod p)^(finrank (ZMod p) Z*
        finrank (ZMod p) (Mult3.dV (cD (p:=p) (G:=G)) (Mult3.bT (p:=p) u))):=by
 have:NeZero p:=⟨hp.ne_zero⟩
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yv (ZMod p) (Additive (VQ p G)):=inferInstance
 have hpc:=Mult3.JL (cD (p:=p) (G:=G)) Mult3.B7 (λj=>ZC (b9 p G (u j))) Z
 refine hpc.trans (Za _ ?_)
 set R:=λx:{x:Fin (finrank (ZMod p) Z)→Z//LinearIndependent (ZMod p) x}=>Mult3.Aa (cD (p:=p) (G:=G)) (λj=>ZC (b9 p G (u j))) (λl=> (x.1 l:Additive (VQ p G))) with afL
 have hRF:∀ x x',F x =F x'→R x =R x':=by
  intro x x' hxx;obtain ⟨u1,d1,X1,r1',Qm,afs,aeO,acV,e1,h2a,hsa,hza,l8,hz1,F8⟩:=hF x;obtain ⟨u2,d2,X2,r2',O6,afC,afq,aaK,e2, -, -, -,vP,hz2,Jj⟩:=hF x';rw[hxx]at e1 h2a hsa hza F8;funext l j;show cD (p:=p) (G:=G) (ZC (b9 p G (u j))) (x.1 l:Additive (VQ p G))= cD (p:=p) (G:=G) (ZC (b9 p G (u j))) (x'.1 l:Additive (VQ p G));conv_lhs=>rw[← hz1 l, ← l8 j]
  conv_rhs=>rw[← hz2 l, ← vP j]
  revert e1 e2 h2a hsa hza F8 Jj;generalize F x'=q;obtain ⟨D,B,C⟩:=q;intro e1 h2a hsa hza F8 e2 Jj;have jN:2<D.1.val:=h2a;have afM:s≤aW D 0:=hsa;have afR:z0+finrank (ZMod p) Z≤aW D 0:=hza;exact AN hp hG Qm O6 afs aeO acV afC afq aaK (D:=D) (B₁:=B) (B₂:=B) (C:=C) e1 e2 jN (λv hv=> (F8 v hv).trans (Jj v hv).symm) (by have:=j.isLt; omega) (by have:=l.isLt; omega)
 let g:ZF F→ZF R:=λyy=> ⟨R (XT yy.2),_,rfl⟩
 have hg:Zu g:=by rintro ⟨_,x,rfl⟩;refine ⟨⟨F x,x,rfl⟩,Zn ?_⟩;exact hRF _ _ (Yo (⟨x,rfl⟩:∃ x',F x'=F x))
 exact YV g hg
def Qe {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (s k:ℕ):Set (bU p m):={y | y.1.2.1.val=s∧∃ h2:2<y.1.1.val,y.2∈ady hp T y.1 h2 k}
lemma KD {m:ℕ} [Fact p.Prime] (hp:p.Prime) (T:Set FiniteGrp.{0})
    {G:FiniteGrp.{0}} (hGT:G∈T) (hG:ZB G=p^m) {s:ℕ} (hs:2≤ s)
    (kT:b8 G=s) (u:ℕ→G) (iz:cW (pN p G) u s)
    (hW:d7 (pN p G) u s=lcs G 1)
    (ju:∀ k<s,u k∉ZA (u '' ZI k)⊔bZ p G)
    (Z:Submodule (ZMod p) (Additive (VQ p G)))
    (hZ:Z⊓Mult3.bT (p:=p) (λj:Fin s=>u j.val)=⊥)
    (KE:Z⊔Mult3.bT (p:=p) (λj:Fin s=>u j.val)=⊤)
    (h3:∀ y:bU p m,dW hp m G y→2<y.1.1.val):
    ∃ P : Set (bU p m),P⊆Qe hp T s (finrank (ZMod p) (Mult3.dV
        (cD (p:=p) (G:=G)) (Mult3.bT (p:=p) (λj:Fin s=>u j.val))))∧
      (∀ y∈P,dW hp m G y)∧
      p ^ (finrank (ZMod p) Z*(finrank (ZMod p) Z - 1))≤P.ncard*
        p ^(finrank (ZMod p) Z*finrank (ZMod p) (Mult3.dV (cD (p:=p) (G:=G))
          (Mult3.bT (p:=p) (λj:Fin s=>u j.val)))):=by
  have qM:IsPGroup p G:=Z8 hG
  choose d X r p9 bY hsum kG gC hS hc hz hw using λx:{x:Fin (finrank (ZMod p) Z)→Z//LinearIndependent (ZMod p) x}=>JI hp hG hs u iz hW ju Z hZ KE x.1 x.2
  have bR:∀ x,2≤(d x).s:=λx =>by rw[p9 x]; exact hs
  obtain ⟨F,hF⟩:∃ F:{x:Fin (finrank (ZMod p) Z)→Z//LinearIndependent (ZMod p) x}→ bU p m,∀ x,F x =(hS x).lA hp m (bY x) (bR x) (hsum x):=⟨_,λx =>rfl⟩
  have rV:∀ x,dW hp m G (F x):=λx => ⟨u,d x,X x,r x,hS x,bY x,bR x,hsum x,(hF x).symm⟩
  have he:∀ x,(hS x).lA hp m (bY x) (bR x) (hsum x)=⟨(F x).1,((F x).2.1,(F x).2.2)⟩:=λx => (hF x).symm
  refine ⟨ZF F,?_,?_,?_⟩
  · intro i hi cO;have h2:=h3 _ (rV x);obtain ⟨-,c2, -⟩:=(hS x).k6 hp (bY x) (bR x) (hsum x) (he x);have cO:=(hS x).LQ hp T hGT qM (bY x) (bR x) (hsum x) (he x) h2 (kT.trans ((p9 x).symm.trans c2));have LW:(F x).1.2.1.val=s:= c2.symm.trans (p9 x);rw[p9 x]at cO;exact ⟨LW,h2,cO⟩
  · rintro _ ⟨x,rfl⟩;exact rV x
  · intro i hi cO;rw[Xf,WB]at aaE;exact aaE
end M3tFull
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
open Module
section M3CloseA
abbrev Bv:mO:=λm k G x =>dW ZM m G x∧x∈Qe ZM W5 (b8 G) k
lemma AY [Fact (Xi 2)] {G:Type} [Group G] {a b:ℕ} (v:Fin a→G) (w:Fin b→G) (h:ZA (ZF v)≤ZA (ZF w)⊔bZ 2 G):Mult3.bT (p:=2) v≤Mult3.bT (p:=2) w:=by have cT:ZA (ZF w)⊔bZ 2 G≤Alt2.aaL (p:=2) (Mult3.bT (p:=2) w):=(by refine sup_le ?_ ?_;(· rw[ZE];rintro _ ⟨i,rfl⟩;exact Z3 ⟨i,rfl⟩);· intro g hg;have h1:b9 2 G g=1:=(by rw[← Zm,A3];exact hg);show ZC (b9 2 G g)∈Mult3.bT (p:=2) w;rw[h1,ofMul_one];exact XV _);refine YJ.2 ?_;rintro _ ⟨i,rfl⟩;exact cT (h (ZD ⟨i,rfl⟩))
lemma abp (z:ℕ):z^2≤z*(z - 1)+z:=by rcases z with (_ | n);(· simp);· rw[XO];nlinarith
lemma Je (n:ℕ):n+1≤2^n:=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[Xq];omega
lemma Q5:LG Bv:=by
 refine ⟨1,λm r1 r2 s m2 m3 r3 k G hG=>?_⟩;have:Fact (Xi 2):=⟨ZM⟩;have hGc:=lK hG;obtain ⟨cZ,h3n, -,gC, -,Qg, -⟩:=(jv G).mp hGc;have hm:=uZ hGc;refine ⟨λx hx => ⟨hx.1,hx.2.1.trans Qg⟩,?_⟩;obtain ⟨-,H,hH,FL,hK, -⟩:=hG;have hP:IsPGroup 2 G:=Z8 cZ;obtain ⟨u0,hu0⟩:=Mult3.qX H FL;have dC:lcs G 1≤⁅ZA (ZF u0),ZA (ZF u0)⁆⊔lcs G 2:=(by rw[hu0];exact hH.le);have t5:=Mult3.pj hP u0;rw[hu0,gC]at t5;have heq:2^k*ZB G=2^finrank (ZMod 2) (Mult3.dV (cD (p:=2) (G:=G)) (Mult3.bT (p:=2) u0))*ZB G:=hK.symm.trans t5;have hkk:=Zj (UE 2) (YF XJ heq);have w5:lcs G 1≠⊥:=(λh=>h3n (le_bot_iff.mp ((a9 (D:=G) (by norm_num:1≤2)).trans h.le)));have bR:2≤ s:=(by have:=(FJ ZM cZ w5).1;omega);have O9:lcs G 1≤⁅ZA (B6 u0 '' ZI s),ZA (B6 u0 '' ZI s)⁆⊔pN 2 G:=(by rw[← wn];exact dC.trans (UO (dQ 2) _));obtain ⟨u, -,iz,hW,ju,oW, -⟩:=Mb ZM cZ (pN 2 G) (bZ 2 G) (dQ 2) (j9 2) (dE 2 0) (f9 2) (λg y hy=>b7 (o_ 2 hy g)) s (B6 u0) O9 (λt ht v _=>N9 ZM cZ (by rw[Qg]; exact ht) v);have wS:ZF (λj:Fin s=>u j.val)=u '' ZI s:=(by ext w;constructor;(· rintro ⟨j,rfl⟩;exact ⟨j.val,j.isLt,rfl⟩);· rintro ⟨j,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩);have e1:ZA (ZF (λj:Fin s=>u j.val))⊔bZ 2 G=ZA (ZF u0)⊔bZ 2 G:=(by rw[wS,wn];exact oW);have hU:Mult3.bT (p:=2) (λj:Fin s=>u j.val)=Mult3.bT (p:=2) u0:=le_antisymm (AY _ _ (Wq.trans e1.le)) (AY _ _ (Wq.trans e1.ge));have Cw:=(Mult3.jo (p:=2) hP u0 dC Qg.symm).2;have:Finite (VQ 2 G):=Zl _ cV;have:Yv (ZMod 2) (Additive (VQ 2 G)):=inferInstance;obtain ⟨Z,hZ⟩:=Wm (Mult3.bT (p:=2) (λj:Fin s=>u j.val));have hfr :finrank (ZMod 2) (Additive (VQ 2 G))=ZP G:=Zj (UE 2) ((jq (p:=2) (bZ 2 G)).symm.trans (Bq hP));have hZd:=Yp Z (Mult3.bT (p:=2) (λj:Fin s=>u j.val));rw[hZ.symm.inf_eq_bot,hZ.symm.sup_eq_top,finrank_bot,TV,hU,Cw]at hZd;have hz:finrank (ZMod 2) Z=r1 - s:=(by omega);have h3:∀ y:bU 2 m,dW ZM m G y→2<y.1.1.val:=(by rintro ⟨D,B,C⟩ hy;have:=(zv hGc hy).1;show 2<D.1.val;omega);obtain ⟨P,hPE,hPc,hPA⟩:=KD ZM W5 (PZ G) cZ bR Qg u iz hW ju Z hZ.symm.inf_eq_bot hZ.symm.sup_eq_top h3;rw[hU, ← hkk]at hPE hPA;rw[hz]at hPA;have hPn:P.ncard≤{x:bU 2 m | Bv m k G x}.ncard:=YW (λy hy=> ⟨hPc y hy,by rw[Qg]; exact hPE hy⟩) (Zr _)
 calc 2 ^((r1 - s)^2)≤2^((r1 - s)*(r1 - s - 1)+(r1 - s)):=
       Zk (by norm_num) (abp _)
   _=2^((r1 - s)*(r1 - s - 1))*2^(r1 - s):=XI _ _ _
   _≤P.ncard*2^((r1 - s)*k)*2^(r1 - s):=Za _ hPA
   _≤{x:bU 2 m | Bv m k G x}.ncard*2^((r1 - s)*k)*2^m:=Zt (Za _ hPn) (Zk (by norm_num) (by omega))
   _=_:=by rw[Ws,XI,UB]
lemma QV:Ln Bv:=by
 refine ⟨2,λm r1 r2 s m2 m3 r3 k D hL B=>?_⟩
 classical
 have:Fact (Xi 2):=⟨ZM⟩;set X:=nJ Bv m r1 r2 s m2 m3 r3 k D B with hX;rcases X.eq_empty_or_nonempty with (hE | ⟨C0,G0,hG0, -⟩);(· refine ⟨λ_=> ∅,by rw[hE]; exact Set.empty_subset _,λβ _=>?_⟩;rw[Y8,Pa];exact Z5 _);have hm:=uZ (lK hG0);obtain ⟨-, -, -, -, -,O7, -⟩:=JY acY ⟨G0,lK hG0⟩;obtain ⟨h2,h3,hs,gC,qP,bR,QF⟩:=hL;obtain ⟨β0,hβ0,BG⟩:=W3 (gX s m2 m3) (λβ=>gO r1 r2 s m2 m3 β) O7;have:Finite (Submodule (ZMod 2) (Fin (aF D (aP h2))→ZMod 2)):=BH (F:=ZMod 2)
 set Gr :Set (Submodule (ZMod 2) (Fin (aF D (aP h2))→ZMod 2)):=
   {K | finrank (ZMod 2) K=k∧
     ∀ w∈K,(∀ t:Fin (aF D (aP h2)),D.2.1.val≤t.val→w t=0)→w=0} with hGr
 set IK:=(Zr Gr).toFinset with hIK;have gT:X⊆ ⋃ K∈IK,e7 ZM W5 D h2 B K:=(by intro C hC;obtain ⟨G, -, -,hE⟩:=hC;obtain ⟨-,jN,cO⟩:=hE;obtain ⟨-,K,hKk,hK,hCK⟩:= cO;exact U6.2 ⟨K,(Zr _).mem_toFinset.2 ⟨hKk,hK⟩,hCK⟩);have hb:∀ K∈IK,(e7 ZM W5 D h2 B K).ncard*2^(s*k*r2)≤∑ β∈gX s m2 m3,gO r1 r2 s m2 m3 β:=by intro K hK;obtain ⟨hKk,hK'⟩:=(Zr _).mem_toFinset.1 hK;have hR:=wX ZM W5 D h2 h3 B K hK';rw[hKk]at hR;generalize (e7 ZM W5 D h2 B K).ncard=n at hR⊢;rw[bR,QF,gC,qP,hs]at hR;refine hR.trans (VG ?_);rw[S6];rfl
 have ab6:IK.card≤2^aF D (aP h2)*2^(k*(aF D (aP h2) - k)):=by
  have h:=Alt2.B3 (F:=ZMod 2) (n:=aF D (aP h2)) k;rw[Xf]at h
  calc IK.card=Gr.ncard:=(Yy Gr (Zr Gr)).symm
    _≤_:=YW (λK hK=>hK.1) (Zr _)
    _≤_:=h
 have aeq:IK.card≤2^r1*2^(k*(r1 - k)):=(by generalize IK.card= c at ab6⊢;rw[gC]at ab6;exact ab6);have hA:∑ β∈gX s m2 m3,gO r1 r2 s m2 m3 β≤(m+1)*gO r1 r2 s m2 m3 β0:=by refine (Finset.sum_le_card_nsmul _ _ _ BG).trans ?_;rw[smul_eq_mul];refine Za _ ((x8 s m2 m3).trans ?_);omega
 have hXb:X.ncard*2^(s*k*r2)≤gO r1 r2 s m2 m3 β0*2^(k*(r1 - k)+2*m):=by
  calc X.ncard*2^(s*k*r2)
      ≤(∑ K∈IK,(e7 ZM W5 D h2 B K).ncard)*2^(s*k*r2):=Za _ ((YW gT (Zr _)).trans (BV IK _))
    _≤∑ _K∈IK,∑ β∈gX s m2 m3,gO r1 r2 s m2 m3 β:=by rw[S6];exact YS hb
    _≤(2^r1*2^(k*(r1 - k)))*((m+1)*gO r1 r2 s m2 m3 β0):=by rw[XB,smul_eq_mul];exact Zt aeq hA
    _≤(2^m*2^(k*(r1 - k)))*(2^m*gO r1 r2 s m2 m3 β0):=Zt (Za _ (Zk (by norm_num) (by omega))) (Za _ (Je m))
    _=_:=by rw[XI,two_mul,XI]; ring
 refine ⟨λβ=>if β=β0 then X else ∅,λC hC=>?_,λβ _=>?_⟩;(· refine U6.2 ⟨β0,hβ0,?_⟩;show C∈(if β0=β0 then X else ∅);rw[if_pos rfl];exact hC);· refine U6.2 ⟨β0,hβ0,?_⟩;split_ifs with hβ;(· subst hβ;exact hXb);· rw[Y8,Pa];exact Z5 _
end M3CloseA
section M3CloseAH2
open CategoryTheory
lemma m3cA_H2:
  ∃ C : ℝ, ∀ m r1 r2 s s1 m2 m3 r3:ℕ,∀ S:Set FiniteGrp.{0},
    S = {G :FiniteGrp.{0} | ZB G=2^m∧
        (⊤:Subgroup G).lowerCentralSeries 2≠⊥∧
        (⊤:Subgroup G).lowerCentralSeries 3=⊥∧
        ZP G=r1∧
        Group.rank ((⊤:Subgroup G).lowerCentralSeries 1⧸((⊤:Subgroup G).lowerCentralSeries 2).subgroupOf ((⊤:Subgroup G).lowerCentralSeries 1))=r2∧
        sInf {k | ∃ H:Subgroup G,(⊤:Subgroup G).lowerCentralSeries 1=
          ⁅H,H⁆⊔(⊤:Subgroup G).lowerCentralSeries 2∧ZP H=k}=s∧
        ((⊤:Subgroup G).lowerCentralSeries 1).index =2^s1∧
        ZB ((⊤:Subgroup G).lowerCentralSeries 1)=2^m2∧
        ZB ((⊤:Subgroup G).lowerCentralSeries 2)=2^m3∧
        ZP ((⊤:Subgroup G).lowerCentralSeries 2)=r3}→
    s1=r1→(s - 1).choose 2≤ r2→ S.Nonempty→
    ∃ b2 k:ℕ,m3≤ s*b2∧b2≤ m2 - m3∧b2≤ m3∧k≤ r1 - s∧Real.logb 2 ((Y6 (isIsomorphicSetoid FiniteGrp.{0}) '' S).ncard:ℝ)≤C*(m:ℝ)*((Yf 2 m:ℝ)+1)+((r1*m2+(r1 - 1)*(s1 - r1)+(r2*m3+(r2 - 1)*(m2 - m3 - r2))+(r3 - 1)*(m3 - r3):ℕ):ℝ)+(((r1.choose 2:ℝ) - r2)*m2+(b2:ℝ)*((s:ℝ)*((r2:ℝ)+m3 - b2+1) - ((r1 - s).choose 2:ℝ))) - ((r1 - s:ℕ):ℝ)^2+(k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2):=
  MG Bv QV Q5
end M3CloseAH2
end OMA.SimsLite
theorem OMA.solution:OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1.H2:= OMA.SimsLite.m3cA_H2
