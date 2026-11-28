import Mathlib
-- MULT3 (Li-Qiao Prop 13.1-13.2, class 3, delta = 0): the H2Dev library closure in one file; comments
-- stripped, unused declarations pruned, local names shortened (Q*), Mathlib aliases (Z*), whitespace compacted.
open Subgroup renaming closure → ZA, subset_closure → ZD, closure_le → ZE, mem_sup_left → ZL, mem_sup_right → ZO, mem_top → ZQ, mem_subgroupOf → ZU, closure_mono → ZW, mem_comap → Ze, mem_map → Zp, card_mul_index → Zr, commutator_mem_commutator → Zu, commutator_le → YD, card_subgroup_dvd_card → YI, card_le_of_le → YK, zpowers → YZ, eq_of_le_of_card_ge → Yb, nilpotent_iff_lowerCentralSeries → Yl, one_mem → Yn, card_top → Yv, mul_mem → Yz, commutator_mono → XI, subgroupOfEquivOfLe → XO, card_eq_card_quotient_mul_card_subgroup → Xg, mem_zpowers → Xl, pow_mem → Xy, closure_univ → WJ, mem_bot → WX, index_comap_of_surjective → Wz, card_dvd_of_le → W2, list_prod_mem → W8, card_bot → VA, mul_mem_cancel_right → VN, mul_mem_sup → VO, mem_zpowers_iff → Vw, mem_map_of_mem → V8, comap_map_eq → UK, coe_subtype → UU, closure_eq → Ur, zpowers_le → Ut, index_ne_zero_of_finite → Te, relIndex_mul_index → SX, card_le_card_group → SZ, commutator_comm → S9, map_commutator → RG, subgroupOf_inj → RH, closure_empty → RU, closure_union → RY, rank_congr → PL, zpow_mem → PX, inv_mem → Pt, mem_sup → P6, mem_inf → P8
open Nat renaming card → ZB, mul_le_mul_right → Zi, pow_right_injective → Zj, prime_two → Zk, pow_le_pow_right → Zq, mul_le_mul → Zw, zero_le → Z4, card_le_card_of_injective → Z8, card_congr → YA, card_eq_fintype_card → YF, eq_of_mul_eq_mul_right → YS, card_le_card_of_surjective → YW, log → Yj, add_sub_cancel_left → Yk, eq_zero_or_pos → Ym, dvd_prime_pow → Yw, card_pos → XM, zero_add → XN, pow_le_pow_left → XT, lt_or_ge → XZ, le_succ → Xb, card_zmod → Xc, lt_succ_self → Xf, add_sub_cancel → Xh, pos_of_ne_zero → Xj, eq_of_mul_eq_mul_left → Xp, not_lt_zero → Xq, card_fin → Xv, card_fun → Xx, card_coe_set_eq → WB, mod_eq_of_lt → WD, pow_dvd_pow_iff_le_right → WS, Prime → WU, sInf_le → Wj, sInf_mem → Ww, card_prod → W3, div_add_mod → W7, cast_nonneg → VB, lt_succ_of_le → VK, add_sub_of_le → VL, div_lt_iff_lt_mul → VS, mod_lt → VT, le_add_right → VY, add_lt_add_left → Vk, mul_le_mul_left → Vm, cast_sub → Vt, sub_add_cancel → V5, lt_pow_succ_log_self → UJ, strong_induction_on → UL, cast_smul_eq_nsmul → Ue, sub_zero → Uh, choose_succ_succ' → U9, choose_one_right → TP, bijective_iff_surjective_and_card → Tf, add_le_add_left → Tk, add_zero → SY, le_induction → Sl, findGreatest → S6, sub_le → Ra, le_of_mul_le_mul_right → Rj, exists_eq_add_of_le → PV, cast_one → PY, zero_mul → Pk, findGreatest_spec → Pw, card_pi → OE, div_mul_cancel → OW, gcd_eq_gcd_ab → OZ, lt_succ_of_lt → Oa, card_zpowers → Os
open Additive renaming ofMul → ZC, toMul → ZK
open Set renaming range → ZF, Iio → ZJ, toFinite → Zb, ncard_eq_toFinset_card → YG, ncard_le_ncard_of_injOn → YL, ncard_le_ncard → YY, mem_Iio → Y5, ncard_empty → XH, ncard_coe_finset → Xw, InjOn → WT, range_comp → Wi, mem_singleton_iff → VR, mem_iUnion₂ → Vg, singleton_subset_iff → UH, mem_empty_iff_false → UN, mem_setOf_eq → UO, mem_insert_of_mem → U7, image_mono → TE, ncard_union_le → SG, mem_range_self → SH, ncard_image_le → SI, mem_singleton → SO, mk_mem_prod → RO, mem_insert → Rb, image_univ → Rg, univ → Rh, ncard_prod → Rq, mem_Ici → OC, ncard_singleton → OP, mem_insert_iff → OV, finite_range → Ow, image_empty → O0
open QuotientGroup renaming mk' → ZG, mk_surjective → Z1, mk → YC, mk'_surjective → YP, eq_one_iff → Yc, ker_mk' → Yd, mk'_apply → Yh, quotientKerEquivOfSurjective → Xt, eq → W5, mk_pow → VE
open Abelianization renaming of → ZH, lift → YV, ker_of → X4, hom_ext → SN
open Finset renaming mem_filter → ZI, range → ZR, univ → Za, mem_univ → Zd, mem_range → Zz, sum_congr → Z5, sum_le_sum → Z7, sum_const → Yt, mem_coe → Yx, card_univ → Y9, prod_pow_eq_pow_sum → XF, card_image_of_injective → XK, mem_product → XL, card_sdiff_add_card_eq_card → Xd, sum_filter → Xn, card_range → Xo, induction_on → Xz, mem_of_mem_erase → X5, mem_image → X6, mem_sdiff → X7, ne_of_mem_erase → WE, sum_add_distrib → WG, filter_eq_empty_iff → WZ, mem_erase → Wh, card_le_card → Ws, card_eq_sum_card_fiberwise → W9, coe_univ → Vc, range_orderEmbOfFin → Vi, coe_insert → V0, mem_image_of_mem → UB, exists_max_image → UC, mul_prod_erase → UR, card_image_le → Uv, prod_le_prod' → Uw, sum_eq_single → Uz, disjoint_left → U3, card_filter_add_card_filter_not → U4, sum_mul → U5, prod_congr → Tw, sum_insert → Ty, mem_sigma → SJ, coe_image → SM, card_pos → Sb, card_insert_eq_ite → RJ, set_biUnion_insert → RK, card_erase_of_mem → RQ, exists_min_image → Rd, sum_sub_distrib → R5, card_filter_le → R9, card_eq_zero → Pa, filter_congr → Pd, card_biUnion → Pe, finite_toSet → Ph, card_filter → Pz, Ico → P7, mem_insert → OD, card_sigma → OF, card_empty → OL, sum_apply → ON, sum_empty → OT, sum_comm → OX, mul_sum → Ob, mem_Ico → Oe, le_sup → Ot
open CategoryTheory renaming isIsomorphicSetoid → ZM
open Group renaming rank → ZP, IsNilpotent → XP, rank_spec → S5
open QuotientAddGroup renaming mk → ZS, mk_surjective → UZ, eq → O2, lift → O3, mk_zero → O4, mk_add → O5, mk_zsmul → O6
open Submodule renaming span → ZT, subset_span → Z6, span_le → YQ, finrank_sup_add_finrank_inf_eq → Yr, mem_top → XD, mem_map → Xi, zero_mem → X9, mem_bot → WL, mem_inf → WM, mem_map_of_mem → Wl, exists_isCompl → Wn, finrank_add_eq_of_isCompl → Wq, smul_mem → Ve, mem_sup → TQ, map_subtype_top → Se, map_eq_top_iff → S7, mem_sup_left → RM, finrank_le → Rk, map_span → PI, add_mem → PN, neg_mem → PO, map → OM
open List renaming ofFn → ZV, mem_ofFn' → XG, prod_eq_one → WC, map_ofFn → UE, ofFn_succ → TB, prod_cons → RV, ofFn_zero → RW, ofFn_injective → OH, prod_append → Oc, prod_ofFn → O1
open Finite renaming of_surjective → Zl, of_injective → YM, equivFin → WI, of_equiv → Sj
open Subtype renaming ext → Zm, val → Y4
open MonoidHom renaming mem_ker → Zn, flip_apply → YH, comp_apply → Y7, mul_apply → XE, eq_of_eqOn_dense → XU, map_closure → XV, mk' → Wm, mem_range → Uj, one_apply → Uk, fst → Sm, snd → Sz, comap_ker → Rw
open Multiplicative renaming ofAdd → Zo, toAdd → V9
open Function renaming Surjective → Zt, Injective → Zv, Bijective → TA, comp_def → TW
open Fintype renaming card → Zy, card_fin → Z3, card_coe → Wf, card_sigma → TK, sum_sigma → Tj, card_prod → Tm, ofFinite → SF, card_le_of_injective → SU, card_subtype → PH, card_pi → OQ
open IsPGroup renaming of_card → Z9
open Module renaming natCard_eq_pow_finrank → YO, Finite → Yy, finrank → WV, finBasisOfFinrankEq → Wa, finrank_fin_fun → VF
open Fin renaming ext → YU, sum_univ_eq_sum_range → XJ, lt_def → XQ, sum_univ_three → V7, succ_lt_succ_iff → TI, cast → TN, le_def → T8, val → SP, castLE → Rm, sum_univ_castSucc → Py, sum_univ_zero → Od, coe_castSucc → Ou, not_lt_zero → Oz
open Classical renaming choose_spec → Yp, choose → XR, epsilon_spec → RI, epsilon → PS
open Quotient renaming mk → Yq, sound → Sd
open DFunLike renaming coe_injective → Y0
open MulEquiv renaming symm_apply_apply → Y3, toGrpIso → TZ, ofBijective → Ry
open Pi renaming single → Y6, add_apply → Vz, basisFun → UG, single_apply → U8, smul_apply → SD, sub_apply → Sh, basisFun_apply → Ov
open Or renaming inl → XC, inr → XS
open SetLike renaming mem_coe → Xk, coe_injective → WR
open CategoryTheory.InducedCategory renaming isoMk → Xm
open Real renaming rpow_natCast → Xr, rpow_le_rpow_of_exponent_le → VJ, rpow_add → UF, rpow_sub → R6, logb → Oi
open LinearMap renaming ker → WH, mem_ker → WK, add_apply → Wg, smul_apply → Ro, mem_range → R7, range → P9, mk₂ → OO
open LinearEquiv renaming finrank_map_eq → VZ, range → Rz
open Prod renaming fst → Vd, ext → Vv, mk → SK, snd → P5
open AddCommGroup renaming zmodModule → Vh
open Iff renaming rfl → Vr
open SubgroupClass renaming coe_pow → V6
open Equiv renaming symm_apply_apply → UQ, range_eq_univ → TJ, ofBijective → T9, apply_symm_apply → R8
open And renaming intro → TY
open Subgroup.Normal renaming conj_mem → Tn
open Nat.Prime renaming coprime_iff_not_dvd → Tu
open Module.Free renaming of_divisionRing → Tv
open AddSubgroup renaming toZModSubmodule → Tx
open Set.Finite renaming mem_toFinset → S8
open Subgroup.NormalizerCondition renaming normal_of_coatom → RP
open OneMemClass renaming coe_one → RZ
open Composition renaming blocks → Ri
open AddMonoidHom renaming mk' → R4
open ZMod renaming natCast_zmod_val → PZ
open Sigma renaming mk → Pq
open RingHom renaming id_apply → OI
open Matrix renaming mulVec_add → OJ
open Int renaming emod_lt_of_pos → OU, emod_nonneg → Oy
alias YB:=le_sup_right
alias YJ:=le_rfl
alias YN:=map_mul
alias Yf:=map_commutatorElement
alias Yo:=eq_top_iff
alias Y8:=pow_pos
alias XB:=pow_zero
alias XX:=pow_add
alias X8:=pow_succ
alias WA:=map_inv
alias WO:=map_one
alias WP:=pow_mul
alias Wb:=commutator_def
alias Wd:=mul_right_cancel
alias Wr:=le_sup_left
alias Wt:=zpow_natCast
alias W0:=le_trans
alias W6:=one_mul
alias VG:=le_of_eq
alias Vf:=pow_succ'
alias Vq:=lt_of_le_of_lt
alias UA:=lt_trichotomy
alias Ud:=mul_one
alias Um:=lt_irrefl
alias Uq:=mul_assoc
alias U6:=lt_trans
alias TD:=eq_inv_of_mul_eq_one_left
alias TU:=finrank_top
alias TV:=le_refl
alias Tz:=zpow_mul
alias T7:=pow_card_eq_one'
alias Sa:=sup_le_sup_left
alias RA:=mul_inv_eq_one
alias RB:=pow_ne_zero
alias RD:=inv_mul_cancel_right
alias Rr:=map_list_prod
alias Ru:=coe_basisOfTopLeSpanOfCardEqFinrank
alias OY:=mul_pow
alias Oj:=zpow_add
alias Ol:=zpow_mem
alias Om:=inv_mul_cancel
alias Oo:=top_sup_eq
alias Oq:=add_dotProduct
alias Ox:=mul_le_mul_of_nonneg_left
namespace OMA.SimsLite
universe u v
section NF
variable {G:Type u} [Group G] {H:Type v} [Group H]
def nf:List G→(ℕ→ℕ)→G
  | [],_=>1
  | b::l,e=>nf l (λk=>e (k+1))*b^(e 0)
@[simp] lemma afK (e:ℕ→ℕ):nf ([]:List G) e=1:=rfl
@[simp] lemma afH (b:G) (l:List G) (e:ℕ→ℕ):nf (b::l) e=nf l (λk=>e (k+1))*b^(e 0):=rfl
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
lemma L9 (n:ℕ):lcs D (n+1)=⁅(⊤:Subgroup D),lcs D n⁆:=by rw[lcs_succ,S9]
lemma bC {a b:ℕ} (h:a≤b):lcs D b≤lcs D a:=Subgroup.lowerCentralSeries_antitone (⊤:Subgroup D) h
lemma a9 {n:ℕ} {x:D} (hx:x∈lcs D n) (g:D):⁅x,g⁆∈lcs D (n+1):=by rw[lcs_succ];exact Zu hx (ZQ g)
lemma bF {n:ℕ} (g:D) {x:D} (hx:x∈lcs D n):⁅g,x⁆∈lcs D (n+1):=by rw[L9];exact Zu (ZQ g) hx
def zn (N:Subgroup D) [N.Normal] (x:D):Subgroup D where
  carrier :={g | ⁅x,g⁆∈N}
  one_mem':=by
    show ⁅x,(1:D)⁆∈N
    rw[commutatorElement_one_right];exact N.one_mem
  mul_mem':=by
    intro g h hg hh
    show ⁅x,g*h⁆∈N
    have e:⁅x,g*h⁆=⁅x,g⁆*(g*⁅x,h⁆*g⁻¹):=(by simp only[commutatorElement_def];group);rw[e];exact N.mul_mem hg (‹N.Normal›.conj_mem _ hh g)
  inv_mem':=by
    intro g hg
    show ⁅x,g⁻¹⁆∈N
    have e:⁅x,g⁻¹⁆=g⁻¹*⁅x,g⁆⁻¹*g⁻¹⁻¹:=(by simp only[commutatorElement_def];group);rw[e];exact ‹N.Normal›.conj_mem _ (N.inv_mem hg) g⁻¹
lemma m9 {N:Subgroup D} [N.Normal] {x g:D}:g∈zn N x↔⁅x,g⁆∈N:=Vr
lemma cO {N:Subgroup D} {x g:D} (h:⁅x,g⁆∈N):⁅g,x⁆∈N:=by rw[← commutatorElement_inv];exact N.inv_mem h
lemma i9 {N:Subgroup D} [N.Normal] {A B:Set D} (h:∀ a∈A,∀ b∈B,⁅a,b⁆∈N):⁅ZA A,ZA B⁆≤N:=by have hB:∀ a∈A,ZA B≤zn N a:=(λa ha=> (ZE (zn N a)).mpr λb hb=>h a ha b hb);rw[YD];intro x hx y hy;have hA:ZA A≤zn N y:=(ZE (zn N y)).mpr (λa ha=>cO (hB a ha hy));exact cO (hA hx)
lemma eo {K:Subgroup D} {n:ℕ} (h1:lcs D (n+1)≤K) (h2:K≤lcs D n):
    K.Normal:=by
 constructor
 intro k hk g
 have e:g*k*g⁻¹=⁅g,k⁆*k:=by simp only[commutatorElement_def];group
 rw[e]
 exact K.mul_mem (h1 (bF g (h2 hk))) hk
lemma rP {K:Subgroup D} (h1:lcs D 1≤K):K.Normal:=eo (n:=0) h1 le_top
lemma uZ (N:Subgroup D) [N.Normal] {A B C:Subgroup D} (h1:⁅⁅B,C⁆,A⁆≤N) (h2:⁅⁅C,A⁆,B⁆≤N):⁅⁅A,B⁆,C⁆≤N:=by
 have key:∀ X Y Z:Subgroup D,⁅⁅X,Y⁆,Z⁆≤N↔
     ⁅⁅X.map (ZG N),Y.map (ZG N)⁆,
       Z.map (ZG N)⁆=⊥:=by
  intro X Y Z
  rw[← RG, ← RG,Subgroup.map_eq_bot_iff,Yd]
 rw[key]at h1 h2⊢;exact Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2
lemma zW:∀ (b a:ℕ),⁅lcs D a,lcs D b⁆≤lcs D (a+b+1)
  | 0,a=>by rw[lcs_zero, ← lcs_succ]
  | b+1,a=>by rw[lcs_succ b,S9];have h1:⁅⁅(⊤:Subgroup D),lcs D a⁆,lcs D b⁆≤lcs D (a+(b+1)+1):=(by rw[← L9];have:=zW b (a+1);rwa[show a+1+b+1=a+(b+1)+1 by omega]at this);have h2:⁅⁅lcs D a,lcs D b⁆,(⊤:Subgroup D)⁆≤lcs D (a+(b+1)+1):=(by rw[show a+(b+1)+1=a+b+1+1 by omega,lcs_succ];exact XI (zW b a) YJ);exact uZ _ h1 h2
lemma d8 {a b:ℕ} {x y:D} (hx:x∈lcs D a) (hy:y∈lcs D b):⁅x,y⁆∈lcs D (a+b+1):=zW b a (Zu hx hy)
lemma jQ (x y z:D):⁅x,y *z⁆=⁅x,y⁆*⁅y,⁅x,z⁆⁆*⁅x,z⁆:=by simp only[commutatorElement_def];group
lemma g8 (x y z:D):⁅y *z,x⁆=⁅y,⁅z,x⁆⁆*⁅z,x⁆*⁅y,x⁆:=by simp only[commutatorElement_def];group
lemma x8 {W:Subgroup D} (hW:lcs D 2≤W) {x y z:D} (hxz:⁅x,z⁆∈W):⁅x,y *z⁆∈W↔⁅x,y⁆∈W:=by have h3:⁅y,⁅x,z⁆⁆∈W:=hW (bF y (bF (n:=0) x (ZQ z)));rw[jQ,VN W hxz,VN W h3]
lemma Aw {W:Subgroup D} (hW:lcs D 2≤W) {x y z:D} (hyx:⁅y,x⁆∈W):⁅y *z,x⁆∈W↔⁅z,x⁆∈W:=by have h3:⁅y,⁅z,x⁆⁆∈W:=hW (bF y (bF (n:=0) z (ZQ x)));rw[g8,VN W hyx,Subgroup.mul_mem_cancel_left W h3]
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
noncomputable def Shape.aaH (s:Shape m):ℕ:=ZB {i:Fin m//(s.cidx i).isSome}
structure Shape.Valid (s:Shape m):Prop where
  mono:∀ i j:Fin m,i≤j→s.lv i≤ s.lv j
  free:∀ i,s.df i=none→s.lv i=0
  pow:∀ i,s.df i=some none→∃ h:0< i.val,s.lv ⟨i.val - 1,Vq (Ra _ _) i.isLt⟩=s.lv i∧(s.lv i=1→s.st i=s.st ⟨i.val - 1,Vq (Ra _ _) i.isLt⟩)
  comm:∀ i a b,s.df i=some (some (a,b))→a< i∧b< i∧(s.cidx b).isSome∧s.lv i=s.lv a+1∧(s.lv i=1→∃ ka kb:Fin m,s.cidx a=some ka∧s.cidx b=some kb∧ka<kb∧kb.val=s.st i)
  core:∀ i (k:Fin m),s.cidx i=some k→s.df i=none∧k.val<s.aaH
  afE:∀ i j (k:Fin m),s.cidx i=some k→s.cidx j=some k→i=j
  steps:∀ β,1≤β→β<s.aaH→∃ i,s.lv i=1∧s.st i=β
  aeu:∀ i,s.lv i=1→1≤ s.st i∧s.st i<s.aaH
def Shape.aeF (s:Shape m):Fin 4×Fin m×Fin m×Fin m→Prop
  | (κ,i,k,j)=>
    (κ.val=0∧k=i∧i<j)∨
    (κ.val=1∧s.lv i=0∧s.lv k=0∧i<k∧1≤ s.lv j)∨
    (κ.val=2∧s.lv i=1∧(∃ c:Fin m,s.cidx k=some c∧c.val≤ s.st i)∧2≤ s.lv j)∨
    (κ.val=3∧2≤ s.lv i∧(s.cidx k).isSome∧s.lv i+1≤ s.lv j)
def Shape.Idx (s:Shape m):Type:={q:Fin 4×Fin m×Fin m×Fin m//s.aeF q}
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
abbrev i7 (E:ℕ→ Set D) (l:ℕ):Subgroup D:=ZA (E l)⊔lcs D (l+1)
lemma jK {E:ℕ→ Set D} {l:ℕ} {x:D} (h:x∈lcs D (l+1)):x∈i7 E l:=ZO h
lemma ac7 {E:ℕ→ Set D} (Kq:∀ w,1≤w→ZA (E w)≤lcs D w) {l:ℕ} (hl:1≤l):i7 E l≤lcs D l:=sup_le (Kq l hl) (bC (Xb l))
lemma QV {E:ℕ→ Set D} (Kq:∀ w,1≤w→ZA (E w)≤lcs D w) {l:ℕ} (hl:1≤l):(i7 E l).Normal:=eo (n:=l) YB (ac7 Kq hl)
lemma kP {N:Subgroup D} [N.Normal] {S:Set D} {L:Subgroup D} {g:D} (hS:∀ x∈S,⁅x,g⁆∈N) (hL:∀ x∈L,⁅x,g⁆∈N):∀ x∈ZA S⊔L,⁅x,g⁆∈N:=by have cT:ZA S⊔L≤zn N g:=sup_le ((ZE (zn N g)).mpr λy hy=>m9.mpr (cO (hS y hy))) (λy hy=>m9.mpr (cO (hL y hy)));intro x hx;exact cO (m9.mp (cT hx))
lemma t9 {N:Subgroup D} [N.Normal] {S:Set D} {L:Subgroup D} {x:D} (hS:∀ g∈S,⁅x,g⁆∈N) (hL:∀ g∈L,⁅x,g⁆∈N):∀ g∈ZA S⊔L,⁅x,g⁆∈N:=λg hg=>cO (kP (N:=N) (S:=S) (L:=L) (g:=x) (λy hy=>cO (hS y hy)) (λy hy=>cO (hL y hy)) g hg)
lemma s4 {N:Subgroup D} [N.Normal] {K:Subgroup D} {S:Set D} (h:∀ x∈K,∀ s∈S,⁅x,s⁆∈N):⁅K,ZA S⁆≤N:=by have h':=i9 (N:=N) (A:=(K:Set D)) (B:=S) (λx hx s hs=>h x (Xk.mp hx) s hs);rwa[Ur]at h'
lemma uj (N K K':Subgroup D) [N.Normal] [K.Normal] [K'.Normal] {a b c:D} (hbc:⁅b,c⁆∈K) (hKa:∀ z∈K,⁅z,a⁆∈N) (hca:⁅c,a⁆∈K') (aev:∀ z∈K',⁅z,b⁆∈N):⁅⁅a,b⁆,c⁆∈N:=by have hBC:⁅ZA ({b}:Set D),ZA ({c}:Set D)⁆≤K:=i9 λx hx y hy=>(by rw[VR]at hx hy;rw[hx,hy];exact hbc);have hCA:⁅ZA ({c}:Set D),ZA ({a}:Set D)⁆≤K':=i9 λx hx y hy=>(by rw[VR]at hx hy;rw[hx,hy];exact hca);have h1:⁅⁅ZA ({b}:Set D),ZA ({c}:Set D)⁆,ZA ({a}:Set D)⁆≤N:=(XI hBC YJ).trans (s4 λz hz s hs=>by rw[VR]at hs;rw[hs];exact hKa z hz);have h2:⁅⁅ZA ({c}:Set D),ZA ({a}:Set D)⁆,ZA ({b}:Set D)⁆≤N:=(XI hCA YJ).trans (s4 λz hz s hs=>by rw[VR]at hs;rw[hs];exact aev z hz);have h3:=uZ N h1 h2;exact h3 (Zu (Zu (ZD (SO a)) (ZD (SO b))) (ZD (SO c)))
lemma Nr (t:ℕ) (u:ℕ→D) (P:Set (ℕ×ℕ)) (E:ℕ→ Set D) (F5:E 1=(λab:ℕ×ℕ=> ⁅u ab.1,u ab.2⁆) '' P) (lY:∀ w,1≤w→∀ x∈E (w+1),∃ y∈ZA (E w),∃ b<t,x =⁅y,u b⁆):∀ w,1≤w→ZA (E w)≤lcs D w:=by
  intro w hw
  induction w,hw using Sl with
  | base=>refine (ZE (lcs D 1)).mpr ?_;intro x hx;rw[F5]at hx;obtain ⟨ab, -,rfl⟩:=hx;exact a9 (n:=0) (ZQ (u ab.1)) (u ab.2)
  | succ w hw ih=>refine (ZE (lcs D (w+1))).mpr ?_;intro x hx;obtain ⟨y,hy,b, -,rfl⟩:=lY w hw x hx;exact a9 (ih hy) (u b)
lemma LY (t:ℕ) (u:ℕ→D) (H1:Set D) (P:Set (ℕ×ℕ)) (E:ℕ→ Set D) (hP:∀ ab∈P,ab.1<ab.2∧ab.2<t) (F5:E 1=(λab:ℕ×ℕ=> ⁅u ab.1,u ab.2⁆) '' P) (lY:∀ w,1≤w→∀ x∈E (w+1),∃ y∈ZA (E w),∃ b<t,x =⁅y,u b⁆) (Bk:ZA H1⊔lcs D 1=⊤) (hH1:∀ x∈H1,∀ y∈H1,⁅x,y⁆∈ZA (E 1)⊔lcs D 2) (hH2:∀ ab∈P,∀ k≤ab.2,⁅⁅u ab.1,u ab.2⁆,u k⁆∈ZA (E 2)⊔lcs D 3) (hH3:∀ w,2≤w→∀ x∈E w,∀ k<t,⁅x,u k⁆∈ZA (E (w+1))⊔lcs D (w+2)):∀ w,1≤w→lcs D w≤ZA (E w)⊔lcs D (w+1):=by
  have Kq:=Nr t u P E F5 lY
  have FJ:∀ l,1≤l→(i7 E l).Normal:=λl hl=>QV Kq hl
  have l8:∀ a b:D,⁅a,b⁆∈lcs D 1:=(λa b=>a9 (n:=0) (ZQ a) b);have hg:∀ g:D,g∈ZA H1⊔lcs D 1:=λg=>(by rw[Bk];exact ZQ g);have CR:lcs D 1≤ i7 E 1:=by have:=FJ 1 YJ;rw[show lcs D 1=⁅(⊤:Subgroup D),⊤⁆ from lcs_succ 0,YD];intro x _ g _;refine kP ?_ ?_ x (hg x);(· intro y hy;refine t9 ?_ ?_ g (hg g);(· intro h hh;exact hH1 y hy h hh);· intro h hh;exact jK (bF y hh));· intro y hy;exact jK (a9 hy g)
  have hB1:∀ k,k<t→∀ x∈i7 E 1,⁅x,u k⁆∈i7 E 2:=by
   have:=FJ 1 YJ;have:=FJ 2 (by omega);intro k;induction k using UL with
   | _ k ih=>
     intro hk
     refine kP ?_ ?_
     · intro z hz;rw[F5]at hz;obtain ⟨ab,hab,rfl⟩:=hz;obtain ⟨afo,adv⟩:=hP ab hab
       show ⁅⁅u ab.1,u ab.2⁆,u k⁆∈i7 E 2
       by_cases hkb:k≤ab.2;(· exact hH2 ab hab k hkb);· exact uj (i7 E 2) (i7 E 1) (i7 E 1) (a:=u ab.1) (b:=u ab.2) (c:=u k) (CR (l8 _ _)) (ih ab.1 (by omega) (by omega)) (CR (l8 _ _)) (ih ab.2 (by omega) (by omega))
     · intro z hz;exact jK (a9 hz (u k))
  have hB:∀ l,1≤l→∀ k,k<t→∀ x∈i7 E l,⁅x,u k⁆∈i7 E (l+1):=(by intro l hl k hk;rcases XZ l 2 with (h | h);(· have Kb:l=1:=(by omega);subst Kb;exact hB1 k hk);· have:=FJ (l+1) (by omega);refine kP ?_ ?_;(· intro z hz;exact hH3 l h z hz k hk);· intro z hz;exact jK (a9 hz (u k)));have adN:∀ l,1≤l→(∀ x∈E l,∀ h∈H1,⁅x,h⁆∈i7 E (l+1))→∀ x∈i7 E l,∀ g:D,⁅x,g⁆∈i7 E (l+1):=by intro l hl d6 x hx g;have:=FJ (l+1) (by omega);refine kP ?_ ?_ x hx;(· intro y hy;refine t9 ?_ ?_ g (hg g);(· intro h hh;exact d6 y hy h hh);· intro h hh;exact jK (d8 (Kq l hl (ZD hy)) hh));· intro y hy;exact jK (a9 hy g)
  have hA:∀ l,1≤l→∀ x∈i7 E l,∀ g:D,⁅x,g⁆∈i7 E (l+1):=by
   intro l hl
   induction l,hl using Sl with
   | base=>refine adN 1 YJ ?_;have:=FJ 1 YJ;have:=FJ 2 (by omega);intro x hx h _;rw[F5]at hx;obtain ⟨ab,hab,rfl⟩:=hx;obtain ⟨afo,adv⟩:=hP ab hab;exact uj (i7 E 2) (i7 E 1) (i7 E 1) (a:=u ab.1) (b:=u ab.2) (c:=h) (CR (l8 _ _)) (hB 1 YJ ab.1 (by omega)) (CR (l8 _ _)) (hB 1 YJ ab.2 adv)
   | succ j hj ih=>refine adN (j+1) (by omega) ?_;have:=FJ 1 YJ;have:=FJ (j+1) (by omega);have:=FJ (j+1+1) (by omega);intro x hx h _;obtain ⟨y,hy,bi,hbi,rfl⟩:=lY j hj x hx;have hyM:y∈i7 E j:=ZL hy;have hyl:y∈lcs D j:=Kq j hj hy;have h5b:∀ z∈i7 E 1,⁅z,y⁆∈i7 E (j+1+1):=(by refine kP ?_ ?_;(· intro z hz;rw[F5]at hz;obtain ⟨cd,hcd,rfl⟩:=hz;obtain ⟨af0,adX⟩:=hP cd hcd;exact uj (i7 E (j+1+1)) (i7 E (j+1)) (i7 E (j+1)) (a:=u cd.1) (b:=u cd.2) (c:=y) (cO (hB j hj cd.2 adX y hyM)) (hB (j+1) (by omega) cd.1 (by omega)) (hB j hj cd.1 (by omega) y hyM) (hB (j+1) (by omega) cd.2 adX));· intro z hz;exact jK (bC (by omega) (d8 hz hyl)));exact uj (i7 E (j+1+1)) (i7 E 1) (i7 E (j+1)) (a:=y) (b:=u bi) (c:=h) (CR (l8 _ _)) h5b (cO (ih y hyM h)) (hB (j+1) (by omega) bi hbi)
  have B5:∀ l,1≤l→lcs D l≤ i7 E l:=by
   intro l hl
   induction l,hl using Sl with
   | base=>exact CR
   | succ j hj ih=>rw[lcs_succ,YD];intro x hx g _;exact hA j hj x (ih hx) g
  exact B5
lemma KT (t:ℕ) (u:ℕ→D) (H1:Set D) (P:Set (ℕ×ℕ)) (E:ℕ→ Set D) (hP:∀ ab∈P,ab.1<ab.2∧ab.2<t) (F5:E 1=(λab:ℕ×ℕ=> ⁅u ab.1,u ab.2⁆) '' P) (lY:∀ w,1≤w→∀ x∈E (w+1),∃ y∈ZA (E w),∃ b<t,x =⁅y,u b⁆) (Bk:ZA H1⊔lcs D 1=⊤) (hH1:∀ x∈H1,∀ y∈H1,⁅x,y⁆∈ZA (E 1)⊔lcs D 2) (hH2:∀ ab∈P,∀ k≤ab.2,⁅⁅u ab.1,u ab.2⁆,u k⁆∈ZA (E 2)⊔lcs D 3) (hH3:∀ w,2≤w→∀ x∈E w,∀ k<t,⁅x,u k⁆∈ZA (E (w+1))⊔lcs D (w+2)) (N:ℕ) (hN:lcs D N=⊥):∀ w,1≤w→lcs D w≤ZA (⋃ v∈Set.Ici w,E v):=by
  have hL:=LY t u H1 P E hP F5 lY Bk hH1 hH2 hH3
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
     · exact ZW (Set.subset_biUnion_of_mem (u:=E) (OC.mpr YJ))
     · refine ZW (Set.biUnion_subset_biUnion_left ?_);intro v hv;rw[OC]at hv⊢;omega
  intro w hw;exact key N w hw (by omega)
end Lie
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section StrictStmt
variable {G:Type u} [Group G]
def Wk (u:ℕ→G) (k:ℕ):Subgroup G:=ZA {x | ∃ a b,a<b∧b<k∧x =⁅u a,u b⁆}⊔lcs G 2
def FN (u:ℕ→G) (t:ℕ):Prop:=∀ k,2≤k→k≤t→ Wk u (k - 1)≠Wk u k
lemma FN.tq {u:ℕ→G} {t:ℕ} (h:FN u t) {k:ℕ} (hk:1≤k) (rE:k+1≤t):Wk u k≠Wk u (k+1):=by have:=h (k+1) (by omega) rE;rw[Xh]at this;exact this
end StrictStmt
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section RigidityAux
lemma Lr {m:ℕ} {C:Fin m→Prop} (h:∀ i:Fin m,(∀ j:Fin m,j.val< i.val→ C j)→ C i):∀ i,C i:=by
 have key:∀ n,∀ i:Fin m,i.val=n→ C i:=by
  intro n;induction n using UL with
  | _ n ih=>
    intro i hi
    exact h i (λj hj=>ih j.val (by omega) j rfl)
 exact λi=>key _ i rfl
variable {D:Type u} [Group D]
end RigidityAux
section Diag
variable {G G':Type u} [Group G] [Group G'] {m:ℕ}
abbrev diagSub (X:Fin m→G) (X':Fin m→G'):Subgroup (G×G'):=ZA (ZF λi=> (X i,X' i))
def jF (X:Fin m→G) (X':Fin m→G') (i:Fin m):diagSub X X':=⟨(X i,X' i),ZD ⟨i,rfl⟩⟩
def qO (X:Fin m→G) (X':Fin m→G'):diagSub X X'→*G:=(Sm G G').comp (diagSub X X').subtype
def qI (X:Fin m→G) (X':Fin m→G'):diagSub X X'→*G':=(Sz G G').comp (diagSub X X').subtype
lemma pH (X:Fin m→G) (X':Fin m→G') (i:Fin m):qO X X' (jF X X' i)=X i:=rfl
lemma pQ (X:Fin m→G) (X':Fin m→G') (i:Fin m):qI X X' (jF X X' i)=X' i:=rfl
lemma Qz (X:Fin m→G) (X':Fin m→G') {x y:diagSub X X'} (h1:qO X X' x =qO X X' y) (h2:qI X X' x =qI X X' y):x =y:=Zm (Vv h1 h2)
lemma Ja (X:Fin m→G) (X':Fin m→G'):ZA (ZF (jF X X'))=⊤:=by have afa:ZF (jF X X')=((↑):diagSub X X'→G×G') ⁻¹' (ZF λi=> (X i,X' i)):=(by ext x;constructor;(· rintro ⟨i,rfl⟩;exact Set.mem_preimage.mpr ⟨i,rfl⟩);· rintro ⟨i,hi⟩;exact ⟨i,Zm hi⟩);rw[afa];exact Subgroup.closure_closure_coe_preimage
lemma Nw (X:Fin m→G) (X':Fin m→G') (hX:ZA (ZF X)=⊤):Zt (qO X X'):=by intro y;have hy:y∈(diagSub X X').map (Sm G G'):=(by rw[XV, ← Wi];have hr :(⇑(Sm G G')∘λi=> (X i,X' i))=X:=rfl;rw[hr,hX];exact ZQ y);obtain ⟨z,hz,rfl⟩:=Zp.mp hy;exact ⟨⟨z,hz⟩,rfl⟩
lemma Nv (X:Fin m→G) (X':Fin m→G') (hX:ZA (ZF X')=⊤):Zt (qI X X'):=by intro y;have hy:y∈(diagSub X X').map (Sz G G'):=(by rw[XV, ← Wi];have hr :(⇑(Sz G G')∘λi=> (X i,X' i))=X':=rfl;rw[hr,hX];exact ZQ y);obtain ⟨z,hz,rfl⟩:=Zp.mp hy;exact ⟨⟨z,hz⟩,rfl⟩
end Diag
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section CoreFlag
variable {G:Type u} [Group G]
def d5 (N:Subgroup G) (u:ℕ→G) (k:ℕ):Subgroup G:=ZA {x | ∃ a b,a<b∧b<k∧x =⁅u a,u b⁆}⊔N
def cW (N:Subgroup G) (u:ℕ→G) (t:ℕ):Prop:=∀ k,2≤k→k≤t→d5 N u (k - 1)≠d5 N u k
lemma kQ (N:Subgroup G) (u:ℕ→G) (k:ℕ):N≤d5 N u k:=by unfold d5;exact YB
lemma gO (N:Subgroup G) (u:ℕ→G) {a b k:ℕ} (hab:a<b) (pJ:b<k):⁅u a,u b⁆∈d5 N u k:=by unfold d5;exact ZL (ZD ⟨a,b,hab,pJ,rfl⟩)
lemma rT (N:Subgroup G) {u:ℕ→G} {k:ℕ} {H:Subgroup G} (h3:N≤H) (h:∀ a b,a<b→ b<k→⁅u a,u b⁆∈H):d5 N u k≤H:=by unfold d5;refine sup_le ?_ h3;rw[ZE];rintro _ ⟨a,b,hab,pJ,rfl⟩;exact h a b hab pJ
lemma B9 (N:Subgroup G) (u:ℕ→G) {k l:ℕ} (hkl:k≤l):d5 N u k≤d5 N u l:=rT N (kQ N u l) λa b hab pJ=>gO N u hab (by omega)
lemma s8 (N:Subgroup G) (Eb:N≤lcs G 1) (u:ℕ→G) (k:ℕ):d5 N u k≤lcs G 1:=rT N Eb λa b _ _=>a9 (n:=0) (ZQ (u a)) (u b)
lemma aaG (N:Subgroup G) (Jw:lcs G 2≤N) (Eb:N≤lcs G 1) (u:ℕ→G) (k:ℕ):(d5 N u k).Normal:=eo (n:=1) (Jw.trans (kQ N u k)) (s8 N Eb u k)
lemma D8 (N:Subgroup G) {u v:ℕ→G} {k:ℕ} (h:∀ i<k,u i=v i):d5 N u k≤d5 N v k:=rT N (kQ N v k) λa b hab pJ=>by rw[h a (by omega),h b pJ];exact gO N v hab pJ
lemma Mo (N:Subgroup G) {u v:ℕ→G} {k:ℕ} (h:∀ i<k,u i=v i):d5 N u k=d5 N v k:=le_antisymm (D8 N h) (D8 N λi hi=> (h i hi).symm)
lemma zK (N:Subgroup G) {u:ℕ→G} {k:ℕ} (h:∀ a<k,⁅u a,u k⁆∈d5 N u k):d5 N u (k+1)≤d5 N u k:=by refine rT N (kQ N u k) ?_;intro a b hab pJ;by_cases hb:b<k;(· exact gO N u hab hb);· rw[show b=k by omega];exact h a (by omega)
lemma w6 (N:Subgroup G) {u:ℕ→G} {k:ℕ} (h:d5 N u k≠d5 N u (k+1)):∃ a<k,⁅u a,u k⁆∉d5 N u k:=by by_contra hc;apply h;refine le_antisymm (B9 N u (show k≤k+1 by omega)) (zK N ?_);intro a ha;by_contra hn;exact hc ⟨a,ha,hn⟩
lemma QX (N:Subgroup G) (v:ℕ→G) (t:ℕ):d5 N v t≤⁅ZA (v '' ZJ t),ZA (v '' ZJ t)⁆⊔N:=rT N YB λa b hab hbt=>ZL (Zu (ZD ⟨a,Y5.mpr (by omega),rfl⟩) (ZD ⟨b,Y5.mpr hbt,rfl⟩))
lemma q7 (N:Subgroup G) {u:ℕ→G} {t:ℕ} (h:∀ k,1≤k→k+1≤t→d5 N u k≠d5 N u (k+1)):cW N u t:=by
 intro k hk rE
 obtain ⟨j,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
 rw[Xh];exact h j (by omega) rE
lemma cW.tq {N:Subgroup G} {u:ℕ→G} {t:ℕ} (h:cW N u t) {k:ℕ} (hk:1≤k) (rE:k+1≤t):d5 N u k≠d5 N u (k+1):=by have:=h (k+1) (by omega) rE;rw[Xh]at this;exact this
lemma FH (N:Subgroup G) (u:ℕ→G):cW N u 0:=by intro k hk rE;omega
lemma qo {A B:Subgroup G} {z:G} (hB:z∈B) (hA:z∉A):A≠B:=by rintro rfl;exact hA hB
lemma QS (N:Subgroup G) {u:ℕ→G} {x y:G} (e0:u 0=x) (e1:u 1=y) (Bh:⁅x,y⁆∉N):cW N u 2:=by
 apply q7;intro k hk rE;rw[show k=1 by omega]
 have hm:⁅u 0,u 1⁆∈d5 N u (1+1):=gO N u (by norm_num) (by norm_num)
 have h1:d5 N u 1≤N:=rT N YJ λa b hab hb=>(by exfalso;omega);rw[e0,e1]at hm;exact qo hm λh=>Bh (h1 h)
lemma K6 (N:Subgroup G) {u u':ℕ→G} {t a:ℕ} {v:G} (hu:cW N u t) (ha:a<t) (e1:∀ i<t,u' i=u i) (e2:u' t=v) (hv:⁅u a,v⁆∉d5 N u t):cW N u' (t+1):=by
 have hW:∀ k≤t,d5 N u' k=d5 N u k:=(λk hk=>Mo N λi hi=>e1 i (by omega));apply q7;intro k hk rE;rcases XZ k t with (aeW | aeW);· rw[hW k (by omega),hW (k+1) (by omega)];exact hu.tq hk (by omega)
 · rw[show k=t by omega,hW t YJ]
   have hm:⁅u' a,u' t⁆∈d5 N u' (t+1):=gO N u' ha (by omega)
   rw[e1 a ha,e2]at hm;exact qo hm hv
lemma G7 (N:Subgroup G) {u u':ℕ→G} {s:ℕ} {w y:G} (hu:cW N u (s+1)) (hcw:∀ a<s,⁅u a,w⁆∈d5 N u (s+1)) (e1:∀ i<s,u' i=u i) (e2:u' s=w) (e3:u' (s+1)=y) (F3:∃ a<s,⁅u a,w⁆∉d5 N u s) (Kz:⁅w,y⁆∉d5 N u (s+1)):cW N u' (s+1+1):=by
 have hW:∀ k≤ s,d5 N u' k=d5 N u k:=(λk hk=>Mo N λi hi=>e1 i (by omega));have cT:d5 N u' (s+1)≤d5 N u (s+1):=(by refine rT N (kQ N u (s+1)) ?_;intro a b hab hb;by_cases Mb:b<s;(· rw[e1 a (by omega),e1 b Mb];exact gO N u hab (by omega));· rw[show b=s by omega,e1 a (by omega),e2];exact hcw a (by omega));apply q7;intro k hk rE;by_cases CS:k<s;· rw[hW k (by omega),hW (k+1) (by omega)];exact hu.tq hk (by omega)
 · by_cases kW:k=s
   · rw[kW];obtain ⟨a,ha,w5⟩:=F3
     have hm:⁅u' a,u' s⁆∈d5 N u' (s+1):=gO N u' ha (by omega)
     rw[e1 a ha,e2]at hm;rw[hW s YJ];exact qo hm w5
   · rw[show k=s+1 by omega];have hm:⁅u' s,u' (s+1)⁆∈d5 N u' (s+1+1):=gO N u' (by omega) (by omega);rw[e2,e3]at hm;exact qo hm λh=>Kz (cT h)
lemma Az (N:Subgroup G) (hN:lcs G 2≤N) {H:Subgroup G} {u:ℕ→G} {t:ℕ} (ht:2≤t) (hu:cW N u t) (Eo:∀ i<t,u i∈H) {x y:G} (hx:x∈H) (hy:y∈H) (Bh:⁅x,y⁆∉d5 N u t):∃ u':ℕ→G,cW N u' (t+1)∧∀ i<t+1,u' i∈H:=by
 by_cases hc:∃ a<t,∃ v∈H,⁅u a,v⁆∉d5 N u t
 · obtain ⟨a,ha,v,hv,hav⟩:=hc;refine ⟨λi=>if i<t then u i else v,?_,?_⟩;(· refine K6 N (u':=λi=>if i<t then u i else v) hu ha ?_ ?_ hav;(· intro i hi;exact if_pos hi);· show (if t<t then u t else v)=v;exact if_neg (Um t));· intro i hi;show (if i<t then u i else v)∈H;by_cases h:i<t;(· rw[if_pos h];exact Eo i h);· rw[if_neg h];exact hv
 · have hc':∀ a<t,∀ v∈H,⁅u a,v⁆∈d5 N u t:=λa ha v hv=>by by_contra hn;exact hc ⟨a,ha,v,hv,hn⟩
   obtain ⟨s,rfl⟩:∃ s,t=s+1:=⟨t - 1,by omega⟩
   obtain ⟨a0,Np,ab1⟩:=w6 N (hu.tq (k:=s) (by omega) YJ)
   have hw:∃ w∈H,(∃ a<s,⁅u a,w⁆∉d5 N u s)∧⁅w,y⁆∉d5 N u (s+1):=by
    by_cases pO:∃ a<s,⁅u a,x⁆∉d5 N u s
    (· exact ⟨x,hx,pO,Bh⟩);· refine ⟨u s*x,H.mul_mem (Eo s (by omega)) hx,⟨a0,Np,?_⟩,?_⟩;(· have hax:⁅u a0,x⁆∈d5 N u s:=(by by_contra hn;exact pO ⟨a0,Np,hn⟩);rw[x8 (hN.trans (kQ N u s)) hax];exact ab1);· rw[Aw (hN.trans (kQ N u (s+1))) (hc' s (by omega) y hy)];exact Bh
   obtain ⟨w,hwH,F3,Kz⟩:=hw;refine ⟨λi=>if i<s then u i else if i=s then w else y,?_,?_⟩;(· refine G7 N (u':=λi=>if i<s then u i else if i=s then w else y) hu (λa ha=>hc' a (by omega) w hwH) ?_ ?_ ?_ F3 Kz;(· intro i hi;exact if_pos hi);(· show (if s<s then u s else if s=s then w else y)=w;rw[if_neg (Um s),if_pos rfl]);· show (if s+1<s then u (s+1) else if s+1=s then w else y)=y;rw[if_neg (show ¬ (s+1<s) by omega),if_neg (show ¬ (s+1=s) by omega)]);· intro i hi;show (if i<s then u i else if i=s then w else y)∈H;by_cases h1:i<s;(· rw[if_pos h1];exact Eo i (by omega));· rw[if_neg h1];by_cases h2:i=s;(· rw[if_pos h2];exact hwH);· rw[if_neg h2];exact hy
lemma C5 (N M:Subgroup G) (Jw:lcs G 2≤N) (Eb:N≤lcs G 1) (hMN:∀ g m:G,m∈M→⁅g,m⁆∈N) (u:ℕ→G) (t:ℕ) (h:cW N u t) (ht:2≤t):∀ k<t,u k∉ZA (u '' ZJ k)⊔M:=by
 intro k hk cQ;rcases Ym k with C9 | C9
 · subst C9;have cT:ZA (u '' ZJ 0)⊔M≤M:=(by refine sup_le ?_ YJ;rw[ZE];rintro _ ⟨i,hi,rfl⟩;exact absurd (Y5.mp hi) (Xq i));have h0:u 0∈M:= cT cQ
   refine h.tq (k:=1) YJ (by omega)
     (le_antisymm (B9 N u (show 1≤1+1 by omega)) (zK N ?_))
   intro a ha;obtain rfl:a=0:=(by omega);exact kQ N u 1 (cO (hMN (u 1) (u 0) h0))
 · haveI:=aaG N Jw Eb u k
   refine h.tq (k:=k) (by omega) (by omega)
     (le_antisymm (B9 N u (show k≤k+1 by omega)) (zK N ?_))
   intro a ha;have cT:ZA (u '' ZJ k)⊔M≤zn (d5 N u k) (u a):=(by refine sup_le ?_ ?_;(· rw[ZE];rintro _ ⟨b,hb,rfl⟩;rw[Xk,m9];rcases UA a b with (hab | hab | hab);(· exact gO N u hab (Y5.mp hb));(· rw[hab,commutatorElement_self];exact (d5 N u k).one_mem);· exact cO (gO N u hab ha));· intro z hz;exact m9.mpr (kQ N u k (hMN (u a) z hz)));exact m9.mp (cT cQ)
lemma Ql (a b k k':G):a*k*(b*k')=a*b*(b⁻¹*k*b⁻¹⁻¹*k'):=by group
lemma NA (a k:G):(a*k)⁻¹=a⁻¹*(a*k⁻¹*a⁻¹):=by group
def adg (K:Subgroup G) [hK:K.Normal] (x:G):Subgroup G where
  carrier :={g | ∃ e:ℤ,∃ k∈K,g=x^e *k}
  one_mem':=by
    show ∃ e:ℤ,∃ k∈K,(1:G)=x^e *k
    exact ⟨0,1,K.one_mem,by simp⟩
  mul_mem':=by
    rintro _ _ ⟨e,k,hk,rfl⟩ ⟨f,k',kW,rfl⟩
    show ∃ e':ℤ,∃ k''∈K,x^e *k*(x^f*k')=x^e'*k''
    refine ⟨e+f,(x^f)⁻¹*k*(x^f)⁻¹⁻¹*k',K.mul_mem (hK.conj_mem k hk _) kW,?_⟩;rw[Oj];exact Ql _ _ _ _
  inv_mem':=by
    rintro _ ⟨e,k,hk,rfl⟩
    show ∃ e':ℤ,∃ k''∈K,(x^e *k)⁻¹=x^e'*k''
    refine ⟨-e,x^e *k⁻¹*(x^e)⁻¹,hK.conj_mem _ (K.inv_mem hk) _,?_⟩;rw[zpow_neg];exact NA _ _
lemma IZ {K:Subgroup G} [K.Normal] {x g:G}:g∈adg K x↔∃ e:ℤ,∃ k∈K,g=x^e *k:=Vr
lemma zL {K:Subgroup G} [K.Normal] {x:G} {p:ℕ} (hp:0<p) (hx:x^p∈K) {g:G} (hg:g∈K⊔YZ x):∃ e:ℕ,e<p∧∃ k∈K,g=x^e *k:=by
 have cT:K⊔YZ x≤adg K x:=(by refine sup_le (λk hk=>IZ.mpr ⟨0,k,hk,by simp⟩) ?_;rw[Ut];exact IZ.mpr ⟨1,1,K.one_mem,by simp⟩);obtain ⟨e,k,hk,rfl⟩:=IZ.mp (cT hg);have hp':(0:ℤ)<p:=(by exact_mod_cast hp);obtain ⟨r,hr⟩:=Int.eq_ofNat_of_zero_le (Oy e hp'.ne');have hrp:r<p:=(by have:= OU e hp';rw[hr]at this;exact_mod_cast this);refine ⟨r,hrp,(x^p)^(e/(p:ℤ))*k,K.mul_mem (Ol hx _) hk,?_⟩;have he:e=(r :ℤ)+(p:ℤ)*(e/(p:ℤ)):=by rw[← hr];have:=Int.emod_add_mul_ediv e (p:ℤ);linarith
 calc x^e *k=x^((r :ℤ)+(p:ℤ)*(e/(p:ℤ)))*k:=by rw[← he]
   _=x^r*((x^p)^(e/(p:ℤ))*k):=by rw[Oj,Tz,Wt,Wt,Uq]
variable [Finite G]
lemma sI {K:Subgroup G} [K.Normal] {x:G} {p:ℕ} (hp:0<p) (hx:x^p∈K):ZB (K⊔YZ x:Subgroup G)≤p*ZB K:=by have cQ:∀ q:Fin p×K,x^(q.1:ℕ)*(q.2:G)∈K⊔YZ x:=(λq=>mul_mem (pow_mem (ZO (Xl x)) _) (ZL q.2.2));let f:Fin p×K→(K⊔YZ x:Subgroup G):=(λq=> ⟨_,cQ q⟩);have hf:Zt f:=(by rintro ⟨g,hg⟩;obtain ⟨e,he,k,hk,rfl⟩:=zL hp hx hg;exact ⟨(⟨e,he⟩,⟨k,hk⟩),rfl⟩);have h:=YW f hf;rwa[W3,(YF:ZB (Fin p)=Zy (Fin p)),Z3]at h
variable {p n:ℕ}
lemma CY (hp:p.Prime) (hG:ZB G=p^n) {K L:Subgroup G} (cT:K≤L) (dY:K≠L):p*ZB K≤ZB L:=by have h2:ZB L∣p^n:=(by rw[← hG];exact YI L);have h1:ZB K∣ZB L:=W2 cT;obtain ⟨b, -,hb⟩:=(Yw hp).mp h2;obtain ⟨a, -,ha⟩:=(Yw hp).mp (h1.trans h2);have hab:a≤b:=(by rw[ha,hb]at h1;exact (WS hp.one_lt).mp h1);have afZ:a≠b:=(by rintro rfl;exact dY (Yb cT (by rw[ha,hb])));rw[ha,hb, ← Vf];exact Zq hp.pos (by omega)
lemma sK (hp:0<p) {M:Subgroup G} (hM2:lcs G 1≤M) (Mt:∀ g:G,g^p∈M) (x:ℕ→G):∀ j,ZB (ZA (x '' ZJ j)⊔M:Subgroup G)≤p^j*ZB M:=by
 intro j;induction j with
 | zero=>
   have cT:ZA (x '' ZJ 0)⊔M≤M:=by refine sup_le ?_ YJ;rw[ZE];rintro _ ⟨i,hi,rfl⟩;exact absurd (Y5.mp hi) (Xq i)
   rw[XB,W6]
   exact YK cT
 | succ j ih=>
   have:(ZA (x '' ZJ j)⊔M).Normal:=rP (hM2.trans YB)
   have cT:ZA (x '' ZJ (j+1))⊔M≤(ZA (x '' ZJ j)⊔M)⊔YZ (x j):=by refine sup_le ?_ (YB.trans Wr);rw[ZE];rintro _ ⟨i,hi,rfl⟩;have gI:i<j+1:=Y5.mp hi;by_cases hij:i<j;(· exact ZL (ZL (ZD ⟨i,Y5.mpr hij,rfl⟩)));· rw[show i=j by omega];exact ZO (Xl (x j))
   have h1:=YK cT
   have h2:=sI (K:=ZA (x '' ZJ j)⊔M) hp (ZO (Mt (x j)))
   have h3:p*ZB (ZA (x '' ZJ j)⊔M:Subgroup G)≤p*(p^j*ZB M):=Zw YJ ih
   have e:p*(p^j*ZB M)=p^(j+1)*ZB M:=by rw[X8];ring
   rw[← e]
   exact h1.trans (h2.trans h3)
lemma tW (hp:p.Prime) (hG:ZB G=p^n) (M:Subgroup G) {v:ℕ→G}:
    ∀ t,(∀ k<t,v k∉ZA (v '' ZJ k)⊔M)→
      p^t *ZB M≤ZB (ZA (v '' ZJ t)⊔M:Subgroup G):=by
 intro t
 induction t with
 | zero=>
   intro _
   rw[XB,W6]
   exact YK YB
 | succ t ih=>
   intro i6
   have h1:=ih λk hk=>i6 k (by omega)
   have cT:ZA (v '' ZJ t)⊔M≤ZA (v '' ZJ (t+1))⊔M:=sup_le_sup_right (ZW (TE (Set.Iio_subset_Iio (Xb t)))) M
   have dY:ZA (v '' ZJ t)⊔M≠ZA (v '' ZJ (t+1))⊔M:=by intro h;apply i6 t (Xf t);rw[h];exact ZL (ZD ⟨t,Y5.mpr (Xf t),rfl⟩)
   have h2:=CY hp hG cT dY
   have h3:p*(p^t *ZB M)≤p*ZB (ZA (v '' ZJ t)⊔M:Subgroup G):=Zw YJ h1
   have e:p*(p^t *ZB M)=p^(t+1)*ZB M:=by rw[X8];ring
   rw[← e]
   exact h3.trans h2
lemma JS (hp:p.Prime) (hG:ZB G=p^n) {M:Subgroup G} (hM2:lcs G 1≤M) (Mt:∀ g:G,g^p∈M) (x:ℕ→G) (s:ℕ) {v:ℕ→G} {t:ℕ} (i6:∀ k<t,v k∉ZA (v '' ZJ k)⊔M) (hvH:∀ i<t,v i∈ZA (x '' ZJ s)):t≤ s:=by have h1:=tW hp hG M t i6;have h2:ZB (ZA (v '' ZJ t)⊔M:Subgroup G)≤ZB (ZA (x '' ZJ s)⊔M:Subgroup G):=(by refine YK (sup_le ?_ YB);rw[ZE];rintro _ ⟨i,hi,rfl⟩;exact ZL (hvH i (Y5.mp hi)));have h3:=sK hp.pos hM2 Mt x s;have hc:0<ZB M:=XM;by_contra hts;have h4:p^(s+1)≤p^t:=Zq hp.pos (by omega);have h6:0<p^s:=Y8 hp.pos s;rw[X8]at h4;have h7:p^s*p*ZB M≤p^t *ZB M:=Zw h4 YJ;have h8:p^s*2*ZB M≤p^s*p*ZB M:=Zw (Zw YJ hp.two_le) YJ;have h9:0<p^s*ZB M:=Nat.mul_pos h6 hc;linarith
lemma JN (hp:p.Prime) (hG:ZB G=p^n) (N:Subgroup G) {u:ℕ→G} {t:ℕ} (hu:cW N u t):∀ k,1≤k→k≤t→p^(k - 1)*ZB N≤ZB (d5 N u k):=by
 intro k;induction k with
 | zero=>intro hk _; omega
 | succ j ih=>
   intro _ rE
   rcases Ym j with hj | hj
   · subst hj;rw[show 0+1 - 1=0 by omega,XB,W6];exact YK (kQ N u 1)
   · obtain ⟨i,rfl⟩:∃ i,j=i+1:=⟨j - 1,by omega⟩
     have h1:=ih (by omega) (by omega);rw[show i+1 - 1=i by omega]at h1
     have h2:=CY hp hG (B9 N u (show i+1≤ i+1+1 by omega))
       (hu.tq (k:=i+1) (by omega) rE)
     rw[show i+1+1 - 1=i+1 by omega,Vf];have h3:p*(p^i*ZB N)≤p*ZB (d5 N u (i+1)):=Zw YJ h1;rw[Uq];exact h3.trans h2
omit [Finite G] in
lemma nP {N H W:Subgroup G} (dC:lcs G 1≤⁅H,H⁆⊔N) (hNW:N≤W) (hW:¬ lcs G 1≤W):∃ x∈H,∃ y∈H,⁅x,y⁆∉W:=by by_contra hc;apply hW;refine dC.trans (sup_le ?_ hNW);rw[YD];intro x hx y hy;by_contra hn;exact hc ⟨x,hx,y,hy,hn⟩
lemma abA (hp:p.Prime) (hG:ZB G=p^n) (N M:Subgroup G)
    (Jw:lcs G 2≤N) (Eb:N≤lcs G 1) (hM2:lcs G 1≤M) (Mt:∀ g:G,g^p∈M)
    (hMN:∀ g m:G,m∈M→⁅g,m⁆∈N) (s:ℕ) (x:ℕ→G)
    (dC:lcs G 1≤⁅ZA (x '' ZJ s),ZA (x '' ZJ s)⁆⊔N)
    (og:∀ t<s,∀ v:ℕ→G,(∀ i<t,v i∈ZA (x '' ZJ s))→¬ lcs G 1≤⁅ZA (v '' ZJ t),ZA (v '' ZJ t)⁆⊔N):
    ∃ u:ℕ→G,(∀ i<s,u i∈ZA (x '' ZJ s))∧
      cW N u s∧d5 N u s=lcs G 1∧
      (∀ k<s,u k∉ZA (u '' ZJ k)⊔M)∧
      ZA (u '' ZJ s)⊔M=ZA (x '' ZJ s)⊔M∧
      (∀ k,1≤k→k≤ s→p^(k - 1)*ZB N≤ZB (d5 N u k)):=by
 have Nm:s≤1→⁅ZA (x '' ZJ s),ZA (x '' ZJ s)⁆≤N:=by intro hs1;have:=eo (n:=1) Jw Eb;apply i9;rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩;have gI:i<s:=Y5.mp hi;have m8:j<s:=Y5.mp hj;obtain rfl:i=0:=(by omega);obtain rfl:j=0:=(by omega);rw[commutatorElement_self];exact N.one_mem
 rcases (show s=0∨s=1∨2≤ s by omega) with hs | hs | hs
 · subst hs;refine ⟨x,λi hi=>absurd hi (Xq i),FH N x,?_,λk hk=>absurd hk (Xq k),rfl,λk hk CS=>absurd CS (by omega)⟩;exact le_antisymm (s8 N Eb x 0) (dC.trans (sup_le ((Nm (by omega)).trans (kQ N x 0)) (kQ N x 0)))
 · subst hs;exfalso;exact og 0 (by omega) x (λi hi=>absurd hi (Xq i)) ((dC.trans (sup_le (Nm YJ) YJ)).trans YB)
 · have stepA:∀ j,j+2≤ s→∃ u:ℕ→G,cW N u (j+2)∧
       ∀ i<j+2,u i∈ZA (x '' ZJ s):=by
     intro j
     induction j with
     | zero=>
       intro bU
       have h0:¬ lcs G 1≤N:=λh=>og 0 (by omega) x (λi hi=>absurd hi (Xq i)) (h.trans YB)
       obtain ⟨a,ha,b,hb,hab⟩:=nP dC YJ h0
       refine ⟨λi=>if i=0 then a else b,?_,?_⟩
       · refine QS N (u:=λi=>if i=0 then a else b) ?_ ?_ hab;(· show (if (0:ℕ)=0 then a else b)=a;exact if_pos rfl);· show (if (1:ℕ)=0 then a else b)=b;exact if_neg (by norm_num)
       · intro i hi;show (if i=0 then a else b)∈ZA (x '' ZJ s);by_cases h:i=0;(· rw[if_pos h];exact ha);· rw[if_neg h];exact hb
     | succ j ih=>
       intro bU
       obtain ⟨u,hu,Eo⟩:=ih (by omega)
       have hnc:¬ lcs G 1≤d5 N u (j+2):=λh=>og (j+2) (by omega) u Eo (h.trans (QX N u (j+2)))
       obtain ⟨a,ha,b,hb,hab⟩:=nP dC (kQ N u _) hnc
       obtain ⟨u',o7,acr⟩:=Az N Jw (by omega) hu Eo ha hb hab
       rw[show j+1+2=j+2+1 by omega]
       exact ⟨u',o7,acr⟩
   obtain ⟨u,hu,Eo⟩:=stepA (s - 2) (by omega);rw[show s - 2+2=s by omega]at hu Eo;have FQ:lcs G 1≤d5 N u s:=(by by_contra hc;obtain ⟨a,ha,b,hb,hab⟩:=nP dC (kQ N u s) hc;obtain ⟨u',o7,acr⟩:=Az N Jw (by omega) hu Eo ha hb hab;have:=JS hp hG hM2 Mt x s (C5 N M Jw Eb hMN u' (s+1) o7 (by omega)) acr;omega);have i6:=C5 N M Jw Eb hMN u s hu (by omega);refine ⟨u,Eo,hu,le_antisymm (s8 N Eb u s) FQ,i6,?_,JN hp hG N hu⟩;have cT:ZA (u '' ZJ s)⊔M≤ZA (x '' ZJ s)⊔M:=(by refine sup_le ?_ YB;rw[ZE];rintro _ ⟨i,hi,rfl⟩;exact ZL (Eo i (Y5.mp hi)));refine Yb cT ?_;exact (sK hp.pos hM2 Mt x s).trans (tW hp hG M s i6)
end CoreFlag
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section CommForm
variable {G:Type u} [Group G]
abbrev cD (p:ℕ) (G:Type u) [Group G]:Subgroup G:=ZA (ZF (λg:G=>g^p))⊔commutator G
abbrev pN (p:ℕ) (G:Type u) [Group G]:Subgroup G:=lcs G 2⊔ZA (ZF (λg:lcs G 1=> (g:G)^p))
lemma dE:commutator G=lcs G 1:=by rw[Wb];rfl
lemma cI (x y:G):⁅x,y⁆∈lcs G 1:=a9 (n:=0) (ZQ x) y
lemma ew (p:ℕ):lcs G 2≤pN p G:=Wr
lemma k6 (p:ℕ):pN p G≤lcs G 1:=by refine sup_le (bC (by norm_num)) ?_;rw[ZE];rintro _ ⟨g,rfl⟩;exact Xy _ g.2 p
lemma uh (p:ℕ):(pN p G).Normal:=eo (n:=1) (ew p) (k6 p)
lemma AH (g y:G) (n:ℕ):⁅g^n,y⁆*(⁅g,y⁆^n)⁻¹∈lcs G 2:=by
 induction n with
 | zero=>simp
 | succ n ih=>have hc:⁅g,⁅g^n,y⁆⁆∈lcs G 2:=bF (n:=1) g (cI _ _);have e:⁅g^(n+1),y⁆*(⁅g,y⁆^(n+1))⁻¹=⁅g,⁅g^n,y⁆⁆*(⁅g^n,y⁆*(⁅g,y⁆^n)⁻¹):=(by rw[Vf g n,g8,X8];group);rw[e];exact Yz _ hc ih
lemma wZ (p:ℕ) (g y:G):⁅g^p,y⁆∈pN p G:=by
 have h1:=ew p (AH g y p);have h2:⁅g,y⁆^p∈pN p G:=by refine (YB:_≤pN p G) (ZD ?_);exact ⟨⟨⁅g,y⁆,cI g y⟩,rfl⟩
 have e:⁅g^p,y⁆=⁅g^p,y⁆*(⁅g,y⁆^p)⁻¹*⁅g,y⁆^p:=by group
 rw[e];exact Yz _ h1 h2
lemma vZ (p:ℕ) {φ:G} (hφ:φ∈cD p G) (y:G):⁅φ,y⁆∈pN p G:=by
 haveI:=uh (G:=G) p;suffices h:cD p G≤zn (pN p G) y from cO (h hφ)
 refine sup_le ?_ ?_;(· rw[ZE];rintro _ ⟨g,rfl⟩;exact cO (wZ p g y));· intro c hc;rw[dE]at hc;exact ew p (bF (n:=1) y hc)
lemma xG (p:ℕ) (x x' y:G)
    (h:x'*x⁻¹∈ZA (ZF (λg:G=>g^p))⊔commutator G):
    ⁅x',y⁆*⁅x,y⁆⁻¹∈
      lcs G 2⊔ZA (ZF (λg:lcs G 1=> (g:G)^p)):=by
  haveI:=uh (G:=G) p
  obtain ⟨φ,hφ,rfl⟩:∃ φ∈cD p G,x'=φ*x:=⟨x'*x⁻¹,h,by group⟩
  have h1:⁅φ,⁅x,y⁆⁆∈pN p G:=ew p (bF (n:=1) φ (cI _ _))
  have h2:⁅x,y⁆*⁅φ,y⁆*⁅x,y⁆⁻¹∈pN p G:=(uh (G:=G) p).conj_mem _ (vZ p hφ y) _
  have e:⁅φ*x,y⁆*⁅x,y⁆⁻¹=⁅φ,⁅x,y⁆⁆*(⁅x,y⁆*⁅φ,y⁆*⁅x,y⁆⁻¹):=by rw[g8];group
  rw[e]
  exact Yz _ h1 h2
lemma FI (p:ℕ) (x y y':G)
    (h:y'*y⁻¹∈ZA (ZF (λg:G=>g^p))⊔commutator G):
    ⁅x,y'⁆*⁅x,y⁆⁻¹∈
      lcs G 2⊔ZA (ZF (λg:lcs G 1=> (g:G)^p)):=by
  have hu:=xG p y y' x h
  have e:⁅x,y'⁆*⁅x,y⁆⁻¹=⁅y',x⁆⁻¹*(⁅y',x⁆*⁅y,x⁆⁻¹)⁻¹*⁅y',x⁆⁻¹⁻¹:=by rw[← commutatorElement_inv y' x, ← commutatorElement_inv y x];group
  rw[e]
  exact (uh (G:=G) p).conj_mem _ (Pt _ hu) _
lemma Fz (p:ℕ) (x x' y:G):
    ⁅x *x',y⁆*(⁅x,y⁆*⁅x',y⁆)⁻¹∈
      lcs G 2⊔ZA (ZF (λg:lcs G 1=> (g:G)^p)):=by
  have h1:⁅x,⁅x',y⁆⁆∈lcs G 2:=bF (n:=1) x (cI _ _)
  have h2:⁅⁅x',y⁆,⁅x,y⁆⁆∈lcs G 2:=a9 (n:=1) (cI _ _) _
  have e:⁅x*x',y⁆*(⁅x,y⁆*⁅x',y⁆)⁻¹=⁅x,⁅x',y⁆⁆*⁅⁅x',y⁆,⁅x,y⁆⁆:=by rw[g8];simp only[commutatorElement_def];group
  rw[e]
  exact ew p (Yz _ h1 h2)
lemma Ep (p:ℕ) (x y y':G):
    ⁅x,y *y'⁆*(⁅x,y⁆*⁅x,y'⁆)⁻¹∈
      lcs G 2⊔ZA (ZF (λg:lcs G 1=> (g:G)^p)):=by
  have h1:⁅y,⁅x,y'⁆⁆∈lcs G 2:=bF (n:=1) y (cI _ _)
  have e:⁅x,y *y'⁆*(⁅x,y⁆*⁅x,y'⁆)⁻¹=⁅x,y⁆*⁅y,⁅x,y'⁆⁆*⁅x,y⁆⁻¹:=by rw[jQ];group
  rw[e]
  exact (uh (G:=G) p).conj_mem _ (ew p h1) _
lemma M7 (p:ℕ):
    lcs G 1≤ZA (ZF (λxy:G×G=> ⁅xy.1,xy.2⁆))⊔
      (lcs G 2⊔ZA (ZF (λg:lcs G 1=> (g:G)^p))):=by
  show ⁅lcs G 0,⊤⁆≤_
  rw[YD]
  intro a _ b _
  exact ZL (ZD ⟨(a,b),rfl⟩)
end CommForm
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section BurnsideGeneral
variable {G:Type u} [Group G]
lemma o_ {H:Subgroup G} (h:commutator G≤H):H.Normal:=⟨λn hn g=>by
    have hc:⁅g,n⁆∈H:=h (by rw[Wb];exact Zu (ZQ g) (ZQ n));have e:g*n*g⁻¹=⁅g,n⁆*n:=(by rw[commutatorElement_def];group);rw[e]
    exact H.mul_mem hc hn⟩
lemma Dl {M:Subgroup G} [M.Normal] (hM:IsCoatom M) (x:G⧸M):x =1∨YZ x =⊤:=by obtain ⟨g,rfl⟩:=Z1 x;obtain ⟨K,hK⟩:∃ K:Subgroup G,K=Subgroup.comap (ZG M) (YZ (g:G⧸M)):=⟨_,rfl⟩;have hMK:M≤K:=(by intro m hm;rw[hK,Ze,Yh,(Yc m).mpr hm];exact Yn _);have Qa:g∈K:=(by rw[hK,Ze,Yh];exact Xl _);rcases eq_or_lt_of_le hMK with (h | h);(· left;rw[Yc,h];exact Qa);· right;have hKt:=hM.2 K h;rw[Yo];intro y _;obtain ⟨y,rfl⟩:=Z1 y;have hy:y∈K:=(by rw[hKt];exact ZQ y);rw[hK,Ze,Yh]at hy;exact hy
lemma gP (p:ℕ) (y:G):y^p∈cD p G:=ZL (ZD ⟨y,rfl⟩)
abbrev abF (G:Type u) [Group G]:Subgroup (Abelianization G):=(frattini G).map ZH
abbrev jt (G:Type u) [Group G]:Type u:=Abelianization G⧸abF G
def dN (G:Type u) [Group G]:G→*jt G:=(ZG (abF G)).comp ZH
lemma j_:Zt (dN G):=by intro x;obtain ⟨a,rfl⟩:=Z1 x;obtain ⟨g,hg⟩:=Z1 (a:G⧸commutator G);refine ⟨g,?_⟩;rw[← hg];rfl
end BurnsideGeneral
section Burnside
variable {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Group G] [Finite G]
lemma MH (hG:IsPGroup p G) {M:Subgroup G} (hM:IsCoatom M):M.Normal:=by have:=hG.isNilpotent;exact RP M Group.normalizerCondition_of_isNilpotent hM
lemma LJ (hG:IsPGroup p G) {M:Subgroup G} (hM:IsCoatom M):cD p G≤M:=by have:=MH hG hM;have hQ:IsPGroup p (G⧸M):=hG.to_quotient M;have hnt:ZB (G⧸M)≠1:=(by intro h1;apply hM.1;rw[← Subgroup.index_eq_one];exact h1);have xg:p∣ZB (G⧸M):=hQ.card_eq_or_dvd.resolve_left hnt;obtain ⟨x,hx⟩:=exists_prime_orderOf_dvd_card' p xg;have Mh:x≠1:=(by intro h;rw[h,orderOf_one]at hx;exact hp.out.one_lt.ne hx);have hxt:YZ x =⊤:=(Dl hM x).resolve_left Mh;have c_:ZB (G⧸M)=p:=(by rw[← hx, ← Os,hxt,Yv]);have wI:∀ a b:G⧸M,a*b=b*a:=(by intro a b;have ha:a∈YZ x:=(by rw[hxt];exact ZQ a);have hb:b∈YZ x:=(by rw[hxt];exact ZQ b);obtain ⟨i,rfl⟩:=Vw.mp ha;obtain ⟨j,rfl⟩:=Vw.mp hb;exact (Commute.zpow_zpow_self x i j).eq);refine sup_le ?_ ?_;(· rw[ZE];rintro _ ⟨g,rfl⟩;rw[Xk, ← Yc,VE, ← c_];exact T7);· rw[Wb,YD];intro a _ b _;have e:=Yf (ZG M) a b;simp only[Yh]at e;rw[← Yc,e,commutatorElement_eq_one_iff_mul_comm];exact wI _ _
lemma AO {g:G} (hg:g∉cD p G):∃ H:Subgroup G,IsCoatom H∧g∉H:=by have:Finite (Subgroup G):=YM (λH:Subgroup G=> (H:Set G)) WR;obtain ⟨H,⟨hPH,hgH⟩,GW⟩:=(wellFounded_gt (α:=Subgroup G)).has_min {H:Subgroup G | cD p G≤H∧g∉H} ⟨cD p G,YJ,hg⟩;have key:∀ K:Subgroup G,H<K→ g∈K:=(by intro K hK;by_contra Qa;exact GW K ⟨hPH.trans hK.le,Qa⟩ hK);have:H.Normal:= o_ (YB.trans hPH);refine ⟨H,⟨λh=>hgH (by rw[h]; exact ZQ g),λK hK=>?_⟩,hgH⟩;rw[Yo];intro y _;by_cases hyH:y∈H;(· exact hK.le hyH);· have f8:H<H⊔YZ y:=(by refine lt_of_le_of_ne Wr (λh=>hyH ?_);rw[h];exact ZO (Xl y));have hgs:=key _ f8;rw[Subgroup.mem_sup_of_normal_left]at hgs;obtain ⟨h,hh,z,hz,hhz⟩:=hgs;obtain ⟨k,rfl⟩:=Vw.mp hz;have Qa:=key K hK;by_cases hpk:(p:ℤ)∣k;(· exfalso;obtain ⟨m,rfl⟩:=hpk;apply hgH;rw[← hhz];refine H.mul_mem hh (hPH ?_);rw[Tz,Wt];exact PX _ (gP p y) m);· have hyk:y^k∈K:=(by have e:y^k=h⁻¹*g:=(by rw[← hhz];group);rw[e];exact K.mul_mem (K.inv_mem (hK.le hh)) Qa);have hyp:y^(p:ℤ)∈K:=(by rw[Wt];exact hK.le (hPH (gP p y)));have acI:Int.gcd k (p:ℤ)=1:=(by have hnd:¬ p∣k.natAbs:=(λh'=>hpk (Int.ofNat_dvd_left.mpr h'));have hc:Nat.Coprime p k.natAbs:=(Tu hp.out).mpr hnd;exact hc.symm);have e:y=(y^k)^(Int.gcdA k (p:ℤ))*(y^(p:ℤ))^(Int.gcdB k (p:ℤ)):=(by rw[← Tz, ← Tz, ← Oj, ← Int.gcd_eq_gcd_ab,acI,PY,zpow_one]);rw[e];exact K.mul_mem (K.zpow_mem hyk _) (K.zpow_mem hyp _)
lemma eD (hG:IsPGroup p G):frattini G= cD p G:=by
 apply le_antisymm;· intro g hg;by_contra hgn;obtain ⟨H,hH,hgH⟩:=AO hgn;exact hgH (frattini_le_coatom hH hg)
 · show cD p G≤ ⨅ a∈{H:Subgroup G | IsCoatom H},a
   exact le_iInf₂ λM hM=>LJ hG hM
lemma J8 (hG:IsPGroup p G):(dN G).ker= frattini G:=by have hc:commutator G≤frattini G:=(by rw[eD hG];exact YB);rw[dN, ← Rw,Yd,UK,X4,sup_eq_left.mpr hc]
lemma e8 {s:Set G} (h:ZA s⊔frattini G=⊤):ZA s=⊤:=by have:Finite (Subgroup G):=YM (λH:Subgroup G=> (H:Set G)) WR;exact frattini_nongenerating h
lemma lw (hG:IsPGroup p G):ZB (G⧸frattini G)=p^ZP G:=by
 classical
 have:NeZero p:=⟨hp.out.ne_zero⟩;have kq:=J8 hG;have hpow:∀ x:Additive (jt G),p•x =0:=(by intro x;obtain ⟨g,hg⟩:=j_ (ZK x);have h1:ZK x^p=1:=(by rw[← hg, ← map_pow, ← Zn,kq,eD hG];exact gP p g);show ZC (ZK x^p)=ZC 1;rw[h1]);have:Module (ZMod p) (Additive (jt G)):=Vh hpow;have:Finite (jt G):=Zl (dN G) j_;have:Finite (Additive (jt G)):=inferInstance;have:Module.Free (ZMod p) (Additive (jt G)):=Tv (ZMod p) (Additive (jt G));have:Yy (ZMod p) (Additive (jt G)):=inferInstance;have adf:ZB (G⧸frattini G)=ZB (Additive (jt G)):=(by have e:=YA (Xt (dN G) j_).toEquiv;rw[kq]at e;exact e);have c_:ZB (Additive (jt G))=p^WV (ZMod p) (Additive (jt G)):=(by rw[YO (K:=ZMod p) (V:=Additive (jt G)),Xc]);rw[adf,c_];congr 1;apply le_antisymm
 ·
   obtain ⟨S,hSc,hS⟩:=S5 G
   let T:Finset (Additive (jt G)):=S.image (λg=>ZC (dN G g))
   have qU :ZT (ZMod p) (T:Set (Additive (jt G)))=⊤:=by
    rw[Submodule.eq_top_iff'];intro v;obtain ⟨g,hg⟩:=j_ (ZK v)
    let K :Subgroup G:=
      { carrier :={x | ZC (dN G x)∈
          ZT (ZMod p) (T:Set (Additive (jt G)))}
        mul_mem':=λ{a b} ha hb=>by show ZC (dN G (a*b))∈ZT (ZMod p) (T:Set (Additive (jt G)));rw[YN,ofMul_mul];exact PN _ ha hb
        one_mem':=by show ZC (dN G 1)∈ZT (ZMod p) (T:Set (Additive (jt G)));rw[WO,ofMul_one];exact X9 _
        inv_mem':=λ{a} ha=>by
          show ZC (dN G a⁻¹)∈ZT (ZMod p) (T:Set (Additive (jt G)));rw[WA,ofMul_inv]
          exact PO _ ha }
    have hK:ZA (S:Set G)≤K:=(by rw[ZE];intro x hx;exact Z6 (Yx.mpr (UB (λg:G=>ZC (dN G g)) hx)));have Qa:g∈K:=hK (by rw[hS]; exact ZQ g);have hv:v=ZC (dN G g):=(by rw[hg,ofMul_toMul]);rw[hv];exact Qa
   have h1:(T:Set (Additive (jt G))).finrank (ZMod p)≤T.card:= finrank_span_finset_le_card T
   unfold Set.finrank at h1
   rw[qU,TU]at h1
   exact h1.trans (Uv.trans hSc.le)
 ·
   let b:=Module.finBasis (ZMod p) (Additive (jt G))
   choose lift hlift using λi=>j_ (G:=G) (ZK (b i))
   let S:Finset G:=Za.image lift
   have d6 :ZA (S:Set G)=⊤:=by
    apply e8;rw[Yo];intro x _
    let W :Submodule (ZMod p) (Additive (jt G)):=
      { carrier :={v | ∃ y∈ZA (S:Set G)⊔frattini G,
          ZC (dN G y)=v}
        add_mem':=by rintro _ _ ⟨y1,h1,rfl⟩ ⟨y2,h2,rfl⟩;exact ⟨y1*y2,Yz _ h1 h2,by rw[YN,ofMul_mul]⟩
        zero_mem':=⟨1,Yn _,by rw[WO,ofMul_one]⟩
        smul_mem':=by
          rintro c _ ⟨y,hy,rfl⟩;refine ⟨y^c.val,Xy _ hy _,?_⟩;conv_rhs=>rw[← PZ c]
          rw[Ue,map_pow,ofMul_pow] }
    have hW:(⊤:Submodule (ZMod p) (Additive (jt G)))≤W:=(by rw[← b.span_eq,YQ];rintro _ ⟨i,rfl⟩;show ∃ y∈ZA (S:Set G)⊔frattini G,ZC (dN G y)=b i;refine ⟨lift i,ZL (ZD ?_),?_⟩;(· exact Yx.mpr (UB lift (Zd i)));· rw[hlift i,ofMul_toMul]);have cQ:∃ y∈ZA (S:Set G)⊔frattini G,ZC (dN G y)=ZC (dN G x):=hW (XD (x:=ZC (dN G x)));obtain ⟨y,hy,hyx⟩:= cQ;have ae8:dN G y=dN G x:=ZC.injective hyx;have hk:y⁻¹*x∈(dN G).ker :=(by rw[Zn,YN,WA,ae8,Om]);rw[kq]at hk;have e:x =y *(y⁻¹*x):=(by group);rw[e];exact Yz _ hy (ZO hk)
   calc Group.rank G≤S.card:=Group.rank_le d6
     _≤(Za:Finset (Fin (WV (ZMod p) (Additive (jt G))))).card:=Uv
     _=_:=by rw[Y9,Z3]
lemma o3 (hG:IsPGroup p G):ZB (G⧸cD p G)=p^ZP G:=by rw[← lw hG,eD hG]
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
lemma Mr (K:Subgroup D):∀ (n:ℕ) (f:Fin n→D),(∀ i,f i∈K)→sprod n f∈K
  | 0,_,_=>by show (1:D)∈K;exact K.one_mem
  | n+1,f,h=>by show f 0*sprod n (λi=>f i.succ)∈K;exact K.mul_mem (h 0) (Mr K n _ (λi=>h i.succ))
lemma LW {E:Type v} [Group E] (φ:D→*E):∀ (n:ℕ) (f:Fin n→D),
    φ (sprod n f)=sprod n (λi=>φ (f i))
  | 0,_=>by show φ 1=1;exact WO φ
  | n+1,f=>by show φ (f 0*sprod n (λi=>f i.succ))=φ (f 0)*sprod n (λi=>φ (f i.succ));rw[YN,LW φ n]
def gQ {n:ℕ} (X:Fin n→D) (e:Fin n→ℕ):D:=sprod n (λt=>X t^e t)
lemma aae {E:Type v} [Group E] (φ:D→*E) {n:ℕ} (X:Fin n→D) (e:Fin n→ℕ):φ (gQ X e)=gQ (λt=>φ (X t)) e:=by unfold gQ;rw[LW];simp only[map_pow]
lemma wO {n:ℕ} (X:Fin n→D) (e:Fin n→ℕ) (T:Set (Fin n)) (h:∀ t,e t≠0→t∈T):gQ X e∈ZA (X '' T):=by unfold gQ;apply Mr;intro t;show X t^e t∈_;by_cases ht:e t=0;(· rw[ht,XB];exact one_mem _);· have cQ:X t∈ZA (X '' T):=ZD ⟨t,h t ht,rfl⟩;exact pow_mem cQ _
lemma yZ:∀ (n:ℕ) (f:Fin n→D),(∀ i,f i=1)→sprod n f=1
  | 0,_,_=>rfl
  | n+1,f,h=>by show f 0*sprod n (λi=>f i.succ)=1;rw[h 0,yZ n _ (λi=>h i.succ),W6]
lemma Ej:∀ (n:ℕ) (f:Fin n→D) (t:Fin n),(∀ i,i≠t→ f i=1)→
    sprod n f= f t
  | 0,_,t,_=>t.elim0
  | n+1,f,t,h=>by show f 0*sprod n (λi=>f i.succ)= f t;by_cases ht:t=0;(· rw[yZ n _ (λi=>h i.succ (by rw[ht]; exact Fin.succ_ne_zero i)),Ud,ht]);· obtain ⟨t',rfl⟩:=Fin.exists_succ_eq.mpr ht;rw[h 0 (λh0=>ht h0.symm),W6];exact Ej n _ t' (λi hi=>h i.succ (λh'=>hi (Fin.succ_injective _ h')))
lemma LR:∀ (n:ℕ) (f g:Fin n→D),(∀ i j,f i≠1→ g j≠1→i<j)→
    sprod n f*sprod n g=sprod n (λi=>f i*g i)
  | 0,_,_,_=>by show (1:D)*1=1;rw[W6]
  | n+1,f,g,h=>by show f 0*sprod n (λi=>f i.succ)*(g 0*sprod n (λi=>g i.succ))= f 0*g 0*sprod n (λi=>f i.succ*g i.succ);by_cases hg:g 0=1;(· rw[hg,W6,Ud,Uq];congr 1;exact LR n _ _ (λi j hi hj=>TI.mp (h _ _ hi hj)));· have hf:∀ i,f i=1:=(by intro i;by_contra hi;exact absurd (h i 0 hi hg) (Oz i));rw[yZ n _ (λi=>hf i.succ),hf 0];simp only[W6];congr 1;congr 1;funext i;rw[hf i.succ,W6]
lemma Lj {n:ℕ} (X:Fin n→D) (e1 e2:Fin n→ℕ) (h:∀ u v,e1 u≠0→e2 v≠0→u<v):gQ X e1*gQ X e2=gQ X (e1+e2):=by unfold gQ;rw[LR];(· congr 1;funext i;rw[Vz,XX]);· intro i j hi hj;refine h i j (λh0=>hi ?_) (λh0=>hj ?_);(· simp only[h0,XB]);· simp only[h0,XB]
def delta {n:ℕ} (t:Fin n) (k:ℕ):Fin n→ℕ:=λu=>if u=t then k else 0
lemma L6 {n:ℕ} (X:Fin n→D) (t:Fin n) (k:ℕ):gQ X (delta t k)=X t^k:=by unfold gQ;rw[Ej n _ t];(· show X t^(if t=t then k else 0)=X t^k;rw[if_pos rfl]);· intro i hi;show X i^(if i=t then k else 0)=1;rw[if_neg hi,XB]
lemma acg {n:ℕ} (X:Fin n→D):gQ X (λ_=> 0)=1:=by unfold gQ;exact yZ n _ (λi=>XB _)
end SProd
section CardLe
variable {D:Type u} [Group D]
lemma qM (K:Subgroup D) (x:D) (q:ℕ) (hq:0<q) (tZ:∀ y∈K,x*y *x⁻¹∈K) (hpow:x^q∈K) (S:Set D) (hS:S⊆insert x (K:Set D)):∀ z∈ZA S,∃ y∈K,∃ k:ℕ,z=y *x^k:=by
 have adq:∀ m:ℕ,∀ y∈K,x^m*y *(x^m)⁻¹∈K:=by
  intro m;induction m with
  | zero=>intro y hy; simpa using hy
  | succ m ih=>
    intro y hy
    have:=tZ _ (ih y hy)
    convert this using 1
    group
 intro z hz;induction hz using Subgroup.closure_induction_left with
 | one=>exact ⟨1,one_mem _,0,by simp⟩
 | mul_left g hg z hz ih=>
   obtain ⟨y,hy,k,rfl⟩:=ih
   rcases OV.mp (hS hg) with rfl | hg'
   · exact ⟨g*y *g⁻¹,tZ y hy,k+1,by group⟩
   · exact ⟨g*y,mul_mem hg' hy,k,by group⟩
 | inv_mul_cancel g hg z hz ih=>
   obtain ⟨y,hy,k,rfl⟩:=ih
   rcases OV.mp (hS hg) with rfl | hg'
   · obtain ⟨q',rfl⟩:∃ q',q=q'+1:=⟨q - 1,by omega⟩
     refine ⟨g^q'*((g^(q'+1))⁻¹*y)*(g^q')⁻¹,adq q' _ (mul_mem (inv_mem hpow) hy),q'+k,?_⟩;group
   · exact ⟨g⁻¹*y,mul_mem (inv_mem hg') hy,k,by group⟩
lemma Dk [Finite D] (K:Subgroup D) (x:D) (q:ℕ) (hq:0<q) (tZ:∀ y∈K,x*y *x⁻¹∈K) (hpow:x^q∈K) (S:Set D) (hS:S⊆insert x (K:Set D)):ZB (ZA S)≤ZB K*q:=by
 have key:∀ z∈ZA S,∃ yk:K×Fin q,z=(yk.1:D)*x^(yk.2:ℕ):=(by intro z hz;obtain ⟨y,hy,k,rfl⟩:=qM K x q hq tZ hpow S hS z hz;refine ⟨(⟨y *(x^q)^(k/q),mul_mem hy (pow_mem hpow _)⟩,⟨k % q,VT _ hq⟩),?_⟩;show y *x^k=y *(x^q)^(k/q)*x^(k % q);rw[Uq, ← WP, ← XX,W7]);choose F hF using key
 have eW:Zv (λz:ZA S=>F z.1 z.2):=by
   intro z z' h;have h':F z.1 z.2=F z'.1 z'.2:=h;apply Zm
   calc z.1=((F z.1 z.2).1:D)*x^((F z.1 z.2).2:ℕ):=hF _ _
     _=((F z'.1 z'.2).1:D)*x^((F z'.1 z'.2).2:ℕ):=by rw[h']
     _=z'.1:=(hF _ _).symm
 have hc:=Z8 _ eW;rwa[W3,Xv]at hc
lemma Jj (T:Set D) (x:D) (h:∀ z∈T,x*z*x⁻¹∈ZA T):∀ y∈ZA T,x*y *x⁻¹∈ZA T:=by intro y hy;have cT:ZA T≤(ZA T).comap (MulAut.conj x).toMonoidHom:=(by rw[ZE];intro z hz;exact h z hz);simpa using cT hy
lemma x9 [Finite D] {n:ℕ} (X:Fin n→D) (q:Fin n→ℕ)
    (hq:∀ t,0<q t) (prec:Fin n→Fin n→Prop)
    (QC:∀ t,¬ prec t t) (Ny:∀ t u,prec t u→¬ prec u t)
    (og:∀ S:Finset (Fin n),S.Nonempty→∃ t∈S,∀ u∈S,u≠t→prec t u)
    (hpow:∀ t,X t^q t∈ZA (X '' {u | prec t u}))
    (tZ:∀ t u,prec t u→X t *X u*(X t)⁻¹∈ZA (X '' {u | prec t u})):
    ∀ S:Finset (Fin n),(∀ t∈S,∀ u,prec t u→u∈S)→
      ZB (ZA (X '' (S:Set (Fin n))))≤∏ t∈S,q t:=by
  suffices h:∀ k,∀ S:Finset (Fin n),S.card=k→(∀ t∈S,∀ u,prec t u→u∈S)→ZB (ZA (X '' (S:Set (Fin n))))≤∏ t∈S,q t from λS hS=>h _ S rfl hS
  intro k
  induction k with
  | zero=>
    intro S hS _
    rw[Pa.mp hS]
    simp
  | succ k ih=>
    intro S hS hup
    have dY:S.Nonempty:=Sb.mp (by omega)
    obtain ⟨t,J7,Jk⟩:= og S dY
    have abV:∀ t'∈S.erase t,∀ u,prec t' u→u∈S.erase t:=by intro t' jc u hu;have Qn:=X5 jc;have abY:=WE jc;refine Wh.mpr ⟨?_,hup t' Qn u hu⟩;rintro rfl;exact Ny _ _ (Jk t' Qn abY) hu
    have c_:(S.erase t).card=k:=by rw[RQ J7];omega
    have hK:=ih (S.erase t) c_ abV
    have acT:ZA (X '' {u | prec t u})≤ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))):=by apply ZW;rintro _ ⟨u,hu,rfl⟩;have o7:prec t u:=hu;refine ⟨u,?_,rfl⟩;rw[Yx];refine Wh.mpr ⟨?_,hup t J7 u o7⟩;rintro rfl;exact QC _ o7
    have ad0:=Jj (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))) (X t) (by rintro _ ⟨u,hu,rfl⟩;rw[Yx]at hu;have qK:=WE hu;have huS:=X5 hu;exact acT (tZ t u (Jk u huS qK)))
    have hS':X '' (S:Set (Fin n))⊆
        insert (X t) ((ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))):
          Subgroup D):Set D):=by
     rintro _ ⟨u,hu,rfl⟩
     rw[Yx]at hu
     by_cases qK:u=t
     · rw[qK];exact Rb _ _
     · refine U7 _ (ZD ⟨u,?_,rfl⟩);rw[Yx];exact Wh.mpr ⟨qK,hu⟩
    have aet:=Dk _ (X t) (q t) (hq t) ad0 (acT (hpow t)) _ hS'
    calc ZB (ZA (X '' (S:Set (Fin n))))
        ≤ZB (ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))))*q t:=aet
      _≤(∏ u∈S.erase t,q u)*q t:=Zi _ hK
      _=∏ u∈S,q u:=by rw[mul_comm,UR S q J7]
lemma Jy [Finite D] {n:ℕ} (X:Fin n→D) (q:Fin n→ℕ)
    (prec:Fin n→Fin n→Prop) (Ny:∀ t u,prec t u→¬ prec u t)
    (og:∀ S:Finset (Fin n),S.Nonempty→∃ t∈S,∀ u∈S,u≠t→prec t u)
    (hnot:∀ t k,0<k→k<q t→X t^k∉ZA (X '' {u | prec t u})):
    ∀ S:Finset (Fin n),(∀ t∈S,∀ u,prec t u→u∈S)→
      ∏ t∈S,q t≤ZB (ZA (X '' (S:Set (Fin n)))):=by
  suffices h:∀ k,∀ S:Finset (Fin n),S.card=k→(∀ t∈S,∀ u,prec t u→u∈S)→∏ t∈S,q t≤ZB (ZA (X '' (S:Set (Fin n)))) from λS hS=>h _ S rfl hS
  intro k
  induction k with
  | zero=>
    intro S hS _
    rw[Pa.mp hS]
    simp
  | succ k ih=>
    intro S hS hup
    have dY:S.Nonempty:=Sb.mp (by omega)
    obtain ⟨t,J7,Jk⟩:= og S dY
    have abV:∀ t'∈S.erase t,∀ u,prec t' u→u∈S.erase t:=by intro t' jc u hu;have Qn:=X5 jc;have abY:=WE jc;refine Wh.mpr ⟨?_,hup t' Qn u hu⟩;rintro rfl;exact Ny _ _ (Jk t' Qn abY) hu
    have c_:(S.erase t).card=k:=by rw[RQ J7];omega
    have hK:=ih (S.erase t) c_ abV
    have hKL:ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n)))≤ZA (X '' (S:Set (Fin n))):=by apply ZW;rintro _ ⟨u,hu,rfl⟩;exact ⟨u,Yx.mpr (X5 (Yx.mp hu)),rfl⟩
    have hKs:ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n)))≤ZA (X '' {u | prec t u}):=by apply ZW;rintro _ ⟨u,hu,rfl⟩;have o7:=Yx.mp hu;exact ⟨u,Jk u (X5 o7) (WE o7),rfl⟩
    have hxL:X t∈ZA (X '' (S:Set (Fin n))):=ZD ⟨t,Yx.mpr J7,rfl⟩
    have eW :Zv
        (fun yk:ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n)))×
            Fin (q t)=>
          (⟨(yk.1:D)*X t^(yk.2:ℕ),mul_mem (hKL yk.1.2) (pow_mem hxL _)⟩:
            ZA (X '' (S:Set (Fin n))))):=by
      intro a b h
      have heq:(a.1:D)*X t^(a.2:ℕ)=(b.1:D)*X t^(b.2:ℕ):= congrArg Y4 h
      have hkk:(a.2:ℕ)=b.2:=by by_contra dY;rcases Nat.lt_or_gt_of_ne dY with (f8 | f8);(· have e1:X t^((b.2:ℕ) - a.2)=(b.1:D)⁻¹*a.1:=(by rw[pow_sub _ f8.le,eq_mul_inv_of_mul_eq heq];group);have cQ:X t^((b.2:ℕ) - a.2)∈ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))):=(by rw[e1];exact mul_mem (inv_mem b.1.2) a.1.2);have vP:=b.2.isLt;exact hnot t _ (by omega) (by omega) (hKs cQ));· have e1:X t^((a.2:ℕ) - b.2)=(a.1:D)⁻¹*b.1:=(by rw[pow_sub _ f8.le,eq_mul_inv_of_mul_eq heq.symm];group);have cQ:X t^((a.2:ℕ) - b.2)∈ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))):=(by rw[e1];exact mul_mem (inv_mem a.1.2) b.1.2);have ha2:=a.2.isLt;exact hnot t _ (by omega) (by omega) (hKs cQ)
      have hy:(a.1:D)=b.1:=by rw[hkk]at heq;exact Wd heq
      exact Vv (Zm hy) (YU hkk)
    have hc:=Z8 _ eW
    rw[W3,Xv]at hc
    calc ∏ u∈S,q u=(∏ u∈S.erase t,q u)*q t:=by
          rw[mul_comm,UR S q J7]
      _≤ZB (ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))))*q t:=Zi _ hK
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
def sW (d:aO) (t k:Fin d.n):Prop:=(d.lv t=0∧d.lv k=0∧t<k)∨(d.lv t=1∧k.val≤(d.df t).2.val)∨(2≤d.lv t∧k.val<d.s)
structure q9 (d:aO):Prop where
  mono:∀ t u:Fin d.n,t≤u→d.lv t≤d.lv u
  zO:d.s≤d.n
  core:∀ t:Fin d.n,t.val<d.s→d.lv t=0
  zC:∀ t,1≤d.lv t→d.lv (d.df t).1+1=d.lv t
  k_:∀ t,1≤d.lv t→(d.df t).2.val<d.s
  pU:∀ t,d.lv t=1→(d.df t).1< (d.df t).2
structure Valid (d:aO):Prop extends q9 d where
  Jm:∀ t u,d.b t u≠0→d.prec t u
  A8:∀ t k u,d.c t k u≠0→d.lv t<d.lv u
def Bounded (p:ℕ) (d:aO):Prop:=(∀ t u,d.b t u<p^d.a u)∧(∀ t k u,d.c t k u<p^d.a u)
lemma Gi (d:aO) (t:Fin d.n):¬ d.prec t t:=by unfold prec;omega
lemma Ci (d:aO) (t u:Fin d.n) (h:d.prec t u):¬ d.prec u t:=by
 unfold prec at *
 omega
lemma GO (d:aO) (S:Finset (Fin d.n)) (hS:S.Nonempty):∃ t∈S,∀ u∈S,u≠t→d.prec t u:=by obtain ⟨t0,ht0,aeg⟩:=Rd S d.lv hS;have hT:(S.filter (λu=>d.lv u=d.lv t0)).Nonempty:=⟨t0,ZI.mpr ⟨ht0,rfl⟩⟩;obtain ⟨t,htT,GW⟩:=UC _ (λu:Fin d.n=>u.val) hT;obtain ⟨J7,htl⟩:=ZI.mp htT;refine ⟨t,J7,λu huS qK=>?_⟩;have h1:=aeg u huS;unfold prec;by_cases hl:d.lv u=d.lv t0;(· have h2:=GW u (ZI.mpr ⟨huS,hl⟩);have h3:u.val≠t.val:=(λh=>qK (YU h));right;constructor;(· omega);· have jW:u.val≤t.val:=h2;omega);· left;omega
end aO
structure iO (p:ℕ) (d:aO) {G:Type u} [Group G] (X:Fin d.n→G):Prop where
  card:ZB G=p^(∑ t,d.a t)
  gen:ZA (ZF X)=⊤
  IE:∀ t,1≤d.lv t→X t=⁅X (d.df t).1,X (d.df t).2⁆
  pow:∀ t,X t^(p^d.a t)=gQ X (d.b t)
  EZ:∀ t k,d.lv t=0→d.lv k=0→t<k→⁅X t,X k⁆=gQ X (d.c t k)
  J_:∀ t k:Fin d.n,d.lv t=1→k.val≤(d.df t).2.val→⁅X t,X k⁆=gQ X (d.c t k)
  JM:∀ t k:Fin d.n,2≤d.lv t→k.val<d.s→⁅X t,X k⁆=gQ X (d.c t k)
end Data
section CardData
variable {D:Type u} [Group D]
abbrev je (d:aO) (Z:Fin d.n→D) (v:ℕ):Set D:=Z '' {t | d.lv t=v}
def dL (d:aO) (Z:Fin d.n→D) (k:ℕ):D:=if h:k<d.n then Z ⟨k,h⟩ else 1
lemma tQ (d:aO) (Z:Fin d.n→D) {k:ℕ} (h:k<d.n):dL d Z k=Z ⟨k,h⟩:=by unfold dL;rw[dif_pos h]
lemma Me (d:aO) (Z:Fin d.n→D) (k:Fin d.n):dL d Z k.val=Z k:=tQ d Z k.isLt
def KB (d:aO):Set (ℕ×ℕ):={ab | ∃ t,d.lv t=1∧ab=((d.df t).1.val,(d.df t).2.val)}
lemma zB (d:aO) {ab:ℕ×ℕ}:ab∈KB d↔∃ t,d.lv t=1∧ab=((d.df t).1.val,(d.df t).2.val):=Vr
lemma abJ (d:aO) (hd:d.q9) (t:Fin d.n) (ht:1≤d.lv t):(d.df t).1.val<t.val:=by have h1:=hd.zC t ht;by_contra afW;have h2:=hd.mono t (d.df t).1 (T8.mpr (by omega));omega
lemma o6 (d:aO) (hd:d.q9) (Z:Fin d.n→D) (lZ:∀ t,1≤d.lv t→Z t=⁅Z (d.df t).1,Z (d.df t).2⁆):∀ t,Z t∈lcs D (d.lv t):=by refine Lr ?_;intro t ih;by_cases h0:d.lv t=0;(· rw[h0,lcs_zero];exact ZQ _);· have h1:1≤d.lv t:=(by omega);have aec:=ih (d.df t).1 (abJ d hd t h1);rw[← hd.zC t h1,lZ t h1];exact a9 aec _
lemma C4 (d:aO) (hd:d.q9) (Z:Fin d.n→D) (d6:ZA (ZF Z)=⊤) (hN:∃ N,lcs D N=⊥) (lZ:∀ t,1≤d.lv t→Z t=⁅Z (d.df t).1,Z (d.df t).2⁆) (ab9:∀ i k,d.lv i=0→d.lv k=0→⁅Z i,Z k⁆∈ZA (je d Z 1)⊔lcs D 2) (acB:∀ t k:Fin d.n,d.lv t=1→k.val≤(d.df t).2.val→⁅Z t,Z k⁆∈ZA (je d Z 2)⊔lcs D 3) (abT:∀ t k:Fin d.n,2≤d.lv t→k.val<d.s→⁅Z t,Z k⁆∈ZA (je d Z (d.lv t+1))⊔lcs D (d.lv t+2)):∀ w,1≤w→lcs D w≤ZA (Z '' {u | w≤d.lv u}):=by
  have ko:= o6 d hd Z lZ
  have hu:∀ k:Fin d.n,dL d Z k.val=Z k:=Me d Z
  have hP:∀ ab∈KB d,ab.1<ab.2∧ab.2<d.s:=by intro ab hab;obtain ⟨t,ht,rfl⟩:=(zB d).mp hab;exact ⟨XQ.mp (hd.pU t ht),hd.k_ t (by omega)⟩
  have F5:je d Z 1=(λab:ℕ×ℕ=> ⁅dL d Z ab.1,dL d Z ab.2⁆) '' KB d:=by
    ext x;constructor
    · rintro ⟨t,ht,rfl⟩;have jc:d.lv t=1:=ht;refine ⟨((d.df t).1.val,(d.df t).2.val),(zB d).mpr ⟨t,jc,rfl⟩,?_⟩
      show ⁅dL d Z (d.df t).1.val,dL d Z (d.df t).2.val⁆=Z t
      rw[hu,hu,lZ t (by omega)]
    · rintro ⟨ab,hab,rfl⟩;obtain ⟨t,ht,rfl⟩:=(zB d).mp hab;refine ⟨t,ht,?_⟩
      show Z t=⁅dL d Z (d.df t).1.val,dL d Z (d.df t).2.val⁆
      rw[hu,hu];exact lZ t (by omega)
  have lY:∀ w,1≤w→∀ x∈je d Z (w+1),∃ y∈ZA (je d Z w),∃ b<d.s,x =⁅y,dL d Z b⁆:=(by intro w hw x hx;obtain ⟨t,ht,rfl⟩:=hx;have jc:d.lv t=w+1:=ht;have h1:1≤d.lv t:=(by omega);have ha:d.lv (d.df t).1=w:=(by have:=hd.zC t h1; omega);refine ⟨Z (d.df t).1,ZD ⟨(d.df t).1,ha,rfl⟩,(d.df t).2.val,hd.k_ t h1,?_⟩;rw[hu];exact lZ t h1);have Bk:ZA (je d Z 0)⊔lcs D 1=⊤:=(by rw[Yo, ← d6,ZE];rintro _ ⟨t,rfl⟩;by_cases h0:d.lv t=0;(· exact ZL (ZD ⟨t,h0,rfl⟩));· exact ZO (bC (D:=D) (show 1≤d.lv t by omega) (ko t)));have hH1:∀ x∈je d Z 0,∀ y∈je d Z 0,⁅x,y⁆∈ZA (je d Z 1)⊔lcs D 2:=by rintro _ ⟨i,hi,rfl⟩ _ ⟨k,hk,rfl⟩;exact ab9 i k hi hk
  have hH2:∀ ab∈KB d,∀ k≤ab.2,⁅⁅dL d Z ab.1,dL d Z ab.2⁆,dL d Z k⁆∈ZA (je d Z 2)⊔lcs D 3:=by
   intro ab hab k hk;obtain ⟨t,ht,rfl⟩:=(zB d).mp hab;have kW:k≤(d.df t).2.val:=hk;have CS:k<d.n:=by have:=hd.k_ t (by omega);have:=hd.zO;omega
   show ⁅⁅dL d Z (d.df t).1.val,dL d Z (d.df t).2.val⁆,dL d Z k⁆∈_
   rw[hu,hu, ← lZ t (by omega),tQ d Z CS];exact acB t ⟨k,CS⟩ ht kW
  have hH3:∀ w,2≤w→∀ x∈je d Z w,∀ k<d.s,⁅x,dL d Z k⁆∈ZA (je d Z (w+1))⊔lcs D (w+2):=(by rintro w hw _ ⟨t,ht,rfl⟩ k hk;have jc:d.lv t=w:=ht;have CS:k<d.n:=lt_of_lt_of_le hk hd.zO;rw[tQ d Z CS];have ab7:=abT t ⟨k,CS⟩ (by omega) hk;rwa[jc]at ab7);obtain ⟨N,hN⟩:=hN;have Nk:=KT d.s (dL d Z) (je d Z 0) (KB d) (je d Z) hP F5 lY Bk hH1 hH2 hH3 N hN;intro w hw;refine W0 (Nk w hw) ?_;rw[ZE];intro x hx;simp only[Set.mem_iUnion,OC,exists_prop]at hx;obtain ⟨v,hv,t,ht,rfl⟩:=hx;have jc:d.lv t=v:=ht;exact ZD ⟨t,(show w≤d.lv t by omega),rfl⟩
lemma KD [Finite D] {p:ℕ} (hp:0<p) (d:aO) (hd:d.Valid) (Z:Fin d.n→D) (d6:ZA (ZF Z)=⊤) (hN:∃ N,lcs D N=⊥) (lZ:∀ t,1≤d.lv t→Z t=⁅Z (d.df t).1,Z (d.df t).2⁆) (hpow:∀ t,Z t^(p^d.a t)∈ZA (Z '' {u | d.prec t u})) (hc0:∀ t k,d.lv t=0→d.lv k=0→t<k→⁅Z t,Z k⁆∈ZA (Z '' {u | d.lv t<d.lv u})) (l8:∀ t k:Fin d.n,d.lv t=1→k.val≤(d.df t).2.val→⁅Z t,Z k⁆∈ZA (Z '' {u | d.lv t<d.lv u})) (vX:∀ t k:Fin d.n,2≤d.lv t→k.val<d.s→⁅Z t,Z k⁆∈ZA (Z '' {u | d.lv t<d.lv u})):ZB D ≤p^(∑ t,d.a t):=by have ko:= o6 d hd.toq9 Z lZ;have qd:∀ (P Q:Fin d.n→Prop),(∀ u,P u→Q u)→ZA (Z '' {u | P u})≤ZA (Z '' {u | Q u}):=(λP Q h=>ZW (by rintro _ ⟨u,hu,rfl⟩; exact ⟨u,h u hu,rfl⟩));have Nj:∀ w,1≤w→ZA (Z '' {u | w≤d.lv u})≤ZA (je d Z w)⊔lcs D (w+1):=(by intro w hw;rw[ZE];rintro _ ⟨t,ht,rfl⟩;have jc:w≤d.lv t:=ht;rcases XZ w (d.lv t) with (afY | FQ);(· exact ZO (bC (D:=D) (show w+1≤d.lv t by omega) (ko t)));· exact ZL (ZD ⟨t,le_antisymm FQ jc,rfl⟩));have ab9:∀ i k,d.lv i=0→d.lv k=0→⁅Z i,Z k⁆∈ZA (je d Z 1)⊔lcs D 2:=(by intro i k gI kW;rcases UA i k with (hik | rfl | hki);(· exact Nj 1 YJ (qd _ _ (λu hu=>by omega) (hc0 i k gI kW hik)));(· rw[commutatorElement_self];exact one_mem _);· rw[← commutatorElement_inv];exact inv_mem (Nj 1 YJ (qd _ _ (λu hu=>by omega) (hc0 k i kW gI hki))));have acB:∀ t k:Fin d.n,d.lv t=1→k.val≤(d.df t).2.val→⁅Z t,Z k⁆∈ZA (je d Z 2)⊔lcs D 3:=(λt k ht hk=>Nj 2 (by omega) (qd _ _ (λu hu=>by omega) (l8 t k ht hk)));have abT:∀ t k:Fin d.n,2≤d.lv t→k.val<d.s→⁅Z t,Z k⁆∈ZA (je d Z (d.lv t+1))⊔lcs D (d.lv t+2):=(by intro t k ht hk;have ab7:=Nj (d.lv t+1) (by omega) (qd _ _ (λu hu=>by omega) (vX t k ht hk));rwa[show d.lv t+1+1=d.lv t+2 by omega]at ab7);have f9:=C4 d hd.toq9 Z d6 hN lZ ab9 acB abT;have tZ:∀ t u,d.prec t u→Z t *Z u*(Z t)⁻¹∈ZA (Z '' {u | d.prec t u}):=(by intro t u htu;have he:Z t *Z u*(Z t)⁻¹=⁅Z t,Z u⁆*Z u:=(by simp only[commutatorElement_def];group);rw[he];refine mul_mem ?_ (ZD ⟨u,htu,rfl⟩);have h1:= f9 (d.lv u+1) (by omega) (bF (Z t) (ko u));refine qd _ _ (λu' o7=>?_) h1;have afG:d.lv u+1≤d.lv u':= o7;have aeI:d.lv t<d.lv u∨(d.lv t=d.lv u∧u.val<t.val):=htu;exact XC (by omega));have c_:=x9 Z (λt=>p^d.a t) (λt=>Y8 hp _) d.prec d.Gi d.Ci d.GO hpow tZ Za (λ_ _ _ _=>Zd _);have qg:∏ t∈(Za:Finset (Fin d.n)),(λt=>p^d.a t) t=p^(∑ t,d.a t):=XF _ _ _;rw[Vc,Rg,d6,Yv]at c_;exact c_.trans (VG qg)
end CardData
section Rigid
variable {G G':Type u} [Group G] [Group G']
lemma Fp [Finite G] [Finite G'] [XP G] [XP G'] {p:ℕ} (hp:0<p) (d:aO) (hd:d.Valid) (X:Fin d.n→G) (X':Fin d.n→G') (h:iO p d X) (h':iO p d X'):ZB (diagSub X X')≤p^(∑ t,d.a t):=by
 have hF:∀ e,qO X X' (gQ (jF X X') e)=gQ X e:=λe=>aae _ _ _
 have hS:∀ e,qI X X' (gQ (jF X X') e)=gQ X' e:=λe=>aae _ _ _
 have nU:∀ (x:diagSub X X') (e:Fin d.n→ℕ),qO X X' x =gQ X e→ qI X X' x =gQ X' e→x =gQ (jF X X') e:=(by intro x e h1 h2;apply Qz X X';(· rw[h1,hF]);· rw[h2,hS]);refine KD hp d hd (jF X X') (Ja X X') ?_ ?_ ?_ ?_ ?_ ?_;(· exact Yl.mp inferInstance);· intro t ht;apply Qz X X';(· simp only[Yf,pH];exact h.IE t ht);· simp only[Yf,pQ];exact h'.IE t ht
 · intro t
   rw [nU (jF X X' t^(p^d.a t)) (d.b t) (by simp only[map_pow,pH]; exact h.pow t)
     (by simp only[map_pow,pQ]; exact h'.pow t)]
   exact wO _ _ _ (λu hu=>hd.Jm t u hu)
 · intro t k ht hk Qg
   rw [nU ⁅jF X X' t,jF X X' k⁆ (d.c t k) (by simp only[Yf,pH]; exact h.EZ t k ht hk Qg)
     (by simp only[Yf,pQ]; exact h'.EZ t k ht hk Qg)]
   exact wO _ _ _ (λu hu=>hd.A8 t k u hu)
 · intro t k ht hk
   rw [nU ⁅jF X X' t,jF X X' k⁆ (d.c t k) (by simp only[Yf,pH]; exact h.J_ t k ht hk)
     (by simp only[Yf,pQ]; exact h'.J_ t k ht hk)]
   exact wO _ _ _ (λu hu=>hd.A8 t k u hu)
 · intro t k ht hk
   rw [nU ⁅jF X X' t,jF X X' k⁆ (d.c t k) (by simp only[Yf,pH]; exact h.JM t k ht hk)
     (by simp only[Yf,pQ]; exact h'.JM t k ht hk)]
   exact wO _ _ _ (λu hu=>hd.A8 t k u hu)
lemma ME {p:ℕ} (hp:p.Prime) [Finite G] [Finite G'] (d:aO) (hd:d.Valid) (X:Fin d.n→G) (X':Fin d.n→G') (h:iO p d X) (h':iO p d X'):Nonempty (G≃*G'):=by have:Fact p.Prime:=⟨hp⟩;have:XP G:=(Z9 h.card).isNilpotent;have:XP G':=(Z9 h'.card).isNilpotent;have hK:=Fp hp.pos d hd X X' h h';have vh:TA (qO X X'):=(Nw X X' h.gen).bijective_of_nat_card_le (by rw[h.card]; exact hK);have vP:TA (qI X X'):=(Nv X X' h'.gen).bijective_of_nat_card_le (by rw[h'.card]; exact hK);exact ⟨(Ry (qO X X') vh).symm.trans (Ry (qI X X') vP)⟩
end Rigid
section Layers
variable {G:Type u} [Group G]
def jG (d:aO) (w j:ℕ):Set (Fin d.n):={u | w<d.lv u∨(w=d.lv u∧u.val<j)}
lemma d7 (d:aO) {w j:ℕ} {u:Fin d.n}:u∈jG d w j↔w<d.lv u∨(w=d.lv u∧u.val<j):=Vr
noncomputable def fD (p:ℕ) (d:aO) (X:Fin d.n→G) (t:Fin d.n):ℕ:=sInf {a:ℕ | X t^(p^a)∈ZA (X '' jG d (d.lv t) t.val)}
def CZ (p:ℕ) (d:aO) (X:Fin d.n→G) (w j:ℕ):Prop:=∀ z∈ZA (X '' jG d w j),∃ e:Fin d.n→ℕ,(∀ u,e u≠0→u∈jG d w j)∧(∀ u,e u<p^fD p d X u)∧z=gQ X e
variable {p m:ℕ} (d:aO) (X:Fin d.n→G)
lemma p9 [Finite G] (hG:ZB G=p^m) (t:Fin d.n):X t^(p^fD p d X t)∈ZA (X '' jG d (d.lv t) t.val):=by have dY:{a:ℕ | X t^(p^a)∈ZA (X '' jG d (d.lv t) t.val)}.Nonempty:=(by refine ⟨m,?_⟩;show X t^(p^m)∈ZA (X '' jG d (d.lv t) t.val);rw[← hG,T7];exact one_mem _);exact Ww dY
lemma aas [Finite G] (hp:p.Prime) (hG:ZB G=p^m) (t:Fin d.n) (k:ℕ) (C9:0<k) (hk:k<p^fD p d X t):X t^k∉ZA (X '' jG d (d.lv t) t.val):=by intro cQ;have h2:X t^(p^m)∈ZA (X '' jG d (d.lv t) t.val):=(by rw[← hG,T7];exact one_mem _);obtain ⟨e, -,he⟩:=(Yw hp).mp (Nat.gcd_dvd_right k (p^m));have h3:X t^(Nat.gcd k (p^m))∈ZA (X '' jG d (d.lv t) t.val):=(by have h4:X t^((Nat.gcd k (p^m):ℕ):ℤ)∈ZA (X '' jG d (d.lv t) t.val):=(by rw[OZ,Oj,Tz,Tz,Wt,Wt];exact mul_mem (Ol cQ _) (Ol h2 _));rwa[Wt]at h4);rw[he]at h3;have cT:fD p d X t≤e:=Wj h3;have xg:p^e∣k:=(by rw[← he];exact Nat.gcd_dvd_left k (p^m));have h5:p^e≤k:=Nat.le_of_dvd C9 xg;have h6:p^fD p d X t≤p^e:=Zq hp.pos cT;exact absurd (lt_of_lt_of_le (Vq h5 hk) h6) (Um _)
lemma Gp (ko:∀ t,X t∈lcs G (d.lv t)) (f9:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})) (w j:ℕ):(ZA (X '' jG d w j)).Normal:=by refine eo (n:=w) ?_ ?_;(· refine (f9 (w+1) (by omega)).trans (ZW ?_);rintro _ ⟨u,hu,rfl⟩;exact ⟨u,XC hu,rfl⟩);· rw[ZE];rintro _ ⟨u,hu,rfl⟩;have o7:=(d7 d).mp hu;exact bC (D:=G) (show w≤d.lv u by omega) (ko u)
lemma Ml {w j w' j':ℕ} (h:jG d w j=jG d w' j') (H:CZ p d X w' j'):CZ p d X w j:=by
 unfold CZ at *
 rw[h];exact H
lemma abo (hp:0<p) {w:ℕ} (j:ℕ) (h:∀ u:Fin d.n,d.lv u<w):CZ p d X w j:=by intro z hz;have adA:jG d w j= ∅ :=(by ext u;simp only[d7,UN,iff_false];have:=h u;omega);rw[adA,O0,RU,WX]at hz;refine ⟨λ_=> 0,λu hu=> (hu rfl).elim,λu=>Y8 hp _,?_⟩;rw[hz,acg]
lemma acl {w:ℕ} (H:CZ p d X (w+1) d.n):CZ p d X w 0:=by refine Ml d X ?_ H;ext u;simp only[d7];have:=u.isLt;constructor;(· intro h;omega);· intro h;omega
lemma acA [Finite G] (hp:p.Prime) (hG:ZB G=p^m) (hd:d.q9) (ko:∀ t,X t∈lcs G (d.lv t)) (f9:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})) {w j:ℕ} (hj:CZ p d X w j) (h0:CZ p d X w 0):CZ p d X w (j+1):=by
  have f8:∀ u v:Fin d.n,d.lv u<d.lv v→u<v:=by intro u v h;by_contra hc;have:=hd.mono v u (not_lt.mp hc);omega
  by_cases n5:∃ t:Fin d.n,t.val=j∧d.lv t=w
  swap;(· refine Ml d X ?_ hj;ext u;simp only[d7];constructor;(· rintro (h | ⟨h1,h2⟩);(· exact XC h);· refine XS ⟨h1,?_⟩;rcases XZ u.val j with (h3 | h3);(· exact h3);· exact absurd ⟨u,by omega,h1.symm⟩ n5);· rintro (h | ⟨h1,h2⟩);(· exact XC h);· exact XS ⟨h1,by omega⟩);obtain ⟨t,rfl,rfl⟩:=n5;intro z hz;have hq:0<p^fD p d X t:=Y8 hp.pos _;have hK:=Gp d X ko f9 (d.lv t) t.val;have hS:X '' jG d (d.lv t) (t.val+1)⊆insert (X t) ((ZA (X '' jG d (d.lv t) t.val):Subgroup G):Set G):=(by rintro _ ⟨u,hu,rfl⟩;by_cases qK:u=t;(· rw[qK];exact Rb _ _);· refine U7 _ (ZD ⟨u,?_,rfl⟩);have o7:=(d7 d).mp hu;have dY:u.val≠t.val:=(λh=>qK (YU h));exact (d7 d).mpr (by omega));obtain ⟨y,hy,k,rfl⟩:=qM _ (X t) _ hq (λy hy=>hK.conj_mem y hy (X t)) (p9 d X hG t) _ hS z hz
  obtain ⟨y',JZ,k',kW,hyk⟩:∃ y'∈ZA (X '' jG d (d.lv t) t.val),
      ∃ k'<p^fD p d X t,y *X t^k=y'*X t^k':=
    ⟨y *(X t^(p^fD p d X t))^(k/p^fD p d X t),
      mul_mem hy (pow_mem (p9 d X hG t) _),k % p^fD p d X t,VT _ hq,
      by rw[Uq, ← WP, ← XX,W7]⟩
  rw[hyk];obtain ⟨e',NL,ae7,rfl⟩:=hj y' JZ;have ow:gQ X e'=gQ X (λu=>if d.lv u=d.lv t then e' u else 0)*gQ X (λu=>if d.lv u=d.lv t then 0 else e' u):=(by rw[Lj];(· congr 1;funext u;simp only[Vz];split_ifs<;>simp);· intro u v hu hv;apply f8;have hu1:d.lv u=d.lv t:=(by by_contra hc;apply hu;show (if d.lv u=d.lv t then e' u else 0)=0;rw[if_neg hc]);have Qk:d.lv v≠d.lv t∧e' v≠0:=(by by_cases hc:d.lv v=d.lv t;(· exfalso;apply hv;show (if d.lv v=d.lv t then 0 else e' v)=0;rw[if_pos hc]);· refine ⟨hc,λh0=>hv ?_⟩;show (if d.lv v=d.lv t then 0 else e' v)=0;rw[if_neg hc,h0]);have:=(d7 d).mp (NL v Qk.2);omega);have aej:gQ X (λu=>if d.lv u=d.lv t then 0 else e' u)∈ZA (X '' jG d (d.lv t) 0):=(by refine wO X _ _ (λv hv=>?_);have Qk:d.lv v≠d.lv t∧e' v≠0:=(by by_cases hc:d.lv v=d.lv t;(· exfalso;apply hv;show (if d.lv v=d.lv t then 0 else e' v)=0;rw[if_pos hc]);· refine ⟨hc,λh0=>hv ?_⟩;show (if d.lv v=d.lv t then 0 else e' v)=0;rw[if_neg hc,h0]);have:=(d7 d).mp (NL v Qk.2);exact (d7 d).mpr (by omega));have hh:(X t^k')⁻¹*gQ X (λu=>if d.lv u=d.lv t then 0 else e' u)*X t^k'∈ZA (X '' jG d (d.lv t) 0):=(by have:=(Gp d X ko f9 (d.lv t) 0).conj_mem _ aej (X t^k')⁻¹;rwa[inv_inv]at this);obtain ⟨eH,hHS,hHb,hH⟩:=h0 _ hh;have h1:∀ u v,(λu=>if d.lv u=d.lv t then e' u else 0) u≠0→delta t k' v≠0→u<v:=(by intro u v hu hv;have hvt:v=t:=(by by_contra hc;apply hv;show (if v=t then k' else 0)=0;rw[if_neg hc]);have hu1:d.lv u=d.lv t∧e' u≠0:=(by by_cases hc:d.lv u=d.lv t;(· refine ⟨hc,λh0=>hu ?_⟩;show (if d.lv u=d.lv t then e' u else 0)=0;rw[if_pos hc,h0]);· exfalso;apply hu;show (if d.lv u=d.lv t then e' u else 0)=0;rw[if_neg hc]);have:=(d7 d).mp (NL u hu1.2);rw[hvt,XQ];omega);have h2:∀ u v,((λu=>if d.lv u=d.lv t then e' u else 0)+delta t k') u≠0→eH v≠0→u<v:=(by intro u v hu hv;apply f8;have L7:=(d7 d).mp (hHS v hv);have o7:d.lv u=d.lv t:=(by by_contra hc;have qK:u≠t:=(λh=>hc (by rw[h]));apply hu;simp only[Vz,delta,if_neg hc,if_neg qK,add_zero]);omega);refine ⟨(λu=>if d.lv u=d.lv t then e' u else 0)+delta t k'+eH,?_,?_,?_⟩;(· intro u hu;rw[d7];by_cases h3:eH u=0;(· by_cases qK:u=t;(· right;rw[qK];exact ⟨rfl,by omega⟩);· have hL:(if d.lv u=d.lv t then e' u else 0)≠0:=(by intro h0;apply hu;simp only[Vz,delta,if_neg qK,h3,add_zero,h0]);by_cases hc:d.lv u=d.lv t;(· rw[if_pos hc]at hL;have:=(d7 d).mp (NL u hL);omega);· rw[if_neg hc]at hL;exact absurd rfl hL);· have:=(d7 d).mp (hHS u h3);omega);(· intro u;show (if d.lv u=d.lv t then e' u else 0)+delta t k' u+eH u<p^fD p d X u;by_cases hc:d.lv u=d.lv t;(· have hH0:eH u=0:=(by by_contra dY;have:=(d7 d).mp (hHS u dY);omega);by_cases qK:u=t;(· have he0:e' u=0:=(by by_contra dY;have:=(d7 d).mp (NL u dY);rw[qK]at this;omega);rw[if_pos hc,he0,hH0,qK];simpa[delta] using kW);· rw[if_pos hc,hH0];simpa[delta,qK] using ae7 u);· have qK:u≠t:=(λh=>hc (by rw[h]));rw[if_neg hc];simpa[delta,qK] using hHb u);· rw[← Lj X _ eH h2, ← Lj X _ (delta t k') h1,L6, ← hH,ow];group
lemma Lc [Finite G] (hp:p.Prime) (hG:ZB G=p^m) (hd:d.q9) (ko:∀ t,X t∈lcs G (d.lv t)) (f9:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})):∀ w j,CZ p d X w j:=by
  obtain ⟨M,hM⟩:∃ M,∀ u:Fin d.n,d.lv u<M:=⟨Za.sup d.lv+1,λu=>VK (Ot (Zd u))⟩
  have key:∀ k w,M≤w+k→∀ j,CZ p d X w j:=by
   intro k;induction k with
   | zero=>
     intro w hw j
     exact abo d X hp.pos j (λu=>lt_of_lt_of_le (hM u) (by omega))
   | succ k ih=>
     intro w hw
     have h0:CZ p d X w 0:=acl d X (ih (w+1) (by omega) d.n)
     intro j
     induction j with
     | zero=>exact h0
     | succ j ihj=>exact acA d X hp hG hd ko f9 ihj h0
  exact λw j=>key M w (by omega) j
lemma KY [Finite G] (hp:p.Prime) (hG:ZB G=p^m) (d6:ZA (ZF X)=⊤) (ko:∀ t,X t∈lcs G (d.lv t)) (f9:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})):ZB G=p^(∑ t,fD p d X t):=by have qg:∏ t∈(Za:Finset (Fin d.n)),(λt=>p^fD p d X t) t=p^(∑ t,fD p d X t):=XF _ _ _;have tZ:∀ t u,d.prec t u→X t *X u*(X t)⁻¹∈ZA (X '' {u | d.prec t u}):=(by intro t u htu;have he:X t *X u*(X t)⁻¹=⁅X t,X u⁆*X u:=(by simp only[commutatorElement_def];group);rw[he];refine mul_mem ?_ (ZD ⟨u,htu,rfl⟩);have h1:= f9 (d.lv u+1) (by omega) (bF (X t) (ko u));refine ZW ?_ h1;rintro _ ⟨u',o7,rfl⟩;refine ⟨u',?_,rfl⟩;have afG:d.lv u+1≤d.lv u':= o7;have aeI:d.lv t<d.lv u∨(d.lv t=d.lv u∧u.val<t.val):=htu;exact XC (by omega));have cT:=x9 X (λt=>p^fD p d X t) (λt=>Y8 hp.pos _) d.prec d.Gi d.Ci d.GO (λt=>p9 d X hG t) tZ Za (λ_ _ _ _=>Zd _);have FQ:=Jy X (λt=>p^fD p d X t) d.prec d.Ci d.GO (λt k C9 hk=>aas d X hp hG t k C9 hk) Za (λ_ _ _ _=>Zd _);rw[Vc,Rg,d6,Yv]at cT FQ;rw[← qg];exact le_antisymm cT FQ
lemma MY [Finite G] (hp:p.Prime) (hG:ZB G=p^m) (hd:d.q9)
    (d6:ZA (ZF X)=⊤)
    (lZ:∀ t,1≤d.lv t→X t=⁅X (d.df t).1,X (d.df t).2⁆)
    (f9:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})):
    ∃ (b:Fin d.n→Fin d.n→ℕ) (c:Fin d.n→Fin d.n→Fin d.n→ℕ),
      ({ d with a:= fD p d X,b:=b,c:= c }:aO).Valid∧
      ({ d with a:= fD p d X,b:=b,c:= c }:aO).Bounded p∧
      iO p ({ d with a:= fD p d X,b:=b,c:= c }:aO) X:=by
  have ko:= o6 d hd X lZ
  have hnf:=Lc d X hp hG hd ko f9
  have hb:∀ t,∃ e:Fin d.n→ℕ,(∀ u,e u≠0→d.prec t u)∧(∀ u,e u<p^fD p d X u)∧X t^(p^fD p d X t)=gQ X e:=λt=>hnf (d.lv t) t.val _ (p9 d X hG t)
  have hc:∀ t k,∃ e:Fin d.n→ℕ,(∀ u,e u≠0→d.lv t<d.lv u)∧(∀ u,e u<p^fD p d X u)∧⁅X t,X k⁆=gQ X e:=by intro t k;have cQ:⁅X t,X k⁆∈ZA (X '' jG d (d.lv t) 0):=(by have h1:= f9 (d.lv t+1) (by omega) (a9 (ko t) (X k));refine ZW ?_ h1;rintro _ ⟨u,hu,rfl⟩;exact ⟨u,XC hu,rfl⟩);obtain ⟨e,he1,he2,he3⟩:=hnf _ _ _ cQ;refine ⟨e,λu hu=>?_,he2,he3⟩;have:=(d7 d).mp (he1 u hu);omega
  choose b hb using hb
  choose c hc using hc
  refine ⟨b,c,?_,⟨λt u=> (hb t).2.1 u,λt k u=> (hc t k).2.1 u⟩,?_⟩
  · exact ⟨⟨hd.mono,hd.zO,hd.core,hd.zC,hd.k_,hd.pU⟩,λt u h=> (hb t).1 u h,λt k u h=> (hc t k).1 u h⟩
  · exact ⟨KY d X hp hG d6 ko f9,d6,lZ,λt=> (hb t).2.2,λt k _ _ _=> (hc t k).2.2,λt k _ _=> (hc t k).2.2,λt k _ _=> (hc t k).2.2⟩
end Layers
section Frattini
variable {G:Type u} [Group G]
def adR (A B:Subgroup G) [B.Normal] (p:ℕ)
    (hc:∀ x∈A,∀ y∈A,ZG B x*ZG B y=
      ZG B y *ZG B x):Subgroup (G⧸B) where
  carrier :={z | ∃ a∈A,z=ZG B a^p}
  mul_mem':=by rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩;show ∃ c∈A,ZG B a^p*ZG B b^p=ZG B c^p;refine ⟨a*b,A.mul_mem ha hb,?_⟩;rw[YN,Commute.mul_pow (hc a ha b hb) p]
  one_mem':=by
    show ∃ c∈A,(1:G⧸B)=ZG B c^p
    exact ⟨1,A.one_mem,by rw[WO,one_pow]⟩
  inv_mem':=by
    rintro _ ⟨a,ha,rfl⟩
    show ∃ c∈A,(ZG B a^p)⁻¹=ZG B c^p
    exact ⟨a⁻¹,A.inv_mem ha,by rw[WA,inv_pow]⟩
lemma DK [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) (A B:Subgroup G) [B.Normal] (Nq:∀ x∈A,∀ y∈A,⁅x,y⁆∈B) (h:A≤B⊔ZA (ZF (λg:A=> (g:G)^p))):A≤B:=by
  classical
  have:Fact p.Prime:=⟨hp⟩;have:Finite (G⧸B):=Zl _ (YP B);have kq:∀ g:G,ZG B g=1↔g∈B:=λg=>by rw[← Zn,Yd]
  have hc:∀ x∈A,∀ y∈A,ZG B x*ZG B y=ZG B y *ZG B x:=by
   intro x hx y hy
   have h1:ZG B ⁅x,y⁆=1:=(kq _).mpr (Nq x hx y hy)
   rw[Yf]at h1;exact commutatorElement_eq_one_iff_mul_comm.mp h1
  have cT:A≤(adR A B p hc).comap (ZG B):=by
   refine h.trans (sup_le ?_ ?_)
   · intro b hb
     show ∃ a'∈A,ZG B b=ZG B a' ^p
     exact ⟨1,A.one_mem,by rw[WO,one_pow,(kq b).mpr hb]⟩
   · rw[ZE];rintro _ ⟨g,rfl⟩
     show ∃ a'∈A,ZG B ((g:G)^p)=ZG B a' ^p
     exact ⟨g,g.2,by rw[map_pow]⟩
  have hAQ:∀ a∈A,∃ a'∈A,ZG B a=ZG B a' ^p:=(λa ha=>cT ha);have kB:Zt (λz:A.map (ZG B)=> (⟨(z:G⧸B)^p,pow_mem z.2 p⟩:A.map (ZG B))):=(by rintro ⟨y,hy⟩;obtain ⟨a,ha,rfl⟩:=Zp.mp hy;obtain ⟨a',v6,he⟩:=hAQ a ha;exact ⟨⟨ZG B a',V8 _ v6⟩,Zm he.symm⟩);have eW:=Finite.injective_iff_surjective.mpr kB;intro a ha;rw[← kq];by_contra dY;obtain ⟨k,hk⟩:=(Z9 hG).to_quotient B (ZG B a)
  have n5:∃ k,ZG B a^p^k=1:=⟨k,hk⟩
  obtain ⟨k0,n7,og⟩:∃ k0,ZG B a^p^k0=1∧∀ j<k0,ZG B a^p^j≠1:=⟨Nat.find n5,Nat.find_spec n5,λj hj=>Nat.find_min n5 hj⟩;have C9:k0≠0:=(by rintro rfl;rw[XB,pow_one]at n7;exact dY n7);have hz:(ZG B a^p^(k0 - 1))^p=1:=(by rw[← WP, ← X8,show k0 - 1+1=k0 by omega,n7]);have hzA:ZG B a^p^(k0 - 1)∈A.map (ZG B):=pow_mem (V8 _ ha) _;have heq:(⟨_,hzA⟩:A.map (ZG B))=⟨1,one_mem _⟩:=(by apply eW;apply Zm;show (ZG B a^p^(k0 - 1))^p=(1:G⧸B)^p;rw[hz,one_pow]);exact og (k0 - 1) (by omega) (congrArg Y4 heq)
def dH (p:ℕ) (G:Type u) [Group G]:ℕ→ Subgroup G
  | 0=>cD p G
  | w+1=>lcs G (w+2)⊔ZA (ZF (λg:lcs G (w+1)=> (g:G)^p))
lemma dK (p:ℕ):∀ w,lcs G (w+1)≤dH p G w
  | 0=>by show lcs G 1≤ cD p G;rw[← dE];exact YB
  | _+1=>Wr
lemma pW (p:ℕ) (w:ℕ):dH p G (w+1)≤lcs G (w+1):=by show lcs G (w+2)⊔ZA (ZF (λg:lcs G (w+1)=> (g:G)^p))≤lcs G (w+1);refine sup_le (bC (by omega)) ?_;rw[ZE];rintro _ ⟨g,rfl⟩;exact pow_mem g.2 p
lemma rG (p:ℕ):∀ (w:ℕ) (x:G),x∈lcs G w→x^p∈dH p G w
  | 0,x,_=>gP p x
  | w+1,x,hx =>ZO (ZD ⟨⟨x,hx⟩,rfl⟩)
lemma j7 (p:ℕ) (w:ℕ) (T:Set G) (hT:T⊆lcs G w):(ZA T⊔dH p G w).Normal:=by rcases w with (_ | w);(· exact rP ((dK p 0).trans YB));· exact eo (n:=w+1) ((dK p (w+1)).trans YB) (sup_le ((ZE _).mpr hT) (pW p w))
lemma B4 [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) (w:ℕ) (T:Set G) (hT:T⊆lcs G (w+1)) (h:lcs G (w+1)≤ZA T⊔dH p G (w+1)):lcs G (w+1)≤ZA T⊔lcs G (w+2):=by
 have hN:(ZA T⊔lcs G (w+2)).Normal:=eo (n:=w+1) YB (sup_le ((ZE _).mpr hT) (bC (by omega)));refine DK hp hG (lcs G (w+1)) _ ?_ ?_
 · intro x hx y hy;have h1:=d8 hx hy
   exact ZO
     (bC (D:=G) (show w+2≤w+1+(w+1)+1 by omega) h1)
 · rw[sup_assoc];exact h
lemma lQ [Finite G] {p:ℕ} (hp:0<p) (M:Subgroup G) (x:ℕ→G) (hN:∀ j,(ZA (x '' ZJ j)⊔M).Normal) (Mt:∀ j,x j^p∈M):∀ j,ZB (ZA (x '' ZJ j)⊔M:Subgroup G)≤p^j*ZB M:=by
 intro j;induction j with
 | zero=>
   have cT:ZA (x '' ZJ 0)⊔M≤M:=by refine sup_le ?_ YJ;rw[ZE];rintro _ ⟨i,hi,rfl⟩;exact absurd (Y5.mp hi) (Xq i)
   rw[XB,W6]
   exact YK cT
 | succ j ih=>
   have:=hN j
   have cT:ZA (x '' ZJ (j+1))⊔M≤(ZA (x '' ZJ j)⊔M)⊔YZ (x j):=by refine sup_le ?_ (YB.trans Wr);rw[ZE];rintro _ ⟨i,hi,rfl⟩;have gI:i<j+1:=Y5.mp hi;by_cases hij:i<j;(· exact ZL (ZL (ZD ⟨i,Y5.mpr hij,rfl⟩)));· rw[show i=j by omega];exact ZO (Xl (x j))
   have h1:=YK cT
   have h2:=sI (K:=ZA (x '' ZJ j)⊔M) hp (ZO (Mt j))
   have h3:p*ZB (ZA (x '' ZJ j)⊔M:Subgroup G)≤p*(p^j*ZB M):=Zw YJ ih
   have e:p*(p^j*ZB M)=p^(j+1)*ZB M:=by rw[X8];ring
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
lemma rV (c:ℕ→G) (K:Subgroup G) (j:ℕ):
    (dD c K (j+1)=dD c K j∧c j∈ZA (c '' (dD c K j:Set ℕ))⊔K)∨
    (dD c K (j+1)=insert j (dD c K j)∧
      c j∉ZA (c '' (dD c K j:Set ℕ))⊔K):=by
 by_cases h:c j∈ZA (c '' (dD c K j:Set ℕ))⊔K
 · left;refine ⟨?_,h⟩;simp only[dD,if_pos h]
 · right;refine ⟨?_,h⟩;simp only[dD,if_neg h]
lemma qw (c:ℕ→G) (K:Subgroup G):∀ j,∀ i∈dD c K j,i<j
  | 0,i,hi=>by simp[dD]at hi
  | j+1,i,hi=>by rcases rV c K j with (⟨h, -⟩ | ⟨h, -⟩);(· rw[h]at hi;exact Oa (qw c K j i hi));· rw[h,OD]at hi;rcases hi with (rfl | hi);(· exact Xf _);· exact Oa (qw c K j i hi)
lemma qX (c:ℕ→G) (K:Subgroup G):
    ∀ d j i,i<j→(i∈dD c K (j+d)↔i∈dD c K j)
  | 0,_,_,_=>Vr
  | d+1,j,i,hij=>by rw[← qX c K d j i hij,show j+(d+1)=j+d+1 by omega];rcases rV c K (j+d) with (⟨h, -⟩ | ⟨h, -⟩);(· rw[h]);· rw[h,OD];constructor;(· rintro (h' | h');(· exact absurd h' (by omega));· exact h');· exact XS
lemma Mw (c:ℕ→G) (K:Subgroup G):
    ∀ j,∀ i<j,c i∈ZA (c '' (dD c K j:Set ℕ))⊔K
  | 0,i,hi=>absurd hi (Xq i)
  | j+1,i,hi=>by have qd:ZA (c '' (dD c K j:Set ℕ))⊔K≤ZA (c '' (dD c K (j+1):Set ℕ))⊔K:=(by refine sup_le_sup_right (ZW (TE ?_)) K;intro x hx;rcases rV c K j with (⟨h, -⟩ | ⟨h, -⟩);(· rw[h];exact hx);· rw[h,V0];exact U7 _ hx);by_cases hij:i<j;(· exact qd (Mw c K j i hij));· have aaU:i=j:=(by omega);subst aaU;rcases rV c K i with (⟨-,h'⟩ | ⟨h, -⟩);(· exact qd h');· refine ZL (ZD ⟨i,?_,rfl⟩);rw[h,V0];exact Rb _ _
lemma aap (c:ℕ→G) (K:Subgroup G) {j i:ℕ} (hi:i∈dD c K j):c i∉ZA (c '' (dD c K i:Set ℕ))⊔K:=by
 have hij:=qw c K j i hi
 obtain ⟨d,rfl⟩:∃ d,j=i+1+d:=⟨j - (i+1),by omega⟩
 have h1:i∈dD c K (i+1):=(qX c K d (i+1) i (Xf i)).mp hi;rcases rV c K i with (⟨h, -⟩ | ⟨-,h'⟩);(· rw[h]at h1;exact absurd (qw c K i i h1) (Um i));· exact h'
noncomputable def ez (S:Finset ℕ) (i:ℕ):ℕ:=
  if h:i<S.card then S.orderEmbOfFin rfl ⟨i,h⟩ else 0
lemma yJ (S:Finset ℕ) {i:ℕ} (h:i<S.card):ez S i∈S:=by unfold ez;rw[dif_pos h];exact Finset.orderEmbOfFin_mem S rfl _
lemma Cr (S:Finset ℕ) {i j:ℕ} (hij:i<j) (hj:j<S.card):ez S i<ez S j:=by unfold ez;rw[dif_pos (U6 hij hj),dif_pos hj];exact (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)
lemma acD (S:Finset ℕ) {i j:ℕ} (hij:i≤j) (hj:j<S.card):ez S i≤ez S j:=by rcases XZ i j with (h | h);(· exact (Cr S h hj).le);· have aaU:i=j:=(by omega);subst aaU;exact YJ
lemma abD (S:Finset ℕ) {i j:ℕ} (hi:i<S.card) (hj:j<S.card) (h:ez S i=ez S j):i=j:=by rcases UA i j with (h' | h' | h');(· exact absurd h (Cr S h' hj).ne);(· exact h');· exact absurd h (Cr S h' hi).ne'
lemma aao (S:Finset ℕ) {x:ℕ} (hx:x∈S):∃ i<S.card,ez S i=x:=by have hr :x∈ZF (S.orderEmbOfFin rfl):=(by rw[Vi];exact hx);obtain ⟨⟨i,hi⟩,rfl⟩:=hr;refine ⟨i,hi,?_⟩;unfold ez;rw[dif_pos hi]
structure lP (G:Type u) where
  r :ℕ
  x:ℕ→G
  l6:ℕ→ℕ
  gJ:ℕ→ℕ
noncomputable def jU (c:ℕ→G) (K:Subgroup G) (N:ℕ) (pa co:ℕ→ℕ):lP G where
  r :=(dD c K N).card
  x:=λi=>if i< (dD c K N).card then c (ez (dD c K N) i) else 1
  l6:=λi=>pa (ez (dD c K N) i)
  gJ:=λi=>co (ez (dD c K N) i)
variable (c:ℕ→G) (K:Subgroup G) (N:ℕ) (pa co:ℕ→ℕ)
lemma DS {i:ℕ} (hi:i< (dD c K N).card):(jU c K N pa co).x i= c (ez (dD c K N) i):=if_pos hi
lemma Nu (i:ℕ):(jU c K N pa co).x i= c (ez (dD c K N) i)∨(jU c K N pa co).x i=1:=by by_cases hi:i< (dD c K N).card;(· exact XC (if_pos hi));· exact XS (if_neg hi)
lemma DJ {i i':ℕ} (hi:i< (dD c K N).card) (gI:i'< i):ez (dD c K N) i'∈dD c K (ez (dD c K N) i):=by have h1:=Cr (dD c K N) gI hi;have h2:=qw c K N _ (yJ _ hi);have h3:=yJ (dD c K N) (U6 gI hi);have h4:=qX c K (N - ez (dD c K N) i) (ez (dD c K N) i) _ h1;rw[show ez (dD c K N) i+(N - ez (dD c K N) i)=N by omega]at h4;exact h4.mp h3
lemma wC {i:ℕ} (hi:i< (jU c K N pa co).r):(jU c K N pa co).x i∉ZA ((jU c K N pa co).x '' ZJ i)⊔K:=by intro cQ;have gI:i< (dD c K N).card:=hi;rw[DS c K N pa co gI]at cQ;apply aap c K (yJ (dD c K N) gI);refine (sup_le_sup_right (ZW ?_) K) cQ;rintro _ ⟨i',N5,rfl⟩;have aaN:i'< i:=N5;refine ⟨ez (dD c K N) i',DJ c K N gI aaN,?_⟩;exact (DS c K N pa co (U6 aaN gI)).symm
lemma DB {J:ℕ} (hJ:J≤N) {j:ℕ} (hj:j<J):
    c j∈ZA ((jU c K N pa co).x ''
      {i | i< (dD c K N).card∧ez (dD c K N) i<J})⊔K:=by
  refine (sup_le_sup_right (ZW ?_) K) (Mw c K J j hj)
  rintro _ ⟨y,hy,rfl⟩
  have hyJ:y<J:=qw c K J y hy
  have hyS:y∈dD c K N:=by have h1:=qX c K (N - J) J y hyJ;rw[show J+(N - J)=N by omega]at h1;exact h1.mpr hy
  obtain ⟨i,hi,rfl⟩:=aao _ hyS
  exact ⟨i,⟨hi,hyJ⟩,DS c K N pa co hi⟩
lemma ML {j:ℕ} (hj:j<N):c j∈ZA ((jU c K N pa co).x '' ZJ (jU c K N pa co).r)⊔K:=by refine (sup_le_sup_right (ZW ?_) K) (DB c K N pa co YJ hj);rintro _ ⟨i,⟨hi, -⟩,rfl⟩;exact ⟨i,hi,rfl⟩
end Greedy
section TheoremL
variable {G:Type u} [Group G]
def wX (s:ℕ) (u:ℕ→G):ℕ→ Set G
  | 0=> ∅
  | 1=> (λab:ℕ×ℕ=> ⁅u ab.1,u ab.2⁆) '' {ab | ab.1<ab.2∧ab.2<s}
  | w+2=> {x | ∃ y∈ZA (wX s u (w+1)),∃ b<s,x =⁅y,u b⁆}
lemma Iw (s:ℕ) (u:ℕ→G):∀ w,wX s u (w+1)⊆(lcs G (w+1):Set G)
  | 0=>by rintro _ ⟨ab, -,rfl⟩;exact cI _ _
  | w+1=>by rintro _ ⟨y,hy,b, -,rfl⟩;have JZ:y∈lcs G (w+1):=(ZE _).mpr (Iw s u w) hy;exact a9 JZ _
lemma acH (s:ℕ) (u:ℕ→G) (H1:Set G) (Bk:ZA H1⊔lcs G 1=⊤) (dC:lcs G 1≤ZA (wX s u 1)⊔lcs G 2):∀ w,1≤w→lcs G w≤ZA (wX s u w)⊔lcs G (w+1):=by
 refine LY s u H1 {ab | ab.1<ab.2∧ab.2<s} (wX s u) (λab hab=>hab) rfl ?_ Bk ?_ ?_ ?_
 · intro w hw x hx
   obtain ⟨w',rfl⟩:∃ w',w=w'+1:=⟨w - 1,by omega⟩
   exact hx
 · intro x _ y _;exact dC (cI x y)
 · intro ab hab k hk;have kW:k<s:=Vq hk hab.2;refine ZL (ZD ?_)
   show ⁅⁅u ab.1,u ab.2⁆,u k⁆∈wX s u (0+2)
   exact ⟨⁅u ab.1,u ab.2⁆,ZD ⟨ab,hab,rfl⟩,k,kW,rfl⟩
 · intro w hw x hx k hk
   obtain ⟨w',rfl⟩:∃ w',w=w'+1:=⟨w - 1,by omega⟩
   refine ZL (ZD ?_)
   show ⁅x,u k⁆∈wX s u (w'+2)
   exact ⟨x,ZD hx,k,hk,rfl⟩
end TheoremL
section Layers2
variable {G:Type u} [Group G]
def f6 (s w j:ℕ):ℕ:=if w=0 then j % s else j/s
def fO (s w j:ℕ):ℕ:=if w=0 then j/s else j % s
def dV (s:ℕ) (u:ℕ→G) (w:ℕ) (L:lP G) (j:ℕ):G:=
  if (w=0∧¬ f6 s w j<fO s w j)∨(w=1∧L.gJ (f6 s w j)<fO s w j) then 1
  else ⁅L.x (f6 s w j),u (fO s w j)⁆
def cN (s w:ℕ) (L:lP G):ℕ:=if w=0 then s*s else L.r*s
lemma uL {s j:ℕ}:f6 s 0 j=j % s:=if_pos rfl
lemma vk {s j:ℕ}:fO s 0 j=j/s:=if_pos rfl
lemma EK {s:ℕ} {L:lP G}:cN s 0 L=s*s:=if_pos rfl
lemma Lq {s w j:ℕ} (hw:w≠0):f6 s w j=j/s:=if_neg hw
lemma Lk {s w j:ℕ} (hw:w≠0):fO s w j=j % s:=if_neg hw
lemma acQ {s w:ℕ} {L:lP G} (hw:w≠0):cN s w L=L.r*s:=if_neg hw
lemma abj (s:ℕ) (u:ℕ→G) (w:ℕ) (L:lP G) (j:ℕ) (h:¬ (w=0∧L.gJ (j/s)<j % s)):dV s u (w+1) L j=⁅L.x (j/s),u (j % s)⁆:=by unfold dV;have hn:¬ ((w+1=0∧¬ f6 s (w+1) j<fO s (w+1) j)∨(w+1=1∧L.gJ (f6 s (w+1) j)<fO s (w+1) j)):=(by rintro (h' | h');(· exact absurd h'.1 (by omega));· rw[Lq (show w+1≠0 by omega),Lk (show w+1≠0 by omega)]at h';obtain ⟨n9,jW⟩:=h';exact h ⟨by omega,jW⟩);rw[if_neg hn,Lq (show w+1≠0 by omega),Lk (show w+1≠0 by omega)]
lemma JP (s:ℕ) (u:ℕ→G) (L:lP G) {j:ℕ} (h:j % s<j/s):dV s u 0 L j=⁅L.x (j % s),u (j/s)⁆:=by unfold dV;have hn:¬ (((0:ℕ)=0∧¬ f6 s 0 j<fO s 0 j)∨((0:ℕ)=1∧L.gJ (f6 s 0 j)<fO s 0 j)):=(by rintro (h' | h');(· exact h'.2 (by rw[uL,vk]; exact h));· exact Nat.zero_ne_one h'.1);rw[if_neg hn,uL,vk]
lemma aad {s A a b:ℕ} (ha:a<A) (hb:b<s):a*s+b<A*s:=lt_of_lt_of_le (Vk hb _) (by rw[← Nat.succ_mul]; exact Zi _ ha)
lemma B8 {s a b:ℕ} (hb:b<s):(a*s+b)/s=a:=by rw[add_comm,Nat.add_mul_div_right _ _ (by omega:0<s),Nat.div_eq_of_lt hb,zero_add]
lemma BZ {s a b:ℕ} (hb:b<s):(a*s+b) % s=b:=by rw[add_comm,Nat.add_mul_mod_self_right,WD hb]
lemma MO (s:ℕ) (u:ℕ→G) (hs:0<s) (w:ℕ) (L:lP G)
    (hr :w=0→s≤L.r) (K:Subgroup G) {i:ℕ}
    (hi:i< (jU (dV s u w L) K (cN s w L) (f6 s w) (fO s w)).r):
    (jU (dV s u w L) K (cN s w L) (f6 s w) (fO s w)).l6 i<L.r∧
    (jU (dV s u w L) K (cN s w L) (f6 s w) (fO s w)).gJ i<s∧
    (w=0→(jU (dV s u w L) K (cN s w L) (f6 s w) (fO s w)).l6 i< (jU (dV s u w L) K (cN s w L) (f6 s w) (fO s w)).gJ i)∧
    (jU (dV s u w L) K (cN s w L) (f6 s w) (fO s w)).x i=
      ⁅L.x ((jU (dV s u w L) K (cN s w L) (f6 s w) (fO s w)).l6 i),
        u ((jU (dV s u w L) K (cN s w L) (f6 s w) (fO s w)).gJ i)⁆:=by
 have i6:=wC (dV s u w L) K (cN s w L) (f6 s w) (fO s w) hi
 have gI:i< (dD (dV s u w L) K (cN s w L)).card:=hi
 have hj:=qw (dV s u w L) K (cN s w L) _ (yJ _ gI)
 have hx:=DS (dV s u w L) K (cN s w L) (f6 s w) (fO s w) gI
 have dY:dV s u w L (ez (dD (dV s u w L) K (cN s w L)) i)≠1:=by intro h1;apply i6;rw[hx,h1];exact one_mem _
 have e1:(jU (dV s u w L) K (cN s w L) (f6 s w) (fO s w)).l6 i= f6 s w (ez (dD (dV s u w L) K (cN s w L)) i):=rfl
 have e2:(jU (dV s u w L) K (cN s w L) (f6 s w) (fO s w)).gJ i= fO s w (ez (dD (dV s u w L) K (cN s w L)) i):=rfl
 rw[e1,e2,hx]
 generalize ez (dD (dV s u w L) K (cN s w L)) i=j at hj dY⊢
 have ade:¬ ((w=0∧¬ f6 s w j<fO s w j)∨(w=1∧L.gJ (f6 s w j)<fO s w j)):=by intro hc;apply dY;unfold dV;rw[if_pos hc]
 have hcv:¬ (w=0∧¬ f6 s w j<fO s w j):=λhc=>ade (XC hc)
 have afr :dV s u w L j=⁅L.x (f6 s w j),u (fO s w j)⁆:=by unfold dV;rw[if_neg ade]
 refine ⟨?_,?_,?_,afr⟩
 · by_cases hw:w=0;(· subst hw;rw[uL];have h1:j % s<s:=VT _ hs;have h2:=hr rfl;omega);· rw[acQ hw]at hj;rw[Lq hw];exact (VS hs).mpr hj
 · by_cases hw:w=0;(· subst hw;rw[EK]at hj;rw[vk];exact (VS hs).mpr hj);· rw[Lk hw];exact VT _ hs
 · intro hw;by_contra hc;exact hcv ⟨hw,hc⟩
lemma Qv (s:ℕ) (u:ℕ→G) (L:lP G) (K:Subgroup G) {i:ℕ}
    (hi:i< (jU (dV s u 1 L) K (cN s 1 L) (f6 s 1) (fO s 1)).r):
    ¬ L.gJ ((jU (dV s u 1 L) K (cN s 1 L) (f6 s 1) (fO s 1)).l6 i)<
      (jU (dV s u 1 L) K (cN s 1 L) (f6 s 1) (fO s 1)).gJ i:=by
 have i6:=wC (dV s u 1 L) K (cN s 1 L) (f6 s 1) (fO s 1) hi
 have gI:i< (dD (dV s u 1 L) K (cN s 1 L)).card:=hi
 have hx:=DS (dV s u 1 L) K (cN s 1 L) (f6 s 1) (fO s 1) gI
 intro f8
 apply i6
 rw[hx]
 have hc:((1:ℕ)=0∧¬ f6 s 1 (ez (dD (dV s u 1 L) K (cN s 1 L)) i)<fO s 1 (ez (dD (dV s u 1 L) K (cN s 1 L)) i))∨((1:ℕ)=1∧L.gJ (f6 s 1 (ez (dD (dV s u 1 L) K (cN s 1 L)) i))<fO s 1 (ez (dD (dV s u 1 L) K (cN s 1 L)) i)):=XS ⟨rfl,f8⟩
 have h1:dV s u 1 L (ez (dD (dV s u 1 L) K (cN s 1 L)) i)=1:=if_pos hc
 rw[h1]
 exact one_mem _
lemma zP (g y:G) (hg:g∈lcs G 1) (n:ℕ):⁅g^n,y⁆*(⁅g,y⁆^n)⁻¹∈lcs G 3:=by
 induction n with
 | zero=>simp
 | succ n ih=>
   have hc:⁅g,⁅g^n,y⁆⁆∈lcs G 3:=
     bC (show 3≤1+(1+1)+1 by omega)
       (d8 hg (a9 (pow_mem hg n) y))
   have e:⁅g^(n+1),y⁆*(⁅g,y⁆^(n+1))⁻¹=⁅g,⁅g^n,y⁆⁆*(⁅g^n,y⁆*(⁅g,y⁆^n)⁻¹):=(by rw[Vf g n,g8,X8];group);rw[e];exact Yz _ hc ih
lemma Mx (p:ℕ) (z:G) (hz:z∈dH p G 1) (g:G):⁅z,g⁆∈dH p G 2:=by haveI:(dH p G 2).Normal:=eo (n:=2) (dK p 2) (pW p 1);have cT:dH p G 1≤zn (dH p G 2) g:=(by show lcs G 2⊔ZA (ZF (λy:lcs G 1=> (y:G)^p))≤_;refine sup_le ?_ ?_;(· intro x hx;exact m9.mpr (dK p 2 (bF g hx)));· rw[ZE];rintro _ ⟨y,rfl⟩;apply m9.mpr;apply cO;have h1:=zP (y:G) g y.2 p;have h2:⁅(y:G),g⁆^p∈dH p G 2:=rG p 2 _ (a9 y.2 g);have e:⁅(y:G)^p,g⁆=⁅(y:G)^p,g⁆*(⁅(y:G),g⁆^p)⁻¹*⁅(y:G),g⁆^p:=(by group);rw[e];exact Yz _ (dK p 2 h1) h2);exact cO (m9.mp (cT hz))
noncomputable def a7 (p s:ℕ) (u:ℕ→G) (L0:lP G):ℕ→lP G
  | 0=>L0
  | w +1=>jU (dV s u w (a7 p s u L0 w)) (dH p G (w+1)) (cN s w (a7 p s u L0 w))
      (f6 s w) (fO s w)
variable (p s:ℕ) (u:ℕ→G) (L0:lP G)
lemma qL (w:ℕ):a7 p s u L0 (w+1)=jU (dV s u w (a7 p s u L0 w)) (dH p G (w+1)) (cN s w (a7 p s u L0 w)) (f6 s w) (fO s w):=rfl
lemma wQ:a7 p s u L0 1=jU (dV s u 0 L0) (dH p G 1) (cN s 0 L0) (f6 s 0) (fO s 0):=rfl
lemma oP :∀ w i,(a7 p s u L0 w).x i∈lcs G w
  | 0,i=>by rw[lcs_zero];exact ZQ _
  | w + 1,i=>by
    rw[qL]
    rcases Nu (dV s u w (a7 p s u L0 w)) (dH p G (w+1))
        (cN s w (a7 p s u L0 w)) (f6 s w) (fO s w) i with h | h
    (· rw[h];unfold dV;split_ifs;(· exact one_mem _);· exact a9 (oP w _) _);· rw[h];exact one_mem _
lemma Kh (w:ℕ) {i:ℕ} (hi:i< (a7 p s u L0 (w+1)).r):
    (a7 p s u L0 (w+1)).x i∉
      ZA ((a7 p s u L0 (w+1)).x '' ZJ i)⊔dH p G (w+1):=by
 rw[qL]at hi⊢
 exact wC _ _ _ _ _ hi
lemma m6 (hs:0<s) (kF:s≤L0.r) (w:ℕ) {i:ℕ}
    (hi:i< (a7 p s u L0 (w+1)).r):
    (a7 p s u L0 (w+1)).l6 i< (a7 p s u L0 w).r∧(a7 p s u L0 (w+1)).gJ i<s∧
    (w=0→(a7 p s u L0 (w+1)).l6 i< (a7 p s u L0 (w+1)).gJ i)∧
    (a7 p s u L0 (w+1)).x i=⁅(a7 p s u L0 w).x ((a7 p s u L0 (w+1)).l6 i),
      u ((a7 p s u L0 (w+1)).gJ i)⁆:=by
 rw[qL]at hi⊢
 exact MO s u hs w (a7 p s u L0 w) (λhw=>by subst hw; exact kF) _ hi
lemma z8 (hs:0<s) (w:ℕ) {a b:ℕ} (ha:a< (a7 p s u L0 (w+1)).r)
    (hb:b<s) (hw:¬ (w=0∧(a7 p s u L0 (w+1)).gJ a<b)):
    ⁅(a7 p s u L0 (w+1)).x a,u b⁆∈ZA ((a7 p s u L0 (w+1+1)).x ''
      ZJ (a7 p s u L0 (w+1+1)).r)⊔dH p G (w+1+1):=by
 have hj:a*s+b<cN s (w+1) (a7 p s u L0 (w+1)):=by rw[acQ (show w+1≠0 by omega)];exact aad ha hb
 have hv:dV s u (w+1) (a7 p s u L0 (w+1)) (a*s+b)=⁅(a7 p s u L0 (w+1)).x a,u b⁆:=by have FL:¬ (w=0∧(a7 p s u L0 (w+1)).gJ ((a*s+b)/s)< (a*s+b) % s):=(by rw[B8 hb,BZ hb];exact hw);rw[abj s u w _ _ FL,B8 hb,BZ hb]
 rw[← hv,qL p s u L0 (w+1)]
 exact ML _ _ _ _ _ hj
lemma aak {i:ℕ} (hi:i< (a7 p s u L0 2).r):(a7 p s u L0 2).gJ i≤(a7 p s u L0 1).gJ ((a7 p s u L0 2).l6 i):=not_lt.mp (Qv s u (a7 p s u L0 1) (dH p G 2) (i:=i) hi)
lemma nD (hs:0<s) (kT:∀ a<s,L0.x a=u a) {k:ℕ} (hk:k≤ s)
    {a b:ℕ} (hab:a<b) (hb:b<k):
    ⁅u a,u b⁆∈ZA ((a7 p s u L0 1).x ''
      {i | i< (a7 p s u L0 1).r∧(a7 p s u L0 1).gJ i<k})⊔dH p G 1:=by
  have Mb:b<s:=lt_of_lt_of_le hb hk
  have has:a<s:=U6 hab Mb
  have hJ:k*s≤ cN s 0 L0:=by rw[EK];exact Zi s hk
  have hj:b*s+a<k*s:=aad hb has
  have hv:dV s u 0 L0 (b*s+a)=⁅u a,u b⁆:=by
   rw [JP s u L0 (j:=b*s+a) (by rw[BZ has,B8 has]; exact hab),
     BZ has,
     B8 has,kT a has]
  rw[← hv,wQ]
  refine (sup_le_sup_right (ZW ?_) _) (DB (dV s u 0 L0) (dH p G 1) (cN s 0 L0) (f6 s 0) (fO s 0) hJ hj)
  rintro _ ⟨i,⟨hi,hik⟩,rfl⟩
  refine ⟨i,⟨hi,?_⟩,rfl⟩
  show fO s 0 (ez _ i)<k
  rw[vk]
  exact (VS hs).mpr hik
lemma MW (hs:0<s) (kF:s≤L0.r) (kT:∀ a<s,L0.x a=u a):
    ∀ b,b<s→∀ a,a< (a7 p s u L0 1).r→⁅(a7 p s u L0 1).x a,u b⁆∈
      ZA ((a7 p s u L0 2).x '' ZJ (a7 p s u L0 2).r)⊔dH p G 2:=by
 intro b
 induction b using UL with
 | _ b ih =>
   intro hb a ha
   have hN:(ZA ((a7 p s u L0 2).x '' ZJ (a7 p s u L0 2).r)⊔dH p G 2).Normal:=j7 p 2 _ (by rintro _ ⟨i, -,rfl⟩; exact oP p s u L0 2 i)
   by_cases hab:(a7 p s u L0 1).gJ a<b
   · have hg:=m6 p s u L0 hs kF 0 ha;have hk:(a7 p s u L0 1).gJ a<s:=hg.2.1;have hfk:(a7 p s u L0 1).l6 a< (a7 p s u L0 1).gJ a:=hg.2.2.1 rfl;have hxa:(a7 p s u L0 1).x a=⁅L0.x ((a7 p s u L0 1).l6 a),u ((a7 p s u L0 1).gJ a)⁆:=hg.2.2.2;rw[kT ((a7 p s u L0 1).l6 a) (by omega)]at hxa;rw[hxa]
     have hKn:(ZA ((a7 p s u L0 1).x '' {i | i< (a7 p s u L0 1).r∧
         (a7 p s u L0 1).gJ i<b+1})⊔dH p G 1).Normal:=
       j7 p 1 _ (by rintro _ ⟨i, -,rfl⟩; exact oP p s u L0 1 i)
     have hKM:∀ c,c<b→∀ z∈ZA ((a7 p s u L0 1).x '' {i |
         i< (a7 p s u L0 1).r∧(a7 p s u L0 1).gJ i<b+1})⊔dH p G 1,
         ⁅z,u c⁆∈ZA ((a7 p s u L0 2).x '' ZJ (a7 p s u L0 2).r)⊔
           dH p G 2:=by
       intro c hc
       haveI:=hN
       refine kP ?_ ?_
       · rintro _ ⟨i,⟨hi, -⟩,rfl⟩;exact ih c hc (by omega) i hi
       · intro z hz;exact ZO (Mx p z hz (u c))
     haveI:=hN;haveI:=hKn
     exact uj _ _ _
       (nD p s u L0 hs kT (show b+1≤ s by omega) hab (Xf b))
       (hKM _ (by omega))
       (cO (nD p s u L0 hs kT (show b+1≤ s by omega)
         (show (a7 p s u L0 1).l6 a<b by omega) (Xf b)))
       (hKM _ hab)
   · exact z8 p s u L0 hs 0 ha hb (λh=>hab h.2)
lemma Qb [Finite G] {m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) (hs:0<s)
    (kT:∀ a<s,L0.x a=u a)
    (Bk:ZA (L0.x '' ZJ L0.r)⊔lcs G 1=⊤)
    (dC:lcs G 1≤ZA (wX s u 1)⊔lcs G 2) (kF:s≤L0.r):
    ∀ w,lcs G (w+1)≤ZA ((a7 p s u L0 (w+1)).x ''
      ZJ (a7 p s u L0 (w+1)).r)⊔lcs G (w+2):=by
 have hT:=acH s u (L0.x '' ZJ L0.r) Bk dC
 have gG:∀ w,(a7 p s u L0 (w+1)).x '' ZJ (a7 p s u L0 (w+1)).r⊆(lcs G (w+1):Set G):=by rintro w _ ⟨i, -,rfl⟩;exact oP p s u L0 (w+1) i
 intro w
 induction w with
 | zero=>
   apply B4 hp hG 0 _ (gG 0)
   refine (hT 1 YJ).trans (sup_le ?_ ((dK p 1).trans YB))
   rw[ZE]
   rintro _ ⟨ab,hab,rfl⟩
   have h1:=nD p s u L0 hs kT YJ hab.1 hab.2
   exact (sup_le_sup_right (ZW (TE (λi hi=>hi.1))) _) h1
 | succ w ih =>
   apply B4 hp hG (w+1) _ (gG (w+1))
   have hN:=j7 p (w+1+1) ((a7 p s u L0 (w+1+1)).x '' ZJ (a7 p s u L0 (w+1+1)).r) (gG (w+1))
   refine (hT (w+1+1) (by omega)).trans (sup_le ?_ ((dK p (w+1+1)).trans YB))
   rw[ZE]
   rintro _ ⟨y,hy,b,hb,rfl⟩
   have hy1:=ih ((ZE _).mpr (Iw s u w) hy)
   have cT : ZA ((a7 p s u L0 (w+1)).x '' ZJ (a7 p s u L0 (w+1)).r)⊔
       lcs G (w+2)≤zn (ZA ((a7 p s u L0 (w+1+1)).x ''
         ZJ (a7 p s u L0 (w+1+1)).r)⊔dH p G (w+1+1)) (u b):=by
    refine sup_le ?_ ?_
    · rw[ZE];rintro _ ⟨a,ha,rfl⟩
      have qU:⁅(a7 p s u L0 (w+1)).x a,u b⁆∈ZA
          ((a7 p s u L0 (w+1+1)).x '' ZJ (a7 p s u L0 (w+1+1)).r)⊔
            dH p G (w+1+1):=by
       rcases Ym w with hw | hw
       · subst hw;exact MW p s u L0 hs kF kT b hb a ha
       · exact z8 p s u L0 hs w ha hb (λh=>by omega)
      exact m9.mpr (cO qU)
    · intro g hg;exact m9.mpr (ZO ((dK p (w+1+1)) (bF (u b) hg)))
   exact cO (m9.mp (cT hy1))
end Layers2
section Layer0
noncomputable def JK (G:Type u) [Group G] [Finite G] (j:ℕ):G:=
  if h:j<ZB G then (WI G).symm ⟨j,h⟩ else 1
variable {G:Type u} [Group G] [Finite G]
lemma QZ (g:G):∃ j<ZB G,JK G j=g:=by refine ⟨(WI G g).val,(WI G g).isLt,?_⟩;unfold JK;rw[dif_pos (WI G g).isLt];simp
noncomputable abbrev wM (p s:ℕ) (u:ℕ→G):lP G:=jU (JK G) (ZA (u '' ZJ s)⊔cD p G) (ZB G) id id
noncomputable def gC (p s:ℕ) (u:ℕ→G):lP G where
  r :=s+(wM p s u).r
  x:=λi=>if i<s then u i else (wM p s u).x (i - s)
  l6:=id
  gJ:=id
variable (p s:ℕ) (u:ℕ→G)
lemma oz {i:ℕ} (h:i<s):(gC p s u).x i=u i:=if_pos h
lemma DH {i:ℕ} (h:¬ i<s):(gC p s u).x i=(wM p s u).x (i - s):=if_neg h
lemma aa9 (hu:∀ k<s,u k∉ZA (u '' ZJ k)⊔cD p G) {i:ℕ} (hi:i< (gC p s u).r):(gC p s u).x i∉ZA ((gC p s u).x '' ZJ i)⊔cD p G:=by
 by_cases LV:i<s;· rw[oz p s u LV];intro cQ;apply hu i LV;refine (sup_le_sup_right (ZW ?_) _) cQ;rintro _ ⟨i',gI,rfl⟩;have N5:i'< i:=gI;exact ⟨i',gI,(oz p s u (U6 N5 LV)).symm⟩
 · rw [DH p s u LV];intro cQ;have gI:i - s< (wM p s u).r :=(by have h1:i<s+(wM p s u).r :=hi;omega);apply wC _ _ _ _ _ gI;refine (sup_le ?_ ?_:_≤ZA ((wM p s u).x '' ZJ (i - s))⊔(ZA (u '' ZJ s)⊔cD p G)) cQ
   · rw [ZE];rintro _ ⟨i',N5,rfl⟩;have aaN:i'< i:=N5;by_cases h':i'<s;· rw[oz p s u h'];exact ZO (ZL (ZD ⟨i',h',rfl⟩))
     · rw [DH p s u h']
       exact ZL
         (ZD ⟨i' - s,show i' - s< i - s by omega,rfl⟩)
   · exact YB.trans YB
lemma abu (g:G):g∈ZA ((gC p s u).x '' ZJ (gC p s u).r)⊔cD p G:=by obtain ⟨j,hj,rfl⟩:=QZ g;have h1:=DB (JK G) (ZA (u '' ZJ s)⊔cD p G) (ZB G) id id YJ hj;refine (sup_le ?_ ?_:_≤ZA ((gC p s u).x '' ZJ (gC p s u).r)⊔cD p G) h1;(· rw[ZE];rintro _ ⟨i,⟨hi, -⟩,rfl⟩;have gI:i< (wM p s u).r :=hi;refine ZL (ZD ⟨s+i,?_,?_⟩);(· show s+i<s+(wM p s u).r;omega);· rw[DH p s u (by omega),show s+i - s=i by omega]);· refine sup_le ?_ YB;refine (ZW ?_).trans Wr;rintro _ ⟨k,hk,rfl⟩;have kW:k<s:=hk;exact ⟨k,show k<s+(wM p s u).r by omega,oz p s u kW⟩
end Layer0
section Flat
variable {G:Type u} [Group G]
def aD (ℓ:ℕ→ℕ):ℕ→ℕ
  | 0=> 0
  | w+1=>aD ℓ w+ℓ w
lemma dO (ℓ:ℕ→ℕ) (w:ℕ):aD ℓ (w+1)=aD ℓ w+ℓ w:=rfl
lemma h_ (ℓ:ℕ→ℕ) {a b:ℕ} (h:a≤b):aD ℓ a≤aD ℓ b:=by
 induction b with
 | zero=>obtain rfl:a=0:=(by omega);exact YJ
 | succ b ih=>rcases XZ a (b+1) with (h' | h');(· rw[dO];exact W0 (ih (by omega)) (VY _ _));· obtain rfl:a=b+1:=(by omega);exact YJ
def e9 (ℓ:ℕ→ℕ) (L t:ℕ):ℕ:=S6 (λw=>aD ℓ w≤t) L
lemma DA {ℓ:ℕ→ℕ} {L t w:ℕ} (hw:w≤L) (h1:aD ℓ w≤t) (h2:t<aD ℓ (w+1)):e9 ℓ L t=w:=by unfold e9;have cT:=Nat.le_findGreatest (P:=λw=>aD ℓ w≤t) hw h1;have n7:aD ℓ (S6 (λw=>aD ℓ w≤t) L)≤t:=Pw (P:=λw=>aD ℓ w≤t) hw h1;by_contra dY;have hgt:w+1≤S6 (λw=>aD ℓ w≤t) L:=(by omega);have:=h_ ℓ hgt;omega
lemma Ck {ℓ:ℕ→ℕ} {L t:ℕ} (ht:t<aD ℓ (L+1)):aD ℓ (e9 ℓ L t)≤t∧t<aD ℓ (e9 ℓ L t+1)∧e9 ℓ L t≤L:=by have h1:aD ℓ (e9 ℓ L t)≤t:=Pw (P:=λw=>aD ℓ w≤t) (Z4 L) (Z4 t);have h3:e9 ℓ L t≤L:=Nat.findGreatest_le L;refine ⟨h1,?_,h3⟩;by_cases hL:e9 ℓ L t=L;(· rw[hL];exact ht);· have h4:=Nat.findGreatest_is_greatest (P:=λw=>aD ℓ w≤t) (n:=L) (k:=e9 ℓ L t+1) (by unfold e9; omega) (by omega);exact not_le.mp h4
lemma ab8 {ℓ:ℕ→ℕ} {L t t':ℕ} (jc:t'<aD ℓ (L+1)) (h:t≤t'):e9 ℓ L t≤e9 ℓ L t':=by have ht:t<aD ℓ (L+1):=Vq h jc;obtain ⟨h1, -, -⟩:=Ck ht;obtain ⟨-,jW, -⟩:=Ck jc;by_contra hc;have:=h_ ℓ (show e9 ℓ L t'+1≤e9 ℓ L t by omega);omega
def KZ (n k:ℕ) (dflt:Fin n):Fin n:=if h:k<n then ⟨k,h⟩ else dflt
lemma N8 {n k:ℕ} (dflt:Fin n) (h:k<n):(KZ n k dflt).val=k:=by unfold KZ;rw[dif_pos h]
def bR (L:ℕ) (r :ℕ→ℕ) (w:ℕ):ℕ:=if w≤L then r w else 0
lemma lH {L:ℕ} {r :ℕ→ℕ} {w:ℕ} (h:w≤L):bR L r w=r w:=if_pos h
lemma aaA {L:ℕ} {r :ℕ→ℕ} {w:ℕ} (h:¬ w≤L):bR L r w=0:=if_neg h
lemma qB (L:ℕ) (r :ℕ→ℕ):aD (bR L r) 1=r 0:=by show aD (bR L r) 0+bR L r 0=r 0;rw[lH (Z4 L)];show 0+r 0=r 0;omega
lemma qH {L:ℕ} {r :ℕ→ℕ} {w i:ℕ} (hw:w≤L) (hi:i< r w):aD (bR L r) w+i<aD (bR L r) (L+1):=by have h1:aD (bR L r) (w+1)=aD (bR L r) w+r w:=(by rw[dO,lH hw]);have h2:=h_ (bR L r) (show w+1≤L+1 by omega);omega
lemma wN {L:ℕ} {r :ℕ→ℕ} {w i:ℕ} (hw:w≤L) (hi:i< r w):e9 (bR L r) L (aD (bR L r) w+i)=w:=by apply DA hw (VY _ _);rw[dO,lH hw];omega
lemma EI {L:ℕ} {r :ℕ→ℕ} {t:ℕ} (ht:t<aD (bR L r) (L+1)):
    e9 (bR L r) L t≤L∧aD (bR L r) (e9 (bR L r) L t)≤t∧
      t - aD (bR L r) (e9 (bR L r) L t)< r (e9 (bR L r) L t):=by
 obtain ⟨h1,h2,h3⟩:=Ck ht
 refine ⟨h3,h1,?_⟩
 rw[dO,lH h3]at h2
 omega
def kZ (L:ℕ) (r :ℕ→ℕ) (pa co:ℕ→ℕ→ℕ) (t:Fin (aD (bR L r) (L+1))):
    Fin (aD (bR L r) (L+1))×Fin (aD (bR L r) (L+1)):=
  match e9 (bR L r) L t.val with
  | 0=> (t,t)
  | w +1=> (KZ _ (aD (bR L r) w+pa (w+1) (t.val - aD (bR L r) (w+1))) t,
      KZ _ (co (w+1) (t.val - aD (bR L r) (w+1))) t)
lemma ND (L:ℕ) (r :ℕ→ℕ) (pa co:ℕ→ℕ→ℕ) (t:Fin (aD (bR L r) (L+1)))
    {w:ℕ} (h:e9 (bR L r) L t.val=w+1):
    kZ L r pa co t=(KZ _ (aD (bR L r) w+pa (w+1) (t.val - aD (bR L r) (w+1))) t,
      KZ _ (co (w+1) (t.val - aD (bR L r) (w+1))) t):=by
 unfold kZ
 rw[h]
def fX (L:ℕ) (r :ℕ→ℕ) (xs:ℕ→ℕ→G) (t:Fin (aD (bR L r) (L+1))):G:=xs (e9 (bR L r) L t.val) (t.val - aD (bR L r) (e9 (bR L r) L t.val))
lemma B7 (L:ℕ) (r :ℕ→ℕ) (xs:ℕ→ℕ→G) (t:Fin (aD (bR L r) (L+1))) {w:ℕ} (h:e9 (bR L r) L t.val=w):fX L r xs t=xs w (t.val - aD (bR L r) w):=by unfold fX;rw[h]
lemma Ec {L:ℕ} {r :ℕ→ℕ} (xs:ℕ→ℕ→G) {w i:ℕ} (hw:w≤L) (hi:i< r w):fX L r xs ⟨aD (bR L r) w+i,qH hw hi⟩=xs w i:=by rw[B7 L r xs ⟨aD (bR L r) w+i,qH hw hi⟩ (wN hw hi)];show xs w (aD (bR L r) w+i - aD (bR L r) w)=xs w i;rw[Yk]
def c9 (s L:ℕ) (r :ℕ→ℕ) (pa co:ℕ→ℕ→ℕ):aO where
  n:=aD (bR L r) (L+1)
  s:=s
  lv:=λt=>e9 (bR L r) L t.val
  df:=kZ L r pa co
  a:=λ_=> 0
  b:=λ_ _=> 0
  c:=λ_ _ _=> 0
variable {s L:ℕ} {r :ℕ→ℕ} {xs:ℕ→ℕ→G} {pa co:ℕ→ℕ→ℕ}
lemma Jn (H0:s≤ r 0):s≤aD (bR L r) (L+1):=by have h1:=qB L r;have h2:=h_ (bR L r) (show 1≤L+1 by omega);omega
lemma qE (H0:s≤ r 0) (jz:∀ w i,i< r (w+1)→pa (w+1) i< r w) (jA:∀ w i,i< r (w+1)→ co (w+1) i<s) (t:Fin (aD (bR L r) (L+1))) {w:ℕ} (hw:e9 (bR L r) L t.val=w+1):w+1≤L∧t.val - aD (bR L r) (w+1)< r (w+1)∧((kZ L r pa co t).1).val=aD (bR L r) w+pa (w+1) (t.val - aD (bR L r) (w+1))∧((kZ L r pa co t).2).val= co (w+1) (t.val - aD (bR L r) (w+1)):=by obtain ⟨hL, -,hi⟩:=EI (r :=r) t.isLt;rw[hw]at hL hi;have hp:=jz w _ hi;have hc:=jA w _ hi;refine ⟨hL,hi,?_,?_⟩;(· rw[ND L r pa co t hw];exact N8 t (qH (show w≤L by omega) hp));· rw[ND L r pa co t hw];exact N8 t (lt_of_lt_of_le hc (Jn (L:=L) H0))
lemma wY (H0:s≤ r 0) (jz:∀ w i,i< r (w+1)→pa (w+1) i< r w) (jA:∀ w i,i< r (w+1)→ co (w+1) i<s) (H1:∀ i,i< r 1→pa 1 i<co 1 i):(c9 s L r pa co).q9:=by
 refine ⟨?_,Jn H0,?_,?_,?_,?_⟩;(· intro t v htv;exact ab8 v.isLt (T8.mp htv));· intro t ht;have jc:t.val<aD (bR L r) (0+1):=(by have h1:aD (bR L r) (0+1)=r 0:=qB L r;have h2:t.val<s:=ht;omega);exact DA (Z4 L) (Z4 _) jc
 · intro t ht
   obtain ⟨w,hw⟩:∃ w,e9 (bR L r) L t.val=w+1:=
     ⟨e9 (bR L r) L t.val - 1,by have:1≤e9 (bR L r) L t.val:=ht; omega⟩
   obtain ⟨hL,hi,h1, -⟩:=qE (pa:=pa) (co:= co) H0 jz jA t hw;show e9 (bR L r) L ((kZ L r pa co t).1).val+1=e9 (bR L r) L t.val;rw[h1,hw,wN (show w≤L by omega) (jz w _ hi)]
 · intro t ht
   obtain ⟨w,hw⟩:∃ w,e9 (bR L r) L t.val=w+1:=
     ⟨e9 (bR L r) L t.val - 1,by have:1≤e9 (bR L r) L t.val:=ht; omega⟩
   obtain ⟨-,hi, -,h2⟩:=qE (pa:=pa) (co:= co) H0 jz jA t hw;show ((kZ L r pa co t).2).val<s;rw[h2];exact jA w _ hi
 · intro t ht;have hw:e9 (bR L r) L t.val=0+1:=ht;obtain ⟨-,hi,h1,h2⟩:=qE (pa:=pa) (co:= co) H0 jz jA t hw;show (kZ L r pa co t).1< (kZ L r pa co t).2;rw[XQ,h1,h2];have h3:pa 1 (t.val - aD (bR L r) (0+1))<co 1 (t.val - aD (bR L r) (0+1)):=H1 _ hi;show 0+pa 1 (t.val - aD (bR L r) (0+1))<co 1 (t.val - aD (bR L r) (0+1));omega
lemma aat (H0:s≤ r 0) (jz:∀ w i,i< r (w+1)→pa (w+1) i< r w) (jA:∀ w i,i< r (w+1)→ co (w+1) i<s) (Hx:∀ w i,i< r (w+1)→xs (w+1) i=⁅xs w (pa (w+1) i),xs 0 (co (w+1) i)⁆) (t:Fin (aD (bR L r) (L+1))) (ht:1≤e9 (bR L r) L t.val):fX L r xs t=⁅fX L r xs (kZ L r pa co t).1,fX L r xs (kZ L r pa co t).2⁆:=by
 obtain ⟨w,hw⟩:∃ w,e9 (bR L r) L t.val=w+1:=⟨e9 (bR L r) L t.val - 1,by omega⟩
 obtain ⟨hL,hi,h1,h2⟩:=qE (pa:=pa) (co:= co) H0 jz jA t hw;have hp:=jz w _ hi;have hc:=jA w _ hi;have e1:e9 (bR L r) L ((kZ L r pa co t).1).val=w:=(by rw[h1];exact wN (show w≤L by omega) hp);have e2:e9 (bR L r) L ((kZ L r pa co t).2).val=0:=(by rw[h2];have h3:aD (bR L r) (0+1)=r 0:=qB L r;exact DA (Z4 L) (Z4 _) (by omega));have e0:aD (bR L r) 0=0:=rfl;rw[B7 L r xs t hw,B7 L r xs _ e1,B7 L r xs _ e2,Hx w _ hi,h1,h2,Yk,e0,Uh]
lemma Qw (h0:ZA (xs 0 '' ZJ (r 0))=⊤):ZA (ZF (fX L r xs))=⊤:=by rw[Yo, ← h0,ZE];rintro _ ⟨i,hi,rfl⟩;exact ZD ⟨⟨_,qH (Z4 L) hi⟩,Ec xs (Z4 L) hi⟩
lemma Cd
    (HU:∀ w,w+1≤L→lcs G (w+1)≤ZA (xs (w+1) '' ZJ (r (w+1)))⊔lcs G (w+2))
    (HL:lcs G (L+1)=⊥) (w:ℕ):
    lcs G (w+1)≤ZA (je (c9 s L r pa co) (fX L r xs) (w+1))⊔
      lcs G (w+2):=by
 by_cases hw:w+1≤L
 · refine (HU w hw).trans (sup_le_sup_right (ZW ?_) _);rintro _ ⟨i,hi,rfl⟩;exact ⟨⟨_,qH hw hi⟩,wN hw hi,Ec xs hw hi⟩
 · exact ((bC (D:=G) (show L+1≤w+1 by omega)).trans (VG HL)).trans
     bot_le
lemma abG (H0:s≤ r 0) (jz:∀ w i,i< r (w+1)→pa (w+1) i< r w) (jA:∀ w i,i< r (w+1)→ co (w+1) i<s) (H1:∀ i,i< r 1→pa 1 i<co 1 i) (Hx:∀ w i,i< r (w+1)→xs (w+1) i=⁅xs w (pa (w+1) i),xs 0 (co (w+1) i)⁆) (h0:ZA (xs 0 '' ZJ (r 0))=⊤) (HU:∀ w,w+1≤L→lcs G (w+1)≤ZA (xs (w+1) '' ZJ (r (w+1)))⊔lcs G (w+2)) (HL:lcs G (L+1)=⊥):∀ w,1≤w→lcs G w≤ZA (fX L r xs '' {v | w≤(c9 s L r pa co).lv v}):=by have hd:=wY (L:=L) H0 jz jA H1;have lZ:∀ t,1≤(c9 s L r pa co).lv t→ fX L r xs t=⁅fX L r xs ((c9 s L r pa co).df t).1,fX L r xs ((c9 s L r pa co).df t).2⁆:=(λt ht=>aat H0 jz jA Hx t ht);have ko:= o6 (c9 s L r pa co) hd (fX L r xs) lZ;refine C4 (c9 s L r pa co) hd (fX L r xs) (Qw h0) ⟨L+1,HL⟩ lZ ?_ ?_ ?_;(· intro i k _ _;exact Cd HU HL 0 (cI _ _));(· intro t k ht _;have h1:=a9 (ko t) (fX L r xs k);rw[ht]at h1;exact Cd HU HL 1 h1);· intro t k _ _;exact Cd HU HL ((c9 s L r pa co).lv t) (a9 (ko t) _)
lemma aa1 (p:ℕ)
    (BH:∀ w i,i< r w→xs w i∉ZA (xs w '' ZJ i)⊔dH p G w)
    (t:Fin (aD (bR L r) (L+1))):
    fX L r xs t∉ZA (fX L r xs '' {v | (c9 s L r pa co).lv v=
      (c9 s L r pa co).lv t∧v<t})⊔dH p G ((c9 s L r pa co).lv t):=by
  obtain ⟨-, -,hi⟩:=EI (r :=r) t.isLt
  intro cQ
  apply BH _ _ hi
  rw[← B7 L r xs t rfl]
  refine (sup_le_sup_right (ZW ?_) _) cQ
  rintro _ ⟨v,⟨Qk,hv2⟩,rfl⟩
  have adw:e9 (bR L r) L v.val=e9 (bR L r) L t.val:=Qk
  obtain ⟨-,hv3, -⟩:=EI (r :=r) v.isLt
  rw[adw]at hv3
  have afU:v.val<t.val:=hv2
  refine ⟨v.val - aD (bR L r) (e9 (bR L r) L t.val),?_,(B7 L r xs v adw).symm⟩
  show v.val - aD (bR L r) (e9 (bR L r) L t.val)<t.val - aD (bR L r) (e9 (bR L r) L t.val)
  omega
lemma Dx (u:ℕ→G) (H0:s≤ r 0) (QH:∀ i<s,xs 0 i=u i) (t:Fin (aD (bR L r) (L+1))) (ht:t.val<s):fX L r xs t=u t.val:=by have h1:aD (bR L r) (0+1)=r 0:=qB L r;have h0:e9 (bR L r) L t.val=0:=DA (Z4 L) (Z4 _) (by omega);rw[B7 L r xs t h0];show xs 0 (t.val - 0)=u t.val;rw[Uh];exact QH _ ht
lemma wS (H0:s≤ r 0) (jz:∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jA:∀ w i,i< r (w+1)→ co (w+1) i<s)
    (t:Fin (aD (bR L r) (L+1))) (ht:e9 (bR L r) L t.val=1):
    1 ≤L∧r 0≤t.val∧t.val - r 0< r 1∧
      ((kZ L r pa co t).1).val=pa 1 (t.val - r 0)∧
      ((kZ L r pa co t).2).val= co 1 (t.val - r 0):=by
 have hw:e9 (bR L r) L t.val=0+1:=ht
 obtain ⟨hL,hi,h1,h2⟩:=qE (pa:=pa) (co:= co) H0 jz jA t hw
 obtain ⟨-,h3, -⟩:=EI (r :=r) t.isLt
 rw[hw]at h3
 have e:aD (bR L r) (0+1)=r 0:=qB L r
 rw[e]at hi h1 h2 h3
 refine ⟨hL,h3,hi,?_,h2⟩
 rw[h1]
 show 0+pa 1 (t.val - r 0)=pa 1 (t.val - r 0)
 omega
lemma abE (H0:s≤ r 0) (jz:∀ w i,i< r (w+1)→pa (w+1) i< r w) (jA:∀ w i,i< r (w+1)→ co (w+1) i<s) (Cz:∀ i i',i≤ i'→i'< r 1→ co 1 i≤ co 1 i') (t t':Fin (aD (bR L r) (L+1))) (ht:e9 (bR L r) L t.val=1) (jc:e9 (bR L r) L t'.val=1) (Mv:t≤t'):(kZ L r pa co t).2≤(kZ L r pa co t').2:=by obtain ⟨-,h3, -, -,h2⟩:=wS (pa:=pa) (co:= co) H0 jz jA t ht;obtain ⟨-,h3',gI, -,jW⟩:=wS (pa:=pa) (co:= co) H0 jz jA t' jc;rw[T8,h2,jW];have h4:t.val≤t'.val:=T8.mp Mv;exact Cz _ _ (by omega) gI
lemma ab2 (H0:s≤ r 0) (jz:∀ w i,i< r (w+1)→pa (w+1) i< r w) (jA:∀ w i,i< r (w+1)→ co (w+1) i<s) (GF:∀ i i',i< r 1→i'< r 1→pa 1 i=pa 1 i'→ co 1 i= co 1 i'→i=i') (t t':Fin (aD (bR L r) (L+1))) (ht:e9 (bR L r) L t.val=1) (jc:e9 (bR L r) L t'.val=1) (h1:(kZ L r pa co t).1=(kZ L r pa co t').1) (h2:(kZ L r pa co t).2=(kZ L r pa co t').2):t=t':=by obtain ⟨-,h3,hi,e1,e2⟩:=wS (pa:=pa) (co:= co) H0 jz jA t ht;obtain ⟨-,h3',gI,e1',e2'⟩:=wS (pa:=pa) (co:= co) H0 jz jA t' jc;have hp:pa 1 (t.val - r 0)=pa 1 (t'.val - r 0):=(by rw[← e1, ← e1',h1]);have hc:co 1 (t.val - r 0)= co 1 (t'.val - r 0):=(by rw[← e2, ← e2',h2]);have h4:=GF _ _ hi gI hp hc;exact YU (by omega)
lemma ac6 (p:ℕ) (u:ℕ→G) (H0:s≤ r 0)
    (jz:∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jA:∀ w i,i< r (w+1)→ co (w+1) i<s) (H1:∀ i,i< r 1→pa 1 i<co 1 i)
    (Hx:∀ w i,i< r (w+1)→xs (w+1) i=⁅xs w (pa (w+1) i),xs 0 (co (w+1) i)⁆)
    (QH:∀ i<s,xs 0 i=u i) (hL1:1≤L)
    (Qc:∀ k≤ s,∀ a b,a<b→ b<k→⁅u a,u b⁆∈ZA (xs 1 '' {i | i< r 1∧co 1 i<k})⊔pN p G)
    {k:ℕ} (hk:k≤ s):
    d5 (pN p G) u k=ZA (fX L r xs '' {t | (c9 s L r pa co).lv t=1∧
      ((c9 s L r pa co).df t).2.val<k})⊔pN p G:=by
  apply le_antisymm
  · refine rT (pN p G) YB ?_;intro a b hab hb;refine (sup_le_sup_right (ZW ?_) _) (Qc k hk a b hab hb);rintro _ ⟨i,⟨hi,hik⟩,rfl⟩;have mC:=qH (L:=L) hL1 hi;have ko:=wN (L:=L) hL1 hi;refine ⟨⟨_,mC⟩,⟨ko,?_⟩,Ec xs hL1 hi⟩;obtain ⟨-, -, -, -,h2⟩:=wS (pa:=pa) (co:= co) H0 jz jA ⟨_,mC⟩ ko;show ((kZ L r pa co ⟨_,mC⟩).2).val<k;rw[h2];show co 1 (aD (bR L r) 1+i - r 0)<k;have e:aD (bR L r) 1+i - r 0=i:=(by rw[qB];omega);rw[e];exact hik
  · refine sup_le ?_ (kQ _ u k);rw[ZE];rintro _ ⟨t,⟨ht1,Qg⟩,rfl⟩;have afS:e9 (bR L r) L t.val=1:=ht1;have hd:=wY (L:=L) H0 jz jA H1;have f8:((kZ L r pa co t).1).val< ((kZ L r pa co t).2).val:=XQ.mp (hd.pU t ht1)
    have LQ:((kZ L r pa co t).2).val<s:=
      hd.k_ t (show 1≤e9 (bR L r) L t.val by omega)
    rw [aat H0 jz jA Hx t (by omega),Dx u H0 QH _ (U6 f8 LQ),
      Dx u H0 QH _ LQ]
    exact gO _ u f8 Qg
lemma QQ (p:ℕ) (u:ℕ→G) (gN:cW (pN p G) u s)
    (hWk:∀ k≤ s,d5 (pN p G) u k=ZA (fX L r xs '' {t |
      (c9 s L r pa co).lv t=1∧((c9 s L r pa co).df t).2.val<k})⊔pN p G)
    {k:ℕ} (CX:1≤k) (CS:k<s):
    ∃ t,(c9 s L r pa co).lv t=1∧((c9 s L r pa co).df t).2.val=k:=by
  by_contra hno
  push_neg at hno
  have ab0:{t:Fin (aD (bR L r) (L+1)) | (c9 s L r pa co).lv t=1∧
      ((c9 s L r pa co).df t).2.val<k}={t | (c9 s L r pa co).lv t=1∧
      ((c9 s L r pa co).df t).2.val<k+1}:=by
    ext t
    simp only[UO]
    constructor
    · rintro ⟨h1,h2⟩;exact ⟨h1,by omega⟩
    · rintro ⟨h1,h2⟩;have h3:=hno t h1;exact ⟨h1,by omega⟩
  apply gN (k+1) (by omega) (by omega)
  rw[Xh,hWk k (by omega),hWk (k+1) (by omega),ab0]
  rfl
end Flat
section NormalForm
variable {G:Type u} [Group G]
lemma QD [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) (d:aO) (hd:d.q9) (X:Fin d.n→G) (d6:ZA (ZF X)=⊤) (ko:∀ t,X t∈lcs G (d.lv t)) (f9:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})):∀ g:G,∃ e:Fin d.n→ℕ,(∀ t,e t<p^fD p d X t)∧g=gQ X e:=by intro g;have hnf:=Lc d X hp hG hd ko f9 0 d.n;have cQ:g∈ZA (X '' jG d 0 d.n):=(by have cT:ZA (ZF X)≤ZA (X '' jG d 0 d.n):=(by apply ZW;rintro _ ⟨v,rfl⟩;refine ⟨v,?_,rfl⟩;rw[d7];rcases Ym (d.lv v) with (h | h);(· exact XS ⟨h.symm,v.isLt⟩);· exact XC h);rw[d6]at cT;exact cT (ZQ g));obtain ⟨e, -,he,rfl⟩:=hnf g cQ;exact ⟨e,he,rfl⟩
lemma aaw [Finite G] {p:ℕ} (d:aO) (X:Fin d.n→G) (c_:ZB G=p^(∑ t,d.a t)) (n5:∀ g:G,∃ e:Fin d.n→ℕ,(∀ t,e t<p^d.a t)∧g=gQ X e) (e e':Fin d.n→ℕ) (he:∀ t,e t<p^d.a t) (he':∀ t,e' t<p^d.a t) (h:gQ X e=gQ X e'):e=e':=by have kB:Zt (λf:(t:Fin d.n)→Fin (p^d.a t)=>gQ X (λt=> (f t:ℕ))):=(by intro g;obtain ⟨e0,he0,rfl⟩:=n5 g;exact ⟨λt=> ⟨e0 t,he0 t⟩,rfl⟩);have hc:ZB ((t:Fin d.n)→Fin (p^d.a t))=ZB G:=(by rw[OE,c_];simp only[Xv];exact XF _ _ _);have eW:=(kB.bijective_of_nat_card_le (VG hc)).1;have h2:= @eW (λt=> ⟨e t,he t⟩) (λt=> ⟨e' t,he' t⟩) h;funext t;exact congrArg (λf:(t:Fin d.n)→Fin (p^d.a t)=> ((f t:Fin _):ℕ)) h2
end NormalForm
section SimsCore
variable {G:Type u} [Group G]
noncomputable def bD (G:Type u) [Group G]:ℕ:=
  sInf {k | ∃ u:Fin k→G,
    lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔lcs G 2}
def Lh {k:ℕ} (x:Fin k→G) (i:ℕ):G:=if h:i<k then x ⟨i,h⟩ else 1
lemma aaa {k:ℕ} (x:Fin k→G) {i:ℕ} (h:i<k):Lh x i=x ⟨i,h⟩:=dif_pos h
lemma Kw {k:ℕ} (x:Fin k→G):ZF x =Lh x '' ZJ k:=by ext y;constructor;(· rintro ⟨i,rfl⟩;exact ⟨i.val,i.isLt,aaa x i.isLt⟩);· rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,hi⟩,(aaa x hi).symm⟩
lemma aci [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) {t:ℕ}
    (ht:t<bD G) (v:ℕ→G):
    ¬ lcs G 1≤⁅ZA (v '' ZJ t),ZA (v '' ZJ t)⁆⊔
      pN p G:=by
 intro h
 have hB:(⁅ZA (v '' ZJ t),ZA (v '' ZJ t)⁆⊔lcs G 2).Normal:=by refine eo (n:=1) YB (sup_le ?_ (bC (by omega)));exact YD.mpr (λx _ y _=>cI x y)
 have h2:lcs G 1≤⁅ZA (v '' ZJ t),ZA (v '' ZJ t)⁆⊔lcs G 2:=by
  refine DK hp hG (lcs G 1) _ ?_ ?_
  · intro x hx y hy
    exact ZO
      (bC (D:=G) (show 2≤1+1+1 by omega) (d8 hx hy))
  · rw[sup_assoc];exact h
 have cT:bD G≤t:=by apply Wj;refine ⟨λi=>v i,?_⟩;have e:ZF (λi:Fin t=>v i)=v '' ZJ t:=(by ext x;constructor;(· rintro ⟨i,rfl⟩;exact ⟨i.val,i.isLt,rfl⟩);· rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩);rw[e];exact h2
 omega
lemma DN [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) {s:ℕ} {u:ℕ→G} (hW:d5 (pN p G) u s=lcs G 1):lcs G 1≤ZA (wX s u 1)⊔lcs G 2:=by apply B4 hp hG 0 (wX s u 1) (Iw s u 0);refine (VG hW.symm).trans ?_;refine rT (pN p G) YB ?_;intro a b hab hb;exact ZL (ZD ⟨(a,b),⟨hab,hb⟩,rfl⟩)
lemma F7 [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m)
    (w5:lcs G 1≠⊥):
    2 ≤ bD G∧∃ u:ℕ→G,cW (pN p G) u (bD G)∧
      d5 (pN p G) u (bD G)=lcs G 1∧
      (∀ k<bD G,u k∉ZA (u '' ZJ k)⊔cD p G)∧
      lcs G 1≤⁅ZA (u '' ZJ (bD G)),
        ZA (u '' ZJ (bD G))⁆⊔lcs G 2:=by
 have:Fact p.Prime:=⟨hp⟩
 have:XP G:=(Z9 hG).isNilpotent
 obtain ⟨N,hN⟩:∃ N,lcs G N=⊥:=Yl.mp inferInstance
 let e:Fin (ZB G)→G:=(WI G).symm
 have he:ZF e=Rh:=TJ _
 have dY:{k | ∃ u:Fin k→G,
     lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔
       lcs G 2}.Nonempty:=by
   refine ⟨ZB G,e,?_⟩
   rw[he,WJ]
   exact Wr
 obtain ⟨x,hx⟩:∃ x:Fin (bD G)→G,lcs G 1≤⁅ZA (ZF x),ZA (ZF x)⁆⊔lcs G 2:=Ww dY
 have hs:2≤bD G:=by
  by_contra f8;have hk:bD G≤1:=(by omega);have Nm:⁅ZA (ZF x),ZA (ZF x)⁆≤⊥:=(by refine i9 ?_;rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩;have hij:i=j:=YU (by have:=i.isLt; have:=j.isLt; omega);rw[hij,commutatorElement_self];exact one_mem _);have h12:lcs G 1≤lcs G 2:=W0 hx (sup_le (W0 Nm bot_le) YJ)
  have ab3:∀ n,lcs G 1≤lcs G (n+1):=by
   intro n;induction n with
   | zero=>exact YJ
   | succ n ih=>
     refine W0 h12 ?_
     rw[lcs_succ 1,lcs_succ (n+1)]
     exact XI ih YJ
  have tA:lcs G 1≤⊥:=(by rw[← hN];exact W0 (ab3 N) (bC (by omega)));exact w5 (le_bot_iff.mp tA)
 have adt:lcs G 1≤⁅ZA (Lh x '' ZJ (bD G)),ZA (Lh x '' ZJ (bD G))⁆⊔pN p G:=by rw[← Kw];exact hx.trans (Sa (ew p) _)
 obtain ⟨u, -,gN,hW,i6, -, -⟩:=abA hp hG (pN p G) (cD p G) (ew p) (k6 p) (dK p 0) (gP p) (λg m hm=>cO (vZ p hm g)) (bD G) (Lh x) adt (λt ht v _=>aci hp hG ht v)
 have dC:=DN hp hG hW
 have wI:ZA (wX (bD G) u 1)≤
     ⁅ZA (u '' ZJ (bD G)),
       ZA (u '' ZJ (bD G))⁆:=by
  rw[ZE]
  rintro _ ⟨ab,hab,rfl⟩
  exact Zu (ZD ⟨ab.1,U6 hab.1 hab.2,rfl⟩) (ZD ⟨ab.2,hab.2,rfl⟩)
 exact ⟨hs,u,gN,hW,i6,dC.trans (sup_le_sup_right wI _)⟩
end SimsCore
section aZ
variable {G:Type u} [Group G]
structure aE (p:ℕ) (u:ℕ→G) (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ):Prop where
  core:∀ t:Fin d.n,t.val<d.s→X t=u t.val
  valid:d.Valid
  bounded:d.Bounded p
  fq:iO p d X
  a_pos:∀ t,1≤d.a t
  GI:d.n≤∑ t,d.a t
  f4:∀ (t:Fin d.n) (w:ℕ),d.lv t=w↔aD r w≤t.val∧t.val<aD r w+r w
  lN:∀ w,p^r w*ZB (dH p G w)=ZB (lcs G w)
  Gd:∀ t,X t∉ZA (X '' {v | d.lv v=d.lv t∧v<t})⊔dH p G (d.lv t)
  yF:∀ w,lcs G w≤ZA (X '' {t | d.lv t=w})⊔lcs G (w+1)
  Ku:∀ t t',d.lv t=1→d.lv t'=1→t≤t'→(d.df t).2≤(d.df t').2
  LX:∀ t t',d.lv t=1→d.lv t'=1→(d.df t).1=(d.df t').1→(d.df t).2=(d.df t').2→t=t'
  flag:∀ k≤d.s,d5 (pN p G) u k=ZA (X '' {t | d.lv t=1∧(d.df t).2.val<k})⊔pN p G
  Iz:∀ k,1≤k→k<d.s→∃ t,d.lv t=1∧(d.df t).2.val=k
  lB:∀ g:G,∃ e:Fin d.n→ℕ,(∀ t,e t<p^d.a t)∧g=gQ X e
  u9:∀ e e':Fin d.n→ℕ,(∀ t,e t<p^d.a t)→(∀ t,e' t<p^d.a t)→ gQ X e=gQ X e'→e=e'
  K5:∀ w,1≤w→lcs G w≤ZA (X '' {t | w≤d.lv t})
  abw:∀ (w j:ℕ),∀ z∈ZA (X '' jG d w j),∃ e:Fin d.n→ℕ,(∀ t,e t≠0→t∈jG d w j)∧(∀ t,e t<p^d.a t)∧z=gQ X e
  adV:∃ c,d.n=aD r c
  w3:∀ t,d.lv t=2→(d.df t).2.val≤(d.df (d.df t).1).2.val
lemma KE [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) {s L:ℕ}
    {r :ℕ→ℕ} {xs:ℕ→ℕ→G} {pa co:ℕ→ℕ→ℕ} (u:ℕ→G)
    (H0:s≤ r 0) (jz:∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jA:∀ w i,i< r (w+1)→ co (w+1) i<s) (H1:∀ i,i< r 1→pa 1 i<co 1 i)
    (Hx:∀ w i,i< r (w+1)→xs (w+1) i=⁅xs w (pa (w+1) i),xs 0 (co (w+1) i)⁆)
    (QH:∀ i<s,xs 0 i=u i) (h0:ZA (xs 0 '' ZJ (r 0))=⊤)
    (HU:∀ w,w+1≤L→lcs G (w+1)≤ZA (xs (w+1) '' ZJ (r (w+1)))⊔lcs G (w+2))
    (HL:lcs G (L+1)=⊥) (hL1:1≤L)
    (BH:∀ w i,i< r w→xs w i∉ZA (xs w '' ZJ i)⊔dH p G w)
    (EO:∀ w≤L,p^r w*ZB (dH p G w)=ZB (lcs G w))
    (Qc:∀ k≤ s,∀ a b,a<b→ b<k→⁅u a,u b⁆∈ZA (xs 1 '' {i | i< r 1∧co 1 i<k})⊔pN p G)
    (Cz:∀ i i',i≤ i'→i'< r 1→ co 1 i≤ co 1 i')
    (GF:∀ i i',i< r 1→i'< r 1→pa 1 i=pa 1 i'→ co 1 i= co 1 i'→i=i')
    (gN:cW (pN p G) u s) (Hw3:∀ i,i< r 2→ co 2 i≤ co 1 (pa 2 i)):
    ∃ (d:aO) (X:Fin d.n→G),d.s=s∧aE p u d X (bR L r)∧
      ∀ w i,w≤L→i< r w→dL d X (aD (bR L r) w+i)=xs w i:=by
  have hd:=wY (s:=s) (L:=L) H0 jz jA H1
  have lZ:∀ t,1≤(c9 s L r pa co).lv t→ fX L r xs t=⁅fX L r xs ((c9 s L r pa co).df t).1,fX L r xs ((c9 s L r pa co).df t).2⁆:=λt ht=>aat H0 jz jA Hx t ht
  have d6:=Qw (L:=L) h0
  have f9:=abG (s:=s) (pa:=pa) (co:= co) H0 jz jA H1 Hx h0 HU HL
  have ko:= o6 (c9 s L r pa co) hd (fX L r xs) lZ
  obtain ⟨b,c,hv,hb,hr⟩:=MY (c9 s L r pa co) (fX L r xs) hp hG hd d6 lZ f9
  have i6:=aa1 (s:=s) (L:=L) (pa:=pa) (co:= co) p BH
  have ha1:∀ t,1≤fD p (c9 s L r pa co) (fX L r xs) t:=by
   intro t;by_contra h0';have hz:fD p (c9 s L r pa co) (fX L r xs) t=0:=(by omega);have cQ:=p9 (c9 s L r pa co) (fX L r xs) hG t;rw[hz,XB,pow_one]at cQ;apply i6 t;refine (ZE _).mpr ?_ cQ;rintro _ ⟨v,L7,rfl⟩;rcases (d7 (c9 s L r pa co)).mp L7 with h | ⟨h1,h2⟩
   · exact ZO (dK p _
       (bC (D:=G) (show (c9 s L r pa co).lv t+1≤(c9 s L r pa co).lv v
         from h) (ko v)))
   · exact ZL (ZD ⟨v,⟨h1.symm,XQ.mpr h2⟩,rfl⟩)
  have hWk:∀ k≤ s,d5 (pN p G) u k=ZA (fX L r xs '' {t |
      (c9 s L r pa co).lv t=1∧((c9 s L r pa co).df t).2.val<k})⊔pN p G:=
    λk hk=>ac6 p u H0 jz jA H1 Hx QH hL1 Qc hk
  have n5:=QD hp hG (c9 s L r pa co) hd (fX L r xs) d6 ko f9
  have aeY:=Lc (c9 s L r pa co) (fX L r xs) hp hG hd ko f9
  have hw3:∀ t:Fin (c9 s L r pa co).n,(c9 s L r pa co).lv t=2→
      ((c9 s L r pa co).df t).2.val≤
        ((c9 s L r pa co).df ((c9 s L r pa co).df t).1).2.val:=by
   intro t ht
   have jc:e9 (bR L r) L t.val=1+1:=ht
   obtain ⟨-,hi,h1,h2⟩:=qE (L:=L) (pa:=pa) (co:= co) H0 jz jA t jc
   have Kb:(c9 s L r pa co).lv ((c9 s L r pa co).df t).1+1=(c9 s L r pa co).lv t:=hd.zC t (by omega)
   have ht1:e9 (bR L r) L ((kZ L r pa co t).1).val=0+1:=by have e:(c9 s L r pa co).lv ((c9 s L r pa co).df t).1=1:=(by omega);exact e
   obtain ⟨-, -, -,h4⟩:=qE (L:=L) (pa:=pa) (co:= co) H0 jz jA _ ht1
   have h5:((kZ L r pa co t).1).val - aD (bR L r) (0+1)=pa (1+1) (t.val - aD (bR L r) (1+1)):=by rw[h1];exact Yk _ _
   show ((kZ L r pa co t).2).val≤((kZ L r pa co (kZ L r pa co t).1).2).val
   rw[h4,h2,h5]
   exact Hw3 _ hi
  refine ⟨⟨(c9 s L r pa co).n,(c9 s L r pa co).s,(c9 s L r pa co).lv,(c9 s L r pa co).df,fD p (c9 s L r pa co) (fX L r xs),b,c⟩,fX L r xs,rfl,?_,λw i hw hi=>?_⟩
  refine
    { core:=λt ht=>Dx u H0 QH t ht
      valid:=hv
      bounded:=hb
      fq:=hr
      a_pos:=ha1
      GI:=?_
      f4:=?_
      lN:=?_
      Gd:=i6
      yF:=?_
      Ku:=λt t' ht jc Mv=>abE H0 jz jA Cz t t' ht jc Mv
      LX:=λt t' ht jc h1 h2=>ab2 H0 jz jA GF t t' ht jc h1 h2
      flag:=hWk
      Iz:=λk CX CS=>QQ p u gN hWk CX CS
      lB:=n5
      u9:=λe e' he he' h=>aaw _ (fX L r xs) hr.card n5 e e' he he' h
      K5:= f9
      abw:=λw j=>aeY w j
      adV:=⟨L+1,rfl⟩
      w3:=hw3 }
  · calc aD (bR L r) (L+1)=∑ _t:Fin (aD (bR L r) (L+1)),1:=by simp
      _≤∑ t,fD p (c9 s L r pa co) (fX L r xs) t:=Z7 (λt _=>ha1 t)
  · intro t w;constructor;(· intro h;have h':e9 (bR L r) L t.val=w:=h;obtain ⟨h1,h2, -⟩:=Ck (ℓ:=bR L r) t.isLt;rw[h']at h1 h2;rw[dO]at h2;exact ⟨h1,h2⟩);· rintro ⟨h1,h2⟩;by_cases hw:w≤L;(· exact DA hw h1 (lt_of_lt_of_eq h2 (dO (bR L r) w).symm));· exfalso;have h3:=h_ (bR L r) (show L+1≤w by omega);have h4:t.val<aD (bR L r) (L+1):=t.isLt;omega
  · intro w;by_cases hw:w≤L;· rw[lH hw];exact EO w hw
    · rw [aaA hw,XB,W6]
      obtain ⟨w',rfl⟩:∃ w',w=w'+1:=⟨w - 1,by omega⟩
      have h1:lcs G (w'+1)=⊥:=le_bot_iff.mp
        ((bC (D:=G) (show L+1≤w'+1 by omega)).trans (VG HL))
      have h2:dH p G (w'+1)=⊥:=le_bot_iff.mp ((pW p w').trans (VG h1));rw[h1,h2]
  · intro w;rcases w with (_ | w);(· rw[lcs_zero, ← h0];refine le_sup_of_le_left (ZW ?_);rintro _ ⟨i,hi,rfl⟩;exact ⟨⟨_,qH (Z4 L) hi⟩,wN (Z4 L) hi,Ec xs (Z4 L) hi⟩);· exact Cd (s:=s) (pa:=pa) (co:= co) HU HL w
  · show (if h:aD (bR L r) w+i<aD (bR L r) (L+1) then
        fX L r xs ⟨aD (bR L r) w+i,h⟩ else 1)=xs w i
    rw[dif_pos (qH hw hi)];exact Ec xs hw hi
noncomputable def gR [Finite G] (p s:ℕ) (u:ℕ→G) (w:ℕ):ℕ:=(a7 p s u (gC p s u) w).r
noncomputable def Bv [Finite G] (p s:ℕ) (u:ℕ→G) (w i:ℕ):G:=(a7 p s u (gC p s u) w).x i
noncomputable def Qt [Finite G] (p s:ℕ) (u:ℕ→G) (w i:ℕ):ℕ:=(a7 p s u (gC p s u) w).l6 i
noncomputable def A4 [Finite G] (p s:ℕ) (u:ℕ→G) (w i:ℕ):ℕ:=(a7 p s u (gC p s u) w).gJ i
lemma r8 (p s:ℕ) (u:ℕ→G) (L0:lP G) (i:ℕ):(a7 p s u L0 1).gJ i=ez (dD (dV s u 0 L0) (dH p G 1) (cN s 0 L0)) i/s:=by rw[wQ];exact vk
lemma Ek (p s:ℕ) (u:ℕ→G) (L0:lP G) (i:ℕ):(a7 p s u L0 1).l6 i=ez (dD (dV s u 0 L0) (dH p G 1) (cN s 0 L0)) i % s:=by rw[wQ];exact uL
lemma vW (p s:ℕ) (u:ℕ→G) (L0:lP G) {i i':ℕ} (h:i≤ i') (gI:i'< (a7 p s u L0 1).r):(a7 p s u L0 1).gJ i≤(a7 p s u L0 1).gJ i':=by rw[r8,r8];have h1:i'< (dD (dV s u 0 L0) (dH p G 1) (cN s 0 L0)).card:=gI;exact Nat.div_le_div_right (acD _ h h1)
lemma DU (p s:ℕ) (u:ℕ→G) (L0:lP G) {i i':ℕ} (hi:i< (a7 p s u L0 1).r) (gI:i'< (a7 p s u L0 1).r) (hp:(a7 p s u L0 1).l6 i=(a7 p s u L0 1).l6 i') (hc:(a7 p s u L0 1).gJ i=(a7 p s u L0 1).gJ i'):i=i':=by rw[Ek,Ek]at hp;rw[r8,r8]at hc;have h1:=W7 (ez (dD (dV s u 0 L0) (dH p G 1) (cN s 0 L0)) i) s;have h2:=W7 (ez (dD (dV s u 0 L0) (dH p G 1) (cN s 0 L0)) i') s;rw[hp,hc]at h1;exact abD _ hi gI (h1.symm.trans h2)
lemma GJ [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) {s:ℕ}
    (hs:2≤ s) (u:ℕ→G) (gN:cW (pN p G) u s)
    (hW:d5 (pN p G) u s=lcs G 1)
    (i6:∀ k<s,u k∉ZA (u '' ZJ k)⊔cD p G):
    ∃ (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ),d.s=s∧d.n≤ m∧
      r 0=ZP G∧aE p u d X r :=by
 have:Fact p.Prime:=⟨hp⟩
 have n6:IsPGroup p G:=Z9 hG
 have:XP G:=n6.isNilpotent
 have lD:0<s:=by omega
 have kT:∀ a<s,(gC p s u).x a=u a:=λa ha=>oz p s u ha
 have kF:s≤(gC p s u).r :=VY s _
 have wB:ZA ((gC p s u).x '' ZJ (gC p s u).r)=⊤:=by apply e8;rw[eD n6,Yo];intro g _;exact abu p s u g
 have dC:=DN hp hG hW
 have hU:=Qb p s u (gC p s u) hp hG lD kT (by rw[wB,Oo]) dC kF
 obtain ⟨N,hN⟩:∃ N,lcs G N=⊥:=Yl.mp inferInstance
 have hL:lcs G (N+1+1)=⊥:=
   le_bot_iff.mp (hN▸bC (D:=G) (show N≤N+1+1 by omega))
 have BH:∀ w i,i<gR p s u w→Bv p s u w i∉ZA (Bv p s u w '' ZJ i)⊔dH p G w:=by intro w i hi;rcases w with (_ | w);(· exact aa9 p s u i6 hi);· exact Kh p s u (gC p s u) w hi
 have Heq:∀ w,ZA (Bv p s u w '' ZJ (gR p s u w))⊔dH p G w=lcs G w:=by intro w;rcases w with (_ | w);(· show ZA ((gC p s u).x '' ZJ (gC p s u).r)⊔cD p G=lcs G 0;rw[wB,Oo,lcs_zero]);· apply le_antisymm;(· refine sup_le ?_ (pW p w);rw[ZE];rintro _ ⟨i, -,rfl⟩;exact oP p s u (gC p s u) (w+1) i);· exact (hU w).trans (Sa (dK p (w+1)) _)
 have EO:∀ w,p^gR p s u w*ZB (dH p G w)=ZB (lcs G w):=by
  intro w
  have cQ:∀ i,Bv p s u w i∈lcs G w:=λi=>oP p s u (gC p s u) w i
  have hN':∀ j,(ZA (Bv p s u w '' ZJ j)⊔dH p G w).Normal:=(λj=>j7 p w _ (by rintro _ ⟨i, -,rfl⟩; exact cQ i));have h1:=tW hp hG (dH p G w) (v:=Bv p s u w) (gR p s u w) (λk hk=>BH w k hk);have h2:=lQ hp.pos (dH p G w) (Bv p s u w) hN' (λj=>rG p w _ (cQ j)) (gR p s u w);rw[Heq w]at h1 h2;exact le_antisymm h1 h2
 have aeo:gR p s u 0=ZP G:=by have h1:p^gR p s u 0*ZB (cD p G)=ZB (lcs G 0):=EO 0;have h2:=Xg (frattini G);rw[lw n6,eD n6]at h2;have h3:ZB (lcs G 0)=ZB G:=(by rw[lcs_zero,Yv]);have h4:0<ZB (cD p G):=XM;have h6:p^gR p s u 0*ZB (cD p G)=p^ZP G*ZB (cD p G):=(by rw[← h2, ← h3,h1]);exact Zj hp.two_le (YS h4 h6)
 have jz:∀ w i,i<gR p s u (w+1)→Qt p s u (w+1) i<gR p s u w:=λw i hi=> (m6 p s u (gC p s u) lD kF w hi).1
 have jA:∀ w i,i<gR p s u (w+1)→ A4 p s u (w+1) i<s:=λw i hi=> (m6 p s u (gC p s u) lD kF w hi).2.1
 have H1:∀ i,i<gR p s u 1→Qt p s u 1 i<A4 p s u 1 i:=λi hi=> (m6 p s u (gC p s u) lD kF 0 hi).2.2.1 rfl
 have Hx:∀ w i,i<gR p s u (w+1)→Bv p s u (w+1) i=⁅Bv p s u w (Qt p s u (w+1) i),Bv p s u 0 (A4 p s u (w+1) i)⁆:=by intro w i hi;obtain ⟨-,hc, -,he⟩:=m6 p s u (gC p s u) lD kF w hi;have e0:Bv p s u 0 (A4 p s u (w+1) i)=u (A4 p s u (w+1) i):= oz p s u hc;rw[e0];exact he
 have Qc:∀ k≤ s,∀ a b,a<b→ b<k→⁅u a,u b⁆∈ZA (Bv p s u 1 '' {i | i<gR p s u 1∧A4 p s u 1 i<k})⊔pN p G:=λk hk a b hab hb=>nD p s u (gC p s u) lD kT hk hab hb
 have Cz:∀ i i',i≤ i'→i'<gR p s u 1→ A4 p s u 1 i≤A4 p s u 1 i':=λi i' h gI=>vW p s u (gC p s u) h gI
 have GF:∀ i i',i<gR p s u 1→i'<gR p s u 1→Qt p s u 1 i=Qt p s u 1 i'→ A4 p s u 1 i=A4 p s u 1 i'→i=i':=λi i' hi gI hp' hc=>DU p s u (gC p s u) hi gI hp' hc
 have Hw3:∀ i,i<gR p s u 2→ A4 p s u 2 i≤A4 p s u 1 (Qt p s u 2 i):=λi hi=>aak p s u (gC p s u) hi
 obtain ⟨d,X,pG,n7, -⟩:=KE (L:=N+1) (r :=gR p s u) (xs:=Bv p s u) (pa:=Qt p s u) (co:=A4 p s u) hp hG u kF jz jA H1 Hx kT wB (λw _=>hU w) hL (by omega) BH (λw _=>EO w) Qc Cz GF gN Hw3
 refine ⟨d,X,bR (N+1) (gR p s u),pG,?_,?_,n7⟩
 · have h1:=n7.fq.card;rw[hG]at h1;have h2:=Zj hp.two_le h1;rw[h2];exact n7.GI
 · rw[lH (Z4 _)];exact aeo
lemma sw [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m)
    (w5:lcs G 1≠⊥):
    ∃ (u:ℕ→G) (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ),
      2≤bD G∧d.s=bD G∧
      lcs G 1≤⁅ZA (u '' ZJ d.s),ZA (u '' ZJ d.s)⁆⊔lcs G 2∧
      cW (pN p G) u d.s∧d5 (pN p G) u d.s=lcs G 1∧
      (∀ k<d.s,u k∉ZA (u '' ZJ k)⊔cD p G)∧
      d.n≤ m∧r 0=ZP G∧aE p u d X r :=by
 obtain ⟨bU,u,gN,hW,i6,dC⟩:=F7 hp hG w5
 obtain ⟨d,X,r,pG,b8,aeb,n7⟩:=GJ hp hG bU u gN hW i6
 refine ⟨u,d,X,r,bU,pG,?_,?_,?_,?_,b8,aeb,n7⟩
 · rw[pG];exact dC
 · rw[pG];exact gN
 · rw[pG];exact hW
 · rw[pG];exact i6
end aZ
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
abbrev aR (c:ℕ) (r :Fin c→ℕ):Type:=Σ i:Fin c,Fin (r i)
abbrev kL (p c:ℕ) (r :Fin c→ℕ) (a:aR c r→ℕ):Type:=(k:aR c r)→(h:aR c r)→Fin (p^a h)
section PowerWordCount
variable (p:ℕ) {c:ℕ} {r :Fin c→ℕ} (a:aR c r→ℕ)
def kA (k h:aR c r) (x:ℕ):Prop:=k.1<h.1∨(h.1=k.1∧h.2.val<k.2.val∧p∣x)∨x =0
def oL (B:kL p c r a):Prop:=∀ k h,kA p k h (B k h).val
def CH (k h:aR c r):ℕ:=(if k.1<h.1 then a h else 0)+(if h.1=k.1∧h.2.val<k.2.val then a h - 1 else 0)
def sL (i:Fin c):ℕ:=∑ v:Fin (r i),a ⟨i,v⟩
def oQ (i:Fin c):ℕ:=∑ u∈Za.filter (λu=>i<u),sL a u
def qC:ℕ:=∑ i:Fin c,(r i* oQ a i+∑ v:Fin (r i),(r i - 1 - v.val)*(a ⟨i,v⟩ - 1))
def kN:ℕ:=∑ i:Fin c,(r i* oQ a i+(r i - 1)*(sL a i - r i))
lemma Q0 (k h:aR c r):ZB {x:Fin (p^a h)//kA p k h x.val}≤p^CH a k h:=by
 unfold CH;by_cases h1:k.1<h.1
 · have h2:¬ (h.1=k.1∧h.2.val<k.2.val):=(by intro h';rw[h'.1]at h1;exact Um _ h1);rw[if_pos h1,if_neg h2,add_zero]
   calc ZB {x:Fin (p^a h)//kA p k h x.val}≤ZB (Fin (p^a h)):=
         Finite.card_subtype_le _
     _=p^a h:=Xv _
 · by_cases h2:h.1=k.1∧h.2.val<k.2.val
   · rw [if_neg h1,if_pos h2,zero_add];have xg:∀ x:{x:Fin (p^a h)//kA p k h x.val},p∣x.1.val:=by intro x;have hx:=x.2;unfold kA at hx;rcases hx with (h' | ⟨_,_,hd⟩ | h0);(· exact absurd h' h1);(· exact hd);· rw[h0];exact dvd_zero p
     have f8:∀ x:{x:Fin (p^a h)//kA p k h x.val},x.1.val/p<p^(a h - 1):=by
      intro x;have hx:x.1.val<p^a h:=x.1.isLt;rcases Ym (a h) with (ha | ha);· have hp1:p^a h=1:=(by rw[ha,XB]);have kT:x.1.val=0:=(by omega);have e:a h - 1=0:=(by omega);rw[e,kT,Nat.zero_div,XB];exact Nat.one_pos
      · obtain ⟨n,hn⟩:∃ n,a h=n+1:=⟨a h - 1,by omega⟩
        have pO:x.1.val<p*p^n:=(by rw[← Vf, ← hn];exact hx);have e:a h - 1=n:=(by omega);rw[e];exact Nat.div_lt_of_lt_mul pO
     let f:{x:Fin (p^a h)//kA p k h x.val}→Fin (p^(a h - 1)):=λx => ⟨x.1.val/p,f8 x⟩
     have hf:Zv f:=by
      intro x y Bh;have e:x.1.val/p=y.1.val/p:= congrArg SP Bh;apply Zm;apply YU
      calc x.1.val=x.1.val/p*p:=(OW (xg x)).symm
        _=y.1.val/p*p:=by rw[e]
        _=y.1.val:= OW (xg y)
     calc ZB {x:Fin (p^a h)//kA p k h x.val}≤ZB (Fin (p^(a h - 1))):=
           Z8 f hf
       _=p^(a h - 1):=Xv _
   · rw [if_neg h1,if_neg h2,add_zero,XB];have h0:∀ x:{x:Fin (p^a h)//kA p k h x.val},x.1.val=0:=(by intro x;have hx:=x.2;unfold kA at hx;rcases hx with (h' | ⟨e1,e2,_⟩ | h0);(· exact absurd h' h1);(· exact (h2 ⟨e1,e2⟩).elim);· exact h0);have hf:Zv (λ_:{x:Fin (p^a h)//kA p k h x.val}=> ()):=by intro x y _;apply Zm;apply YU;rw[h0 x,h0 y]
     calc ZB {x:Fin (p^a h)//kA p k h x.val}≤ZB Unit:=
           Z8 _ hf
       _=1:=Nat.card_unique
lemma E5:ZB {B:kL p c r a//oL p a B}≤p^(∑ k,∑ h,CH a k h):=by
 have e1:{B:kL p c r a//oL p a B}≃((k:aR c r)→{row:(h:aR c r)→Fin (p^a h)//∀ h,kA p k h (row h).val}):= @Equiv.subtypePiEquivPi (aR c r) (λ_=> (h:aR c r)→Fin (p^a h)) (λk row=> ∀ h,kA p k h (row h).val);have e2:∀ k:aR c r,{row:(h:aR c r)→Fin (p^a h)//∀ h,kA p k h (row h).val}≃((h:aR c r)→{x:Fin (p^a h)//kA p k h x.val}):=(λk=> @Equiv.subtypePiEquivPi (aR c r) (λh=>Fin (p^a h)) (λh x =>kA p k h x.val));rw[YA e1,OE]
 calc ∏ k,ZB {row:(h:aR c r)→Fin (p^a h)//∀ h,kA p k h (row h).val}
       =∏ k,∏ h,ZB {x:Fin (p^a h)//kA p k h x.val}:=by refine Tw rfl (λk _=>?_);rw[YA (e2 k),OE]
   _≤∏ k,∏ h,p^CH a k h:=Uw λk _=>Uw λh _=>Q0 p a k h
   _=p^(∑ k,∑ h,CH a k h):=by simp only[XF]
lemma abH:∑ k,∑ h,CH a k h=qC a:=by
 unfold qC;rw[Tj];refine Z5 rfl (λi _=>?_);have hA:∑ h:aR c r,(if i<h.1 then a h else 0)= oQ a i:=by rw[Tj];unfold oQ sL;rw[Xn];refine Z5 rfl (λu _=>?_);by_cases hu:i<u;(· simp[hu]);· simp[hu]
 have hB:∀ j:Fin (r i),
     ∑ h:aR c r,(if h.1=i∧h.2.val<j.val then a h - 1 else 0)=
       ∑ v:Fin (r i),(if v.val<j.val then a ⟨i,v⟩ - 1 else 0):=by
   intro j
   rw[Tj,Fintype.sum_eq_single i]
   · simp
   · intro u hu;simp[hu]
 have afh:∀ j:Fin (r i),∑ h,CH a ⟨i,j⟩ h= oQ a i+∑ v:Fin (r i),(if v.val<j.val then a ⟨i,v⟩ - 1 else 0):=(by intro j;rw[← hA, ← hB j, ← WG];rfl);rw[Z5 rfl λj _=>afh j,WG,Yt,Y9,Z3,smul_eq_mul,OX];congr 1;refine Z5 rfl (λv _=>?_);rw[← Xn,Yt,smul_eq_mul];congr 1;rw[← Fin.card_Ioi (a:=v)];congr 1;ext j;simp
lemma BL (ha:∀ k,1≤a k):qC a≤kN a:=by unfold qC kN;refine Z7 (λi _=>?_);have hs:∑ v:Fin (r i),(a ⟨i,v⟩ - 1)=sL a i - r i:=(by have h1:∑ v:Fin (r i),(a ⟨i,v⟩ - 1+1)=sL a i:=Z5 rfl (λv _=>V5 (ha _));rw[WG,Yt,Y9,Z3,smul_eq_mul,Ud]at h1;omega);have h2:∑ v:Fin (r i),(r i - 1 - v.val)*(a ⟨i,v⟩ - 1)≤∑ v:Fin (r i),(r i - 1)*(a ⟨i,v⟩ - 1):=Z7 (λv _=>Zw (Ra _ _) YJ);rw[← Ob,hs]at h2;exact Tk h2 _
lemma KJ:ZB {B:kL p c r a//oL p a B}≤p^qC a:=by rw[← abH];exact E5 p a
end PowerWordCount
section PowerWordGroup
variable {p:ℕ} [hp:Fact p.Prime]
lemma wP {Q:Type u} [Group Q] [Finite Q] (hQ:IsPGroup p Q) {n:ℕ} (y:Fin n→Q) (d6:ZA (ZF y)=⊤) (QC:∀ v,ZA (y '' {w | w≠v})≠⊤) (e:Fin n→ℕ) (he:(ZV λv=>y v^e v).prod∈frattini Q) (v:Fin n):p∣e v:=by by_contra hv;have kq:(dN Q).ker= frattini Q:=J8 hQ;have qg:∏ w,(dN Q) (y w)^e w=1:=(by have h1:(dN Q) (ZV λv=>y v^e v).prod=1:=(by rw[← Zn,kq];exact he);rw[Rr,UE,O1]at h1;simp only[TW,map_pow]at h1;exact h1);have hM:(dN Q) (y v)^e v∈(ZA (y '' {w | w≠v})).map (dN Q):=(by have h2:(dN Q) (y v)^e v*∏ w∈Za.erase v,(dN Q) (y w)^e w=1:=(by rw[UR Za (λw=> (dN Q) (y w)^e w) (Zd v)];exact qg);have h3:∏ w∈Za.erase v,(dN Q) (y w)^e w∈(ZA (y '' {w | w≠v})).map (dN Q):=(by refine prod_mem (λw hw=>?_);have cQ:y w∈y '' {w | w≠v}:=⟨w,WE hw,rfl⟩;exact pow_mem (V8 (dN Q) (ZD cQ)) _);rw[TD h2];exact inv_mem h3);have aer :(dN Q) (y v)^p=1:=(by rw[← map_pow, ← Zn,kq,eD hQ];exact gP p (y v));have acI:Nat.Coprime (e v) p:=Nat.Coprime.symm ((Tu hp.out).mpr hv);have hyM:(dN Q) (y v)∈(ZA (y '' {w | w≠v})).map (dN Q):=(by have e1:(dN Q) (y v)=((dN Q) (y v)^(e v:ℤ))^(Nat.gcdA (e v) p)*((dN Q) (y v)^(p:ℤ))^(Nat.gcdB (e v) p):=(by rw[← Tz, ← Tz, ← Oj, ← OZ,Nat.Coprime.gcd_eq_one acI,PY,zpow_one]);rw[e1];refine mul_mem (Ol ?_ _) (Ol ?_ _);(· rw[Wt];exact hM);· rw[Wt,aer];exact one_mem _);obtain ⟨s,hs,hsy⟩:=Zp.mp hyM;have hyK:y v∈ZA (y '' {w | w≠v})⊔frattini Q:=(by have hk:s⁻¹*y v∈frattini Q:=(by rw[← kq,Zn,YN,WA,hsy,Om]);have ow:y v=s*(s⁻¹*y v):=(by group);rw[ow];exact VO hs hk);have qA:ZA (y '' {w | w≠v})⊔frattini Q=⊤:=(by rw[Yo, ← d6,ZE];rintro _ ⟨w,rfl⟩;by_cases hw:w=v;(· rw[hw];exact hyK);· have cQ:y w∈y '' {w | w≠v}:=⟨w,hw,rfl⟩;exact ZL (ZD cQ));exact QC v (e8 qA)
lemma Ac {H:Type u} [Group H] (N:Subgroup H) [N.Normal] [Finite (H⧸N)] (hQ:IsPGroup p (H⧸N)) {n:ℕ} (x:Fin n→H) (d6:ZA (ZF λv=> (x v:H⧸N))=⊤) (QC:∀ v,ZA ((λw=> (x w:H⧸N)) '' {w | w≠v})≠⊤) (j:Fin n) (A:ℕ) (hA:1≤A) (b:Fin n→ℕ) (z:H) (hz:z∈N) (nU:x j^p^A=(ZV λv=>x v^b v).prod*z) (v:Fin n):p∣b v:=by
  refine wP hQ (λv=> (x v:H⧸N)) d6 QC b ?_ v;show (ZV λv=> (x v:H⧸N)^b v).prod∈frattini (H⧸N);have h1:((x j^p^A:H):H⧸N)=(((ZV λv=>x v^b v).prod:H):H⧸N):=(by rw[nU,QuotientGroup.mk_mul,(Yc z).mpr hz,Ud]);have h2:(((ZV λv=>x v^b v).prod:H):H⧸N)=(ZV λv=> (x v:H⧸N)^b v).prod:=(by rw[← Yh,Rr,UE];simp only[TW,Yh,VE]);rw[← h2, ← h1,VE,eD hQ]
  obtain ⟨A',rfl⟩:∃ A',A=A'+1:=⟨A - 1,by omega⟩
  rw[show p^(A'+1)=p*p^A' from Vf p A',WP];exact pow_mem (gP p _) _
abbrev fo (G:Type u) [Group G] (i:ℕ):Type u:=↥(lcs G i)⧸(lcs G (i+1)).subgroupOf (lcs G i)
structure k8 (p:ℕ) {G:Type u} [Group G] {c:ℕ} {r :Fin c→ℕ}
    (a:aR c r→ℕ) (g:aR c r→G) (B:kL p c r a):Prop where
  mem:∀ k,g k∈lcs G k.1
  gen:∀ i:Fin c,ZA (ZF λv:Fin (r i)=> (YC (⟨g ⟨i,v⟩,mem ⟨i,v⟩⟩:lcs G i):fo G i))=⊤
  irr :∀ (i:Fin c) (v:Fin (r i)),ZA ((λw:Fin (r i)=> (YC (⟨g ⟨i,w⟩,mem ⟨i,w⟩⟩:lcs G i):fo G i)) '' {w | w≠v})≠⊤
  pos:∀ k,1≤a k
  supp:∀ k h,¬ k.1<h.1→¬ (h.1=k.1∧h.2.val<k.2.val)→(B k h).val=0
  pow : ∀ (i:Fin c) (j:Fin (r i)),g ⟨i,j⟩^p^a ⟨i,j⟩=
      (ZV λv:Fin (r i)=>g ⟨i,v⟩^(B ⟨i,j⟩ ⟨i,v⟩).val).prod*
      (ZV λu:Fin c=>if i<u then
        (ZV λv:Fin (r u)=>g ⟨u,v⟩^(B ⟨i,j⟩ ⟨u,v⟩).val).prod else 1).prod
lemma mo {G:Type u} [Group G] {c:ℕ} {r :Fin c→ℕ} (g:aR c r→G)
    (cQ:∀ k,g k∈lcs G k.1) (b:aR c r→ℕ) (i:Fin c):
    (List.ofFn λu:Fin c=>if i<u then
      (ZV λv:Fin (r u)=>g ⟨u,v⟩^b ⟨u,v⟩).prod else 1).prod∈
        lcs G ((i:ℕ)+1):=by
  refine W8 _ λx hx =>?_
  rw[XG]at hx
  obtain ⟨u,rfl⟩:=hx
  dsimp only
  split_ifs with hu
  · refine W8 _ (λy hy=>?_);rw[XG]at hy;obtain ⟨v,rfl⟩:=hy;exact Xy _ (bC (Nat.succ_le_of_lt (hu:(i:ℕ)<u)) (cQ ⟨u,v⟩)) _
  · exact Yn _
lemma k8.K4 {G:Type u} [Group G] [Finite G] (hG:IsPGroup p G) {c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G} {B:kL p c r a} (hd:k8 p a g B) (i:Fin c) (j v:Fin (r i)):p∣(B ⟨i,j⟩ ⟨i,v⟩).val:=by
 have hQ:IsPGroup p (fo G i):=(hG.to_subgroup _).to_quotient _;have f9:=mo g hd.mem (λh=> (B ⟨i,j⟩ h).val) i
 have Nk:(ZV λu:Fin c=>if i<u then
     (ZV λv:Fin (r u)=>g ⟨u,v⟩^(B ⟨i,j⟩ ⟨u,v⟩).val).prod else 1).prod∈
       lcs G i:=bC (Xb _) f9
 have hz:(⟨_,Nk⟩:lcs G i)∈(lcs G ((i:ℕ)+1)).subgroupOf (lcs G i):=ZU.mpr f9
 have nU:(⟨g ⟨i,j⟩,hd.mem ⟨i,j⟩⟩:lcs G i)^p^a ⟨i,j⟩=
     (ZV λw:Fin (r i)=>
       (⟨g ⟨i,w⟩,hd.mem ⟨i,w⟩⟩:lcs G i)^(B ⟨i,j⟩ ⟨i,w⟩).val).prod*⟨_,Nk⟩:=by
   apply (lcs G i).subtype_injective
   rw[YN,map_pow,Rr,UE]
   simp only[TW,map_pow,UU]
   exact hd.pow i j
 exact Ac ((lcs G ((i:ℕ)+1)).subgroupOf (lcs G i)) hQ (λw=> (⟨g ⟨i,w⟩,hd.mem ⟨i,w⟩⟩:lcs G i)) (hd.gen i) (hd.irr i) j (a ⟨i,j⟩) (hd.pos _) (λw=> (B ⟨i,j⟩ ⟨i,w⟩).val) _ hz nU v
lemma k8.ac5 {G:Type u} [Group G] [Finite G] (hG:IsPGroup p G) {c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G} {B:kL p c r a} (hd:k8 p a g B):oL p a B:=by rintro ⟨i,j⟩ ⟨u,v⟩;by_cases h1:i<u;(· exact XC h1);by_cases h2:u=i∧v.val<j.val;(· obtain ⟨hu,hv⟩:=h2;subst hu;exact XS (XC ⟨rfl,hv,hd.K4 hG _ _ _⟩));· exact XS (XS (hd.supp ⟨i,j⟩ ⟨u,v⟩ h1 h2))
def lG (p c:ℕ) (r :Fin c→ℕ) (a:aR c r→ℕ):Set (kL p c r a):=
  {B | ∃ (G:Type) (_:Group G) (_:Finite G) (g:aR c r→G),
    IsPGroup p G∧k8 p a g B}
lemma Aa (c:ℕ) (r :Fin c→ℕ) (a:aR c r→ℕ):(lG p c r a).ncard≤p^qC a:=by
 have gG:lG p c r a⊆{B | oL p a B}:=by rintro B ⟨G,_,_,g,hG,hd⟩;exact hd.ac5 hG
 calc (lG p c r a).ncard≤{B | oL p a B}.ncard:=
       YY gG (Zb _)
   _=ZB {B:kL p c r a//oL p a B}:=(WB _).symm
   _≤p^qC a:=KJ p a
lemma A7 (c:ℕ) (r :Fin c→ℕ) (a:aR c r→ℕ) (ha:∀ k,1≤a k):(lG p c r a).ncard≤p^kN a:=(Aa c r a).trans (Zq hp.out.pos (BL a ha))
lemma z6 {Q:Type u} [Group Q] {n:ℕ} (y:Fin n→Q) (og:∀ (m:ℕ) (z:Fin m→Q),ZA (ZF z)=⊤→n≤ m) (v:Fin n):ZA (y '' {w | w≠v})≠⊤:=by
  intro qA
  obtain ⟨m,rfl⟩:∃ m,n=m+1:=⟨n - 1,by have:=v.isLt; omega⟩
  have hr :ZF (y∘v.succAbove)=y '' {w | w≠v}:=(by rw[Wi,Fin.range_succAbove];ext w;simp);have h:= og m (y∘v.succAbove) (by rw[hr]; exact qA);omega
lemma kC {M:Type*} [Monoid M] (n:ℕ):∀ (f:Fin n→M) (i:Fin n),(∀ u,u< i→ f u=1)→(ZV f).prod= f i*(ZV λu=>if i<u then f u else 1).prod:=by
  induction n with
  | zero=>intro f i; exact i.elim0
  | succ n ih=>
    intro f i hf;rcases Fin.eq_zero_or_eq_succ i with (rfl | ⟨i',rfl⟩);· simp[TB,Fin.succ_pos]
    · have hf0:f 0=1:=hf 0 (Fin.succ_pos i');have hrec:=ih (λu=>f u.succ) i' (λu hu=>hf u.succ (TI.mpr hu));rw[TB,RV,hf0,W6,hrec];conv_rhs=>rw[TB,RV]
      simp[TI,Oz]
section Bridge
variable {G:Type u} [Group G] {c:ℕ} {r :Fin c→ℕ}
def cZ (g:aR c r→G) (e:aR c r→ℕ) (u:Fin c):G:=(ZV λv:Fin (r u)=>g ⟨u,v⟩^e ⟨u,v⟩).prod
def jD (g:aR c r→G) (e:aR c r→ℕ):G:=(ZV λu:Fin c=>cZ g e u).prod
def Bw (g:aR c r→G) (i:Fin c) (j:ℕ):Subgroup G:=ZA {x | ∃ v:Fin (r i),v.val<j∧g ⟨i,v⟩=x}⊔lcs G ((i:ℕ)+1)
def FO (i:Fin c) (j:ℕ) (e:aR c r→ℕ):Prop:=∀ h:aR c r,(h.1< i∨(h.1=i∧j≤h.2.val))→e h=0
structure oR (p:ℕ) (a:aR c r→ℕ) (g:aR c r→G) where
  coord:G→(h:aR c r)→Fin (p^a h)
  uniq:∀ e:(h:aR c r)→Fin (p^a h),coord (jD g λh=> (e h).val)=e
  sub:∀ (i:Fin c) (j:ℕ) (x:G),x∈Bw g i j→∃ e:(h:aR c r)→Fin (p^a h),FO i j (λh=> (e h).val)∧jD g (λh=> (e h).val)=x
lemma oR.r7 {p:ℕ} {a:aR c r→ℕ} {g:aR c r→G}
    (nf:oR p a g) (i:Fin c) (j:ℕ) (x:G) (hx:x∈Bw g i j):
    FO i j (λh=> (nf.coord x h).val)∧
      jD g (λh=> (nf.coord x h).val)=x:=by
  obtain ⟨e,he,qg⟩:=nf.sub i j x hx
  have hc:nf.coord x =e:=by rw[← qg];exact nf.uniq e
  rw[hc]
  exact ⟨he,qg⟩
structure aZ (p:ℕ) (a:aR c r→ℕ) (g:aR c r→G) where
  mem:∀ k,g k∈lcs G k.1
  gen:∀ i:Fin c,ZA (ZF λv:Fin (r i)=> (YC (⟨g ⟨i,v⟩,mem ⟨i,v⟩⟩:lcs G i):fo G i))=⊤
  minimum:∀ (i:Fin c) (n:ℕ) (y:Fin n→ fo G i),ZA (ZF y)=⊤→ r i≤n
  pos:∀ k,1≤a k
  rel:∀ (i:Fin c) (j:Fin (r i)),g ⟨i,j⟩^p^a ⟨i,j⟩∈Bw g i j.val
  nf:oR p a g
def aZ.dG {p:ℕ} {a:aR c r→ℕ} {g:aR c r→G} (S:aZ p a g):kL p c r a:=λk=>S.nf.coord (g k^p^a k)
lemma aZ.D3 {p:ℕ} {a:aR c r→ℕ} {g:aR c r→G}
    (S:aZ p a g):k8 p a g S.dG where
  mem:=S.mem
  gen:=S.gen
  irr :=λi v=>z6 _ (S.minimum i) v
  pos:=S.pos
  supp:=by rintro ⟨i,j⟩ ⟨u,v⟩ h1 h2;have hs:=(S.nf.r7 i j.val _ (S.rel i j)).1;refine hs ⟨u,v⟩ ?_;have n9:u≤ i:=not_lt.mp h1;rcases lt_or_eq_of_le n9 with (hu | hu);(· exact XC hu);· subst hu;exact XS ⟨rfl,not_lt.mp λhv=>h2 ⟨rfl,hv⟩⟩
  pow := by
    intro i j;obtain ⟨hs,qg⟩:=S.nf.r7 i j.val _ (S.rel i j)
    show g ⟨i,j⟩^p^a ⟨i,j⟩=
      (ZV λv:Fin (r i)=>g ⟨i,v⟩^(S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) ⟨i,v⟩).val).prod*
      (List.ofFn λu:Fin c=>if i<u then
        (ZV λv:Fin (r u)=>
          g ⟨u,v⟩^(S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) ⟨u,v⟩).val).prod else 1).prod
    have hf:∀ u,u< i→ cZ g (λh=> (S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) h).val) u=1:=(by intro u hu;unfold cZ;refine WC (λx hx =>?_);rw[XG]at hx;obtain ⟨v,rfl⟩:=hx;have h0:(S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) ⟨u,v⟩).val=0:=hs ⟨u,v⟩ (XC hu);show g ⟨u,v⟩^(S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) ⟨u,v⟩).val=1;rw[h0,XB]);have ow:=kC _ (λu=>cZ g (λh=> (S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) h).val) u) i hf;conv_lhs=>rw[← qg]
    exact ow
end Bridge
lemma aZ.Lz {G:Type} [Group G] [Finite G] (hG:IsPGroup p G) {c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G} (S:aZ p a g):S.dG∈lG p c r a:=⟨G,inferInstance,inferInstance,g,hG,S.D3⟩
end PowerWordGroup
end OMA.SimsLite
namespace OMA.SimsLite
section DataCount
lemma zQ {α β:Type*} {S:Set α} (D:Finset β) (F:α→β) (hF:∀ s∈S,F s∈D) (eW:WT F S):S.ncard≤D.card:=by have h:=YL (t:=(D:Set β)) F (λs hs=>Yx.2 (hF s hs)) eW D.finite_toSet;rwa[Xw]at h
lemma Cc {α β:Type*} {S:Set α} (D:Finset β) (P:α→β→Prop) (n5:∀ s∈S,∃ d∈D,P s d) (aaZ:∀ s₁∈S,∀ s₂∈S,∀ d,P s₁ d→P s₂ d→s₁=s₂):S.ncard≤D.card:=by
 classical
 rcases D.eq_empty_or_nonempty with (hD | ⟨d₀, -⟩);· have hS:S= ∅ :=(by ext s;simp only[UN,iff_false];intro hs;obtain ⟨d,hd, -⟩:=n5 s hs;simp[hD]at hd);simp[hS]
 · let F:α→β:=λs=>if h:∃ d∈D,P s d then h.choose else d₀
   have hF:∀ s∈S,F s∈D ∧P s (F s):=(by intro s hs;have h:=n5 s hs;simp only[F,dif_pos h];exact h.choose_spec);refine zQ D F (λs hs=> (hF s hs).1) ?_;intro s₁ h₁ s₂ h₂ heq;have h₂':P s₂ (F s₁):=(by rw[heq];exact (hF s₂ h₂).2);exact aaZ s₁ h₁ s₂ h₂ (F s₁) (hF s₁ h₁).2 h₂'
lemma Dq {ι α:Type*} {β:ι→Type*} {S:Set α} (I:Finset ι) (D:∀ i,Finset (β i)) (P:∀ i,α→β i→Prop) (n5:∀ s∈S,∃ i∈I,∃ d∈D i,P i s d) (aaZ:∀ s₁∈S,∀ s₂∈S,∀ i d,P i s₁ d→P i s₂ d→s₁=s₂):S.ncard≤∑ i∈I,(D i).card:=by rw[← OF];refine Cc (I.sigma D) (λs x =>P x.1 s x.2) ?_ ?_;(· intro s hs;obtain ⟨i,hi,d,hd,h⟩:=n5 s hs;exact ⟨⟨i,d⟩,SJ.2 ⟨hi,hd⟩,h⟩);· rintro s₁ h₁ s₂ h₂ ⟨i,d⟩ hP₁ hP₂;exact aaZ s₁ h₁ s₂ h₂ i d hP₁ hP₂
abbrev oE (k n:ℕ):Type:={a:Fin k→Fin (n+1)//(∀ i,0< (a i).val)∧∑ i,(a i).val=n}
def oE.toComp {k n:ℕ} (a:oE k n):Composition n where
  blocks:=ZV (λi=> (a.1 i).val)
  blocks_pos:=by intro x hx;rw[List.mem_ofFn]at hx;obtain ⟨i,rfl⟩:=hx;exact a.2.1 i
  blocks_sum:=by rw[List.sum_ofFn];exact a.2.2
lemma oE.qG (k n:ℕ):Zv (@oE.toComp k n):=by intro a b h;have h2:ZV (λi=> (a.1 i).val)=ZV (λi=> (b.1 i).val):= congrArg Ri h;have h3:= OH h2;apply Zm;funext i;exact YU (congrFun h3 i)
lemma Bl (k n:ℕ):Zy (oE k n)≤2^(n - 1):=(SU _ (oE.qG k n)).trans_eq (composition_card n)
abbrev f5 (m c:ℕ):Type:={r :Fin c→Fin (m+1)//(∀ i,0< (r i).val)∧∑ i,(r i).val≤ m}
def f5.toComp {m c:ℕ} (r :f5 m c):Composition (m+1) where
  blocks:=ZV (λi=> (r.1 i).val) ++[m+1 - ∑ i,(r.1 i).val]
  blocks_pos:=by intro x hx;rw[List.mem_append,List.mem_ofFn,List.mem_singleton]at hx;rcases hx with (⟨i,rfl⟩ | rfl);(· exact r.2.1 i);· have:=r.2.2;omega
  blocks_sum:=by rw[List.sum_append,List.sum_ofFn,List.sum_singleton];have:=r.2.2;omega
lemma f5.qG (m c:ℕ):Zv (@f5.toComp m c):=by intro a b h;have h2:ZV (λi=> (a.1 i).val) ++[m+1 - ∑ i,(a.1 i).val]=ZV (λi=> (b.1 i).val) ++[m+1 - ∑ i,(b.1 i).val]:= congrArg Ri h;have h3:ZV (λi=> (a.1 i).val)=ZV (λi=> (b.1 i).val):=List.append_inj_left' h2 (by simp);have h4:= OH h3;apply Zm;funext i;exact YU (congrFun h4 i)
lemma Jb (m c:ℕ):Zy (f5 m c)≤2^m:=by have h:=SU _ (f5.qG m c);rw[composition_card,Xh]at h;exact h
def f5.tot {m c:ℕ} (r :f5 m c):ℕ:=∑ i,(r.1 i).val
def f5.r2 {m c:ℕ} (r :f5 m c):ℕ:=∑ i∈Za.filter (λi:Fin c=>i.val=1),(r.1 i).val
def f5.r3 {m c:ℕ} (r :f5 m c):ℕ:=∑ i∈Za.filter (λi:Fin c=>2≤ i.val),(r.1 i).val
lemma f5.NU {m c:ℕ} (r :f5 m c):r.r2+r.r3≤ m:=by have wJ:Disjoint (Za.filter (λi:Fin c=>i.val=1)) (Za.filter (λi:Fin c=>2≤ i.val)):=(by rw[Finset.disjoint_filter];intro i _ h1 h2;omega);unfold f5.r2 f5.r3;rw[← Finset.sum_union wJ];exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans r.2.2
lemma rD {ι:Type*} [Fintype ι] (f:ι→ℕ) (A B:ℕ) (hA:Zy ι≤A) (hB:∀ i,f i≤B):∑ i,f i≤A*B:=by
 calc ∑ i,f i≤∑ _i:ι,B:=Z7 (λi _=>hB i)
   _=Zy ι*B:=by simp
   _≤A*B:=Zw hA YJ
abbrev Lv (m s r₂ R₃:ℕ):Type:=(Fin r₂→Fin (s - 1))×(Fin R₃→Fin m×Fin m)
lemma N4 (m s r₂ R₃:ℕ):Zy (Lv m s r₂ R₃)=(s - 1)^r₂*(m*m)^R₃:=by simp only[Tm,Fintype.card_fun,Z3]
lemma Jt (m s r₂ R₃:ℕ) (hs:s≤ m+1) (hr :r₂+R₃≤ m):Zy (Lv m s r₂ R₃)≤ m^(2*m):=by
 rw[N4];rcases Ym m with (rfl | hm);· have h1:r₂=0:=(by omega);have h2:R₃=0:=(by omega);subst h1;subst h2;simp
 · calc (s - 1)^r₂*(m*m)^R₃≤ m^r₂*(m*m)^R₃:=
         Zw (XT (by omega) _) YJ
     _=m^(r₂+2*R₃):=by ring
     _≤ m^(2*m):=Zq hm (by omega)
lemma Ij (R m:ℕ):Zy (oE R m)≤2^(m - 1):=Bl R m
abbrev a8 (m:ℕ):Type:=Σ c:Fin (m+1),Σ s:Fin (m+1),Σ r :f5 m c.val,oE (s.val - 1) r.r2×Lv m s.val r.r2 r.r3×oE r.tot m
lemma Jh (m:ℕ):
    Zy (a8 m)≤
      (m+1)*((m+1)*(2^m*(2^(m - 1)*(m^(2*m)*2^(m - 1))))):=by
 rw[TK]
 refine rD _ _ _ (by simp) (λc=>?_)
 rw[TK]
 refine rD _ _ _ (by simp) (λs=>?_)
 rw[TK]
 refine rD _ _ _ (Jb m c.val) (λr=>?_)
 have hr :=r.NU
 rw[Tm,Tm]
 refine Zw ?_ (Zw ?_ ?_)
 · exact (Bl _ _).trans (Zq (by norm_num) (by omega))
 · exact Jt m s.val r.r2 r.r3 (by omega) hr
 · exact Ij r.tot m
lemma Dm (m:ℕ) (hm:1≤ m):Zy (a8 m)≤(m+1)^(5*m+2):=by
 refine (Jh m).trans ?_;have h1:2^(m - 1)≤2^m:=Zq (by norm_num) (Ra m 1);have h2:m^(2*m)≤(m+1)^(2*m):=XT (Xb m) _
 have h8:(8:ℕ)≤(m+1)^3:=by
  calc (8:ℕ)=2^3:=by norm_num
    _≤(m+1)^3:=XT (by omega) 3
 have h3:2^m*2^m*2^m≤(m+1)^(3*m):=by
  calc 2^m*2^m*2^m=(2*2*2)^m:=by rw[OY,OY]
    _=8^m:=by norm_num
    _≤((m+1)^3)^m:=XT h8 m
    _=(m+1)^(3*m):=by rw[← WP]
 calc (m+1)*((m+1)*(2^m*(2^(m - 1)*(m^(2*m)*2^(m - 1)))))
     ≤(m+1)*((m+1)*(2^m*(2^m*((m+1)^(2*m)*2^m)))):=Zw YJ (Zw YJ (Zw YJ (Zw h1 (Zw h2 h1))))
   _=(m+1)^2*(2^m*2^m*2^m)*(m+1)^(2*m):=by ring
   _≤(m+1)^2*(m+1)^(3*m)*(m+1)^(2*m):=Zw (Zw YJ h3) YJ
   _=(m+1)^(5*m+2):=by ring
end DataCount
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section ListProd
lemma u6 {D:Type u} [Group D]:∀ (n:ℕ) (f:Fin n→D),
    sprod n f=(ZV f).prod
  | 0,f=>by show (1:D)=(ZV f).prod;rw[RW,List.prod_nil]
  | n+1,f=>by show f 0*sprod n (λi=>f i.succ)=_;rw[u6 n,TB,RV]
lemma K9 {D:Type u} {n n':ℕ} (h:n=n') (F:ℕ→D):ZV (λt:Fin n=>F t.val)=ZV (λt:Fin n'=>F t.val):=by subst h;rfl
lemma AQ {D:Type u} [Monoid D] (r :ℕ→ℕ) (F:ℕ→D):∀ c:ℕ,
    (List.ofFn λt:Fin (aD r c)=>F t.val).prod=(ZV λi:Fin c=> (ZV λv:Fin (r i.val)=>F (aD r i.val+v.val)).prod).prod
  | 0=>by show (ZV λt:Fin 0=>F t.val).prod=(ZV λi:Fin 0=> (ZV λv:Fin (r i.val)=>F (aD r i.val+v.val)).prod).prod;rw[RW,RW]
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
    show (ZV λt:Fin (aD r c+r c)=>F t.val).prod=_;rw[hL,hR,Oc,Oc,AQ r F c,List.prod_singleton]
def tM {D:Type u} [One D] {n:ℕ} (f:Fin n→D) (k:ℕ):D:=
  if h:k<n then f ⟨k,h⟩ else 1
lemma En {D:Type u} [One D] {n:ℕ} (f:Fin n→D) (t:Fin n):tM f t.val= f t:=by unfold tM;exact dif_pos t.isLt
end ListProd
section LayerQuot
variable {G:Type u} [Group G]
lemma Br (i:ℕ) {N:ℕ} (x:Fin N→G) (hx:∀ v,x v∈lcs G i)
    (h:lcs G i≤ZA (ZF x)⊔lcs G (i+1)):
    ZA (ZF λv=>
      (YC (⟨x v,hx v⟩:lcs G i):fo G i))=⊤:=by
  set Y:=ZA (ZF λv=> (YC (⟨x v,hx v⟩:lcs G i):fo G i)) with hY
  have hK:lcs G i≤(Y.comap (ZG ((lcs G (i+1)).subgroupOf (lcs G i)))).map (lcs G i).subtype:=by refine h.trans (sup_le ?_ ?_);(· rw[ZE];rintro _ ⟨v,rfl⟩;exact ⟨⟨x v,hx v⟩,ZD ⟨v,rfl⟩,rfl⟩);· intro z hz;have Gm:z∈lcs G i:=bC (Xb i) hz;refine ⟨⟨z,Gm⟩,?_,rfl⟩;show ZG ((lcs G (i+1)).subgroupOf (lcs G i)) ⟨z,Gm⟩∈Y;have h1:ZG ((lcs G (i+1)).subgroupOf (lcs G i)) ⟨z,Gm⟩=1:=(Yc _).mpr (ZU.mpr hz);rw[h1];exact Y.one_mem
  rw[Yo]
  rintro q -
  obtain ⟨z,rfl⟩:=Z1 q
  obtain ⟨z',Gm,hzz⟩:=hK z.2
  have hz2:z'=z:=Zm hzz
  rw[hz2]at Gm
  exact Gm
lemma vN (i:ℕ) {N:ℕ} (x:Fin N→lcs G i) (h:ZA (ZF λv=> (YC (x v):fo G i))=⊤):lcs G i≤ZA (ZF λv=> (x v:G))⊔lcs G (i+1):=by
  intro z hz;set M:=ZA (ZF λv=> (x v:G))⊔lcs G (i+1) with hM
  have cT:ZA (ZF λv=> (YC (x v):fo G i))≤
      (M.subgroupOf (lcs G i)).map
        (ZG ((lcs G (i+1)).subgroupOf (lcs G i))):=by
    rw[ZE]
    rintro _ ⟨v,rfl⟩
    exact ⟨x v,ZU.mpr (ZL (ZD ⟨v,rfl⟩)),rfl⟩
  rw[h]at cT;obtain ⟨z',Gm,hzz⟩:= cT (ZQ (YC (⟨z,hz⟩:lcs G i):fo G i));have afc:(YC z':fo G i)=YC ⟨z,hz⟩:=hzz;have h2:z'⁻¹*⟨z,hz⟩∈(lcs G (i+1)).subgroupOf (lcs G i):=W5.mp afc;have jW:((z'⁻¹*⟨z,hz⟩:lcs G i):G)∈lcs G (i+1):=ZU.mp h2;have aeT:(z':G)∈M:=ZU.mp Gm;have h3:z=(z':G)*((z'⁻¹*⟨z,hz⟩:lcs G i):G):=(by simp);rw[h3];exact M.mul_mem aeT (ZO jW)
lemma Nc [Finite G] {p:ℕ} (hp:p.Prime) (i R:ℕ) (c_:p^R*ZB (dH p G i)=ZB (lcs G i)) (N:ℕ) (y:Fin N→ fo G i) (hy:ZA (ZF y)=⊤):R≤N:=by choose x hx using (λv=>Z1 (y v));have JZ:ZA (ZF λv=> (YC (x v):fo G i))=⊤:=(by have e:(λv=> (YC (x v):fo G i))=y:= funext hx;rw[e];exact hy);have h1:=vN i x JZ;have hxN:∀ j,tM (λv=> (x v:G)) j∈lcs G i:=(by intro j;unfold tM;split_ifs;(· exact (x _).2);· exact one_mem _);have w8:ZF (λv=> (x v:G))⊆tM (λv=> (x v:G)) '' ZJ N:=(by rintro _ ⟨v,rfl⟩;exact ⟨v.val,v.isLt,En _ v⟩);have h2:lcs G i≤ZA (tM (λv=> (x v:G)) '' ZJ N)⊔dH p G i:=h1.trans (sup_le_sup (ZW w8) (dK p i));have hN:∀ j,(ZA (tM (λv=> (x v:G)) '' ZJ j)⊔dH p G i).Normal:=(λj=>j7 p i _ (by rintro _ ⟨k, -,rfl⟩; exact hxN k));have h3:=lQ hp.pos (dH p G i) (tM (λv=> (x v:G))) hN (λj=>rG p i _ (hxN j)) N;have h4:ZB (lcs G i)≤p^N*ZB (dH p G i):=(YK h2).trans h3;have h5:0<ZB (dH p G i):=XM;rw[← c_]at h4;have h6:p^R≤p^N:=Rj h4 h5;by_contra hRN;have e3:p^(N+1)≤p^R:=Zq hp.pos (by omega);have e1:p^(N+1)=p^N*p:=X8 p N;have e2:p^N*2≤p^N*p:=Vm _ hp.two_le;have e4:0<p^N:=Y8 hp.pos N;rw[e1]at e3;linarith
end LayerQuot
section Reindex
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
abbrev nF (r :ℕ→ℕ) (c:ℕ):Fin c→ℕ:=λi=>r i.val
lemma Qm {n:ℕ} (r :ℕ→ℕ) {c:ℕ} (hn:n=aD r c) (i:Fin c) (v:Fin (r i.val)):aD r i.val+v.val<n:=by have h1:=h_ r (show i.val+1≤ c from i.isLt);rw[dO]at h1;have h2:=v.isLt;omega
def BK {n:ℕ} (r :ℕ→ℕ) {c:ℕ} (hn:n=aD r c) (k:aR c (nF r c)):Fin n:=⟨aD r k.1.val+k.2.val,Qm r hn k.1 k.2⟩
lemma aE.HW (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (k:aR c (nF r c)):d.lv (BK r hn k)=k.1.val:=(hS.f4 (BK r hn k) k.1.val).mpr ⟨VY _ _,Vk k.2.isLt _⟩
lemma aE.JJ (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (t:Fin d.n):d.lv t<c:=by by_contra h;have h1:=h_ r (not_lt.mp h);have h2:=((hS.f4 t (d.lv t)).mp rfl).1;have h3:=t.isLt;omega
lemma aE.abk (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c):Zv (BK r hn):=by rintro ⟨i,v⟩ ⟨i',v'⟩ h;have e1:d.lv (BK r hn ⟨i,v⟩)=i.val:=hS.HW hn ⟨i,v⟩;have e2:d.lv (BK r hn ⟨i',v'⟩)=i'.val:=hS.HW hn ⟨i',v'⟩;rw[h]at e1;have h1:i=i':=YU (e1.symm.trans e2);subst h1;have h3:aD r i.val+v.val=aD r i.val+v'.val:= congrArg SP h;have h2:v=v':=YU (by omega);subst h2;rfl
lemma aE.aaB (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c):Zt (BK r hn):=by
 intro t;obtain ⟨h1,h2⟩:=(hS.f4 t (d.lv t)).mp rfl
 refine ⟨⟨⟨d.lv t,hS.JJ hn t⟩,⟨t.val - aD r (d.lv t),
   show t.val - aD r (d.lv t)< r (d.lv t) by omega⟩⟩,?_⟩
 apply YU;show aD r (d.lv t)+(t.val - aD r (d.lv t))=t.val;omega
noncomputable def aE.aV (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c):aR c (nF r c)≃Fin d.n:=T9 (BK r hn) ⟨hS.abk hn,hS.aaB hn⟩
lemma aE.kv (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (k:aR c (nF r c)):d.lv (hS.aV hn k)=k.1.val:=hS.HW hn k
lemma aE.p8 (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (k:aR c (nF r c)):(hS.aV hn k).val=aD r k.1.val+k.2.val:=rfl
lemma aE.K_ (hS:aE p u d X r) (t:Fin d.n):X t∈lcs G (d.lv t):= o6 d hS.valid.toq9 X hS.fq.IE t
lemma aE.adQ (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (k:aR c (nF r c)):X (hS.aV hn k)∈lcs G k.1:=by have h:=hS.K_ (hS.aV hn k);rwa[hS.kv hn k]at h
lemma aE.y9 (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (e:aR c (nF r c)→ℕ):jD (λk=>X (hS.aV hn k)) e=gQ X (λt=>e ((hS.aV hn).symm t)):=by
  have h1:gQ X (λt=>e ((hS.aV hn).symm t))=
      (ZV λt:Fin d.n=>
        tM (λt=>X t^e ((hS.aV hn).symm t)) t.val).prod:=by
    unfold gQ
    rw[u6]
    simp only[En]
  have key:∀ (i:Fin c) (v:Fin (r i.val)),
      tM (λt=>X t^e ((hS.aV hn).symm t)) (aD r i.val+v.val)=
        X (hS.aV hn ⟨i,v⟩)^e ⟨i,v⟩:=by
    intro i v
    have h:=En (λt=>X t^e ((hS.aV hn).symm t)) (hS.aV hn ⟨i,v⟩)
    refine h.trans ?_
    show X (hS.aV hn ⟨i,v⟩)^e ((hS.aV hn).symm (hS.aV hn ⟨i,v⟩))=_
    rw[UQ]
  rw[h1,K9 hn,AQ r _ c];unfold jD cZ;simp only[key]
lemma aE.JG (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (i:Fin c) (j:ℕ):
    ZA (X '' jG d i.val (aD r i.val+j))≤
      Bw (λk=>X (hS.aV hn k)) i j:=by
  rw[ZE]
  rintro _ ⟨t,ht,rfl⟩
  rcases (d7 d).mp ht with h | ⟨h1,h2⟩
  · exact ZO
      (bC (show i.val+1≤d.lv t by omega) (hS.K_ t))
  · apply ZL;apply ZD;obtain ⟨⟨i',v'⟩,rfl⟩:=(hS.aV hn).surjective t;have hk:d.lv (hS.aV hn ⟨i',v'⟩)=i'.val:=hS.kv hn _;have hii:i'=i:=YU (by omega);subst hii;have h3:aD r i'.val+v'.val<aD r i'.val+j:=h2;exact ⟨v',by omega,rfl⟩
lemma aE.abp (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (i:Fin c) (j:ℕ):
    Bw (λk=>X (hS.aV hn k)) i j≤
      ZA (X '' jG d i.val (aD r i.val+j)):=by
  refine sup_le ?_ ?_
  · rw[ZE];rintro _ ⟨v,hv,rfl⟩;apply ZD;refine ⟨hS.aV hn ⟨i,v⟩,?_,rfl⟩;refine (d7 d).mpr (XS ⟨(hS.kv hn ⟨i,v⟩).symm,?_⟩);show aD r i.val+v.val<aD r i.val+j;omega
  · refine (hS.K5 (i.val+1) (by omega)).trans (ZW ?_);rintro _ ⟨t,ht,rfl⟩;have jc:i.val+1≤d.lv t:=ht;exact ⟨t,(d7 d).mpr (XC (by omega)),rfl⟩
noncomputable def aE.toNF (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c):
    oR p (λk=>d.a (hS.aV hn k)) (λk=>X (hS.aV hn k)) where
  coord x h:=⟨XR (hS.lB x) (hS.aV hn h),(Yp (hS.lB x)).1 _⟩
  uniq e:=by funext h;apply YU;obtain ⟨hb,hx⟩:=Yp (hS.lB (jD (λk=>X (hS.aV hn k)) λh=> (e h).val));have Ju:∀ t,(e ((hS.aV hn).symm t)).val<p^d.a t:=(by intro t;have h0:=(e ((hS.aV hn).symm t)).isLt;simpa only[R8] using h0);have h2:=hS.u9 _ (λt=> (e ((hS.aV hn).symm t)).val) hb Ju (hx.symm.trans (hS.y9 hn _));show XR (hS.lB (jD (λk=>X (hS.aV hn k)) λh=> (e h).val)) (hS.aV hn h)=(e h).val;rw[h2];show (e ((hS.aV hn).symm (hS.aV hn h))).val=(e h).val;rw[UQ]
  sub:=by intro i j x hx;obtain ⟨e0,Ni,hbd,kT⟩:=hS.abw i.val (aD r i.val+j) x (hS.abp hn i j hx);refine ⟨λh=> ⟨e0 (hS.aV hn h),hbd (hS.aV hn h)⟩,?_,?_⟩;(· rintro ⟨i',v'⟩ hh;show e0 (hS.aV hn ⟨i',v'⟩)=0;by_contra dY;have hm:=(d7 d).mp (Ni _ dY);have hk:d.lv (hS.aV hn ⟨i',v'⟩)=i'.val:=hS.kv hn _;have hv:(hS.aV hn ⟨i',v'⟩).val=aD r i'.val+v'.val:=rfl;rcases hh with (h1 | ⟨h1,h2⟩);(· have n9:i'.val< i.val:=h1;omega);· have n9:i'=i:=h1;subst n9;have jW:j≤v'.val:=h2;omega);· rw[hS.y9 hn,kT];refine congrArg (gQ X) (funext λt=>?_);show e0 (hS.aV hn ((hS.aV hn).symm t))=e0 t;rw[R8]
noncomputable def aE.toaZ [Finite G] (hp:p.Prime) (hS:aE p u d X r)
    {c:ℕ} (hn:d.n=aD r c):
    aZ p (λk=>d.a (hS.aV hn k)) (λk=>X (hS.aV hn k)) where
  mem:=hS.adQ hn
  gen:=by intro i;refine Br i.val (λv=>X (hS.aV hn ⟨i,v⟩)) (λv=>hS.adQ hn ⟨i,v⟩) ?_;refine (hS.yF i.val).trans (sup_le_sup_right (ZW ?_) _);rintro _ ⟨t,ht,rfl⟩;obtain ⟨⟨i',v'⟩,rfl⟩:=(hS.aV hn).surjective t;have hk:d.lv (hS.aV hn ⟨i',v'⟩)=i'.val:=hS.kv hn _;have jc:d.lv (hS.aV hn ⟨i',v'⟩)=i.val:=ht;have hii:i'=i:=YU (by omega);subst hii;exact ⟨v',rfl⟩
  minimum:=λi N y hy=>Nc hp i.val (r i.val) (hS.lN i.val) N y hy
  pos:=λk=>hS.a_pos _
  rel:=by intro i j;show X (hS.aV hn ⟨i,j⟩)^p^d.a (hS.aV hn ⟨i,j⟩)∈_;rw[hS.fq.pow (hS.aV hn ⟨i,j⟩)];refine hS.JG hn i j.val (wO X _ _ λt ht=>?_);have hpr :=hS.valid.Jm _ t ht;have hk:d.lv (hS.aV hn ⟨i,j⟩)=i.val:=hS.kv hn _;have hv:(hS.aV hn ⟨i,j⟩).val=aD r i.val+j.val:=rfl;unfold aO.prec at hpr;refine (d7 d).mpr ?_;omega
  nf:=hS.toNF hn
end Reindex
section NatLemmas
lemma Z_ (r :ℕ→ℕ):∀ c,(∀ w<c,1≤ r w)→ c≤aD r c
  | 0,_=>Z4 _
  | c+1,h=>by have h1:=Z_ r c (λw hw=>h w (by omega));have h2:=h c (by omega);rw[dO];omega
lemma lM {r r':ℕ→ℕ} {c:ℕ} (h:∀ w<c,r w=r' w):
    ∀ w≤ c,aD r w=aD r' w
  | 0,_=>rfl
  | w+1,hw=>by rw[dO,dO,lM h w (by omega),h w (by omega)]
lemma nZ (r :ℕ→ℕ):∀ c,∑ i:Fin c,r i.val=aD r c
  | 0=>by rw[Od];rfl
  | c+1=>by rw[Py];simp only[Ou,Fin.val_last];rw[nZ r c,dO]
lemma zo (r :ℕ→ℕ) (k:ℕ):∀ c,k≤ c→
    ∑ i:Fin c,(if k≤ i.val then r i.val else 0)=aD r c - aD r k
  | 0,hk=>by rw[Od];have C9:k=0:=(by omega);subst C9;rfl
  | c + 1,hk=>by
    rcases XZ k (c+1) with (f8 | FQ);· rw[Py];simp only[Ou,Fin.val_last];rw[zo r k c (by omega),if_pos (show k≤ c by omega),dO];have:=h_ r (show k≤ c by omega);omega
    · have kW:k= c+1:=(by omega);subst kW
      have hz:∀ i:Fin (c+1),(if c+1≤ i.val then r i.val else 0)=0:=
        λi=>if_neg (by have:=i.isLt; omega)
      rw[Finset.sum_eq_zero (λi _=>hz i),Nat.sub_self]
lemma j3 (f:ℕ→ℕ) (R:ℕ) (hf:∀ i j,i≤j→j<R→ f i≤f j) (k j:ℕ) (hj:j<R):f j<k↔j< ((ZR R).filter (λi=>f i<k)).card:=by constructor;(· intro h;have gG:ZR (j+1)⊆(ZR R).filter (λi=>f i<k):=(by intro i hi;rw[Zz]at hi;rw[ZI,Zz];exact ⟨by omega,Vq (hf i j (by omega) hj) h⟩);have h1:=Ws gG;rw[Xo]at h1;omega);· intro h;by_contra hk;have kW:k≤f j:=not_lt.mp hk;have gG:(ZR R).filter (λi=>f i<k)⊆ZR j:=(by intro i hi;rw[ZI,Zz]at hi;rw[Zz];by_contra hij;have h2:=hf j i (by omega) hi.1;omega);have h1:=Ws gG;rw[Xo]at h1;omega
lemma qP (f:ℕ→ℕ) (R k:ℕ):
    ((ZR R).filter (λi=>f i<k)).card=
      ∑ b∈ZR k,((ZR R).filter (λi=>f i=b)).card:=by
  have o5:∀ i∈(ZR R).filter (λi=>f i<k),f i∈ZR k:=by intro i hi;rw[ZI]at hi;exact Zz.mpr hi.2
  rw[W9 o5]
  refine Z5 rfl λb hb=>?_
  rw[Finset.filter_filter]
  congr 1
  apply Pd
  intro i _
  rw[Zz]at hb
  constructor
  · rintro ⟨-,h⟩;exact h
  · intro h;exact ⟨by omega,h⟩
lemma w_ (f g:ℕ→ℕ) (R:ℕ) (hf:∀ i j,i≤j→j<R→ f i≤f j) (hg:∀ i j,i≤j→j<R→ g i≤g j) (oa:∀ k,((ZR R).filter (λi=>f i=k)).card=((ZR R).filter (λi=>g i=k)).card) (j:ℕ) (hj:j<R):f j=g j:=by have hA:∀ k,((ZR R).filter (λi=>f i<k)).card=((ZR R).filter (λi=>g i<k)).card:=(by intro k;rw[qP,qP];exact Z5 rfl λb _=>oa b);have h1:=(j3 f R hf (f j+1) j hj).mp (Xf _);rw[hA]at h1;have n9:=(j3 g R hg (f j+1) j hj).mpr h1;have h2:=(j3 g R hg (g j+1) j hj).mp (Xf _);rw[← hA]at h2;have jW:=(j3 f R hf (g j+1) j hj).mpr h2;omega
end NatLemmas
section DataBridge
instance O7 (d:aO) (t k:Fin d.n):Decidable (d.sW t k):=by unfold aO.sW;infer_instance
def aO.normalize (d:aO):aO where
  n:=d.n
  s:=d.s
  lv:=d.lv
  df:=λt=>if 1≤d.lv t then d.df t else (t,t)
  a:=d.a
  b:=d.b
  c:=λt k v=>if d.sW t k then d.c t k v else 0
lemma aO.H_ {d:aO} (hd:d.Valid) (t k v:Fin d.n) (h:(if d.sW t k then d.c t k v else 0)≠0):d.lv t<d.lv v:=by split_ifs at h with hr;(· exact hd.A8 t k v h);· exact absurd rfl h
lemma aO.Je {d:aO} (hd:d.Valid):d.normalize.Valid where
  mono:=hd.mono
  zO:=hd.zO
  core:=hd.core
  zC:=λt ht=>by have e:d.normalize.df t=d.df t:=if_pos ht;rw[e];exact hd.zC t ht
  k_:=λt ht=>by have e:d.normalize.df t=d.df t:=if_pos ht;rw[e];exact hd.k_ t ht
  pU:=λt ht=>by have jc:d.lv t=1:=ht;have e:d.normalize.df t=d.df t:=if_pos (show 1≤d.lv t by omega);rw[e];exact hd.pU t ht
  Jm:=hd.Jm
  A8:=λt k v h=>aO.H_ hd t k v h
lemma aO.u8 {G:Type u} [Group G] {p:ℕ} {d:aO}
    {X:Fin d.n→G} (h:iO p d X):iO p d.normalize X where
  card:=h.card
  gen:=h.gen
  IE:=λt ht=>by have e:d.normalize.df t=d.df t:=if_pos ht;rw[e];exact h.IE t ht
  pow:=h.pow
  EZ:=λt k ht hk Qg=>by have hrec:d.sW t k:=XC ⟨ht,hk,Qg⟩;have e2:d.normalize.c t k=d.c t k:= funext (λv=>if_pos hrec);rw[e2];exact h.EZ t k ht hk Qg
  J_:=λt k ht hk=>by have jc:d.lv t=1:=ht;have e:d.normalize.df t=d.df t:=if_pos (show 1≤d.lv t by omega);rw[e]at hk;have hrec:d.sW t k:=XS (XC ⟨ht,hk⟩);have e2:d.normalize.c t k=d.c t k:= funext (λv=>if_pos hrec);rw[e2];exact h.J_ t k ht hk
  JM:=λt k ht hk=>by have hrec:d.sW t k:=XS (XS ⟨ht,hk⟩);have e2:d.normalize.c t k=d.c t k:= funext (λv=>if_pos hrec);rw[e2];exact h.JM t k ht hk
lemma aO.normalize_eq {d1 d2:aO} (hn:d1.n=d2.n) (hs:d1.s=d2.s) (ko:∀ i (h1:i<d1.n) (h2:i<d2.n),d1.lv ⟨i,h1⟩=d2.lv ⟨i,h2⟩) (lZ:∀ i (h1:i<d1.n) (h2:i<d2.n),1≤d1.lv ⟨i,h1⟩→(d1.df ⟨i,h1⟩).1.val=(d2.df ⟨i,h2⟩).1.val∧(d1.df ⟨i,h1⟩).2.val=(d2.df ⟨i,h2⟩).2.val) (ha:∀ i (h1:i<d1.n) (h2:i<d2.n),d1.a ⟨i,h1⟩=d2.a ⟨i,h2⟩) (hb:∀ i j (h1:i<d1.n) (n9:j<d1.n) (h2:i<d2.n) (jW:j<d2.n),d1.b ⟨i,h1⟩ ⟨j,n9⟩=d2.b ⟨i,h2⟩ ⟨j,jW⟩) (hc:∀ i j k (h1:i<d1.n) (n9:j<d1.n) (acd:k<d1.n) (h2:i<d2.n) (jW:j<d2.n) (acf:k<d2.n),(if d1.sW ⟨i,h1⟩ ⟨j,n9⟩ then d1.c ⟨i,h1⟩ ⟨j,n9⟩ ⟨k,acd⟩ else 0)=(if d2.sW ⟨i,h2⟩ ⟨j,jW⟩ then d2.c ⟨i,h2⟩ ⟨j,jW⟩ ⟨k,acf⟩ else 0)):d1.normalize=d2.normalize:=by
  obtain ⟨n1,s1,lv1,df1,a1,b1,c1⟩:=d1;obtain ⟨n2,s2,lv2,df2,a2,b2,c2⟩:=d2;have hn':n1=n2:=hn;subst hn';have hs':s1=s2:=hs;subst hs';have elv:lv1=lv2:= funext (λt=>ko t.val t.isLt t.isLt);subst elv;have ea:a1=a2:= funext (λt=>ha t.val t.isLt t.isLt);subst ea;have eb:b1=b2:= funext (λt=>funext λk=>hb t.val k.val t.isLt k.isLt t.isLt k.isLt);subst eb;have edf:(λt=>if 1≤lv1 t then df1 t else (t,t))=(λt=>if 1≤lv1 t then df2 t else (t,t)):=by funext t;by_cases h:1≤lv1 t;(· rw[if_pos h,if_pos h];have h':=lZ t.val t.isLt t.isLt h;exact Vv (YU h'.1) (YU h'.2));· rw[if_neg h,if_neg h]
  have ec:(λt k v=>if aO.sW ⟨n1,s1,lv1,df1,a1,b1,c1⟩ t k then c1 t k v
      else 0)=(λt k v=>if aO.sW ⟨n1,s1,lv1,df2,a1,b1,c2⟩ t k then c2 t k v
      else 0):=by
    funext t k v
    exact hc t.val k.val v.val t.isLt k.isLt v.isLt t.isLt k.isLt v.isLt
  show aO.mk n1 s1 lv1 (λt=>if 1≤lv1 t then df1 t else (t,t)) a1 b1 (λt k v=>if aO.sW ⟨n1,s1,lv1,df1,a1,b1,c1⟩ t k then c1 t k v else 0)=aO.mk n1 s1 lv1 (λt=>if 1≤lv1 t then df2 t else (t,t)) a1 b1 (λt k v=>if aO.sW ⟨n1,s1,lv1,df2,a1,b1,c2⟩ t k then c2 t k v else 0);rw[edf,ec]
lemma QJ {G H:Type u} [Group G] [Group H] [Finite G] [Finite H] {p:ℕ} (hp:p.Prime) (D1 D2:aO) (e:D1=D2) (hv:D1.Valid) (Y1:Fin D1.n→G) (Y2:Fin D2.n→H) (k1:iO p D1 Y1) (k2:iO p D2 Y2):Nonempty (G≃*H):=by subst e;exact ME hp D1 hv Y1 Y2 k1 k2
def cP (d:aO) (r :ℕ→ℕ) (j:ℕ):ℕ:=
  if h:aD r 1+j<d.n then (d.df ⟨aD r 1+j,h⟩).2.val else 0
def vE (d:aO) (r :ℕ→ℕ) (j:ℕ):ℕ:=
  if h:aD r 1+j<d.n then (d.df ⟨aD r 1+j,h⟩).1.val else 0
def s9 (d:aO) (r :ℕ→ℕ) (j:ℕ):ℕ×ℕ:=
  if h:aD r 2+j<d.n then ((d.df ⟨aD r 2+j,h⟩).1.val,(d.df ⟨aD r 2+j,h⟩).2.val)
  else (0,0)
def lV (d:aO) (j:ℕ):ℕ:=if h:j<d.n then d.a ⟨j,h⟩ else 0
def uq (d:aO) (i j:ℕ):ℕ:=
  if h:i<d.n∧j<d.n then d.b ⟨i,h.1⟩ ⟨j,h.2⟩ else 0
def jr (d:aO) (i j k:ℕ):ℕ:=
  if h:i<d.n∧j<d.n∧k<d.n then
    (if d.sW ⟨i,h.1⟩ ⟨j,h.2.1⟩ then d.c ⟨i,h.1⟩ ⟨j,h.2.1⟩ ⟨k,h.2.2⟩ else 0)
  else 0
def oT (d:aO) (r :ℕ→ℕ) (k:ℕ):ℕ:=((ZR (r 1)).filter (λj=>cP d r j=k+1)).card
lemma k9 (d:aO) (r :ℕ→ℕ) (t:Fin d.n) (j:ℕ) (hj:aD r 1+j=t.val):cP d r j=(d.df t).2.val:=by have h:aD r 1+j<d.n:=(by have:=t.isLt; omega);unfold cP;rw[dif_pos h];have e:(⟨aD r 1+j,h⟩:Fin d.n)=t:=YU hj;rw[e]
lemma tw (d:aO) (r :ℕ→ℕ) (t:Fin d.n) (j:ℕ) (hj:aD r 1+j=t.val):vE d r j=(d.df t).1.val:=by have h:aD r 1+j<d.n:=(by have:=t.isLt; omega);unfold vE;rw[dif_pos h];have e:(⟨aD r 1+j,h⟩:Fin d.n)=t:=YU hj;rw[e]
lemma aab (d:aO) (r :ℕ→ℕ) (t:Fin d.n) (j:ℕ) (hj:aD r 2+j=t.val):s9 d r j=((d.df t).1.val,(d.df t).2.val):=by have h:aD r 2+j<d.n:=(by have:=t.isLt; omega);unfold s9;rw[dif_pos h];have e:(⟨aD r 2+j,h⟩:Fin d.n)=t:=YU hj;rw[e]
lemma zH {d:aO} {m:ℕ} (hsum:∑ t,d.a t=m) (t:Fin d.n):d.a t≤ m:=by rw[← hsum];exact Finset.single_le_sum (f:=d.a) (λt _=>Z4 _) (Zd t)
lemma adh {d:aO} {m:ℕ} (hsum:∑ t,d.a t=m) (j:ℕ):lV d j≤ m:=by unfold lV;split_ifs with h;(· exact zH hsum _);· exact Z4 _
lemma adr {d:aO} {p m:ℕ} (hp:0<p) (hb:d.Bounded p) (hsum:∑ t,d.a t=m) (i j:ℕ):uq d i j<p^m:=by unfold uq;split_ifs with h;(· exact lt_of_lt_of_le (hb.1 _ _) (Zq hp (zH hsum _)));· exact Y8 hp m
lemma ac3 {d:aO} {p m:ℕ} (hp:0<p) (hb:d.Bounded p) (hsum:∑ t,d.a t=m) (i j k:ℕ):jr d i j k<p^m:=by unfold jr;split_ifs;(· exact lt_of_lt_of_le (hb.2 _ _ _) (Zq hp (zH hsum _)));(· exact Y8 hp m);· exact Y8 hp m
lemma aan (d:aO) (r :ℕ→ℕ) {m:ℕ} (b8:d.n≤ m) (hm:0< m) (j:ℕ):(s9 d r j).1< m∧(s9 d r j).2< m:=by unfold s9;split_ifs with h;(· exact ⟨lt_of_lt_of_le (d.df ⟨aD r 2+j,h⟩).1.isLt b8,lt_of_lt_of_le (d.df ⟨aD r 2+j,h⟩).2.isLt b8⟩);· exact ⟨hm,hm⟩
abbrev b7 (p m:ℕ):Type:=Σ D:a8 m,(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))×(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))
def rdC {p m:ℕ} (D:b7 p m):ℕ:=D.1.1.val
def rdS {p m:ℕ} (D:b7 p m):ℕ:=D.1.2.1.val
def rdR {p m:ℕ} (D:b7 p m) (i:ℕ):ℕ:=
  if h:i<D.1.1.val then (D.1.2.2.1.1 ⟨i,h⟩).val else 0
def abh {p m:ℕ} (D:b7 p m) (k:ℕ):ℕ:=
  if h:k<D.1.2.1.val - 1 then (D.1.2.2.2.1.1 ⟨k,h⟩).val else 0
def rdF {p m:ℕ} (D:b7 p m) (j:ℕ):ℕ:=
  if h:j<D.1.2.2.1.r2 then (D.1.2.2.2.2.1.1 ⟨j,h⟩).val else 0
def rdP {p m:ℕ} (D:b7 p m) (j:ℕ):ℕ×ℕ:=
  if h:j<D.1.2.2.1.r3 then
    ((D.1.2.2.2.2.1.2 ⟨j,h⟩).1.val,(D.1.2.2.2.2.1.2 ⟨j,h⟩).2.val)
  else (0,0)
def rdA {p m:ℕ} (D:b7 p m) (j:ℕ):ℕ:=
  if h:j<D.1.2.2.1.tot then (D.1.2.2.2.2.2.1 ⟨j,h⟩).val else 0
def rdB {p m:ℕ} (D:b7 p m) (i j:ℕ):ℕ:=
  if h:i<D.1.2.2.1.tot∧j<D.1.2.2.1.tot then (D.2.1 ⟨i,h.1⟩ ⟨j,h.2⟩).val else 0
def aaS {p m:ℕ} (D:b7 p m) (i j k:ℕ):ℕ:=
  if h:i<D.1.2.2.1.tot∧j<D.1.2.2.1.tot∧k<D.1.2.2.1.tot then
    (D.2.2 ⟨i,h.1⟩ ⟨j,h.2.1⟩ ⟨k,h.2.2⟩).val
  else 0
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
lemma aE.aaz (hS:aE p u d X r):∃ c,aD r c=d.n:=by obtain ⟨c,hc⟩:=hS.adV;exact ⟨c,hc.symm⟩
noncomputable def aE.nL (hS:aE p u d X r):ℕ:=Nat.find hS.aaz
lemma aE.iw (hS:aE p u d X r):aD r hS.nL=d.n:=Nat.find_spec hS.aaz
lemma aE.adU (hS:aE p u d X r) {w:ℕ} (hw:w<hS.nL):aD r w≠d.n:=Nat.find_min hS.aaz hw
lemma aE.Qe [Finite G] (hp:p.Prime) (hS:aE p u d X r):∀ w<hS.nL,0< r w:=by
 intro w hw;by_contra h0;have kF:r w=0:=(by omega);have f8:aD r w<d.n:=(by have h1:=h_ r hw.le;have h2:=hS.adU hw;rw[hS.iw]at h1;omega);have h4:(⟨aD r w,f8⟩:Fin d.n).val=aD r w:=rfl;have hw0:w<d.lv ⟨aD r w,f8⟩:=(by obtain ⟨h1,h2⟩:=(hS.f4 ⟨aD r w,f8⟩ (d.lv ⟨aD r w,f8⟩)).mp rfl;by_contra cT;have afd:d.lv ⟨aD r w,f8⟩≤w:=not_lt.mp cT;rcases lt_or_eq_of_le afd with (hl | he);(· have h3:=h_ r (show d.lv ⟨aD r w,f8⟩+1≤w by omega);rw[dO]at h3;omega);· rw[he,kF]at h2;omega);have gG:lcs G w≤lcs G (w+1):=by refine (hS.yF w).trans (sup_le ?_ YJ);rw[ZE];rintro _ ⟨t,ht,rfl⟩;exfalso;have:=(hS.f4 t w).mp ht;omega
 have aem:∀ k,lcs G (w+k)=lcs G w:=by
  intro k;induction k with
  | zero=>rfl
  | succ k ih=>
    rw[show w+(k+1)=(w+k)+1 from rfl,lcs_succ,ih, ← lcs_succ]
    exact le_antisymm (bC (Xb w)) gG
 have:Fact p.Prime:=⟨hp⟩;have n6:IsPGroup p G:=Z9 hS.fq.card;have:XP G:=n6.isNilpotent;obtain ⟨N,hN⟩:∃ N,lcs G N=⊥:=Yl.mp inferInstance;have tA:lcs G w=⊥:=(by rw[← aem N];exact le_bot_iff.mp ((bC (Nat.le_add_left N w)).trans (VG hN)));have hX:X ⟨aD r w,f8⟩=1:=(by have h:=bC hw0.le (hS.K_ ⟨aD r w,f8⟩);rw[tA]at h;exact WX.mp h);apply hS.Gd ⟨aD r w,f8⟩;rw[hX];exact one_mem _
lemma aE.adk (hS:aE p u d X r) (w:ℕ) (hw:w<hS.nL):r w≤d.n:=by have h1:=h_ r (show w+1≤hS.nL from hw);rw[dO,hS.iw]at h1;omega
lemma aE.ac4 [Finite G] (hp:p.Prime) (hS:aE p u d X r):hS.nL≤d.n:=by have h:=Z_ r hS.nL (λw hw=>hS.Qe hp w hw);rw[hS.iw]at h;exact h
lemma aE.u7 (hS:aE p u d X r) (bU:2≤d.s):1<hS.nL:=by obtain ⟨t,ht, -⟩:=hS.Iz 1 YJ (by omega);have:=hS.JJ hS.iw.symm t;omega
lemma aE.Gq (hS:aE p u d X r) (bU:2≤d.s):aD r 2≤d.n:=by have h:=h_ r (show 2≤hS.nL from hS.u7 bU);rw[hS.iw]at h;exact h
lemma aE.qJ (hS:aE p u d X r) (bU:2≤d.s) (j:ℕ) (hj:j< r 1):∃ h:aD r 1+j<d.n,d.lv ⟨aD r 1+j,h⟩=1:=by have h2:=hS.Gq bU;have e:aD r 2=aD r 1+r 1:=dO r 1;exact ⟨by omega,(hS.f4 _ 1).mpr ⟨VY _ _,Vk hj _⟩⟩
lemma aE.jL (hS:aE p u d X r) (bU:2≤d.s) (j:ℕ) (hj:j< r 1):1≤ cP d r j∧cP d r j<d.s:=by obtain ⟨h,hl⟩:=hS.qJ bU j hj;rw[k9 d r ⟨aD r 1+j,h⟩ j rfl];have h1:(d.df ⟨aD r 1+j,h⟩).1.val< (d.df ⟨aD r 1+j,h⟩).2.val:=hS.valid.pU _ hl;exact ⟨by omega,hS.valid.k_ _ (by omega)⟩
lemma aE.EW (hS:aE p u d X r) (bU:2≤d.s) (j:ℕ) (hj:j< r 1):vE d r j<d.s - 1:=by obtain ⟨h,hl⟩:=hS.qJ bU j hj;rw[tw d r ⟨aD r 1+j,h⟩ j rfl];have h1:(d.df ⟨aD r 1+j,h⟩).1.val< (d.df ⟨aD r 1+j,h⟩).2.val:=hS.valid.pU _ hl;have h2:=hS.valid.k_ ⟨aD r 1+j,h⟩ (by omega);omega
lemma aE.zj (hS:aE p u d X r) (bU:2≤d.s) (i j:ℕ) (hij:i≤j) (hj:j< r 1):cP d r i≤ cP d r j:=by obtain ⟨h1,Kb⟩:=hS.qJ bU i (by omega);obtain ⟨h2,hl2⟩:=hS.qJ bU j hj;rw[k9 d r ⟨aD r 1+i,h1⟩ i rfl,k9 d r ⟨aD r 1+j,h2⟩ j rfl];exact hS.Ku _ _ Kb hl2 (show aD r 1+i≤aD r 1+j by omega)
lemma aE.abn (hS:aE p u d X r) (k:ℕ) (hk:k<d.s - 1):0<oT d r k:=by obtain ⟨t,ht,F6⟩:=hS.Iz (k+1) (by omega) (by omega);obtain ⟨a1,a2⟩:=(hS.f4 t 1).mp ht;apply Sb.mpr;refine ⟨t.val - aD r 1,ZI.mpr ⟨Zz.mpr (by omega),?_⟩⟩;rw[k9 d r t (t.val - aD r 1) (by omega)];exact F6
lemma acw (d:aO) (r :ℕ→ℕ) (k:ℕ):oT d r k≤ r 1:=(R9 _ _).trans (Xo _).le
lemma aE.abP (hS:aE p u d X r) (bU:2≤d.s):∑ k∈ZR (d.s - 1),oT d r k=r 1:=by have o5:∀ j∈ZR (r 1),cP d r j - 1∈ZR (d.s - 1):=(by intro j hj;rw[Zz]at hj⊢;have:=hS.jL bU j hj;omega);have h:=W9 o5;rw[Xo]at h;rw[h];refine Z5 rfl (λk _=>?_);unfold oT;congr 1;apply Pd;intro j hj;have:=hS.jL bU j (Zz.mp hj);constructor;(· intro e;omega);· intro e;omega
noncomputable def aE.gd [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (b8:d.n≤ m):f5 m hS.nL:=
  ⟨fun i=> ⟨r i.val,by have:=hS.adk i.val i.isLt; omega⟩,
    fun i=>hS.Qe hp i.val i.isLt,by
      show ∑ i:Fin hS.nL,r i.val≤ m
      rw[nZ,hS.iw]
      exact b8⟩
lemma aE.nJ [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ} (b8:d.n≤ m):(hS.gd hp b8).tot=d.n:=by
 unfold f5.tot
 show ∑ i:Fin hS.nL,r i.val=d.n
 rw[nZ,hS.iw]
lemma aE.oY [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ} (b8:d.n≤ m) (bU:2≤d.s):(hS.gd hp b8).r2=r 1:=by
 unfold f5.r2
 show ∑ i∈Za.filter (λi:Fin hS.nL=>i.val=1),r i.val=r 1
 have cQ:(⟨1,hS.u7 bU⟩:Fin hS.nL)∈Za.filter (λi:Fin hS.nL=>i.val=1):=ZI.mpr ⟨Zd _,rfl⟩;exact Finset.sum_eq_single_of_mem _ cQ (λb hb dY=>absurd (YU (ZI.mp hb).2) dY)
lemma aE.aaX [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ} (b8:d.n≤ m) (bU:2≤d.s):(hS.gd hp b8).r3=d.n - aD r 2:=by
 unfold f5.r3
 show ∑ i∈Za.filter (λi:Fin hS.nL=>2≤ i.val),r i.val=d.n - aD r 2
 rw[Xn,zo r 2 hS.nL (hS.u7 bU),hS.iw]
noncomputable def aE.ada [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (b8:d.n≤ m) (bU:2≤d.s):oE (d.s - 1) (hS.gd hp b8).r2:=
  ⟨fun k=> ⟨oT d r k.val,by
      rw[hS.oY hp b8 bU]
      exact VK (acw d r k.val)⟩,
    fun k=>hS.abn k.val k.isLt,by
      show ∑ k:Fin (d.s - 1),oT d r k.val=_
      rw[hS.oY hp b8 bU,XJ (λk=>oT d r k) (d.s - 1)]
      exact hS.abP bU⟩
noncomputable def aE.afB [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ} (b8:d.n≤ m) (bU:2≤d.s):Fin (hS.gd hp b8).r2→Fin (d.s - 1):=λj=> ⟨vE d r j.val,hS.EW bU j.val (lt_of_lt_of_eq j.isLt (hS.oY hp b8 bU))⟩
noncomputable def aE.aeN [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (b8:d.n≤ m) (bU:2≤d.s):Fin (hS.gd hp b8).r3→Fin m×Fin m:=
  fun j=> (⟨(s9 d r j.val).1,(aan d r b8 (by have:=hS.valid.zO; omega) j.val).1⟩,
    ⟨(s9 d r j.val).2,(aan d r b8 (by have:=hS.valid.zO; omega) j.val).2⟩)
noncomputable def aE.aeA [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ} (b8:d.n≤ m) (hsum:∑ t,d.a t=m):oE (hS.gd hp b8).tot m:=⟨λj=> ⟨lV d j.val,VK (adh hsum j.val)⟩,λj=>by
      have hj:j.val<d.n:=lt_of_lt_of_eq j.isLt (hS.nJ hp b8);show 0<lV d j.val;unfold lV;rw[dif_pos hj]
      exact hS.a_pos _,by
      show ∑ j:Fin (hS.gd hp b8).tot,lV d j.val=m
      rw[XJ (λj=>lV d j),hS.nJ hp b8, ← XJ (λj=>lV d j)];have e:∀ t:Fin d.n,lV d t.val=d.a t:=λt=>(by unfold lV;exact dif_pos t.isLt);simp only[e]
      exact hsum⟩
noncomputable def aE.lJ [Finite G] (hp:p.Prime) (hS:aE p u d X r) (m:ℕ) (b8:d.n≤ m)
    (bU:2≤d.s) (hsum:∑ t,d.a t=m):b7 p m:=
  ⟨⟨⟨hS.nL,by have:=hS.ac4 hp; omega⟩,⟨d.s,by have:=hS.valid.zO; omega⟩,
      hS.gd hp b8,hS.ada hp b8 bU,(hS.afB hp b8 bU,hS.aeN hp b8 bU),
      hS.aeA hp b8 hsum⟩,
    (λi j=> ⟨uq d i.val j.val,adr hp.pos hS.bounded hsum _ _⟩,λi j k=> ⟨jr d i.val j.val k.val,ac3 hp.pos hS.bounded hsum _ _ _⟩)⟩
section Readback
variable [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ} (b8:d.n≤ m) (bU:2≤d.s) (hsum:∑ t,d.a t=m)
lemma aE.Ll:rdC (hS.lJ hp m b8 bU hsum)=hS.nL:=rfl
lemma aE.KQ:rdS (hS.lJ hp m b8 bU hsum)=d.s:=rfl
lemma aE.Ez (i:ℕ):rdR (hS.lJ hp m b8 bU hsum) i=dite (i<hS.nL) (λ_=>r i) (λ_=> 0):=rfl
lemma aE.Eh (k:ℕ):abh (hS.lJ hp m b8 bU hsum) k=dite (k<d.s - 1) (λ_=>oT d r k) (λ_=> 0):=rfl
lemma aE.Ln (j:ℕ):rdF (hS.lJ hp m b8 bU hsum) j=dite (j< (hS.gd hp b8).r2) (λ_=>vE d r j) (λ_=> 0):=rfl
lemma aE.aac (j:ℕ):rdP (hS.lJ hp m b8 bU hsum) j=s9 d r j:=by have e:rdP (hS.lJ hp m b8 bU hsum) j=dite (j< (hS.gd hp b8).r3) (λ_=> ((s9 d r j).1,(s9 d r j).2)) (λ_=> (0,0)):=rfl;rw[e,hS.aaX hp b8 bU];have h2:=hS.Gq bU;split_ifs with h;(· rfl);· have h':¬ (aD r 2+j<d.n):=(by omega);unfold s9;rw[dif_neg h']
lemma aE.Et (j:ℕ):rdA (hS.lJ hp m b8 bU hsum) j=lV d j:=by have e:rdA (hS.lJ hp m b8 bU hsum) j=dite (j< (hS.gd hp b8).tot) (λ_=>lV d j) (λ_=> 0):=rfl;rw[e,hS.nJ hp b8];split_ifs with h;(· rfl);· unfold lV;rw[dif_neg h]
lemma aE.E3 (i j:ℕ):rdB (hS.lJ hp m b8 bU hsum) i j=uq d i j:=by have e:rdB (hS.lJ hp m b8 bU hsum) i j=dite (i< (hS.gd hp b8).tot∧j< (hS.gd hp b8).tot) (λ_=>uq d i j) (λ_=> 0):=rfl;rw[e,hS.nJ hp b8];split_ifs with h;(· rfl);· unfold uq;rw[dif_neg h]
lemma aE.GC (i j k:ℕ):aaS (hS.lJ hp m b8 bU hsum) i j k=jr d i j k:=by have e:aaS (hS.lJ hp m b8 bU hsum) i j k=dite (i< (hS.gd hp b8).tot∧j< (hS.gd hp b8).tot∧k< (hS.gd hp b8).tot) (λ_=>jr d i j k) (λ_=> 0):=rfl;rw[e,hS.nJ hp b8];split_ifs with h;(· rfl);· unfold jr;rw[dif_neg h]
end Readback
lemma aE.Ds {G₁ G₂:Type u} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂] {p m:ℕ} (hp:p.Prime) {u₁:ℕ→G₁} {d₁:aO} {X₁:Fin d₁.n→G₁} {r₁:ℕ→ℕ} {u₂:ℕ→G₂} {d₂:aO} {X₂:Fin d₂.n→G₂} {r₂:ℕ→ℕ} (jR:aE p u₁ d₁ X₁ r₁) (l9:aE p u₂ d₂ X₂ r₂) (ov:d₁.n≤ m) (o9:2≤d₁.s) (mO:∑ t,d₁.a t=m) (oC:d₂.n≤ m) (pL:2≤d₂.s) (mJ:∑ t,d₂.a t=m) (heq:jR.lJ hp m ov o9 mO=l9.lJ hp m oC pL mJ):d₁.normalize=d₂.normalize:=by
 have hc:jR.nL=l9.nL:=(by have h:= congrArg rdC heq;rwa[jR.Ll hp ov o9 mO,l9.Ll hp oC pL mJ]at h);have hs:d₁.s=d₂.s:=(by have h:= congrArg rdS heq;rwa[jR.KQ hp ov o9 mO,l9.KQ hp oC pL mJ]at h);have hr :∀ i<jR.nL,r₁ i=r₂ i:=by intro i hi;have hi2:i<l9.nL:=(by rw[← hc]; exact hi);have h:= congrFun (congrArg rdR heq) i;rw[jR.Ez hp ov o9 mO,l9.Ez hp oC pL mJ,dif_pos hi,dif_pos hi2]at h;exact h
 have y8:∀ w≤jR.nL,aD r₁ w=aD r₂ w:=lM hr
 have hn:d₁.n=d₂.n:=(by rw[← jR.iw, ← l9.iw, ← hc];exact y8 _ YJ);have h1c:1<jR.nL:=jR.u7 o9;have gW:r₁ 1=r₂ 1:=hr 1 h1c;have hf1:aD r₁ 1=aD r₂ 1:=y8 1 h1c.le;have hf2:aD r₁ 2=aD r₂ 2:=y8 2 h1c;have ko:∀ i (h1:i<d₁.n) (h2:i<d₂.n),d₁.lv ⟨i,h1⟩=d₂.lv ⟨i,h2⟩:=(by intro i h1 h2;have hw:=jR.JJ jR.iw.symm ⟨i,h1⟩;obtain ⟨e1,e2⟩:=(jR.f4 ⟨i,h1⟩ (d₁.lv ⟨i,h1⟩)).mp rfl;rw[y8 _ hw.le,hr _ hw]at e2;rw[y8 _ hw.le]at e1;exact ((l9.f4 ⟨i,h2⟩ (d₁.lv ⟨i,h1⟩)).mpr ⟨e1,e2⟩).symm);have hA:lV d₁=lV d₂:=(by funext j;have h:= congrFun (congrArg rdA heq) j;rwa[jR.Et hp ov o9 mO,l9.Et hp oC pL mJ]at h);have hB:uq d₁=uq d₂:=(by funext i j;have h:= congrFun (congrFun (congrArg rdB heq) i) j;rwa[jR.E3 hp ov o9 mO,l9.E3 hp oC pL mJ]at h);have hCm:jr d₁=jr d₂:=(by funext i j k;have h:= congrFun (congrFun (congrFun (congrArg aaS heq) i) j) k;rwa[jR.GC hp ov o9 mO,l9.GC hp oC pL mJ]at h);have hP:s9 d₁ r₁=s9 d₂ r₂:=(by funext j;have h:= congrFun (congrArg rdP heq) j;rwa[jR.aac hp ov o9 mO,l9.aac hp oC pL mJ]at h);have hPa:∀ j< r₁ 1,vE d₁ r₁ j=vE d₂ r₂ j:=(by intro j hj;have uW:j< (jR.gd hp ov).r2:=(by rw[jR.oY hp ov o9]; exact hj);have AS:j< (l9.gd hp oC).r2:=(by rw[l9.oY hp oC pL, ← gW]; exact hj);have h:= congrFun (congrArg rdF heq) j;rw[jR.Ln hp ov o9 mO,l9.Ln hp oC pL mJ,dif_pos uW,dif_pos AS]at h;exact h);have oa:∀ k,((ZR (r₁ 1)).filter (λj=>cP d₁ r₁ j=k)).card=((ZR (r₁ 1)).filter (λj=>cP d₂ r₂ j=k)).card:=(by intro k;by_cases hk:1≤k∧k<d₁.s;(· have CX:k - 1<d₁.s - 1:=(by omega);have hk2:k - 1<d₂.s - 1:=(by omega);have h:= congrFun (congrArg abh heq) (k - 1);rw[jR.Eh hp ov o9 mO,l9.Eh hp oC pL mJ,dif_pos CX,dif_pos hk2]at h;unfold oT at h;rw[← gW,show k - 1+1=k by omega]at h;exact h);· have e1:(ZR (r₁ 1)).filter (λj=>cP d₁ r₁ j=k)= ∅ :=WZ.mpr λj hj=>(by have:=jR.jL o9 j (Zz.mp hj);omega);have e2:(ZR (r₁ 1)).filter (λj=>cP d₂ r₂ j=k)= ∅ :=WZ.mpr λj hj=>(by have m8:j< r₂ 1:=(by rw[← gW]; exact Zz.mp hj);have:=l9.jL pL j m8;omega);rw[e1,e2]);have adi:∀ i j,i≤j→j< r₁ 1→ cP d₂ r₂ i≤ cP d₂ r₂ j:=(λi j hij hj=>l9.zj pL i j hij (by rw[← gW]; exact hj));have F6:∀ j< r₁ 1,cP d₁ r₁ j= cP d₂ r₂ j:=λj hj=>w_ _ _ _ (λi j hij hj=>jR.zj o9 i j hij hj) adi oa j hj
 have lZ:∀ i (h1:i<d₁.n) (h2:i<d₂.n),1≤d₁.lv ⟨i,h1⟩→
     (d₁.df ⟨i,h1⟩).1.val=(d₂.df ⟨i,h2⟩).1.val∧
       (d₁.df ⟨i,h1⟩).2.val=(d₂.df ⟨i,h2⟩).2.val:=by
  intro i h1 h2 hl
  by_cases hw:d₁.lv ⟨i,h1⟩=1
  · obtain ⟨a1,a2⟩:=(jR.f4 ⟨i,h1⟩ 1).mp hw;have a1':aD r₁ 1≤ i:=a1;have a2':i<aD r₁ 1+r₁ 1:=a2;have ej1:aD r₁ 1+(i - aD r₁ 1)=(⟨i,h1⟩:Fin d₁.n).val:=(by show aD r₁ 1+(i - aD r₁ 1)=i;omega);have ej2:aD r₂ 1+(i - aD r₁ 1)=(⟨i,h2⟩:Fin d₂.n).val:=(by show aD r₂ 1+(i - aD r₁ 1)=i;omega);have hj:i - aD r₁ 1< r₁ 1:=(by omega);constructor;(· rw[← tw d₁ r₁ ⟨i,h1⟩ _ ej1, ← tw d₂ r₂ ⟨i,h2⟩ _ ej2];exact hPa _ hj);· rw[← k9 d₁ r₁ ⟨i,h1⟩ _ ej1, ← k9 d₂ r₂ ⟨i,h2⟩ _ ej2];exact F6 _ hj
  · have FQ:2≤d₁.lv ⟨i,h1⟩:=(by omega);have a1:=((jR.f4 ⟨i,h1⟩ (d₁.lv ⟨i,h1⟩)).mp rfl).1;have a1':aD r₁ (d₁.lv ⟨i,h1⟩)≤ i:=a1;have a3:=h_ r₁ FQ;have ej1:aD r₁ 2+(i - aD r₁ 2)=(⟨i,h1⟩:Fin d₁.n).val:=(by show aD r₁ 2+(i - aD r₁ 2)=i;omega);have ej2:aD r₂ 2+(i - aD r₁ 2)=(⟨i,h2⟩:Fin d₂.n).val:=(by show aD r₂ 2+(i - aD r₁ 2)=i;omega);have e:= congrFun hP (i - aD r₁ 2);rw[aab d₁ r₁ ⟨i,h1⟩ _ ej1,aab d₂ r₂ ⟨i,h2⟩ _ ej2]at e;exact SK.inj e
 refine aO.normalize_eq hn hs ko lZ ?_ ?_ ?_;(· intro i h1 h2;have e:= congrFun hA i;unfold lV at e;rwa[dif_pos h1,dif_pos h2]at e);(· intro i j h1 n9 h2 jW;have e:= congrFun (congrFun hB i) j;unfold uq at e;rwa[dif_pos (TY h1 n9),dif_pos (TY h2 jW)]at e);· intro i j k h1 n9 acd h2 jW acf;have e:= congrFun (congrFun (congrFun hCm i) j) k;unfold jr at e;rwa[dif_pos (TY h1 (TY n9 acd)),dif_pos (TY h2 (TY jW acf))]at e
def dS {p:ℕ} (hp:p.Prime) (m:ℕ) (G:Type u) [Group G] [Finite G] (D:b7 p m):Prop:=∃ (u:ℕ→G) (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ) (hS:aE p u d X r) (b8:d.n≤ m) (bU:2≤d.s) (hsum:∑ t,d.a t=m),hS.lJ hp m b8 bU hsum=D
lemma Ky {G:Type u} [Group G] [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) (w5:lcs G 1≠⊥):∃ D:b7 p m,dS hp m G D:=by obtain ⟨u,d,X,r,bU,pG, -, -, -, -,b8, -,hS⟩:=sw hp hG w5;have hsum:∑ t,d.a t=m:=(by have h1:=hS.fq.card;rw[hG]at h1;exact (Zj hp.two_le h1).symm);have LI:2≤d.s:=(by rw[pG]; exact bU);exact ⟨_,u,d,X,r,hS,b8,LI,hsum,rfl⟩
lemma tB {G H:Type u} [Group G] [Finite G] [Group H] [Finite H] {p m:ℕ} (hp:p.Prime) {D:b7 p m} (hG:dS hp m G D) (hH:dS hp m H D):Nonempty (G≃*H):=by obtain ⟨u₁,d₁,X₁,r₁,jR,ov,o9,mO,e₁⟩:=hG;obtain ⟨u₂,d₂,X₂,r₂,l9,oC,pL,mJ,e₂⟩:=hH;exact QJ hp d₁.normalize d₂.normalize (aE.Ds hp jR l9 ov o9 mO oC pL mJ (e₁.trans e₂.symm)) (aO.Je jR.valid) X₁ X₂ (aO.u8 jR.fq) (aO.u8 l9.fq)
end DataBridge
section FiberCount
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
lemma aE.tO (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (k:aR c (nF r c)):lV d (aD r k.1.val+k.2.val)=d.a (hS.aV hn k):=by unfold lV;exact dif_pos (hS.aV hn k).isLt
lemma aE.F9 (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (k k':aR c (nF r c)):
    uq d (aD r k.1.val+k.2.val) (aD r k'.1.val+k'.2.val)=
      d.b (hS.aV hn k) (hS.aV hn k'):=by
 unfold uq
 exact dif_pos ⟨(hS.aV hn k).isLt,(hS.aV hn k').isLt⟩
lemma aE.pj [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (k k':aR c (nF r c)):((hS.toaZ hp hn).dG k k').val=d.b (hS.aV hn k) (hS.aV hn k'):=by have hx:=Yp (hS.lB (X (hS.aV hn k)^p^d.a (hS.aV hn k)));have h2:=hS.u9 _ (d.b (hS.aV hn k)) hx.1 (λt=>hS.bounded.1 _ t) (hx.2.symm.trans (hS.fq.pow _));show XR (hS.lB (X (hS.aV hn k)^p^d.a (hS.aV hn k))) (hS.aV hn k')=_;rw[h2]
lemma aE.vT [Finite G] (hp:p.Prime) (hS:aE p u d X r)
    {c:ℕ} (hn:d.n=aD r c) (k k':aR c (nF r c)):
    uq d (hS.aV hn k).val (hS.aV hn k').val=
      ((hS.toaZ hp hn).dG k k').val:=by
 rw[hS.pj hp hn]
 exact hS.F9 hn k k'
lemma vq (r :ℕ→ℕ):∀ c i,i<aD r c→∃ w<c,∃ v< r w,i=aD r w+v
  | 0,i,h=>absurd h (by show ¬ i<0; omega)
  | c+1,i,h=>by by_cases hi:i<aD r c;(· obtain ⟨w,hw,v,hv,e⟩:=vq r c i hi;exact ⟨w,by omega,v,hv,e⟩);· rw[dO]at h;exact ⟨c,by omega,i - aD r c,by omega,by omega⟩
def qu {n q:ℕ} (B:Fin n→Fin n→Fin q) (i j:ℕ):ℕ:=
  if h:i<n∧j<n then (B ⟨i,h.1⟩ ⟨j,h.2⟩).val else 0
lemma LO {n q:ℕ} (B:Fin n→Fin n→Fin q) (i j:Fin n):qu B i.val j.val=(B i j).val:=by unfold qu;rw[dif_pos ⟨i.isLt,j.isLt⟩]
def aW {m:ℕ} (D:a8 m) (i:ℕ):ℕ:=
  if h:i<D.1.val then (D.2.2.1.1 ⟨i,h⟩).val else 0
def rS {m:ℕ} (D:a8 m) (j:ℕ):ℕ:=
  if h:j<D.2.2.1.tot then (D.2.2.2.2.2.1 ⟨j,h⟩).val else 0
abbrev aF {m:ℕ} (D:a8 m):Fin D.1.val→ℕ:=nF (aW D) D.1.val
def bT {m:ℕ} (D:a8 m):aR D.1.val (aF D)→ℕ:=λk=>rS D (aD (aW D) k.1.val+k.2.val)
lemma QF {m:ℕ} (D:a8 m):D.2.2.1.tot=aD (aW D) D.1.val:=by unfold f5.tot;rw[← nZ];refine Z5 rfl (λi _=>?_);unfold aW;rw[dif_pos i.isLt]
lemma L8 {m:ℕ} (D:a8 m) (k:aR D.1.val (aF D)):aD (aW D) k.1.val+k.2.val<D.2.2.1.tot:=Qm (aW D) (QF D) k.1 k.2
lemma zz {m:ℕ} (D:a8 m) (k:aR D.1.val (aF D)):1≤bT D k:=by show 1≤ rS D (aD (aW D) k.1.val+k.2.val);unfold rS;rw[dif_pos (L8 D k)];exact D.2.2.2.2.2.2.1 _
def oK {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (D:a8 m):Set (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):={B | ∃ G∈T,∃ C,dS hp m G (⟨D,(B,C)⟩:b7 p m)}
lemma LH {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (hT:∀ G∈T,ZB G=p^m∧lcs G 1≠⊥):(Yq (ZM FiniteGrp.{0}) '' T).Finite:=by
 have gG:∀ D:b7 p m,Set.Subsingleton {s | ∃ G∈T,
     Yq (ZM FiniteGrp.{0}) G=s∧
       dS hp m G D}:=by
   intro D
   rintro s₁ ⟨G₁,hG₁,rfl,h₁⟩ s₂ ⟨G₂,hG₂,rfl,h₂⟩
   obtain ⟨e⟩:=tB hp h₁ h₂
   exact Sd ⟨Xm (TZ e)⟩
 refine Set.Finite.subset (Set.finite_iUnion λD:b7 p m=> (gG D).finite) ?_;rintro s ⟨G,hG,rfl⟩;obtain ⟨D,hD⟩:=Ky hp (hT G hG).1 (hT G hG).2;exact Set.mem_iUnion.mpr ⟨D,G,hG,rfl,hD⟩
lemma Jv {m:ℕ} (hp:p.Prime) {H:Type u} [Group H] [Finite H] {D:a8 m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (hc:dS hp m H (⟨D,(B,C)⟩:b7 p m)):
    ∃ (u :ℕ→H) (d:aO) (X:Fin d.n→H) (r :ℕ→ℕ) (hS:aE p u d X r),
      D.1.val=hS.nL∧(∀ i<hS.nL,aW D i=r i)∧(∀ j,rS D j=lV d j)∧
        D.2.2.1.tot=d.n∧(∀ i j,qu B i j=uq d i j):=by
 obtain ⟨u,d,X,r,hS,b8,bU,hsum,e⟩:=hc
 refine ⟨u,d,X,r,hS,(congrArg rdC e).symm,?_,?_,?_,?_⟩
 · intro i hi;have h:= congrFun (congrArg rdR e) i;rw[hS.Ez hp b8 bU hsum,dif_pos hi]at h;exact h.symm
 · intro j;have h:= congrFun (congrArg rdA e) j;rw[hS.Et hp b8 bU hsum]at h;exact h.symm
 · have h:(hS.gd hp b8).tot=D.2.2.1.tot:= congrArg (λE:b7 p m=>E.1.2.2.1.tot) e;exact h.symm.trans (hS.nJ hp b8)
 · intro i j;have h:= congrFun (congrFun (congrArg rdB e) i) j;rw[hS.E3 hp b8 bU hsum]at h;exact h.symm
lemma HR {m:ℕ} (hp:p.Prime) {H:Type u} [Group H] [Finite H] {D:a8 m} {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} (hc:dS hp m H (⟨D,(B,C)⟩:b7 p m)) (i j:ℕ) (hj:j<D.2.2.1.tot):qu B i j<p^rS D j:=by obtain ⟨u,d,X,r,hS, -, -,hA,afi,hB⟩:=Jv hp hc;rw[hB,hA];rw[afi]at hj;unfold uq lV;rw[dif_pos hj];split_ifs with h;(· exact hS.bounded.1 _ _);· exact Y8 hp.pos _
def abe {m:ℕ} (oH:0<p) (D:a8 m)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):
    kL p D.1.val (aF D) (bT D):=
  fun k h=>if f8:qu B (aD (aW D) k.1.val+k.2.val)
      (aD (aW D) h.1.val+h.2.val)<p^bT D h then ⟨_,f8⟩
    else ⟨0,Y8 oH _⟩
lemma pD {m:ℕ} (hp:p.Prime) {H:Type u} [Group H] [Finite H]
    {D:a8 m} {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (hc:dS hp m H (⟨D,(B,C)⟩:b7 p m)) (k h:aR D.1.val (aF D)):
    (abe hp.pos D B k h).val=
      qu B (aD (aW D) k.1.val+k.2.val) (aD (aW D) h.1.val+h.2.val):=by
 have f8:qu B (aD (aW D) k.1.val+k.2.val) (aD (aW D) h.1.val+h.2.val)<p^bT D h:=HR hp hc _ _ (L8 D h)
 simp only[abe,dif_pos f8]
lemma Iq {c c':ℕ} {r :Fin c→ℕ} {r':Fin c'→ℕ} {a:aR c r→ℕ} {a':aR c' r'→ℕ} {B:kL p c r a} {B':kL p c' r' a'} (hc:c= c') (hr :∀ i:Fin c,r i=r' (TN hc i)) (ha:∀ (i:Fin c) (v:Fin (r i)),a ⟨i,v⟩=a' ⟨TN hc i,TN (hr i) v⟩) (hB:∀ (i:Fin c) (v:Fin (r i)) (i':Fin c) (v':Fin (r i')),(B ⟨i,v⟩ ⟨i',v'⟩).val=(B' ⟨TN hc i,TN (hr i) v⟩ ⟨TN hc i',TN (hr i') v'⟩).val) (h:B∈lG p c r a):B'∈lG p c' r' a':=by subst hc;have er :r=r':= funext hr;subst er;have ea:a=a':= funext (λk=>ha k.1 k.2);subst ea;have eB:B=B':= funext (λk=>funext λk'=>YU (hB k.1 k.2 k'.1 k'.2));subst eB;exact h
lemma t5 {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (D:a8 m):(oK hp T D).ncard≤(lG p D.1.val (aF D) (bT D)).ncard:=by
 have:Fact p.Prime:=⟨hp⟩;refine YL (abe hp.pos D) ?_ ?_ (Zb _);· rintro B ⟨G, -,C,hc⟩;obtain ⟨u,d,X,r,hS,l8,hR,hA, -,hBf⟩:=Jv hp hc;have hn:d.n=aD r hS.nL:=hS.iw.symm;have hG:IsPGroup p G:=Z9 hS.fq.card;have cQ:=(hS.toaZ hp hn).Lz hG;refine Iq l8.symm ?_ ?_ ?_ cQ;(· intro i;exact (hR i.val i.isLt).symm);(· intro i v;show d.a (hS.aV hn ⟨i,v⟩)=rS D (aD (aW D) i.val+v.val);rw[hA,lM hR i.val i.isLt.le];exact (hS.tO hn ⟨i,v⟩).symm);· intro i v i' v';rw[hS.pj hp hn,pD hp hc];show _=qu B (aD (aW D) i.val+v.val) (aD (aW D) i'.val+v'.val);rw[hBf,lM hR i.val i.isLt.le,lM hR i'.val i'.isLt.le];exact (hS.F9 hn ⟨i,v⟩ ⟨i',v'⟩).symm
 · rintro B₁ ⟨G₁, -,C₁,hc₁⟩ B₂ ⟨G₂, -,C₂,hc₂⟩ heq
   have ab3:∀ k k':aR D.1.val (aF D),
       qu B₁ (aD (aW D) k.1.val+k.2.val) (aD (aW D) k'.1.val+k'.2.val)=
         qu B₂ (aD (aW D) k.1.val+k.2.val) (aD (aW D) k'.1.val+k'.2.val):=by
    intro k k'
    have h:= congrArg SP (congrFun (congrFun heq k) k')
    rw[pD hp hc₁,pD hp hc₂]at h
    exact h
   funext i j;apply YU;obtain ⟨w,hw,v,hv,ei⟩:=vq (aW D) D.1.val i.val (lt_of_lt_of_eq i.isLt (QF D));obtain ⟨w',FL,v',L7,ej⟩:=vq (aW D) D.1.val j.val (lt_of_lt_of_eq j.isLt (QF D));have h2:qu B₁ (aD (aW D) w+v) (aD (aW D) w'+v')=qu B₂ (aD (aW D) w+v) (aD (aW D) w'+v'):=ab3 ⟨⟨w,hw⟩,⟨v,hv⟩⟩ ⟨⟨w',FL⟩,⟨v',L7⟩⟩;rw[← ei, ← ej,LO,LO]at h2;exact h2
end FiberCount
end OMA.SimsLite
namespace OMA.SimsLite.Alt2
open Module Matrix
section Defs
variable {F:Type*} [Field F] {R M:ℕ}
def kO (A:Matrix (Fin R) (Fin R) F):Prop:=(∀ i,A i i=0)∧∀ i j,A j i= -A i j
variable (R) in
abbrev uY:Type:={p:Fin R×Fin R//p.1<p.2}
lemma Q1 (R:ℕ):Zy (uY R)=R.choose 2:=by
 have h1:Zy (uY R)=
     ∑ j:Fin R,∑ i:Fin R,if i<j then 1 else 0:=by
   rw[PH,Pz,Fintype.sum_prod_type,OX]
 have h2:∀ j:Fin R,(∑ i:Fin R,if i<j then 1 else 0)=(j:ℕ):=(by intro j;rw[← Pz,Finset.filter_gt_eq_Iio,Fin.card_Iio]);have h3:∑ j:Fin R,(j:ℕ)=∑ i∈ZR R,i:=XJ (λi=>i) R;rw[h1,Z5 rfl (λj _=>h2 j),h3,Nat.choose_two_right, ← Finset.sum_range_id_mul_two,Nat.mul_div_cancel _ (by norm_num)]
def I8 (x y:Fin R→F):Matrix (Fin R) (Fin R) F→ₗ[F] F where
  toFun A:=x ⬝ᵥ (A*ᵥ y)
  map_add' A B:=by rw[Matrix.add_mulVec,dotProduct_add]
  map_smul' c A:=by rw[Matrix.smul_mulVec,dotProduct_smul,OI]
lemma lO (x y:Fin R→F) (A:Matrix (Fin R) (Fin R) F):I8 x y A=x ⬝ᵥ (A*ᵥ y):=rfl
lemma aaV (A:Matrix (Fin R) (Fin R) F) (i j:Fin R):I8 (Y6 i 1) (Y6 j 1) A=A i j:=by simp[I8,dotProduct,Matrix.mulVec,U8]
lemma m4 {A:Matrix (Fin R) (Fin R) F} (hA:kO A) (x:Fin R→F):I8 x x A=0:=by rw[lO,Matrix.dot_mulVec_eq_sum_sum];have e:∑ j,∑ i,x i*A i j*x j=∑ p:Fin R×Fin R,x p.2*A p.2 p.1*x p.1:=(Fintype.sum_prod_type' (λj i=>x i*A i j*x j)).symm;rw[e];apply Finset.sum_ninvolution (λp=> (p.2,p.1));(· rintro ⟨j,i⟩;show x i*A i j*x j+x j*A j i*x i=0;rw[hA.2 i j];ring);(· rintro ⟨j,i⟩ dY heq;have hij:i=j:= congrArg Vd heq;apply dY;show x i*A i j*x j=0;rw[hij,hA.1 j];ring);(· intro p;exact Zd _);· intro p;rfl
def aa6 (β:Fin M→Matrix (Fin R) (Fin R) F) (U:Submodule F (Fin R→F)):Set (Fin M→F):={w | ∃ x∈U,∃ y∈U,w=λk=>I8 x y (β k)}
def gY (β:Fin M→Matrix (Fin R) (Fin R) F) (U:Submodule F (Fin R→F)):Prop:=ZT F (aa6 β U)=⊤
noncomputable def kR (β:Fin M→Matrix (Fin R) (Fin R) F):ℕ:=sInf {d | ∃ U:Submodule F (Fin R→F),finrank F U=d∧gY β U}
end Defs
section Duality
variable {F:Type*} [Field F] {R M:ℕ}
lemma xB (β:Fin M→Matrix (Fin R) (Fin R) F) {U:Submodule F (Fin R→F)} {d:ℕ} (hU:finrank F U=d) (hg:gY β U):kR β≤d:=Wj ⟨U,hU,hg⟩
lemma QN (β:Fin M→Matrix (Fin R) (Fin R) F) (hg:gY β ⊤):kR β≤R:=xB β (by rw[TU,VF]) hg
lemma Bd (β:Fin M→Matrix (Fin R) (Fin R) F) (hg:gY β ⊤):∃ U:Submodule F (Fin R→F),finrank F U=kR β∧gY β U:=Ww (s:={d | ∃ U:Submodule F (Fin R→F),finrank F U=d∧gY β U}) ⟨R,⊤,by rw[TU,VF],hg⟩
end Duality
section N2
open Classical in
noncomputable def N2 (r1 r2 s:ℕ):ℕ:=(Za.filter (λβ:Fin r2→Matrix (Fin r1) (Fin r1) (ZMod 2)=> (∀ k,kO (β k))∧gY β ⊤∧kR β=s)).card
end N2
section Lemma27
variable {F:Type*} [Field F]
lemma D4 (n k:ℕ):
    {U :Submodule F (Fin n→F) | finrank F U=k}⊆
      ZF (λv:Fin k→(Fin n→F)=>ZT F (ZF v)):=by
  intro U hU
  let B:=Wa F U hU
  refine ⟨λi=> (B i:Fin n→F),?_⟩
  have h:= congrArg (OM U.subtype) B.span_eq
  rw[PI,Se, ← Wi]at h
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
 have dY:(Za.filter P).Nonempty:=⟨Za,ZI.2 ⟨Zd _,λv _ hv=>funext λi=>hv i (Zd i)⟩⟩
 obtain ⟨S,hS,og⟩:=Rd (Za.filter P) Finset.card dY
 have hPS:P S:=(ZI.1 hS).2
 let L:U→ₗ[F] (S→F):=(LinearMap.funLeft F F (λi:S=> (i:Fin n))).comp U.subtype
 have eW:Zv L:=by rw[← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'];intro v hv;apply Zm;exact hPS v v.2 (λi hi=>congrFun hv ⟨i,hi⟩)
 have kB:Zt L:=by
  rw[← LinearMap.range_eq_top];by_contra ab_;obtain ⟨φ,hφ0,hφ⟩:=Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 ab_)
  obtain ⟨c,key⟩:∃ c:S→F,∀ w,φ w=∑ i,c i*w i:=
    ⟨λi=>φ (λj=>if i=j then 1 else 0),λw=>by rw[LinearMap.pi_apply_eq_sum_univ φ w];exact Z5 rfl (λi _=>by rw[smul_eq_mul,mul_comm])⟩
  have hc:c≠0:=(by intro h0;apply hφ0;exact LinearMap.ext λw=>by rw[key w,h0]; simp);obtain ⟨i0,hi0⟩:∃ i0,c i0≠0:=(by by_contra h;push_neg at h;exact hc (funext h));have nU:∀ v∈U,∑ i:S,c i*v i=0:=(by intro v hv;have:=WK.1 (hφ (LinearMap.mem_range_self L ⟨v,hv⟩));rw[key]at this;exact this);have hP':P (S.erase (i0:Fin n)):=(by intro v hv hz;apply hPS v hv;have hv0:v i0=0:=(by have h1:=nU v hv;rw[Uz i0]at h1;(· exact (mul_eq_zero.1 h1).resolve_left hi0);(· intro b _ hb;rw[hz b (Wh.2 ⟨λh=>hb (Zm h),b.2⟩),mul_zero]);· intro h;exact absurd (Zd _) h);intro i hi;by_cases h:i=(i0:Fin n);(· rw[h];exact hv0);· exact hz i (Wh.2 ⟨h,hi⟩));have h1:= og (S.erase (i0:Fin n)) (ZI.2 ⟨Zd _,hP'⟩);have h2:=Finset.card_erase_lt_of_mem i0.2;omega
 refine ⟨S,?_,hPS,λw=>?_⟩
 · have e:=(LinearEquiv.ofBijective L ⟨eW,kB⟩).finrank_eq;rw[Module.finrank_fintype_fun_eq_card,Wf]at e;exact e.symm
 · obtain ⟨v,hv⟩:=kB w;exact ⟨v,v.2,λi=>congrFun hv i⟩
lemma CJ [Finite F] (k:ℕ):
    {U :Submodule F (Fin n→F) | finrank F U=k}.ncard≤
      2^n*ZB F^(k*(n - k)):=by
  classical
  have aef:∀ U:{U:Submodule F (Fin n→F)//finrank F U=k},
      ∃ S:Finset (Fin n),∃ _:S.card=k,∃ u:Fin n→(Fin n→F),
        (∀ i,u i∈U.1)∧(∀ i∈S,∀ j∈S,u i j=if j=i then 1 else 0)∧
        (∀ v∈U.1,(∀ i∈S,v i=0)→v=0):=by
    intro U
    obtain ⟨S,hS,eW,kB⟩:=Da U.1
    choose u' aez o7 using λi:S=>kB (Y6 i 1)
    refine ⟨S,hS.trans U.2,λi=>if h:i∈S then u' ⟨i,h⟩ else 0,?_,?_,eW⟩
    · intro i;by_cases h:i∈S;(· dsimp only;rw[dif_pos h];exact aez _);· dsimp only;rw[dif_neg h];exact U.1.zero_mem
    · intro i hi j hj;dsimp only;rw[dif_pos hi,o7 ⟨i,hi⟩ ⟨j,hj⟩];simp[U8]
  choose S hS u hu acv eW using aef
  have hc:∀ U,((S U)ᶜ).card=n - k:=λU=>by rw[Finset.card_compl,Z3,hS U]
  let code:{U:Submodule F (Fin n→F)//finrank F U=k}→Finset (Fin n)×(Fin k→Fin (n - k)→F):=λU=> (S U,λa b=>u U ((S U).orderEmbOfFin (hS U) a) (((S U)ᶜ).orderEmbOfFin (hc U) b))
  have adJ:∀ (T T':Finset (Fin n)) {m:ℕ} (h:T.card=m) (h':T'.card=m),T=T'→∀ a,T.orderEmbOfFin h a=T'.orderEmbOfFin h' a:=by rintro T _ m h h' rfl a;rfl
  have cT:∀ U U',code U= code U'→U.1≤U'.1:=by
   intro U U' h;have hSS:S U=S U':= congrArg Vd h;have h2:= congrArg P5 h
   have huu:∀ i∈S U,u U i=u U' i:=by
    intro i hi;funext j;by_cases hj:j∈S U;· rw[acv U i hi j hj,acv U' i (hSS▸hi) j (hSS▸hj)]
    · have hjc:j∈(S U)ᶜ:=Finset.mem_compl.2 hj;obtain ⟨b,hb⟩:j∈ZF ((S U)ᶜ.orderEmbOfFin (hc U)):=(by rw[Vi];exact hjc);obtain ⟨a,ha⟩:i∈ZF ((S U).orderEmbOfFin (hS U)):=(by rw[Vi];exact hi);have h3:= congrFun (congrFun h2 a) b;simp only[code]at h3
      rw [← adJ _ _ (hS U) (hS U') hSS a, ← adJ _ _ (hc U) (hc U') (by rw[hSS]) b,ha,
        hb]at h3
      exact h3
   intro v hv
   have hw:v - ∑ i∈S U,v i•u U i=0:=by
    apply eW U _ (sub_mem hv (sum_mem (λi _=>Ve _ _ (hu U i))));intro j hj
    have hsum:∑ i∈S U,v i*u U i j=∑ i∈S U,if j=i then v i else 0:=
      Z5 rfl (λi hi=>by rw[acv U i hi j hj]; split_ifs<;>simp)
    simp only[Sh,ON,SD,smul_eq_mul];rw[hsum,Finset.sum_ite_eq,if_pos hj,sub_self]
   have L7:v=∑ i∈S U,v i•u U i:=sub_eq_zero.1 hw
   rw[L7];exact sum_mem (λi hi=>by rw[huu i hi]; exact Ve _ _ (hu U' i))
  have aep:Zv code:=by intro U U' h;exact Zm (le_antisymm (cT U U' h) (cT U' U h.symm))
  rw[← WB]
  calc Nat.card {U:Submodule F (Fin n→F) | finrank F U=k}
      =ZB {U:Submodule F (Fin n→F)//finrank F U=k}:=rfl
    _≤ZB (Finset (Fin n)×(Fin k→Fin (n - k)→F)):=Z8 code aep
    _=2^n*ZB F^(k*(n - k)):=by rw[W3,Xx,Xx,Xv,Xv,YF (α:=Finset (Fin n)),Fintype.card_finset,Z3, ← WP,mul_comm (n - k) k]
end Grass
section Lemma27ii
variable {F:Type*} [Field F] {R:ℕ}
lemma ab6 {A:Matrix (Fin R) (Fin R) F} (hA:kO A) (x y:Fin R→F):I8 x y A= -I8 y x A:=by have h:=m4 hA (x+y);have hx:=m4 hA x;have hy:=m4 hA y;rw[lO,OJ,dotProduct_add,Oq,Oq]at h;rw[lO]at hx hy;rw[lO,lO];linear_combination h - hx - hy
end Lemma27ii
section Lemma81
variable {F:Type*} [Field F] {R:ℕ}
end Lemma81
section SimsBounds
variable {F:Type*} [Field F] {R M:ℕ}
def jw (β:Fin M→Matrix (Fin R) (Fin R) F):(Fin R→F)→ₗ[F] (Fin R→F)→ₗ[F] (Fin M→F):= OO F (λx y k=>I8 x y (β k)) (λx x' y=>by funext k; simp[lO,Oq]) (λc x y=>by funext k; simp[lO,smul_dotProduct]) (λx y y'=>by funext k; simp[lO,OJ,dotProduct_add]) (λc x y=>by funext k; simp[lO,Matrix.mulVec_smul,dotProduct_smul])
lemma aaI (β:Fin M→Matrix (Fin R) (Fin R) F) (x y:Fin R→F):jw β x y=λk=>I8 x y (β k):=rfl
lemma M9 (β:Fin M→Matrix (Fin R) (Fin R) F) {U:Submodule F (Fin R→F)} {x y:Fin R→F} (hx:x∈U) (hy:y∈U):jw β x y∈aa6 β U:=⟨x,hx,y,hy,rfl⟩
lemma abN (β:Fin M→Matrix (Fin R) (Fin R) F) (hA:∀ k,kO (β k)) (x:Fin R→F):jw β x x =0:=by funext k;exact m4 (hA k) x
lemma abx (β:Fin M→Matrix (Fin R) (Fin R) F) (hA:∀ k,kO (β k)) (x y:Fin R→F):jw β y x = -jw β x y:=by funext k;exact ab6 (hA k) y x
lemma zU (β:Fin M→Matrix (Fin R) (Fin R) F) (hA:∀ k,kO (β k))
    {s:ℕ} (v:Fin s→(Fin R→F)):
    aa6 β (ZT F (ZF v))⊆
      ZT F (ZF (λq:uY s=>jw β (v q.1.1) (v q.1.2))):=by
  set S:=ZT F (ZF (λq:uY s=>jw β (v q.1.1) (v q.1.2)))
  have h1:∀ i j,jw β (v i) (v j)∈S:=by intro i j;rcases UA i j with (h | h | h);(· exact Z6 ⟨⟨(i,j),h⟩,rfl⟩);(· rw[h,abN β hA];exact S.zero_mem);· rw[abx β hA];exact S.neg_mem (Z6 ⟨⟨(j,i),h⟩,rfl⟩)
  have h2:∀ j,∀ x∈ZT F (ZF v),jw β x (v j)∈S:=by intro j x hx;have cT:ZT F (ZF v)≤S.comap ((jw β).flip (v j)):=(by rw[YQ];rintro _ ⟨i,rfl⟩;exact h1 i j);exact cT hx
  rintro w ⟨x,hx,y,hy,rfl⟩
  have cT:ZT F (ZF v)≤S.comap (jw β x):=by rw[YQ];rintro _ ⟨j,rfl⟩;exact h2 j x hx
  exact cT hy
lemma A3 (β:Fin M→Matrix (Fin R) (Fin R) F) (hA:∀ k,kO (β k)) (hg:gY β ⊤):M≤(kR β).choose 2:=by obtain ⟨U,hU,hgU⟩:=Bd β hg;obtain ⟨v,hv⟩:=D4 (F:=F) R (kR β) hU;have L7:ZT F (ZF v)=U:=hv;have gG:=zU β hA v;rw[L7]at gG;have qA:ZT F (ZF (λq:uY (kR β)=>jw β (v q.1.1) (v q.1.2)))=⊤:=(by apply top_unique;unfold gY at hgU;rw[← hgU];exact YQ.2 gG);have h1:finrank F (ZT F (ZF (λq:uY (kR β)=>jw β (v q.1.1) (v q.1.2))))≤Zy (uY (kR β)):= finrank_range_le_card (λq:uY (kR β)=>jw β (v q.1.1) (v q.1.2));rw[qA,TU,VF,Q1]at h1;exact h1
def d9 (β:Fin M→Matrix (Fin R) (Fin R) F) (u:ℕ→(Fin R→F)) (k:ℕ):Submodule F (Fin M→F):=ZT F {w | ∃ a b,a<b∧b<k∧w=jw β (u a) (u b)}
def kJ (β:Fin M→Matrix (Fin R) (Fin R) F) (u:ℕ→(Fin R→F)) (t:ℕ):
    Prop:=
  ∀ k,1≤k→k<t→d9 β u k≠d9 β u (k+1)
lemma lK (β:Fin M→Matrix (Fin R) (Fin R) F) (u:ℕ→(Fin R→F)) {a b k:ℕ} (hab:a<b) (pJ:b<k):jw β (u a) (u b)∈d9 β u k:=Z6 ⟨a,b,hab,pJ,rfl⟩
lemma Gk (β:Fin M→Matrix (Fin R) (Fin R) F) (u:ℕ→(Fin R→F)) {k l:ℕ} (hkl:k≤l):d9 β u k≤d9 β u l:=by apply Submodule.span_mono;rintro _ ⟨a,b,hab,pJ,rfl⟩;exact ⟨a,b,hab,by omega,rfl⟩
lemma qQ (β:Fin M→Matrix (Fin R) (Fin R) F) {u:ℕ→(Fin R→F)} {k:ℕ} {S:Submodule F (Fin M→F)} (h:∀ a b,a<b→ b<k→jw β (u a) (u b)∈S):d9 β u k≤S:=by rw[d9,YQ];rintro _ ⟨a,b,hab,pJ,rfl⟩;exact h a b hab pJ
lemma D6 (β:Fin M→Matrix (Fin R) (Fin R) F) {u u':ℕ→(Fin R→F)} {k:ℕ} (h:∀ i<k,u i=u' i):d9 β u k=d9 β u' k:=by apply le_antisymm;(· refine qQ β (λa b hab pJ=>?_);rw[h a (by omega),h b pJ];exact lK β u' hab pJ);· refine qQ β (λa b hab pJ=>?_);rw[← h a (by omega), ← h b pJ];exact lK β u hab pJ
lemma aa_ (β:Fin M→Matrix (Fin R) (Fin R) F) (u:ℕ→(Fin R→F)):d9 β u 1=⊥:=by refine le_antisymm ?_ bot_le;refine qQ β (λa b hab hb=>?_);exact absurd hab (by omega)
lemma Ao (β:Fin M→Matrix (Fin R) (Fin R) F) {u:ℕ→(Fin R→F)} {s:ℕ} (h:d9 β u s≠d9 β u (s+1)):∃ a<s,jw β (u a) (u s)∉d9 β u s:=by by_contra hc;push_neg at hc;apply h;apply le_antisymm (Gk β u (Xb s));refine qQ β (λa b hab hb=>?_);by_cases Mb:b<s;(· exact lK β u hab Mb);· rw[show b=s by omega];exact hc a (by omega)
lemma Fh (β:Fin M→Matrix (Fin R) (Fin R) F) {u:ℕ→(Fin R→F)} {t:ℕ} (hu:kJ β u t):∀ k,1≤k→k≤t→k - 1≤finrank F (d9 β u k):=by
 intro k;induction k with
 | zero=>intro h; exact absurd h (by norm_num)
 | succ k ih=>
   intro _ rE
   rcases Ym k with hk | hk
   · subst hk;simp
   · have h1:=ih hk (by omega);have f8:d9 β u k<d9 β u (k+1):=lt_of_le_of_ne (Gk β u (Xb k)) (hu k hk (by omega));have h2:=Submodule.finrank_lt_finrank_of_lt f8;omega
lemma xP (β:Fin M→Matrix (Fin R) (Fin R) F) {u:ℕ→(Fin R→F)} {t:ℕ} (hu:kJ β u t) (ht:1≤t):t≤M+1:=by have h1:=Fh β hu t ht YJ;have h2:=Rk (d9 β u t);rw[VF]at h2;omega
lemma Ls (β:Fin M→Matrix (Fin R) (Fin R) F) {u:ℕ→(Fin R→F)} {t:ℕ} (ht:2≤t) (hu:kJ β u t) {x y:Fin R→F} (Bh:jw β x y∉d9 β u t):∃ u':ℕ→(Fin R→F),kJ β u' (t+1):=by
 by_cases hc:∃ a<t,∃ v,jw β (u a) v∉d9 β u t
 · obtain ⟨a,ha,v,hv⟩:=hc;set u':ℕ→(Fin R→F):=λi=>if i<t then u i else v with o7
   have hW:∀ k≤t,d9 β u' k=d9 β u k:=λk hk=>
     D6 β λi hi=> (if_pos (show i<t by omega):u' i=u i)
   refine ⟨u',λk CX rE=>?_⟩;rcases XZ k t with (hk | hk);(· rw[hW k hk.le,hW (k+1) (by omega)];exact hu k CX hk);· rw[show k=t by omega,hW t YJ];intro heq;apply hv;have hm:=lK β u' ha (show t<t+1 by omega);have e1:u' a=u a:=if_pos ha;have e2:u' t=v:=if_neg (Um t);rw[e1,e2, ← heq]at hm;exact hm
 · have hc':∀ a<t,∀ v,jw β (u a) v∈d9 β u t:=λa ha v=>by by_contra hn;exact hc ⟨a,ha,v,hn⟩
   obtain ⟨s,rfl⟩:∃ s,t=s+1:=⟨t - 1,by omega⟩
   obtain ⟨a0,Np,ab1⟩:=Ao β (hu s (by omega) (by omega))
   have hw:∃ w,(∃ a<s,jw β (u a) w∉d9 β u s)∧jw β w y∉d9 β u (s+1):=by
    by_cases pO:∃ a<s,jw β (u a) x∉d9 β u s
    (· exact ⟨x,pO,Bh⟩);· push_neg at pO;refine ⟨u s+x,⟨a0,Np,?_⟩,?_⟩;(· rw[map_add,Submodule.add_mem_iff_left _ (pO a0 Np)];exact ab1);· rw[map_add,Wg,Submodule.add_mem_iff_right _ (hc' s (by omega) y)];exact Bh
   obtain ⟨w,F3,Kz⟩:=hw;set u':ℕ→(Fin R→F):=λi=>if i<s then u i else if i=s then w else y with o7
   have e1:∀ i<s,u' i=u i:=λi hi=>if_pos hi
   have e2:u' s=w:=(by show (if s<s then u s else if s=s then w else y)=w;rw[if_neg (Um s),if_pos rfl]);have e3:u' (s+1)=y:=(by show (if s+1<s then u (s+1) else if s+1=s then w else y)=y;rw[if_neg (show ¬ (s+1<s) by omega),if_neg (show ¬ (s+1=s) by omega)]);have hW:∀ k≤ s,d9 β u' k=d9 β u k:=(λk hk=>D6 β λi hi=>e1 i (by omega));have cT:d9 β u' (s+1)≤d9 β u (s+1):=(by refine qQ β (λa b hab hb=>?_);by_cases Mb:b<s;(· rw[e1 a (by omega),e1 b Mb];exact lK β u hab (by omega));· rw[show b=s by omega,e1 a (by omega),e2];exact hc' a (by omega) w);refine ⟨u',λk CX rE=>?_⟩;by_cases CS:k<s;(· rw[hW k (by omega),hW (k+1) (by omega)];exact hu k CX (by omega));· by_cases kW:k=s;(· rw[kW,hW s YJ];obtain ⟨a,ha,w5⟩:=F3;intro heq;apply w5;have hm:=lK β u' ha (show s<s+1 by omega);rw[e1 a ha,e2, ← heq]at hm;exact hm);· rw[show k=s+1 by omega];intro heq;apply Kz;have hm:=lK β u' (show s<s+1 by omega) (show s+1<s+1+1 by omega);rw[e2,e3, ← heq]at hm;exact cT hm
lemma t8 (β:Fin M→Matrix (Fin R) (Fin R) F) (hg:gY β ⊤) {S:Submodule F (Fin M→F)} (hS:S≠⊤):∃ x y,jw β x y∉S:=by by_contra hc;push_neg at hc;apply hS;apply top_unique;unfold gY at hg;rw[← hg,YQ];rintro _ ⟨x, -,y, -,rfl⟩;exact hc x y
lemma Fn (β:Fin M→Matrix (Fin R) (Fin R) F) (hg:gY β ⊤)
    (hM:1≤M):∃ u:ℕ→(Fin R→F),∃ t,kJ β u t∧2≤t∧
      d9 β u t=⊤:=by
 have dY:(⊥:Submodule F (Fin M→F))≠⊤:=by intro h;have cQ:(Y6 (⟨0,hM⟩:Fin M) (1:F):Fin M→F)∈(⊥:Submodule F (Fin M→F)):=(by rw[h];exact XD);rw[WL]at cQ;have:= congrFun cQ ⟨0,hM⟩;simp at this
 obtain ⟨x0,y0,h0⟩:=t8 β hg dY
 have step:∀ j,∃ u:ℕ→(Fin R→F),∃ t,kJ β u t∧2≤t∧(d9 β u t=⊤∨j+2≤t):=by
  intro j;induction j with
  | zero=>
    set u:ℕ→(Fin R→F):=λi=>if i=0 then x0 else y0 with hu
    refine ⟨u,2,λk CX hk2=>?_,YJ,XS (by norm_num)⟩
    rw[show k=1 by omega,aa_]
    intro heq
    apply h0
    have hm:=lK β u (show 0<1 by norm_num) (show 1<1+1 by norm_num)
    have e0:u 0=x0:=if_pos rfl
    have e1:u 1=y0:=if_neg (by norm_num)
    rw[e0,e1, ← heq]at hm
    exact hm
  | succ j ih=>
    obtain ⟨u,t,hu,ht,hor⟩:=ih
    by_cases qA:d9 β u t=⊤
    · exact ⟨u,t,hu,ht,XC qA⟩
    · have hj:j+2≤t:=hor.resolve_left qA;obtain ⟨x,y,Bh⟩:=t8 β hg qA;obtain ⟨u',o7⟩:=Ls β ht hu Bh;exact ⟨u',t+1,o7,by omega,XS (by omega)⟩
 obtain ⟨u,t,hu,ht,hor⟩:=step M
 rcases hor with h | h
 · exact ⟨u,t,hu,ht,h⟩
 · have:=xP β hu (by omega);omega
lemma KW (β:Fin M→Matrix (Fin R) (Fin R) F) (hg:gY β ⊤):kR β≤M+1:=by rcases Ym M with (hM | hM);(· subst hM;have tA:gY β ⊥:=(by unfold gY;apply Yo.2;intro w _;rw[Subsingleton.elim w 0];exact X9 _);have:=xB β (U:=⊥) (d:=0) (by simp) tA;omega);· obtain ⟨u,t,hu,ht,qA⟩:=Fn β hg hM;set U:Submodule F (Fin R→F):=ZT F (ZF (λi:Fin t=>u i));have acK:∀ i<t,u i∈U:=(λi hi=>Z6 ⟨⟨i,hi⟩,rfl⟩);have hgU:gY β U:=(by unfold gY;apply top_unique;rw[← qA];refine qQ β (λa b hab hb=>?_);exact Z6 (M9 β (acK a (by omega)) (acK b hb)));have h1:=xB β rfl hgU;have h2:finrank F U≤Zy (Fin t):= finrank_range_le_card (λi:Fin t=>u i);have h3:=xP β hu (by omega);rw[Z3]at h2;omega
end SimsBounds
section GrassLower
variable {F:Type*} [Field F] {n k:ℕ}
end GrassLower
section SubgroupCount
variable {G:Type*} [Group G]
end SubgroupCount
section Transport
variable {F V W:Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] {r1 r2:ℕ}
def ju (B:V→ₗ[F] V→ₗ[F] W) (U:Submodule F V):Prop:=ZT F {w | ∃ x∈U,∃ y∈U,w=B x y}=⊤
noncomputable def yQ (B:V→ₗ[F] V→ₗ[F] W):ℕ:=sInf {d | ∃ U:Submodule F V,finrank F U=d∧ju B U}
noncomputable def g4 (B:V→ₗ[F] V→ₗ[F] W) (bV:Basis (Fin r1) F V) (bW:Basis (Fin r2) F W):Fin r2→Matrix (Fin r1) (Fin r1) F:=λk i j=>bW.repr (B (bV i) (bV j)) k
lemma equivFun_symm_single (b:Basis (Fin r1) F V) (i:Fin r1):b.equivFun.symm (Y6 i 1)=b i:=by rw[Basis.equivFun_symm_apply];simp[U8]
lemma C8 (B:V→ₗ[F] V→ₗ[F] W) (bV:Basis (Fin r1) F V)
    (bW:Basis (Fin r2) F W) (x y:Fin r1→F):
    jw (g4 B bV bW) x y=
      bW.equivFun (B (bV.equivFun.symm x) (bV.equivFun.symm y)):=by
 have h :jw (g4 B bV bW)=
     (B.compl₁₂ bV.equivFun.symm.toLinearMap bV.equivFun.symm.toLinearMap).compr₂
       bW.equivFun.toLinearMap:=by
  refine LinearMap.ext_basis (UG F (Fin r1)) (UG F (Fin r1)) λi j=>?_
  show jw (g4 B bV bW) (UG F (Fin r1) i) (UG F (Fin r1) j)=bW.equivFun (B (bV.equivFun.symm (UG F (Fin r1) i)) (bV.equivFun.symm (UG F (Fin r1) j)))
  rw[Ov,Ov,equivFun_symm_single,equivFun_symm_single,aaI]
  funext k
  rw[aaV,Basis.equivFun_apply]
  rfl
 rw[h]
 rfl
lemma Lb (B:V→ₗ[F] V→ₗ[F] W) (hB:∀ x,B x x =0) (bV:Basis (Fin r1) F V) (bW:Basis (Fin r2) F W) (k:Fin r2):kO (g4 B bV bW k):=by
 refine ⟨λi=>?_,λi j=>?_⟩;· show bW.repr (B (bV i) (bV i)) k=0;rw[hB,map_zero,Finsupp.zero_apply]
 · have h2:B (bV j) (bV i)= -B (bV i) (bV j):=by
     have:=hB (bV i+bV j);simp only[map_add,Wg,hB,zero_add,add_zero]at this;rw[eq_neg_iff_add_eq_zero]
     first
       | exact this
       | exact (add_comm _ _).trans this
   show bW.repr (B (bV j) (bV i)) k= -bW.repr (B (bV i) (bV j)) k;rw[h2,map_neg,Finsupp.neg_apply]
lemma Ho (bV:Basis (Fin r1) F V) (U:Submodule F V):(U.map bV.equivFun.toLinearMap).map bV.equivFun.symm.toLinearMap=U:=by rw[← Submodule.map_comp];convert Submodule.map_id U;ext v;simp
lemma nV (B:V→ₗ[F] V→ₗ[F] W) (bV:Basis (Fin r1) F V) (bW:Basis (Fin r2) F W) (U:Submodule F (Fin r1→F)):gY (g4 B bV bW) U↔ju B (U.map bV.equivFun.symm.toLinearMap):=by
 set U':=U.map bV.equivFun.symm.toLinearMap with KM;set S:Set W:={w | ∃ x∈U',∃ y∈U',w=B x y} with hS;have hv:aa6 (g4 B bV bW) U=bW.equivFun.toLinearMap '' S:=(by ext w;constructor;(· rintro ⟨x,hx,y,hy,rfl⟩;refine ⟨B (bV.equivFun.symm x) (bV.equivFun.symm y),⟨_,Wl hx,_,Wl hy,rfl⟩,?_⟩;exact (C8 B bV bW x y).symm);· rintro ⟨_,⟨x',pO,y',JZ,rfl⟩,rfl⟩;obtain ⟨x,hx,rfl⟩:=Xi.1 pO;obtain ⟨y,hy,rfl⟩:=Xi.1 JZ;exact ⟨x,hx,y,hy,(C8 B bV bW x y).symm⟩);unfold gY ju;rw[hv,Submodule.span_image]
 first
   | exact S7
   | rw[S7 (Rz _),LinearEquiv.ker,sup_bot_eq]
lemma Kp (B:V→ₗ[F] V→ₗ[F] W) (bV:Basis (Fin r1) F V) (bW:Basis (Fin r2) F W):kR (g4 B bV bW)=yQ B:=by
 unfold kR yQ;congr 1;ext d;constructor
 · rintro ⟨U,hU,hg⟩
   exact ⟨U.map bV.equivFun.symm.toLinearMap,by rw[VZ,hU],
     (nV B bV bW U).1 hg⟩
 · rintro ⟨U',KM,hg⟩;refine ⟨U'.map bV.equivFun.toLinearMap,by rw[VZ,KM],?_⟩;rw[nV,Ho];exact hg
lemma x6 (B:V→ₗ[F] V→ₗ[F] W) (bV:Basis (Fin r1) F V) (bW:Basis (Fin r2) F W):gY (g4 B bV bW) ⊤↔ju B ⊤:=by rw[nV,Submodule.map_top,Rz]
end Transport
end OMA.SimsLite.Alt2
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section jM
variable {p:ℕ} {H:Type u} [Group H]
abbrev kS (p:ℕ) (H:Type u) [Group H] (K:Subgroup H):Subgroup (Abelianization H):=K.map ZH⊔(powMonoidHom p:Abelianization H→*Abelianization H).range
abbrev jM (p:ℕ) (H:Type u) [Group H] (K:Subgroup H):Type u:=Abelianization H⧸kS p H K
def Bp (p:ℕ) (H:Type u) [Group H] (K:Subgroup H):H→*jM p H K:=(ZG (kS p H K)).comp ZH
lemma j9 (K:Subgroup H):Zt (Bp p H K):=by intro x;obtain ⟨a,rfl⟩:=Z1 x;obtain ⟨g,hg⟩:=Z1 (a:H⧸commutator H);refine ⟨g,?_⟩;rw[← hg];rfl
lemma abQ (K:Subgroup H) (x:jM p H K):x^p=1:=by obtain ⟨a,rfl⟩:=Z1 x;rw[← VE,Yc];exact ZO (Uj.mpr ⟨a,rfl⟩)
lemma Cw {K:Subgroup H} (h1:commutator H≤K) (h2:∀ g:H,g^p∈K):(Bp p H K).ker=K:=by have cT:(powMonoidHom p:Abelianization H→*Abelianization H).range≤K.map ZH:=(by rintro _ ⟨a,rfl⟩;obtain ⟨g,hg⟩:=Z1 (a:H⧸commutator H);refine Zp.mpr ⟨g^p,h2 g,?_⟩;rw[map_pow];rw[← hg];rfl);have hK:kS p H K=K.map ZH:=sup_eq_left.mpr cT;rw[Bp, ← Rw,Yd,hK,UK,X4,sup_eq_left.mpr h1]
lemma J5 {K:Subgroup H} (h1:commutator H≤K) (h2:∀ g:H,g^p∈K):ZB (jM p H K)=K.index:=by have e:=YA (Xt (Bp p H K) (j9 K)).toEquiv;rw[Cw h1 h2]at e;exact e.symm
variable [hp:Fact p.Prime]
lemma Q6 (K:Subgroup H) (x:Additive (jM p H K)):p•x =0:=by show ZC (ZK x^p)=ZC 1;rw[abQ]
instance adz (K:Subgroup H):Module (ZMod p) (Additive (jM p H K)):=
  letI:NeZero p:=⟨hp.out.ne_zero⟩
  Vh (Q6 K)
lemma jC (K:Subgroup H) (c:ZMod p) (x:Additive (jM p H K)):c•x = c.val•x:=by
 have:NeZero p:=⟨hp.out.ne_zero⟩;conv_lhs=>rw[← PZ c]
 exact Ue (ZMod p) c.val x
lemma jo [Finite H] (K:Subgroup H):ZB (jM p H K)=p^WV (ZMod p) (Additive (jM p H K)):=by have:Finite (jM p H K):=Zl _ (j9 K);have:Finite (Additive (jM p H K)):=inferInstance;have:Module.Free (ZMod p) (Additive (jM p H K)):=Tv (ZMod p) (Additive (jM p H K));have:Yy (ZMod p) (Additive (jM p H K)):=inferInstance;have h:=YO (K:=ZMod p) (V:=Additive (jM p H K));rw[Xc]at h;exact h
end jM
section Frame0
variable (p:ℕ) (G:Type u) [Group G]
abbrev VQ:Type u:=jM p G (cD p G)
abbrev WQ:Type u:=jM p (lcs G 1) ((pN p G).subgroupOf (lcs G 1))
def cE:G→*VQ p G:=Bp p G (cD p G)
def jB:lcs G 1→*WQ p G:=Bp p (lcs G 1) ((pN p G).subgroupOf (lcs G 1))
def cw {G:Type u} [Group G] (g h:G):lcs G 1:=⟨⁅g,h⁆,cI g h⟩
variable {p G}
lemma cV:Zt (cE p G):=j9 _
lemma lX:Zt (jB p G):=j9 _
lemma oA:commutator G≤ cD p G:=YB
lemma lU:commutator (lcs G 1)≤(pN p G).subgroupOf (lcs G 1):=by
 rw[Wb,YD];intro a _ b _;rw[ZU]
 show ⁅(a:G),(b:G)⁆∈pN p G
 exact ew p (a9 (n:=1) a.2 (b:G))
lemma lW (g:lcs G 1):g^p∈(pN p G).subgroupOf (lcs G 1):=by rw[ZU];have e:((g^p:lcs G 1):G)=(g:G)^p:=map_pow (lcs G 1).subtype g p;rw[e];exact ZO (ZD ⟨g,rfl⟩)
lemma EU:(cE p G).ker= cD p G:=Cw oA (gP p)
lemma EH:(jB p G).ker=(pN p G).subgroupOf (lcs G 1):=Cw lU lW
lemma wA {g g':G}:cE p G g= cE p G g'↔g*g'⁻¹∈cD p G:=by rw[← RA, ← WA, ← YN, ← Zn,EU]
lemma Ed {a b:lcs G 1} (h:(a:G)*(b:G)⁻¹∈pN p G):jB p G a=jB p G b:=by have hk:a*b⁻¹∈(jB p G).ker :=(by rw[EH,ZU];exact h);rw[Zn,YN,WA,RA]at hk;exact hk
lemma qv {a:lcs G 1} (h:(a:G)∈pN p G):jB p G a=1:=by rw[← Zn,EH,ZU];exact h
lemma yD:ZB (VQ p G)=(cD p G).index:=J5 oA (gP p)
lemma y7:ZB (WQ p G)=((pN p G).subgroupOf (lcs G 1)).index:=J5 lU lW
noncomputable def oW (v:VQ p G):G:=Function.surjInv cV v
lemma yI (v:VQ p G):cE p G (oW v)=v:=Function.surjInv_eq cV v
noncomputable def lR (v w:VQ p G):WQ p G:=jB p G (cw (oW v) (oW w))
lemma o4 (g h:G):lR (cE p G g) (cE p G h)=jB p G (cw g h):=by show jB p G (cw (oW (cE p G g)) (oW (cE p G h)))=jB p G (cw g h);apply Ed;have hg:oW (cE p G g)*g⁻¹∈cD p G:=wA.mp (yI _);have hh:oW (cE p G h)*h⁻¹∈cD p G:=wA.mp (yI _);have e1:=xG p g (oW (cE p G g)) (oW (cE p G h)) hg;have e2:=FI p g h (oW (cE p G h)) hh;have e3:=Yz _ e1 e2;rw[Uq,inv_mul_cancel_left]at e3;exact e3
lemma M8 (v v' w:VQ p G):lR (v*v') w=lR v w*lR v' w:=by obtain ⟨g,rfl⟩:= cV v;obtain ⟨g',rfl⟩:= cV v';obtain ⟨h,rfl⟩:= cV w;have e:cE p G g*cE p G g'= cE p G (g*g'):=(YN _ _ _).symm;rw[e,o4,o4,o4, ← YN];apply Ed;exact Fz p g g' h
lemma Lg (v w w':VQ p G):lR v (w*w')=lR v w*lR v w':=by obtain ⟨g,rfl⟩:= cV v;obtain ⟨h,rfl⟩:= cV w;obtain ⟨h',rfl⟩:= cV w';have e:cE p G h*cE p G h'= cE p G (h*h'):=(YN _ _ _).symm;rw[e,o4,o4,o4, ← YN];apply Ed;exact Ep p g h h'
lemma abm (v:VQ p G):lR v v=1:=by obtain ⟨g,rfl⟩:= cV v;have e:cw g g=1:=Zm (commutatorElement_self g);rw[o4,e,WO]
lemma N6:ZA (ZF (λvw:VQ p G×VQ p G=>lR vw.1 vw.2))=⊤:=by
  have h1:ZA (ZF (λxy:G×G=> ⁅xy.1,xy.2⁆))≤
      ((ZA (ZF (λvw:VQ p G×VQ p G=>lR vw.1 vw.2))).comap
        (jB p G)).map (lcs G 1).subtype:=by
    rw[ZE]
    rintro _ ⟨⟨x,y⟩,rfl⟩
    refine Zp.mpr ⟨cw x y,?_,rfl⟩
    rw[Ze, ← o4]
    exact ZD ⟨(cE p G x,cE p G y),rfl⟩
  have h2:pN p G≤
      ((ZA (ZF (λvw:VQ p G×VQ p G=>lR vw.1 vw.2))).comap
        (jB p G)).map (lcs G 1).subtype:=by
    intro n hn
    refine Zp.mpr ⟨⟨n,k6 p hn⟩,?_,rfl⟩
    rw[Ze,qv (a:=⟨n,k6 p hn⟩) hn]
    exact Yn _
  have h3:=(M7 (G:=G) p).trans (sup_le h1 h2);rw[Yo];intro w _;obtain ⟨a,rfl⟩:=lX w;obtain ⟨b,hb,hba⟩:=Zp.mp (h3 a.2);have e:b=a:=Zm hba;rw[← e];exact hb
section Lin
variable [hp:Fact p.Prime]
noncomputable def l7 (v w:Additive (VQ p G)):Additive (WQ p G):=ZC (lR (ZK v) (ZK w))
lemma yT (v v' w:Additive (VQ p G)):l7 (v+v') w=l7 v w+l7 v' w:=by show ZC (lR (ZK v*ZK v') (ZK w))=ZC (lR (ZK v) (ZK w)*lR (ZK v') (ZK w));rw[M8]
lemma xT (v w w':Additive (VQ p G)):l7 v (w+w')=l7 v w+l7 v w':=by show ZC (lR (ZK v) (ZK w*ZK w'))=ZC (lR (ZK v) (ZK w)*lR (ZK v) (ZK w'));rw[Lg]
lemma Ih (c:ZMod p) (v w:Additive (VQ p G)):l7 (c•v) w= c•l7 v w:=by rw[jC,jC];exact map_nsmul (R4 (λv=>l7 v w) (λa b=>yT a b w)) c.val v
lemma Fj (c:ZMod p) (v w:Additive (VQ p G)):l7 v (c•w)= c•l7 v w:=by rw[jC,jC];exact map_nsmul (R4 (λw=>l7 v w) (λa b=>xT v a b)) c.val w
noncomputable def b9:Additive (VQ p G)→ₗ[ZMod p] Additive (VQ p G)→ₗ[ZMod p] Additive (WQ p G):= OO (ZMod p) l7 yT Ih xT Fj
lemma Dt (v w:Additive (VQ p G)):b9 v w=ZC (lR (ZK v) (ZK w)):=rfl
lemma t7 (g h:G):
    b9 (ZC (cE p G g)) (ZC (cE p G h))=
      ZC (jB p G (cw g h)):=by
 rw[Dt]
 exact congrArg ZC (o4 g h)
lemma Gz (v:Additive (VQ p G)):b9 v v=0:=by rw[Dt,abm];rfl
lemma QP:
    ZT (ZMod p)
      (ZF (λvw:Additive (VQ p G)×Additive (VQ p G)=>b9 vw.1 vw.2))=⊤:=by
  let T:Submodule (ZMod p) (Additive (WQ p G)):=ZT (ZMod p) (ZF (λvw:Additive (VQ p G)×Additive (VQ p G)=>b9 vw.1 vw.2))
  let K :Subgroup (WQ p G):=
    { carrier :={w | ZC w∈T}
      mul_mem':=λ{a b} ha hb=>by have v6:ZC a∈T:=ha;have Ju:ZC b∈T:=hb;exact PN T v6 Ju
      one_mem':=by have h0:(0:Additive (WQ p G))∈T:=X9 T;exact h0
      inv_mem':=λ{a} ha=>by
        have v6:ZC a∈T:=ha;have h1: - ZC a∈T:=PO T v6
        exact h1 }
  have cT:ZA (ZF (λvw:VQ p G×VQ p G=>lR vw.1 vw.2))≤K:=by rw[ZE];rintro _ ⟨⟨v,w⟩,rfl⟩;show ZC (lR v w)∈ZT (ZMod p) (ZF (λvw:Additive (VQ p G)×Additive (VQ p G)=>b9 vw.1 vw.2));exact Z6 ⟨(ZC v,ZC w),rfl⟩
  rw[Yo]
  intro x _
  have hx:ZK x∈K:= cT (by rw[N6]; exact ZQ _)
  exact hx
noncomputable def r2 (p:ℕ) [Fact p.Prime] (G:Type u) [Group G]:ℕ:=WV (ZMod p) (Additive (WQ p G))
end Lin
end Frame0
section Frame
variable {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Group G] [Finite G]
lemma g6 {a b:ℕ} (hp2:2≤p) (h:p^a≤p^b):a≤b:=by by_contra hc;push_neg at hc;have h1:p^(b+1)≤p^a:=Zq (by omega) hc;have h2:0<p^b:=Xj (RB _ (by omega));rw[X8]at h1;nlinarith
lemma Bc (hG:IsPGroup p G):ZB (VQ p G)=p^ZP G:=by rw[yD];exact o3 hG
lemma Md (hG:IsPGroup p G):WV (ZMod p) (Additive (VQ p G))=ZP G:=by have h1:=jo (p:=p) (cD p G);rw[Bc hG]at h1;exact (Zj hp.out.two_le h1).symm
lemma abO:ZB (WQ p G)=p^r2 p G:=jo _
lemma y4:ZB (lcs G 1)=ZB (pN p G)*p^r2 p G:=by have h1:=Zr ((pN p G).subgroupOf (lcs G 1));have h2:=YA (XO (k6 (G:=G) p)).toEquiv;have h3:((pN p G).subgroupOf (lcs G 1)).index =p^r2 p G:=(by rw[← abO (p:=p) (G:=G)];exact y7.symm);rw[h3,h2]at h1;exact h1.symm
lemma Dh:
    (cD p (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))).comap
      (ZG ((lcs G 2).subgroupOf (lcs G 1)))=(pN p G).subgroupOf (lcs G 1):=by
 have hKN:(lcs G 2).subgroupOf (lcs G 1)≤(pN p G).subgroupOf (lcs G 1):=by intro a ha;rw[ZU]at ha⊢;exact ew p ha
 apply le_antisymm
 · have h1:cD p (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))≤
       ((pN p G).subgroupOf (lcs G 1)).map
         (ZG ((lcs G 2).subgroupOf (lcs G 1))):=by
     refine sup_le ?_ ?_
     · rw[ZE];rintro _ ⟨q,rfl⟩;obtain ⟨a,rfl⟩:=YP ((lcs G 2).subgroupOf (lcs G 1)) q;exact Zp.mpr ⟨a^p,lW a,map_pow _ a p⟩
     · rw[Wb,YD];intro q1 _ q2 _;obtain ⟨a,rfl⟩:=YP ((lcs G 2).subgroupOf (lcs G 1)) q1;obtain ⟨b,rfl⟩:=YP ((lcs G 2).subgroupOf (lcs G 1)) q2;refine Zp.mpr ⟨⁅a,b⁆,?_,Yf _ a b⟩;exact lU (Zu (ZQ a) (ZQ b))
   refine (Subgroup.comap_mono h1).trans ?_;rw[UK,Yd];exact sup_le YJ hKN
 · intro a ha;rw[ZU]at ha;have h2:pN p G≤((cD p (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))).comap (ZG ((lcs G 2).subgroupOf (lcs G 1)))).map (lcs G 1).subtype:=(by refine sup_le ?_ ?_;(· intro n hn;have hn1:n∈lcs G 1:=bC (by norm_num) hn;refine Zp.mpr ⟨⟨n,hn1⟩,?_,rfl⟩;rw[Ze];have e:ZG ((lcs G 2).subgroupOf (lcs G 1)) ⟨n,hn1⟩=1:=(by rw[Yh,Yc,ZU];exact hn);rw[e];exact Yn _);· rw[ZE];rintro _ ⟨g,rfl⟩;refine Zp.mpr ⟨g^p,?_,map_pow (lcs G 1).subtype g p⟩;rw[Ze,map_pow];exact gP p _);obtain ⟨b,hb,hba⟩:=Zp.mp (h2 ha);have e:b=a:=Zm hba;rw[← e];exact hb
lemma nQ (hG:IsPGroup p G):ZP (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))=r2 p G:=by have hQ:IsPGroup p (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1)):=(hG.to_subgroup (lcs G 1)).to_quotient _;have h1:(cD p (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))).index =p^ZP (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1)):= o3 hQ;have h2:((pN p G).subgroupOf (lcs G 1)).index =p^r2 p G:=(by rw[← y7,abO]);rw[← Dh,Wz _ (YP _),h1]at h2;exact Zj hp.out.two_le h2
lemma abt (hG:IsPGroup p G):lcs G 1≤frattini G:=by rw[eD hG, ← dE (G:=G)];exact YB
lemma Qd (hG:IsPGroup p G) (H:Subgroup G):lcs G 1≤⁅H,H⁆⊔pN p G↔⁅H,H⁆⊔lcs G 2=lcs G 1:=by
 have Nm:⁅H,H⁆≤lcs G 1:=XI le_top le_top
 have h21:lcs G 2≤lcs G 1:=bC (by norm_num);constructor;· intro h;refine le_antisymm (sup_le Nm h21) ?_;have hP:IsPGroup p (lcs G 1):=hG.to_subgroup (lcs G 1);have hS:lcs G 1≤((⁅H,H⁆⊔lcs G 2).subgroupOf (lcs G 1)⊔frattini (lcs G 1)).map (lcs G 1).subtype:=(by rw[eD hP];refine h.trans (sup_le ?_ (sup_le ?_ ?_));(· intro x hx;refine Zp.mpr ⟨⟨x,Nm hx⟩,ZL ?_,rfl⟩;rw[ZU];exact ZL hx);(· intro x hx;refine Zp.mpr ⟨⟨x,h21 hx⟩,ZL ?_,rfl⟩;rw[ZU];exact ZO hx);· rw[ZE];rintro _ ⟨g,rfl⟩;exact Zp.mpr ⟨g^p,ZO (gP p g),map_pow (lcs G 1).subtype g p⟩);have hL:(⁅H,H⁆⊔lcs G 2).subgroupOf (lcs G 1)⊔frattini (lcs G 1)=⊤:=(by rw[Yo];intro a _;obtain ⟨b,hb,hba⟩:=Zp.mp (hS a.2);have e:b=a:=Zm hba;rw[← e];exact hb);have hLt:(⁅H,H⁆⊔lcs G 2).subgroupOf (lcs G 1)=⊤:=(by have h3:=e8 (s:=(((⁅H,H⁆⊔lcs G 2).subgroupOf (lcs G 1):Subgroup (lcs G 1)):Set (lcs G 1))) (by rw[Ur]; exact hL);rwa[Ur]at h3);intro x hx;have cQ:(⟨x,hx⟩:lcs G 1)∈(⁅H,H⁆⊔lcs G 2).subgroupOf (lcs G 1):=(by rw[hLt];exact ZQ _);exact ZU.mp cQ
 · intro h
   calc lcs G 1=⁅H,H⁆⊔lcs G 2:=h.symm
     _≤⁅H,H⁆⊔pN p G:=Sa (ew p) _
lemma D5 (T:Finset G):∃ x:ℕ→G,x '' ZJ T.card=(T:Set G):=by refine ⟨λi=>if h:i<T.card then ((T.equivFin.symm ⟨i,h⟩:T):G) else 1,?_⟩;ext y;constructor;(· rintro ⟨i,hi,rfl⟩;have gI:i<T.card:=hi;dsimp only;rw[dif_pos gI];exact (T.equivFin.symm ⟨i,gI⟩).2);· intro hy;have hj:=(T.equivFin ⟨y,hy⟩).2;refine ⟨(T.equivFin ⟨y,hy⟩:ℕ),hj,?_⟩;dsimp only;rw[dif_pos hj,Fin.eta,UQ]
lemma nT (H:Subgroup G):∃ x:ℕ→G,ZA (x '' ZJ (ZP H))=H:=by
 classical
 obtain ⟨T,JH,hTg⟩:=S5 H;have c_:(T.image Y4).card=ZP H:=(by rw[XK T Subtype.val_injective,JH]);obtain ⟨x,hx⟩:=D5 (T.image Y4);refine ⟨x,?_⟩;rw[← c_,hx];apply le_antisymm;(· rw[ZE];intro y hy;obtain ⟨z, -,rfl⟩:=X6.mp hy;exact z.2);· intro h hh;have h1:ZA (T:Set H)≤(ZA ((T.image Y4:Finset G):Set G)).comap H.subtype:=(by rw[ZE];intro z hz;exact ZD (Yx.mpr (UB Y4 hz)));have h2:(⟨h,hh⟩:H)∈ZA (T:Set H):=(by rw[hTg];exact ZQ _);exact h1 h2
lemma wn (v:ℕ→G) (t:ℕ):ZP (ZA (v '' ZJ t))≤t:=by
 classical
 have e:v '' ZJ t=(((ZR t).image v:Finset G):Set G):=(by rw[SM,Finset.coe_range]);rw[PL (congrArg ZA e)];exact (Subgroup.rank_closure_finset_le_card _).trans (Uv.trans (Xo t).le)
noncomputable def s1 (p:ℕ) (G:Type u) [Group G]:ℕ:=Yj p (lcs G 1).index
noncomputable def kG (p:ℕ) (G:Type u) [Group G] [Finite G]:ℕ:=s1 p G - ZP G
lemma o8 (hG:IsPGroup p G):(lcs G 1).index =p^s1 p G:=by obtain ⟨n,hn⟩:=IsPGroup.iff_card.mp hG;have hd:(lcs G 1).index∣p^n:=(by rw[← hn];exact Subgroup.index_dvd_card (lcs G 1));obtain ⟨k, -,hk⟩:=(Yw hp.out).mp hd;rw[s1,hk,Nat.log_pow hp.out.one_lt]
lemma aar (hG:IsPGroup p G):ZP G≤ s1 p G:=by have hd:(frattini G).index∣(lcs G 1).index:=Subgroup.index_dvd_of_le (abt hG);have hi:(frattini G).index =p^ZP G:=lw hG;rw[hi,o8 hG]at hd;exact g6 hp.out.two_le (Nat.le_of_dvd (Xj (RB _ hp.out.ne_zero)) hd)
lemma qz (hG:IsPGroup p G):(lcs G 1).index =p^(ZP G+kG p G):=by rw[o8 hG,kG,VL (aar hG)]
end Frame
end OMA.SimsLite
namespace OMA.SimsLite.Alt2
open Module
universe u
section Bridge
variable {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Group G]
def Nz (H:Subgroup G):AddSubgroup (Additive (VQ p G)) where
  carrier :={x | ∃ h∈H,ZC (cE p G h)=x}
  add_mem':=by rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩;exact ⟨a*b,H.mul_mem ha hb,by rw[YN]; rfl⟩
  zero_mem':=⟨1,H.one_mem,by rw[WO]; rfl⟩
  neg_mem':=by rintro _ ⟨a,ha,rfl⟩;exact ⟨a⁻¹,H.inv_mem ha,by rw[WA]; rfl⟩
def aby (K:Subgroup G):AddSubgroup (Additive (WQ p G)) where
  carrier :={w | ∃ a:lcs G 1,(a:G)∈K∧ZC (jB p G a)=w}
  add_mem':=by rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩;exact ⟨a*b,K.mul_mem ha hb,by rw[YN]; rfl⟩
  zero_mem':=⟨1,K.one_mem,by rw[WO]; rfl⟩
  neg_mem':=by rintro _ ⟨a,ha,rfl⟩;exact ⟨a⁻¹,K.inv_mem ha,by rw[WA]; rfl⟩
def aco (U:Submodule (ZMod p) (Additive (VQ p G))):Subgroup G where
  carrier :={g | ZC (cE p G g)∈U}
  mul_mem':=by intro a b ha hb;show ZC (cE p G (a*b))∈U;rw[YN];exact U.add_mem ha hb
  one_mem':=by show ZC (cE p G 1)∈U;rw[WO];exact U.zero_mem
  inv_mem':=by intro a ha;show ZC (cE p G a⁻¹)∈U;rw[WA];exact U.neg_mem ha
def afA (S:Submodule (ZMod p) (Additive (WQ p G))):Subgroup G where
  carrier :={g | ∃ hg:g∈lcs G 1,ZC (jB p G ⟨g,hg⟩)∈S}
  mul_mem':=by rintro a b ⟨ha,hSa⟩ ⟨hb,hSb⟩;refine ⟨(lcs G 1).mul_mem ha hb,?_⟩;show ZC (jB p G (⟨a,ha⟩*⟨b,hb⟩))∈S;rw[YN];exact S.add_mem hSa hSb
  one_mem':=by refine ⟨(lcs G 1).one_mem,?_⟩;show ZC (jB p G 1)∈S;rw[WO];exact S.zero_mem
  inv_mem':=by rintro a ⟨ha,hSa⟩;refine ⟨(lcs G 1).inv_mem ha,?_⟩;show ZC (jB p G (⟨a,ha⟩⁻¹))∈S;rw[WA];exact S.neg_mem hSa
lemma yP {k:ℕ} (u:Fin k→G)
    (dC:lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔lcs G 2):
    ju (b9 (p:=p) (G:=G))
      (ZT (ZMod p) (ZF (λi=>ZC (cE p G (u i))))):=by
  set U:=ZT (ZMod p) (ZF (λi=>ZC (cE p G (u i))))
  set S:=ZT (ZMod p) {w | ∃ x∈U,∃ y∈U,w=b9 (p:=p) (G:=G) x y}
  have hHU:ZA (ZF u)≤aco U:=by rw[ZE];rintro _ ⟨i,rfl⟩;exact Z6 ⟨i,rfl⟩
  have cT:⁅ZA (ZF u),ZA (ZF u)⁆⊔lcs G 2≤afA S:=by refine sup_le ?_ ?_;(· rw[YD];intro g hg h hh;refine ⟨cI g h,?_⟩;show ZC (jB p G (cw g h))∈S;rw[← t7];exact Z6 ⟨ZC (cE p G g),hHU hg,ZC (cE p G h),hHU hh,rfl⟩);· intro g hg;have hg1:g∈lcs G 1:=(ew p).trans (k6 p) hg;refine ⟨hg1,?_⟩;rw[qv (a:=⟨g,hg1⟩) (ew p hg)];exact S.zero_mem
  show S=⊤
  rw[Yo]
  intro w _
  obtain ⟨a,ha⟩:=lX (p:=p) (G:=G) (ZK w)
  obtain ⟨h,hS⟩:= cT (dC a.2)
  have e:w=ZC (jB p G a):=by rw[ha];rfl
  rw[e]
  exact hS
lemma zY [Finite G] (hG:IsPGroup p G) {d:ℕ} (v:Fin d→ Additive (VQ p G)) (hU:ju (b9 (p:=p) (G:=G)) (ZT (ZMod p) (ZF v))):bD G≤d:=by
 set U:=ZT (ZMod p) (ZF v);set x:Fin d→G:=(λi=>oW (ZK (v i)));set H:=ZA (ZF x)
 set K:=⁅H,H⁆⊔pN p G
 have hUP:U≤Tx p (Nz (p:=p) H):=(by rw[YQ];rintro _ ⟨i,rfl⟩;refine ⟨x i,ZD ⟨i,rfl⟩,?_⟩;show ZC (cE p G (oW (ZK (v i))))=v i;rw[yI];rfl);have hT:(⊤:Submodule (ZMod p) (Additive (WQ p G)))≤Tx p (aby (p:=p) K):=(by unfold ju at hU;rw[← hU,YQ];rintro _ ⟨a,ha,b,hb,rfl⟩;have v6:a∈Nz (p:=p) H:=hUP ha;have Ju:b∈Nz (p:=p) H:=hUP hb;obtain ⟨g,hg,rfl⟩:=v6;obtain ⟨h,hh,rfl⟩:=Ju;exact ⟨cw g h,ZL (Zu hg hh),(t7 g h).symm⟩);have dC:lcs G 1≤K:=(by intro g hg;have hw:ZC (jB p G ⟨g,hg⟩)∈aby (p:=p) K:=hT XD;obtain ⟨a,haK,heq⟩:=hw;have aeB:jB p G a=jB p G ⟨g,hg⟩:= congrArg ZK heq;have hk:(⟨g,hg⟩*a⁻¹:lcs G 1)∈(jB p G).ker :=(by rw[Zn,YN,WA, ← aeB,mul_inv_cancel]);rw[EH,ZU]at hk;have kW:g*(a:G)⁻¹∈pN p G:=hk;have e:g=g*(a:G)⁻¹*a:=(by group);rw[e];exact K.mul_mem (ZO kW) haK);apply Wj;exact ⟨x,((Qd hG H).1 dC).ge⟩
lemma t6:ju (b9 (p:=p) (G:=G)) ⊤:=by
 have e :ZF (λvw:Additive (VQ p G)×Additive (VQ p G)=>b9 vw.1 vw.2)=
     {w | ∃ x∈(⊤:Submodule (ZMod p) (Additive (VQ p G))),
       ∃ y∈(⊤:Submodule (ZMod p) (Additive (VQ p G))),w=b9 (p:=p) (G:=G) x y}:=by
   ext w
   constructor
   · rintro ⟨⟨x,y⟩,rfl⟩;exact ⟨x,XD,y,XD,rfl⟩
   · rintro ⟨x, -,y, -,rfl⟩;exact ⟨(x,y),rfl⟩
 have h:=QP (p:=p) (G:=G);rw[e]at h;exact h
lemma LL [Finite G] (U:Submodule (ZMod p) (Additive (VQ p G))):∃ v:Fin (finrank (ZMod p) U)→ Additive (VQ p G),ZT (ZMod p) (ZF v)=U:=by have:Finite (VQ p G):=Zl _ cV;have:Finite (Additive (VQ p G)):=inferInstance;have:Finite U:=inferInstance;have:Yy (ZMod p) U:=inferInstance;let B:=Wa (ZMod p) U rfl;refine ⟨λi=> (B i:Additive (VQ p G)),?_⟩;have h:= congrArg (OM U.subtype) B.span_eq;rw[PI,Se, ← Wi]at h;exact h
lemma wT [Finite G] (hG:IsPGroup p G):yQ (b9 (p:=p) (G:=G))=bD G:=by
 apply le_antisymm
 · have dY:{k | ∃ u:Fin k→G,
       lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔
         lcs G 2}.Nonempty:=by
     let e:Fin (ZB G)→G:=(WI G).symm
     have he:ZF e=Rh:=TJ _
     refine ⟨ZB G,e,?_⟩
     rw[he,WJ]
     exact Wr
   obtain ⟨u,hu⟩:=Ww dY;have hg:=yP (p:=p) u hu;have h1:yQ (b9 (p:=p) (G:=G))≤finrank (ZMod p) (ZT (ZMod p) (ZF (λi=>ZC (cE p G (u i))))):=Wj ⟨_,rfl,hg⟩;have h2:finrank (ZMod p) (ZT (ZMod p) (ZF (λi=>ZC (cE p G (u i)))))≤Zy (Fin (bD G)):= finrank_range_le_card (λi=>ZC (cE p G (u i)));rw[Z3]at h2;exact h1.trans h2
 · have qA:ju (b9 (p:=p) (G:=G)) ⊤:=t6
   have dY:{d | ∃ U:Submodule (ZMod p) (Additive (VQ p G)),finrank (ZMod p) U=d∧
       ju (b9 (p:=p) (G:=G)) U}.Nonempty:=⟨_,⊤,rfl,qA⟩
   obtain ⟨U,hU,hg⟩:=Ww dY;obtain ⟨v,hv⟩:=LL (p:=p) U;rw[← hv]at hg;have:=zY hG v hg;exact this.trans hU.le
lemma s5 [Finite G] (hG:IsPGroup p G) {r1 r2:ℕ}
    (bV:Basis (Fin r1) (ZMod p) (Additive (VQ p G)))
    (bW:Basis (Fin r2) (ZMod p) (Additive (WQ p G))):
    (∀ k,kO (g4 (b9 (p:=p) (G:=G)) bV bW k))∧
      gY (g4 (b9 (p:=p) (G:=G)) bV bW) ⊤∧
      kR (g4 (b9 (p:=p) (G:=G)) bV bW)=bD G:=by
 refine ⟨Lb _ (λx =>Gz (p:=p) (G:=G) x) bV bW,?_,?_⟩
 · rw[x6];exact t6
 · rw[Kp,wT hG]
lemma AR [Finite G] (hG:IsPGroup p G):
    ∃ β:Fin (r2 p G)→Matrix (Fin (ZP G)) (Fin (ZP G)) (ZMod p),
      (∀ k,kO (β k))∧gY β ⊤∧kR β=bD G:=by
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yy (ZMod p) (Additive (VQ p G)):=inferInstance
 have:Finite (WQ p G):=Zl _ lX
 have:Finite (Additive (WQ p G)):=inferInstance
 have:Yy (ZMod p) (Additive (WQ p G)):=inferInstance
 let bV:=Wa (ZMod p) (Additive (VQ p G)) (Md (p:=p) (G:=G) hG)
 let bW:=Wa (ZMod p) (Additive (WQ p G)) (rfl:finrank (ZMod p) (Additive (WQ p G))=r2 p G)
 exact ⟨_,s5 hG bV bW⟩
lemma JE [Finite G] (hG:IsPGroup p G):bD G≤ r2 p G+1∧r2 p G≤(bD G).choose 2∧bD G≤ZP G:=by obtain ⟨β,hA,hg,hs⟩:=AR hG;refine ⟨?_,?_,?_⟩;(· rw[← hs];exact KW β hg);(· rw[← hs];exact A3 β hA hg);· rw[← hs];exact QN β hg
end Bridge
end OMA.SimsLite.Alt2
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section BrCount
lemma I9 {α β:Type*} [Finite β] (S:Set α) (f:α→β) (M:ℕ) (hM:∀ b,(S∩f ⁻¹' {b}).ncard≤M):S.ncard≤ZB β *M:=by
 classical
 have:=SF β;rcases S.finite_or_infinite with hS | hS
 · rw [Set.ncard_eq_toFinset_card S hS,W9 (f:= f) (t:=Za) (by intro x _; simp)]
   calc ∑ b:β,(hS.toFinset.filter (λa=>f a=b)).card≤∑ _b:β,M:=by
         refine Z7 λb _=>?_
         have h1:((hS.toFinset.filter (λa=>f a=b):Finset α):Set α)=S∩f ⁻¹' {b}:=by ext a;simp
         rw[← Xw,h1]
         exact hM b
     _=ZB β *M:=by simp
 · rw[hS.ncard];exact Z4 _
lemma jZ {α β:Type*} (S:Set α) (f:α→β) (M:ℕ) (hM:∀ b,(S∩f ⁻¹' {b}).ncard≤M):S.ncard≤(f '' S).ncard*M:=by
 classical
 rcases S.finite_or_infinite with hS | hS
 · rw [Set.ncard_eq_toFinset_card S hS,Finset.card_eq_sum_card_image f hS.toFinset];have qZ:(f '' S).ncard=(hS.toFinset.image f).card:=(by rw[← Xw,SM,Set.Finite.coe_toFinset]);rw[qZ]
   calc ∑ b∈hS.toFinset.image f,(hS.toFinset.filter (λa=>f a=b)).card
       ≤∑ _b∈hS.toFinset.image f,M:=by refine Z7 (λb _=>?_);have h1:((hS.toFinset.filter (λa=>f a=b):Finset α):Set α)=S∩f ⁻¹' {b}:=(by ext a;simp);rw[← Xw,h1];exact hM b
     _=(hS.toFinset.image f).card*M:=by simp
 · rw[hS.ncard];exact Z4 _
lemma jg {α β:Type*} [Finite β] (S:Set α) (f:α→β) (hf:WT f S):S.ncard≤ZB β:=by have h:=YL (t:=(Rh:Set β)) f (λ_ _=>Set.mem_univ _) hf;rwa[Set.ncard_univ]at h
lemma i8 {p a b:ℕ} (hp:1<p) (h:p^a≤p^b):a≤b:=by by_contra hc;push_neg at hc;have h1:p^(b+1)≤p^a:=Zq (by omega) hc;have h2:0<p^b:=Xj (RB _ (by omega));rw[X8]at h1;nlinarith
lemma vV {p n a c:ℕ} (hp:p.Prime) (ha:a∣p^n) (hc:c∣p^n) (hac:a∣c) (dY:a≠c):p*a≤ c:=by obtain ⟨i, -,rfl⟩:=(Yw hp).1 ha;obtain ⟨j, -,rfl⟩:=(Yw hp).1 hc;have hij:i≤j:=(WS hp.one_lt).1 hac;have aaU:i≠j:=(λh=>dY (by rw[h]));rw[← Vf];exact Zq hp.pos (by omega)
lemma Ld {M N:Type*} [Group M] [Group N] [Finite M] {p s b:ℕ} (hp:p.Prime) (f:M→*N) (hM:ZB M=p^s) (hb:p^b≤ZB f.range):ZB f.ker≤p^(s - b):=by have h1:ZB f.ker*ZB f.range=p^s:=(by have e:=YA (QuotientGroup.quotientKerEquivRange f).toEquiv;rw[← e, ← hM];exact Zr f.ker);obtain ⟨k, -,hk⟩:=(Yw hp).1 (⟨_,h1.symm⟩:ZB f.ker∣p^s);obtain ⟨j, -,hj⟩:=(Yw hp).1 (⟨ZB f.ker,by rw[mul_comm]; exact h1.symm⟩:ZB f.range∣p^s);rw[hk,hj, ← XX]at h1;have hkj:k+j=s:=Zj hp.two_le h1;rw[hj]at hb;have hbj:b≤j:=i8 hp.one_lt hb;rw[hk];exact Zq hp.pos (by omega)
end BrCount
section BrSub
variable {L:Type*} [CommGroup L]
lemma tK [Finite L] (H K:Subgroup L):ZB ↥(H⊔K)≤ZB H*ZB K:=by rw[← W3];refine YW (λq:H×K=> (⟨(q.1:L)*q.2,VO q.1.2 q.2.2⟩:↥(H⊔K))) ?_;rintro ⟨x,hx⟩;obtain ⟨y,hy,z,hz,rfl⟩:=P6.mp hx;exact ⟨(⟨y,hy⟩,⟨z,hz⟩),rfl⟩
end BrSub
section BrSubCount
lemma pZ {L:Type*} [Group L] [Finite L]:{H:Subgroup L | ZB H=1}.ncard≤1:=by
  have gG:{H:Subgroup L | ZB H=1}⊆{⊥}:=by intro H hH;exact Subgroup.eq_bot_of_card_eq H hH
  calc _≤({⊥}:Set (Subgroup L)).ncard:=YY gG (Set.finite_singleton _)
    _=1:= OP _
lemma pI {L:Type*} [Group L] [Finite L] {p e b:ℕ} (hp:p.Prime) (hL:ZB L=p^e) (hb:e<b):{H:Subgroup L | ZB H=p^b}.ncard=0:=by have he:{H:Subgroup L | ZB H=p^b}= ∅ :=(by ext H;simp only[UO,UN,iff_false];intro hH;have h:=YI H;rw[hH,hL]at h;have:=(WS hp.one_lt).1 h;omega);rw[he,XH]
lemma BV {p:ℕ} (hp:p.Prime) (e:ℕ):
    ∀ (L:Type u) [CommGroup L] [Finite L],ZB L=p^e→∀ b:ℕ,
      {H:Subgroup L | ZB H=p^b}.ncard≤p^(b*(e+1 - b)):=by
  haveI:=Fact.mk hp
  induction e with
  | zero=>
    intro L _ _ hL b
    rcases Ym b with rfl | hb
    · simpa using pZ (L:=L)
    · rw[pI hp hL hb];exact Z4 _
  | succ e ih=>
    intro L _ _ hL b
    rcases Ym b with rfl | Gh
    · simpa using pZ (L:=L)
    rcases XZ (e+1) b with hbe | hbe
    · rw[pI hp hL hbe];exact Z4 _
    obtain ⟨c,rfl⟩:∃ c,b= c+1:=⟨b - 1,by omega⟩
    obtain ⟨d,rfl⟩:∃ d,e= c+d:=⟨e - c,by omega⟩
    classical
    haveI:Finite (Subgroup L):=YM (λH:Subgroup L=> (H:Set L)) WR
    obtain ⟨M,hM⟩:=Sylow.exists_subgroup_card_pow_prime p
      (show p^(c+d)∣ZB L by rw[hL]; exact pow_dvd_pow p (Xb _))
    haveI:Finite (Subgroup M):=YM (λH:Subgroup M=> (H:Set M)) WR
    have hMi:M.index =p:=by have h:=Zr M;rw[hM,hL,X8]at h;exact Xp (Y8 hp.pos _) h
    have ad6:M≠⊤:=by intro h;rw[h,Subgroup.index_top]at hMi;exact hp.one_lt.ne hMi
    obtain ⟨t,htM⟩:∃ t,t∉M:=by by_contra dY;push_neg at dY;exact ad6 (Yo.2 λx _=>dY x)
    set S1:={H:Subgroup L | ZB H=p^(c+1)∧H≤M} with Qy
    set S2:={H:Subgroup L | ZB H=p^(c+1)∧¬ H≤M} with O8
    have ow:{H:Subgroup L | ZB H=p^(c+1)}=S1∪S2:=by ext H;simp only[Qy,O8,Set.mem_union,UO];tauto
    have h1:S1.ncard≤p^((c+1)*(c+d+1 - (c+1))):=by refine W0 ?_ (ih M hM (c+1));refine YL (λH=>H.subgroupOf M) ?_ ?_ (Zb _);(· rintro H ⟨hH,N9⟩;show ZB (H.subgroupOf M)=p^(c+1);rw[← hH];exact YA (XO N9).toEquiv);· rintro H ⟨-,N9⟩ H' ⟨-,afD⟩ he;have:=RH.1 he;rwa[inf_of_le_left N9,inf_of_le_left afD]at this
    have aag:∀ H∈S2,ZB ↥(M⊓H)=p^c:=by rintro H ⟨hH,N9⟩;have xg:M.relIndex H∣p:=hMi▸Subgroup.relIndex_dvd_index_of_normal (H:=M) (K:=H);have dY:M.relIndex H≠1:=(λh1=>N9 (Subgroup.relIndex_eq_one.1 h1));have nU:M.relIndex H=p:=((Nat.dvd_prime hp).1 xg).resolve_left dY;have l8:=Zr (M⊓H);have vX:=SX (inf_le_right:M⊓H≤H);rw[Subgroup.inf_relIndex_right (H:=M) (K:=H),nU]at vX;have hc3:=Zr H;rw[hH]at hc3;rw[← vX,hL]at l8;have hi:H.index≠0:=Te;have e1:(ZB ↥(M⊓H)*p)*H.index =(p^c*p)*H.index:=(by rw[← X8,hc3,hL, ← l8];ring);have e2:=YS (Xj hi) e1;exact YS hp.pos e2
    have n5:∀ H∈S2,∃ y,y∈H∧t⁻¹*y∈M:=by rintro H ⟨hH,N9⟩;have cT:M≤H⊔M:=YB;have dY:M≠H⊔M:=(λh=>N9 (Wr.trans h.symm.le));have ae0:ZB M≠ZB ↥(H⊔M):=(λh=>dY (Yb cT h.symm.le));have hp1:=vV hp (n:= c+d+1) (by rw[← hL]; exact YI _) (by rw[← hL]; exact YI _) (W2 cT) ae0;have qA:H⊔M=⊤:=(by refine Yb le_top ?_;rw[Yv,hL,X8, ← hM,mul_comm];exact hp1);have ht:t∈H⊔M:=(by rw[qA];exact ZQ t);obtain ⟨y,hy,z,hz,hyz⟩:=P6.1 ht;refine ⟨y,hy,?_⟩;have e:t⁻¹*y=z⁻¹:=(by rw[← hyz];group);rw[e];exact inv_mem hz
    let ch:Subgroup L→ L:=λH=>PS (λy=>y∈H∧t⁻¹*y∈M)
    have hch:∀ H∈S2,ch H∈H∧t⁻¹*ch H∈M:=λH hH=>RI (n5 H hH)
    let f:Subgroup L→ Subgroup M:=λH=> (M⊓H).subgroupOf M
    have oa:∀ a:Subgroup M,(S2∩f ⁻¹' {a}).ncard≤p^d:=by
     intro a;rcases (S2∩f ⁻¹' {a}).eq_empty_or_nonempty with (he | ⟨H0,hH0,aeH⟩);· rw[he,XH];exact Z4 _
     obtain ⟨K,hK⟩:∃ K:Subgroup L,K=M⊓H0:=⟨_,rfl⟩
     have hKc:ZB K=p^c:=(by rw[hK];exact aag H0 hH0);have hKM:K≤M:=(by rw[hK];exact inf_le_left);have hfK:∀ H∈S2∩f ⁻¹' {a},M⊓H=K:=(by rintro H ⟨-,hHa⟩;have e:f H= f H0:=(show f H=a from hHa).trans (show f H0=a from aeH).symm;have e2:=RH.1 e;rw[inf_of_le_left inf_le_left,inf_of_le_left inf_le_left]at e2;rw[hK];exact e2);have QE:ZB ↥(M.map (ZG K))=p^d:=(by have e:=Subgroup.relIndex_ker (K:=M) (f:=ZG K);rw[Yd]at e;have vX:=SX hKM;rw[e,hMi]at vX;have l8:=Zr K;rw[hKc, ← vX,hL]at l8;have h3:p^c*(ZB ↥(M.map (ZG K))*p)=p^c*(p^d*p):=(by rw[l8];ring);exact YS hp.pos (Xp (Y8 hp.pos c) h3));let Φ:Subgroup L→ L⧸K:=(λH=> ((t⁻¹*ch H:L):L⧸K));have o5:∀ H∈S2∩f ⁻¹' {a},Φ H∈((M.map (ZG K):Subgroup (L⧸K)):Set (L⧸K)):=by intro H hH;exact Zp.2 ⟨t⁻¹*ch H,(hch H hH.1).2,rfl⟩
     have eW:WT Φ (S2∩f ⁻¹' {a}):=by
      intro H hH H' hH' hΦ;obtain ⟨hy1, -⟩:=hch H hH.1;obtain ⟨ae9,afe⟩:=hch H' hH'.1;have adM:ZB H=p^(c+1):=hH.1.1;have aal:ZB H'=p^(c+1):=hH'.1.1;have hKH:K≤H:=(by rw[← hfK H hH];exact inf_le_right);have afq:K≤H':=(by rw[← hfK H' hH'];exact inf_le_right);have hq:(ch H)⁻¹*ch H'∈K:=(by have h0:=W5.1 hΦ;have e:(t⁻¹*ch H)⁻¹*(t⁻¹*ch H')=(ch H)⁻¹*ch H':=(by group);rwa[e]at h0);have hcH:ch H'∈H:=(by have e:ch H'= ch H*((ch H)⁻¹*ch H'):=(by group);rw[e];exact mul_mem hy1 (hKH hq));have aea:ch H'∉K:=by intro hc;have hcM:ch H'∈M:=hKM hc;apply htM;have e:t= ch H'*(t⁻¹*ch H')⁻¹:=(by group);rw[e];exact mul_mem hcM (inv_mem afe)
      obtain ⟨J,hJ⟩:∃ J:Subgroup L,J=K⊔YZ (ch H'):=⟨_,rfl⟩
      have hJH:J≤H:=(by rw[hJ];exact sup_le hKH (Ut.2 hcH));have aeS:J≤H':=(by rw[hJ];exact sup_le afq (Ut.2 ae9));have hKJ:K≤J:=(by rw[hJ];exact Wr);have afn:ZB K≠ZB J:=(by intro h;have h':=Yb hKJ h.symm.le;apply aea;rw[h',hJ];exact ZO (Xl _));have hpJ:=vV hp (n:= c+d+1) (by rw[← hL]; exact YI _) (by rw[← hL]; exact YI _) (W2 hKJ) afn;have afz:J=H':=(by refine Yb aeS ?_;rw[aal,X8, ← hKc,mul_comm];exact hpJ);have aeG:H'≤H:=(by rw[← afz];exact hJH);exact (Yb aeG (by rw[adM,aal])).symm
     calc (S2∩f ⁻¹' {a}).ncard
         ≤((M.map (ZG K):Subgroup (L⧸K)):Set (L⧸K)).ncard:=YL Φ o5 eW (Zb _)
       _=p^d:=by rw[← WB]; exact QE
    have qZ:(f '' S2).ncard≤p^(c*(c+d+1 - c)):=by refine W0 (YY ?_ (Zb _)) (ih M hM c);rintro _ ⟨H,hH,rfl⟩;show ZB ((M⊓H).subgroupOf M)=p^c;rw[← aag H hH];exact YA (XO inf_le_left).toEquiv
    have h2:S2.ncard≤(f '' S2).ncard*p^d:=jZ S2 f _ oa
    have e1:c+d+1 - (c+1)=d:=by omega
    have e2:c+d+1 - c=d+1:=by omega
    have e3:c+d+1+1 - (c+1)=d+1:=by omega
    rw[e1]at h1
    rw[e2]at qZ
    rw[e3,ow]
    calc (S1∪S2).ncard≤S1.ncard+S2.ncard:=SG _ _
      _≤p^((c+1)*d)+p^(c*(d+1))*p^d:=Nat.add_le_add h1 (h2.trans (Zi _ qZ))
      _≤p^(c*d+ c+d)+p^(c*d+ c+d):=by refine Nat.add_le_add (Zq hp.pos ?_) (VG ?_);(· rw[add_mul,W6];omega);· rw[← XX];congr 1<;>ring
      _=2*p^(c*d+ c+d):=by ring
      _≤p*p^(c*d+ c+d):=Zi _ hp.two_le
      _=p^((c+1)*(d+1)):=by rw[← Vf];congr 1;ring
end BrSubCount
section BrProp42
variable {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
lemma Dz {X:Type*} [Finite X] (T:Set X) (x0:X) (kT:x0∈T) (s:ℕ):{κ:Fin s→X | ∀ k,κ k∈T}.ncard≤T.ncard^s:=by
  classical
  let F:(Fin s→X)→(Fin s→T):=(λκ k=>if h:κ k∈T then ⟨κ k,h⟩ else ⟨x0,kT⟩);have eW:WT F {κ:Fin s→X | ∀ k,κ k∈T}:=by intro κ hκ κ' hκ' he;funext k;have CX:κ k∈T:=hκ k;have hk2:κ' k∈T:=hκ' k;have e:= congrArg Y4 (congrFun he k);have e1:((F κ k:T):X)=κ k:=(by show ((if h:κ k∈T then (⟨κ k,h⟩:T) else ⟨x0,kT⟩:T):X)=κ k;rw[dif_pos CX]);have e2:((F κ' k:T):X)=κ' k:=(by show ((if h:κ' k∈T then (⟨κ' k,h⟩:T) else ⟨x0,kT⟩:T):X)=κ' k;rw[dif_pos hk2]);rw[← e1, ← e2];exact e
  calc _≤ZB (Fin s→T):=jg _ F eW
    _=T.ncard^s:=by rw[Xx,Xv,WB]
lemma Bb [Finite L2] [Finite L3] {p s3 n b:ℕ} (hp:p.Prime) (jV:ZB L3=p^s3) (hb:b≤ s3) (y:Fin n→ L2) (hy:ZA (ZF y)=⊤):{φ:L2→*L3 | ZB φ.range≤p^b}.ncard≤p^(b*(n+s3+1 - b)):=by
  classical
  haveI:=Fact.mk hp;haveI:Finite (Subgroup L3):=YM (λH:Subgroup L3=> (H:Set L3)) WR;set S:={φ:L2→*L3 | ZB φ.range≤p^b} with aa5
  have hext:∀ φ∈S,∃ K:Subgroup L3,ZB K=p^b∧φ.range≤K:=by
   intro φ hφ;have hφ':ZB φ.range≤p^b:=hφ
   obtain ⟨k, -,hk⟩:=(Yw hp).1
     (show ZB φ.range∣p^s3 by rw[← jV]; exact YI _)
   rw[hk]at hφ';have hkb:k≤b:=i8 hp.one_lt hφ'
   exact Sylow.exists_subgroup_card_pow_prime_le p
     (show p^b∣ZB L3 by rw[jV]; exact pow_dvd_pow p hb) φ.range hk hkb
  let f:(L2→*L3)→ Subgroup L3:=(λφ=>PS (λK:Subgroup L3=>ZB K=p^b∧φ.range≤K));have hf:∀ φ∈S,ZB (f φ)=p^b∧φ.range≤f φ:=λφ hφ=>RI (hext φ hφ)
  have hM:∀ K:Subgroup L3,(S∩f ⁻¹' {K}).ncard≤(p^b)^n:=by
   intro K;rcases (S∩f ⁻¹' {K}).eq_empty_or_nonempty with (he | ⟨φ0,hφ0S,hφ0K⟩);· rw[he,XH];exact Z4 _
   · have hK:ZB K=p^b:=(by have h0:=(hf φ0 hφ0S).1;rwa[show f φ0=K from hφ0K]at h0);have cQ:∀ φ∈S∩f ⁻¹' {K},∀ i,φ (y i)∈K:=by rintro φ ⟨hφS,hφK⟩ i;have hφK':f φ=K:=hφK;rw[← hφK'];exact (hf φ hφS).2 ⟨y i,rfl⟩
     let F:(L2→*L3)→(Fin n→K):=λφ i=>
       if h:φ (y i)∈K then ⟨φ (y i),h⟩ else 1
     have eW:WT F (S∩f ⁻¹' {K}):=by intro φ hφ ψ hψ aeV;apply XU hy;rintro _ ⟨i,rfl⟩;have h1:= congrFun aeV i;have h2:((F φ i:K):L3)=φ (y i):=(by show ((if h:φ (y i)∈K then (⟨φ (y i),h⟩:K) else 1:K):L3)=φ (y i);rw[dif_pos (cQ φ hφ i)]);have h3:((F ψ i:K):L3)=ψ (y i):=(by show ((if h:ψ (y i)∈K then (⟨ψ (y i),h⟩:K) else 1:K):L3)=ψ (y i);rw[dif_pos (cQ ψ hψ i)]);rw[← h2, ← h3,h1]
     calc (S∩f ⁻¹' {K}).ncard≤ZB (Fin n→K):=jg _ F eW
       _=ZB K^n:=by rw[Xx,Xv]
       _=(p^b)^n:=by rw[hK]
  have qZ:(f '' S).ncard≤p^(b*(s3+1 - b)):=by refine W0 (YY ?_ (Zb _)) (BV hp s3 L3 jV b);rintro _ ⟨φ,hφ,rfl⟩;exact (hf φ hφ).1
  calc S.ncard≤(f '' S).ncard*(p^b)^n:=jZ S f _ hM
    _≤p^(b*(s3+1 - b))*(p^b)^n:=Zi _ qZ
    _ =p^(b*(n+s3+1 - b)):=by
      rw[← WP, ← XX];congr 1
      obtain ⟨d,rfl⟩:∃ d,s3=b+d:=⟨s3 - b,by omega⟩
      rw[show b+d+1 - b=d+1 by omega,show n+(b+d)+1 - b=n+d+1 by omega];ring
lemma abr [Finite L2] [Finite L3] {p s3 n b:ℕ} (hp:p.Prime)
    (jV:ZB L3=p^s3) (hb:b≤ s3) (y:Fin n→ L2)
    (hy:ZA (ZF y)=⊤) (s:ℕ):
    {κ :Fin s→(L2→*L3) | ∀ k,ZB (κ k).range≤p^b}.ncard≤
      p^(s*(b*(n+s3+1 - b))):=by
  haveI:Finite (L2→*L3):=YM (λf:L2→*L3=> (f:L2→ L3)) Y0
  have h1:(1:L2→*L3)∈{φ:L2→*L3 | ZB φ.range≤p^b}:=by show ZB (1:L2→*L3).range≤p^b;rw[MonoidHom.range_one,VA];exact Nat.one_le_pow _ _ hp.pos
  calc _ ≤{φ:L2→*L3 | ZB φ.range≤p^b}.ncard^s:=
        Dz {φ:L2→*L3 | ZB φ.range≤p^b} 1 h1 s
    _≤(p^(b*(n+s3+1 - b)))^s:=XT (Bb hp jV hb y hy) s
    _=p^(s*(b*(n+s3+1 - b))):=by rw[← WP,mul_comm]
end BrProp42
section BrBracket
variable {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
abbrev g9 (β:L1→*L1→*L2):Prop:=∀ x,β x x =1
abbrev f7 (β1:L1→*L1→*L2) (β2:L2→*L1→*L3):Prop:=∀ x y z,β2 (β1 x y) z*β2 (β1 y z) x*β2 (β1 z x) y=1
lemma iQ {β:L1→*L1→*L2} (hA:g9 β) (x y:L1):β y x =(β x y)⁻¹:=by have h:=hA (x*y);simp only[YN,XE,hA x,hA y,W6,Ud]at h;exact TD h
lemma nY (β:L1→*L1→*L2) (x y:L1) (n:ℕ):β (x^n) y=(β x y)^n:=by have h:=map_pow (β.flip y) x n;simpa[YH] using h
lemma Jq (C:Subgroup L1) {β1 β1':L1→*L1→*L2} {β2 β2':L2→*L1→*L3} (hA:g9 β1) (CQ:g9 β1') (hJ:f7 β1 β2) (hJ':f7 β1' β2') (d6:ZA {w | ∃ u∈C,∃ v∈C,β1 u v=w}=⊤) (h1:∀ x,∀ u∈C,β1 x u=β1' x u) (h2:∀ z,∀ u∈C,β2 z u=β2' z u):β2=β2':=by have key:∀ w∈{w | ∃ u∈C,∃ v∈C,β1 u v=w},β2 w=β2' w:=(by rintro _ ⟨u,hu,v,hv,rfl⟩;ext x;have e1:=hJ u v x;have e2:=hJ' u v x;have a1:β1 v x =β1' v x:=(by rw[iQ hA x v,iQ CQ x v,h1 x v hv]);have a2:β2 (β1 v x) u=β2' (β1' v x) u:=(by rw[a1,h2 _ u hu]);have a3:β2 (β1 x u) v=β2' (β1' x u) v:=(by rw[h1 x u hu,h2 _ v hv]);have a4:β1' u v=β1 u v:=(h1 u v hv).symm;rw[a2,a3]at e1;rw[a4]at e2;exact Wd (Wd (e1.trans e2.symm)));exact XU d6 key
lemma G9 (C:Subgroup L1) {κ:L2→*L1→*L3} {β β0:L1→*L1→*L2} {β2 β20:L2→*L1→*L3} (hA:g9 β) (CR:g9 β0) (hJ:f7 β β2) (hJ0:f7 β0 β20) (d6:ZA {w | ∃ u∈C,∃ v∈C,β u v=w}=⊤) (hκ:∀ z,∀ u∈C,β2 z u=κ z u) (hκ0:∀ z,∀ u∈C,β20 z u=κ z u) (Nt:∀ x,∀ u∈C,β x u=β0 x u) {h:L1} (hh:h∈C) (x y:L1):κ (β x y) h=κ (β0 x y) h:=by have h22:β2=β20:=Jq C hA CR hJ hJ0 d6 Nt (λz u hu=> (hκ z u hu).trans (hκ0 z u hu).symm);have e1:=hJ x y h;have e2:=hJ0 x y h;have b1:β y h=β0 y h:=Nt y h hh;have b2:β h x =β0 h x:=(by rw[iQ hA x h,iQ CR x h,Nt x h hh]);rw[b1,b2,h22]at e1;rw[← hκ _ h hh, ← hκ0 _ h hh,h22];exact Wd (Wd (e1.trans e2.symm))
lemma M6 {ι:Type*} {g:ι→ L1} (hg:ZA (ZF g)=⊤) {Cidx:Set ι} {β β':L1→*L1→*L2} (hA:g9 β) (CQ:g9 β') (Pc:Finset (ι×ι)) (Cu:∀ i,∀ j∈Cidx,i=j∨(i,j)∈Pc∨(j,i)∈Pc) (hP:∀ q∈Pc,β (g q.1) (g q.2)=β' (g q.1) (g q.2)):∀ x,∀ u∈ZA (g '' Cidx),β x u=β' x u:=by have d6:∀ j∈Cidx,β.flip (g j)=β'.flip (g j):=(by intro j hj;apply XU hg;rintro _ ⟨i,rfl⟩;simp only[YH];rcases Cu i j hj with (rfl | h | h);(· exact (hA _).trans (CQ _).symm);(· exact hP _ h);· rw[iQ hA (g j) (g i),iQ CQ (g j) (g i),hP _ h]);intro x u hu;have cT:ZA (g '' Cidx)≤(β x).eqLocus (β' x):=(by rw[ZE];rintro _ ⟨j,hj,rfl⟩;show β x (g j)=β' x (g j);have:= congrArg (λφ:L1→*L2=>φ x) (d6 j hj);simpa[YH] using this);exact cT hu
lemma Ka {ι:Type*} {g:ι→ L1} (hg:ZA (ZF g)=⊤) {Cidx:Set ι} {β β':L1→*L1→*L2} (hA:g9 β) (CQ:g9 β') (Po:Finset (ι×ι)) (BU:∀ i j,i∉Cidx→j∉Cidx→i=j∨(i,j)∈Po∨(j,i)∈Po) (hC:∀ x,∀ u∈ZA (g '' Cidx),β x u=β' x u) (FU:∀ q∈Po,β (g q.1) (g q.2)=β' (g q.1) (g q.2)):β=β':=by have hgi:∀ i,β (g i)=β' (g i):=(by intro i;apply XU hg;rintro _ ⟨j,rfl⟩;by_cases hj:j∈Cidx;(· exact hC _ _ (ZD ⟨j,hj,rfl⟩));· by_cases hi:i∈Cidx;(· rw[iQ hA (g j) (g i),iQ CQ (g j) (g i),hC _ _ (ZD ⟨i,hi,rfl⟩)]);· rcases BU i j hi hj with (rfl | h | h);(· exact (hA _).trans (CQ _).symm);(· exact FU _ h);· rw[iQ hA (g j) (g i),iQ CQ (g j) (g i),FU _ h]);apply XU hg;rintro _ ⟨i,rfl⟩;exact hgi i
lemma Q5 {L:Type*} [Group L] {K:Subgroup L} {x:L} [Decidable (x∈K)] (h:x∈K):((if hp:x∈K then (⟨x,hp⟩:K) else 1:K):L)=x:=by rw[dif_pos h]
lemma Mz [Finite L2] {ι:Type*} [DecidableEq ι] (g:ι→ L1)
    (hg:ZA (ZF g)=⊤) (Cidx:Set ι) (κ:L2→*L1→*L3) {h:L1}
    (hh:h∈ZA (g '' Cidx)) (Pc Po D:Finset (ι×ι))
    (Cu:∀ i,∀ j∈Cidx,i=j∨(i,j)∈Pc∨(j,i)∈Pc)
    (BU:∀ i j,i∉Cidx→j∉Cidx→i=j∨(i,j)∈Po∨(j,i)∈Po)
    (v:ι×ι→ L2):
    {β1 : L1→*L1→*L2 | g9 β1∧
        ZA {w | ∃ u∈ZA (g '' Cidx),
          ∃ u'∈ZA (g '' Cidx),β1 u u'=w}=⊤∧
        (∃ β2:L2→*L1→*L3,(∀ z,∀ u∈ZA (g '' Cidx),β2 z u=κ z u)∧f7 β1 β2)∧
        ∀ q∈D,β1 (g q.1) (g q.2)=v q}.ncard≤
      ZB L2^(Pc \ D).card*ZB (κ.flip h).ker^Po.card:=by
  classical
  set C:=ZA (g '' Cidx) with acU
  set S :={β1:L1→*L1→*L2 | g9 β1∧
        ZA {w | ∃ u∈C,∃ u'∈C,β1 u u'=w}=⊤∧
        (∃ β2:L2→*L1→*L3,(∀ z,∀ u∈C,β2 z u=κ z u)∧f7 β1 β2)∧
        ∀ q∈D,β1 (g q.1) (g q.2)=v q} with aa5
  let fc:(L1→*L1→*L2)→(↥(Pc \ D)→ L2):=λβ q=>β (g q.1.1) (g q.1.2)
  have oa : ∀ a,(S∩fc ⁻¹' {a}).ncard≤ZB (κ.flip h).ker^Po.card:=by
   intro a;rcases (S∩fc ⁻¹' {a}).eq_empty_or_nonempty with (he | ⟨β0,hβ0S,hβ0a⟩);· rw[he,XH];exact Z4 _
   · obtain ⟨CR, -,⟨β20,hκ0,hJ0⟩,hD0⟩:=hβ0S;have hβ0a':fc β0=a:=hβ0a;have Kk:∀ β∈S∩fc ⁻¹' {a},∀ x,∀ u∈C,β x u=β0 x u:=(by rintro β ⟨⟨hA, -, -,hD⟩,hβa⟩;have hβa':fc β=a:=hβa;apply M6 hg hA CR Pc Cu;intro q hq;by_cases hqD:q∈D;(· rw[hD q hqD,hD0 q hqD]);· have hq':q∈Pc \ D:=X7.2 ⟨hq,hqD⟩;exact congrFun (hβa'.trans hβ0a'.symm) ⟨q,hq'⟩);have kq:∀ β∈S∩fc ⁻¹' {a},∀ x y,β x y/β0 x y∈(κ.flip h).ker :=by intro β hβ x y;obtain ⟨⟨hA,d6,⟨β2,hκ,hJ⟩, -⟩, -⟩:=id hβ;rw[Zn,map_div,YH,YH,G9 C hA CR hJ hJ0 d6 hκ hκ0 (Kk β hβ) hh x y,div_self']
     let F:(L1→*L1→*L2)→(↥Po→(κ.flip h).ker):=λβ q=>
       if hq:β (g q.1.1) (g q.1.2)/β0 (g q.1.1) (g q.1.2)∈(κ.flip h).ker then
         ⟨_,hq⟩ else 1
     have hv:∀ β∈S∩fc ⁻¹' {a},∀ q:↥Po,((F β q:(κ.flip h).ker):L2)=β (g q.1.1) (g q.1.2)/β0 (g q.1.1) (g q.1.2):=(by intro β hβ q;exact Q5 (kq β hβ _ _));have eW:WT F (S∩fc ⁻¹' {a}):=by intro β hβ β' hβ' hF;have hpo:∀ q∈Po,β (g q.1) (g q.2)=β' (g q.1) (g q.2):=(by intro q hq;have e:= congrArg Y4 (congrFun hF ⟨q,hq⟩);rw[hv β hβ ⟨q,hq⟩,hv β' hβ' ⟨q,hq⟩]at e;exact div_left_inj.mp e);obtain ⟨⟨hA, -⟩, -⟩:=id hβ;obtain ⟨⟨CQ, -⟩, -⟩:=id hβ';exact Ka hg hA CQ Po BU (λx u hu=> (Kk β hβ x u hu).trans (Kk β' hβ' x u hu).symm) hpo
     calc (S∩fc ⁻¹' {a}).ncard≤ZB (↥Po→(κ.flip h).ker):=
           jg _ F eW
       _=ZB (κ.flip h).ker^Po.card:=by rw[Xx,YF (α:=↥Po),Wf]
  calc S.ncard≤ZB (↥(Pc \ D)→ L2)*ZB (κ.flip h).ker^Po.card:=
        I9 S fc _ oa
    _=ZB L2^(Pc \ D).card*ZB (κ.flip h).ker^Po.card:=by rw[Xx,YF (α:=↥(Pc \ D)),Wf]
lemma abR [Finite L2] {ι:Type*} [DecidableEq ι] {p s2 b:ℕ} (hp:p.Prime)
    (lY:ZB L2=p^s2) (g:ι→ L1)
    (hg:ZA (ZF g)=⊤) (Cidx:Set ι) (κ:L2→*L1→*L3) {h:L1}
    (hh:h∈ZA (g '' Cidx)) (hb:p^b≤ZB (κ.flip h).range)
    (Pc Po D:Finset (ι×ι))
    (Cu:∀ i,∀ j∈Cidx,i=j∨(i,j)∈Pc∨(j,i)∈Pc)
    (BU:∀ i j,i∉Cidx→j∉Cidx→i=j∨(i,j)∈Po∨(j,i)∈Po)
    (v:ι×ι→ L2):
    {β1 : L1→*L1→*L2 | g9 β1∧
        ZA {w | ∃ u∈ZA (g '' Cidx),
          ∃ u'∈ZA (g '' Cidx),β1 u u'=w}=⊤∧
        (∃ β2:L2→*L1→*L3,(∀ z,∀ u∈ZA (g '' Cidx),β2 z u=κ z u)∧f7 β1 β2)∧
        ∀ q∈D,β1 (g q.1) (g q.2)=v q}.ncard≤
      p^(s2*(Pc \ D).card+(s2 - b)*Po.card):=by
  refine W0 (Mz g hg Cidx κ hh Pc Po D Cu BU v) ?_
  rw[lY,XX,WP,WP]
  exact Vm _ (XT (Ld hp _ lY hb) _)
lemma v5 (s:ℕ):∀ r :ℕ,
    ((ZR r×ˢ ZR r).filter (λq:ℕ×ℕ=>q.1<q.2∧s≤q.1)).card=(r - s).choose 2
  | 0=>by simp
  | r + 1 =>by
    classical
    have ow:(ZR (r+1)×ˢ ZR (r+1)).filter
          (λq:ℕ×ℕ=>q.1<q.2∧s≤q.1)=
        (ZR r×ˢ ZR r).filter (λq:ℕ×ℕ=>q.1<q.2∧s≤q.1)∪
          (P7 s r).image (λi=> (i,r)):=by
      ext ⟨i,j⟩
      simp only[ZI,XL,Zz,Finset.mem_union,X6,Oe,SK.injEq]
      constructor
      · rintro ⟨⟨hi,hj⟩,hij,hsi⟩;by_cases j8:j< r;(· exact XC ⟨⟨by omega,j8⟩,hij,hsi⟩);· exact XS ⟨i,⟨hsi,by omega⟩,rfl,by omega⟩
      · rintro (⟨⟨hi,hj⟩,hij,hsi⟩ | ⟨a,⟨hsa,har⟩,rfl,rfl⟩);(· exact ⟨⟨by omega,by omega⟩,hij,hsi⟩);· exact ⟨⟨by omega,by omega⟩,har,hsa⟩
    have wJ:Disjoint ((ZR r×ˢ ZR r).filter (λq:ℕ×ℕ=>q.1<q.2∧s≤q.1)) ((P7 s r).image (λi=> (i,r))):=(by rw[U3];rintro ⟨i,j⟩ h1 h2;simp only[ZI,XL,Zz,X6,Oe,SK.injEq]at h1 h2;obtain ⟨a, -, -,hj⟩:=h2;omega);have eW:Zv (λi:ℕ=> (i,r)):=(λa b h=> (SK.inj h).1);have hu:=Finset.card_union_add_card_inter ((ZR r×ˢ ZR r).filter (λq:ℕ×ℕ=>q.1<q.2∧s≤q.1)) ((P7 s r).image (λi=> (i,r)));rw[Finset.disjoint_iff_inter_eq_empty.1 wJ,OL,add_zero]at hu;rw[ow,hu,v5 s r,XK _ eW,Nat.card_Ico];rcases XZ r s with (h | h);· rw[show r - s=0 by omega,show r+1 - s=0 by omega,SY]
    · rw [show r+1 - s=(r - s)+1 by omega,U9,TP,
        Nat.add_comm]
lemma kd (r s:ℕ):
    ((Za:Finset (Fin r×Fin r)).filter
      (λq=>q.1<q.2∧¬ (q.1:ℕ)<s)).card=(r - s).choose 2:=by
  classical
  rw[← v5 s r]
  have eW:Zv (λq:Fin r×Fin r=> ((q.1:ℕ),(q.2:ℕ))):=by intro q1 q2 h;simp only[SK.injEq]at h;exact Vv (YU h.1) (YU h.2)
  rw[← XK _ eW]
  congr 1
  ext ⟨i,j⟩
  simp only[X6,ZI,Zd,true_and,XL,Zz,SK.injEq]
  constructor
  · rintro ⟨q,⟨h1,h2⟩,rfl,rfl⟩;exact ⟨⟨q.1.2,q.2.2⟩,h1,not_lt.1 h2⟩
  · rintro ⟨⟨hi,hj⟩,hij,hsi⟩;exact ⟨(⟨i,hi⟩,⟨j,hj⟩),⟨hij,not_lt.2 hsi⟩,rfl,rfl⟩
lemma My [Finite L2] {p r s s2 b:ℕ} (hp:p.Prime)
    (lY:ZB L2=p^s2) (g:Fin r→ L1)
    (hg:ZA (ZF g)=⊤) (κ:L2→*L1→*L3) {h:L1}
    (hh:h∈ZA (g '' {j | (j:ℕ)<s}))
    (hb:p^b≤ZB (κ.flip h).range) (D:Finset (Fin r×Fin r))
    (hD:∀ q∈D,q.1<q.2∧(q.1:ℕ)<s) (v:Fin r×Fin r→ L2):
    {β1 : L1→*L1→*L2 | g9 β1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β1 u u'=w}=⊤∧
        (∃ β2:L2→*L1→*L3,(∀ z,∀ u∈ZA (g '' {j | (j:ℕ)<s}),β2 z u=κ z u)∧f7 β1 β2)∧
        ∀ q∈D,β1 (g q.1) (g q.2)=v q}.ncard≤
      p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=by
  classical
  set T:=(Za:Finset (Fin r×Fin r)).filter (λq=>q.1<q.2) with rF
  set Pc:=T.filter (λq=> (q.1:ℕ)<s) with D9
  set Po:=T.filter (λq=> ¬ (q.1:ℕ)<s) with Kt
  have Cu:∀ i,∀ j∈{j:Fin r | (j:ℕ)<s},i=j∨(i,j)∈Pc∨(j,i)∈Pc:=by intro i j hj;have m8:(j:ℕ)<s:=hj;rcases UA i j with (hij | hij | hij);(· refine XS (XC ?_);rw[D9,rF,ZI,ZI];exact ⟨⟨Zd _,hij⟩,Nat.lt_trans (show (i:ℕ)<j from hij) m8⟩);(· exact XC hij);· refine XS (XS ?_);rw[D9,rF,ZI,ZI];exact ⟨⟨Zd _,hij⟩,m8⟩
  have BU:∀ i j,i∉{j:Fin r | (j:ℕ)<s}→j∉{j:Fin r | (j:ℕ)<s}→i=j∨(i,j)∈Po∨(j,i)∈Po:=by intro i j hi hj;have gI:¬ (i:ℕ)<s:=hi;have m8:¬ (j:ℕ)<s:=hj;rcases UA i j with (hij | hij | hij);(· refine XS (XC ?_);rw[Kt,rF,ZI,ZI];exact ⟨⟨Zd _,hij⟩,gI⟩);(· exact XC hij);· refine XS (XS ?_);rw[Kt,rF,ZI,ZI];exact ⟨⟨Zd _,hij⟩,m8⟩
  have main:=abR hp lY g hg {j:Fin r | (j:ℕ)<s} κ hh hb Pc Po D Cu BU v
  refine W0 main (Zq hp.pos ?_)
  have JH:T.card=r.choose 2:=by have h0:=kd r 0;rw[Uh]at h0;rw[← h0,rF];congr 1;ext q;simp
  have hT:Pc.card+Po.card=r.choose 2:=by rw[D9,Kt,U4,JH]
  have FU:Po.card=(r - s).choose 2:=by rw[← kd r s,Kt,rF];congr 1;ext q;simp
  have aa0:D⊆Pc:=by intro q hq;rw[D9,rF,ZI,ZI];exact ⟨⟨Zd _,(hD q hq).1⟩,(hD q hq).2⟩
  have hsd:(Pc \ D).card+D.card=Pc.card:=Xd aa0
  have w8:ZB (κ.flip h).range≤ZB L2:=YW _ (κ.flip h).rangeRestrict_surjective
  have Mb:b≤ s2:=i8 hp.one_lt (hb.trans (w8.trans lY.le))
  have key:∀ a o b c:ℕ,(b+ c)*a+ c* o≤(a+ o)*(b+ c) - o*b:=by intro a o b c;have e:(a+ o)*(b+ c)= o*b+((b+ c)*a+ c* o):=(by ring);rw[e,Yk]
  have e1:r.choose 2 - D.card=(Pc \ D).card+Po.card:=by omega
  rw[e1, ← FU]
  obtain ⟨c,hc⟩:∃ c,s2=b+ c:=⟨s2 - b,by omega⟩
  rw[hc,Yk]
  exact key _ _ _ _
lemma ac2 [Finite L1] [Finite L2] [Finite L3] {p r s s2 s3 n b:ℕ} (hp:p.Prime)
    (kD:s≤ r) (lY:ZB L2=p^s2) (jV:ZB L3=p^s3) (y:Fin n→ L2)
    (hy:ZA (ZF y)=⊤) (g:Fin r→ L1)
    (hg:ZA (ZF g)=⊤) (D:Finset (Fin r×Fin r))
    (hD:∀ q∈D,q.1<q.2∧(q.1:ℕ)<s) (v:Fin r×Fin r→ L2):
    {β : (L1→*L1→*L2)×(L2→*L1→*L3) | g9 β.1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
        f7 β.1 β.2∧
        (∀ j:Fin r,(j:ℕ)<s→ZB (β.2.flip (g j)).range≤p^b)∧
        (∃ h∈ZA (g '' {j | (j:ℕ)<s}),p^b≤ZB (β.2.flip h).range)∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q}.ncard≤
      p ^(s*(b*(n+s3+1 - b)))*
        p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=by
  classical
  haveI:Finite (L2→*L3):=YM (λf:L2→*L3=> (f:L2→ L3)) Y0
  haveI:Finite (L1→*L2):=YM (λf:L1→*L2=> (f:L1→ L2)) Y0
  haveI:Finite (L1→*L1→*L2):=YM (λf:L1→*L1→*L2=> (f:L1→(L1→*L2))) Y0
  set C:=ZA (g '' {j | (j:ℕ)<s}) with acU
  let c:Fin s→ L1:=λk=>g (Rm kD k)
  set BR :={β:(L1→*L1→*L2)×(L2→*L1→*L3) | g9 β.1∧
        ZA {w | ∃ u∈C,∃ u'∈C,β.1 u u'=w}=⊤∧
        f7 β.1 β.2∧
        (∀ j:Fin r,(j:ℕ)<s→ZB (β.2.flip (g j)).range≤p^b)∧
        (∃ h∈C,p^b≤ZB (β.2.flip h).range)∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q} with hBR
  rcases BR.eq_empty_or_nonempty with hBe | ⟨β1,hβ1⟩
  · rw[hBe,XH];exact Z4 _
  have aeP:b≤ s3:=by obtain ⟨-, -, -, -,⟨h1, -,vh⟩, -⟩:=id hβ1;have hr :ZB (β1.2.flip h1).range≤ZB L3:=SZ (H:=(β1.2.flip h1).range);exact i8 hp.one_lt (vh.trans (hr.trans jV.le))
  let ρ:(L1→*L1→*L2)×(L2→*L1→*L3)→(Fin s→(L2→*L3)):=λβ k=>β.2.flip (c k)
  have qZ:(ρ '' BR).ncard≤p^(s*(b*(n+s3+1 - b))):=by refine W0 (YY ?_ (Zb _)) (abr hp jV aeP y hy s (b:=b));rintro _ ⟨β,hβ,rfl⟩ k;obtain ⟨-, -, -,aeX, -⟩:=id hβ;exact aeX (Rm kD k) (by simp)
  have oa : ∀ a,(BR∩ρ ⁻¹' {a}).ncard≤p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=by
   intro a;rcases (BR∩ρ ⁻¹' {a}).eq_empty_or_nonempty with (he | ⟨β0,hβ0,hβ0a⟩);· rw[he,XH];exact Z4 _
   · obtain ⟨-, -, -, -,⟨h0,hh0,Gh⟩, -⟩:=id hβ0;have hβ0a':ρ β0=a:=hβ0a;have hsl:∀ β∈BR∩ρ ⁻¹' {a},∀ z,∀ u∈C,β.2 z u=β0.2 z u:=by rintro β ⟨-,hβa⟩ z u hu;have hβa':ρ β=a:=hβa;have d6:∀ j:Fin r,(j:ℕ)<s→β.2.flip (g j)=β0.2.flip (g j):=(by intro j hj;have e:= congrFun (hβa'.trans hβ0a'.symm) ⟨(j:ℕ),hj⟩;change β.2.flip (c ⟨(j:ℕ),hj⟩)=β0.2.flip (c ⟨(j:ℕ),hj⟩) at e;have e2:c ⟨(j:ℕ),hj⟩=g j:= congrArg g (YU rfl);rw[e2]at e;exact e);have cT:C≤(β.2 z).eqLocus (β0.2 z):=(by rw[acU,ZE];rintro _ ⟨j,hj,rfl⟩;show β.2 z (g j)=β0.2 z (g j);have:= congrArg (λφ:L2→*L3=>φ z) (d6 j hj);simpa[YH] using this);exact cT hu
     let S43:Set (L1→*L1→*L2):={β1 | g9 β1∧
       ZA {w | ∃ u∈C,∃ u'∈C,β1 u u'=w}=⊤∧
       (∃ β2:L2→*L1→*L3,(∀ z,∀ u∈C,β2 z u=β0.2 z u)∧f7 β1 β2)∧
       ∀ q∈D,β1 (g q.1) (g q.2)=v q}
     have o5:∀ β∈BR∩ρ ⁻¹' {a},Vd β∈S43:=(by intro β hβ;obtain ⟨⟨hA,d6,hJ, -, -,hDv⟩, -⟩:=id hβ;exact ⟨hA,d6,⟨β.2,hsl β hβ,hJ⟩,hDv⟩);have eW:WT Vd (BR∩ρ ⁻¹' {a}):=by intro β hβ β' hβ' h1;obtain ⟨⟨hA,d6,hJ, -⟩, -⟩:=id hβ;obtain ⟨⟨CQ, -,hJ', -⟩, -⟩:=id hβ';have n9:β.1=β'.1:=h1;have h2:β.2=β'.2:=Jq C hA CQ hJ hJ' d6 (λx u _=>by rw[n9]) (λz u hu=> (hsl β hβ z u hu).trans (hsl β' hβ' z u hu).symm);exact Vv n9 h2
     calc (BR∩ρ ⁻¹' {a}).ncard≤S43.ncard:=
           YL Vd o5 eW (Zb _)
       _≤_:=My hp lY g hg β0.2 hh0 Gh D hD v
  calc BR.ncard≤(ρ '' BR).ncard*p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=
        jZ BR ρ _ oa
    _≤p^(s*(b*(n+s3+1 - b)))*p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=Zi _ qZ
end BrBracket
section BrBreadth
variable {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
noncomputable def jv (p:ℕ) (κ:L2→*L1→*L3) (C:Subgroup L1):ℕ:=sSup {k | ∃ u∈C,p^k≤ZB (κ.flip u).range}
lemma uO [Finite L3] (p:ℕ) (κ:L2→*L1→*L3) (C:Subgroup L1):
    {k | ∃ u∈C,p^k≤ZB (κ.flip u).range}.Nonempty:=
  ⟨0,show ∃ u∈C,p^0≤ZB (κ.flip u).range from
    ⟨1,C.one_mem,by rw[XB]; exact XM⟩⟩
lemma vH [Finite L3] {p s3:ℕ} (hp:p.Prime) (jV:ZB L3=p^s3) (κ:L2→*L1→*L3) (C:Subgroup L1):∀ k∈{k | ∃ u∈C,p^k≤ZB (κ.flip u).range},k≤ s3:=by rintro k ⟨u, -,hk⟩;exact i8 hp.one_lt (hk.trans ((SZ (H:=(κ.flip u).range)).trans jV.le))
lemma A6 [Finite L3] {p s3:ℕ} (hp:p.Prime) (jV:ZB L3=p^s3) (κ:L2→*L1→*L3) (C:Subgroup L1):∃ h∈C,p^jv p κ C≤ZB (κ.flip h).range:=Nat.sSup_mem (uO p κ C) ⟨s3,vH hp jV κ C⟩
lemma KO [Finite L3] {p s3:ℕ} (hp:p.Prime) (jV:ZB L3=p^s3) (κ:L2→*L1→*L3) (C:Subgroup L1):jv p κ C≤ s3:= csSup_le (uO p κ C) (vH hp jV κ C)
lemma oc [Finite L3] {p s3:ℕ} (hp:p.Prime) (jV:ZB L3=p^s3) (κ:L2→*L1→*L3) (C:Subgroup L1) {u:L1} (hu:u∈C):ZB (κ.flip u).range≤p^jv p κ C:=by
 obtain ⟨k, -,hk⟩:=(Yw hp).1
   (show ZB (κ.flip u).range∣p^s3 by rw[← jV]; exact YI _)
 rw[hk]
 exact Zq hp.pos
   (le_csSup ⟨s3,vH hp jV κ C⟩
     (show ∃ v∈C,p^k≤ZB (κ.flip v).range from ⟨u,hu,hk.ge⟩))
lemma Jr [Finite L2] [Finite L3] {p s2 s3:ℕ} (hp:p.Prime) (lY:ZB L2=p^s2) (jV:ZB L3=p^s3) (κ:L2→*L1→*L3) (C:Subgroup L1):jv p κ C≤ s2:=by obtain ⟨h, -,hh⟩:=A6 hp jV κ C;have hr :ZB (κ.flip h).range≤ZB L2:=YW _ (κ.flip h).rangeRestrict_surjective;exact i8 hp.one_lt (hh.trans (hr.trans lY.le))
lemma Ak {L:Type*} [CommGroup L] [Finite L] {ι:Type*} (H:ι→ Subgroup L) (M:ℕ):∀ I:Finset ι,(∀ i∈I,ZB (H i)≤M)→ZB ↥(I.sup H)≤M^I.card:=by
 classical
 intro I;refine Xz I ?_ ?_;(· intro _;rw[Finset.sup_empty,VA,OL,XB]);· intro a I ha ih hM;rw[Finset.sup_insert,RJ,if_neg ha,X8,mul_comm];exact (tK _ _).trans (Zw (hM a (Finset.mem_insert_self a I)) (ih λi hi=>hM i (Finset.mem_insert_of_mem hi)))
lemma GQ [Finite L3] {p r s s3:ℕ} (hp:p.Prime) (kD:s≤ r) (jV:ZB L3=p^s3) (κ:L2→*L1→*L3) (g:Fin r→ L1) (Cv:ZA {w | ∃ z,∃ u∈ZA (g '' {j | (j:ℕ)<s}),κ z u=w}=⊤):s3≤ s*jv p κ (ZA (g '' {j | (j:ℕ)<s})):=by
  classical
  let c:Fin s→ L1:=(λk=>g (Rm kD k));have hc:∀ j:Fin r,∀ hj:(j:ℕ)<s,c ⟨(j:ℕ),hj⟩=g j:=(λj hj=>congrArg g (YU rfl));have r5:(⊤:Subgroup L3)≤Za.sup (λk=> (κ.flip (c k)).range):=(by rw[← Cv,ZE];rintro _ ⟨z,u,hu,rfl⟩;have cT:ZA (g '' {j | (j:ℕ)<s})≤(Za.sup (λk=> (κ.flip (c k)).range)).comap (κ z):=(by rw[ZE];rintro _ ⟨j,hj,rfl⟩;rw[Xk,Ze];have m8:(j:ℕ)<s:=hj;have cQ:κ z (g j)∈(κ.flip (c ⟨(j:ℕ),m8⟩)).range:=(by rw[hc j m8];exact ⟨z,YH _ _ _⟩);exact Ot (f:=λk=> (κ.flip (c k)).range) (b:=⟨(j:ℕ),m8⟩) (Zd _) cQ);exact cT hu);have c_:ZB L3≤(p^jv p κ (ZA (g '' {j | (j:ℕ)<s})))^s:=(by have h1:=Ak (λk=> (κ.flip (c k)).range) (p^jv p κ (ZA (g '' {j | (j:ℕ)<s}))) Za (λk _=>oc hp jV κ _ (ZD ⟨Rm kD k,by simp,rfl⟩));rw[Y9,Z3]at h1;rw[← Yv (G:=L3)];exact (YK r5).trans h1);rw[jV, ← WP]at c_;have h2:=i8 hp.one_lt c_;rw[mul_comm]at h2;exact h2
lemma I7 [Finite L2] [Finite L3] {p r s s2 s3:ℕ} (hp:p.Prime) (kD:s≤ r) (lY:ZB L2=p^s2) (jV:ZB L3=p^s3) (κ:L2→*L1→*L3) (g:Fin r→ L1) (Cv:ZA {w | ∃ z,∃ u∈ZA (g '' {j | (j:ℕ)<s}),κ z u=w}=⊤):s3≤ s*jv p κ (ZA (g '' {j | (j:ℕ)<s}))∧jv p κ (ZA (g '' {j | (j:ℕ)<s}))≤ min s2 s3:=⟨GQ hp kD jV κ g Cv,le_min (Jr hp lY jV κ _) (KO hp jV κ _)⟩
lemma qV [Finite L1] [Finite L2] [Finite L3]:Finite ((L1→*L1→*L2)×(L2→*L1→*L3)):=by haveI:Finite (L1→*L2):=YM (λf:L1→*L2=> (f:L1→ L2)) Y0;haveI:Finite (L1→*L3):=YM (λf:L1→*L3=> (f:L1→ L3)) Y0;haveI:Finite (L1→*L1→*L2):=YM (λf:L1→*L1→*L2=> (f:L1→(L1→*L2))) Y0;haveI:Finite (L2→*L1→*L3):=YM (λf:L2→*L1→*L3=> (f:L2→(L1→*L3))) Y0;infer_instance
lemma JT [Finite L1] [Finite L2] [Finite L3] {p r s s2 s3 n b:ℕ}
    (hp:p.Prime) (kD:s≤ r) (lY:ZB L2=p^s2) (jV:ZB L3=p^s3)
    (y:Fin n→ L2) (hy:ZA (ZF y)=⊤) (g:Fin r→ L1)
    (hg:ZA (ZF g)=⊤) (D:Finset (Fin r×Fin r))
    (hD:∀ q∈D,q.1<q.2∧(q.1:ℕ)<s) (v:Fin r×Fin r→ L2):
    {β : (L1→*L1→*L2)×(L2→*L1→*L3) | g9 β.1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
        f7 β.1 β.2∧
        jv p β.2 (ZA (g '' {j | (j:ℕ)<s}))=b∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q}.ncard≤
      p ^(s*(b*(n+s3+1 - b)))*
        p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=by
  have:=qV (L1:=L1) (L2:=L2) (L3:=L3)
  refine W0 (YY ?_ (Zb _)) (ac2 hp kD lY jV y hy g hg D hD v)
  rintro β ⟨hA,d6,hJ,hb,hDv⟩
  refine ⟨hA,d6,hJ,?_,?_,hDv⟩
  · intro j hj;rw[← hb];exact oc hp jV β.2 _ (ZD ⟨j,hj,rfl⟩)
  · rw[← hb];exact A6 hp jV β.2 _
lemma nS {ι α:Type*} [DecidableEq ι] (I:Finset ι) (T:ι→ Set α):(⋃ i∈I,T i).ncard≤∑ i∈I,(T i).ncard:=by refine Xz I ?_ ?_;(· simp);· intro a J ha ih;rw[RK,Ty ha];exact (SG _ _).trans (Tk ih _)
lemma Q7 [Finite L1] [Finite L2] [Finite L3] {p r s s2 s3 n:ℕ}
    (hp:p.Prime) (kD:s≤ r) (lY:ZB L2=p^s2) (jV:ZB L3=p^s3)
    (y:Fin n→ L2) (hy:ZA (ZF y)=⊤) (g:Fin r→ L1)
    (hg:ZA (ZF g)=⊤) (D:Finset (Fin r×Fin r))
    (hD:∀ q∈D,q.1<q.2∧(q.1:ℕ)<s) (v:Fin r×Fin r→ L2):
    {β : (L1→*L1→*L2)×(L2→*L1→*L3) | g9 β.1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
        f7 β.1 β.2∧
        ZA {w | ∃ z,∃ u∈ZA (g '' {j | (j:ℕ)<s}),β.2 z u=w}=⊤∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q}.ncard≤
      ∑ b ∈(ZR (min s2 s3+1)).filter (λb=>s3≤ s*b),
        p ^(s*(b*(n+s3+1 - b)))*
          p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=by
  classical
  have:=qV (L1:=L1) (L2:=L2) (L3:=L3)
  set I:=(ZR (min s2 s3+1)).filter (λb=>s3≤ s*b) with hI
  obtain ⟨T,hT⟩:∃ T:ℕ→ Set ((L1→*L1→*L2)×(L2→*L1→*L3)),T=λb=>
    {β | g9 β.1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
        f7 β.1 β.2∧
        jv p β.2 (ZA (g '' {j | (j:ℕ)<s}))=b∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q}:=⟨_,rfl⟩
  have gG :{β:(L1→*L1→*L2)×(L2→*L1→*L3) | g9 β.1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
        f7 β.1 β.2∧
        ZA {w | ∃ z,∃ u∈ZA (g '' {j | (j:ℕ)<s}),β.2 z u=w}=⊤∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q}⊆ ⋃ b∈I,T b:=by
    rintro β ⟨hA,d6,hJ,Cv,hDv⟩
    obtain ⟨h51,og⟩:=I7 hp kD lY jV β.2 g Cv
    refine Vg.2 ⟨jv p β.2 (ZA (g '' {j | (j:ℕ)<s})),?_,?_⟩
    · rw[hI,ZI,Zz];exact ⟨VK og,h51⟩
    · rw[hT];exact ⟨hA,d6,hJ,rfl,hDv⟩
  calc _≤(⋃ b∈I,T b).ncard:=YY gG (Zb _)
    _≤∑ b∈I,(T b).ncard:=nS I T
    _≤_:=Z7 λb _=>by rw[hT];exact JT hp kD lY jV y hy g hg D hD v
lemma Jx {Γ:Type*} [Finite Γ] {ι:Type*} [DecidableEq ι] {p m3:ℕ} (hΓ:ZB Γ=p^m3) (P D:Finset (ι×ι)) (hDP:D⊆P) (c0:ι×ι→Γ):{c:ι×ι→Γ | ∀ q,q∉P \ D→ c q= c0 q}.ncard≤p^((P.card - D.card)*m3):=by
  classical
  let F:(ι×ι→Γ)→(↥(P \ D)→Γ):=(λc q=>c q.1);have eW:WT F {c:ι×ι→Γ | ∀ q,q∉P \ D→ c q= c0 q}:=(by intro c hc c' hc' he;funext q;by_cases hq:q∈P \ D;(· exact congrFun he ⟨q,hq⟩);· rw[hc q hq,hc' q hq]);have hk:(P \ D).card=P.card - D.card:=by have:=Xd hDP;omega
  calc _≤ZB (↥(P \ D)→Γ):=jg _ F eW
    _=p^((P.card - D.card)*m3):=by rw[Xx,YF (α:=↥(P \ D)),Wf,hk,hΓ, ← WP];ring
lemma s6 {Γ:Type*} [Finite Γ] {p r m3:ℕ} (hΓ:ZB Γ=p^m3)
    (D:Finset (Fin r×Fin r)) (hD:∀ q∈D,q.1<q.2) (c0:Fin r×Fin r→Γ):
    {c :Fin r×Fin r→Γ | ∀ q,q∉(Za.filter (λq:Fin r×Fin r=>q.1<q.2)) \ D→
      c q= c0 q}.ncard≤p^((r.choose 2 - D.card)*m3):=by
  classical
  have JH:(Za.filter (λq:Fin r×Fin r=>q.1<q.2)).card=r.choose 2:=by have h0:=kd r 0;rw[Uh]at h0;rw[← h0];congr 1;ext q;simp
  have hDP:D⊆Za.filter (λq:Fin r×Fin r=>q.1<q.2):=by intro q hq;rw[ZI];exact ⟨Zd _,hD q hq⟩
  have h:=Jx hΓ _ D hDP c0
  rwa[JH]at h
end BrBreadth
section BrLemma61
variable {L1 L2:Type*} [CommGroup L1] [CommGroup L2]
def z7 {A B:Type*} [CommGroup A] [CommGroup B] (γ:A→*A→*B) (S:Subgroup A):Subgroup B:=ZA {w | ∃ a∈S,∃ b∈S,γ a b=w}
lemma Dd {A B:Type*} [CommGroup A] [CommGroup B] [Finite A] [Finite B] {p k:ℕ} (hp:p.Prime) (γ:A→*A→*B) (hA:g9 γ) (hk:ZB A=p^k):ZB (ZA {w | ∃ a b:A,γ a b=w})≤p^k.choose 2:=by
  classical
  haveI:=SF A
  have main:∀ T:Finset A,∀ j,ZB (ZA (T:Set A))=p^j→ZB (z7 γ (ZA (T:Set A)))≤p^j.choose 2:=by
   intro T;refine Xz T ?_ ?_;· intro j _;have tA:z7 γ (ZA ((∅ :Finset A):Set A))=⊥:=(by rw[eq_bot_iff,z7,ZE];rintro _ ⟨a,ha,b, -,rfl⟩;simp only[Finset.coe_empty,RU,WX]at ha;rw[ha,WO,Uk];exact Yn _);rw[tA,VA];exact Nat.one_le_pow _ _ hp.pos
   · intro x T _ ih j hj;set S':=ZA (T:Set A) with afN;set S:=ZA ((insert x T:Finset A):Set A) with aa5;have hS:S=ZA {x}⊔S':=(by rw[aa5,V0,Set.insert_eq,RY]);have aeO:ZB S'∣p^k:=(by rw[← hk];exact YI S');obtain ⟨j', -,m8⟩:=(Yw hp).1 aeO;have IH:=ih j' m8;have cT:S'≤S:=(by rw[hS]; exact YB);by_cases heq:S'=S;· rw[← heq,m8]at hj;have F8:j'=j:=Zj hp.two_le hj;rw[← heq, ← F8];exact IH
     · have dY:ZB S'≠ZB S:=(λh'=>heq (Yb cT h'.symm.le));have xg:=W2 cT;rw[m8,hj]at xg;rw[m8,hj]at dY;have h1:j'≤j:=(WS hp.one_lt).1 xg;have h2:j'≠j:=(λh'=>dY (by rw[h']));have f8:j'+1≤j:=(by omega);let R:=S'.map (γ.flip x);set Qs:=z7 γ S'⊔R with hQs;have f1:∀ b∈S,γ x b∈Qs:=(by have hc:S≤Qs.comap (γ x):=(by rw[hS];refine sup_le ?_ ?_;(· rw[ZE,UH];show γ x x∈Qs;rw[hA x];exact Yn _);· intro b' Ju;show γ x b'∈Qs;rw[iQ hA b' x];exact ZO (Pt _ (Zp.2 ⟨b',Ju,YH _ _ _⟩)));exact λb hb=>hc hb);have f2:∀ a'∈S',∀ b∈S,γ a' b∈Qs:=(by intro a' v6;have hc:S≤Qs.comap (γ a'):=(by rw[hS];refine sup_le ?_ ?_;(· rw[ZE,UH];show γ a' x∈Qs;exact ZO (Zp.2 ⟨a',v6,YH _ _ _⟩));· intro b' Ju;show γ a' b'∈Qs;exact ZL (ZD ⟨a',v6,b',Ju,rfl⟩));exact λb hb=>hc hb);have f3:∀ b∈S,S≤Qs.comap (γ.flip b):=(by intro b hb;rw[hS];refine sup_le ?_ ?_;(· rw[ZE,UH];show γ.flip b x∈Qs;rw[YH];exact f1 b hb);· intro a' v6;show γ.flip b a'∈Qs;rw[YH];exact f2 a' v6 b hb);have gG:z7 γ S≤Qs:=(by rw[z7,ZE];rintro _ ⟨a,ha,b,hb,rfl⟩;have:= f3 b hb ha;rw[Ze,YH]at this;exact this);have hR:ZB R≤ZB S':=YW _ (MonoidHom.subgroupMap_surjective (γ.flip x) S')
       calc ZB (z7 γ S)≤ZB ↥Qs:=YK gG
         _≤ZB (z7 γ S')*ZB R:=tK _ _
         _≤p^j'.choose 2*p^j':=Zw IH (hR.trans m8.le)
         _=p^(j'+1).choose 2:=by rw[U9,TP,XX,mul_comm]
         _≤p^j.choose 2:=Zq hp.pos (Nat.choose_le_choose 2 f8)
  have key:=main Za k (by rw[Vc,WJ,
    Yv,hk])
  have e:z7 γ (ZA ((Za:Finset A):Set A))=ZA {w | ∃ a b:A,γ a b=w}:=(by rw[Vc,WJ,z7];congr 1;ext w;simp);rw[← e];exact key
lemma aa3 [Finite L1] [Finite L2] {p δ:ℕ} (hp:p.Prime) (β:L1→*L1→*L2) (hA:g9 β) (d6:ZA (ZF (λq:L1×L1=>β q.1 q.2))=⊤) (hd:ZB (powMonoidHom p:L1→*L1).range=p^δ):ZB (powMonoidHom p:L2→*L2).range≤p^δ.choose 2:=by
  classical
  set P:=(powMonoidHom p:L1→*L1).range with hP;have aaP:∀ a:P,∃ x:L1,x^p=(a:L1):=λa=>(by obtain ⟨x,hx⟩:=Uj.1 a.2;exact ⟨x,hx⟩);let r :P→ L1:=λa=>XR (aaP a)
  have hr :∀ a,r a^p=(a:L1):=λa=>Yp (aaP a)
  have ae6:∀ k:L1,k^p=1→∀ b:P,β k (b:L1)=1:=(by intro k hk b;obtain ⟨y,hy⟩:=aaP b;rw[← hy,map_pow, ← nY,hk,WO,Uk]);let γ:P→*P→*L2:=Wm (λa=> (β (r a)).comp P.subtype) (by intro a a';ext b;simp only[Y7,UU,XE];have hk:(r (a*a')*(r a*r a')⁻¹)^p=1:=(by rw[OY,inv_pow,OY,hr,hr,hr];simp);have h0:=ae6 _ hk b;simp only[YN,WA,XE,MonoidHom.inv_apply]at h0;exact RA.mp h0)
  have hγ:∀ a b:P,γ a b=β (r a) (b:L1):=λa b=>rfl
  have hAγ:g9 γ:=by
   intro a;rw[hγ];conv_lhs=>rw[← hr a]
   rw[map_pow,hA (r a),one_pow]
  have hQ:(powMonoidHom p:L2→*L2).range≤ZA {w | ∃ a b:P,γ a b=w}:=by
    have h1:ZA (ZF (λq:L1×L1=>β q.1 q.2))≤(ZA {w | ∃ a b:P,γ a b=w}).comap (powMonoidHom p):=by
      rw[ZE];rintro _ ⟨⟨x,y⟩,rfl⟩;show powMonoidHom p (β x y)∈ZA {w | ∃ a b:P,γ a b=w};rw[powMonoidHom_apply];apply ZD;let ax:P:=⟨x^p,x,rfl⟩;let ay:P:=⟨y^p,y,rfl⟩;refine ⟨ax,ay,?_⟩;have e1:r ax^p=x^p:=hr ax
      calc γ ax ay=β (r ax) (y^p):=rfl
        _=(β (r ax) y)^p:=map_pow _ _ _
        _=β (r ax^p) y:=(nY β _ y p).symm
        _=β (x^p) y:=by rw[e1]
        _=(β x y)^p:=nY β x y p
    rw[d6]at h1;rintro _ ⟨z,rfl⟩;exact h1 (ZQ z)
  calc ZB (powMonoidHom p:L2→*L2).range
      ≤ZB (ZA {w | ∃ a b:P,γ a b=w}):=YK hQ
    _≤p^δ.choose 2:=Dd hp γ hAγ hd
lemma E9 {L:Type*} [CommGroup L] [Finite L] {n:ℕ} (hn:0<n) (acu:∀ z:L,z^n=1) (T:Finset L) (hT:ZA (T:Set L)=⊤):ZB L≤n^T.card:=by
 classical
 have main:∀ T:Finset L,ZB (ZA (T:Set L))≤n^T.card:=(by intro T;refine Xz T ?_ ?_;(· simp);· intro x T hx ih;rw[V0,Set.insert_eq,RY,RJ,if_neg hx,X8,mul_comm];refine W0 (tK _ _) (Zw ?_ ih);rw[← Subgroup.zpowers_eq_closure,Os];exact orderOf_le_of_pow_eq_one hn (acu x));have h:=main T;rwa[hT,Yv]at h
lemma acx [Finite L1] [Finite L2] {p δ:ℕ} (hp:p.Prime) (β:L1→*L1→*L2) (d6:ZA (ZF (λq:L1×L1=>β q.1 q.2))=⊤) (hd:ZB (powMonoidHom p:L1→*L1).range=p^δ) (T:Finset L2) (hT:ZA (T:Set L2)=⊤):ZB L2≤p^((δ+1)*T.card):=by have hx:∀ x:L1,x^(p^(δ+1))=1:=(by intro x;have h1:(⟨x^p,x,rfl⟩:(powMonoidHom p:L1→*L1).range)^ZB (powMonoidHom p:L1→*L1).range=1:=T7;rw[hd]at h1;have h2:= congrArg Y4 h1;simp only[V6,RZ]at h2;rw[Vf,WP];exact h2);have hz:∀ z:L2,z^(p^(δ+1))=1:=(by have cT:ZA (ZF (λq:L1×L1=>β q.1 q.2))≤(powMonoidHom (p^(δ+1)):L2→*L2).ker :=(by rw[ZE];rintro _ ⟨⟨x,y⟩,rfl⟩;show (β x y)^(p^(δ+1))=1;rw[← nY,hx,WO,Uk]);rw[d6]at cT;intro z;exact (Zn).1 (cT (ZQ z)));have h:=E9 (Xj (RB _ hp.ne_zero)) hz T hT;rwa[← WP]at h
end BrLemma61
section BrGroup
variable {G:Type u} [Group G]
lemma y3 {H:Type*} [Group H] (N:Subgroup H) [N.Normal] {x y:H} (h:x*y⁻¹∈N):ZG N x =ZG N y:=by have h1:ZG N (x*y⁻¹)=1:=(by rw[← Zn,Yd];exact h);rw[YN,WA]at h1;exact RA.mp h1
lemma DG {A B:Subgroup G} [(B.subgroupOf A).Normal] (h:∀ x∈A,∀ y∈A,⁅x,y⁆∈B) (a b:A⧸B.subgroupOf A):a*b=b*a:=by obtain ⟨x,rfl⟩:=YP (B.subgroupOf A) a;obtain ⟨y,rfl⟩:=YP (B.subgroupOf A) b;rw[← YN, ← YN];apply y3;rw[ZU];show (x:G)*(y:G)*((y:G)*(x:G))⁻¹∈B;have e:(x:G)*(y:G)*((y:G)*(x:G))⁻¹=⁅(x:G),(y:G)⁆:=(by simp only[commutatorElement_def];group);rw[e];exact h _ x.2 _ y.2
variable (G) in
def g5:Type u:=lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1)
variable (G) in
def po:Type u:=lcs G 2⧸(lcs G 3).subgroupOf (lcs G 2)
noncomputable instance g5.instCommGroup:CommGroup (g5 G):=
  { (inferInstance:Group (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))) with
    mul_comm:=DG (A:=lcs G 1) (B:=lcs G 2) (λx hx y hy=>bC (by norm_num) (d8 hx hy)) }
noncomputable instance po.instCommGroup:CommGroup (po G):=
  { (inferInstance:Group (lcs G 2⧸(lcs G 3).subgroupOf (lcs G 2))) with
    mul_comm:=DG (A:=lcs G 2) (B:=lcs G 3) (λx hx y hy=>bC (by norm_num) (d8 hx hy)) }
instance g5.instFinite [Finite G]:Finite (g5 G):=inferInstanceAs (Finite (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1)))
instance po.instFinite [Finite G]:Finite (po G):=inferInstanceAs (Finite (lcs G 2⧸(lcs G 3).subgroupOf (lcs G 2)))
variable (G) in
noncomputable def gz:lcs G 1→*g5 G:=ZG ((lcs G 2).subgroupOf (lcs G 1))
variable (G) in
noncomputable def jS:lcs G 2→*po G:=ZG ((lcs G 3).subgroupOf (lcs G 2))
lemma nW:Zt (gz G):=YP ((lcs G 2).subgroupOf (lcs G 1))
lemma j6 (w:lcs G 1):gz G w=1↔(w:G)∈lcs G 2:=by have hk:(gz G).ker=(lcs G 2).subgroupOf (lcs G 1):=Yd ((lcs G 2).subgroupOf (lcs G 1));rw[← Zn,hk,ZU]
lemma jX (w:lcs G 2):jS G w=1↔(w:G)∈lcs G 3:=by have hk:(jS G).ker=(lcs G 3).subgroupOf (lcs G 2):=Yd ((lcs G 3).subgroupOf (lcs G 2));rw[← Zn,hk,ZU]
lemma Jp {a b:lcs G 1} (h:(a:G)*(b:G)⁻¹∈lcs G 2):gz G a=gz G b:=by have h1:gz G (a*b⁻¹)=1:=(j6 _).2 h;rw[YN,WA]at h1;exact RA.mp h1
lemma JY {a b:lcs G 2} (h:(a:G)*(b:G)⁻¹∈lcs G 3):jS G a=jS G b:=by have h1:jS G (a*b⁻¹)=1:=(jX _).2 h;rw[YN,WA]at h1;exact RA.mp h1
def v8 (w:lcs G 1) (y:G):lcs G 2:=⟨⁅(w:G),y⁆,a9 w.2 y⟩
lemma Fd (x y z:G):gz G (cw x (y *z))=gz G (cw x y)*gz G (cw x z):=by
 rw[← YN];apply Jp
 show ⁅x,y *z⁆*(⁅x,y⁆*⁅x,z⁆)⁻¹∈lcs G 2
 rw[jQ];have hc:⁅y,⁅x,z⁆⁆∈lcs G 2:=bF y (bF (n:=0) x (ZQ z))
 have e:⁅x,y⁆*⁅y,⁅x,z⁆⁆*⁅x,z⁆*(⁅x,y⁆*⁅x,z⁆)⁻¹=
     ⁅x,y⁆*⁅y,⁅x,z⁆⁆*⁅x,y⁆⁻¹:=by group
 rw[e];exact Tn inferInstance _ hc _
lemma GD (x x' y:G):gz G (cw (x*x') y)=gz G (cw x y)*gz G (cw x' y):=by
 rw[mul_comm (gz G (cw x y)), ← YN];apply Jp
 show ⁅x*x',y⁆*(⁅x',y⁆*⁅x,y⁆)⁻¹∈lcs G 2
 rw[g8]
 have e:⁅x,⁅x',y⁆⁆*⁅x',y⁆*⁅x,y⁆*(⁅x',y⁆*⁅x,y⁆)⁻¹=⁅x,⁅x',y⁆⁆:=by group
 rw[e];exact bF x (bF (n:=0) x' (ZQ y))
lemma Dv (w:lcs G 1) (y z:G):jS G (v8 w (y *z))=jS G (v8 w y)*jS G (v8 w z):=by
 rw[← YN];apply JY
 show ⁅(w:G),y *z⁆*(⁅(w:G),y⁆*⁅(w:G),z⁆)⁻¹∈lcs G 3
 rw[jQ];have hc:⁅y,⁅(w:G),z⁆⁆∈lcs G 3:=bF y (a9 w.2 z)
 have e:⁅(w:G),y⁆*⁅y,⁅(w:G),z⁆⁆*⁅(w:G),z⁆*(⁅(w:G),y⁆*⁅(w:G),z⁆)⁻¹=
     ⁅(w:G),y⁆*⁅y,⁅(w:G),z⁆⁆*⁅(w:G),y⁆⁻¹:=by group
 rw[e];exact Tn inferInstance _ hc _
lemma E4 (w w':lcs G 1) (y:G):jS G (v8 (w*w') y)=jS G (v8 w y)*jS G (v8 w' y):=by
 rw[mul_comm (jS G (v8 w y)), ← YN];apply JY
 show ⁅(w:G)*(w':G),y⁆*(⁅(w':G),y⁆*⁅(w:G),y⁆)⁻¹∈lcs G 3
 rw[g8]
 have e:⁅(w:G),⁅(w':G),y⁆⁆*⁅(w':G),y⁆*⁅(w:G),y⁆*
     (⁅(w':G),y⁆*⁅(w:G),y⁆)⁻¹=⁅(w:G),⁅(w':G),y⁆⁆:=by group
 rw[e];exact bF (w:G) (a9 w'.2 y)
noncomputable def xQ (x:G):G→*g5 G:=Wm (λy=>gz G (cw x y)) (λy z=>Fd x y z)
noncomputable def w7 (w:lcs G 1):G→*po G:=Wm (λy=>jS G (v8 w y)) (λy z=>Dv w y z)
lemma abb (x x':G):xQ (x*x')=xQ x*xQ x':=by ext y;rw[XE];exact GD x x' y
lemma abd (w w':lcs G 1):w7 (w*w')=w7 w*w7 w':=by ext y;rw[XE];exact E4 w w' y
lemma Gt {A:Type*} [CommGroup A] (f f':G→*A):YV (f*f')=YV f*YV f':=by apply SN;ext y;simp only[Y7,XE,Abelianization.lift_apply_of]
variable (G) in
noncomputable def BX:Abelianization G→*Abelianization G→*g5 G:=
  Abelianization.lift (Wm (λx =>YV (xQ x)) (λx x'=>by show YV (xQ (x*x'))=YV (xQ x)*YV (xQ x');rw[abb,Gt]))
variable (G) in
noncomputable def Ip:g5 G→*Abelianization G→*po G:=
  QuotientGroup.lift ((lcs G 2).subgroupOf (lcs G 1))
    (MonoidHom.mk' (λw=>YV (w7 w)) (λw w'=>by show YV (w7 (w*w'))=YV (w7 w)*YV (w7 w');rw[abd,Gt]))
    (by intro w hw;rw[Zn];apply SN;ext y;show jS G (v8 w y)=1;rw[jX];rw[ZU]at hw;exact a9 hw y)
lemma AY (x y:G):BX G (ZH x) (ZH y)=gz G (cw x y):=rfl
lemma rH (w:lcs G 1) (z:G):Ip G (gz G w) (ZH z)=jS G (v8 w z):=rfl
lemma jI:Zt (ZH:G→*Abelianization G):=λa=>QuotientGroup.induction_on a λx => ⟨x,rfl⟩
instance ac9 [Finite G]:Finite (Abelianization G):=Zl _ jI
lemma NC:g9 (BX G):=by
 intro a;obtain ⟨x,rfl⟩:=jI a;rw[AY,j6]
 show ⁅x,x⁆∈lcs G 2
 rw[commutatorElement_self];exact Yn _
lemma El:
    ZA (ZF (λq:Abelianization G×Abelianization G=>
      BX G q.1 q.2))=⊤:=by
  set K:=ZA (ZF (λq:Abelianization G×Abelianization G=>BX G q.1 q.2)) with hK
  have hcw:∀ a b:G,cw a b∈K.comap (gz G):=by intro a b;rw[Ze];exact ZD ⟨(ZH a,ZH b),rfl⟩
  have cT:commutator G≤(K.comap (gz G)).map (lcs G 1).subtype:=by rw[commutator_eq_closure,ZE];rintro _ ⟨a,b,rfl⟩;exact Zp.2 ⟨cw a b,hcw a b,rfl⟩
  rw[Yo]
  intro q _
  obtain ⟨w,rfl⟩:=nW q
  have hw:(w:G)∈commutator G:=by rw[dE];exact w.2
  obtain ⟨w',FL,hww⟩:=Zp.1 (cT hw)
  have:w'=w:=Zm hww
  rw[← this]
  exact FL
lemma NR (a b c:G):⁅⁅a,b⁆,b*c*b⁻¹⁆*⁅⁅b,c⁆,c*a*c⁻¹⁆*⁅⁅c,a⁆,a*b*a⁻¹⁆=1:=by simp only[commutatorElement_def];group
lemma qy {w:G} (hw:w∈lcs G 1) (y z:G):⁅w,z⁆*⁅w,y *z*y⁻¹⁆⁻¹∈lcs G 3:=by
 have e:y *z*y⁻¹=⁅y,z⁆*z:=(by simp only[commutatorElement_def];group);rw[e,jQ];have h1:⁅w,⁅y,z⁆⁆∈lcs G 3:=d8 (a:=1) (b:=1) hw (cI y z)
 have h2:⁅⁅y,z⁆,⁅w,z⁆⁆∈lcs G 3:=
   bC (show 3≤1+2+1 by norm_num) (d8 (a:=1) (b:=2)
     (cI y z) (a9 hw z))
 have e2:⁅w,z⁆*(⁅w,⁅y,z⁆⁆*⁅⁅y,z⁆,⁅w,z⁆⁆*⁅w,z⁆)⁻¹=
     ⁅⁅y,z⁆,⁅w,z⁆⁆⁻¹*⁅w,⁅y,z⁆⁆⁻¹:=by group
 rw[e2];exact mul_mem (inv_mem h2) (inv_mem h1)
lemma aaE:f7 (BX G) (Ip G):=by
 intro a b c;obtain ⟨x,rfl⟩:=jI a;obtain ⟨y,rfl⟩:=jI b;obtain ⟨z,rfl⟩:=jI c;rw[AY,AY,AY,rH,rH,rH, ← YN, ← YN,jX]
 show ⁅⁅x,y⁆,z⁆*⁅⁅y,z⁆,x⁆*⁅⁅z,x⁆,y⁆∈lcs G 3
 have h1:=qy (cI x y) y z;have h2:=qy (cI y z) z x;have h3:=qy (cI z x) x y;have key:ZG (lcs G 3) (⁅⁅x,y⁆,z⁆*⁅⁅y,z⁆,x⁆*⁅⁅z,x⁆,y⁆)=1:=(by rw[YN,YN,y3 _ h1,y3 _ h2,y3 _ h3, ← YN, ← YN,NR,WO]);rwa[← Zn,Yd]at key
variable {p:ℕ} [hp:Fact p.Prime] [Finite G]
lemma y6:ZB (lcs G 1)=ZB (lcs G 2)*ZB (g5 G):=by
 have h1:=Zr ((lcs G 2).subgroupOf (lcs G 1))
 have h2:=YA (XO
   (bC (D:=G) (show 1≤2 by norm_num))).toEquiv
 rw[h2]at h1;exact h1.symm
lemma abi (hG:IsPGroup p G):ZB (powMonoidHom p:g5 G→*g5 G).range *p^r2 p G=ZB (g5 G):=by have hQ:IsPGroup p (g5 G):=(hG.to_subgroup (lcs G 1)).to_quotient _;have h1:(cD p (g5 G)).index =p^ZP (g5 G):= o3 hQ;have h2:ZP (g5 G)=r2 p G:=nQ hG;have h3:cD p (g5 G)=(powMonoidHom p:g5 G→*g5 G).range:=(by apply le_antisymm;(· refine sup_le ?_ ?_;(· rw[ZE];rintro _ ⟨g,rfl⟩;exact ⟨g,rfl⟩);· rw[Wb,YD];intro g1 _ g2 _;rw[commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm g1 g2)];exact Yn _);· rintro _ ⟨g,rfl⟩;exact ZL (ZD ⟨g,rfl⟩));rw[h3,h2]at h1;rw[← h1];exact Zr _
lemma GA (hG:IsPGroup p G):
    ZB (powMonoidHom p:Abelianization G→*Abelianization G).range=
      p^kG p G:=by
 have hK:kS p G (cD p G)=(powMonoidHom p:Abelianization G→*Abelianization G).range:=by apply le_antisymm _ YB;refine sup_le ?_ YJ;rw[Subgroup.map_sup];refine sup_le ?_ ?_;(· rw[XV,ZE];rintro _ ⟨_,⟨g,rfl⟩,rfl⟩;exact ⟨ZH g,(map_pow ZH g p).symm⟩);· rw[Subgroup.map_le_iff_le_comap];intro x hx;rw[Ze];have h1:ZH x =1:=(by rw[← Zn,X4];exact hx);rw[h1];exact Yn _
 have hV:(kS p G (cD p G)).index =p^ZP G:=Bc hG
 have hAb:ZB (Abelianization G)=p^(ZP G+kG p G):=by rw[← qz hG, ← dE];rfl
 have h1:=Zr (kS p G (cD p G))
 rw[hV,hAb,hK,XX,mul_comm (p^ZP G)]at h1
 exact YS (Xj (RB _ hp.out.ne_zero)) h1
lemma IL (hG:IsPGroup p G):ZB (lcs G 1)≤ZB (lcs G 2)*p^(r2 p G+(kG p G).choose 2):=by have h61:=aa3 hp.out (BX G) NC El (GA hG);rw[y6, ← abi hG,XX,mul_comm (p^r2 p G)];exact Vm _ (Zi _ h61)
lemma La (hG:IsPGroup p G):ZB (lcs G 1)≤ZB (lcs G 2)*p^(r2 p G*(kG p G+1)):=by obtain ⟨T,JH,hT⟩:=S5 (g5 G);have h:=acx hp.out (BX G) El (GA hG) T hT;have hr :ZP (g5 G)=r2 p G:=nQ hG;rw[JH,hr,mul_comm]at h;rw[y6];exact Vm _ h
end BrGroup
section BrTransport
variable {G:Type u} [Group G] {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
noncomputable def q6 (e1:Abelianization G≃*L1) (e2:g5 G≃*L2):L1→*L1→*L2:=
  MonoidHom.mk' (λx => (e2.toMonoidHom.comp (BX G (e1.symm x))).comp e1.symm.toMonoidHom) (λx x'=>by ext z;simp[Y7,XE,YN])
noncomputable def vF (e1:Abelianization G≃*L1) (e2:g5 G≃*L2) (e3:po G≃*L3):
    L2→*L1→*L3:=
  MonoidHom.mk' (λx => (e3.toMonoidHom.comp (Ip G (e2.symm x))).comp e1.symm.toMonoidHom) (λx x'=>by ext z;simp[Y7,XE,YN])
variable (e1:Abelianization G≃*L1) (e2:g5 G≃*L2) (e3:po G≃*L3)
lemma r6 (x y:L1):q6 e1 e2 x y=e2 (BX G (e1.symm x) (e1.symm y)):=rfl
lemma rW (z:L2) (x:L1):vF e1 e2 e3 z x =e3 (Ip G (e2.symm z) (e1.symm x)):=rfl
lemma EY (a b:G):q6 e1 e2 (e1 (ZH a)) (e1 (ZH b))=e2 (gz G (cw a b)):=by rw[r6,Y3,Y3,AY]
lemma aam (w:lcs G 1) (c:G):vF e1 e2 e3 (e2 (gz G w)) (e1 (ZH c))=e3 (jS G (v8 w c)):=by rw[rW,Y3,Y3,rH]
lemma acJ:g9 (q6 e1 e2):=by intro x;rw[r6,NC,WO]
lemma KI:f7 (q6 e1 e2) (vF e1 e2 e3):=by intro x y z;rw[r6,r6,r6,rW,rW,rW,Y3,Y3,Y3, ← YN e3, ← YN e3,aaE (G:=G) (e1.symm x) (e1.symm y) (e1.symm z),WO]
lemma M5 {G':Type u} [Group G'] (e1':Abelianization G'≃*L1) (e2':g5 G'≃*L2) (hT:q6 e1 e2=q6 e1' e2') {ι:Type*} (a:ι→G) (a':ι→G') (ha:∀ i,e1 (ZH (a i))=e1' (ZH (a' i))) (j k:ι):e2 (gz G (cw (a j) (a k)))=e2' (gz G' (cw (a' j) (a' k))):=by rw[← EY e1 e2, ← EY e1' e2',hT,ha j,ha k]
lemma MJ {G':Type u} [Group G'] (e1':Abelianization G'≃*L1) (e2':g5 G'≃*L2) (e3':po G'≃*L3) (hT:vF e1 e2 e3=vF e1' e2' e3') (w:lcs G 1) (w':lcs G' 1) (hw:e2 (gz G w)=e2' (gz G' w')) (c:G) (c':G') (hc:e1 (ZH c)=e1' (ZH c')):e3 (jS G (v8 w c))=e3' (jS G' (v8 w' c')):=by rw[← aam e1 e2 e3, ← aam e1' e2' e3',hT,hw,hc]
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
def fG (m r1 r2 s lam m2 m3 r3:ℕ):Set (Quotient (ZM FiniteGrp.{0})):=Yq (ZM FiniteGrp.{0}) '' eO m r1 r2 s lam m2 m3 r3
def lC (r1 r2 r3 lam m2 m3:ℕ):ℕ:=(r1*m2+(r1 - 1)*lam)+(r2*m3+(r2 - 1)*(m2 - m3 - r2))+(r3 - 1)*(m3 - r3)
noncomputable def lL (r1 r2 s m2 m3 b2:ℕ):ℝ:=((r1.choose 2:ℝ) - r2)*m2+(b2:ℝ)*((s:ℝ)*((r2:ℝ)+m3 - b2+1) - ((r1 - s).choose 2:ℝ))
def yA (r1 r2 s lam m2 m3:ℕ):Prop:=2≤ s∧s≤ r1∧s - 1≤ r2∧r2≤ s.choose 2∧m2 - m3 - r2≤lam.choose 2∧m2 - m3≤ r2*(lam+1)
def Mc:Prop:=∀ m r1 r2 s lam m2 m3 r3:ℕ,¬ yA r1 r2 s lam m2 m3→ fG m r1 r2 s lam m2 m3 r3= ∅
end CNT3Defs
section CNT3Bridge
variable (G:Type u) [Group G] [Finite G]
noncomputable def zV:ℕ:=sInf {k | ∃ H:Subgroup G,lcs G 1=⁅H,H⁆⊔lcs G 2∧ZP H=k}
lemma GR (H:Subgroup G):⁅H,H⁆⊔lcs G 2≤lcs G 1:=by refine sup_le ?_ (bC (by norm_num));rw[← dE,Wb];exact XI le_top le_top
lemma Bm:zV G=bD G:=by
 apply le_antisymm
 · have dY:{k | ∃ u:Fin k→G,
       lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔
         lcs G 2}.Nonempty:=by
     let e:Fin (ZB G)→G:=(WI G).symm
     have he:ZF e=Rh:=TJ _
     refine ⟨ZB G,e,?_⟩
     rw[he,WJ]
     exact Wr
   obtain ⟨u,hu⟩:=Ww dY;have cQ:ZP (ZA (ZF u))∈{k | ∃ H:Subgroup G,lcs G 1=⁅H,H⁆⊔lcs G 2∧ZP H=k}:=⟨_,le_antisymm hu (GR G _),rfl⟩;have h1:=Wj cQ;have h2:=(PL (congrArg ZA (Kw u))).le.trans (wn (Lh u) _);unfold zV bD;exact h1.trans h2
 · have aeL:{k | ∃ H:Subgroup G,lcs G 1=⁅H,H⁆⊔lcs G 2∧ZP H=k}.Nonempty:=⟨_,⊤,(sup_eq_left.mpr (bC (by norm_num):lcs G 2≤lcs G 1)).symm,rfl⟩;obtain ⟨H,hH,hk⟩:=Ww aeL;obtain ⟨x,hx⟩:=nT H;unfold zV bD;apply Wj;refine ⟨λi=>x i.val,?_⟩
   have e:ZF (λi:Fin (sInf {k | ∃ H:Subgroup G,
       lcs G 1=⁅H,H⁆⊔lcs G 2∧ZP H=k})=>x i.val)=
       x '' ZJ (ZP H):=by
     rw[hk]
     ext y
     constructor
     · rintro ⟨i,rfl⟩;exact ⟨i.val,i.isLt,rfl⟩
     · rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩
   rw[e,hx];exact hH.le
variable {G}
lemma A9 [Fact (WU 2)] (hG:IsPGroup 2 G):ZP (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))=r2 2 G:=nQ hG
lemma wW [Fact (WU 2)] (hG:IsPGroup 2 G) (lam:ℕ):(lcs G 1).index =2^(ZP G+lam)↔kG 2 G=lam:=by constructor;(· intro h;have h':=(qz hG).symm.trans h;have:=Zj (TV 2) h';omega);· rintro rfl;exact qz hG
end CNT3Bridge
section CNT3Mem
variable {m r1 r2 s lam m2 m3 r3:ℕ}
lemma j5 [Fact (WU 2)] (G:FiniteGrp.{0}):
    G ∈ eO m r1 r2 s lam m2 m3 r3↔
      ZB G=2^m∧lcs G 2≠⊥∧lcs G 3=⊥∧ZP G=r1∧OMA.SimsLite.r2 2 G=r2∧
        bD G=s∧kG 2 G=lam∧ZB (lcs G 1)=2^m2∧
        ZB (lcs G 2)=2^m3∧ZP (lcs G 2)=r3:=by
 unfold eO
 constructor
 · rintro ⟨hc,h3,h4,gW,sP,hs,GS,s7,Gv,hr3⟩;have hp:IsPGroup 2 G:=Z9 hc;refine ⟨hc,h3,h4,gW,(A9 hp).symm.trans sP,(Bm G).symm.trans hs,?_,s7,Gv,hr3⟩;have h:(lcs G 1).index =2^(ZP G+lam):=(by rw[gW];exact GS);exact (wW hp lam).mp h
 · rintro ⟨hc,h3,h4,gW,sP,hs,hl,s7,Gv,hr3⟩;have hp:IsPGroup 2 G:=Z9 hc;refine ⟨hc,h3,h4,gW,(A9 hp).trans sP,(Bm G).trans hs,?_,s7,Gv,hr3⟩;have h:=(wW hp lam).mpr hl;rw[gW]at h;exact h
lemma Ee {G:FiniteGrp.{0}} (hG:G∈eO m r1 r2 s lam m2 m3 r3):m=r1+lam+m2:=by obtain ⟨hc, -, -, -, -, -,GS,s7, -, -⟩:=hG;have h:=Zr ((⊤:Subgroup G).lowerCentralSeries 1);rw[GS,s7,hc, ← XX]at h;have:=Zj (TV 2) h;omega
lemma oM:(fG m r1 r2 s lam m2 m3 r3).Finite:=by unfold fG;refine LH (m:=m) Zk _ ?_;intro G hG;refine ⟨hG.1,?_⟩;intro h;apply hG.2.1;rw[eq_bot_iff, ← h];exact bC (by norm_num)
end CNT3Mem
section Mc
lemma zR [Fact (WU 2)] {G:Type u} [Group G] [Finite G] {m:ℕ}
    (c_:ZB G=2^m) (h3:lcs G 2≠⊥):
    2 ≤bD G∧bD G≤ZP G∧bD G - 1≤ r2 2 G∧
      r2 2 G≤(bD G).choose 2∧
      ZB (lcs G 1)≤ZB (lcs G 2)*2^(r2 2 G+(kG 2 G).choose 2)∧
      ZB (lcs G 1)≤ZB (lcs G 2)*2^(r2 2 G*(kG 2 G+1)):=by
 have hG:IsPGroup 2 G:=Z9 c_
 have w5:lcs G 1≠⊥:=by intro h;apply h3;rw[eq_bot_iff, ← h];exact bC (by norm_num)
 obtain ⟨u,d,X,r,bU, -⟩:=sw Zk c_ w5
 obtain ⟨h1,h2,h3'⟩:=Alt2.JE (p:=2) hG
 exact ⟨bU,h3',by omega,h2,IL hG,La hG⟩
variable {m r1 r2 s lam m2 m3 r3:ℕ}
lemma xZ {G:FiniteGrp.{0}} (hG:G∈eO m r1 r2 s lam m2 m3 r3):yA r1 r2 s lam m2 m3:=by have:Fact (WU 2):=⟨Zk⟩;have hG':=(j5 G).mp hG;obtain ⟨hc,h3, -,gW,sP,hs,hl,s7,Gv, -⟩:=hG';obtain ⟨c1,c2,c3,c4,c5,c6⟩:=zR hc h3;rw[hs]at c1 c2 c3 c4;rw[gW]at c2;rw[sP]at c3 c4 c5 c6;rw[hl]at c5 c6;rw[s7,Gv, ← XX]at c5 c6;have e5:= OMA.SimsLite.g6 (p:=2) (TV 2) c5;have e6:= OMA.SimsLite.g6 (p:=2) (TV 2) c6;refine ⟨c1,c2,c3,c4,?_,?_⟩<;>omega
end Mc
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section Mult3Defs
def fF (m r1 r2 s lam m2 m3 r3 z k:ℕ):Set FiniteGrp.{0}:=
  {G | G∈eO m r1 r2 s lam m2 m3 r3∧
    ∃ H:Subgroup G,(⊤:Subgroup G).lowerCentralSeries 1=⁅H,H⁆⊔(⊤:Subgroup G).lowerCentralSeries 2∧ZP H=s∧Nat.card {g:G//∀ h∈H,⁅g,h⁆∈(⊤:Subgroup G).lowerCentralSeries 2⊔ZA (ZF (λx:(⊤:Subgroup G).lowerCentralSeries 1=> (x:G)^2))}*2^r1=2^k*ZB G∧∃ A B:Subgroup G,(⊤:Subgroup G).lowerCentralSeries 1≤A∧(⊤:Subgroup G).lowerCentralSeries 1≤B∧A⊓B=(⊤:Subgroup G).lowerCentralSeries 1∧A⊔B=⊤∧H≤B∧(∀ a∈A,a^2∈(⊤:Subgroup G).lowerCentralSeries 1)∧ZB A=2^z*2^m2}
def iz (m r1 r2 s lam m2 m3 r3 z k:ℕ):Set (Quotient (ZM FiniteGrp.{0})):=Yq (ZM FiniteGrp.{0}) '' fF m r1 r2 s lam m2 m3 r3 z k
end Mult3Defs
section Mult3Bridge
variable {m r1 r2 s lam m2 m3 r3 z k:ℕ}
lemma yW:fF m r1 r2 s lam m2 m3 r3 z k⊆eO m r1 r2 s lam m2 m3 r3:=λ_ hG=>hG.1
lemma sO:iz m r1 r2 s lam m2 m3 r3 z k⊆fG m r1 r2 s lam m2 m3 r3:=TE yW
lemma Db:(iz m r1 r2 s lam m2 m3 r3 z k).Finite:= oM.subset sO
end Mult3Bridge
namespace Mult3
open Module
section CoreCent
variable {F V W:Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
def dQ (B:V→ₗ[F] V→ₗ[F] W) (U:Submodule F V):Submodule F V where
  carrier :={v | ∀ u∈U,B v u=0}
  add_mem':=by intro a b ha hb u hu;rw[map_add,Wg,ha u hu,hb u hu,add_zero]
  zero_mem':=by intro u _;rw[map_zero,LinearMap.zero_apply]
  smul_mem':=by intro c a ha u hu;rw[map_smul,Ro,ha u hu,smul_zero]
lemma oF {B:V→ₗ[F] V→ₗ[F] W} {U:Submodule F V} {v:V}:v∈dQ B U↔∀ u∈U,B v u=0:=Vr
lemma zX (B:V→ₗ[F] V→ₗ[F] W) (hB:∀ x,B x x =0) (x y:V):B x y= - B y x:=by have h:=hB (x+y);simp only[map_add,Wg,hB,zero_add,add_zero]at h;exact eq_neg_of_add_eq_zero_right h
lemma Dr [FiniteDimensional F V] (B:V→ₗ[F] V→ₗ[F] W) (hB:∀ x,B x x =0) (U:Submodule F V) (hU:Alt2.ju B U) (og:∀ U':Submodule F V,Alt2.ju B U'→ finrank F U≤finrank F U'):dQ B U⊓U=⊥:=by rw[eq_bot_iff];intro v hv;rw[WL];by_contra hv0;obtain ⟨hvK,hvU⟩:=WM.mp hv;have adG:= oF.mp hvK;have aeC:(⟨v,hvU⟩:U)≠0:=(by intro h;apply hv0;have:= congrArg Y4 h;exact this);obtain ⟨C,hC⟩:=Wn (F ∙ (⟨v,hvU⟩:U));have Bz:finrank F (F ∙ (⟨v,hvU⟩:U))+finrank F C= finrank F U:=Wq hC;rw[finrank_span_singleton aeC]at Bz;have KM:finrank F (C.map U.subtype)= finrank F C:=Submodule.finrank_map_subtype_eq U C;have acR:∀ c∈C.map U.subtype,c∈U:=(by intro c hc;obtain ⟨c', -,rfl⟩:=Xi.mp hc;exact c'.2);have adH:∀ x∈U,∃ a:F,∃ c∈C.map U.subtype,x =a•v+ c:=(by intro x hx;have cQ:(⟨x,hx⟩:U)∈(F ∙ (⟨v,hvU⟩:U))⊔C:=(by rw[hC.sup_eq_top];exact XD);obtain ⟨y,hy,c,hc,hyc⟩:=TQ.mp cQ;obtain ⟨a,rfl⟩:=Submodule.mem_span_singleton.mp hy;refine ⟨a,(c:V),Wl hc,?_⟩;have:= congrArg Y4 hyc;rw[Submodule.coe_add,Submodule.coe_smul]at this;exact this.symm);have hsk:∀ y∈U,B y v=0:=(by intro y hy;rw[zX B hB y v,adG y hy,neg_zero]);have hG':Alt2.ju B (C.map U.subtype):=(by unfold Alt2.ju at hU⊢;rw[Yo, ← hU,YQ];rintro w ⟨x,hx,y,hy,rfl⟩;obtain ⟨a,c1,l8,rfl⟩:=adH x hx;obtain ⟨b,c2,vX,rfl⟩:=adH y hy;have e:B (a•v+ c1) (b•v+ c2)=B c1 c2:=(by simp only[map_add,map_smul,Wg,Ro,hB v,adG c2 (acR c2 vX),hsk c1 (acR c1 l8),smul_zero,zero_add,add_zero]);rw[e];exact Z6 ⟨c1,l8,c2,vX,rfl⟩);have:= og _ hG';omega
end CoreCent
section Prop131
variable {F V W:Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
def A5 (B:V→ₗ[F] V→ₗ[F] W) {s z:ℕ} (u:Fin s→V) (x:Fin z→V):Fin z→Fin s→ W:=λl j=>B (u j) (x l)
lemma z4 (B:V→ₗ[F] V→ₗ[F] W) (hB:∀ x,B x x =0) {s z:ℕ} (u:Fin s→V) {x y:Fin z→V} (h:A5 B u x =A5 B u y) (l:Fin z):x l - y l∈dQ B (ZT F (ZF u)):=by rw[oF];have cT:ZT F (ZF u)≤WH (B (x l - y l)):=(by rw[YQ];rintro _ ⟨j,rfl⟩;have hj:B (u j) (x l)=B (u j) (y l):= congrFun (congrFun h l) j;show B (x l - y l) (u j)=0;rw[zX B hB (x l - y l) (u j),map_sub,hj,sub_self,neg_zero]);intro w hw;exact WK.mp (cT hw)
lemma jN {α β:Type*} [Finite α] (f:α→β) (M:ℕ) (h:∀ a:α,ZB {a':α//f a'= f a}≤M):ZB α≤ZB (ZF f)*M:=by
 classical
 have:=SF α;have h1:=Finset.card_le_mul_card_image (f:= f) (Za:Finset α) M (by intro b hb;obtain ⟨a, -,rfl⟩:=X6.mp hb;have e:(Za.filter λx =>f x = f a).card=ZB {a':α//f a'= f a}:=(by rw[YF,PH]);rw[e];exact h a)
 have e2:ZB (ZF f)=(Za.image f).card:=by
  rw [show ZF f=((Za.image f:Finset β):Set β) by
    rw[SM,Vc,Rg],WB,
    Xw]
 rw[Y9, ← YF]at h1;rw[e2,mul_comm];exact h1
lemma Lm {q:ℕ} (hq:2≤q) (z:ℕ):q^(z*(z - 1))≤∏ i:Fin z,(q^z - q^(i:ℕ)):=by
 have key:∀ A B X:ℕ,2*X≤A→B≤X→X≤A - B:=(by intro A B X h1 h2;omega);have hi:∀ i∈(Za:Finset (Fin z)),q^(z - 1)≤q^z - q^(i:ℕ):=by intro i _;have h1:q^(i:ℕ)≤q^(z - 1):=Zq (by omega) (by omega);have h2:q^z=q*q^(z - 1):=(by rw[← Vf];congr 1;have:=i.2;omega);have h3:2*q^(z - 1)≤q*q^(z - 1):=Zi _ hq;exact key _ _ _ (h2▸h3) h1
 calc q ^(z*(z - 1))=∏ _i:Fin z,q^(z - 1):=by
       rw[Finset.prod_const,Y9,Z3, ← WP,mul_comm]
   _≤∏ i:Fin z,(q^z - q^(i:ℕ)):=Uw hi
lemma MQ [Fintype F] [Finite V] (Z:Submodule F V):
    ZB F^(finrank F Z*(finrank F Z - 1))≤
      ZB {x:Fin (finrank F Z)→Z//LinearIndependent F x}:=by
 rw[card_linearIndependent (K:=F) (V:=Z) (k:= finrank F Z) YJ,YF]
 exact Lm (Fintype.one_lt_card) _
lemma JQ [Fintype F] [Finite V] [FiniteDimensional F V]
    (B:V→ₗ[F] V→ₗ[F] W) (hB:∀ x,B x x =0) {s:ℕ} (u:Fin s→V)
    (Z:Submodule F V):
    Nat.card F^(finrank F Z*(finrank F Z - 1))≤
      ZB (ZF (λx:{x:Fin (finrank F Z)→Z//LinearIndependent F x}=>
        A5 B u (λl=> (x.1 l:V))))*
        ZB F^(finrank F Z*finrank F (dQ B (ZT F (ZF u)))):=by
  set K:=dQ B (ZT F (ZF u))
  set f:=λx:{x:Fin (finrank F Z)→Z//LinearIndependent F x}=>A5 B u (λl=> (x.1 l:V))
  have oa :∀ a,ZB {a'//f a'= f a}≤ZB F^(finrank F Z*finrank F K):=by
   intro a;let g:{a'//f a'= f a}→(Fin (finrank F Z)→K):=(λy l=> ⟨(y.1.1 l:V) - (a.1 l:V),z4 B hB u y.2 l⟩);have hg:Zv g:=by intro y y' KG;apply Zm;apply Zm;funext l;have h1:= congrArg Y4 (congrFun KG l);have h2:(y.1.1 l:V)=(y'.1.1 l:V):=sub_left_injective h1;exact Zm h2
   calc Nat.card {a'//f a'= f a}≤ZB (Fin (finrank F Z)→K):=
         Z8 g hg
     _=ZB F^(finrank F Z*finrank F K):=by rw[Xx,Xv,YO (K:=F) (V:=K), ← WP,mul_comm]
  exact (MQ Z).trans (jN f _ oa)
end Prop131
section Rem64
variable {F X Y:Type*} [Field F] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
end Rem64
section Cor141
lemma Qr {ι α:Type*} [DecidableEq α] (S:Finset ι) (P:ι→Finset α) (wJ:∀ x∈S,∀ y∈S,x≠y→Disjoint (P x) (P y)) (E:Finset α) (gG:∀ i∈S,P i⊆E) (T:ℕ) (hT:∀ i∈S,T≤(P i).card):S.card*T≤E.card:=by
 calc S.card*T=∑ _i∈S,T:=by rw[Yt,smul_eq_mul]
   _≤∑ i∈S,(P i).card:=Z7 hT
   _=(S.biUnion P).card:=(Pe wJ).symm
   _≤E.card:=Ws (Finset.biUnion_subset.mpr gG)
lemma Fv (r1 r2 s z k:ℝ):(k*(r1 - k) - s*k*r2) - (z^2 - z*k)= - z^2+k*(r1+z - k - s*r2):=by ring
end Cor141
end Mult3
namespace Mult3
open Module
section GroupCore
variable {p:ℕ} [Fact p.Prime] {G:Type u} [Group G]
def bY {k:ℕ} (u:Fin k→G):Submodule (ZMod p) (Additive (VQ p G)):=ZT (ZMod p) (ZF (λi=>ZC (cE p G (u i))))
lemma B6 (x:Additive (VQ p G)):b9 (p:=p) (G:=G) x x =0:=Gz x
lemma y5 {k:ℕ} (u:Fin k→G) {h:G} (hh:h∈ZA (ZF u)):ZC (cE p G h)∈bY (p:=p) u:=by have cT:ZA (ZF u)≤Alt2.aco (p:=p) (bY (p:=p) u):=(by rw[ZE];rintro _ ⟨i,rfl⟩;exact Z6 ⟨i,rfl⟩);exact cT hh
lemma x5 {k:ℕ} (u:Fin k→G) (g:G):
    (∀ h∈ZA (ZF u),⁅g,h⁆∈pN p G)↔
      ZC (cE p G g)∈dQ (b9 (p:=p) (G:=G)) (bY (p:=p) u):=by
 constructor
 · intro hg;rw[oF];have cT:bY (p:=p) u≤WH (b9 (p:=p) (G:=G) (ZC (cE p G g))):=(by unfold bY;rw[YQ];rintro _ ⟨i,rfl⟩;show ZC (cE p G (u i))∈WH (b9 (p:=p) (G:=G) (ZC (cE p G g)));rw[WK,t7,qv (a:= cw g (u i)) (hg (u i) (ZD ⟨i,rfl⟩))];rfl);intro w hw;exact WK.mp (cT hw)
 · intro hg h hh;have h0:=(oF.mp hg) _ (y5 (p:=p) u hh);rw[t7]at h0;have h1:jB p G (cw g h)=1:= congrArg ZK h0;have h2:cw g h∈(jB p G).ker :=Zn.mpr h1;rw[EH,ZU]at h2;exact h2
lemma jp [Finite G] (hG:IsPGroup p G) {k:ℕ} (u:Fin k→G)
    (dC:lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔lcs G 2) (hk:k=bD G):
    dQ (b9 (p:=p) (G:=G)) (bY (p:=p) u)⊓bY (p:=p) u=⊥∧
      finrank (ZMod p) (bY (p:=p) u)=k:=by
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yy (ZMod p) (Additive (VQ p G)):=inferInstance
 have d6:Alt2.ju (b9 (p:=p) (G:=G)) (bY (p:=p) u):=Alt2.yP (p:=p) u dC
 have ad1:∀ U':Submodule (ZMod p) (Additive (VQ p G)),Alt2.ju (b9 (p:=p) (G:=G)) U'→k≤finrank (ZMod p) U':=by intro U' KM;rw[hk, ← Alt2.wT (p:=p) hG];exact Wj ⟨U',rfl,KM⟩
 have hup:finrank (ZMod p) (bY (p:=p) u)≤k:=by have h2:finrank (ZMod p) (bY (p:=p) u)≤Zy (Fin k):= finrank_range_le_card (λi=>ZC (cE p G (u i)));rw[Z3]at h2;exact h2
 have heq:finrank (ZMod p) (bY (p:=p) u)=k:=le_antisymm hup (ad1 _ d6)
 refine ⟨Dr _ B6 _ d6 ?_,heq⟩
 intro U' KM
 rw[heq]
 exact ad1 U' KM
lemma n8 [Finite G] (hG:IsPGroup p G) {k:ℕ} (u:Fin k→G)
    (dC:lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔lcs G 2) (hk:k=bD G):
    finrank (ZMod p) (dQ (b9 (p:=p) (G:=G)) (bY (p:=p) u))+bD G≤
      ZP G:=by
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yy (ZMod p) (Additive (VQ p G)):=inferInstance
 obtain ⟨tA,Bz⟩:=jp hG u dC hk
 have h:=Yr (dQ (b9 (p:=p) (G:=G)) (bY (p:=p) u)) (bY (p:=p) u)
 rw[tA,finrank_bot,Bz]at h
 have h2:=Rk (dQ (b9 (p:=p) (G:=G)) (bY (p:=p) u)⊔bY (p:=p) u)
 rw[Md hG]at h2
 omega
def QK {k:ℕ} (u:Fin k→G):Subgroup (VQ p G) where
  carrier :={x | ZC x∈dQ (b9 (p:=p) (G:=G)) (bY (p:=p) u)}
  mul_mem':=by intro a b ha hb;exact (dQ (b9 (p:=p) (G:=G)) (bY (p:=p) u)).add_mem ha hb
  one_mem':=(dQ (b9 (p:=p) (G:=G)) (bY (p:=p) u)).zero_mem
  inv_mem':=by intro a ha;exact (dQ (b9 (p:=p) (G:=G)) (bY (p:=p) u)).neg_mem ha
lemma v7 [Finite G] (hG:IsPGroup p G) {k:ℕ} (u:Fin k→G):
    Nat.card {g:G//∀ h∈ZA (ZF u),⁅g,h⁆∈pN p G}*
        p^ZP G=
      p ^finrank (ZMod p) (dQ (b9 (p:=p) (G:=G)) (bY (p:=p) u))*
        ZB G:=by
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yy (ZMod p) (Additive (VQ p G)):=inferInstance
 set KS:=QK (p:=p) u
 have e1:ZB {g:G//∀ h∈ZA (ZF u),⁅g,h⁆∈pN p G}=ZB (KS.comap (cE p G)):=YA (Equiv.subtypeEquivRight (q:=λg=>g∈KS.comap (cE p G)) (λg=> (x5 (p:=p) u g).trans Vr))
 have e2:=Zr (KS.comap (cE p G))
 have e3:(KS.comap (cE p G)).index =KS.index:=Wz (H:=KS) cV
 have e4:=Zr KS
 rw[Bc hG]at e4
 let eK:KS≃dQ (b9 (p:=p) (G:=G)) (bY (p:=p) u):=
   { toFun:=λx => ⟨ZC x.1,x.2⟩
     invFun:=λx => ⟨ZK x.1,x.2⟩
     left_inv:=λ_=>rfl
     right_inv:=λ_=>rfl }
 have e5:ZB KS=p^finrank (ZMod p) (dQ (b9 (p:=p) (G:=G)) (bY (p:=p) u)):=by rw[YA eK,YO (K:=ZMod p),Xc]
 rw[e1, ← e4,e5, ← e2,e3]
 ring
end GroupCore
section Mult3Group
variable {m r1 r2 s lam m2 m3 r3 z k:ℕ}
lemma Ie {G:FiniteGrp.{0}} (hG:G∈fF m r1 r2 s lam m2 m3 r3 z k):k+s≤ r1:=by have:Fact (WU 2):=⟨Zk⟩;obtain ⟨hc,H,hH,Mj,hK, -⟩:=hG;obtain ⟨c_, -, -,gW, -,hs, -⟩:=(j5 G).mp hc;have hP:IsPGroup 2 G:=Z9 c_;obtain ⟨x,hx⟩:=nT H;let u:Fin s→G:=(λi=>x i.val);have hu:ZA (ZF u)=H:=(by have e:ZF u=x '' ZJ (ZP H):=(by rw[Mj];ext y;constructor;(· rintro ⟨i,rfl⟩;exact ⟨i.val,i.isLt,rfl⟩);· rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩);rw[e,hx]);have dC:lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔lcs G 2:=(by rw[hu];exact hH.le);have kW:=n8 hP u dC hs.symm;have Er :=v7 hP u;rw[hu,gW]at Er;have heq:2^k*ZB G=2^finrank (ZMod 2) (dQ (b9 (p:=2) (G:=G)) (bY (p:=2) u))*ZB G:=hK.symm.trans Er;have mC:0<ZB G:=XM;have h2:=YS mC heq;have h3:=Zj (TV 2) h2;rw[gW,hs]at kW;omega
end Mult3Group
section Summand
variable {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Group G]
lemma jO:Zt (ZH:G→*Abelianization G):=by intro x;obtain ⟨g,hg⟩:=Z1 (x:G⧸commutator G);exact ⟨g,hg⟩
lemma jP {g:G}:ZH g=1↔g∈lcs G 1:=by rw[← Zn,X4,dE]
lemma qN {g:G} (hg:g∈lcs G 1):cE p G g=1:=by rw[← Zn,EU];exact oA (p:=p) (G:=G) (by rw[dE]; exact hg)
lemma uu:ZB (Abelianization G)=(lcs G 1).index:=(rfl:ZB (Abelianization G)=(commutator G).index).trans (congrArg Subgroup.index dE)
abbrev lT (p:ℕ) (G:Type u) [Group G]:Subgroup (Abelianization G):=(powMonoidHom p:Abelianization G→*Abelianization G).ker
lemma aaf (x:lT p G):(x:Abelianization G)^p=1:=Zn.mp x.2
lemma abq (x:Additive (lT p G)):p•x =0:=by show ZC (ZK x^p)=ZC 1;have h:ZK x^p=1:=Zm (by rw[V6,RZ];exact aaf _);rw[h]
instance ad9:Module (ZMod p) (Additive (lT p G)):=
  letI:NeZero p:=⟨hp.out.ne_zero⟩
  Vh abq
def eJ:Additive (lT p G)→ₗ[ZMod p] Additive (VQ p G):=AddMonoidHom.toZModLinearMap p (MonoidHom.toAdditive ((ZG (kS p G (cD p G))).comp (lT p G).subtype))
lemma QW (x:Additive (lT p G)):eJ x =ZC (ZG (kS p G (cD p G)) ((ZK x:lT p G):Abelianization G)):=rfl
lemma NG {w:Additive (lT p G)} {g:G} (h:((ZK w:lT p G):Abelianization G)=ZH g):eJ w=ZC (cE p G g):=(QW w).trans (congrArg (λy=>ZC (ZG (kS p G (cD p G)) y)) h)
def kM (Z:Submodule (ZMod p) (Additive (lT p G))):Subgroup (Abelianization G) where
  carrier :={x | ∃ w∈Z,((ZK w:lT p G):Abelianization G)=x}
  mul_mem':=by rintro _ _ ⟨w1,h1,rfl⟩ ⟨w2,h2,rfl⟩;exact ⟨w1+w2,Z.add_mem h1 h2,rfl⟩
  one_mem':=⟨0,Z.zero_mem,rfl⟩
  inv_mem':=by rintro _ ⟨w,h,rfl⟩;exact ⟨-w,Z.neg_mem h,rfl⟩
lemma oZ {Z:Submodule (ZMod p) (Additive (lT p G))} {x:Abelianization G}:x∈kM Z↔∃ w∈Z,((ZK w:lT p G):Abelianization G)=x:=Vr
def abg (C:Submodule (ZMod p) (Additive (VQ p G))):Subgroup (VQ p G) where
  carrier :={v | ZC v∈C}
  mul_mem':=by intro a b ha hb;exact C.add_mem ha hb
  one_mem':=C.zero_mem
  inv_mem':=by intro a ha;exact C.neg_mem ha
lemma BW {C:Submodule (ZMod p) (Additive (VQ p G))} {v:VQ p G}:v∈abg C↔ZC v∈C:=Vr
def Bn (K:Subgroup G):Submodule (ZMod p) (Additive (VQ p G)) where
  carrier :={x | ∃ b∈K,ZC (cE p G b)=x}
  add_mem':=by rintro _ _ ⟨b1,h1,rfl⟩ ⟨b2,h2,rfl⟩;exact ⟨b1*b2,K.mul_mem h1 h2,by rw[YN,ofMul_mul]⟩
  zero_mem':=⟨1,K.one_mem,by rw[WO,ofMul_one]⟩
  smul_mem':=by rintro c _ ⟨b,hb,rfl⟩;refine ⟨b^c.val,K.pow_mem hb _,?_⟩;rw[jC,map_pow,ofMul_pow]
lemma q5 {K:Subgroup G} {x:Additive (VQ p G)}:x∈Bn (p:=p) K↔∃ b∈K,ZC (cE p G b)=x:=Vr
lemma IT [Finite G]:ZB (Abelianization G)=ZB (VQ p G)*ZB (kS p G (cD p G)):=Xg _
lemma G8 [Finite G]:ZB (Abelianization G)≤ZB (kS p G (cD p G))*ZB (lT p G):=by have:Finite (Abelianization G):=Zl _ jO;have h:=jN (λx:Abelianization G=>x^p) (ZB (lT p G)) (by intro a;let g:{a':Abelianization G// a' ^p=a^p}→lT p G:=(λy=> ⟨y.1*a⁻¹,by rw[Zn,powMonoidHom_apply,OY,inv_pow,y.2,mul_inv_cancel]⟩);have hg:Zv g:=(by intro y y' KG;apply Zm;have h1:y.1*a⁻¹=y'.1*a⁻¹:= congrArg Y4 KG;exact Wd h1);exact Z8 g hg);have gG:ZF (λx:Abelianization G=>x^p)⊆((kS p G (cD p G):Subgroup (Abelianization G)):Set (Abelianization G)):=(by rintro _ ⟨x,rfl⟩;exact ZO (Uj.mpr ⟨x,rfl⟩));have hr :ZB (ZF (λx:Abelianization G=>x^p))≤ZB ((kS p G (cD p G):Subgroup (Abelianization G)):Set (Abelianization G)):=Nat.card_mono (Zb _) gG;exact h.trans (Zi _ hr)
lemma Fy [Finite G]:ZB (WH (eJ (p:=p) (G:=G)))≤ZB (kS p G (cD p G)):=by have:Finite (Abelianization G):=Zl _ jO;let g:WH (eJ (p:=p) (G:=G))→kS p G (cD p G):=(λw=> ⟨((Additive.toMul w.1:lT p G):Abelianization G),by have h0:eJ (p:=p) (G:=G) w.1=0:=WK.mp w.2;have h1:((((ZK w.1:lT p G):Abelianization G)):Abelianization G⧸kS p G (cD p G))=1:= congrArg ZK h0;exact (Yc _).mp h1⟩);have hg:Zv g:=(by intro w w' h;apply Zm;have h1:((ZK w.1:lT p G):Abelianization G)=((ZK w'.1:lT p G):Abelianization G):= congrArg (λx:kS p G (cD p G)=> (x:Abelianization G)) h;exact ZK.injective (Zm h1));exact Z8 g hg
lemma zA [Finite G] (H:Subgroup G) {s:ℕ} (Mj:ZP H=s):∃ u:Fin s→G,ZA (ZF u)=H:=by obtain ⟨x,hx⟩:=nT H;refine ⟨λi=>x i.val,?_⟩;have e:ZF (λi:Fin s=>x i.val)=x '' ZJ (ZP H):=(by rw[Mj];ext y;constructor;(· rintro ⟨i,rfl⟩;exact ⟨i.val,i.isLt,rfl⟩);· rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩);rw[e,hx]
lemma KR [Finite G] (hG:IsPGroup p G)
    (U:Submodule (ZMod p) (Additive (VQ p G))) {r1 lam t:ℕ} (gW:ZP G=r1)
    (GS:(lcs G 1).index =p^(r1+lam)) (hU:finrank (ZMod p) U≤t):
    ∃ A B:Subgroup G,lcs G 1≤A∧lcs G 1≤B∧A⊓B=lcs G 1∧A⊔B=⊤∧
      (∀ g:G,ZC (cE p G g)∈U→ g∈B)∧(∀ a∈A,a^p∈lcs G 1)∧
      ∃ z:ℕ,r1≤z+t+lam∧ZB A=p^z*ZB (lcs G 1):=by
 have:Finite (Abelianization G):=Zl _ jO
 have:Finite (VQ p G):=Zl _ cV
 have hp2:2≤p:=hp.out.two_le
 have aaq:0<p:=hp.out.pos
 have hQ:ZB (Abelianization G)=p^(r1+lam):=uu.trans GS
 have hV:ZB (VQ p G)=p^r1:=by rw[Bc hG,gW]
 have hK:ZB (kS p G (cD p G))=p^lam:=by have h:=IT (p:=p) (G:=G);rw[hQ,hV,XX]at h;exact (Xp (Y8 aaq _) h).symm
 have hX:p^r1≤ZB (Additive (lT p G)):=by have h:=G8 (p:=p) (G:=G);rw[hQ,hK,XX,mul_comm (p^r1)]at h;exact Nat.le_of_mul_le_mul_left h (Y8 aaq _)
 have hfX:ZB (Additive (lT p G))=p^finrank (ZMod p) (Additive (lT p G)):=by rw[YO (K:=ZMod p),Xc]
 have hrX:r1≤finrank (ZMod p) (Additive (lT p G)):=by rw[hfX]at hX;exact g6 hp2 hX
 obtain ⟨Z,hZ⟩:=Wn (U.comap (eJ (p:=p) (G:=G)))
 have hZT:=Wq hZ
 have adO:ZB (U.comap (eJ (p:=p) (G:=G)))≤ZB U*ZB (WH (eJ (p:=p) (G:=G))):=by have h:=jN (λx:U.comap (eJ (p:=p) (G:=G))=>eJ x.1) (Nat.card (WH (eJ (p:=p) (G:=G)))) (by intro a;let g:{a':U.comap (eJ (p:=p) (G:=G))//eJ a'.1=eJ a.1}→ WH (eJ (p:=p) (G:=G)):=(λy=> ⟨y.1.1 - a.1,by rw[WK,map_sub,y.2,sub_self]⟩);have hg:Zv g:=(by intro y y' KG;have h1:y.1.1 - a.1=y'.1.1 - a.1:= congrArg Y4 KG;exact Zm (Zm (sub_left_injective h1)));exact Z8 g hg);have gG:ZF (λx:U.comap (eJ (p:=p) (G:=G))=>eJ x.1)⊆(U:Set (Additive (VQ p G))):=(by rintro _ ⟨x,rfl⟩;exact x.2);have hr :ZB (ZF (λx:U.comap (eJ (p:=p) (G:=G))=>eJ x.1))≤ZB (U:Set (Additive (VQ p G))):=Nat.card_mono (Zb _) gG;exact h.trans (Zi _ hr)
 have hfT:ZB (U.comap (eJ (p:=p) (G:=G)))=p^finrank (ZMod p) (U.comap (eJ (p:=p) (G:=G))):=by rw[YO (K:=ZMod p),Xc]
 have hfU:ZB U=p^finrank (ZMod p) U:=by rw[YO (K:=ZMod p),Xc]
 have KM:ZB U≤p^t:=by rw[hfU];exact Zq aaq hU
 have afX:finrank (ZMod p) (U.comap (eJ (p:=p) (G:=G)))≤t+lam:=by have h1:ZB (U.comap (eJ (p:=p) (G:=G)))≤p^t *p^lam:=adO.trans (Zw KM ((Fy (p:=p) (G:=G)).trans hK.le));rw[hfT, ← XX]at h1;exact g6 hp2 h1
 have hz:r1≤finrank (ZMod p) Z+t+lam:=by omega
 have ac1:∀ w∈Z,eJ (p:=p) (G:=G) w∈U→w=0:=by intro w hw hwU;have cQ:w∈U.comap (eJ (p:=p) (G:=G))⊓Z:=WM.mpr ⟨hwU,hw⟩;rw[hZ.inf_eq_bot,WL]at cQ;exact cQ
 have hZU:Z.map (eJ (p:=p) (G:=G))⊓U=⊥:=by rw[eq_bot_iff];intro v hv;obtain ⟨Qk,hv2⟩:=WM.mp hv;obtain ⟨w,hw,rfl⟩:=Xi.mp Qk;rw[ac1 w hw hv2,map_zero];exact X9 _
 obtain ⟨C0,Mm⟩:=Wn (Z.map (eJ (p:=p) (G:=G))⊔U)
 have r5:Z.map (eJ (p:=p) (G:=G))⊔(U⊔C0)=⊤:=by rw[← sup_assoc];exact Mm.sup_eq_top
 have afj:Z.map (eJ (p:=p) (G:=G))⊓(U⊔C0)=⊥:=by have d1:=Yr (Z.map (eJ (p:=p) (G:=G))) U;rw[hZU,finrank_bot]at d1;have d2:=Wq Mm;have d3:=Yr U C0;have d4:=Yr (Z.map (eJ (p:=p) (G:=G))) (U⊔C0);rw[r5,TU]at d4;rw[← Submodule.finrank_eq_zero];omega
 have hA1:lcs G 1≤(kM Z).comap ZH:=by intro g hg;exact Ze.mpr (oZ.mpr ⟨0,Z.zero_mem,(jP.mpr hg).symm⟩)
 have hB1:lcs G 1≤(abg (U⊔C0)).comap (cE p G):=by intro g hg;apply Ze.mpr;apply BW.mpr;rw[qN hg,ofMul_one];exact X9 _
 refine ⟨(kM Z).comap ZH,(abg (U⊔C0)).comap (cE p G),hA1,hB1,?_,?_,?_,?_,finrank (ZMod p) Z,hz,?_⟩
 ·
   refine le_antisymm ?_ (le_inf hA1 hB1)
   intro g hg
   obtain ⟨hgA,hgB⟩:=P8.mp hg
   obtain ⟨w,hw,hwg⟩:= oZ.mp (Ze.mp hgA)
   have hψ:eJ w=ZC (cE p G g):=NG hwg
   have afF:ZC (cE p G g)∈U⊔C0:=BW.mp (Ze.mp hgB)
   have hψC:eJ w∈U⊔C0:=by rw[hψ];exact afF
   have cQ:eJ w∈Z.map (eJ (p:=p) (G:=G))⊓(U⊔C0):=WM.mpr ⟨Wl hw,hψC⟩
   rw[afj,WL]at cQ
   have hw0:w=0:=ac1 w hw (by rw[cQ]; exact U.zero_mem)
   have h1:ZH g=1:=by have h2:=hwg;subst hw0;exact h2.symm
   exact jP.mp h1
 ·
   rw[Yo]
   intro g _
   have hv:ZC (cE p G g)∈Z.map (eJ (p:=p) (G:=G))⊔(U⊔C0):=by rw[r5];exact XD
   obtain ⟨y,hy,c,hc,hyc⟩:=TQ.mp hv
   obtain ⟨w,hw,rfl⟩:=Xi.mp hy
   obtain ⟨a,ha⟩:=jO ((ZK w:lT p G):Abelianization G)
   have haA:a∈(kM Z).comap ZH:=Ze.mpr (oZ.mpr ⟨w,hw,ha.symm⟩)
   have hψ:eJ w=ZC (cE p G a):=NG ha.symm
   have e:ZC (cE p G (a⁻¹*g))= c:=by rw[YN,WA,ofMul_mul,ofMul_inv, ← hψ, ← hyc,neg_add_cancel_left]
   have hb:a⁻¹*g∈(abg (U⊔C0)).comap (cE p G):=by apply Ze.mpr;apply BW.mpr;rw[e];exact hc
   have hm:=VO haA hb
   rwa[mul_inv_cancel_left]at hm
 ·
   intro g hg
   exact Ze.mpr (BW.mpr (RM hg))
 ·
   intro a ha
   obtain ⟨w, -,hwa⟩:= oZ.mp (Ze.mp ha)
   apply jP.mp
   rw[map_pow, ← hwa]
   exact aaf _
 ·
   have hZQ:ZB (kM Z)=ZB Z:=by symm;apply YA;refine T9 (λw:Z=> (⟨((ZK w.1:lT p G):Abelianization G),oZ.mpr ⟨w.1,w.2,rfl⟩⟩:kM Z)) ⟨?_,?_⟩;(· intro w w' h;have h1:((ZK w.1:lT p G):Abelianization G)=((ZK w'.1:lT p G):Abelianization G):= congrArg (λx:kM Z=> (x:Abelianization G)) h;exact Zm (ZK.injective (Zm h1)));· rintro ⟨x,hx⟩;obtain ⟨w,hw,rfl⟩:= oZ.mp hx;exact ⟨⟨w,hw⟩,rfl⟩
   have hZc:ZB Z=p^finrank (ZMod p) Z:=by rw[YO (K:=ZMod p),Xc]
   have e1:=Zr ((kM Z).comap ZH)
   have e2:((kM Z).comap ZH).index =(kM Z).index:=Wz (H:=kM Z) jO
   have e3:=Zr (kM Z)
   have e4:=Zr (lcs G 1)
   have hcQ:=uu (G:=G)
   have:Finite (Abelianization G⧸kM Z):=Zl (λx:Abelianization G=> (x:Abelianization G⧸kM Z)) Z1
   have mC:0< (kM Z).index:=Xj Te
   rw[e2]at e1
   rw[← hZc, ← hZQ]
   apply YS mC
   rw[e1, ← e4, ← hcQ, ← e3]
   ring
lemma Dw {A B:Subgroup G} (hB:lcs G 1≤B) (r5:A⊔B=⊤) (Qj:∀ a∈A,a^p∈lcs G 1):cD p G≤B:=by have hcB:commutator G≤B:=(by rw[dE];exact hB);have:B.Normal:= o_ hcB;refine sup_le ?_ hcB;rw[ZE];rintro _ ⟨g,rfl⟩;have hg:g∈A⊔B:=(by rw[r5];exact ZQ g);obtain ⟨a,ha,b,hb,rfl⟩:=Subgroup.mem_sup_of_normal_right.mp hg;have h1:ZH ((a*b)^p*(b^p)⁻¹)=1:=(by rw[YN,WA,map_pow,map_pow,YN,OY, ← map_pow ZH a p,jP.mpr (Qj a ha),W6,mul_inv_cancel]);have h2:(a*b)^p*(b^p)⁻¹∈B:=hB (jP.mp h1);have h3:=B.mul_mem h2 (B.pow_mem hb p);rwa[RD]at h3
lemma KV [Finite G] (hG:IsPGroup p G) {A B:Subgroup G} (Nq:A⊓B=lcs G 1) (hB:lcs G 1≤B) (r5:A⊔B=⊤) (Qj:∀ a∈A,a^p∈lcs G 1) (U:Submodule (ZMod p) (Additive (VQ p G))) (hUB:∀ x∈U,∃ b∈B,ZC (cE p G b)=x) {z:ℕ} (hz:ZB A=p^z*ZB (lcs G 1)):z+finrank (ZMod p) U≤ZP G:=by
 have:Finite (VQ p G):=Zl _ cV;have hp2:2≤p:=hp.out.two_le;have hΦ:=Dw hB r5 Qj;have key:∀ a∈A,∀ b∈B,cE p G a= cE p G b→a∈lcs G 1:=by intro a ha b hb hab;have h1:a*b⁻¹∈B:=hΦ (wA.mp hab);have h2:a∈B:=(by have h3:=B.mul_mem h1 hb;rwa[RD]at h3);rw[← Nq];exact P8.mpr ⟨ha,h2⟩
 have abM:ZB A≤
     ZB (ZF (λa:A=>ZC (cE p G (a:G))))*
       ZB (lcs G 1):=by
   apply jN
   intro a
   let g:{a':A//ZC (cE p G (a':G))=ZC (cE p G (a:G))}→lcs G 1:=λy=> ⟨(y.1:G)*(a:G)⁻¹,key _ (A.mul_mem y.1.2 (A.inv_mem a.2)) 1 B.one_mem (by rw[WO,YN,WA,RA];exact ZC.injective y.2)⟩
   have hg:Zv g:=by intro y y' KG;have h1:(y.1:G)*(a:G)⁻¹=(y'.1:G)*(a:G)⁻¹:= congrArg Y4 KG;exact Zm (Zm (Wd h1))
   exact Z8 g hg
 have hR:p^z≤ZB (ZF (λa:A=>ZC (cE p G (a:G)))):=by rw[hz]at abM;exact Rj abM XM
 have eW:Zv
     (fun q:ZF (λa:A=>ZC (cE p G (a:G)))×U=>
       (q.1:Additive (VQ p G))+(q.2:Additive (VQ p G))):=by
   rintro ⟨⟨x,a,rfl⟩,y⟩ ⟨⟨x',a',rfl⟩,y'⟩ h
   have h':ZC (cE p G (a:G))+(y:Additive (VQ p G))=ZC (cE p G (a':G))+(y':Additive (VQ p G)):=h
   have hd:ZC (cE p G (a:G)) - ZC (cE p G (a':G))=(y':Additive (VQ p G)) - y:=by rw[sub_eq_sub_iff_add_eq_add,h',add_comm]
   have hd':ZC (cE p G ((a:G)*(a':G)⁻¹))=(y':Additive (VQ p G)) - y:=by rw[YN,WA,ofMul_mul,ofMul_inv, ← sub_eq_add_neg];exact hd
   obtain ⟨b,hb,hbe⟩:=hUB _ (U.sub_mem y'.2 y.2)
   have hpa:cE p G ((a:G)*(a':G)⁻¹)= cE p G b:=ZC.injective (hd'.trans hbe.symm)
   have h1:=key _ (A.mul_mem a.2 (A.inv_mem a'.2)) b hb hpa
   have h2:cE p G ((a:G)*(a':G)⁻¹)=1:=qN h1
   have haa:cE p G (a:G)= cE p G (a':G):=by rw[YN,WA,RA]at h2;exact h2
   have hxa:ZC (cE p G (a:G))=ZC (cE p G (a':G)):= congrArg ZC haa
   have KG:(y:Additive (VQ p G))=y':=by rw[hxa]at h';exact add_left_cancel h'
   exact Vv (Zm hxa) (Zm KG)
 have c_:=Z8 _ eW;rw[W3]at c_;have hUc:ZB U=p^finrank (ZMod p) U:=(by rw[YO (K:=ZMod p),Xc]);have hVc:ZB (Additive (VQ p G))=p^ZP G:=Bc hG;rw[hUc,hVc]at c_;have h3:p^(z+finrank (ZMod p) U)≤p^ZP G:=(by rw[XX];exact (Zi _ hR).trans c_);exact g6 hp2 h3
end Summand
section Mult3Cover
variable {m r1 r2 s lam m2 m3 r3 z k:ℕ}
lemma IQ {G:FiniteGrp.{0}} (hG:G∈fF m r1 r2 s lam m2 m3 r3 z k):z+s≤ r1:=by have:Fact (WU 2):=⟨Zk⟩;obtain ⟨hc,H,hH,Mj, -,A,B, -,hB,Nq,r5,hHB,Qj,hAc⟩:=hG;obtain ⟨c_, -, -,gW, -,hs, -,s7, -⟩:=(j5 G).mp hc;have hP:IsPGroup 2 G:=Z9 c_;obtain ⟨u,hu⟩:=zA H Mj;have dC:lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔lcs G 2:=(by rw[hu];exact hH.le);have Bz:=(jp hP u dC hs.symm).2;have cT:bY (p:=2) u≤Bn (p:=2) B:=(by unfold bY;rw[YQ];rintro _ ⟨i,rfl⟩;exact (q5 (p:=2) (K:=B)).mpr ⟨u i,hHB (by rw[← hu]; exact ZD ⟨i,rfl⟩),rfl⟩);have hUB:∀ x∈bY (p:=2) u,∃ b∈B,ZC (cE 2 G b)=x:=(λx hx =>q5.mp (cT hx));have hz:ZB A=2^z*ZB (lcs G 1):=hAc.trans (congrArg (λx =>2^z*x) s7.symm);have h:=KV hP Nq hB r5 Qj (bY (p:=2) u) hUB hz;rw[Bz,gW]at h;exact h
lemma Io {G:FiniteGrp.{0}} (hG:G∈eO m r1 r2 s lam m2 m3 r3) (H:Subgroup G) (hH:(⊤:Subgroup G).lowerCentralSeries 1=⁅H,H⁆⊔(⊤:Subgroup G).lowerCentralSeries 2) (Mj:ZP H=s):∃ z k:ℕ,r1≤z+s+lam∧z+s≤ r1∧G∈fF m r1 r2 s lam m2 m3 r3 z k:=by have:Fact (WU 2):=⟨Zk⟩;have hG0:=hG;obtain ⟨c_, -, -,gW, -, -,GS,s7, -, -⟩:=hG;have hP:IsPGroup 2 G:=Z9 c_;obtain ⟨u,hu⟩:=zA H Mj;have acz:finrank (ZMod 2) (bY (p:=2) u)≤ s:=(by have h2:finrank (ZMod 2) (bY (p:=2) u)≤Zy (Fin s):= finrank_range_le_card (λi=>ZC (cE 2 G (u i)));rw[Z3]at h2;exact h2);obtain ⟨A,B,hA,hB,Nq,r5,hUB,Qj,z,hz,hAc⟩:=KR hP (bY (p:=2) u) gW GS acz;have hHB:H≤B:=(by intro h hh;apply hUB;exact y5 (p:=2) u (by rw[hu]; exact hh));have Er :=v7 hP u;rw[hu,gW]at Er;have cQ:G∈fF m r1 r2 s lam m2 m3 r3 z (finrank (ZMod 2) (dQ (b9 (p:=2) (G:=G)) (bY (p:=2) u))):=⟨hG0,H,hH,Mj,Er,A,B,hA,hB,Nq,r5,hHB,Qj,hAc.trans (congrArg (λx =>2^z*x) s7)⟩;exact ⟨z,_,hz,IQ cQ,cQ⟩
lemma BJ {G:FiniteGrp.{0}} (hG:G∈eO m r1 r2 s lam m2 m3 r3):∃ z k:ℕ,r1≤z+s+lam∧z+s≤ r1∧G∈fF m r1 r2 s lam m2 m3 r3 z k:=by
 have dY:{k | ∃ H:Subgroup G,(⊤:Subgroup G).lowerCentralSeries 1=
     ⁅H,H⁆⊔(⊤:Subgroup G).lowerCentralSeries 2∧ZP H=k}.Nonempty:=
   ⟨_,⊤,(sup_eq_left.mpr (bC (by norm_num):lcs G 2≤lcs G 1)).symm,rfl⟩
 obtain ⟨H,hH,hk⟩:=Ww dY;have hG0:=hG;obtain ⟨-, -, -, -, -,hs, -⟩:=hG0;exact Io hG H hH (hk.trans hs)
end Mult3Cover
end Mult3
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section NSer
variable {G:Type u} [Group G]
structure afI (F:ℕ→ Subgroup G):Prop where
  normal:∀ i,(F i).Normal
  succ_le:∀ i,F (i+1)≤F i
  afJ:∀ a b,⁅F a,F b⁆≤F (a+b+1)
variable {F:ℕ→ Subgroup G}
lemma Qo (g:G):g∈lcs G 0:=by rw[lcs_zero];exact ZQ g
abbrev grK (F:ℕ→ Subgroup G) (i:ℕ):Subgroup (F i):=(F (i+1)).subgroupOf (F i)
abbrev GrL (F:ℕ→ Subgroup G) (i:ℕ):Type u:=Additive (jM 0 (F i) (grK F i))
instance ael [Finite G] (F:ℕ→ Subgroup G) (i:ℕ):Finite (GrL F i):=by have:Finite (jM 0 (F i) (grK F i)):=Zl _ (j9 (p:=0) (grK F i));exact inferInstanceAs (Finite (Additive (jM 0 (F i) (grK F i))))
section Remark26
variable {p:ℕ}
end Remark26
lemma aZ.sD {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G} (S:aZ p a g) (i:Fin c) (j v:Fin (r i)) (h:j.val≤v.val):(S.dG ⟨i,j⟩ ⟨i,v⟩).val=0:=S.D3.supp ⟨i,j⟩ ⟨i,v⟩ (Um _) (λh'=> (not_lt.mpr h) h'.2)
lemma tJ {i n:ℕ} (X:Fin n→G) (hX:∀ v,X v∈lcs G i) (d6:ZA (ZF λv=> (YC (⟨X v,hX v⟩:lcs G i):fo G i))=⊤):lcs G i≤ZA (ZF X)⊔lcs G (i+1):=by
  intro x hx;have QE:(ZA (ZF λv=> (⟨X v,hX v⟩:lcs G i))).map (ZG ((lcs G (i+1)).subgroupOf (lcs G i)))=⊤:=by rw[XV, ← Wi];exact d6
  have cQ:ZG ((lcs G (i+1)).subgroupOf (lcs G i)) (⟨x,hx⟩:lcs G i)∈
      (ZA (ZF λv=> (⟨X v,hX v⟩:lcs G i))).map
        (ZG ((lcs G (i+1)).subgroupOf (lcs G i))):=by
    rw[QE]
    exact ZQ _
  obtain ⟨y,hy,hyx⟩:=Zp.mp cQ;rw[Yh,Yh,W5,ZU]at hyx;have cT:(ZA (ZF λv=> (⟨X v,hX v⟩:lcs G i))).map (lcs G i).subtype≤ZA (ZF X):=(by rw[XV,ZE];rintro _ ⟨_,⟨v,rfl⟩,rfl⟩;exact ZD ⟨v,rfl⟩);have hyc:(y:G)∈ZA (ZF X):= cT ⟨y,hy,rfl⟩;have e:x =(y:G)*((y⁻¹*⟨x,hx⟩:lcs G i):G):=(by simp);rw[e];exact VO hyc hyx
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
lemma aaD {β1:L1→*L1→*L2} {β2:L2→*L1→*L3} (hJ:f7 β1 β2) (C:Subgroup L1) (ad2:ZA {w | ∃ u∈C,∃ v∈C,β1 u v=w}=⊤) (Cv:ZA {w | ∃ z x,β2 z x =w}=⊤):ZA {w | ∃ z,∃ u∈C,β2 z u=w}=⊤:=by set K:=ZA {w | ∃ z,∃ u∈C,β2 z u=w} with hK;have hx:∀ x:L1,∀ z:L2,β2 z x∈K:=(by intro x;have cT:ZA {w | ∃ u∈C,∃ v∈C,β1 u v=w}≤K.comap (β2.flip x):=(by rw[ZE];rintro _ ⟨u,hu,v,hv,rfl⟩;rw[Xk,Ze,YH];have e:=hJ u v x;have hA:β2 (β1 v x) u∈K:=ZD ⟨_,u,hu,rfl⟩;have hB:β2 (β1 x u) v∈K:=ZD ⟨_,v,hv,rfl⟩;have e':β2 (β1 u v) x =(β2 (β1 v x) u*β2 (β1 x u) v)⁻¹:=(by rw[Uq]at e;exact TD e);rw[e'];exact K.inv_mem (K.mul_mem hA hB));rw[ad2]at cT;intro z;have h:= cT (ZQ z);rwa[Ze,YH]at h);rw[Yo, ← Cv,ZE];rintro _ ⟨z,x,rfl⟩;exact hx x z
lemma oG (G:Type u) [Group G]:Zt (jS G):=YP ((lcs G 3).subgroupOf (lcs G 2))
lemma JX (G:Type u) [Group G]:ZA {w | ∃ z x,Ip G z x =w}=⊤:=by set K:=ZA {w | ∃ z x,Ip G z x =w} with hK;have cT:⁅lcs G 1,(⊤:Subgroup G)⁆≤(K.comap (jS G)).map (lcs G 2).subtype:=(by rw[Subgroup.commutator_def,ZE];rintro _ ⟨w,hw,y, -,rfl⟩;refine Zp.2 ⟨v8 ⟨w,hw⟩ y,?_,rfl⟩;rw[Ze, ← rH];exact ZD ⟨_,_,rfl⟩);rw[Yo];intro q _;obtain ⟨w,rfl⟩:= oG G q;obtain ⟨w',FL,hww⟩:=Zp.1 (cT w.2);have:w'=w:=Zm hww;rw[← this];exact FL
end LfCore
section LfTransport
lemma FK {G:Type u} [Group G] {L1:Type*} [CommGroup L1]
    (e1:Abelianization G≃*L1) {r s:ℕ} (X:Fin r→G) {a:G}
    (ha:a∈ZA (X '' {j | (j:ℕ)<s})):
    e1 (ZH a)∈
      ZA ((λj=>e1 (ZH (X j))) '' {j | (j:ℕ)<s}):=by
  have cT:ZA (X '' {j | (j:ℕ)<s})≤
      (ZA ((λj=>e1 (ZH (X j))) '' {j | (j:ℕ)<s})).comap
        (e1.toMonoidHom.comp ZH):=by
    rw[ZE]
    rintro _ ⟨j,hj,rfl⟩
    rw[Xk,Ze]
    exact ZD ⟨j,hj,rfl⟩
  exact Ze.mp (cT ha)
lemma DX {G:Type u} [Group G] {L1 L2:Type*} [CommGroup L1] [CommGroup L2]
    (e1:Abelianization G≃*L1) (e2:g5 G≃*L2) {r s:ℕ} (X:Fin r→G)
    (dC:lcs G 1≤⁅ZA (X '' {j | (j:ℕ)<s}),
      ZA (X '' {j | (j:ℕ)<s})⁆⊔lcs G 2):
    Subgroup.closure {w | ∃ u∈ZA
        ((λj=>e1 (ZH (X j))) '' {j | (j:ℕ)<s}),
      ∃ u'∈ZA ((λj=>e1 (ZH (X j))) '' {j | (j:ℕ)<s}),
        q6 e1 e2 u u'=w}=⊤:=by
  set K :=ZA {w | ∃ u∈ZA
        ((λj=>e1 (ZH (X j))) '' {j | (j:ℕ)<s}),
      ∃ u'∈ZA ((λj=>e1 (ZH (X j))) '' {j | (j:ℕ)<s}),q6 e1 e2 u u'=w} with hK
  have hM:lcs G 1≤(K.comap (e2.toMonoidHom.comp (gz G))).map (lcs G 1).subtype:=by refine dC.trans (sup_le ?_ ?_);(· rw[YD];intro a ha b hb;refine Zp.2 ⟨cw a b,?_,rfl⟩;rw[Ze,Y7];have e:e2.toMonoidHom (gz G (cw a b))=q6 e1 e2 (e1 (ZH a)) (e1 (ZH b)):=(EY e1 e2 a b).symm;rw[e];exact ZD ⟨_,FK e1 X ha,_,FK e1 X hb,rfl⟩);· intro x hx;have Mh:x∈lcs G 1:=bC (by norm_num) hx;refine Zp.2 ⟨⟨x,Mh⟩,?_,rfl⟩;rw[Ze,Y7];have h1:gz G ⟨x,Mh⟩=1:=(j6 _).2 hx;rw[h1,WO];exact K.one_mem
  rw[Yo]
  intro q _
  obtain ⟨w,hw⟩:=nW (e2.symm q)
  obtain ⟨w',FL,hww⟩:=Zp.1 (hM w.2)
  have afy:w'=w:=Zm hww
  rw[afy,Ze,Y7,hw]at FL
  simpa using FL
lemma NY {G:Type u} [Group G] {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3] (e1:Abelianization G≃*L1) (e2:g5 G≃*L2) (e3:po G≃*L3):ZA {w | ∃ z x,vF e1 e2 e3 z x =w}=⊤:=by have cT:ZA {w | ∃ z x,Ip G z x =w}≤(ZA {w | ∃ z x,vF e1 e2 e3 z x =w}).comap e3.toMonoidHom:=(by rw[ZE];rintro _ ⟨z,x,rfl⟩;rw[Xk,Ze];refine ZD ⟨e2 z,e1 x,?_⟩;simp[rW]);rw[JX G]at cT;rw[Yo];intro q _;have h:= cT (ZQ (e3.symm q));rw[Ze]at h;simpa using h
lemma NV {G:Type u} [Group G] {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2]
    [CommGroup L3] (e1:Abelianization G≃*L1) (e2:g5 G≃*L2) (e3:po G≃*L3)
    {r s:ℕ} (X:Fin r→G)
    (dC:lcs G 1≤⁅ZA (X '' {j | (j:ℕ)<s}),
      ZA (X '' {j | (j:ℕ)<s})⁆⊔lcs G 2):
    Subgroup.closure {w | ∃ z,∃ u∈ZA
        ((λj=>e1 (ZH (X j))) '' {j | (j:ℕ)<s}),
      vF e1 e2 e3 z u=w}=⊤:=
  aaD (KI e1 e2 e3) _ (DX e1 e2 X dC) (NY e1 e2 e3)
def E0 {L1 L2:Type*} [CommGroup L1] [CommGroup L2] (L3:Type*) [CommGroup L3] {r :ℕ}
    (s:ℕ) (g:Fin r→ L1) (D:Finset (Fin r×Fin r)) (v:Fin r×Fin r→ L2):
    Set ((L1→*L1→*L2)×(L2→*L1→*L3)):=
  {β | g9 β.1∧
    ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
      ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
    f7 β.1 β.2∧
    ZA {w | ∃ z,∃ u∈ZA (g '' {j | (j:ℕ)<s}),β.2 z u=w}=⊤∧
    ∀ q∈D,β.1 (g q.1) (g q.2)=v q}
lemma aaO {G:Type u} [Group G] {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2]
    [CommGroup L3] (e1:Abelianization G≃*L1) (e2:g5 G≃*L2) (e3:po G≃*L3)
    {r s:ℕ} (X:Fin r→G) (g:Fin r→ L1) (hg:∀ j,e1 (ZH (X j))=g j)
    (dC:lcs G 1≤⁅ZA (X '' {j | (j:ℕ)<s}),
      ZA (X '' {j | (j:ℕ)<s})⁆⊔lcs G 2)
    (D:Finset (Fin r×Fin r)) (v:Fin r×Fin r→ L2)
    (hv:∀ q∈D,e2 (gz G (cw (X q.1) (X q.2)))=v q):
    (q6 e1 e2,vF e1 e2 e3)∈E0 L3 s g D v:=by
  have hgX:g=λj=>e1 (ZH (X j)):= funext λj=> (hg j).symm
  subst hgX
  rw[E0,UO]
  refine ⟨acJ e1 e2,DX e1 e2 X dC,KI e1 e2 e3,NV e1 e2 e3 X dC,λq hq=>?_⟩
  show q6 e1 e2 (e1 (ZH (X q.1))) (e1 (ZH (X q.2)))=v q
  rw[EY]
  exact hv q hq
end LfTransport
section LfPresent
def lA {n:ℕ} (p:ℕ) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ) (j:Fin n):Fin n→ℤ:=
  λi=>if i=j then (p:ℤ)^a j else if i<j then -(b j i:ℤ) else 0
def iJ {n:ℕ} (p:ℕ) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ):AddSubgroup (Fin n→ℤ):=AddSubgroup.closure (ZF (lA p a b))
lemma aa8 {n p:ℕ} (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ) (j:Fin n):lA p a b j j=(p:ℤ)^a j:=by unfold lA;rw[if_pos rfl]
lemma Q4 {n p:ℕ} (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ) {i j:Fin n} (h:j< i):lA p a b j i=0:=by unfold lA;rw[if_neg h.ne',if_neg (not_lt.mpr h.le)]
lemma abI {n p:ℕ} (hp:0<p) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ)
    (x :Fin n→ℤ):∃ w:Fin n→ℤ,(∀ j,0≤w j∧w j< (p:ℤ)^a j)∧
      x - w∈iJ p a b:=by
 have key:∀ k:ℕ,∃ w:Fin n→ℤ,
     (∀ j:Fin n,n≤(j:ℕ)+k→0≤w j∧w j< (p:ℤ)^a j)∧
       x - w∈iJ p a b:=by
  intro k
  induction k with
  | zero=>
    refine ⟨x,λj hj=>absurd hj (by have:=j.isLt; omega),?_⟩
    rw[sub_self]
    exact (iJ p a b).zero_mem
  | succ k ih=>
    obtain ⟨w,hw,hx⟩:=ih
    by_cases hk:k<n
    · obtain ⟨jk,aew⟩:∃ jk:Fin n,(jk:ℕ)=n - 1 - k:=⟨⟨n - 1 - k,by omega⟩,rfl⟩
      have acO:(0:ℤ)< (p:ℤ)^a jk:=Y8 (by exact_mod_cast hp) _
      obtain ⟨q,hq⟩:∃ q:ℤ,q=w jk/(p:ℤ)^a jk:=⟨_,rfl⟩
      refine ⟨w - q•lA p a b jk,λj hj=>?_,?_⟩;(· by_cases F8:j=jk;(· rw[F8];have e:(w - q•lA p a b jk) jk=w jk % (p:ℤ)^a jk:=(by rw[Sh,SD,aa8,smul_eq_mul,hq];have h:=Int.mul_ediv_add_emod (w jk) ((p:ℤ)^a jk);linear_combination -h);rw[e];exact ⟨Oy _ acO.ne',OU _ acO⟩);· have dY:(j:ℕ)≠n - 1 - k:=(λh=>F8 (YU (h.trans aew.symm)));have f8:jk<j:=XQ.mpr (by omega);have h0:(w - q•lA p a b jk) j=w j:=(by rw[Sh,SD,Q4 a b f8,smul_zero,sub_zero]);rw[h0];exact hw j (by omega));· have e:x - (w - q•lA p a b jk)=(x - w)+q•lA p a b jk:=(by abel);rw[e];have cQ:lA p a b jk∈iJ p a b:=AddSubgroup.subset_closure ⟨jk,rfl⟩;exact (iJ p a b).add_mem hx (zsmul_mem cQ q)
    · exact ⟨w,λj hj=>hw j (by omega),hx⟩
 obtain ⟨w,hw,hx⟩:=key n
 exact ⟨w,λj=>hw j (by omega),hx⟩
lemma Gw {n p:ℕ} (hp:0<p) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ):
    Zt (λe:(j:Fin n)→Fin (p^a j)=>
      (ZS (λj=> ((e j:ℕ):ℤ)):(Fin n→ℤ)⧸iJ p a b)):=by
    intro q
    obtain ⟨x,rfl⟩:=UZ q
    obtain ⟨w,hw,hxw⟩:=abI hp a b x
    have adx:∀ j,((w j).toNat:ℤ)=w j:=λj=>Int.toNat_of_nonneg (hw j).1
    have f8:∀ j,(w j).toNat<p^a j:=by intro j;have h1:((w j).toNat:ℤ)< ((p^a j:ℕ):ℤ):=(by rw[adx j,Nat.cast_pow];exact (hw j).2);exact_mod_cast h1
    refine ⟨λj=> ⟨(w j).toNat,f8 j⟩,?_⟩
    have acn:(λj=> (((w j).toNat:ℕ):ℤ))=w:= funext adx
    show ZS (λj=> (((w j).toNat:ℕ):ℤ))=ZS x
    rw[acn,O2]
    have e: -w+x =x - w:=by abel
    rw[e]
    exact hxw
lemma nI {n p:ℕ} (a:Fin n→ℕ):ZB ((j:Fin n)→Fin (p^a j))=p^∑ j,a j:=by rw[YF,OQ];simp only[Z3];rw[XF]
lemma n3 {n p:ℕ} (hp:0<p) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ):
    Finite ((Fin n→ℤ)⧸iJ p a b)∧
      ZB ((Fin n→ℤ)⧸iJ p a b)≤p^∑ j,a j:=by
 have kB:=Gw hp a b
 refine ⟨Zl _ kB,?_⟩
 rw[← nI (p:=p) a]
 exact YW _ kB
variable {L:Type*} [CommGroup L]
def jY {n:ℕ} (y:Fin n→ L):(Fin n→ℤ)→+Additive L where
  toFun x:=∑ j,x j•ZC (y j)
  map_zero':=by simp
  map_add' x x':=by simp only[Vz,add_smul,WG]
lemma zE {n:ℕ} (y:Fin n→ L) (x:Fin n→ℤ):jY y x =∑ j,x j•ZC (y j):=rfl
lemma rL {n:ℕ} (y:Fin n→ L) (j:Fin n):jY y (Y6 j 1)=ZC (y j):=by rw[zE,Uz j];(· simp);(· intro i _ hi;simp[hi]);· intro h;exact absurd (Zd j) h
lemma abC {n p:ℕ} (y:Fin n→ L) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ) (j:Fin n):
    jY y (lA p a b j)=((p:ℤ)^a j)•ZC (y j) -
      ∑ i∈Za.filter (λi=>i<j),(b j i:ℤ)•ZC (y i):=by
  have hpt:∀ i,lA p a b j i•ZC (y i)=
      (if i=j then ((p:ℤ)^a i)•ZC (y i) else 0) -
        (if i<j then (b j i:ℤ)•ZC (y i) else 0):=by
    intro i
    unfold lA
    by_cases h1:i=j
    · subst h1;simp
    · by_cases h2:i<j;(· simp[h1,h2]);· simp[h1,h2]
  rw[zE,Z5 rfl (λi _=>hpt i),R5,Finset.sum_ite_eq',if_pos (Zd j),Xn]
lemma Fe {n p:ℕ} (y:Fin n→ L) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ) (j:Fin n) (nU:(p^a j)•ZC (y j)=∑ i∈Za.filter (λi=>i<j),b j i•ZC (y i)):jY y (lA p a b j)=0:=by rw[abC, ← Nat.cast_pow,natCast_zsmul];simp only[natCast_zsmul];rw[nU,sub_self]
lemma Nb [Finite L] {n p:ℕ} (hp:0<p) (a:Fin n→ℕ)
    (b:Fin n→Fin n→ℕ) (y:Fin n→ L) (hy:ZA (ZF y)=⊤)
    (hL:ZB L=p^∑ j,a j) (nU:∀ j,jY y (lA p a b j)=0):
    ∃ φ :((Fin n→ℤ)⧸iJ p a b)≃+Additive L,
      (∀ j,φ (ZS (Y6 j 1))=ZC (y j))∧
        ∀ x,φ (ZS x)=jY y x:=by
 have cT:iJ p a b≤(jY y).ker :=by rw[iJ,AddSubgroup.closure_le];rintro _ ⟨j,rfl⟩;exact AddMonoidHom.mem_ker.2 (nU j)
 let φ:= O3 (iJ p a b) (jY y) cT
 have hs :∀ z:L,∃ x,jY y x =ZC z:=by
  let T :Subgroup L:=
    { carrier :={z | ∃ x,jY y x =ZC z}
      mul_mem':=by rintro z z' ⟨x,hx⟩ ⟨x',pO⟩;exact ⟨x+x',by rw[map_add,hx,pO,ofMul_mul]⟩
      one_mem':=⟨0,by rw[map_zero,ofMul_one]⟩
      inv_mem':=by
        rintro z ⟨x,hx⟩
        exact ⟨-x,by rw[map_neg,hx,ofMul_inv]⟩ }
  have hT:ZA (ZF y)≤T:=(by rw[ZE];rintro _ ⟨j,rfl⟩;exact ⟨Y6 j 1,rL y j⟩);rw[hy]at hT;intro z;obtain ⟨x,hx⟩:=hT (ZQ z);exact ⟨x,hx⟩
 have kB:Zt φ:=by intro z;obtain ⟨x,hx⟩:=hs (ZK z);exact ⟨ZS x,hx⟩
 obtain ⟨B5,c_⟩:=n3 hp a b
 have hLA:ZB L=ZB (Additive L):=YA ZC
 have ace:TA φ:=by refine (Tf φ).2 ⟨kB,le_antisymm ?_ ?_⟩;(· rw[← hLA,hL];exact c_);· exact YW φ kB
 refine ⟨AddEquiv.ofBijective φ ace,λj=>?_,λx =>rfl⟩
 have h1:φ (ZS (Y6 j 1))=jY y (Y6 j 1):=rfl
 show φ (ZS (Y6 j 1))=ZC (y j)
 rw[h1,rL]
lemma JR {n p:ℕ} (hp:0<p) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ)
    (φ:((Fin n→ℤ)⧸iJ p a b)≃+Additive L) (hL:ZB L=p^∑ j,a j)
    (e e':Fin n→ℕ) (he:∀ j,e j<p^a j) (he':∀ j,e' j<p^a j)
    (h :(ZS (λj=> (e j:ℤ)):(Fin n→ℤ)⧸iJ p a b)=
      ZS (λj=> (e' j:ℤ))):e=e':=by
  have c_:ZB ((j:Fin n)→Fin (p^a j))=ZB ((Fin n→ℤ)⧸iJ p a b):=by rw[nI, ← hL];exact (YA (ZC:L≃ Additive L)).trans (YA φ.toEquiv).symm
  have ace:=(Tf _).2 ⟨Gw hp a b,c_⟩
  have key:(λj=> (⟨e j,he j⟩:Fin (p^a j)))=λj=> ⟨e' j,he' j⟩:=ace.1 h
  funext j
  exact congrArg SP (congrFun key j)
end LfPresent
section LfSimsLift
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G}
lemma aZ.vO (S:aZ p a g) (i:Fin c) {x:G} (hx:x∈lcs G i):x∈Bw g i (r i):=by have h:=tJ (λv:Fin (r i)=>g ⟨i,v⟩) (λv=>S.mem ⟨i,v⟩) (S.gen i) hx;have qd:ZA (ZF λv:Fin (r i)=>g ⟨i,v⟩)≤ZA {x | ∃ v:Fin (r i),v.val< r i∧g ⟨i,v⟩=x}:=(by apply ZW;rintro _ ⟨v,rfl⟩;exact ⟨v,v.isLt,rfl⟩);exact sup_le_sup_right qd (lcs G ((i:ℕ)+1)) h
lemma aZ.oN (S:aZ p a g) (i:Fin c) {x:G}
    (hx:x∈lcs G i):
    x = cZ g (λh=> (S.nf.coord x h).val) i*
      (ZV λu:Fin c=>
        if i<u then cZ g (λh=> (S.nf.coord x h).val) u else 1).prod:=by
  obtain ⟨Ni,qg⟩:=S.nf.r7 i (r i) x (S.vO i hx)
  refine qg.symm.trans (kC c (cZ g λh=> (S.nf.coord x h).val) i λu hu=>?_)
  unfold cZ
  refine WC λz hz=>?_
  rw[XG]at hz
  obtain ⟨v,rfl⟩:=hz
  have h0:(S.nf.coord x ⟨u,v⟩).val=0:=Ni ⟨u,v⟩ (XC hu)
  show g ⟨u,v⟩^(S.nf.coord x ⟨u,v⟩).val=1
  rw[h0,XB]
def xO (hp:0<p) (i:Fin c) (e:Fin (r i)→ℕ) (he:∀ v,e v<p^a ⟨i,v⟩)
    (dc:(h:aR c r)→Fin (p^a h)):(h:aR c r)→Fin (p^a h)
  | ⟨i',v⟩=>if hh:i'=i then ⟨e (hh▸v),by subst hh; exact he v⟩
      else if i< i' then dc ⟨i',v⟩ else ⟨0,Y8 hp _⟩
lemma QY (hp:0<p) (i:Fin c) (e:Fin (r i)→ℕ) (he:∀ v,e v<p^a ⟨i,v⟩) (dc:(h:aR c r)→Fin (p^a h)) (v:Fin (r i)):(xO hp i e he dc ⟨i,v⟩).val=e v:=by rw[xO,dif_pos rfl];try rfl
lemma abl (hp:0<p) (i:Fin c) (e:Fin (r i)→ℕ) (he:∀ v,e v<p^a ⟨i,v⟩) (dc:(h:aR c r)→Fin (p^a h)) {u:Fin c} (hu:u< i) (v:Fin (r u)):(xO hp i e he dc ⟨u,v⟩).val=0:=by rw[xO,dif_neg hu.ne,if_neg (not_lt.mpr hu.le)]
lemma abS (hp:0<p) (i:Fin c) (e:Fin (r i)→ℕ) (he:∀ v,e v<p^a ⟨i,v⟩) (dc:(h:aR c r)→Fin (p^a h)) {u:Fin c} (hu:i<u) (v:Fin (r u)):xO hp i e he dc ⟨u,v⟩=dc ⟨u,v⟩:=by rw[xO,dif_neg hu.ne',if_pos hu]
lemma aZ.AG (S:aZ p a g) (hp:0<p) (i:Fin c) (e:Fin (r i)→ℕ) (he:∀ v,e v<p^a ⟨i,v⟩) {d:G} (hd:d∈lcs G ((i:ℕ)+1)) (hlast:(i:ℕ)+1<c∨lcs G ((i:ℕ)+1)=⊥) (v:Fin (r i)):(S.nf.coord ((ZV λw=>g ⟨i,w⟩^e w).prod*d) ⟨i,v⟩).val=e v:=by
  have hdi:d∈lcs G i:=bC (Xb _) hd;have ado:jD g (λh=> (S.nf.coord d h).val)=d:=(S.nf.r7 i (r i) d (S.vO i hdi)).2
  have hdc:∀ h:aR c r,h.1≤ i→(S.nf.coord d h).val=0:=by
   rcases hlast with (h1 | tA);· intro h hh;have r5:=(S.nf.r7 ⟨(i:ℕ)+1,h1⟩ (r ⟨(i:ℕ)+1,h1⟩) d (S.vO ⟨(i:ℕ)+1,h1⟩ hd)).1;exact r5 h (XC (XQ.mpr (VK (T8.mp hh))))
   · have hd1:d=1:=(by rw[tA]at hd;exact WX.mp hd);intro h _;have hZ:jD g (λh=> ((⟨0,Y8 hp _⟩:Fin (p^a h)):ℕ))=1:=(by unfold jD;refine WC (λz hz=>?_);rw[XG]at hz;obtain ⟨u,rfl⟩:=hz;unfold cZ;refine WC (λz hz=>?_);rw[XG]at hz;obtain ⟨w,rfl⟩:=hz;exact XB _);have hu:S.nf.coord (jD g (λh=> ((⟨0,Y8 hp _⟩:Fin (p^a h)):ℕ)))=λh=> ⟨0,Y8 hp _⟩:=S.nf.uniq _
     rw[hZ, ← hd1]at hu;rw[hu]
  obtain ⟨E,hE⟩:∃ E,E=xO hp i e he (S.nf.coord d):=⟨_,rfl⟩
  have hEi:∀ w,(E ⟨i,w⟩).val=e w:=(by intro w;rw[hE];exact QY hp i e he _ w);have aeK:∀ u,u< i→∀ w,(E ⟨u,w⟩).val=0:=(by intro u hu w;rw[hE];exact abl hp i e he _ hu w);have ae3:∀ u,i<u→∀ w,E ⟨u,w⟩=S.nf.coord d ⟨u,w⟩:=(by intro u hu w;rw[hE];exact abS hp i e he _ hu w);have hs:=kC c (cZ g λh=> (E h).val) i λu hu=>(by unfold cZ;refine WC (λz hz=>?_);rw[XG]at hz;obtain ⟨w,rfl⟩:=hz;show g ⟨u,w⟩^(E ⟨u,w⟩).val=1;rw[aeK u hu w,XB]);have hd':=kC c (cZ g λh=> (S.nf.coord d h).val) i λu hu=>(by unfold cZ;refine WC (λz hz=>?_);rw[XG]at hz;obtain ⟨w,rfl⟩:=hz;show g ⟨u,w⟩^(S.nf.coord d ⟨u,w⟩).val=1;rw[hdc ⟨u,w⟩ hu.le,XB]);have vh:cZ g (λh=> (S.nf.coord d h).val) i=1:=(by unfold cZ;refine WC (λz hz=>?_);rw[XG]at hz;obtain ⟨w,rfl⟩:=hz;show g ⟨i,w⟩^(S.nf.coord d ⟨i,w⟩).val=1;rw[hdc ⟨i,w⟩ YJ,XB]);have hbi:cZ g (λh=> (E h).val) i=(ZV λw=>g ⟨i,w⟩^e w).prod:=by simp only[cZ,hEi]
  have f9:(ZV λu:Fin c=>
        if i<u then cZ g (λh=> (E h).val) u else 1).prod=
      (ZV λu:Fin c=>
        if i<u then cZ g (λh=> (S.nf.coord d h).val) u else 1).prod:=by
    congr 2
    funext u
    by_cases hu:i<u
    · rw[if_pos hu,if_pos hu];simp only[cZ,ae3 u hu]
    · rw[if_neg hu,if_neg hu]
  have hdd:d=(ZV λu:Fin c=>
        if i<u then cZ g (λh=> (S.nf.coord d h).val) u else 1).prod:=by
    have h2:=ado.symm.trans hd'
    rwa[vh,W6]at h2
  have ad3 :jD g (λh=> (E h).val)=(ZV λw=>g ⟨i,w⟩^e w).prod*d:=by
    calc jD g (λh=> (E h).val)
        = cZ g (λh=> (E h).val) i*(ZV λu:Fin c=>
          if i<u then cZ g (λh=> (E h).val) u else 1).prod:=hs
      _=_:=by rw[hbi,f9, ← hdd]
  have hu:=S.nf.uniq E;rw[ad3]at hu;rw[hu];exact hEi v
lemma aZ.C7 (S:aZ p a g) (hp:0<p) (i:Fin c) (hlast:(i:ℕ)+1<c∨lcs G ((i:ℕ)+1)=⊥):ZB (fo G i)=p^∑ v:Fin (r i),a ⟨i,v⟩:=by
 have hB:∀ e:(v:Fin (r i))→Fin (p^a ⟨i,v⟩),(ZV λw=>g ⟨i,w⟩^(e w).val).prod∈lcs G i:=λe=>W8 _ λz hz=>by rw[XG]at hz;obtain ⟨w,rfl⟩:=hz;exact Xy _ (S.mem ⟨i,w⟩) _
 let β:((v:Fin (r i))→Fin (p^a ⟨i,v⟩))→ fo G i:=(λe=>YC (⟨(ZV λw=>g ⟨i,w⟩^(e w).val).prod,hB e⟩:lcs G i));have eW:Zv β:=by intro e e' hee;have aeJ:(YC (⟨(ZV λw=>g ⟨i,w⟩^(e w).val).prod,hB e⟩:lcs G i):fo G i)=YC (⟨(ZV λw=>g ⟨i,w⟩^(e' w).val).prod,hB e'⟩:lcs G i):=hee;have h1:=ZU.mp (W5.mp aeJ);have hd:((ZV λw=>g ⟨i,w⟩^(e w).val).prod)⁻¹*(ZV λw=>g ⟨i,w⟩^(e' w).val).prod∈lcs G ((i:ℕ)+1):=h1;funext v;apply YU;have l8:=S.AG hp i (λw=> (e w).val) (λw=> (e w).isLt) hd hlast v;have vX:=S.AG hp i (λw=> (e' w).val) (λw=> (e' w).isLt) (Yn _) hlast v;beta_reduce at l8 vX;rw[Ud]at vX;rw[mul_inv_cancel_left]at l8;exact l8.symm.trans vX
 have kB : Zt β:=by
  intro q;obtain ⟨⟨x,hx⟩,rfl⟩:=Z1 q;refine ⟨λw=>S.nf.coord x ⟨i,w⟩,?_⟩;show (YC _:fo G i)=YC _;rw[W5,ZU];have hl:=S.oN i hx;have f9:=mo g S.mem (λh=> (S.nf.coord x h).val) i;show (cZ g (λh=> (S.nf.coord x h).val) i)⁻¹*x∈lcs G ((i:ℕ)+1)
  have e1 : (cZ g (λh=> (S.nf.coord x h).val) i)⁻¹*x =
      (ZV λu:Fin c=>if i<u then
        cZ g (λh=> (S.nf.coord x h).val) u else 1).prod:=by
    calc _ = (cZ g (λh=> (S.nf.coord x h).val) i)⁻¹*
          (cZ g (λh=> (S.nf.coord x h).val) i*(ZV λu:Fin c=>
            if i<u then cZ g (λh=> (S.nf.coord x h).val) u else 1).prod):=by
          rw[← hl]
      _=_:=inv_mul_cancel_left _ _
  rw[e1];exact f9
 rw[← YA (T9 β ⟨eW,kB⟩),YF,OQ];simp only[Z3];rw[XF]
lemma H7 {K:Subgroup G} {M:Type*} [Monoid M] (π:K→*M) {n:ℕ} (f:Fin n→G) (hf:∀ v,f v∈K) (h:(ZV f).prod∈K):π ⟨(ZV f).prod,h⟩=(ZV λv=>π ⟨f v,hf v⟩).prod:=by have e:(⟨(ZV f).prod,h⟩:K)=(ZV λv=> (⟨f v,hf v⟩:K)).prod:=(by apply Zm;rw[SubmonoidClass.coe_list_prod,UE];try rfl);rw[e,Rr,UE];try rfl
lemma aZ.p7 (S:aZ p a g) (i:Fin c) {L:Type*} [CommGroup L] (π:lcs G i→*L) (kq:∀ x:lcs G i,(x:G)∈lcs G ((i:ℕ)+1)→π x =1) (e:Fin (r i)→ℕ) {d:G} (hd:d∈lcs G ((i:ℕ)+1)) {x:G} (hx:x∈lcs G i) (DY:x =(ZV λv=>g ⟨i,v⟩^e v).prod*d):π ⟨x,hx⟩=∏ v,π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩^e v:=by
  have hf:∀ v,g ⟨i,v⟩^e v∈lcs G i:=λv=>Xy _ (S.mem ⟨i,v⟩) _
  have hB:(ZV λv=>g ⟨i,v⟩^e v).prod∈lcs G i:=W8 _ λz hz=>(by rw[XG]at hz;obtain ⟨v,rfl⟩:=hz;exact hf v);have hdi:d∈lcs G i:=bC (Xb _) hd;have e1:(⟨x,hx⟩:lcs G i)=⟨_,hB⟩*⟨d,hdi⟩:=Zm DY;rw[e1,YN,kq ⟨d,hdi⟩ hd,Ud,H7 π _ hf hB,O1];refine Tw rfl (λv _=>?_);rw[← map_pow];exact congrArg π (Zm (by simp))
lemma aZ.abB (S:aZ p a g) (i:Fin c) {L:Type*} [CommGroup L]
    (π:lcs G i→*L) (kq:∀ x:lcs G i,(x:G)∈lcs G ((i:ℕ)+1)→π x =1)
    (j:Fin (r i)):
    π ⟨g ⟨i,j⟩,S.mem ⟨i,j⟩⟩^(p^a ⟨i,j⟩)=
      ∏ v∈Za.filter (λv:Fin (r i)=>v<j),
        π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩^(S.dG ⟨i,j⟩ ⟨i,v⟩).val:=by
  have hpow:=S.D3.pow i j
  have f9:=mo g S.mem (λh=> (S.dG ⟨i,j⟩ h).val) i
  have cQ:g ⟨i,j⟩^p^a ⟨i,j⟩∈lcs G i:=Xy _ (S.mem ⟨i,j⟩) _
  have hb:=S.p7 i π kq (λv=> (S.dG ⟨i,j⟩ ⟨i,v⟩).val) f9 cQ hpow
  rw[← map_pow]
  have e1:(⟨g ⟨i,j⟩,S.mem ⟨i,j⟩⟩:lcs G i)^(p^a ⟨i,j⟩)=⟨_,cQ⟩:=Zm (V6 _ _)
  rw[e1,hb,Finset.prod_filter]
  refine Tw rfl λv _=>?_
  by_cases hv:v<j
  · rw[if_pos hv]
  · rw[if_neg hv,S.sD i j v (not_lt.mp hv),XB]
lemma aZ.vI (S:aZ p a g) (hp:0<p) (i:Fin c) (hlast:(i:ℕ)+1<c∨lcs G ((i:ℕ)+1)=⊥) {L:Type*} [CommGroup L] (π:lcs G i→*L) (hπ:Zt π) (kq:∀ x:lcs G i,π x =1↔(x:G)∈lcs G ((i:ℕ)+1)):ZB L=p^∑ v:Fin (r i),a ⟨i,v⟩:=by have adW:π.ker=(lcs G ((i:ℕ)+1)).subgroupOf (lcs G i):=(by ext x;rw[Zn,ZU,kq]);rw[← S.C7 hp i hlast];exact (YA ((QuotientGroup.quotientMulEquivOfEq adW).symm.trans (Xt π hπ)).toEquiv).symm
lemma aZ.tD (S:aZ p a g) (hp:0<p) (i:Fin c)
    (hlast:(i:ℕ)+1<c∨lcs G ((i:ℕ)+1)=⊥) {L:Type*} [CommGroup L] [Finite L]
    (π:lcs G i→*L) (hπ:Zt π)
    (kq:∀ x:lcs G i,π x =1↔(x:G)∈lcs G ((i:ℕ)+1))
    (b:Fin (r i)→Fin (r i)→ℕ) (hb:∀ j v,(S.dG ⟨i,j⟩ ⟨i,v⟩).val=b j v):
    ∃ φ :((Fin (r i)→ℤ)⧸iJ p (λv=>a ⟨i,v⟩) b)≃+Additive L,
      ∀ x:Fin (r i)→ℤ,φ (ZS x)=
        jY (λv=>π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩) x:=by
  have acN:∀ x:lcs G i,(x:G)∈lcs G ((i:ℕ)+1)→π x =1:=λx hx => (kq x).2 hx
  have d6:ZA (ZF λv=>π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩)=⊤:=by rw[Yo];intro z _;obtain ⟨⟨x,hx⟩,rfl⟩:=hπ z;rw[S.p7 i π acN (λv=> (S.nf.coord x ⟨i,v⟩).val) (mo g S.mem (λh=> (S.nf.coord x h).val) i) hx (S.oN i hx)];exact Subgroup.prod_mem _ λv _=>Xy _ (ZD (SH v)) _
  have c_:=S.vI hp i hlast π hπ kq
  have nU:∀ j,jY (λv=>π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩) (lA p (λv=>a ⟨i,v⟩) b j)=0:=by intro j;apply Fe;beta_reduce;rw[← ofMul_pow,S.abB i π acN j,ofMul_prod];simp only[ofMul_pow,hb]
  obtain ⟨φ, -,hφ⟩:=Nb hp _ b _ d6 c_ nU
  exact ⟨φ,hφ⟩
lemma aZ.qW (S:aZ p a g) (i:Fin c) {L:Type*}
    [CommGroup L] (π:lcs G i→*L)
    (kq:∀ x:lcs G i,(x:G)∈lcs G ((i:ℕ)+1)→π x =1)
    (b:Fin (r i)→Fin (r i)→ℕ)
    (φ:((Fin (r i)→ℤ)⧸iJ p (λv=>a ⟨i,v⟩) b)≃+Additive L)
    (hφ:∀ x:Fin (r i)→ℤ,φ (ZS x)=jY (λv=>π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩) x) {x:G} (hx:x∈lcs G i):
    φ (ZS (λv=> ((S.nf.coord x ⟨i,v⟩:ℕ):ℤ)))=
      ZC (π ⟨x,hx⟩):=by
  rw[hφ,zE,S.p7 i π kq (λv=> (S.nf.coord x ⟨i,v⟩).val) (mo g S.mem (λh=> (S.nf.coord x h).val) i) hx (S.oN i hx),ofMul_prod]
  simp only[ofMul_pow,natCast_zsmul]
lemma aZ.MA [Finite G] (S:aZ p a g) (hp:0<p) (h0:0<c)
    (hlast:1<c∨lcs G 1=⊥) (b:Fin (r ⟨0,h0⟩)→Fin (r ⟨0,h0⟩)→ℕ)
    (hb:∀ j v,(S.dG ⟨⟨0,h0⟩,j⟩ ⟨⟨0,h0⟩,v⟩).val=b j v):
    ∃ φ :((Fin (r ⟨0,h0⟩)→ℤ)⧸iJ p (λv=>a ⟨⟨0,h0⟩,v⟩) b)≃+
        Additive (Abelianization G),
      ∀ x,φ (ZS x)=jY (λv=>
        (ZH.comp (lcs G 0).subtype) ⟨g ⟨⟨0,h0⟩,v⟩,S.mem ⟨⟨0,h0⟩,v⟩⟩) x:=by
  refine S.tD hp ⟨0,h0⟩ hlast (ZH.comp (lcs G 0).subtype) ?_ ?_ b hb
  · intro z;obtain ⟨x,rfl⟩:=jI z;exact ⟨⟨x,Qo x⟩,rfl⟩
  · intro x;rw[Y7,UU, ← Zn,X4,dE];try exact Vr
lemma aZ.Nh [Finite G] (S:aZ p a g) (hp:0<p) (h1:1<c) (hlast:2<c∨lcs G 2=⊥) (b:Fin (r ⟨1,h1⟩)→Fin (r ⟨1,h1⟩)→ℕ) (hb:∀ j v,(S.dG ⟨⟨1,h1⟩,j⟩ ⟨⟨1,h1⟩,v⟩).val=b j v):∃ φ:((Fin (r ⟨1,h1⟩)→ℤ)⧸iJ p (λv=>a ⟨⟨1,h1⟩,v⟩) b)≃+Additive (g5 G),∀ x,φ (ZS x)=jY (λv=>gz G ⟨g ⟨⟨1,h1⟩,v⟩,S.mem ⟨⟨1,h1⟩,v⟩⟩) x:=S.tD hp ⟨1,h1⟩ hlast (gz G) nW (λx =>j6 x) b hb
lemma aZ.MG [Finite G] (S:aZ p a g) (hp:0<p) (h2:2<c) (hlast:3<c∨lcs G 3=⊥) (b:Fin (r ⟨2,h2⟩)→Fin (r ⟨2,h2⟩)→ℕ) (hb:∀ j v,(S.dG ⟨⟨2,h2⟩,j⟩ ⟨⟨2,h2⟩,v⟩).val=b j v):∃ φ:((Fin (r ⟨2,h2⟩)→ℤ)⧸iJ p (λv=>a ⟨⟨2,h2⟩,v⟩) b)≃+Additive (po G),∀ x,φ (ZS x)=jY (λv=>jS G ⟨g ⟨⟨2,h2⟩,v⟩,S.mem ⟨⟨2,h2⟩,v⟩⟩) x:=S.tD hp ⟨2,h2⟩ hlast (jS G) (oG G) (λx =>jX x) b hb
end LfSimsLift
section LfFiber
variable {p:ℕ}
def jq {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (D:a8 m) (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):Set (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):={C | ∃ G∈T,dS hp m G (⟨D,(B,C)⟩:b7 p m)}
end LfFiber
section LfLead
def dM {Q L:Type*} [AddCommGroup Q] [CommGroup L] (φ:Q≃+Additive L):
    L≃*Multiplicative Q where
  toFun x:=Zo (φ.symm (ZC x))
  invFun y:=ZK (φ (V9 y))
  left_inv x:=by simp
  right_inv y:=by simp
  map_mul' x y:=by show Zo (φ.symm (ZC x+ZC y))=_;exact (congrArg Zo (map_add φ.symm _ _)).trans (ofAdd_add _ _)
lemma N7 {Q L:Type*} [AddCommGroup Q] [CommGroup L] (φ:Q≃+Additive L) (x:L):dM φ x =Zo (φ.symm (ZC x)):=rfl
lemma zv {Q L:Type*} [AddCommGroup Q] [CommGroup L] (φ:Q≃+Additive L) {x:L} {q:Q} (h:φ q=ZC x):dM φ x =Zo q:=by rw[N7, ← h,AddEquiv.symm_apply_apply]
abbrev kV {n:ℕ} (p:ℕ) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ):Type:=(Fin n→ℤ)⧸iJ p a b
lemma K8 {n:ℕ} (x:Fin n→ℤ) (j:Fin n):Y6 j (x j)=x j•(Y6 j (1:ℤ):Fin n→ℤ):=by funext i;by_cases h:i=j;(· subst h;simp);· simp[U8,h]
lemma v9 {n:ℕ} (p:ℕ) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ):
    ZA (ZF λj:Fin n=>
      Zo (ZS (Y6 j (1:ℤ)):kV p a b))=⊤:=by
  rw[Yo]
  rintro z -
  obtain ⟨x,hx⟩:=UZ (V9 z)
  have hz:z=Zo (ZS x:kV p a b):=by rw[hx];rfl
  rw[hz]
  have key:∀ s:Finset (Fin n),Zo
      (ZS (∑ j∈s,Y6 j (x j)):kV p a b)∈
      ZA (ZF λj:Fin n=>
        Zo (ZS (Y6 j (1:ℤ)):kV p a b)):=by
    intro s
    refine Xz s ?_ ?_
    · rw[OT,O4,ofAdd_zero];exact Yn _
    · intro j s hj ih;rw[Ty hj,O5,ofAdd_add];refine Yz _ ?_ ih;rw[K8 x j,O6,ofAdd_zsmul];exact PX _ (ZD (SH j)) _
  have h:=key Za
  rwa[Finset.univ_sum_single]at h
lemma DO {n p:ℕ} {a:Fin n→ℕ} {b:Fin n→Fin n→ℕ} {L:Type*} [CommGroup L] (φ:kV p a b≃+Additive L) {N:ℕ} (hL:ZB L=N):ZB (Multiplicative (kV p a b))=N:=by rw[← hL,YA (V9:Multiplicative (kV p a b)≃_),YA φ.toEquiv];exact YA ZK
abbrev aP {c:ℕ} (h2:2<c):Fin c:=⟨0,by omega⟩
abbrev aY {c:ℕ} (h2:2<c):Fin c:=⟨1,by omega⟩
abbrev bZ {c:ℕ} (h2:2<c):Fin c:=⟨2,h2⟩
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G}
def aZ.jd (S:aZ p a g) (h2:2<c):Fin (r (aP h2))→Fin (r (aP h2))→Fin (r (aY h2))→ℕ:=λj k v=> (S.nf.coord ⁅g ⟨aP h2,j⟩,g ⟨aP h2,k⟩⁆ ⟨aY h2,v⟩).val
def aZ.l4 (S:aZ p a g) (h2:2<c):Fin (r (aY h2))→Fin (r (aP h2))→Fin (r (bZ h2))→ℕ:=λj k v=> (S.nf.coord ⁅g ⟨aY h2,j⟩,g ⟨aP h2,k⟩⁆ ⟨bZ h2,v⟩).val
structure aZ.k5 (S:aZ p a g) (h2:2<c)
    (b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ)
    (b1:Fin (r (aY h2))→Fin (r (aY h2))→ℕ)
    (b2:Fin (r (bZ h2))→Fin (r (bZ h2))→ℕ) where
  φ1:kV p (λv=>a ⟨aP h2,v⟩) b0≃+Additive (Abelianization G)
  φ2:kV p (λv=>a ⟨aY h2,v⟩) b1≃+Additive (g5 G)
  φ3:kV p (λv=>a ⟨bZ h2,v⟩) b2≃+Additive (po G)
  aee:∀ x,φ1 (ZS x)=jY (λv=> (ZH.comp (lcs G 0).subtype) ⟨g ⟨aP h2,v⟩,S.mem ⟨aP h2,v⟩⟩) x
  acV:∀ x,φ2 (ZS x)=jY (λv=>gz G ⟨g ⟨aY h2,v⟩,S.mem ⟨aY h2,v⟩⟩) x
  aek:∀ x,φ3 (ZS x)=jY (λv=>jS G ⟨g ⟨bZ h2,v⟩,S.mem ⟨bZ h2,v⟩⟩) x
  acZ:ZB (g5 G)=p^∑ v,a ⟨aY h2,v⟩
  acM:ZB (po G)=p^∑ v,a ⟨bZ h2,v⟩
lemma aZ.vQ [Finite G] (S:aZ p a g) (hp:0<p) (h2:2<c) (hlast:3<c∨lcs G 3=⊥) (b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ) (b1:Fin (r (aY h2))→Fin (r (aY h2))→ℕ) (b2:Fin (r (bZ h2))→Fin (r (bZ h2))→ℕ) (Gh:∀ j v,(S.dG ⟨aP h2,j⟩ ⟨aP h2,v⟩).val=b0 j v) (vh:∀ j v,(S.dG ⟨aY h2,j⟩ ⟨aY h2,v⟩).val=b1 j v) (vP:∀ j v,(S.dG ⟨bZ h2,j⟩ ⟨bZ h2,v⟩).val=b2 j v):Nonempty (S.k5 h2 b0 b1 b2):=by
 obtain ⟨φ1,h1⟩:=S.MA hp (by omega) (XC (by omega)) b0 Gh;obtain ⟨φ2,jW⟩:=S.Nh hp (by omega) (XC h2) b1 vh;obtain ⟨φ3,h3⟩:=S.MG hp h2 hlast b2 vP
 have c2:=S.vI hp (aY h2) (XC (show (1:ℕ)+1<c by omega)) (gz G)
   nW (λx =>j6 x)
 have c3:=S.vI hp (bZ h2) hlast (jS G) (oG G) (λx =>jX x);exact ⟨⟨φ1,φ2,φ3,h1,jW,h3,c2,c3⟩⟩
variable {S:aZ p a g} {h2:2<c} {b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ} {b1:Fin (r (aY h2))→Fin (r (aY h2))→ℕ} {b2:Fin (r (bZ h2))→Fin (r (bZ h2))→ℕ}
lemma aZ.k5.O9 (I:S.k5 h2 b0 b1 b2) (v:Fin (r (aP h2))):dM I.φ1 (ZH (g ⟨aP h2,v⟩))=Zo (ZS (Y6 v (1:ℤ))):=zv _ ((I.aee _).trans (rL _ v))
lemma aZ.k5.abL (I:S.k5 h2 b0 b1 b2) (v:Fin (r (aY h2))):dM I.φ2 (gz G ⟨g ⟨aY h2,v⟩,S.mem ⟨aY h2,v⟩⟩)=Zo (ZS (Y6 v (1:ℤ))):=zv _ ((I.acV _).trans (rL _ v))
lemma aZ.k5.GZ (I:S.k5 h2 b0 b1 b2) {x:G} (hx:x∈lcs G 1):dM I.φ2 (gz G ⟨x,hx⟩)=Zo (ZS (λv=> ((S.nf.coord x ⟨aY h2,v⟩:ℕ):ℤ))):=zv _ (S.qW (aY h2) (gz G) (λy hy=> (j6 y).2 hy) b1 I.φ2 I.acV hx)
lemma aZ.k5.Qu (I:S.k5 h2 b0 b1 b2) {x:G} (hx:x∈lcs G 2):dM I.φ3 (jS G ⟨x,hx⟩)=Zo (ZS (λv=> ((S.nf.coord x ⟨bZ h2,v⟩:ℕ):ℤ))):=zv _ (S.qW (bZ h2) (jS G) (λy hy=> (jX y).2 hy) b2 I.φ3 I.aek hx)
variable {G':Type u} [Group G'] {g':aR c r→G'} {S':aZ p a g'}
lemma aZ.aaK (hp:0<p) (I:S.k5 h2 b0 b1 b2) (I':S'.k5 h2 b0 b1 b2) (hT1:q6 (dM I.φ1) (dM I.φ2)=q6 (dM I'.φ1) (dM I'.φ2)) (hT2:vF (dM I.φ1) (dM I.φ2) (dM I.φ3)=vF (dM I'.φ1) (dM I'.φ2) (dM I'.φ3)):S.jd h2=S'.jd h2∧S.l4 h2=S'.l4 h2:=by have ha:∀ i,dM I.φ1 (ZH (g ⟨aP h2,i⟩))=dM I'.φ1 (ZH (g' ⟨aP h2,i⟩)):=(λi=> (I.O9 i).trans (I'.O9 i).symm);constructor;(· funext j k;have hc:=M5 (dM I.φ1) (dM I.φ2) (dM I'.φ1) (dM I'.φ2) hT1 (λi=>g ⟨aP h2,i⟩) (λi=>g' ⟨aP h2,i⟩) ha j k;have hc':=((I.GZ (cw (g ⟨aP h2,j⟩) (g ⟨aP h2,k⟩)).2).symm.trans hc).trans (I'.GZ (cw (g' ⟨aP h2,j⟩) (g' ⟨aP h2,k⟩)).2);exact JR hp _ b1 I.φ2 I.acZ (S.jd h2 j k) (S'.jd h2 j k) (λv=> (S.nf.coord ⁅g ⟨aP h2,j⟩,g ⟨aP h2,k⟩⁆ ⟨aY h2,v⟩).isLt) (λv=> (S'.nf.coord ⁅g' ⟨aP h2,j⟩,g' ⟨aP h2,k⟩⁆ ⟨aY h2,v⟩).isLt) (Zo.injective hc'));· funext j k;have hw:dM I.φ2 (gz G ⟨g ⟨aY h2,j⟩,S.mem ⟨aY h2,j⟩⟩)=dM I'.φ2 (gz G' ⟨g' ⟨aY h2,j⟩,S'.mem ⟨aY h2,j⟩⟩):=(I.abL j).trans (I'.abL j).symm;have hc:=MJ (dM I.φ1) (dM I.φ2) (dM I.φ3) (dM I'.φ1) (dM I'.φ2) (dM I'.φ3) hT2 _ _ hw (g ⟨aP h2,k⟩) (g' ⟨aP h2,k⟩) (ha k);have hc':=((I.Qu (v8 ⟨g ⟨aY h2,j⟩,S.mem ⟨aY h2,j⟩⟩ (g ⟨aP h2,k⟩)).2).symm.trans hc).trans (I'.Qu (v8 ⟨g' ⟨aY h2,j⟩,S'.mem ⟨aY h2,j⟩⟩ (g' ⟨aP h2,k⟩)).2);exact JR hp _ b2 I.φ3 I.acM (S.l4 h2 j k) (S'.l4 h2 j k) (λv=> (S.nf.coord ⁅g ⟨aY h2,j⟩,g ⟨aP h2,k⟩⁆ ⟨bZ h2,v⟩).isLt) (λv=> (S'.nf.coord ⁅g' ⟨aY h2,j⟩,g' ⟨aP h2,k⟩⁆ ⟨bZ h2,v⟩).isLt) (Zo.injective hc')
end LfLead
section LfLeadCount
variable {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ}
lemma wR (hp:p.Prime) (h2:2<c)
    (b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ)
    (b1:Fin (r (aY h2))→Fin (r (aY h2))→ℕ)
    (b2:Fin (r (bZ h2))→Fin (r (bZ h2))→ℕ) {s:ℕ} (hs:s≤ r (aP h2))
    (D:Finset (Fin (r (aP h2))×Fin (r (aP h2))))
    (hD:∀ q∈D,q.1<q.2∧(q.1:ℕ)<s)
    (w:Fin (r (aP h2))×Fin (r (aP h2))→Fin (r (aY h2))→ℕ)
    (Λ:Set ((Fin (r (aP h2))→Fin (r (aP h2))→Fin (r (aY h2))→ℕ)×(Fin (r (aY h2))→Fin (r (aP h2))→Fin (r (bZ h2))→ℕ)))
    (hΛ:∀ x∈Λ,∃ (G:Type u) (_:Group G) (_:Finite G) (g:aR c r→G) (S:aZ p a g),(∀ j v,(S.dG ⟨aP h2,j⟩ ⟨aP h2,v⟩).val=b0 j v)∧(∀ j v,(S.dG ⟨aY h2,j⟩ ⟨aY h2,v⟩).val=b1 j v)∧(∀ j v,(S.dG ⟨bZ h2,j⟩ ⟨bZ h2,v⟩).val=b2 j v)∧(3<c∨lcs G 3=⊥)∧lcs G 1≤⁅ZA ((λj=>g ⟨aP h2,j⟩) '' {j | (j:ℕ)<s}),ZA ((λj=>g ⟨aP h2,j⟩) '' {j | (j:ℕ)<s})⁆⊔lcs G 2∧(∀ q∈D,S.jd h2 q.1 q.2=w q)∧x =(S.jd h2,S.l4 h2)):
    Λ.ncard≤∑ β∈(ZR (min (∑ v,a ⟨aY h2,v⟩) (∑ v,a ⟨bZ h2,v⟩)+1)).filter
        (λβ=> (∑ v,a ⟨bZ h2,v⟩)≤ s*β),
      p ^ (s*(β *(r (aY h2)+(∑ v,a ⟨bZ h2,v⟩)+1 - β)))*
        p ^(((r (aP h2)).choose 2 - D.card)*(∑ v,a ⟨aY h2,v⟩) -
          (r (aP h2) - s).choose 2*β):=by
  classical
  have oH:=hp.pos
  have:Finite (kV p (λv=>a ⟨aP h2,v⟩) b0):=(n3 oH _ b0).1
  have:Finite (kV p (λv=>a ⟨aY h2,v⟩) b1):=(n3 oH _ b1).1
  have:Finite (kV p (λv=>a ⟨bZ h2,v⟩) b2):=(n3 oH _ b2).1
  have:Finite (Multiplicative (kV p (λv=>a ⟨aP h2,v⟩) b0)):=Sj _ Zo
  have:Finite (Multiplicative (kV p (λv=>a ⟨aY h2,v⟩) b1)):=Sj _ Zo
  have:Finite (Multiplicative (kV p (λv=>a ⟨bZ h2,v⟩) b2)):=Sj _ Zo
  rcases Λ.eq_empty_or_nonempty with hE | ⟨x0,kT⟩
  · rw[hE,XH];exact Z4 _
  obtain ⟨G0,_,_,g0,S0,Gh,vh,vP,hl, -, -, -⟩:=hΛ x0 kT
  obtain ⟨I0⟩:=S0.vQ oH h2 hl b0 b1 b2 Gh vh vP
  have lY:=DO I0.φ2 I0.acZ
  have jV:=DO I0.φ3 I0.acM
  have:=qV (L1:=Multiplicative (kV p (λv=>a ⟨aP h2,v⟩) b0)) (L2:=Multiplicative (kV p (λv=>a ⟨aY h2,v⟩) b1)) (L3:=Multiplicative (kV p (λv=>a ⟨bZ h2,v⟩) b2))
  let gg:Fin (r (aP h2))→Multiplicative (kV p (λv=>a ⟨aP h2,v⟩) b0):=λj=>Zo (ZS (Y6 j (1:ℤ)))
  let yy:Fin (r (aY h2))→Multiplicative (kV p (λv=>a ⟨aY h2,v⟩) b1):=λj=>Zo (ZS (Y6 j (1:ℤ)))
  let vv:Fin (r (aP h2))×Fin (r (aP h2))→Multiplicative (kV p (λv=>a ⟨aY h2,v⟩) b1):=λq=>Zo (ZS (λv=> ((w q v:ℕ):ℤ)))
  obtain ⟨R,hR⟩:∃ R:((Fin (r (aP h2))→Fin (r (aP h2))→Fin (r (aY h2))→ℕ)×(Fin (r (aY h2))→Fin (r (aP h2))→Fin (r (bZ h2))→ℕ))→((Multiplicative (kV p (λv=>a ⟨aP h2,v⟩) b0)→*Multiplicative (kV p (λv=>a ⟨aP h2,v⟩) b0)→*Multiplicative (kV p (λv=>a ⟨aY h2,v⟩) b1))×(Multiplicative (kV p (λv=>a ⟨aY h2,v⟩) b1)→*Multiplicative (kV p (λv=>a ⟨aP h2,v⟩) b0)→*Multiplicative (kV p (λv=>a ⟨bZ h2,v⟩) b2)))→Prop,R=λx β=> ∃ (G:Type u) (_:Group G) (g:aR c r→G) (S:aZ p a g) (I:S.k5 h2 b0 b1 b2),x =(S.jd h2,S.l4 h2)∧β=(q6 (dM I.φ1) (dM I.φ2),vF (dM I.φ1) (dM I.φ2) (dM I.φ3)):=⟨_,rfl⟩
  have acn:∀ x x' β,R x β→R x' β→x =x':=by intro x x' β h h';rw[hR]at h h';obtain ⟨G,_,g,S,I,rfl,rfl⟩:=h;obtain ⟨G',_,g',S',I',rfl,hβ⟩:=h';obtain ⟨h1,jW⟩:=SK.inj hβ;obtain ⟨e1,e2⟩:=aZ.aaK oH I I' h1 jW;rw[e1,e2]
  have n5:∀ x∈Λ,∃ β,β∈E0 (Multiplicative (kV p (λv=>a ⟨bZ h2,v⟩) b2)) s gg D vv∧R x β:=by intro x hx;obtain ⟨G,_,_,g,S,Gh,vh,vP,hl,dC,hDw,rfl⟩:=hΛ x hx;obtain ⟨I⟩:=S.vQ oH h2 hl b0 b1 b2 Gh vh vP;refine ⟨_,aaO (dM I.φ1) (dM I.φ2) (dM I.φ3) (λj=>g ⟨aP h2,j⟩) gg (λj=>I.O9 j) dC D vv (λq hq=>?_),?_⟩;swap;(· rw[hR];exact ⟨G,inferInstance,g,S,I,rfl,rfl⟩);refine (I.GZ (cw (g ⟨aP h2,q.1⟩) (g ⟨aP h2,q.2⟩)).2).trans ?_;show _=Zo (ZS (λv=> ((w q v:ℕ):ℤ)));rw[← hDw q hq];rfl
  let F:=λx =>if h:x∈Λ then XR (n5 x h) else 1
  have hF:∀ x (h:x∈Λ),F x =XR (n5 x h):=λx h=>dif_pos h
  have o5:∀ x∈Λ,F x∈E0 (Multiplicative (kV p (λv=>a ⟨bZ h2,v⟩) b2)) s gg D vv:=λx h=>by rw[hF x h];exact (Yp (n5 x h)).1
  have eW:WT F Λ:=by intro x hx x' pO he;refine acn x x' (F x) ?_ ?_;(· rw[hF x hx];exact (Yp (n5 x hx)).2);· rw[he,hF x' pO];exact (Yp (n5 x' pO)).2
  refine (YL F o5 eW (Zb _)).trans ?_
  exact Q7 hp hs lY jV yy (v9 p _ b1) gg (v9 p _ b0) D hD vv
end LfLeadCount
section LfFlat
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
lemma aE.MU [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (t k:Fin d.n) (hrec:d.sW t k) (k':aR c (nF r c)):((hS.toaZ hp hn).nf.coord ⁅X t,X k⁆ k').val=d.c t k (hS.aV hn k'):=by have wI:⁅X t,X k⁆=gQ X (d.c t k):=(by rcases hrec with (⟨h1,h2,h3⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩);(· exact hS.fq.EZ t k h1 h2 h3);(· exact hS.fq.J_ t k h1 h2);· exact hS.fq.JM t k h1 h2);have hx:=Yp (hS.lB ⁅X t,X k⁆);have h2:=hS.u9 _ (d.c t k) hx.1 (λv=>hS.bounded.2 t k v) (hx.2.symm.trans wI);show XR (hS.lB ⁅X t,X k⁆) (hS.aV hn k')=_;rw[h2]
lemma aE.xd [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ}
    (hn:d.n=aD r c) (k1 k2 k3:aR c (nF r c))
    (hrec:d.sW (hS.aV hn k1) (hS.aV hn k2)):
    jr d (hS.aV hn k1).val (hS.aV hn k2).val (hS.aV hn k3).val=
      ((hS.toaZ hp hn).nf.coord
        ⁅X (hS.aV hn k1),X (hS.aV hn k2)⁆ k3).val:=by
 unfold jr
 rw [dif_pos (show _∧_∧_ from
   ⟨(hS.aV hn k1).isLt,(hS.aV hn k2).isLt,(hS.aV hn k3).isLt⟩)]
 refine (if_pos ?_).trans ?_
 · exact hrec
 · exact (hS.MU hp hn _ _ hrec k3).symm
lemma aE.LG (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (h0:0<c)
    (dC:lcs G 1≤⁅ZA (u '' ZJ d.s),ZA (u '' ZJ d.s)⁆⊔lcs G 2):
    d.s ≤ r 0∧lcs G 1≤⁅ZA ((λj:Fin (nF r c ⟨0,h0⟩)=>
        X (hS.aV hn ⟨⟨0,h0⟩,j⟩)) '' {j | (j:ℕ)<d.s}),
      ZA ((λj:Fin (nF r c ⟨0,h0⟩)=>
        X (hS.aV hn ⟨⟨0,h0⟩,j⟩)) '' {j | (j:ℕ)<d.s})⁆⊔lcs G 2:=by
  have e0:aD r 0=0:=rfl
  have hsn:=hS.valid.zO
  have kD:d.s≤ r 0:=by rcases Ym d.s with (h | h);(· omega);· have hl:=hS.valid.core ⟨d.s - 1,by omega⟩ (show d.s - 1<d.s by omega);have:=((hS.f4 ⟨d.s - 1,by omega⟩ 0).mp hl).2;rw[e0]at this;show d.s≤ r 0;have h':d.s - 1< r 0:=(by simpa using this);omega
  have hX:∀ (k:ℕ) (hk:k<d.s) (NZ:k<nF r c ⟨0,h0⟩),X (hS.aV hn ⟨⟨0,h0⟩,⟨k,NZ⟩⟩)=u k:=by intro k hk NZ;have hv:hS.aV hn ⟨⟨0,h0⟩,⟨k,NZ⟩⟩=⟨k,by omega⟩:=(by apply YU;rw[hS.p8 hn];show aD r 0+k=k;rw[e0,zero_add]);rw[hv];exact hS.core ⟨k,by omega⟩ hk
  have ab0:u '' ZJ d.s=(λj:Fin (nF r c ⟨0,h0⟩)=>X (hS.aV hn ⟨⟨0,h0⟩,j⟩)) '' {j | (j:ℕ)<d.s}:=by ext z;constructor;(· rintro ⟨k,hk,rfl⟩;have kW:k<d.s:=hk;exact ⟨⟨k,show k< r 0 by omega⟩,kW,hX k kW _⟩);· rintro ⟨j,hj,rfl⟩;have m8:(j:ℕ)<d.s:=hj;exact ⟨j.val,m8,(hX j.val m8 j.isLt).symm⟩
  rw[ab0]at dC
  exact ⟨kD,dC⟩
lemma aE.xW [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (h2:2<c) (j k:Fin (nF r c (aP h2))) (vY:j<k) (v:Fin (nF r c (aY h2))):jr d (hS.aV hn ⟨aP h2,j⟩).val (hS.aV hn ⟨aP h2,k⟩).val (hS.aV hn ⟨aY h2,v⟩).val=(hS.toaZ hp hn).jd h2 j k v:=hS.xd hp hn _ _ _ (XC ⟨hS.kv hn _,hS.kv hn _,by
    rw[XQ,hS.p8 hn,hS.p8 hn]
    exact Vk vY _⟩)
lemma aE.GG [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (h2:2<c) (j:Fin (nF r c (aY h2))) (k:Fin (nF r c (aP h2))) (hk:(k:ℕ)≤(d.df (hS.aV hn ⟨aY h2,j⟩)).2.val) (v:Fin (nF r c (bZ h2))):jr d (hS.aV hn ⟨aY h2,j⟩).val (hS.aV hn ⟨aP h2,k⟩).val (hS.aV hn ⟨bZ h2,v⟩).val=(hS.toaZ hp hn).l4 h2 j k v:=hS.xd hp hn _ _ _ (XS (XC ⟨hS.kv hn _,by
    rw[hS.p8 hn];show 0+(k:ℕ)≤_
    omega⟩))
end LfFlat
section LfCBGen
lemma QI (d:aO) (t k w:Fin d.n) (hrec:d.sW t k):jr d t.val k.val w.val=d.c t k w:=by unfold jr;rw[dif_pos ⟨t.isLt,k.isLt,w.isLt⟩];exact if_pos hrec
lemma aaT {p:ℕ} (oH:0<p) {d:aO} (hb:d.Bounded p) (i j k:ℕ):jr d i j k<p^lV d k:=by unfold jr lV;by_cases h:i<d.n∧j<d.n∧k<d.n;(· rw[dif_pos h,dif_pos h.2.2];split_ifs;(· exact hb.2 _ _ _);· exact Y8 oH _);· rw[dif_neg h];exact Y8 oH _
end LfCBGen
section LfCBGroup
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
lemma aE.xh (hS:aE p u d X r):
    lcs G 1≤⁅ZA (u '' ZJ d.s),ZA (u '' ZJ d.s)⁆⊔
      lcs G 2:=by
 refine (hS.yF 1).trans (sup_le_sup_right ?_ _)
 rw[ZE]
 rintro _ ⟨t,ht,rfl⟩
 have jc:d.lv t=1:=ht
 have lZ:=hS.fq.IE t (by omega)
 have h1:(d.df t).1< (d.df t).2:=hS.valid.pU t jc
 have h2:((d.df t).2:ℕ)<d.s:=hS.valid.k_ t (by omega)
 have hf:((d.df t).1:ℕ)<d.s:=U6 (XQ.mp h1) h2
 rw[Xk,lZ,hS.core _ hf,hS.core _ h2]
 exact Zu (ZD ⟨_,hf,rfl⟩) (ZD ⟨_,h2,rfl⟩)
lemma aE.Kd (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (hc:1≤ c):lcs G c=⊥:=by rw[eq_bot_iff];refine (hS.K5 c hc).trans ?_;rw[ZE];rintro _ ⟨t,ht,rfl⟩;exfalso;have h1:=hS.JJ hn t;have h2:c≤d.lv t:=ht;omega
lemma aE.wc (hS:aE p u d X r) (hn:d.n=aD r 3) {i j k:ℕ}
    (h:jr d i j k≠0):
    (i < j∧j<aD r 1∧aD r 1≤k∧k<aD r 3)∨
      (aD r 1≤ i∧i<aD r 2∧j<aD r 1∧j≤ cP d r (i - aD r 1)∧
        aD r 2≤k∧k<aD r 3):=by
 unfold jr at h
 by_cases hr :i<d.n∧j<d.n∧k<d.n
 swap
 · rw[dif_neg hr]at h;exact absurd rfl h
 rw[dif_pos hr]at h
 by_cases hrec:d.sW ⟨i,hr.1⟩ ⟨j,hr.2.1⟩
 swap
 · rw[if_neg hrec]at h;exact absurd rfl h
 rw[if_pos hrec]at h
 have Ni:=hS.valid.A8 _ _ _ h
 have hk3:=hS.JJ hn ⟨k,hr.2.2⟩
 obtain ⟨ki1, -⟩:=(hS.f4 ⟨k,hr.2.2⟩ (d.lv ⟨k,hr.2.2⟩)).mp rfl
 have ki1':aD r (d.lv ⟨k,hr.2.2⟩)≤k:=ki1
 have e01:aD r 1=aD r 0+r 0:=dO r 0
 have e12:aD r 2=aD r 1+r 1:=dO r 1
 have e0:aD r 0=0:=rfl
 have hkn:k<aD r 3:=by rw[← hn]; exact hr.2.2
 rcases hrec with ⟨h1,h2,h3⟩ | ⟨h1,h2⟩ | ⟨h1, -⟩
 · left;obtain ⟨-,j2⟩:=(hS.f4 ⟨j,hr.2.1⟩ 0).mp h2;have j2':j<aD r 0+r 0:=j2;have CX:aD r 1≤aD r (d.lv ⟨k,hr.2.2⟩):=h_ r (by omega);have h3':i<j:=h3;exact ⟨h3',by omega,by omega,hkn⟩
 · right;obtain ⟨i1,i2⟩:=(hS.f4 ⟨i,hr.1⟩ 1).mp h1;have i1':aD r 1≤ i:=i1;have i2':i<aD r 1+r 1:=i2;have hlk:d.lv ⟨k,hr.2.2⟩=2:=(by omega);rw[hlk]at ki1'
   have F6:=k9 d r ⟨i,hr.1⟩ (i - aD r 1)
     (by show aD r 1+(i - aD r 1)=i; omega)
   have LQ:=hS.valid.k_ ⟨i,hr.1⟩ (by omega);have hc0:=hS.valid.core (d.df ⟨i,hr.1⟩).2 LQ;obtain ⟨-,c2⟩:=(hS.f4 _ 0).mp hc0;have c2':((d.df ⟨i,hr.1⟩).2:ℕ)<aD r 0+r 0:= c2;have jW:j≤((d.df ⟨i,hr.1⟩).2:ℕ):=h2;refine ⟨i1',by omega,by omega,?_,ki1',hkn⟩;rw[F6];exact jW
 · exfalso;omega
lemma aE.NW (hp:p.Prime) (hS:aE p u d X r) (t:Fin d.n)
    (hl:d.lv t=1) (k:ℕ):
    jr d (d.df t).1.val (d.df t).2.val k=if k=t.val then 1 else 0:=by
  have f8:(d.df t).1< (d.df t).2:=hS.valid.pU t hl
  have LQ:((d.df t).2:ℕ)<d.s:=hS.valid.k_ t (by omega)
  have hl0:d.lv (d.df t).1=0:=by have:=hS.valid.zC t (by omega);omega
  have adp:d.lv (d.df t).2=0:=hS.valid.core _ LQ
  have wI:=hS.fq.EZ _ _ hl0 adp f8
  have lZ:=hS.fq.IE t (by omega)
  have hbd:∀ v,delta t 1 v<p^d.a v:=by intro v;unfold delta;split_ifs;(· exact one_lt_pow' hp.one_lt (by have:=hS.a_pos v; omega));· exact Y8 hp.pos _
  have heq:=hS.u9 (d.c (d.df t).1 (d.df t).2) (delta t 1) (λv=>hS.bounded.2 _ _ v) hbd (wI.symm.trans (lZ.symm.trans (by rw[L6,pow_one])))
  by_cases hk:k<d.n
  · show jr d (d.df t).1.val (d.df t).2.val (⟨k,hk⟩:Fin d.n).val=_;rw[QI d (d.df t).1 (d.df t).2 ⟨k,hk⟩ (XC ⟨hl0,adp,f8⟩),heq];show (if (⟨k,hk⟩:Fin d.n)=t then 1 else 0)=_;by_cases rE:k=t.val;(· rw[if_pos (YU rE:(⟨k,hk⟩:Fin d.n)=t),if_pos rE]);· rw[if_neg (λh'=>rE (congrArg SP h')),if_neg rE]
  · have h1:jr d (d.df t).1.val (d.df t).2.val k=0:=(by unfold jr;rw[dif_neg (λh'=>hk h'.2.2)]);rw[h1,if_neg (by have:=t.isLt; omega)]
lemma aE.J4 (hp:p.Prime) (hS:aE p u d X r) (bU:2≤d.s) {j:ℕ}
    (hj:j< r 1) (k:ℕ):
    jr d (vE d r j) (cP d r j) k=if k=aD r 1+j then 1 else 0:=by
  obtain ⟨h,hl⟩:=hS.qJ bU j hj
  rw[tw d r ⟨aD r 1+j,h⟩ j rfl,k9 d r ⟨aD r 1+j,h⟩ j rfl]
  exact hS.NW hp ⟨aD r 1+j,h⟩ hl k
lemma aE.r9 (hS:aE p u d X r) (bU:2≤d.s) {j:ℕ} (hj:j< r 1):vE d r j<cP d r j:=by obtain ⟨h,hl⟩:=hS.qJ bU j hj;rw[tw d r ⟨aD r 1+j,h⟩ j rfl,k9 d r ⟨aD r 1+j,h⟩ j rfl];exact hS.valid.pU _ hl
lemma aE.zS (hS:aE p u d X r) (bU:2≤d.s) {j j':ℕ} (hj:j< r 1) (m8:j'< r 1) (h1:vE d r j=vE d r j') (h2:cP d r j= cP d r j'):j=j':=by obtain ⟨h,hl⟩:=hS.qJ bU j hj;obtain ⟨h',hl'⟩:=hS.qJ bU j' m8;rw[tw d r ⟨aD r 1+j,h⟩ j rfl,tw d r ⟨aD r 1+j',h'⟩ j' rfl]at h1;rw[k9 d r ⟨aD r 1+j,h⟩ j rfl,k9 d r ⟨aD r 1+j',h'⟩ j' rfl]at h2;have e:=hS.LX _ _ hl hl' (YU h1) (YU h2);have e':aD r 1+j=aD r 1+j':= congrArg SP e;omega
lemma aE.aaY [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ}
    (hn:d.n=aD r c) (h2:2<c) (r':Fin c→ℕ) (hr :∀ i:Fin c,r i.val=r' i)
    (a':aR c r'→ℕ) (ha:∀ k:aR c r',a' k=lV d (aD r k.1.val+k.2.val)):
    ∃ (g':aR c r'→G) (S:aZ p a' g'),
      (∀ (i:Fin c) (j v:Fin (r' i)),(S.dG ⟨i,j⟩ ⟨i,v⟩).val=uq d (aD r i.val+j.val) (aD r i.val+v.val))∧
      (∀ (j k:Fin (r' (aP h2))) (v:Fin (r' (aY h2))),j<k→ S.jd h2 j k v=jr d (aD r 0+j.val) (aD r 0+k.val) (aD r 1+v.val))∧
      (∀ (j:Fin (r' (aY h2))) (k:Fin (r' (aP h2))) (v:Fin (r' (bZ h2))),k.val≤ cP d r j.val→ S.l4 h2 j k v=jr d (aD r 1+j.val) (aD r 0+k.val) (aD r 2+v.val))∧
      lcs G 1≤⁅ZA ((λj=>g' ⟨aP h2,j⟩) '' {j | (j:ℕ)<d.s}),
        ZA ((λj=>g' ⟨aP h2,j⟩) '' {j | (j:ℕ)<d.s})⁆⊔lcs G 2:=by
  have hr':nF r c=r':= funext hr
  subst hr'
  have v6:a'=λk=>d.a (hS.aV hn k):= funext λk=> (ha k).trans (hS.tO hn k)
  subst v6
  refine ⟨λk=>X (hS.aV hn k),hS.toaZ hp hn,λi j v=>?_,λj k v vY=>?_,λj k v hk=>?_,?_⟩
  · exact (hS.vT hp hn ⟨i,j⟩ ⟨i,v⟩).symm
  · exact (hS.xW hp hn h2 j k vY v).symm
  · have kW:(k:ℕ)≤(d.df (hS.aV hn ⟨aY h2,j⟩)).2.val:=(by rw[← k9 d r (hS.aV hn ⟨aY h2,j⟩) j.val rfl];exact hk);exact (hS.GG hp hn h2 j k kW v).symm
  · exact (hS.LG hn (by omega) hS.xh).2
end LfCBGroup
section LfCBCount
def k4 {p m:ℕ} (D:a8 m)
    (C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)) (i j k:ℕ):ℕ:=
  if h:i<D.2.2.1.tot∧j<D.2.2.1.tot∧k<D.2.2.1.tot then
    (C ⟨i,h.1⟩ ⟨j,h.2.1⟩ ⟨k,h.2.2⟩).val
  else 0
def adD {p m:ℕ} (D:a8 m) (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))
    (i j:ℕ):ℕ:=
  if h:i<D.2.2.1.tot∧j<D.2.2.1.tot then (B ⟨i,h.1⟩ ⟨j,h.2⟩).val else 0
def aeh {m:ℕ} (D:a8 m) (k:ℕ):ℕ:=
  if h:k<D.2.1.val - 1 then (D.2.2.2.1.1 ⟨k,h⟩).val else 0
def dW {m:ℕ} (D:a8 m) (j:ℕ):ℕ:=
  if h:j<D.2.2.1.r2 then (D.2.2.2.2.1.1 ⟨j,h⟩).val else 0
lemma NX {p m:ℕ} (D:a8 m) (C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)) (i j k:Fin D.2.2.1.tot):k4 D C i.val j.val k.val=(C i j k).val:=by unfold k4;rw[dif_pos ⟨i.isLt,j.isLt,k.isLt⟩]
lemma aE.k7 {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO}
    {X:Fin d.n→G} {r :ℕ→ℕ} [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (b8:d.n≤ m) (bU:2≤d.s) (hsum:∑ t,d.a t=m) {D:a8 m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e:hS.lJ hp m b8 bU hsum=⟨D,(B,C)⟩):
    hS.nL=D.1.val∧d.s=D.2.1.val∧(∀ i<hS.nL,r i=aW D i)∧lV d=rS D ∧
      k4 D C=jr d∧adD D B=uq d∧(∀ k<d.s - 1,oT d r k=aeh D k)∧
      (∀ j< r 1,vE d r j=dW D j):=by
 refine ⟨(hS.Ll hp b8 bU hsum).symm.trans (congrArg rdC e),(hS.KQ hp b8 bU hsum).symm.trans (congrArg rdS e),λi hi=>?_,?_,?_,?_,λk hk=>?_,λj hj=>?_⟩
 · have h:= congrFun (congrArg rdR e) i;rw[hS.Ez hp b8 bU hsum,dif_pos hi]at h;exact h
 · funext j;exact (hS.Et hp b8 bU hsum j).symm.trans (congrFun (congrArg rdA e) j)
 · funext i j k;exact ((hS.GC hp b8 bU hsum i j k).symm.trans (congrFun (congrFun (congrFun (congrArg aaS e) i) j) k)).symm
 · funext i j;exact ((hS.E3 hp b8 bU hsum i j).symm.trans (congrFun (congrFun (congrArg rdB e) i) j)).symm
 · have h:= congrFun (congrArg abh e) k;rw[hS.Eh hp b8 bU hsum,dif_pos hk]at h;exact h
 · have h:= congrFun (congrArg rdF e) j
   rw [hS.Ln hp b8 bU hsum,dif_pos (show j< (hS.gd hp b8).r2 by
     rw[hS.oY hp b8 bU]; exact hj)]at h
   exact h
lemma Bq {G₁ G₂:Type u} [Group G₁] [Group G₂] {p:ℕ} {u₁:ℕ→G₁} {d₁:aO} {X₁:Fin d₁.n→G₁} {r₁:ℕ→ℕ} {u₂:ℕ→G₂} {d₂:aO} {X₂:Fin d₂.n→G₂} {r₂:ℕ→ℕ} (jR:aE p u₁ d₁ X₁ r₁) (l9:aE p u₂ d₂ X₂ r₂) (o9:2≤d₁.s) (hs:d₁.s=d₂.s) (gW:r₁ 1=r₂ 1) (oa:∀ k<d₁.s - 1,oT d₁ r₁ k= oT d₂ r₂ k):∀ j< r₁ 1,cP d₁ r₁ j= cP d₂ r₂ j:=by have pL:2≤d₂.s:=(by omega);have aed:∀ k,((ZR (r₁ 1)).filter (λj=>cP d₁ r₁ j=k)).card=((ZR (r₁ 1)).filter (λj=>cP d₂ r₂ j=k)).card:=(by intro k;by_cases hk:1≤k∧k<d₁.s;(· have h:= oa (k - 1) (by omega);unfold oT at h;rw[← gW,show k - 1+1=k by omega]at h;exact h);· have e1:(ZR (r₁ 1)).filter (λj=>cP d₁ r₁ j=k)= ∅ :=WZ.mpr λj hj=>(by have:=jR.jL o9 j (Zz.mp hj);omega);have e2:(ZR (r₁ 1)).filter (λj=>cP d₂ r₂ j=k)= ∅ :=WZ.mpr λj hj=>(by have m8:j< r₂ 1:=(by rw[← gW]; exact Zz.mp hj);have:=l9.jL pL j m8;omega);rw[e1,e2]);intro j hj;exact w_ _ _ _ (λi j hij hj=>jR.zj o9 i j hij hj) (λi j hij hj=>l9.zj pL i j hij (by rw[← gW]; exact hj)) aed j hj
abbrev kH {m:ℕ} (D:a8 m) (h2:2<D.1.val):Type:=(Fin (aF D (aP h2))→Fin (aF D (aP h2))→Fin (aF D (aY h2))→ℕ)×(Fin (aF D (aY h2))→Fin (aF D (aP h2))→Fin (aF D (bZ h2))→ℕ)
abbrev ED (p:ℕ) {m:ℕ} (D:a8 m) (h2:2<D.1.val):Type:=(v:Fin (aF D (bZ h2)))→Fin (p^bT D ⟨bZ h2,v⟩)
def jT {p m:ℕ} (D:a8 m) (h2:2<D.1.val) (C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):kH D h2:=(λj k v=>k4 D C (aD (aW D) 0+j.val) (aD (aW D) 0+k.val) (aD (aW D) 1+v.val),λj k v=>k4 D C (aD (aW D) 1+j.val) (aD (aW D) 0+k.val) (aD (aW D) 2+v.val))
def rJ {p m:ℕ} (oH:0<p) (D:a8 m) (h2:2<D.1.val) (C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):Fin (aF D (aP h2))×Fin (aF D (aP h2))→ED p D h2:=λq v=> ⟨k4 D C (aD (aW D) 0+q.1.val) (aD (aW D) 0+q.2.val) (aD (aW D) 2+v.val) % p^bT D ⟨bZ h2,v⟩,VT _ (Y8 oH _)⟩
def nO {m:ℕ} (D:a8 m) (h2:2<D.1.val) (co:ℕ→ℕ) (x:kH D h2):
    kH D h2:=
  (fun j k v=>if j<k then x.1 j k v else 0,
    λj k v=>if k.val≤ co j.val then x.2 j k v else 0)
def gT {m:ℕ} (D:a8 m) (h2:2<D.1.val) (f co:ℕ→ℕ):Finset (Fin (aF D (aP h2))×Fin (aF D (aP h2))):=Za.filter (λq=> ∃ j:Fin (aF D (aY h2)),q.1.val= f j.val∧q.2.val= co j.val)
def DZ {m:ℕ} (D:a8 m) (h2:2<D.1.val) (f co:ℕ→ℕ)
    (q:Fin (aF D (aP h2))×Fin (aF D (aP h2))) (v:Fin (aF D (aY h2))):ℕ:=
  if q.1.val= f v.val∧q.2.val= co v.val then 1 else 0
def iW {p m:ℕ} (D:a8 m) (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)) (i:Fin D.1.val) (j v:Fin (aF D i)):ℕ:=adD D B (aD (aW D) i.val+j.val) (aD (aW D) i.val+v.val)
def zg (p:ℕ) {m:ℕ} (D:a8 m) (h2:2<D.1.val)
    (b0:Fin (aF D (aP h2))→Fin (aF D (aP h2))→ℕ)
    (b1:Fin (aF D (aY h2))→Fin (aF D (aY h2))→ℕ)
    (b2:Fin (aF D (bZ h2))→Fin (aF D (bZ h2))→ℕ)
    (Dp:Finset (Fin (aF D (aP h2))×Fin (aF D (aP h2))))
    (w:Fin (aF D (aP h2))×Fin (aF D (aP h2))→Fin (aF D (aY h2))→ℕ):
    Set (kH D h2):=
  {x | (∃ (G:Type) (_:Group G) (_:Finite G) (g:aR D.1.val (aF D)→G)
      (S:aZ p (bT D) g),
      (∀ j v,(S.dG ⟨aP h2,j⟩ ⟨aP h2,v⟩).val=b0 j v)∧
      (∀ j v,(S.dG ⟨aY h2,j⟩ ⟨aY h2,v⟩).val=b1 j v)∧
      (∀ j v,(S.dG ⟨bZ h2,j⟩ ⟨bZ h2,v⟩).val=b2 j v)∧
      (3<D.1.val∨lcs G 3=⊥)∧
      lcs G 1≤⁅ZA ((λj=>g ⟨aP h2,j⟩) '' {j | (j:ℕ)<D.2.1.val}),ZA ((λj=>g ⟨aP h2,j⟩) '' {j | (j:ℕ)<D.2.1.val})⁆⊔lcs G 2∧
      (∀ q∈Dp,S.jd h2 q.1 q.2=w q)∧
      x =(S.jd h2,S.l4 h2))∧
    (∀ j k v,x.1 j k v<p^bT D ⟨aY h2,v⟩)∧
    (∀ j k v,x.2 j k v<p^bT D ⟨bZ h2,v⟩)}
def l5 (p:ℕ) {m:ℕ} (oH:0<p) (D:a8 m) (h2:2<D.1.val)
    (Dp:Finset (Fin (aF D (aP h2))×Fin (aF D (aP h2)))):
    Set (Fin (aF D (aP h2))×Fin (aF D (aP h2))→ED p D h2):=
  {c | ∀ q,q∉(Za.filter
      (λq:Fin (aF D (aP h2))×Fin (aF D (aP h2))=>q.1<q.2)) \ Dp→
    c q=λ_=> ⟨0,Y8 oH _⟩}
structure DQ (p:ℕ) {m:ℕ} (oH:0<p) (D:a8 m) (h2:2<D.1.val)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)) (co:ℕ→ℕ)
    (C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):Prop where
  zero:∀ i j k,k4 D C i j k≠0→(i<j∧j<aD (aW D) 1∧aD (aW D) 1≤k∧k<aD (aW D) 3)∨(aD (aW D) 1≤ i∧i<aD (aW D) 2∧j<aD (aW D) 1∧aD (aW D) 2≤k∧k<aD (aW D) 3)
  bd:∀ i j k,k4 D C i j k<p^rS D k
  ads:∃ x∈zg p D h2 (iW D B (aP h2)) (iW D B (aY h2)) (iW D B (bZ h2)) (gT D h2 (dW D) co) (DZ D h2 (dW D) co),jT D h2 C=nO D h2 co x
  K5:rJ oH D h2 C∈l5 p oH D h2 (gT D h2 (dW D) co)
lemma aE.aah {G:Type} [Group G] [Finite G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ} (hp:p.Prime) (hS:aE p u d X r) {m:ℕ} (b8:d.n≤ m) (bU:2≤d.s) (hsum:∑ t,d.a t=m) {D:a8 m} {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} (e:hS.lJ hp m b8 bU hsum=⟨D,(B,C)⟩) (h2:2<D.1.val) (h3:D.1.val=3) (co:ℕ→ℕ) (F6:∀ j< r 1,cP d r j= co j):DQ p hp.pos D h2 B co C:=by
 obtain ⟨cf1,cf2,cf3,cf4,cf5,cf6, -,cf8⟩:=hS.k7 hp b8 bU hsum e;have hn:d.n=aD r D.1.val:=(by rw[← cf1]; exact hS.iw.symm);have y8:∀ w≤D.1.val,aD r w=aD (aW D) w:=lM (λw hw=>cf3 w (by rw[cf1]; exact hw));have hn3:d.n=aD r 3:=(by rw[hn,h3]);have f1:=y8 1 (by omega);have f2:=y8 2 (by omega);have f3:=y8 3 (by omega);have e0:aD r 0=0:=rfl;have e0':aD (aW D) 0=0:=rfl;have e01:aD r 1=aD r 0+r 0:=dO r 0;have e12:aD r 2=aD r 1+r 1:=dO r 1;have kF:r 0=aW D 0:= cf3 0 (by rw[cf1]; omega);have gW:r 1=aW D 1:= cf3 1 (by rw[cf1]; omega);obtain ⟨g',S,hpw,Kb,hl2,dC⟩:=hS.aaY hp hn h2 (aF D) (λi=>cf3 i.val (by rw[cf1]; exact i.isLt)) (bT D) (λk=>by show rS D (aD (aW D) k.1.val+k.2.val)=_;rw[cf4,y8 _ k.1.isLt.le]);have acs:∀ (i:Fin D.1.val) (j v:Fin (aF D i)),(S.dG ⟨i,j⟩ ⟨i,v⟩).val=iW D B i j v:=(by intro i j v;rw[hpw, ← cf6];unfold iW;rw[y8 _ i.isLt.le]);refine ⟨λi j k h=>?_,λi j k=>?_,⟨(S.jd h2,S.l4 h2),⟨⟨G,inferInstance,inferInstance,g',S,acs (aP h2),acs (aY h2),acs (bZ h2),?_,?_,?_,rfl⟩,λj k v=>Fin.isLt _,λj k v=>Fin.isLt _⟩,?_⟩,?_⟩
 ·
   rw[cf5]at h
   have hz:=hS.wc hn3 h
   rw[f1,f2,f3]at hz
   rcases hz with ⟨a1,a2,a3,a4⟩ | ⟨b1,b2,b3, -,b5,b6⟩
   · exact XC ⟨a1,a2,a3,a4⟩
   · exact XS ⟨b1,b2,b3,b5,b6⟩
 ·
   rw[cf5, ← cf4]
   exact aaT hp.pos hS.bounded i j k
 ·
   have hb:=hS.Kd hn (by omega)
   rw[h3]at hb
   exact XS hb
 ·
   rw[← cf2]
   exact dC
 ·
   intro q hq
   obtain ⟨j,uW,AS⟩:=(ZI.mp hq).2
   have j8:j.val< r 1:=by have:j.val<aW D 1:=j.isLt;omega
   rw[← cf8 _ j8]at uW
   rw[← F6 _ j8]at AS
   have f8:q.1<q.2:=by show q.1.val<q.2.val;rw[uW,AS];exact hS.r9 bU j8
   funext v
   have hv:v.val< r 1:=by have:v.val<aW D 1:=v.isLt;omega
   rw[Kb q.1 q.2 v f8,e0,XN,XN,uW,AS,hS.J4 hp bU j8]
   unfold DZ
   rw[uW,AS, ← cf8 _ hv, ← F6 _ hv]
   by_cases hvj:v.val=j.val
   · rw[if_pos (by omega),if_pos ⟨by rw[hvj],by rw[hvj]⟩]
   · rw[if_neg (by omega),if_neg];rintro ⟨n9,jW⟩;exact hvj (hS.zS bU hv j8 n9.symm jW.symm)
 ·
   refine Vv (funext λj=>funext λk=>funext λv=>?_) (funext λj=>funext λk=>funext λv=>?_)
   · show k4 D C (aD (aW D) 0+j.val) (aD (aW D) 0+k.val)
         (aD (aW D) 1+v.val)=if j<k then S.jd h2 j k v else 0
     rw[cf5,e0', ← f1];split_ifs with vY;(· rw[Kb j k v vY,e0]);· by_contra dY;have hj0:j.val<aW D 0:=j.isLt;rcases hS.wc hn3 dY with (⟨a1, -⟩ | ⟨b1, -⟩);(· exact vY (by show j.val<k.val; omega));· omega
   · show k4 D C (aD (aW D) 1+j.val) (aD (aW D) 0+k.val)
         (aD (aW D) 2+v.val)=if k.val≤ co j.val then S.l4 h2 j k v else 0
     have uW:j.val< r 1:=(by have:j.val<aW D 1:=j.isLt;omega);rw[cf5,e0', ← f1, ← f2, ← F6 j.val uW];split_ifs with hk;(· rw[hl2 j k v hk,e0]);· by_contra dY;have C9:k.val<aW D 0:=k.isLt;rcases hS.wc hn3 dY with (⟨a1,a2, -, -⟩ | ⟨-, -, -,b4, -, -⟩);(· omega);· rw[Yk]at b4;exact hk (by omega)
 ·
   simp only[l5,Set.mem_ofPred_eq]
   intro q hq
   funext v
   apply YU
   have hz:jr d q.1.val q.2.val (aD r 2+v.val)=0:=by by_cases f8:q.1<q.2;(· have hqD:q∈gT D h2 (dW D) co:=(by by_contra hc;exact hq (X7.mpr ⟨ZI.mpr ⟨Zd _,f8⟩,hc⟩));obtain ⟨j,uW,AS⟩:=(ZI.mp hqD).2;have j8:j.val< r 1:=(by have:j.val<aW D 1:=j.isLt;omega);rw[uW,AS, ← cf8 _ j8, ← F6 _ j8,hS.J4 hp bU j8,if_neg (by omega)]);· by_contra dY;have hq0:q.1.val<aW D 0:=q.1.isLt;rcases hS.wc hn3 dY with (⟨a1, -⟩ | ⟨b1, -⟩);(· exact f8 a1);· omega
   show k4 D C (aD (aW D) 0+q.1.val) (aD (aW D) 0+q.2.val) (aD (aW D) 2+v.val) % p^bT D ⟨bZ h2,v⟩=0
   rw[cf5,e0',XN,XN, ← f2,hz,Nat.zero_mod]
lemma JI {p m:ℕ} (oH:0<p) {D:a8 m} (h2:2<D.1.val) {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} {co:ℕ→ℕ} {C C':Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} (hC:DQ p oH D h2 B co C) (Q9:DQ p oH D h2 B co C') (h1:jT D h2 C=jT D h2 C') (h3:rJ oH D h2 C=rJ oH D h2 C'):C=C':=by
 have e0:aD (aW D) 0=0:=rfl;have e01:aD (aW D) 1=aD (aW D) 0+aW D 0:=dO _ 0;have e12:aD (aW D) 2=aD (aW D) 1+aW D 1:=dO _ 1;have e23:aD (aW D) 3=aD (aW D) 2+aW D 2:=dO _ 2;have K1:∀ j0 k0 v (hj:j0<aW D 0) (hk:k0<aW D 0) (hv:v<aW D 1),k4 D C (aD (aW D) 0+j0) (aD (aW D) 0+k0) (aD (aW D) 1+v)=k4 D C' (aD (aW D) 0+j0) (aD (aW D) 0+k0) (aD (aW D) 1+v):=(λj0 k0 v hj hk hv=>congrFun (congrFun (congrFun (congrArg Vd h1) (⟨j0,hj⟩:Fin (aF D (aP h2)))) (⟨k0,hk⟩:Fin (aF D (aP h2)))) (⟨v,hv⟩:Fin (aF D (aY h2))));have K2:∀ j0 k0 v (hj:j0<aW D 1) (hk:k0<aW D 0) (hv:v<aW D 2),k4 D C (aD (aW D) 1+j0) (aD (aW D) 0+k0) (aD (aW D) 2+v)=k4 D C' (aD (aW D) 1+j0) (aD (aW D) 0+k0) (aD (aW D) 2+v):=(λj0 k0 v hj hk hv=>congrFun (congrFun (congrFun (congrArg P5 h1) (⟨j0,hj⟩:Fin (aF D (aY h2)))) (⟨k0,hk⟩:Fin (aF D (aP h2)))) (⟨v,hv⟩:Fin (aF D (bZ h2))));have K3:∀ j0 k0 v (hj:j0<aW D 0) (hk:k0<aW D 0) (hv:v<aW D 2),k4 D C (aD (aW D) 0+j0) (aD (aW D) 0+k0) (aD (aW D) 2+v) % p^rS D (aD (aW D) 2+v)=k4 D C' (aD (aW D) 0+j0) (aD (aW D) 0+k0) (aD (aW D) 2+v) % p^rS D (aD (aW D) 2+v):=λj0 k0 v hj hk hv=>congrArg SP (congrFun (congrFun h3 ((⟨j0,hj⟩:Fin (aF D (aP h2))),(⟨k0,hk⟩:Fin (aF D (aP h2))))) (⟨v,hv⟩:Fin (aF D (bZ h2))))
 have key:∀ i j k,k4 D C i j k=k4 D C' i j k:=by
  intro i j k;by_cases h0:k4 D C i j k=0∧k4 D C' i j k=0;· rw[h0.1,h0.2]
  have hz:(i<j∧j<aD (aW D) 1∧aD (aW D) 1≤k∧k<aD (aW D) 3)∨
      (aD (aW D) 1≤ i∧i<aD (aW D) 2∧j<aD (aW D) 1∧
        aD (aW D) 2≤k∧k<aD (aW D) 3):=by
   rcases not_and_or.mp h0 with h | h
   · exact hC.zero i j k h
   · exact Q9.zero i j k h
  rcases hz with ⟨a1,a2,a3,a4⟩ | ⟨b1,b2,b3,b4,b5⟩
  · by_cases hk:k<aD (aW D) 2;· have:=K1 i j (k - aD (aW D) 1) (by omega) (by omega) (by omega);rwa[e0,XN,XN,VL a3]at this
    · have:=K3 i j (k - aD (aW D) 2) (by omega) (by omega) (by omega)
      rw [e0,XN,XN,
        VL (show aD (aW D) 2≤k by omega)]at this
      rwa[WD (hC.bd i j k),WD (Q9.bd i j k)]at this
  · have:=K2 (i - aD (aW D) 1) j (k - aD (aW D) 2) (by omega) (by omega) (by omega);rwa[e0,XN,VL b1,VL b4]at this
 funext i j k;apply YU;rw[← NX D C i j k, ← NX D C' i j k];exact key _ _ _
lemma zG {p m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0})
    (D:a8 m) (h2:2<D.1.val) (h3:D.1.val=3)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):
    (jq hp T D B).ncard≤
      (∑ β ∈(ZR (min (∑ v,bT D ⟨aY h2,v⟩)
          (∑ v,bT D ⟨bZ h2,v⟩)+1)).filter
          (λβ=> (∑ v,bT D ⟨bZ h2,v⟩)≤D.2.1.val*β),
        p^(D.2.1.val*(β *(aF D (aY h2)+(∑ v,bT D ⟨bZ h2,v⟩)+1 - β)))*p^(((aF D (aP h2)).choose 2 - aF D (aY h2))*(∑ v,bT D ⟨aY h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β))*
        p ^(((aF D (aP h2)).choose 2 - aF D (aY h2))*
          ∑ v,bT D ⟨bZ h2,v⟩):=by
  rcases (jq hp T D B).eq_empty_or_nonempty with hE | ⟨C0,Mm⟩
  · rw[hE,XH];exact Z4 _
  obtain ⟨G0, -,u0,d0,X0,r0,m_,acE,lD,aaW,e0⟩:=Mm
  obtain ⟨c1,c2,c3, -, -, -,c7,c8⟩:=m_.k7 hp acE lD aaW e0
  have hn0:d0.n=aD r0 D.1.val:=by rw[← c1]; exact m_.iw.symm
  have IU:r0 0=aW D 0:= c3 0 (by rw[c1]; omega)
  have acG:r0 1=aW D 1:= c3 1 (by rw[c1]; omega)
  have abZ:=(m_.LG hn0 (by omega) m_.xh).1
  have wL:∀ C∈jq hp T D B,DQ p hp.pos D h2 B (cP d0 r0) C:=by rintro C ⟨G, -,u,d,X,r,hS,b8,bU,hsum,e⟩;obtain ⟨g1,g2,g3, -, -, -,g7, -⟩:=hS.k7 hp b8 bU hsum e;refine hS.aah hp b8 bU hsum e h2 h3 _ (Bq hS m_ bU (g2.trans c2.symm) ?_ ?_);(· rw[g3 1 (by rw[g1]; omega),acG]);· intro k hk;rw[g7 k hk,c7 k (by rw[c2, ← g2]; exact hk)]
  have j8:∀ j:Fin (aF D (aY h2)),j.val< r0 1:=λj=>by have:j.val<aW D 1:=j.isLt;omega
  have Gb:∀ q∈gT D h2 (dW D) (cP d0 r0),q.1<q.2∧(q.1:ℕ)<D.2.1.val:=by intro q hq;obtain ⟨j,uW,AS⟩:=(ZI.mp hq).2;rw[← c8 _ (j8 j)]at uW;refine ⟨?_,?_⟩;(· show q.1.val<q.2.val;rw[uW,AS];exact m_.r9 lD (j8 j));· rw[uW, ← c2];have:=m_.EW lD j.val (j8 j);omega
  have vh:∀ j:Fin (aF D (aY h2)),dW D j.val<aF D (aP h2):=by intro j;show dW D j.val<aW D 0;rw[← c8 _ (j8 j), ← IU];have:=m_.EW lD j.val (j8 j);omega
  have vP:∀ j:Fin (aF D (aY h2)),cP d0 r0 j.val<aF D (aP h2):=by intro j;show cP d0 r0 j.val<aW D 0;rw[← IU];have:=m_.jL lD j.val (j8 j);omega
  obtain ⟨F,hF⟩:∃ F:Fin (aF D (aY h2))→Fin (aF D (aP h2))×Fin (aF D (aP h2)),∀ j,(F j).1.val=dW D j.val∧(F j).2.val= cP d0 r0 j.val:=⟨λj=> (⟨_,vh j⟩,⟨_,vP j⟩),λj=> ⟨rfl,rfl⟩⟩
  have abf:Zv F:=by intro j j' F8;have e1:dW D j.val=dW D j'.val:=(by rw[← (hF j).1, ← (hF j').1,F8]);have e2:cP d0 r0 j.val= cP d0 r0 j'.val:=(by rw[← (hF j).2, ← (hF j').2,F8]);rw[← c8 _ (j8 j), ← c8 _ (j8 j')]at e1;exact YU (m_.zS lD (j8 j) (j8 j') e1 e2)
  have qZ:gT D h2 (dW D) (cP d0 r0)=Za.image F:=by ext q;simp only[gT,ZI,Zd,true_and,X6];constructor;(· rintro ⟨j,h1,jW⟩;exact ⟨j,Vv (YU ((hF j).1.trans h1.symm)) (YU ((hF j).2.trans jW.symm))⟩);· rintro ⟨j,rfl⟩;exact ⟨j,(hF j).1,(hF j).2⟩
  have z9:(gT D h2 (dW D) (cP d0 r0)).card=aF D (aY h2):=by rw[qZ,XK _ abf,Y9,Z3]
  have ac0:=wR (p:=p) (c:=D.1.val) (r :=aF D) (a:=bT D) hp h2
    (iW D B (aP h2)) (iW D B (aY h2)) (iW D B (bZ h2)) (s:=D.2.1.val)
    (by show D.2.1.val≤aW D 0; rw[← c2, ← IU]; exact abZ)
    (gT D h2 (dW D) (cP d0 r0)) Gb (DZ D h2 (dW D) (cP d0 r0))
    (zg p D h2 (iW D B (aP h2)) (iW D B (aY h2)) (iW D B (bZ h2)) (gT D h2 (dW D) (cP d0 r0)) (DZ D h2 (dW D) (cP d0 r0))) (λx hx =>hx.1)
  rw[z9]at ac0
  have J6:=s6 (Γ:=ED p D h2) (nI (p:=p) (λv:Fin (aF D (bZ h2))=>bT D ⟨bZ h2,v⟩)) (gT D h2 (dW D) (cP d0 r0)) (λq hq=> (Gb q hq).1) (λ_ _=> ⟨0,Y8 hp.pos _⟩)
  rw[z9]at J6
  have hΛfin:(zg p D h2 (iW D B (aP h2)) (iW D B (aY h2)) (iW D B (bZ h2)) (gT D h2 (dW D) (cP d0 r0)) (DZ D h2 (dW D) (cP d0 r0))).Finite:=by
   refine (Ow (λy:(Fin (aF D (aP h2))→Fin (aF D (aP h2))→
       (v:Fin (aF D (aY h2)))→Fin (p^bT D ⟨aY h2,v⟩))×
       (Fin (aF D (aY h2))→Fin (aF D (aP h2))→
         (v:Fin (aF D (bZ h2)))→Fin (p^bT D ⟨bZ h2,v⟩))=>
       ((λj k v=> (y.1 j k v).val,λj k v=> (y.2 j k v).val):kH D h2))).subset ?_
   rintro x ⟨-,Mh,hx2⟩;exact ⟨(λj k v=> ⟨x.1 j k v,Mh j k v⟩,λj k v=> ⟨x.2 j k v,hx2 j k v⟩),rfl⟩
  have eW:WT (λC=> (jT D h2 C,rJ hp.pos D h2 C)) (jq hp T D B):=by intro C hC C' Q9 he;exact JI hp.pos h2 (wL C hC) (wL C' Q9) (congrArg Vd he) (congrArg P5 he)
  have o5:∀ C∈jq hp T D B,(λC=> (jT D h2 C,rJ hp.pos D h2 C)) C∈
      (nO D h2 (cP d0 r0) '' zg p D h2 (iW D B (aP h2)) (iW D B (aY h2))
        (iW D B (bZ h2)) (gT D h2 (dW D) (cP d0 r0))
        (DZ D h2 (dW D) (cP d0 r0)))×ˢ
        l5 p hp.pos D h2 (gT D h2 (dW D) (cP d0 r0)):=by
    intro C hC
    obtain ⟨x,hx,DY⟩:=(wL C hC).ads
    show (jT D h2 C,rJ hp.pos D h2 C)∈_
    exact RO ⟨x,hx,DY.symm⟩ (wL C hC).K5
  calc (jq hp T D B).ncard
      ≤((nO D h2 (cP d0 r0) '' zg p D h2 (iW D B (aP h2)) (iW D B (aY h2)) (iW D B (bZ h2)) (gT D h2 (dW D) (cP d0 r0)) (DZ D h2 (dW D) (cP d0 r0)))×ˢ l5 p hp.pos D h2 (gT D h2 (dW D) (cP d0 r0))).ncard:=YL _ o5 eW ((hΛfin.image (nO D h2 (cP d0 r0))).prod (Zb _))
    _=(nO D h2 (cP d0 r0) '' zg p D h2 (iW D B (aP h2)) (iW D B (aY h2)) (iW D B (bZ h2)) (gT D h2 (dW D) (cP d0 r0)) (DZ D h2 (dW D) (cP d0 r0))).ncard*(l5 p hp.pos D h2 (gT D h2 (dW D) (cP d0 r0))).ncard:=Rq
    _≤(zg p D h2 (iW D B (aP h2)) (iW D B (aY h2)) (iW D B (bZ h2)) (gT D h2 (dW D) (cP d0 r0)) (DZ D h2 (dW D) (cP d0 r0))).ncard*(l5 p hp.pos D h2 (gT D h2 (dW D) (cP d0 r0))).ncard:=Zi _ (SI hΛfin)
    _≤_:=Zw ac0 J6
end LfCBCount
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section LfsTransport
variable {G:Type u} [Group G] {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
end LfsTransport
section LfsIdent
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G} {S:aZ p a g} {h2:2<c} {b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ} {b1:Fin (r (aY h2))→Fin (r (aY h2))→ℕ} {b2:Fin (r (bZ h2))→Fin (r (bZ h2))→ℕ}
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
def q8 {m:ℕ} (r1 r2 s m2 m3:ℕ) (D:a8 m):Prop:=∃ h2:2<D.1.val,D.1.val=3∧D.2.1.val=s∧aF D (aP h2)=r1∧aF D (aY h2)=r2∧(∑ v,bT D ⟨aY h2,v⟩)=m2 - m3∧(∑ v,bT D ⟨bZ h2,v⟩)=m3
def jE (s m2 m3:ℕ):Finset ℕ:=(ZR (min (m2 - m3) m3+1)).filter (λβ=>m3≤ s*β)
def oI (r1 r2 s m2 m3 b2:ℕ):ℕ:=2^(s*(b2*(r2+m3+1 - b2)))*2^((r1.choose 2 - r2)*(m2 - m3) - (r1 - s).choose 2*b2)*2^((r1.choose 2 - r2)*m3)
def acP:Prop:=∀ m r1 r2 s lam m2 m3 r3:ℕ,∀ G∈eO m r1 r2 s lam m2 m3 r3,∃ D:b7 2 m,dS Zk m G D ∧q8 r1 r2 s m2 m3 D.1∧kN (bT D.1)≤lC r1 r2 r3 lam m2 m3
def ac_:Prop:=∃ C0:ℝ,∀ m:ℕ,1≤ m→(Zy (a8 m):ℝ)≤(2:ℝ)^(C0*m*((Yj 2 m:ℝ)+1))
end CNT3MainDefs
section CNT3MainArith
lemma FZ {s m2 m3 β:ℕ}:β∈jE s m2 m3↔β≤ min (m2 - m3) m3∧m3≤ s*β:=by unfold jE;rw[ZI,Zz,Nat.lt_add_one_iff]
lemma JL (s m2 m3:ℕ):(jE s m2 m3).card≤ min (m2 - m3) m3+1:=(R9 _ _).trans (Xo _).le
lemma rO (n:ℕ):(n+1).choose 2=n+n.choose 2:=by have h:=U9 n 1;rw[TP]at h;exact h
lemma zF (a b:ℕ):a.choose 2+b.choose 2≤(a+b).choose 2:=by
 induction b with
 | zero=>rw[SY,Nat.choose_eq_zero_of_lt (by norm_num:0<2),SY]
 | succ b ih=>rw[← Nat.add_assoc,rO (a+b),rO b];omega
lemma pC (e:ℕ):((2^e:ℕ):ℝ)=(2:ℝ)^(e:ℝ):=by rw[Xr];norm_cast
lemma LD {r1 r2 s m2 m3 β:ℕ} (kD:s≤ r1) (sP:r2≤ s.choose 2) (QG:m3≤ m2) (vP:β≤ m2 - m3) (hb3:β≤ m3):(oI r1 r2 s m2 m3 β:ℝ)=(2:ℝ)^(lL r1 r2 s m2 m3 β):=by
 have hK:(r1 - s).choose 2+s.choose 2≤ r1.choose 2:=(by have:=zF (r1 - s) s;rwa[V5 kD]at this);have hC:r2≤ r1.choose 2:=(by omega);have hKb:(r1 - s).choose 2*β≤(r1.choose 2 - r2)*(m2 - m3):=Zw (by omega) vP;have vh:β≤ r2+m3+1:=by omega
 have e :oI r1 r2 s m2 m3 β=2^(s*(β *(r2+m3+1 - β))+
     ((r1.choose 2 - r2)*(m2 - m3) - (r1 - s).choose 2*β)+
       (r1.choose 2 - r2)*m3):=by
  unfold oI
  rw[XX,XX]
 rw[e,pC];congr 1;unfold lL;push_cast[Vt hKb,Vt hC,Vt QG,Vt vh];ring
lemma cnt3_sum_rpow_le {I:Finset ℕ} {n:ℕ} (hI:I.card≤n+1) (g e:ℕ→ℝ) (b:ℕ) (hg:∀ β∈I,g β≤(2:ℝ)^(e β)) (hb:∀ β∈I,e β≤e b):∑ β∈I,g β≤((n:ℝ)+1)*(2:ℝ)^(e b):=by
 calc ∑ β∈I,g β≤∑ _β∈I,(2:ℝ)^(e b):=Z7 λβ h=>
       (hg β h).trans (VJ (by norm_num) (hb β h))
   _=(I.card:ℝ)*(2:ℝ)^(e b):=by rw[Yt,nsmul_eq_mul]
   _≤((n:ℝ)+1)*(2:ℝ)^(e b):=by gcongr;exact_mod_cast hI
lemma aaL {N m n PW:ℕ} {C0 E:ℝ} (hD:∀ m:ℕ,1≤ m→(Zy (a8 m):ℝ)≤(2:ℝ)^(C0*m*((Yj 2 m:ℝ)+1))) (hm:1≤ m) (hn:n≤ m) (hN:1≤N) (h:(N:ℝ)≤(Zy (a8 m):ℝ)*2^PW*(((n:ℝ)+1)*(2:ℝ)^E)):Oi 2 (N:ℝ)≤(C0+1)*(m:ℝ)*((Yj 2 m:ℝ)+1)+(PW:ℝ)+E:=by
 have h1:=hD m hm;have h2n:n+1≤2^(Yj 2 m+1):=(by have h':m<2^(Yj 2 m+1):=UJ (by norm_num) m;omega);have hL:(n:ℝ)+1≤(2:ℝ)^((Yj 2 m:ℝ)+1):=(by have h':((n+1:ℕ):ℝ)≤((2^(Yj 2 m+1):ℕ):ℝ):=(by exact_mod_cast h2n);rw[pC]at h';push_cast at h';exact h');have ae_:(2:ℝ)^PW=(2:ℝ)^(PW:ℝ):=(Xr 2 PW).symm;have aei:(0:ℝ)<N:=(by exact_mod_cast hN);have hm':(1:ℝ)≤ m:=(by exact_mod_cast hm);have Bk:(0:ℝ)≤(Yj 2 m:ℝ):=VB _;rw[Real.logb_le_iff_le_rpow (by norm_num) aei]
 calc (N :ℝ)≤(Zy (a8 m):ℝ)*2^PW*(((n:ℝ)+1)*(2:ℝ)^E):=h
   _≤(2:ℝ)^(C0*m*((Yj 2 m:ℝ)+1))*(2:ℝ)^(PW:ℝ)*((2:ℝ)^((Yj 2 m:ℝ)+1)*(2:ℝ)^E):=by rw[ae_];gcongr
   _ = (2 :ℝ)^(C0*m*((Yj 2 m:ℝ)+1)+(PW:ℝ)+(((Yj 2 m:ℝ)+1)+E)):=by
       rw [← UF (by norm_num), ← UF (by norm_num),
         ← UF (by norm_num)]
   _≤(2:ℝ)^((C0+1)*(m:ℝ)*((Yj 2 m:ℝ)+1)+(PW:ℝ)+E):=by apply VJ (by norm_num);nlinarith[mul_nonneg (sub_nonneg.mpr hm') Bk]
lemma adb:ac_:=by
 refine ⟨7,λm hm=>?_⟩;have h1:=Dm m hm;have f8:m<2^(Yj 2 m+1):=UJ (by norm_num) m;have h2:(m+1)^(5*m+2)≤2^((Yj 2 m+1)*(5*m+2)):=(by rw[WP];exact XT (by omega) _);have h3:(Yj 2 m+1)*(5*m+2)≤7*m*(Yj 2 m+1):=(by rw[Nat.mul_comm (Yj 2 m+1)];exact Zi _ (by omega));have h4:Zy (a8 m)≤2^(7*m*(Yj 2 m+1)):=h1.trans (h2.trans (Zq (by norm_num) h3))
 calc (Zy (a8 m):ℝ)≤((2^(7*m*(Yj 2 m+1)):ℕ):ℝ):=by
       exact_mod_cast h4
   _=(2:ℝ)^((7:ℝ)*m*((Yj 2 m:ℝ)+1)):=by rw[pC];congr 1;norm_num
end CNT3MainArith
section CNT3MainCount
variable {m r1 r2 s lam m2 m3 r3:ℕ}
lemma cnt3_cfactor_A (D:a8 m) (hL:q8 r1 r2 s m2 m3 D)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)):
    (jq Zk (eO m r1 r2 s lam m2 m3 r3) D B).ncard≤
      ∑ β∈jE s m2 m3,oI r1 r2 s m2 m3 β:=by
 obtain ⟨h2,h3,hs,gW,sP,bU,hs3⟩:=hL
 have h:=zG Zk (eO m r1 r2 s lam m2 m3 r3) D h2 h3 B
 rw[bU,hs3,gW,sP]at h
 refine h.trans (VG ?_)
 rw[hs,U5]
 rfl
lemma cnt3_setup (hPW:acP) (dY:(eO m r1 r2 s lam m2 m3 r3).Nonempty):
    1 ≤ m∧s≤ r1∧r2≤ s.choose 2∧m3≤ m2∧r2≤ m2 - m3∧
      (jE s m2 m3).Nonempty∧1≤(fG m r1 r2 s lam m2 m3 r3).ncard:=by
 obtain ⟨G,hG⟩:=dY
 have hm:=Ee hG
 obtain ⟨c1,c2, -,c4, -, -⟩:=xZ hG
 have:Fact (WU 2):=⟨Zk⟩
 obtain ⟨-, -, -, -, -, -, -,s7,Gv, -⟩:=(j5 G).mp hG
 have QG:m3≤ m2:=by have cT:ZB (lcs G 2)≤ZB (lcs G 1):=YK (bC (by norm_num));rw[s7,Gv]at cT;exact g6 (p:=2) (TV 2) cT
 obtain ⟨Df,r4,hL, -⟩:=hPW m r1 r2 s lam m2 m3 r3 G hG
 have ad5:r2≤ m2 - m3:=by obtain ⟨h2, -, -, -,sP,bU, -⟩:=hL;have hsum:∑ _v:Fin (aF Df.1 (aY h2)),1≤∑ v,bT Df.1 ⟨aY h2,v⟩:=Z7 (λv _=>zz Df.1 _);have c_:∑ _v:Fin (aF Df.1 (aY h2)),(1:ℕ)=aF Df.1 (aY h2):=(by rw[Yt,Y9,Z3,smul_eq_mul,Ud]);omega
 have hC:Df.2.2∈jq Zk (eO m r1 r2 s lam m2 m3 r3) Df.1 Df.2.1:=⟨G,hG,r4⟩
 have hA:= cnt3_cfactor_A (lam:=lam) (r3:=r3) Df.1 hL Df.2.1
 have mC:0< (jq Zk (eO m r1 r2 s lam m2 m3 r3) Df.1 Df.2.1).ncard:=(Set.ncard_pos (Zb _)).mpr ⟨Df.2.2,hC⟩
 have acp:(jE s m2 m3).Nonempty:=by rcases Finset.eq_empty_or_nonempty (jE s m2 m3) with (h | h);(· rw[h,OT]at hA;omega);· exact h
 have Kq:1≤(fG m r1 r2 s lam m2 m3 r3).ncard:=(Set.ncard_pos oM).mpr ⟨_,G,hG,rfl⟩
 exact ⟨by omega,c2,c4,QG,ad5,acp,Kq⟩
end CNT3MainCount
section CNT3MainThm
end CNT3MainThm
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section C3PWArith
lemma Fo {c:ℕ} {r :Fin c→ℕ} (a:aR c r→ℕ) (hc:c=3)
    (R0 R1 R2 S0 S1 S2:ℕ)
    (hr :∀ i:Fin c,r i=if i.val=0 then R0 else if i.val=1 then R1 else R2)
    (hs:∀ i:Fin c,sL a i=if i.val=0 then S0 else if i.val=1 then S1 else S2):
    kN a=(R0*(S1+S2)+(R0 - 1)*(S0 - R0))+(R1*S2+(R1 - 1)*(S1 - R1))+
      (R2 - 1)*(S2 - R2):=by
  subst hc
  have kF:r 0=R0:=by simp +decide [hr]
  have gW:r 1=R1:=by simp +decide [hr]
  have sP:r 2=R2:=by simp +decide [hr]
  have lD:sL a 0=S0:=by simp +decide [hs]
  have hs1:sL a 1=S1:=by simp +decide [hs]
  have bU:sL a 2=S2:=by simp +decide [hs]
  have hm0:oQ a 0=S1+S2:=by unfold oQ;rw[Xn,V7];simp +decide [hs1,bU]
  have hm1:oQ a 1=S2:=by unfold oQ;rw[Xn,V7];simp +decide [bU]
  have s7:oQ a 2=0:=by unfold oQ;rw[Xn,V7];simp +decide
  unfold kN
  simp only[V7,hm0,hm1,s7,lD,hs1,bU,kF,gW,sP]
  ring
end C3PWArith
section C3Layer
lemma oD {H:Type u} [Group H] (i:ℕ):ZB (fo H i)*ZB (lcs H (i+1))=ZB (lcs H i):=by have h1:=Zr ((lcs H (i+1)).subgroupOf (lcs H i));have h2:=YA (XO (bC (Xb i):lcs H (i+1)≤lcs H i)).toEquiv;rw[h2]at h1;rw[mul_comm];exact h1
lemma oO {p m:ℕ} (hp:p.Prime) {H:Type u} [Group H] [Finite H] {D:a8 m} {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} (hc:dS hp m H (⟨D,(B,C)⟩:b7 p m)) (i:Fin D.1.val) (hlast:i.val+1<D.1.val∨lcs H (i.val+1)=⊥):ZB (fo H i.val)=p^sL (bT D) i:=by obtain ⟨u,d,X,r,hS,b8,bU,hsum,e⟩:=hc;obtain ⟨c1, -,c3,c4, -⟩:=hS.k7 hp b8 bU hsum e;have hn:d.n=aD r hS.nL:=hS.iw.symm;have hi:i.val<hS.nL:=(by rw[c1]; exact i.isLt);have hl:i.val+1<hS.nL∨lcs H (i.val+1)=⊥:=(by rw[c1]; exact hlast);have h:=(hS.toaZ hp hn).C7 hp.pos ⟨i.val,hi⟩ hl;refine h.trans ?_;congr 1;show ∑ v:Fin (r i.val),d.a (hS.aV hn ⟨⟨i.val,hi⟩,v⟩)=∑ v:Fin (aW D i.val),rS D (aD (aW D) i.val+v.val);have e1:∑ v:Fin (r i.val),d.a (hS.aV hn ⟨⟨i.val,hi⟩,v⟩)=∑ v:Fin (r i.val),lV d (aD r i.val+v.val):=Z5 rfl (λv _=> (hS.tO hn ⟨⟨i.val,hi⟩,v⟩).symm);rw[e1,XJ (λv=>lV d (aD r i.val+v)) (r i.val),XJ (λv=>rS D (aD (aW D) i.val+v)) (aW D i.val),c3 i.val hi,lM (c:=i.val) (λw hw=>c3 w (by omega)) i.val YJ,c4]
end C3Layer
section C3Ranks
variable {G:Type u} [Group G] [Finite G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
lemma aE.acF (hp:p.Prime) (hS:aE p u d X r) (bU:2≤d.s) (h3:lcs G 2≠⊥) (h4:lcs G 3=⊥):hS.nL=3:=by
 have h1:=hS.u7 bU;rcases XZ hS.nL 4 with (f8 | FQ);· rcases (show hS.nL=2∨hS.nL=3 by omega) with (h | h);(· exfalso;have hb:=hS.Kd hS.iw.symm (by omega);rw[h]at hb;exact h3 hb);· exact h
 · exfalso;have mC:=hS.Qe hp 3 (by omega);have c_:=hS.lN 3;rw[h4,VA]at c_;have hK:1≤ZB (dH p G 3):=XM
   have hP:p≤p^r 3:=by
    calc p=p^1:=(pow_one p).symm
      _≤p^r 3:=Zq hp.pos mC
   have hm:=Zw hP hK;rw[Ud,c_]at hm;have:=hp.two_le;omega
lemma aE.acy (hp:p.Prime) (hS:aE p u d X r):r 0=ZP G:=by have:Fact p.Prime:=⟨hp⟩;have n6:IsPGroup p G:=Z9 hS.fq.card;have h1:p^r 0*ZB (cD p G)=ZB (lcs G 0):=hS.lN 0;have h2:=Xg (frattini G);rw[lw n6,eD n6]at h2;have h3:ZB (lcs G 0)=ZB G:=(by rw[lcs_zero,Yv]);have h4:0<ZB (cD p G):=XM;have h6:p^r 0*ZB (cD p G)=p^ZP G*ZB (cD p G):=(by rw[← h2, ← h3,h1]);exact Zj hp.two_le (YS h4 h6)
lemma aE.abX [hp:Fact p.Prime] (hS:aE p u d X r):r 1=r2 p G:=by have h1:p^r 1*ZB (pN p G)=ZB (lcs G 1):=hS.lN 1;have h2:ZB (lcs G 1)=ZB (pN p G)*p^r2 p G:=y4;have h4:0<ZB (pN p G):=XM;have h6:p^r 1*ZB (pN p G)=p^r2 p G*ZB (pN p G):=(by rw[h1,h2,mul_comm]);exact Zj hp.out.two_le (YS h4 h6)
omit [Finite G] in
lemma tj (h4:lcs G 3=⊥):commutator (lcs G 2)=⊥:=by
 rw[eq_bot_iff,Wb,YD];intro x _ y _;rw[WX]
 have h:⁅(x:G),(y:G)⁆∈lcs G 3:=a9 x.2 (y:G)
 rw[h4,WX]at h;have e:((⁅x,y⁆:lcs G 2):G)=⁅(x:G),(y:G)⁆:=(by simp only[commutatorElement_def,Subgroup.coe_mul,Subgroup.coe_inv]);exact Zm (e.trans h)
lemma aE.ach (hp:p.Prime) (hS:aE p u d X r) (h4:lcs G 3=⊥):r 2=ZP (lcs G 2):=by
 have:Fact p.Prime:=⟨hp⟩;have n6:IsPGroup p G:=Z9 hS.fq.card;have hK:IsPGroup p (lcs G 2):=n6.to_subgroup _;have wI:=tj h4;have QE:(cD p (lcs G 2)).map (lcs G 2).subtype=dH p G 2:=(by show (ZA (ZF (λg:lcs G 2=>g^p))⊔commutator (lcs G 2)).map (lcs G 2).subtype=lcs G 3⊔ZA (ZF (λg:lcs G 2=> (g:G)^p));rw[wI,sup_bot_eq,h4,bot_sup_eq,XV, ← Wi];refine congrArg ZA (congrArg ZF ?_);funext g;exact map_pow (lcs G 2).subtype g p);have l8:ZB ((cD p (lcs G 2)).map (lcs G 2).subtype)=ZB (cD p (lcs G 2)):=(YA (Subgroup.equivMapOfInjective _ _ (lcs G 2).subtype_injective).toEquiv).symm;rw[QE]at l8;have h1:p^r 2*ZB (dH p G 2)=ZB (lcs G 2):=hS.lN 2;have h2:=Zr (cD p (lcs G 2));have h3:(cD p (lcs G 2)).index =p^ZP (lcs G 2):= o3 hK;rw[h3]at h2;have h5:0<ZB (cD p (lcs G 2)):=XM
 have h6:p^r 2*ZB (cD p (lcs G 2))=
     p^ZP (lcs G 2)*ZB (cD p (lcs G 2)):=
   calc p^r 2*ZB (cD p (lcs G 2))=p^r 2*ZB (dH p G 2):=by rw[l8]
     _=ZB (lcs G 2):=h1
     _=ZB (cD p (lcs G 2))*p^ZP (lcs G 2):=h2.symm
     _=p^ZP (lcs G 2)*ZB (cD p (lcs G 2)):=mul_comm _ _
 exact Zj hp.two_le (YS h5 h6)
omit [Finite G] in
lemma aE.Ly (hS:aE p u d X r):bD G≤d.s:=by unfold bD;apply Wj;refine ⟨λi:Fin d.s=>u i.val,?_⟩;have e:ZF (λi:Fin d.s=>u i.val)=u '' ZJ d.s:=(by ext y;constructor;(· rintro ⟨i,rfl⟩;exact ⟨i.val,i.isLt,rfl⟩);· rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩);rw[e];exact hS.xh
end C3Ranks
section CNT3Codes
variable {m r1 r2 s lam m2 m3 r3:ℕ}
noncomputable def jf (m r1 r2 s lam m2 m3 r3:ℕ):Finset (a8 m):=by
 classical
 exact Za.filter (λD =>D.2.1.val=s∧∃ G∈eO m r1 r2 s lam m2 m3 r3,∃ x:(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m))×(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)),dS Zk m G (⟨D,x⟩:b7 2 m))
lemma vG {D:a8 m}:
    D ∈ jf m r1 r2 s lam m2 m3 r3↔D.2.1.val=s∧∃ G∈eO m r1 r2 s lam m2 m3 r3,
      ∃ x:(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m))×
        (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)),
        dS Zk m G (⟨D,x⟩:b7 2 m):=by
 simp only[jf,ZI,Zd,true_and]
lemma adc:∀ G∈eO m r1 r2 s lam m2 m3 r3,∃ D:b7 2 m,dS Zk m G D ∧D.1∈jf m r1 r2 s lam m2 m3 r3:=by intro G hG;have:Fact (WU 2):=⟨Zk⟩;have hsG:bD G=s:=((j5 G).mp hG).2.2.2.2.2.1;have w5:lcs G 1≠⊥:=(by intro h;apply hG.2.1;rw[eq_bot_iff, ← h];exact bC (by norm_num));obtain ⟨u,d,X,r,bU,pG, -, -, -, -,b8, -,hS⟩:=sw Zk hG.1 w5;have hsum:∑ t,d.a t=m:=(by have h1:=hS.fq.card;rw[hG.1]at h1;exact (Zj (TV 2) h1).symm);have LI:2≤d.s:=(by rw[pG]; exact bU);have hc:dS Zk m G (hS.lJ Zk m b8 LI hsum):=⟨u,d,X,r,hS,b8,LI,hsum,rfl⟩;have hDs:(hS.lJ Zk m b8 LI hsum).1.2.1.val=s:=pG.trans hsG;exact ⟨_,hc,vG.mpr ⟨hDs,G,hG,(hS.lJ Zk m b8 LI hsum).2,hc⟩⟩
lemma cnt3_code_facts {G:FiniteGrp.{0}} (hG:G∈eO m r1 r2 s lam m2 m3 r3)
    {D:a8 m} {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)}
    (hc:dS Zk m G (⟨D,(B,C)⟩:b7 2 m)):
    D.1.val=3∧aW D 0=r1∧aW D 1=r2∧aW D 2=r3∧s≤D.2.1.val∧m3≤ m2∧
      (∀ h:0<D.1.val,sL (bT D) ⟨0,h⟩=r1+lam)∧
      (∀ h:1<D.1.val,sL (bT D) ⟨1,h⟩=m2 - m3)∧
      (∀ h:2<D.1.val,sL (bT D) ⟨2,h⟩=m3):=by
 have:Fact (WU 2):=⟨Zk⟩
 obtain ⟨c_,h3,h4,gW,sP,hs, -,s7,Gv,hr3⟩:=(j5 G).mp hG
 have hm:=Ee hG
 have hc':=hc
 obtain ⟨u,d,X,r,hS,b8,bU,hsum,e⟩:=hc
 obtain ⟨c1,c2,c3, -⟩:=hS.k7 Zk b8 bU hsum e
 have hnL:=hS.acF Zk bU h3 h4
 have hD3:D.1.val=3:= c1.symm.trans hnL
 have L1:∀ h:1<D.1.val,sL (bT D) ⟨1,h⟩+m3=m2:=by
  intro h
  have a1:ZB (fo G 1)=2^sL (bT D) ⟨1,h⟩:=
    oO Zk hc' ⟨1,h⟩ (XC (show 1+1<D.1.val by omega))
  have a2:ZB (fo G 1)*ZB (lcs G 2)=ZB (lcs G 1):= oD 1;rw[a1,s7,Gv, ← XX]at a2;exact Zj (TV 2) a2
 have h1D:1<D.1.val:=by omega
 have aeE:m3≤ m2:=by have:=L1 h1D;omega
 refine ⟨hD3,?_,?_,?_,?_,aeE,?_,?_,?_⟩
 · rw[← c3 0 (by omega),hS.acy Zk,gW]
 · rw[← c3 1 (by omega),hS.abX,sP]
 · rw[← c3 2 (by omega),hS.ach Zk h4,hr3]
 · rw[← c2, ← hs];exact hS.Ly
 · intro h
   have a1:ZB (fo G 0)=2^sL (bT D) ⟨0,h⟩:=
     oO Zk hc' ⟨0,h⟩ (XC (show 0+1<D.1.val by omega))
   have a2:ZB (fo G 0)*ZB (lcs G 1)=ZB (lcs G 0):= oD 0;rw[a1,s7,lcs_zero,Yv,c_, ← XX]at a2;have:=Zj (TV 2) a2;omega
 · intro h;have:=L1 h;omega
 · intro h;have a1:ZB (fo G 2)=2^sL (bT D) ⟨2,h⟩:= oO Zk hc' ⟨2,h⟩ (XS h4);have a2:ZB (fo G 2)*ZB (lcs G 3)=ZB (lcs G 2):= oD 2;rw[a1,h4,VA,Ud,Gv]at a2;exact Zj (TV 2) a2
lemma m7 {D:a8 m} (hD:D∈jf m r1 r2 s lam m2 m3 r3):
    D.1.val=3∧aW D 0=r1∧aW D 1=r2∧aW D 2=r3∧D.2.1.val=s∧m3≤ m2∧
      (∀ h:0<D.1.val,sL (bT D) ⟨0,h⟩=r1+lam)∧
      (∀ h:1<D.1.val,sL (bT D) ⟨1,h⟩=m2 - m3)∧
      (∀ h:2<D.1.val,sL (bT D) ⟨2,h⟩=m3):=by
 obtain ⟨hDs,G,hG,⟨B,C⟩,hc⟩:=vG.mp hD
 obtain ⟨a1,a2,a3,a4, -,a6⟩:= cnt3_code_facts hG hc
 exact ⟨a1,a2,a3,a4,hDs,a6⟩
lemma C6 {D:a8 m} (hD:D∈jf m r1 r2 s lam m2 m3 r3)
    (h2:2<D.1.val):
    aF D (aP h2)=r1∧aF D (aY h2)=r2∧aF D (bZ h2)=r3∧
      D.2.1.val=s∧m3≤ m2∧
      ∑ v,bT D ⟨aP h2,v⟩=r1+lam∧∑ v,bT D ⟨aY h2,v⟩=m2 - m3∧
      ∑ v,bT D ⟨bZ h2,v⟩=m3:=by
 obtain ⟨-,hR0,hR1,hR2,hs,hm,m_,Qy,O8⟩:=m7 hD
 exact ⟨hR0,hR1,hR2,hs,hm,m_ (by omega),Qy (by omega),O8 h2⟩
lemma JO {D:a8 m} (hD:D∈jf m r1 r2 s lam m2 m3 r3):kN (bT D)=lC r1 r2 r3 lam m2 m3:=by obtain ⟨h3,hR0,hR1,hR2, -,hm,m_,Qy,O8⟩:=m7 hD;rw[Fo (bT D) h3 r1 r2 r3 (r1+lam) (m2 - m3) m3 ?_ ?_];(· unfold lC;rw[V5 hm,Yk]);(· rintro ⟨i,hi⟩;have:i<3:=(by omega);interval_cases i;(· show aW D 0=_;simp[hR0]);(· show aW D 1=_;simp[hR1]);· show aW D 2=_;simp[hR2]);· rintro ⟨i,hi⟩;have:i<3:=(by omega);interval_cases i;(· rw[m_ hi];simp);(· rw[Qy hi];simp);· rw[O8 hi];simp
lemma aaF {D:a8 m} (hD:D∈jf m r1 r2 s lam m2 m3 r3):kN (bT D)≤lC r1 r2 r3 lam m2 m3:=(JO hD).le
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
def Ew {r n:ℕ} {M:Type*} [Neg M] [Zero M] (y:Fin r→Fin r→Fin n→M):
    Fin n→Matrix (Fin r) (Fin r) M:=
  λv j k=>if j<k then y j k v else if k<j then -y k j v else 0
def gX (p:ℕ) {r n:ℕ} (x:Fin r→Fin r→Fin n→ℕ):Fin n→Matrix (Fin r) (Fin r) (ZMod p):=Ew (λj k v=> (x j k v:ZMod p))
lemma Nd {r n:ℕ} {M:Type*} [Neg M] [Zero M] {y y':Fin r→Fin r→Fin n→M} (h:∀ j k,j<k→∀ v,y j k v=y' j k v):Ew y=Ew y':=by funext v;ext j k;show (if j<k then y j k v else if k<j then -y k j v else 0)=(if j<k then y' j k v else if k<j then -y' k j v else 0);split_ifs with h1 h2;(· exact h j k h1 v);(· rw[h k j h2 v]);· rfl
lemma Fk {F:Type*} [Field F] {r n:ℕ} (y:Fin r→Fin r→Fin n→F) (M:Fin n→Matrix (Fin r) (Fin r) F) (hA:∀ v,Alt2.kO (M v)) (h:∀ j k,j<k→∀ v,M v j k=y j k v):Ew y=M:=by funext v;ext j k;show (if j<k then y j k v else if k<j then -y k j v else 0)=M v j k;split_ifs with h1 h2;(· exact (h j k h1 v).symm);(· rw[(hA v).2 k j,h k j h2 v]);· have vY:j=k:=le_antisymm (not_lt.1 h2) (not_lt.1 h1);subst vY;exact ((hA v).1 _).symm
lemma MZ (p:ℕ) {m:ℕ} (D:a8 m) (h2:2<D.1.val) (co:ℕ→ℕ) (x:kH D h2):gX p (nO D h2 co x).1=gX p x.1:=Nd λj k vY v=>by show (((if j<k then x.1 j k v else 0:ℕ)):ZMod p)=_;rw[if_pos vY]
end CbtTup
section CbtLead
variable {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ}
end CbtLead
section CbtBasis
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G}
lemma aZ.aau [hp:Fact p.Prime] [Finite G] (S:aZ p a g)
    (h0:0<c) (kF:p^r ⟨0,h0⟩*ZB (cD p G)=ZB G):
    ∃ bV:Basis (Fin (r ⟨0,h0⟩)) (ZMod p) (Additive (VQ p G)),
      ∀ j,bV j=ZC (cE p G (g ⟨⟨0,h0⟩,j⟩)):=by
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yy (ZMod p) (Additive (VQ p G)):=inferInstance
 let w:Fin (r ⟨0,h0⟩)→ Additive (VQ p G):=λj=>ZC (cE p G (g ⟨⟨0,h0⟩,j⟩))
 have key :∀ x:G,ZC (cE p G x)∈ZT (ZMod p) (ZF w):=by
  intro x;have hx:x∈lcs G ((⟨0,h0⟩:Fin c):ℕ):=ZQ x
  have hb:=S.p7 ⟨0,h0⟩ ((cE p G).comp (lcs G ((⟨0,h0⟩:Fin c):ℕ)).subtype)
    (λy hy=>by show cE p G (y:G)=1;refine (Zn).1 ?_;rw[EU];exact dK p 0 hy)
    (λv=> (S.nf.coord x ⟨⟨0,h0⟩,v⟩).val)
    (mo g S.mem (λh=> (S.nf.coord x h).val) ⟨0,h0⟩) hx
    (S.oN ⟨0,h0⟩ hx)
  have e :ZC (cE p G x)=∑ v,(S.nf.coord x ⟨⟨0,h0⟩,v⟩).val•w v:=by
   calc Additive.ofMul (cE p G x)=ZC
         ((cE p G).comp (lcs G ((⟨0,h0⟩:Fin c):ℕ)).subtype ⟨x,hx⟩):=rfl
     _=ZC (∏ v:Fin (r ⟨0,h0⟩),(cE p G).comp (lcs G ((⟨0,h0⟩:Fin c):ℕ)).subtype ⟨g ⟨⟨0,h0⟩,v⟩,S.mem ⟨⟨0,h0⟩,v⟩⟩^(S.nf.coord x ⟨⟨0,h0⟩,v⟩).val):= congrArg ZC hb
     _=_:=by rw[ofMul_prod];exact Z5 rfl λv _=>ofMul_pow _ _
  rw[e];exact sum_mem λv _=>nsmul_mem (Z6 (SH (f:=w) v):w v∈ZT (ZMod p) (ZF w)) _
 have qU:⊤≤ZT (ZMod p) (ZF w):=by intro y _;obtain ⟨x,hx⟩:= cV (p:=p) (G:=G) (ZK y);have e:y=ZC (cE p G x):=(by rw[hx];rfl);rw[e];exact key x
 have c_:Zy (Fin (r ⟨0,h0⟩))=WV (ZMod p) (Additive (VQ p G)):=by rw[Z3];have h1:=jo (p:=p) (cD p G);rw[yD (p:=p) (G:=G)]at h1;have h3:=Zr (cD p G);rw[h1, ← kF,mul_comm (p^r ⟨0,h0⟩)]at h3;have mC:0<ZB (cD p G):=XM;exact (Zj hp.out.two_le (Xp mC h3)).symm
 refine ⟨basisOfTopLeSpanOfCardEqFinrank w qU c_,λj=>?_⟩
 rw[Ru]
end CbtBasis
section CbtTuple
variable {G:Type} [Group G] [Finite G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
end CbtTuple
section CbtBrDef
variable {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
end CbtBrDef
section CbtReal
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G} {S:aZ p a g} {h2:2<c} {b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ} {b1:Fin (r (aY h2))→Fin (r (aY h2))→ℕ} {b2:Fin (r (bZ h2))→Fin (r (bZ h2))→ℕ}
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
lemma aes:acP:=by intro m r1 r2 s lam m2 m3 r3 G hG;obtain ⟨D,hc,hD⟩:=adc G hG;have h3:D.1.1.val=3:=(m7 hD).1;have h2:2<D.1.1.val:=(by omega);obtain ⟨gW,sP, -,hs, -, -,bU,hs3⟩:=C6 hD h2;exact ⟨D,hc,⟨h2,h3,hs,gW,sP,bU,hs3⟩,aaF hD⟩
variable {m r1 r2 s lam m2 m3 r3:ℕ}
end CNT3Final
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
section Mult3FinalDefs
abbrev oq:Type 1:=(m k:ℕ)→FiniteGrp.{0}→ b7 2 m→Prop
abbrev EE {m:ℕ} (D:a8 m):Type:=Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)
def oB (F:oq) (m r1 r2 s m2 m3 r3 k:ℕ) (D:a8 m) (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)):Set (EE D):={C | ∃ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,F m k G (⟨D,(B,C)⟩:b7 2 m)}
def aai (F:oq):Prop:=∃ C:ℕ,∀ m r1 r2 s m2 m3 r3 k:ℕ,∀ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,(∀ x:b7 2 m,F m k G x→dS Zk m G x∧x.1.2.1.val=s)∧2^((r1 - s)^2)≤{x:b7 2 m | F m k G x}.ncard*2^((r1 - s)*k+C*m)
def aaj (F:oq):Prop:=∃ C:ℕ,∀ m r1 r2 s m2 m3 r3 k:ℕ,∀ D:a8 m,q8 r1 r2 s m2 m3 D→∀ B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m),∃ S:ℕ→ Set (EE D),oB F m r1 r2 s m2 m3 r3 k D B⊆ ⋃ β∈jE s m2 m3,S β∧∀ β∈jE s m2 m3,(S β).ncard*2^(s*k*r2)≤oI r1 r2 s m2 m3 β *2^(k*(r1 - k)+C*m)
def Q2:Prop:=∃ C:ℝ,∀ m r1 r2 s m2 m3 r3:ℕ,(eO m r1 r2 s 0 m2 m3 r3).Nonempty→∃ b2 k:ℕ,m3≤ s*b2∧b2≤ m2 - m3∧b2≤ m3∧k≤ r1 - s∧Real.logb 2 ((fG m r1 r2 s 0 m2 m3 r3).ncard:ℝ)≤C*(m:ℝ)*((Yj 2 m:ℝ)+1)+(lC r1 r2 r3 0 m2 m3:ℝ)+lL r1 r2 s m2 m3 b2 - ((r1 - s:ℕ):ℝ)^2+(k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2)
end Mult3FinalDefs
namespace Mult3
section M3FDecomp
variable {m r1 r2 s m2 m3 r3:ℕ}
lemma acq {lam z k:ℕ} {G:FiniteGrp.{0}} (hG:G∈fF m r1 r2 s lam m2 m3 r3 z k):k≤ r1 - s:=by have:=Ie hG;omega
lemma aa2 {G:FiniteGrp.{0}} (hG:G∈eO m r1 r2 s 0 m2 m3 r3):∃ k:ℕ,k≤ r1 - s∧G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k:=by obtain ⟨z,k,h1,h2,hz⟩:=BJ hG;have Gm:z=r1 - s:=(by omega);rw[Gm]at hz;exact ⟨k,acq hz,hz⟩
lemma z5:
    (fG m r1 r2 s 0 m2 m3 r3).ncard≤
      ∑ k∈ZR (r1 - s+1),(iz m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard:=by
 have gG:fG m r1 r2 s 0 m2 m3 r3⊆ ⋃ k∈ZR (r1 - s+1),iz m r1 r2 s 0 m2 m3 r3 (r1 - s) k:=by rintro _ ⟨G,hG,rfl⟩;obtain ⟨k,hk,hGk⟩:=aa2 hG;exact Vg.2 ⟨k,Zz.2 (by omega),G,hGk,rfl⟩
 have B5:(⋃ k∈ZR (r1 - s+1),iz m r1 r2 s 0 m2 m3 r3 (r1 - s) k).Finite:= oM.subset (Set.iUnion₂_subset λk _=>sO)
 exact (YY gG B5).trans (nS _ _)
end M3FDecomp
end Mult3
section M3FBook
lemma zD {β:Type*} [Fintype β] (T:Set FiniteGrp.{0})
    (hT:(Yq (ZM FiniteGrp.{0}) '' T).Finite)
    (R:FiniteGrp.{0}→β→Prop)
    (Nl:∀ G∈T,∀ H∈T,∀ d,R G d→R H d→Nonempty (G≃*H)) (M:ℕ)
    (hM:∀ G∈T,M≤{d | R G d}.ncard):
    (Yq (ZM FiniteGrp.{0}) '' T).ncard*M≤
      {d | ∃ G∈T,R G d}.ncard:=by
  classical
  let P:Quotient (ZM FiniteGrp.{0})→Finset β:=λq=>Za.filter (λd=> ∃ G∈T,Yq (ZM FiniteGrp.{0}) G=q∧R G d)
  have wJ:∀ x∈hT.toFinset,∀ y∈hT.toFinset,x≠y→Disjoint (P x) (P y):=by intro x _ y _ Bh;rw[U3];intro d hdx hdy;simp only[P,ZI,Zd,true_and]at hdx hdy;obtain ⟨G,hG,rfl,hGd⟩:=hdx;obtain ⟨H,hH,rfl,hHd⟩:=hdy;apply Bh;obtain ⟨e⟩:=Nl G hG H hH d hGd hHd;exact Sd ⟨Xm (TZ e)⟩
  have gG:∀ q∈hT.toFinset,P q⊆(Zb {d | ∃ G∈T,R G d}).toFinset:=by intro q _ d hd;simp only[P,ZI,Zd,true_and]at hd;obtain ⟨G,hG, -,hGd⟩:=hd;rw[S8];exact ⟨G,hG,hGd⟩
  have hTq:∀ q∈hT.toFinset,M≤(P q).card:=by
   intro q hq;rw[S8]at hq;obtain ⟨G,hG,rfl⟩:=hq;refine (hM G hG).trans ?_
   calc {d | R G d}.ncard≤((P (Yq (ZM FiniteGrp.{0})
         G):Finset β):Set β).ncard:=by
         refine YY (λd hd=>?_) (Ph _)
         exact Yx.2 (ZI.2 ⟨Zd _,G,hG,rfl,hd⟩)
     _=_:=Xw _
  have h:=Mult3.Qr hT.toFinset P wJ _ gG M hTq
  rw[YG _ hT,YG _ (Zb _)]
  exact h
lemma Ea {β:Type*} [Fintype β] (T:Set FiniteGrp.{0})
    (hT:(Yq (ZM FiniteGrp.{0}) '' T).Finite)
    (R:FiniteGrp.{0}→β→Prop)
    (Nl:∀ G∈T,∀ H∈T,∀ d,R G d→R H d→Nonempty (G≃*H)) (M:ℝ)
    (hM:∀ G∈T,M≤({d | R G d}.ncard:ℝ)):
    ((Yq (ZM FiniteGrp.{0}) '' T).ncard:ℝ)*M≤
      ({d | ∃ G∈T,R G d}.ncard:ℝ):=by
  rcases lt_or_ge M 0 with hM0 | hM0
  · have h1:((Yq (ZM FiniteGrp.{0}) '' T).ncard:ℝ)*M≤ 0:=mul_nonpos_of_nonneg_of_nonpos (VB _) hM0.le;exact h1.trans (VB _)
  · have h:=zD T hT R Nl ⌈M⌉₊ (λG hG=>Nat.ceil_le.mpr (hM G hG))
    have h':((Yq (ZM FiniteGrp.{0}) '' T).ncard:ℝ)*
        (⌈M⌉₊ :ℝ)≤({d | ∃ G∈T,R G d}.ncard:ℝ):=by exact_mod_cast h
    exact (Ox (Nat.le_ceil M) (VB _)).trans h'
variable {m r1 r2 s lam m2 m3 r3:ℕ}
lemma aax {D:a8 m} (hD:D∈jf m r1 r2 s lam m2 m3 r3):q8 r1 r2 s m2 m3 D:=by have h3:D.1.val=3:=(m7 hD).1;have h2:2<D.1.val:=(by omega);obtain ⟨gW,sP, -,hs, -, -,bU,hs3⟩:=C6 hD h2;exact ⟨h2,h3,hs,gW,sP,bU,hs3⟩
noncomputable def nC (m r1 r2 s m2 m3 r3:ℕ):Finset (Σ D:a8 m,(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m))):=(jf m r1 r2 s 0 m2 m3 r3).sigma (λD => (Zb (oK Zk (eO m r1 r2 s 0 m2 m3 r3) D)).toFinset)
lemma K7:(nC m r1 r2 s m2 m3 r3).card≤Zy (a8 m)*2^lC r1 r2 r3 0 m2 m3:=by
 have:Fact (WU 2):=⟨Zk⟩;unfold nC;rw[OF]
 have hD:∀ D∈jf m r1 r2 s 0 m2 m3 r3,
     (Zb (oK Zk (eO m r1 r2 s 0 m2 m3 r3) D)).toFinset.card≤
       2^lC r1 r2 r3 0 m2 m3:=by
  intro D hD
  rw[← YG, ← JO hD]
  exact (t5 Zk _ D).trans (A7 D.1.val (aF D) (bT D) (zz D))
 refine (Z7 hD).trans ?_;rw[Yt,smul_eq_mul];exact Zi _ (Finset.card_le_univ _)
lemma GK (F:oq) {k:ℕ}
    (ab5:∀ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,∀ x:b7 2 m,F m k G x→dS Zk m G x∧x.1.2.1.val=s):
    {x : b7 2 m | ∃ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,F m k G x}.ncard≤
      ∑ i∈nC m r1 r2 s m2 m3 r3,
        (Zb (oB F m r1 r2 s m2 m3 r3 k i.1 i.2)).toFinset.card:=by
  refine Dq (β:=λi=>EE i.1) (nC m r1 r2 s m2 m3 r3) (λi=> (Zb (oB F m r1 r2 s m2 m3 r3 k i.1 i.2)).toFinset) (λi x c=>x =(⟨i.1,(i.2,c)⟩:b7 2 m)) ?_ ?_
  · intro x hx;obtain ⟨G,hG,hF⟩:=hx;obtain ⟨r4,hs⟩:=ab5 G hG x hF;have hGc:=yW hG;have cQ:(⟨x.1,x.2.1⟩:Σ D:a8 m,(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)))∈nC m r1 r2 s m2 m3 r3:=(by unfold nC;rw[SJ];exact ⟨vG.2 ⟨hs,G,hGc,x.2,r4⟩,(Zb _).mem_toFinset.2 ⟨G,hGc,x.2.2,r4⟩⟩);exact ⟨⟨x.1,x.2.1⟩,cQ,x.2.2,(Zb _).mem_toFinset.2 ⟨G,hG,hF⟩,rfl⟩
  · intro x1 _ x2 _ i c h1 h2;exact h1.trans h2.symm
lemma D7 (F:oq) {k:ℕ}
    (ab5:∀ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,∀ x:b7 2 m,F m k G x→dS Zk m G x∧x.1.2.1.val=s)
    (M:ℝ) (hM0:0≤M)
    (hM:∀ D∈jf m r1 r2 s 0 m2 m3 r3,∀ B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m),((oB F m r1 r2 s m2 m3 r3 k D B).ncard:ℝ)≤M):
    ({x:b7 2 m | ∃ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,F m k G x}.ncard:ℝ)≤
      (Zy (a8 m):ℝ)*2^lC r1 r2 r3 0 m2 m3*M:=by
  have h1:=GK F ab5
  have cT:∀ i∈nC m r1 r2 s m2 m3 r3,((Zb (oB F m r1 r2 s m2 m3 r3 k i.1 i.2)).toFinset.card:ℝ)≤M:=by intro i hi;rw[← YG];have gI:i.1∈jf m r1 r2 s 0 m2 m3 r3:=(by unfold nC at hi;exact (SJ.1 hi).1);exact hM i.1 gI i.2
  have h2:(∑ i∈nC m r1 r2 s m2 m3 r3,
      ((Zb (oB F m r1 r2 s m2 m3 r3 k i.1 i.2)).toFinset.card:ℝ))≤
        ((nC m r1 r2 s m2 m3 r3).card:ℝ)*M:=by
   refine (Z7 cT).trans (VG ?_)
   rw[Yt,nsmul_eq_mul]
  have h3:((nC m r1 r2 s m2 m3 r3).card:ℝ)≤(Zy (a8 m):ℝ)*2^lC r1 r2 r3 0 m2 m3:=by exact_mod_cast K7
  have n9:({x:b7 2 m | ∃ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,
      F m k G x}.ncard:ℝ)≤∑ i∈nC m r1 r2 s m2 m3 r3,
        ((Zb (oB F m r1 r2 s m2 m3 r3 k i.1 i.2)).toFinset.card:ℝ):=by
    exact_mod_cast h1
  exact n9.trans (h2.trans (mul_le_mul_of_nonneg_right h3 hM0))
end M3FBook
section M3FAssembly
lemma aaM {x a:ℝ} {u v:ℕ} (h:x*(2:ℝ)^u≤(2:ℝ)^a*(2:ℝ)^v):x≤(2:ℝ)^(a+(v:ℝ) - (u:ℝ)):=by
 rw [R6 (by norm_num),UF (by norm_num),Xr,
   Xr,le_div_iff₀ (by positivity)]
 exact h
lemma M4 {n a b:ℕ} (h:2^a≤n*2^b):(2:ℝ)^((a:ℝ) - (b:ℝ))≤(n:ℝ):=by
 rw [R6 (by norm_num),Xr,Xr,
   div_le_iff₀ (by positivity)]
 exact_mod_cast h
variable {m r1 r2 s m2 m3 r3:ℕ}
lemma GU (F:oq) {Cs Cm k b2:ℕ}
    (hS:∀ D:a8 m,q8 r1 r2 s m2 m3 D→∀ B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m),∃ S:ℕ→ Set (EE D),oB F m r1 r2 s m2 m3 r3 k D B⊆ ⋃ β∈jE s m2 m3,S β∧∀ β∈jE s m2 m3,(S β).ncard*2^(s*k*r2)≤oI r1 r2 s m2 m3 β *2^(k*(r1 - k)+Cs*m))
    (hM:∀ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,(∀ x:b7 2 m,F m k G x→dS Zk m G x∧x.1.2.1.val=s)∧2^((r1 - s)^2)≤{x:b7 2 m | F m k G x}.ncard*2^((r1 - s)*k+Cm*m))
    (kD:s≤ r1) (acj:r2≤ s.choose 2) (QG:m3≤ m2) (hk:k≤ r1 - s)
    (GW:∀ β∈jE s m2 m3,lL r1 r2 s m2 m3 β≤lL r1 r2 s m2 m3 b2):
    ((iz m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard:ℝ)≤
      (Fintype.card (a8 m):ℝ)*2^lC r1 r2 r3 0 m2 m3*
        ((((min (m2 - m3) m3:ℕ):ℝ)+1)*(2:ℝ)^(lL r1 r2 s m2 m3 b2+
          ((Cs+Cm:ℕ):ℝ)*m - ((r1 - s:ℕ):ℝ)^2+
            (k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2))):=by
  have NZ:k≤ r1:=by omega
  have oa :∀ D∈jf m r1 r2 s 0 m2 m3 r3,∀ B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→
      Fin (2^m),((oB F m r1 r2 s m2 m3 r3 k D B).ncard:ℝ)≤
        (((min (m2 - m3) m3:ℕ):ℝ)+1)*(2:ℝ)^(lL r1 r2 s m2 m3 b2+
          ((k*(r1 - k)+Cs*m:ℕ):ℝ) - ((s*k*r2:ℕ):ℝ)):=by
   intro D hD B
   obtain ⟨S,Cu,hSb⟩:=hS D (aax hD) B
   have h1:(oB F m r1 r2 s m2 m3 r3 k D B).ncard≤∑ β∈jE s m2 m3,(S β).ncard:=(YY Cu (Zb _)).trans (nS _ _)
   have n9:((oB F m r1 r2 s m2 m3 r3 k D B).ncard:ℝ)≤
       ∑ β∈jE s m2 m3,((S β).ncard:ℝ):=by exact_mod_cast h1
   refine n9.trans (cnt3_sum_rpow_le (JL s m2 m3) (λβ=> ((S β).ncard:ℝ))
     (fun β=>lL r1 r2 s m2 m3 β+((k*(r1 - k)+Cs*m:ℕ):ℝ) - ((s*k*r2:ℕ):ℝ)) b2 (λβ hβ=>?_) (λβ hβ=>by
         show lL r1 r2 s m2 m3 β+_ - _≤lL r1 r2 s m2 m3 b2+_ - _
         linarith[GW β hβ]))
   obtain ⟨hβa, -⟩:=FZ.mp hβ
   have eA:=LD (β:=β) kD acj QG (le_min_iff.mp hβa).1 (le_min_iff.mp hβa).2
   have h2:((S β).ncard:ℝ)*(2:ℝ)^(s*k*r2)≤(oI r1 r2 s m2 m3 β:ℝ)*(2:ℝ)^(k*(r1 - k)+Cs*m):=by exact_mod_cast hSb β hβ
   rw[eA]at h2
   exact aaM h2
  have hX:=D7 F (λG hG=> (hM G hG).1) _ (by positivity) oa
  have Nl:∀ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,∀ H∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,∀ d,F m k G d→F m k H d→Nonempty (G≃*H):=λG hG H hH d hGd hHd=>tB Zk ((hM G hG).1 d hGd).1 ((hM H hH).1 d hHd).1
  have hmul:=Ea (fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k) Db (F m k) Nl ((2:ℝ)^((((r1 - s)^2:ℕ):ℝ) - (((r1 - s)*k+Cm*m:ℕ):ℝ))) (λG hG=>M4 (hM G hG).2)
  have mC:(0:ℝ)< (2:ℝ)^((((r1 - s)^2:ℕ):ℝ) - (((r1 - s)*k+Cm*m:ℕ):ℝ)):=Real.rpow_pos_of_pos (by norm_num) _
  have hNk:((iz m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard:ℝ)≤
      (Fintype.card (a8 m):ℝ)*2^lC r1 r2 r3 0 m2 m3*
        ((((min (m2 - m3) m3:ℕ):ℝ)+1)*(2:ℝ)^(lL r1 r2 s m2 m3 b2+((k*(r1 - k)+Cs*m:ℕ):ℝ) - ((s*k*r2:ℕ):ℝ)))/
        (2:ℝ)^((((r1 - s)^2:ℕ):ℝ) - (((r1 - s)*k+Cm*m:ℕ):ℝ)):=by
   rw[le_div_iff₀ mC]
   exact hmul.trans hX
  refine hNk.trans (VG ?_)
  have hE:=Mult3.Fv (r1:ℝ) r2 s ((r1:ℝ) - s) k
  have acu:lL r1 r2 s m2 m3 b2+((k*(r1 - k)+Cs*m:ℕ):ℝ) -
      ((s*k*r2:ℕ):ℝ) - ((((r1 - s)^2:ℕ):ℝ) - (((r1 - s)*k+Cm*m:ℕ):ℝ))=
      lL r1 r2 s m2 m3 b2+((Cs+Cm:ℕ):ℝ)*m - ((r1 - s:ℕ):ℝ)^2+
        (k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2):=by
   push_cast[Vt NZ,Vt kD]
   linear_combination hE
  have ow:∀ a b:ℝ,(2:ℝ)^(a - b)=(2:ℝ)^a/(2:ℝ)^b:=λa b=>R6 (by norm_num) a b
  rw[← acu,ow (lL r1 r2 s m2 m3 b2+((k*(r1 - k)+Cs*m:ℕ):ℝ) - ((s*k*r2:ℕ):ℝ))]
  ring
lemma acC (F:oq) (hS:aaj F) (hM:aai F):Q2:=by
 obtain ⟨Cs,hCs⟩:=hS;obtain ⟨Cm,hCm⟩:=hM;obtain ⟨C0,Mm⟩:=adb;refine ⟨C0+1+(((Cs+Cm:ℕ):ℝ)+1),λm r1 r2 s m2 m3 r3 dY=>?_⟩;obtain ⟨hm,kD,acj,QG, -,acp,hN⟩:= cnt3_setup aes dY;obtain ⟨b2,vP,GW⟩:=UC (jE s m2 m3) (λβ=>lL r1 r2 s m2 m3 β) acp;obtain ⟨adC,afl⟩:=FZ.mp vP;obtain ⟨k0,C9,aeq⟩:=UC (ZR (r1 - s+1)) (λk:ℕ=> (k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2)) ⟨0,Zz.2 (by omega)⟩;have aeR:k0≤ r1 - s:=(by rw[Zz]at C9;omega);refine ⟨b2,k0,afl,(le_min_iff.mp adC).1,(le_min_iff.mp adC).2,aeR,?_⟩;have afT:=Ee dY.some_mem;set n:=min (m2 - m3) m3 with hn;set P:ℝ:=(Zy (a8 m):ℝ)*2^lC r1 r2 r3 0 m2 m3*((n:ℝ)+1) with hP;set Ψ:ℕ→ℝ:=λk=>lL r1 r2 s m2 m3 b2+((Cs+Cm:ℕ):ℝ)*m - ((r1 - s:ℕ):ℝ)^2+(k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2) with hΨ
 have hP0:0≤P:=by rw[hP];positivity
 have pJ :∀ k∈ZR (r1 - s+1),((iz m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard:ℝ)≤P*(2:ℝ)^(Ψ k0):=by
  intro k hk;have kW:k≤ r1 - s:=(by rw[Zz]at hk;omega);have h:=GU F (hCs m r1 r2 s m2 m3 r3 k) (hCm m r1 r2 s m2 m3 r3 k) kD acj QG kW (b2:=b2) GW;have hk2:(k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2)≤(k0:ℝ)*(2*(r1:ℝ) - s - k0 - (s:ℝ)*r2):=aeq k hk;have qd:(2:ℝ)^(Ψ k)≤(2:ℝ)^(Ψ k0):=by apply VJ (by norm_num);simp only[hΨ];linarith[hk2]
  calc ((iz m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard:ℝ)≤P*(2:ℝ)^(Ψ k):=by
        rw[hP,Uq _ ((n:ℝ)+1)]
        exact h
    _≤P*(2:ℝ)^(Ψ k0):= Ox qd hP0
 have hsum:((fG m r1 r2 s 0 m2 m3 r3).ncard:ℝ)≤∑ k∈ZR (r1 - s+1),((iz m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard:ℝ):=(by exact_mod_cast (Mult3.z5 (m:=m) (r1:=r1) (r2:=r2) (s:=s) (m2:=m2) (m3:=m3) (r3:=r3)));have aay:((fG m r1 r2 s 0 m2 m3 r3).ncard:ℝ)≤((r1 - s+1:ℕ):ℝ)*(P*(2:ℝ)^(Ψ k0)):=(by refine hsum.trans ((Z7 pJ).trans (VG ?_));rw[Yt,Xo,nsmul_eq_mul]);have hz2:((r1 - s+1:ℕ):ℝ)≤(2:ℝ)^((Yj 2 m:ℝ)+1):=by have h':m<2^(Yj 2 m+1):=UJ (by norm_num) m;have h'':r1 - s+1≤2^(Yj 2 m+1):=(by omega);have e:(2:ℝ)^((Yj 2 m:ℝ)+1)=(2:ℝ)^(Yj 2 m+1):=(by rw[← Xr,Nat.cast_add,PY]);rw[e];exact_mod_cast h''
 have adB:((fG m r1 r2 s 0 m2 m3 r3).ncard:ℝ)≤
     (Zy (a8 m):ℝ)*2^lC r1 r2 r3 0 m2 m3*
       (((n:ℝ)+1)*(2:ℝ)^(Ψ k0+((Yj 2 m:ℝ)+1))):=by
  refine aay.trans ?_
  calc ((r1 - s+1:ℕ):ℝ)*(P*(2:ℝ)^(Ψ k0))
      ≤(2:ℝ)^((Yj 2 m:ℝ)+1)*(P*(2:ℝ)^(Ψ k0)):=mul_le_mul_of_nonneg_right hz2 (mul_nonneg hP0 (Real.rpow_nonneg (by norm_num) _))
    _=_:=by rw[UF (by norm_num) (Ψ k0) ((Yj 2 m:ℝ)+1),hP];ring
 have b8:n≤ m:=(by omega);have B5:=aaL Mm hm b8 hN adB;have hm':(1:ℝ)≤ m:=(by exact_mod_cast hm);have Bk:(0:ℝ)≤(Yj 2 m:ℝ):=VB _;have hCC:(0:ℝ)≤((Cs+Cm:ℕ):ℝ):=VB _
 have key:((Cs+Cm:ℕ):ℝ)*m+((Yj 2 m:ℝ)+1)≤(((Cs+Cm:ℕ):ℝ)+1)*m*((Yj 2 m:ℝ)+1):=by
  nlinarith[mul_nonneg (mul_nonneg hCC (by linarith:(0:ℝ)≤ m)) Bk,
    mul_nonneg (sub_nonneg.mpr hm') (by linarith:(0:ℝ)≤(Yj 2 m:ℝ)+1)]
 simp only[hΨ]at B5;linarith[B5,key]
end M3FAssembly
section M3FRedA
open CategoryTheory
lemma mult3_redA_H2 (F:oq) (hSv:aaj F) (hMt:aai F):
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
      Real.logb 2 ((Yq (isIsomorphicSetoid FiniteGrp.{0}) '' S).ncard:ℝ)≤
        C*(m:ℝ)*((Yj 2 m:ℝ)+1)+
        ((r1*m2+(r1 - 1)*(s1 - r1)+(r2*m3+(r2 - 1)*(m2 - m3 - r2))+(r3 - 1)*(m3 - r3):ℕ):ℝ)+
        (((r1.choose 2:ℝ) - r2)*m2+(b2:ℝ)*((s:ℝ)*((r2:ℝ)+m3 - b2+1) - ((r1 - s).choose 2:ℝ))) -
        ((r1 - s:ℕ):ℝ)^2+(k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2):=by
  obtain ⟨C,hC⟩:=acC F hSv hMt
  refine ⟨C,λm r1 r2 s s1 m2 m3 r3 S hS hs1 _ dY=>?_⟩
  have adT:S=eO m r1 r2 s 0 m2 m3 r3:=by rw[hS,hs1,eO,SY]
  have ab_:(eO m r1 r2 s 0 m2 m3 r3).Nonempty:=by rw[← adT];exact dY
  obtain ⟨b2,k,h1,h2,h3,h4,abW⟩:=hC m r1 r2 s m2 m3 r3 ab_
  refine ⟨b2,k,h1,h2,h3,h4,?_⟩
  have e1:fG m r1 r2 s 0 m2 m3 r3=Yq (isIsomorphicSetoid FiniteGrp.{0}) '' S:=by unfold fG;rw[adT]
  rw[e1]at abW
  rw[hs1,Nat.sub_self]
  unfold lC lL at abW
  exact abW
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
  map_add':=by intro a b;funext t;simp only[Vz];split_ifs<;>simp
  map_smul':=by intro c a;funext t;simp only[SD,smul_eq_mul,OI];split_ifs<;>simp
lemma m5 (s:ℕ) (w:Fin n→F) (t:Fin n):
    oX (F:=F) s w t=if s≤t.val then w t else 0:=rfl
lemma Fw (s:ℕ) (K:Submodule F (Fin n→F))
    (hK:∀ w∈K,(∀ t:Fin n,s≤t.val→w t=0)→w=0):
    ∃ P:Finset (Fin n),P.card= finrank F K∧(∀ t∈P,s≤t.val)∧
      ∀ t∈P,∃ w∈K,∀ t'∈P,w t'=if t'=t then 1 else 0:=by
  classical
  set f:= oX (F:=F) (n:=n) s with hf
  have eW:Zv (f.comp K.subtype):=by intro a b hab;apply Zm;have h:=hK ((a:Fin n→F) - b) (K.sub_mem a.2 b.2) (λt ht=>by have h1:= congrFun hab t;have e1:(f.comp K.subtype) a t=(a:Fin n→F) t:=(by show oX s (a:Fin n→F) t=_;rw[m5,if_pos ht]);have e2:(f.comp K.subtype) b t=(b:Fin n→F) t:=(by show oX s (b:Fin n→F) t=_;rw[m5,if_pos ht]);rw[e1,e2]at h1;rw[Sh,h1,sub_self]);exact sub_eq_zero.mp h
  have Bz:finrank F (P9 (f.comp K.subtype))= finrank F K:=LinearMap.finrank_range_of_inj eW
  obtain ⟨S,hS, -,kB⟩:=Alt2.Da (P9 (f.comp K.subtype))
  have aa4:∀ t∈S,s≤t.val:=by intro t ht;by_contra f8;obtain ⟨v,hv,hvt⟩:=kB (λi=>if i=⟨t,ht⟩ then 1 else 0);obtain ⟨w,rfl⟩:=R7.mp hv;have h1:=hvt ⟨t,ht⟩;rw[if_pos rfl]at h1;have h2:(f.comp K.subtype) w t=0:=(by show oX s (w:Fin n→F) t=0;rw[m5,if_neg f8]);exact zero_ne_one (h2.symm.trans h1)
  refine ⟨S,hS.trans Bz,aa4,λt ht=>?_⟩
  obtain ⟨v,hv,hvt⟩:=kB (λi=>if i=⟨t,ht⟩ then 1 else 0)
  obtain ⟨w,rfl⟩:=R7.mp hv
  refine ⟨w,w.2,λt' jc=>?_⟩
  have h1:=hvt ⟨t',jc⟩
  have h2:(f.comp K.subtype) w t'=(w:Fin n→F) t':=by show oX s (w:Fin n→F) t'=_;rw[m5,if_pos (aa4 t' jc)]
  rw[← h2]
  refine h1.trans ?_
  by_cases Mv:t'=t
  · rw[if_pos (Zm Mv),if_pos Mv]
  · rw[if_neg (λh=>Mv (congrArg Y4 h)),if_neg Mv]
lemma BG {V:Type*} [AddCommGroup V] [Module F V] [Finite V]:Finite (Submodule F V):=YM (λq:Submodule F V=>λx:V=>x∈q) (λ_ _ hpq=>SetLike.ext λx =>Iff.of_eq (congrFun hpq x))
end M3tPivot
section M3tKC
def Cj (p:ℕ) {r1 r2:ℕ} (s:ℕ) (K:Submodule (ZMod p) (Fin r1→ZMod p)) (M:Fin r2→Matrix (Fin r1) (Fin r1) (ZMod p)):Prop:=∀ w∈K,∀ j:Fin r1,(j:ℕ)<s→∀ v,∑ t,M v j t *w t=0
def jh (r1 s:ℕ):Finset (Fin r1×Fin r1):=Za.filter (λq=>q.1<q.2∧(q.1:ℕ)<s)
lemma l_ {r1 s:ℕ} {q:Fin r1×Fin r1}:q∈jh r1 s↔q.1<q.2∧(q.1:ℕ)<s:=by unfold jh;rw[ZI];exact ⟨λh=>h.2,λh=> ⟨Zd _,h⟩⟩
lemma Q3 (r1 s:ℕ):(jh r1 s).card+(r1 - s).choose 2=r1.choose 2:=by
 classical
 set T:=(Za:Finset (Fin r1×Fin r1)).filter (λq=>q.1<q.2) with rF;have JH:T.card=r1.choose 2:=(by have h0:=kd r1 0;rw[Uh]at h0;rw[← h0,rF];congr 1;ext q;simp);have LZ:jh r1 s=T.filter (λq=> (q.1:ℕ)<s):=(by ext q;rw[l_,rF,ZI,ZI];simp);have FU:(T.filter (λq=> ¬ (q.1:ℕ)<s)).card=(r1 - s).choose 2:=(by rw[← kd r1 s,rF];congr 1;ext q;simp);rw[LZ, ← FU,U4,JH]
lemma mD (p:ℕ) {r n:ℕ} (x:Fin r→Fin r→Fin n→ℕ) (v:Fin n)
    (j k:Fin r):gX p x v j k=
      if j<k then ((x j k v:ℕ):ZMod p) else if k<j then -((x k j v:ℕ):ZMod p) else 0:=
  rfl
variable {p:ℕ} [hpf:Fact p.Prime]
lemma aa7 {r1 r2 s:ℕ} {K:Submodule (ZMod p) (Fin r1→ZMod p)} {P:Finset (Fin r1)} (hP:∀ t∈P,s≤t.val) {x x':Fin r1→Fin r1→Fin r2→ℕ} (hx:Cj p s K (gX p x)) (pO:Cj p s K (gX p x')) (Kk:∀ j t',(j,t')∈jh r1 s→t'∉P→x j t'=x' j t') {t:Fin r1} (ht:t∈P) {w:Fin r1→ZMod p} (hwK:w∈K) (hw:∀ t'∈P,w t'=if t'=t then 1 else 0) {j:Fin r1} (hj:(j:ℕ)<s) (v:Fin r2):((x j t v:ℕ):ZMod p)=((x' j t v:ℕ):ZMod p):=by
  have e1:=hx w hwK j hj v;have e2:=pO w hwK j hj v;have hst:=hP t ht;have hjt:j<t:=XQ.mpr (by omega)
  have key : ∑ t',(gX p x v j t' - gX p x' v j t')*w t'=(gX p x v j t - gX p x' v j t)*w t:=by
   refine Uz t (λt' _ jc=>?_) (λh=>absurd (Zd t) h);by_cases htP:t'∈P;· rw[hw t' htP,if_neg jc,mul_zero]
   · have hc :gX p x v j t'=gX p x' v j t':=by
       rw[mD,mD];by_cases h1:j<t';· rw[if_pos h1,if_pos h1,Kk j t' (l_.mpr ⟨h1,hj⟩) htP]
       · by_cases h2:t'<j
         · have hq:(t',j)∈jh r1 s:=
             l_.mpr ⟨h2,show (t':ℕ)<s by have:=XQ.mp h2; omega⟩
           have hjP:j∉P:=λhjP=>by have:=hP j hjP; omega
           rw[if_neg h1,if_pos h2,if_neg h1,if_pos h2,Kk t' j hq hjP]
         · rw[if_neg h1,if_neg h2,if_neg h1,if_neg h2]
     rw[hc,sub_self,zero_mul]
  have hsum:∑ t',(gX p x v j t' - gX p x' v j t')*w t'=0:=(by simp only[sub_mul,R5];rw[e1,e2,sub_self]);rw[key,hw t ht,if_pos rfl,Ud,sub_eq_zero,mD,mD,if_pos hjt,if_pos hjt]at hsum;exact hsum
lemma Km {y a:ℕ} (ha:1≤a) (hy:y<p^a):y/p<p^(a - 1):=by rw[VS hpf.out.pos, ← X8,V5 ha];exact hy
lemma MS {r1 r2 s:ℕ} (hs:s≤ r1) (a:Fin r2→ℕ) (ha:∀ v,1≤a v)
    (K:Submodule (ZMod p) (Fin r1→ZMod p))
    (hK:∀ w∈K,(∀ t:Fin r1,s≤t.val→w t=0)→w=0)
    (Dp:Finset (Fin r1×Fin r1)) (Gb:∀ q∈Dp,q.1<q.2∧(q.2:ℕ)<s)
    (wD:Fin r1×Fin r1→Fin r2→ℕ)
    (Λ:Set (Fin r1→Fin r1→Fin r2→ℕ))
    (hΛ:∀ x∈Λ,Cj p s K (gX p x)∧(∀ j k v,x j k v<p^a v)∧∀ q∈Dp,x q.1 q.2=wD q):
    ((fun x:Fin r1→Fin r1→Fin r2→ℕ=>λq:↥(jh r1 s)=>x q.1.1 q.1.2) '' Λ).ncard*
        p^(s*finrank (ZMod p) K*r2)≤
      p^((∑ v,a v)*((jh r1 s).card - Dp.card)):=by
  classical
  obtain ⟨P,LZ,FU,hPw⟩:=Fw (F:=ZMod p) s K hK
  choose! wv ae4 hwv using hPw
  set Pc:=jh r1 s with D9
  set Sc:Finset (Fin r1):=Za.filter (λj:Fin r1=> (j:ℕ)<s) with adY
  set Pv:Finset (Fin r1×Fin r1):=Sc×ˢ P with adI
  set A:=(Pc \ Pv) \ Dp with acY
  have acL:Pv⊆Pc:=by intro q hq;obtain ⟨h1,h2⟩:=XL.mp hq;have hj:((q.1:Fin r1):ℕ)<s:=(ZI.mp h1).2;have ht:=FU q.2 h2;exact l_.mpr ⟨XQ.mpr (by omega),hj⟩
  have ad7:Dp⊆Pc \ Pv:=by intro q hq;obtain ⟨h1,h2⟩:=Gb q hq;refine X7.mpr ⟨l_.mpr ⟨h1,by have:=XQ.mp h1; omega⟩,?_⟩;intro hv;have:=FU q.2 (XL.mp hv).2;omega
  have adZ:Sc.card=s:=by have e:Sc=(Za:Finset (Fin s)).map (Fin.castLEEmb hs):=(by ext j;rw[adY,ZI,Finset.mem_map];constructor;(· rintro ⟨-,hj⟩;exact ⟨⟨j,hj⟩,Zd _,YU rfl⟩);· rintro ⟨i, -,rfl⟩;exact ⟨Zd _,i.isLt⟩);rw[e,Finset.card_map,Y9,Z3]
  have ac8:Pv.card=s*finrank (ZMod p) K:=by rw[adI,Finset.card_product,adZ,LZ]
  have afL:A.card+Dp.card+Pv.card=Pc.card:=by have h1:=Xd ad7;have h2:=Xd acL;rw[acY];omega
  have afb:∀ q∈A,q∈Pc:=λq hq=> (X7.mp (X7.mp hq).1).1
  let ψ:=λx:Fin r1→Fin r1→Fin r2→ℕ=>λq:↥Pc=>x q.1.1 q.1.2
  let Φ:(↥Pc→Fin r2→ℕ)→(↥A→(v:Fin r2)→Fin (p^a v))×(↥Pv→(v:Fin r2)→Fin (p^(a v - 1))):=λy=> (λq v=> ⟨y ⟨q.1,afb q.1 q.2⟩ v % p^a v,VT _ (Y8 hpf.out.pos _)⟩,λq v=> ⟨(y ⟨q.1,acL q.2⟩ v/p) % p^(a v - 1),VT _ (Y8 hpf.out.pos _)⟩)
  have eW:WT Φ (ψ '' Λ):=by rintro _ ⟨x,hx,rfl⟩ _ ⟨x',pO,rfl⟩ hΦ;obtain ⟨hkx,hbx,hdx⟩:=hΛ x hx;obtain ⟨aeZ,adn,aeU⟩:=hΛ x' pO;have aeM:∀ q (hq:q∈A),x q.1 q.2=x' q.1 q.2:=(by intro q hq;funext v;have h:= congrArg (λF=> ((F.1 ⟨q,hq⟩ v:Fin _):ℕ)) hΦ;simp only[Φ,ψ]at h;rwa[WD (hbx _ _ _),WD (adn _ _ _)]at h);have Kk:∀ j t',(j,t')∈Pc→t'∉P→x j t'=x' j t':=(by intro j t' hq jc;by_cases hD:(j,t')∈Dp;(· exact (hdx _ hD).trans (aeU _ hD).symm);· refine aeM (j,t') ?_;rw[acY,X7,X7];exact ⟨⟨hq,λhv=>jc (XL.mp hv).2⟩,hD⟩);funext q v;show x q.1.1 q.1.2 v=x' q.1.1 q.1.2 v;have adK:=l_.mp q.2;by_cases hqv:q.1∈Pv;(· have ht:q.1.2∈P:=(XL.mp hqv).2;have adu:=aa7 FU hkx aeZ Kk ht (ae4 _ ht) (hwv _ ht) adK.2 v;rw[ZMod.natCast_eq_natCast_iff']at adu;have ab4:= congrArg (λF=> ((F.2 ⟨q.1,hqv⟩ v:Fin _):ℕ)) hΦ;simp only[Φ,ψ]at ab4;rw[WD (Km (ha v) (hbx _ _ _)),WD (Km (ha v) (adn _ _ _))]at ab4;rw[← W7 (x q.1.1 q.1.2 v) p, ← W7 (x' q.1.1 q.1.2 v) p,ab4,adu]);· refine congrFun (Kk q.1.1 q.1.2 q.2 (λht=>hqv ?_)) v;exact XL.mpr ⟨ZI.mpr ⟨Zd _,adK.2⟩,ht⟩
  have cT:=YL Φ (λ_ _=>Set.mem_univ _) eW (Zb (Rh:Set ((↥A→(v:Fin r2)→Fin (p^a v))×(↥Pv→(v:Fin r2)→Fin (p^(a v - 1))))))
  rw[Set.ncard_univ,W3,Xx,Xx,nI,nI,YF (α:=↥A),Wf,YF (α:=↥Pv),Wf]at cT
  have acS:∑ v,(a v - 1)+r2=∑ v,a v:=by
   have e1:∑ v,a v=∑ v,((a v - 1)+1):=
     Z5 rfl λv _=>by have:=ha v; omega
   rw[e1,WG];simp
  have sP:r2≤∑ v,a v:=by omega
  calc (ψ '' Λ).ncard*p^(s*finrank (ZMod p) K*r2)
      ≤((p^∑ v,a v)^A.card*(p^∑ v,(a v - 1))^Pv.card)*p^(s*finrank (ZMod p) K*r2):=Zi _ cT
    _ = p^((∑ v,a v)*(Pc.card - Dp.card)):=by
        rw[← WP, ← WP, ← XX, ← XX];congr 1;have e2:Pc.card - Dp.card=A.card+s*finrank (ZMod p) K:=by omega
        have e3:∑ v,(a v - 1)=∑ v,a v - r2:=by omega
        rw[e2,ac8,e3]
        obtain ⟨c,hc⟩:∃ c,∑ v,a v=r2+ c:=⟨∑ v,a v - r2,by omega⟩
        rw[hc,Yk];ring
end M3tKC
section M3tSaving
variable {p:ℕ}
def e7 {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (D:a8 m) (h2:2<D.1.val) (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)) (K:Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p)):Set (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):={C | C∈jq hp T D B∧Cj p D.2.1.val K (gX p (jT D h2 C).1)}
lemma aaC (s2 r2 Pc X β:ℕ) (h1:r2≤Pc) (h2:β≤ s2):s2*(Pc - r2)+((Pc+X - Pc)*s2 - X*β)=(Pc+X - r2)*s2 - X*β:=by obtain ⟨e,rfl⟩:=PV h1;obtain ⟨c,rfl⟩:=PV h2;have e1:r2+e+X - (r2+e)=X:=(by omega);have e2:r2+e - r2=e:=(by omega);have e3:r2+e+X - r2=e+X:=(by omega);have e4:X*(β+ c) - X*β=X*c:=(by rw[show X*(β+ c)=X*c+X*β by ring,Xh]);have e5:(e+X)*(β+ c) - X*β=e *(β+ c)+X*c:=(by rw[show (e+X)*(β+ c)=e *(β+ c)+X*c+X*β by ring,Xh]);rw[e1,e2,e3,e4,e5];ring
lemma w9 {m :ℕ} [Fact p.Prime] (hp:p.Prime) (T:Set FiniteGrp.{0})
    (D:a8 m) (h2:2<D.1.val) (h3:D.1.val=3)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))
    (K:Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p))
    (hK:∀ w∈K,(∀ t:Fin (aF D (aP h2)),D.2.1.val≤t.val→w t=0)→w=0):
    (e7 hp T D h2 B K).ncard*
        p^(D.2.1.val*finrank (ZMod p) K*aF D (aY h2))≤
      (∑ β ∈(ZR (min (∑ v,bT D ⟨aY h2,v⟩)
          (∑ v,bT D ⟨bZ h2,v⟩)+1)).filter
          (λβ=> (∑ v,bT D ⟨bZ h2,v⟩)≤D.2.1.val*β),
        p^(D.2.1.val*(β *(aF D (aY h2)+(∑ v,bT D ⟨bZ h2,v⟩)+1 - β)))*p^(((aF D (aP h2)).choose 2 - aF D (aY h2))*(∑ v,bT D ⟨aY h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β))*
        p ^(((aF D (aP h2)).choose 2 - aF D (aY h2))*
          ∑ v,bT D ⟨bZ h2,v⟩):=by
  classical
  rcases (e7 hp T D h2 B K).eq_empty_or_nonempty with hE | ⟨C0,Mm⟩
  · rw[hE,XH,Pk];exact Z4 _
  obtain ⟨G0, -,u0,d0,X0,r0,m_,acE,lD,aaW,e0⟩:=Mm.1
  obtain ⟨c1,c2,c3, -, -, -,c7,c8⟩:=m_.k7 hp acE lD aaW e0
  have hn0:d0.n=aD r0 D.1.val:=by rw[← c1]; exact m_.iw.symm
  have IU:r0 0=aW D 0:= c3 0 (by rw[c1]; omega)
  have acG:r0 1=aW D 1:= c3 1 (by rw[c1]; omega)
  have abZ:=(m_.LG hn0 (by omega) m_.xh).1
  have kD:D.2.1.val≤aF D (aP h2):=by show D.2.1.val≤aW D 0;rw[← c2, ← IU];exact abZ
  have wL:∀ C∈jq hp T D B,DQ p hp.pos D h2 B (cP d0 r0) C:=by rintro C ⟨G, -,u,d,X,r,hS,b8,bU,hsum,e⟩;obtain ⟨g1,g2,g3, -, -, -,g7, -⟩:=hS.k7 hp b8 bU hsum e;refine hS.aah hp b8 bU hsum e h2 h3 _ (Bq hS m_ bU (g2.trans c2.symm) ?_ ?_);(· rw[g3 1 (by rw[g1]; omega),acG]);· intro k hk;rw[g7 k hk,c7 k (by rw[c2, ← g2]; exact hk)]
  have j8:∀ j:Fin (aF D (aY h2)),j.val< r0 1:=λj=>by have:j.val<aW D 1:=j.isLt;omega
  have Gb:∀ q∈gT D h2 (dW D) (cP d0 r0),q.1<q.2∧(q.2:ℕ)<D.2.1.val:=by intro q hq;obtain ⟨j,uW,AS⟩:=(ZI.mp hq).2;rw[← c8 _ (j8 j)]at uW;refine ⟨?_,?_⟩;(· show q.1.val<q.2.val;rw[uW,AS];exact m_.r9 lD (j8 j));· rw[AS, ← c2];exact (m_.jL lD j.val (j8 j)).2
  have vh:∀ j:Fin (aF D (aY h2)),dW D j.val<aF D (aP h2):=by intro j;show dW D j.val<aW D 0;rw[← c8 _ (j8 j), ← IU];have:=m_.EW lD j.val (j8 j);omega
  have vP:∀ j:Fin (aF D (aY h2)),cP d0 r0 j.val<aF D (aP h2):=by intro j;show cP d0 r0 j.val<aW D 0;rw[← IU];have:=m_.jL lD j.val (j8 j);omega
  obtain ⟨F,hF⟩:∃ F:Fin (aF D (aY h2))→Fin (aF D (aP h2))×Fin (aF D (aP h2)),∀ j,(F j).1.val=dW D j.val∧(F j).2.val= cP d0 r0 j.val:=⟨λj=> (⟨_,vh j⟩,⟨_,vP j⟩),λj=> ⟨rfl,rfl⟩⟩
  have abf:Zv F:=by intro j j' F8;have e1:dW D j.val=dW D j'.val:=(by rw[← (hF j).1, ← (hF j').1,F8]);have e2:cP d0 r0 j.val= cP d0 r0 j'.val:=(by rw[← (hF j).2, ← (hF j').2,F8]);rw[← c8 _ (j8 j), ← c8 _ (j8 j')]at e1;exact YU (m_.zS lD (j8 j) (j8 j') e1 e2)
  have qZ:gT D h2 (dW D) (cP d0 r0)=Za.image F:=by ext q;simp only[gT,ZI,Zd,true_and,X6];constructor;(· rintro ⟨j,h1,jW⟩;exact ⟨j,Vv (YU ((hF j).1.trans h1.symm)) (YU ((hF j).2.trans jW.symm))⟩);· rintro ⟨j,rfl⟩;exact ⟨j,(hF j).1,(hF j).2⟩
  have z9:(gT D h2 (dW D) (cP d0 r0)).card=aF D (aY h2):=by rw[qZ,XK _ abf,Y9,Z3]
  set Λ:=zg p D h2 (iW D B (aP h2)) (iW D B (aY h2)) (iW D B (bZ h2)) (gT D h2 (dW D) (cP d0 r0)) (DZ D h2 (dW D) (cP d0 r0)) with hΛdef
  set ΛK:Set (kH D h2):={x | x∈Λ∧Cj p D.2.1.val K (gX p x.1)} with hΛKdef
  set M:=∑ β∈(ZR (min (∑ v,bT D ⟨aY h2,v⟩) (∑ v,bT D ⟨bZ h2,v⟩)+1)).filter (λβ=> (∑ v,bT D ⟨bZ h2,v⟩)≤D.2.1.val*β),p^(D.2.1.val*(β *(aF D (aY h2)+(∑ v,bT D ⟨bZ h2,v⟩)+1 - β)))*p^(((aF D (aP h2)).choose 2 - (jh (aF D (aP h2)) D.2.1.val).card)*(∑ v,bT D ⟨aY h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β) with hM
  have oa:∀ y,(ΛK∩(λx:kH D h2=>λq:↥(jh (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2) ⁻¹' {y}).ncard≤M:=by intro y;refine wR (p:=p) (c:=D.1.val) (r :=aF D) (a:=bT D) hp h2 (iW D B (aP h2)) (iW D B (aY h2)) (iW D B (bZ h2)) (s:=D.2.1.val) kD (jh (aF D (aP h2)) D.2.1.val) (λq hq=>l_.mp hq) (λq v=>if h:q∈jh (aF D (aP h2)) D.2.1.val then y ⟨q,h⟩ v else 0) _ (λx hx =>?_);have hy:(λq:↥(jh (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2)=y:=hx.2;obtain ⟨G,iG,iF,g,S,Gh,ae5,afv,hl,dC, -,DY⟩:=hx.1.1.1;refine ⟨G,iG,iF,g,S,Gh,ae5,afv,hl,dC,λq hq=>?_,DY⟩;funext v;show S.jd h2 q.1 q.2 v=(if h:q∈jh (aF D (aP h2)) D.2.1.val then y ⟨q,h⟩ v else 0);rw[dif_pos hq, ← hy];show S.jd h2 q.1 q.2 v=x.1 q.1 q.2 v;rw[DY]
  have aaJ:=jZ ΛK (λx:kH D h2=>λq:↥(jh (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2) M oa
  have acX:=MS (p:=p) kD (λv=>bT D ⟨aY h2,v⟩) (λv=>zz D _) K hK (gT D h2 (dW D) (cP d0 r0)) Gb (DZ D h2 (dW D) (cP d0 r0)) (Vd '' ΛK) (by rintro _ ⟨x,hx,rfl⟩;obtain ⟨⟨⟨G,iG,iF,g,S, -, -, -, -, -,hDw,DY⟩,hbd, -⟩,hkc⟩:=hx;refine ⟨hkc,hbd,λq hq=>?_⟩;rw[← hDw q hq,DY])
  have hψ:(λx:kH D h2=>
      λq:↥(jh (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2) '' ΛK=
      (fun x:Fin (aF D (aP h2))→Fin (aF D (aP h2))→Fin (aF D (aY h2))→ℕ=>
        λq:↥(jh (aF D (aP h2)) D.2.1.val)=>x q.1.1 q.1.2) '' (Vd '' ΛK):=by
    rw[Set.image_image]
  rw[← hψ,z9]at acX
  have adS:=Q3 (aF D (aP h2)) D.2.1.val
  have aa0:gT D h2 (dW D) (cP d0 r0)⊆jh (aF D (aP h2)) D.2.1.val:=λq hq=>l_.mpr ⟨(Gb q hq).1,by have:=XQ.mp (Gb q hq).1;have:=(Gb q hq).2;omega⟩
  have ad_:aF D (aY h2)≤(jh (aF D (aP h2)) D.2.1.val).card:=by rw[← z9];exact Ws aa0
  have hΛK :ΛK.ncard*p^(D.2.1.val*finrank (ZMod p) K*aF D (aY h2))≤
      ∑ β ∈(ZR (min (∑ v,bT D ⟨aY h2,v⟩)
          (∑ v,bT D ⟨bZ h2,v⟩)+1)).filter
          (λβ=> (∑ v,bT D ⟨bZ h2,v⟩)≤D.2.1.val*β),
        p ^(D.2.1.val*(β *(aF D (aY h2)+(∑ v,bT D ⟨bZ h2,v⟩)+1 - β)))*
          p ^ (((aF D (aP h2)).choose 2 - aF D (aY h2))*
              (∑ v,bT D ⟨aY h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β):=by
    calc ΛK.ncard*p^(D.2.1.val*finrank (ZMod p) K*aF D (aY h2))
        ≤(((λx:kH D h2=>λq:↥(jh (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2) '' ΛK).ncard*M)*p^(D.2.1.val*finrank (ZMod p) K*aF D (aY h2)):=Zi _ aaJ
      _=(((λx:kH D h2=>λq:↥(jh (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2) '' ΛK).ncard*p^(D.2.1.val*finrank (ZMod p) K*aF D (aY h2)))*M:=by ring
      _≤p^((∑ v,bT D ⟨aY h2,v⟩)*((jh (aF D (aP h2)) D.2.1.val).card - aF D (aY h2)))*M:=Zi _ acX
      _=_:=by rw[hM,Ob];refine Z5 rfl (λβ hβ=>?_);obtain ⟨hβ1, -⟩:=ZI.mp hβ;have hβs2:β≤∑ v,bT D ⟨aY h2,v⟩:=(by have:=Zz.mp hβ1;have:=min_le_left (∑ v,bT D ⟨aY h2,v⟩) (∑ v,bT D ⟨bZ h2,v⟩);omega);rw[mul_left_comm, ← XX];congr 2;have hC:(aF D (aP h2)).choose 2=(jh (aF D (aP h2)) D.2.1.val).card+(aF D (aP h2) - D.2.1.val).choose 2:=adS.symm;rw[hC];exact aaC _ _ _ _ _ ad_ hβs2
  have J6:=s6 (Γ:=ED p D h2) (nI (p:=p) (λv:Fin (aF D (bZ h2))=>bT D ⟨bZ h2,v⟩)) (gT D h2 (dW D) (cP d0 r0)) (λq hq=> (Gb q hq).1) (λ_ _=> ⟨0,Y8 hp.pos _⟩)
  rw[z9]at J6
  have hΛfin:ΛK.Finite:=by
   refine (Ow (λy:(Fin (aF D (aP h2))→Fin (aF D (aP h2))→
       (v:Fin (aF D (aY h2)))→Fin (p^bT D ⟨aY h2,v⟩))×
       (Fin (aF D (aY h2))→Fin (aF D (aP h2))→
         (v:Fin (aF D (bZ h2)))→Fin (p^bT D ⟨bZ h2,v⟩))=>
       ((λj k v=> (y.1 j k v).val,λj k v=> (y.2 j k v).val):kH D h2))).subset ?_
   rintro x ⟨⟨-,Mh,hx2⟩, -⟩;exact ⟨(λj k v=> ⟨x.1 j k v,Mh j k v⟩,λj k v=> ⟨x.2 j k v,hx2 j k v⟩),rfl⟩
  have eW:WT (λC=> (jT D h2 C,rJ hp.pos D h2 C)) (e7 hp T D h2 B K):=by intro C hC C' Q9 he;exact JI hp.pos h2 (wL C hC.1) (wL C' Q9.1) (congrArg Vd he) (congrArg P5 he)
  have o5:∀ C∈e7 hp T D h2 B K,
      (λC=> (jT D h2 C,rJ hp.pos D h2 C)) C∈
      (nO D h2 (cP d0 r0) '' ΛK)×ˢ
        l5 p hp.pos D h2 (gT D h2 (dW D) (cP d0 r0)):=by
    intro C hC
    obtain ⟨x,hx,DY⟩:=(wL C hC.1).ads
    have hkc:Cj p D.2.1.val K (gX p x.1):=by have h:=hC.2;rw[DY,MZ]at h;exact h
    show (jT D h2 C,rJ hp.pos D h2 C)∈_
    exact RO ⟨x,⟨hx,hkc⟩,DY.symm⟩ (wL C hC.1).K5
  have hCB:(e7 hp T D h2 B K).ncard≤ΛK.ncard*
      (l5 p hp.pos D h2 (gT D h2 (dW D) (cP d0 r0))).ncard:=
    calc (e7 hp T D h2 B K).ncard
        ≤((nO D h2 (cP d0 r0) '' ΛK)×ˢ l5 p hp.pos D h2 (gT D h2 (dW D) (cP d0 r0))).ncard:=YL _ o5 eW ((hΛfin.image (nO D h2 (cP d0 r0))).prod (Zb _))
      _=(nO D h2 (cP d0 r0) '' ΛK).ncard*(l5 p hp.pos D h2 (gT D h2 (dW D) (cP d0 r0))).ncard:=Rq
      _≤ΛK.ncard*(l5 p hp.pos D h2 (gT D h2 (dW D) (cP d0 r0))).ncard:=Zi _ (SI hΛfin)
  calc (e7 hp T D h2 B K).ncard*
        p^(D.2.1.val*finrank (ZMod p) K*aF D (aY h2))
      ≤(ΛK.ncard*(l5 p hp.pos D h2 (gT D h2 (dW D) (cP d0 r0))).ncard)*p^(D.2.1.val*finrank (ZMod p) K*aF D (aY h2)):=Zi _ hCB
    _=(ΛK.ncard*p^(D.2.1.val*finrank (ZMod p) K*aF D (aY h2)))*
          (l5 p hp.pos D h2 (gT D h2 (dW D) (cP d0 r0))).ncard:=by ring
    _≤_:=Zw hΛK J6
end M3tSaving
section M3tBasis
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G}
lemma aZ.aaR [hp:Fact p.Prime] [Finite G] (S:aZ p a g)
    (h1:1<c) (gW:p^r ⟨1,h1⟩*ZB (pN p G)=ZB (lcs G 1)):
    ∃ bW : Basis (Fin (r ⟨1,h1⟩)) (ZMod p) (Additive (WQ p G)),
      (∀ v,bW v=ZC (jB p G ⟨g ⟨⟨1,h1⟩,v⟩,S.mem ⟨⟨1,h1⟩,v⟩⟩))∧
      ∀ (x :G) (hx:x∈lcs G 1) (v:Fin (r ⟨1,h1⟩)),
        bW.repr (ZC (jB p G ⟨x,hx⟩)) v=
          ((S.nf.coord x ⟨⟨1,h1⟩,v⟩:ℕ):ZMod p):=by
 have:Finite (WQ p G):=Zl _ lX
 have:Finite (Additive (WQ p G)):=inferInstance
 have:Yy (ZMod p) (Additive (WQ p G)):=inferInstance
 let w:Fin (r ⟨1,h1⟩)→ Additive (WQ p G):=λv=>ZC (jB p G ⟨g ⟨⟨1,h1⟩,v⟩,S.mem ⟨⟨1,h1⟩,v⟩⟩)
 have key:∀ (x:G) (hx:x∈lcs G 1),ZC (jB p G ⟨x,hx⟩)=∑ v,((S.nf.coord x ⟨⟨1,h1⟩,v⟩:ℕ):ZMod p)•w v:=by
  intro x hx;have hb:=S.p7 ⟨1,h1⟩ (jB p G) (λy hy=>qv (ew p hy)) (λv=> (S.nf.coord x ⟨⟨1,h1⟩,v⟩).val) (mo g S.mem (λh=> (S.nf.coord x h).val) ⟨1,h1⟩) hx (S.oN ⟨1,h1⟩ hx)
  calc Additive.ofMul (jB p G ⟨x,hx⟩)=ZC (∏ v:Fin (r ⟨1,h1⟩),
        jB p G ⟨g ⟨⟨1,h1⟩,v⟩,S.mem ⟨⟨1,h1⟩,v⟩⟩^(S.nf.coord x ⟨⟨1,h1⟩,v⟩).val):=
        congrArg ZC hb
    _=∑ v,((S.nf.coord x ⟨⟨1,h1⟩,v⟩:ℕ):ZMod p)•w v:=by rw[ofMul_prod];exact Z5 rfl λv _=> (ofMul_pow _ _).trans (Ue (ZMod p) _ _).symm
 have qU:⊤≤ZT (ZMod p) (ZF w):=by intro y _;obtain ⟨⟨x,hxm⟩,hx⟩:=lX (p:=p) (G:=G) (ZK y);have e:y=ZC (jB p G ⟨x,hxm⟩):=(by rw[hx];rfl);rw[e,key x hxm];exact sum_mem λv _=>Ve _ _ (Z6 ⟨v,rfl⟩)
 have c_:Zy (Fin (r ⟨1,h1⟩))=WV (ZMod p) (Additive (WQ p G)):=by rw[Z3];have h:=y4 (p:=p) (G:=G);rw[← gW,mul_comm (p^r ⟨1,h1⟩)]at h;have mC:0<ZB (pN p G):=XM;exact Zj hp.out.two_le (Xp mC h)
 have hbw:∀ v,basisOfTopLeSpanOfCardEqFinrank w qU c_ v=w v:=λv=>by rw[Ru]
 refine ⟨basisOfTopLeSpanOfCardEqFinrank w qU c_,hbw,λx hx v=>?_⟩
 have hs:(∑ v,((S.nf.coord x ⟨⟨1,h1⟩,v⟩:ℕ):ZMod p)•w v)=
     ∑ v,((S.nf.coord x ⟨⟨1,h1⟩,v⟩:ℕ):ZMod p)•basisOfTopLeSpanOfCardEqFinrank w qU c_ v:=
   Z5 rfl λv _=>by rw[hbw v]
 rw[key x hx,hs,Basis.repr_sum_self]
end M3tBasis
section M3tReindex
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
lemma aE.Q8 [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ}
    (hn:d.n=aD r c) (h2:2<c) (r':Fin c→ℕ) (hr :∀ i:Fin c,r i.val=r' i)
    (a':aR c r'→ℕ) (ha:∀ k:aR c r',a' k=lV d (aD r k.1.val+k.2.val)):
    ∃ (g':aR c r'→G) (S:aZ p a' g'),
      (∀ (i:Fin c) (j v:Fin (r' i)),(S.dG ⟨i,j⟩ ⟨i,v⟩).val=uq d (aD r i.val+j.val) (aD r i.val+v.val))∧
      (∀ (j k:Fin (r' (aP h2))) (v:Fin (r' (aY h2))),j<k→ S.jd h2 j k v=jr d (aD r 0+j.val) (aD r 0+k.val) (aD r 1+v.val))∧
      (∀ k:aR c r',g' k=dL d X (aD r k.1.val+k.2.val)):=by
 have hr':nF r c=r':= funext hr
 subst hr'
 have v6:a'=λk=>d.a (hS.aV hn k):= funext λk=> (ha k).trans (hS.tO hn k)
 subst v6
 refine ⟨λk=>X (hS.aV hn k),hS.toaZ hp hn,λi j v=>?_,λj k v vY=>?_,λk=>?_⟩
 · exact (hS.vT hp hn ⟨i,j⟩ ⟨i,v⟩).symm
 · exact (hS.xW hp hn h2 j k vY v).symm
 · show X (hS.aV hn k)=_;rw[← hS.p8 hn k,Me]
end M3tReindex
section M3tTuple
variable {G:Type} [Group G] [Finite G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G} {r :ℕ→ℕ}
lemma aE.DE [Fact p.Prime] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (b8:d.n≤ m) (bU:2≤d.s) (hsum:∑ t,d.a t=m) {D:a8 m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e:hS.lJ hp m b8 bU hsum=⟨D,(B,C)⟩) (h2:2<D.1.val) (hG:IsPGroup p G):
    ∃ (bV:Basis (Fin (aF D (aP h2))) (ZMod p) (Additive (VQ p G)))
      (bW:Basis (Fin (aF D (aY h2))) (ZMod p) (Additive (WQ p G)))
      (hw:∀ v:Fin (aF D (aY h2)),dL d X (aW D 0+v.val)∈lcs G 1),
      (∀ j:Fin (aF D (aP h2)),bV j=ZC (cE p G (dL d X j.val)))∧
      (∀ v,bW v=ZC (jB p G ⟨dL d X (aW D 0+v.val),hw v⟩))∧
      gX p (jT D h2 C).1=Alt2.g4 (b9 (p:=p) (G:=G)) bV bW:=by
 obtain ⟨cf1, -,cf3,cf4,cf5,cf6, -, -⟩:=hS.k7 hp b8 bU hsum e
 have hn:d.n=aD r D.1.val:=by rw[← cf1]; exact hS.iw.symm
 have y8:∀ w≤D.1.val,aD r w=aD (aW D) w:=lM (λw hw=>cf3 w (by rw[cf1]; exact hw))
 have f1:=y8 1 (by omega)
 have e0:aD r 0=0:=rfl
 have e0':aD (aW D) 0=0:=rfl
 have f1r :aD r 1=aW D 0:=by rw[dO,e0,XN];exact cf3 0 (by rw[cf1]; omega)
 obtain ⟨g',S, -,Kb,hg'⟩:=hS.Q8 hp hn h2 (aF D) (λi=>cf3 i.val (by rw[cf1]; exact i.isLt)) (bT D) (λk=>by show rS D (aD (aW D) k.1.val+k.2.val)=_;rw[cf4,y8 _ k.1.isLt.le])
 have hg0:∀ j:Fin (aF D (aP h2)),g' ⟨aP h2,j⟩=dL d X j.val:=by intro j;rw[hg' ⟨aP h2,j⟩];show dL d X (aD r 0+j.val)=_;rw[e0,XN]
 have hg1:∀ v:Fin (aF D (aY h2)),g' ⟨aY h2,v⟩=dL d X (aW D 0+v.val):=by intro v;rw[hg' ⟨aY h2,v⟩];show dL d X (aD r 1+v.val)=_;rw[f1r]
 have kF:p^aF D ⟨0,by omega⟩*ZB (cD p G)=ZB G:=by have h:=hS.lN 0;rw[cf3 0 (by rw[cf1]; omega),lcs_zero,Yv]at h;exact h
 have gW:p^aF D ⟨1,by omega⟩*ZB (pN p G)=ZB (lcs G 1):=by have h:=hS.lN 1;rw[cf3 1 (by rw[cf1]; omega)]at h;exact h
 obtain ⟨bW,aeD,hbW⟩:=S.aaR (by omega) gW
 obtain ⟨bV,hbV⟩:=S.aau (by omega) kF
 have ad4:∀ j k:Fin (aF D (aP h2)),j<k→∀ v:Fin (aF D (aY h2)),(jT D h2 C).1 j k v=S.jd h2 j k v:=by intro j k vY v;rw[Kb j k v vY];show k4 D C (aD (aW D) 0+j.val) (aD (aW D) 0+k.val) (aD (aW D) 1+v.val)=_;rw[cf5,e0', ← f1,e0]
 have hM:=Alt2.s5 hG bV bW
 have heq:gX p (jT D h2 C).1=Alt2.g4 (b9 (p:=p) (G:=G)) bV bW:=by refine Fk _ _ hM.1 (λj k vY v=>?_);show bW.repr (b9 (bV j) (bV k)) v=(((jT D h2 C).1 j k v:ℕ):ZMod p);rw[hbV j,hbV k,t7];refine (hbW _ (cw (g' ⟨aP h2,j⟩) (g' ⟨aP h2,k⟩)).2 v).trans ?_;rw[ad4 j k vY v];rfl
 have hw:∀ v:Fin (aF D (aY h2)),dL d X (aW D 0+v.val)∈lcs G 1:=by intro v;rw[← hg1 v];exact S.mem ⟨aY h2,v⟩
 refine ⟨bV,bW,hw,λj=>?_,λv=>?_,heq⟩
 · rw[hbV j];show ZC (cE p G (g' ⟨aP h2,j⟩))=_;rw[hg0 j]
 · rw[aeD v];exact congrArg (λy:lcs G 1=>ZC (jB p G y)) (Zm (hg1 v))
lemma aE.adL [Fact p.Prime] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (b8:d.n≤ m) (bU:2≤d.s) (hsum:∑ t,d.a t=m) {D:a8 m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e:hS.lJ hp m b8 bU hsum=⟨D,(B,C)⟩) (h2:2<D.1.val) (hG:IsPGroup p G)
    (kD:d.s=bD G):
    ∃ K:Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p),
      finrank (ZMod p) K= finrank (ZMod p) (Mult3.dQ (b9 (p:=p) (G:=G)) (Mult3.bY (p:=p) (λj:Fin d.s=>u j.val)))∧
      (∀ w∈K,(∀ t:Fin (aF D (aP h2)),D.2.1.val≤t.val→w t=0)→w=0)∧
      Cj p D.2.1.val K (gX p (jT D h2 C).1):=by
  have:Finite (VQ p G):=Zl _ cV
  have:Finite (Additive (VQ p G)):=inferInstance
  have:Yy (ZMod p) (Additive (VQ p G)):=inferInstance
  obtain ⟨bV,bW, -,hbV, -,heq⟩:=hS.DE hp b8 bU hsum e h2 hG
  obtain ⟨-,cf2, -⟩:=hS.k7 hp b8 bU hsum e
  set U:=Mult3.bY (p:=p) (λj:Fin d.s=>u j.val) with afQ
  set KC:=Mult3.dQ (b9 (p:=p) (G:=G)) U with afM
  have hUb:∀ j:Fin (aF D (aP h2)),j.val<D.2.1.val→ bV j∈U:=by intro j hj;have hjs:j.val<d.s:=(by rw[cf2]; exact hj);have hjn:j.val<d.n:=lt_of_lt_of_le hjs hS.valid.zO;rw[hbV j,tQ d X hjn,hS.core ⟨j.val,hjn⟩ hjs];exact Z6 ⟨⟨j.val,hjs⟩,rfl⟩
  have w8:ZF (λj:Fin d.s=>u j.val)=u '' ZJ d.s:=by ext z;constructor;(· rintro ⟨j,rfl⟩;exact ⟨j.val,j.isLt,rfl⟩);· rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩
  have dC:lcs G 1≤⁅ZA (ZF (λj:Fin d.s=>u j.val)),ZA (ZF (λj:Fin d.s=>u j.val))⁆⊔lcs G 2:=by rw[w8];exact hS.xh
  have tA:=(Mult3.jp (p:=p) hG (λj:Fin d.s=>u j.val) dC kD).1
  refine ⟨KC.map (bV.equivFun:Additive (VQ p G)≃ₗ[ZMod p] _).toLinearMap,VZ _ _,λw hw aa4=>?_,λw hw j hj v=>?_⟩
  · obtain ⟨x,hx,rfl⟩:=Xi.mp hw
    have hxU:x∈U:=by
     have pO:x =∑ t,bV.equivFun x t•bV t:=(bV.sum_equivFun x).symm
     rw[pO];refine Submodule.sum_mem _ (λt _=>?_);by_cases ht:D.2.1.val≤t.val;(· have h0:bV.equivFun x t=0:=aa4 t ht;rw[h0,zero_smul];exact X9 _);· exact Ve _ _ (hUb t (by omega))
    have kT:x∈KC⊓U:=WM.mpr ⟨hx,hxU⟩;rw[tA,WL]at kT;rw[kT,map_zero]
  · obtain ⟨x,hx,rfl⟩:=Xi.mp hw
    have key:∀ y:Additive (VQ p G),bW.repr (b9 (p:=p) (G:=G) (bV j) y) v=∑ t,Alt2.g4 (b9 (p:=p) (G:=G)) bV bW v j t *bV.equivFun y t:=by
     intro y;conv_lhs=>rw[← bV.sum_equivFun y]
     rw[map_sum,map_sum];simp only[map_smul,Finsupp.coe_finsetSum,ON,Finsupp.smul_apply,smul_eq_mul,Alt2.g4];exact Z5 rfl λt _=>mul_comm _ _
    rw[heq]
    show ∑ t,Alt2.g4 (b9 (p:=p) (G:=G)) bV bW v j t *bV.equivFun x t=0
    rw[← key x];have h0:b9 (p:=p) (G:=G) x (bV j)=0:=(Mult3.oF.mp hx) _ (hUb j hj);rw[Mult3.zX _ Mult3.B6 (bV j) x,h0,neg_zero,map_zero,Finsupp.coe_zero,Pi.zero_apply]
end M3tTuple
section M3tStrat
variable {p:ℕ}
def IG {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (D:a8 m) (h2:2<D.1.val)
    (k:ℕ):
    Set ((Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))×(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))):=
  {y | y.1∈oK hp T D ∧∃ K:Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p),
    finrank (ZMod p) K=k∧
    (∀ w∈K,(∀ t:Fin (aF D (aP h2)),D.2.1.val≤t.val→w t=0)→w=0)∧
    y.2∈e7 hp T D h2 y.1 K}
lemma mK {ι α:Type*} [DecidableEq ι] (I:Finset ι) (S:ι→ Set α):(⋃ i∈I,S i).ncard≤∑ i∈I,(S i).ncard:=by refine Xz I ?_ ?_;(· simp);· intro a J ha ih;rw[RK,Ty ha];exact (SG _ _).trans (Tk ih _)
lemma m3t_strat_ncard_le {m:ℕ} [Fact p.Prime] (hp:p.Prime) (T:Set FiniteGrp.{0})
    (D:a8 m) (h2:2<D.1.val) (h3:D.1.val=3) (k:ℕ):
    (IG hp T D h2 k).ncard*p^(D.2.1.val*k*aF D (aY h2))≤
      p^kN (bT D)*(2^aF D (aP h2)*p^(k*(aF D (aP h2) - k)))*
      ((∑ β∈(ZR (min (∑ v,bT D ⟨aY h2,v⟩)
          (∑ v,bT D ⟨bZ h2,v⟩)+1)).filter
          (λβ=> (∑ v,bT D ⟨bZ h2,v⟩)≤D.2.1.val*β),
        p^(D.2.1.val*(β *(aF D (aY h2)+(∑ v,bT D ⟨bZ h2,v⟩)+1 - β)))*p^(((aF D (aP h2)).choose 2 - aF D (aY h2))*(∑ v,bT D ⟨aY h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β))*
        p ^(((aF D (aP h2)).choose 2 - aF D (aY h2))*
          ∑ v,bT D ⟨bZ h2,v⟩)):=by
  classical
  have:NeZero p:=⟨hp.ne_zero⟩
  have:Finite (Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p)):=BG
  set R:=(∑ β∈(ZR (min (∑ v,bT D ⟨aY h2,v⟩) (∑ v,bT D ⟨bZ h2,v⟩)+1)).filter (λβ=> (∑ v,bT D ⟨bZ h2,v⟩)≤D.2.1.val*β),p^(D.2.1.val*(β *(aF D (aY h2)+(∑ v,bT D ⟨bZ h2,v⟩)+1 - β)))*p^(((aF D (aP h2)).choose 2 - aF D (aY h2))*(∑ v,bT D ⟨aY h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β))*p^(((aF D (aP h2)).choose 2 - aF D (aY h2))*∑ v,bT D ⟨bZ h2,v⟩) with hR
  set Gr :Set (Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p)):=
    {K | finrank (ZMod p) K=k∧
      ∀ w∈K,(∀ t:Fin (aF D (aP h2)),D.2.1.val≤t.val→w t=0)→w=0} with hGr
  set IB:=(Zb (oK hp T D)).toFinset with hIB
  set IK:=(Zb Gr).toFinset with hIK
  have gG:IG hp T D h2 k⊆ ⋃ B∈IB, ⋃ K∈IK,(({B}:Set _)×ˢ e7 hp T D h2 B K):=by rintro ⟨B,C⟩ ⟨hB,K,hKk,hK,hC⟩;refine Vg.mpr ⟨B,(Zb _).mem_toFinset.mpr hB,?_⟩;exact Vg.mpr ⟨K,(Zb _).mem_toFinset.mpr ⟨hKk,hK⟩,RO rfl hC⟩
  have hKb:∀ B,∀ K∈IK,(e7 hp T D h2 B K).ncard*p^(D.2.1.val*k*aF D (aY h2))≤R:=λB K hK=>by obtain ⟨hKk,hK'⟩:=(Zb _).mem_toFinset.mp hK;have h:=w9 hp T D h2 h3 B K hK';rwa[hKk]at h
  have aex:IK.card≤2^aF D (aP h2)*p^(k*(aF D (aP h2) - k)):=by
   have h:=Alt2.CJ (F:=ZMod p) (n:=aF D (aP h2)) k;rw[Xc]at h
   calc IK.card=Gr.ncard:=(YG Gr (Zb Gr)).symm
     _≤_:=YY (λK hK=>hK.1) (Zb _)
     _≤_:=h
  have ae1:IB.card≤p^kN (bT D):=by
   calc IB.card=(oK hp T D).ncard:=
         (YG _ (Zb (oK hp T D))).symm
     _≤_:=(t5 hp T D).trans (A7 (p:=p) D.1.val (aF D) (bT D) (zz D))
  calc (IG hp T D h2 k).ncard*p^(D.2.1.val*k*aF D (aY h2))
      ≤(∑ B∈IB,∑ K∈IK,(e7 hp T D h2 B K).ncard)*p^(D.2.1.val*k*aF D (aY h2)):=by refine Zi _ ((YY gG (Zb _)).trans ?_);refine (mK IB _).trans (Z7 λB _=>?_);refine (mK IK _).trans (Z7 λK _=>?_);exact VG (by rw[Rq,OP,Nat.one_mul])
    _=∑ B∈IB,∑ K∈IK,(e7 hp T D h2 B K).ncard*p^(D.2.1.val*k*aF D (aY h2)):=by rw[U5];exact Z5 rfl λB _=>U5 _ _ _
    _≤∑ _B∈IB,∑ _K∈IK,R:=Z7 λB _=>Z7 λK hK=>hKb B K hK
    _=IB.card*(IK.card*R):=by rw[Yt,Yt,smul_eq_mul,smul_eq_mul]
    _≤p^kN (bT D)*((2^aF D (aP h2)*p^(k*(aF D (aP h2) - k)))*R):=Zw ae1 (Zi _ aex)
    _=_:=by ring
lemma aE.Lx {m:ℕ} [Fact p.Prime] (hp:p.Prime) (T:Set FiniteGrp.{0})
    {G:FiniteGrp.{0}} (hGT:G∈T) (hG:IsPGroup p G) {u:ℕ→G} {d:aO}
    {X:Fin d.n→G} {r :ℕ→ℕ} (hS:aE p u d X r)
    (b8:d.n≤ m) (bU:2≤d.s) (hsum:∑ t,d.a t=m) {D:a8 m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e:hS.lJ hp m b8 bU hsum=⟨D,(B,C)⟩) (h2:2<D.1.val)
    (kD:bD G=D.2.1.val):
    (B, C)∈IG hp T D h2 (finrank (ZMod p) (Mult3.dQ (b9 (p:=p) (G:=G))
        (Mult3.bY (p:=p) (λj:Fin d.s=>u j.val)))):=by
  obtain ⟨-,cf2, -⟩:=hS.k7 hp b8 bU hsum e
  have r4:dS hp m G (⟨D,(B,C)⟩:b7 p m):=⟨u,d,X,r,hS,b8,bU,hsum,e⟩
  obtain ⟨K,hKk,hK,hkc⟩:=hS.adL hp b8 bU hsum e h2 hG (cf2.trans kD.symm)
  exact ⟨⟨G,hGT,C,r4⟩,K,hKk,hK,⟨G,hGT,r4⟩,hkc⟩
end M3tStrat
section M3tMult
variable {p:ℕ}
lemma AN [Fact p.Prime] (hp:p.Prime) {G:Type} [Group G] [Finite G]
    (hG:IsPGroup p G) {u₁:ℕ→G} {d₁:aO} {X₁:Fin d₁.n→G} {r₁:ℕ→ℕ}
    {u₂:ℕ→G} {d₂:aO} {X₂:Fin d₂.n→G} {r₂:ℕ→ℕ}
    (jR:aE p u₁ d₁ X₁ r₁) (l9:aE p u₂ d₂ X₂ r₂) {m:ℕ}
    (ov:d₁.n≤ m) (o9:2≤d₁.s) (mO:∑ t,d₁.a t=m)
    (oC:d₂.n≤ m) (pL:2≤d₂.s) (mJ:∑ t,d₂.a t=m) {D:a8 m}
    {B₁ B₂:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e₁:jR.lJ hp m ov o9 mO=⟨D,(B₁,C)⟩)
    (e₂:l9.lJ hp m oC pL mJ=⟨D,(B₂,C)⟩) (h2:2<D.1.val)
    (hW:∀ v<aW D 1,dL d₁ X₁ (aW D 0+v)=dL d₂ X₂ (aW D 0+v))
    {j t:ℕ} (hj:j<aW D 0) (ht:t<aW D 0):
    b9 (p:=p) (G:=G) (ZC (cE p G (dL d₁ X₁ j)))
        (ZC (cE p G (dL d₁ X₁ t)))=
      b9 (p:=p) (G:=G) (ZC (cE p G (dL d₂ X₂ j)))
        (ZC (cE p G (dL d₂ X₂ t))):=by
 obtain ⟨bV₁,bW₁,hw₁,adl,afx,aey⟩:=jR.DE hp ov o9 mO e₁ h2 hG
 obtain ⟨bV₂,bW₂,hw₂,adP,afu,aeQ⟩:=l9.DE hp oC pL mJ e₂ h2 hG
 have hbW:∀ v,bW₁ v=bW₂ v:=by intro v;rw[afx v,afu v];exact congrArg (λy:lcs G 1=>ZC (jB p G y)) (Zm (hW v.val v.isLt))
 let jj:Fin (aF D (aP h2)):=⟨j,hj⟩
 let tt:Fin (aF D (aP h2)):=⟨t,ht⟩
 have h1:b9 (p:=p) (G:=G) (bV₁ jj) (bV₁ tt)=∑ v,gX p (jT D h2 C).1 v jj tt•bW₁ v:=by rw[aey];exact (bW₁.sum_repr _).symm
 have jW:b9 (p:=p) (G:=G) (bV₂ jj) (bV₂ tt)=∑ v,gX p (jT D h2 C).1 v jj tt•bW₂ v:=by rw[aeQ];exact (bW₂.sum_repr _).symm
 have e1:bV₁ jj=ZC (cE p G (dL d₁ X₁ j)):=adl jj
 have e2:bV₁ tt=ZC (cE p G (dL d₁ X₁ t)):=adl tt
 have e3:bV₂ jj=ZC (cE p G (dL d₂ X₂ j)):=adP jj
 have e4:bV₂ tt=ZC (cE p G (dL d₂ X₂ t)):=adP tt
 rw[e1,e2]at h1
 rw[e3,e4]at jW
 rw[h1,jW]
 exact Z5 rfl λv _=>by rw[hbW v]
end M3tMult
section M3tDiv
variable {p:ℕ}
end M3tDiv
section M3tFamily
variable {G:Type u} [Group G]
lemma KX (p s:ℕ) (u:ℕ→G) {L0 L0':lP G} (hs:0<s) (h:∀ a<s,L0.x a=L0'.x a) (w:ℕ):a7 p s u L0 (w+1)=a7 p s u L0' (w+1):=by
 induction w with
 | zero=>show a7 p s u L0 1=a7 p s u L0' 1;rw[wQ,wQ];have hc:dV s u 0 L0=dV s u 0 L0':=(by funext j;unfold dV;have e1:f6 s 0 j=j % s:=uL;rw[e1,h (j % s) (VT _ hs)];by_cases hc:j % s<fO s 0 j<;>simp[hc]);rw[hc,EK,EK]
 | succ w ih=>rw[qL p s u L0 (w+1),qL p s u L0' (w+1),ih]
lemma DM [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m)
    {s:ℕ} (hs:2≤ s) (u:ℕ→G) (gN:cW (pN p G) u s)
    (hW:d5 (pN p G) u s=lcs G 1) (L0:lP G) (kT:∀ a<s,L0.x a=u a)
    (kF:s≤L0.r) (wB:ZA (L0.x '' ZJ L0.r)=⊤)
    (aaQ:∀ i<L0.r,L0.x i∉ZA (L0.x '' ZJ i)⊔cD p G):
    ∃ (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ),d.s=s∧d.n≤ m∧∑ t,d.a t=m∧
      r 0=L0.r∧r 1=(a7 p s u L0 1).r∧aE p u d X r∧
      (∀ i<L0.r,dL d X i=L0.x i)∧
      (∀ v< (a7 p s u L0 1).r,dL d X (L0.r+v)=(a7 p s u L0 1).x v):=by
 have:Fact p.Prime:=⟨hp⟩
 have n6:IsPGroup p G:=Z9 hG
 have:XP G:=n6.isNilpotent
 have lD:0<s:=by omega
 have dC:=DN hp hG hW
 have hU:=Qb p s u L0 hp hG lD kT (by rw[wB,Oo]) dC kF
 obtain ⟨N,hN⟩:∃ N,lcs G N=⊥:=Yl.mp inferInstance
 have hL:lcs G (N+1+1)=⊥:=
   le_bot_iff.mp (hN▸bC (D:=G) (show N≤N+1+1 by omega))
 have BH:∀ w i,i< (a7 p s u L0 w).r→(a7 p s u L0 w).x i∉ZA ((a7 p s u L0 w).x '' ZJ i)⊔dH p G w:=by intro w i hi;rcases w with (_ | w);(· exact aaQ i hi);· exact Kh p s u L0 w hi
 have Heq:∀ w,ZA ((a7 p s u L0 w).x '' ZJ (a7 p s u L0 w).r)⊔dH p G w=lcs G w:=by intro w;rcases w with (_ | w);(· show ZA (L0.x '' ZJ L0.r)⊔cD p G=lcs G 0;rw[wB,Oo,lcs_zero]);· apply le_antisymm;(· refine sup_le ?_ (pW p w);rw[ZE];rintro _ ⟨i, -,rfl⟩;exact oP p s u L0 (w+1) i);· exact (hU w).trans (Sa (dK p (w+1)) _)
 have EO:∀ w,p^(a7 p s u L0 w).r*ZB (dH p G w)=ZB (lcs G w):=by
  intro w
  have cQ:∀ i,(a7 p s u L0 w).x i∈lcs G w:=λi=>oP p s u L0 w i
  have hN':∀ j,(ZA ((a7 p s u L0 w).x '' ZJ j)⊔dH p G w).Normal:=(λj=>j7 p w _ (by rintro _ ⟨i, -,rfl⟩; exact cQ i));have h1:=tW hp hG (dH p G w) (v:=(a7 p s u L0 w).x) (a7 p s u L0 w).r (λk hk=>BH w k hk);have h2:=lQ hp.pos (dH p G w) (a7 p s u L0 w).x hN' (λj=>rG p w _ (cQ j)) (a7 p s u L0 w).r;rw[Heq w]at h1 h2;exact le_antisymm h1 h2
 have jz:∀ w i,i< (a7 p s u L0 (w+1)).r→(a7 p s u L0 (w+1)).l6 i< (a7 p s u L0 w).r :=λw i hi=> (m6 p s u L0 lD kF w hi).1
 have jA:∀ w i,i< (a7 p s u L0 (w+1)).r→(a7 p s u L0 (w+1)).gJ i<s:=λw i hi=> (m6 p s u L0 lD kF w hi).2.1
 have H1:∀ i,i< (a7 p s u L0 1).r→(a7 p s u L0 1).l6 i< (a7 p s u L0 1).gJ i:=λi hi=> (m6 p s u L0 lD kF 0 hi).2.2.1 rfl
 have Hx:∀ w i,i< (a7 p s u L0 (w+1)).r→(a7 p s u L0 (w+1)).x i=
     ⁅(a7 p s u L0 w).x ((a7 p s u L0 (w+1)).l6 i),
       (a7 p s u L0 0).x ((a7 p s u L0 (w+1)).gJ i)⁆:=by
  intro w i hi
  obtain ⟨-,hc, -,he⟩:=m6 p s u L0 lD kF w hi
  have e0:(a7 p s u L0 0).x ((a7 p s u L0 (w+1)).gJ i)=u ((a7 p s u L0 (w+1)).gJ i):=kT _ hc
  rw[e0]
  exact he
 have Qc:∀ k≤ s,∀ a b,a<b→ b<k→⁅u a,u b⁆∈ZA ((a7 p s u L0 1).x '' {i | i< (a7 p s u L0 1).r∧(a7 p s u L0 1).gJ i<k})⊔pN p G:=λk hk a b hab hb=>nD p s u L0 lD kT hk hab hb
 have Cz:∀ i i',i≤ i'→i'< (a7 p s u L0 1).r→(a7 p s u L0 1).gJ i≤(a7 p s u L0 1).gJ i':=λi i' h gI=>vW p s u L0 h gI
 have GF:∀ i i',i< (a7 p s u L0 1).r→i'< (a7 p s u L0 1).r→(a7 p s u L0 1).l6 i=(a7 p s u L0 1).l6 i'→(a7 p s u L0 1).gJ i=(a7 p s u L0 1).gJ i'→i=i':=λi i' hi gI hp' hc=>DU p s u L0 hi gI hp' hc
 have Hw3:∀ i,i< (a7 p s u L0 2).r→(a7 p s u L0 2).gJ i≤(a7 p s u L0 1).gJ ((a7 p s u L0 2).l6 i):=λi hi=>aak p s u L0 hi
 obtain ⟨d,X,pG,n7,mC⟩:=KE (L:=N+1) (r :=λw=> (a7 p s u L0 w).r) (xs:=λw i=> (a7 p s u L0 w).x i) (pa:=λw i=> (a7 p s u L0 w).l6 i) (co:=λw i=> (a7 p s u L0 w).gJ i) hp hG u kF jz jA H1 Hx kT wB (λw _=>hU w) hL (by omega) BH (λw _=>EO w) Qc Cz GF gN Hw3
 have hsum:∑ t,d.a t=m:=by have h1:=n7.fq.card;rw[hG]at h1;exact (Zj hp.two_le h1).symm
 refine ⟨d,X,bR (N+1) (λw=> (a7 p s u L0 w).r),pG,?_,hsum,?_,?_,n7,?_,?_⟩
 · rw[← hsum];exact n7.GI
 · exact lH (Z4 _)
 · exact lH (by omega)
 · intro i hi;have h:=mC 0 i (Z4 _) hi
   have e:∀ q:ℕ→ℕ,aD q 0+i=i:=λq=>XN i
   rw[e]at h;exact h
 · intro v hv;have h:=mC 1 v (by omega) hv;rw[qB]at h;exact h
def j4 (s z:ℕ) (u y:ℕ→G):lP G where
  r :=s+z
  x:=λi=>if i<s then u i else y (i - s)
  l6:=id
  gJ:=id
lemma mL {s z:ℕ} {u y:ℕ→G} {i:ℕ} (h:i<s):(j4 s z u y).x i=u i:=if_pos h
lemma tL {s z:ℕ} {u y:ℕ→G} (l:ℕ):(j4 s z u y).x (s+l)=y l:=by show (if s+l<s then u (s+l) else y (s+l - s))=y l;rw[if_neg (by omega),Yk]
lemma QO [Finite G] {p:ℕ} [Fact p.Prime] (n6:IsPGroup p G) {s:ℕ} (u:ℕ→G)
    (i6:∀ k<s,u k∉ZA (u '' ZJ k)⊔cD p G)
    (Z:Submodule (ZMod p) (Additive (VQ p G)))
    (hZ:Z⊓Mult3.bY (p:=p) (λj:Fin s=>u j.val)=⊥)
    (BT:Z⊔Mult3.bY (p:=p) (λj:Fin s=>u j.val)=⊤)
    (z:ℕ) (hz:finrank (ZMod p) Z=z) (x:Fin z→Z) (hx:LinearIndependent (ZMod p) x)
    (y:ℕ→G)
    (hy:∀ l (hl:l<z),ZC (cE p G (y l))=((x ⟨l,hl⟩:Z):Additive (VQ p G))):
    Subgroup.closure ((j4 s z u y).x '' ZJ (j4 s z u y).r)=⊤∧
      ∀ i< (j4 s z u y).r,(j4 s z u y).x i∉
        ZA ((j4 s z u y).x '' ZJ i)⊔cD p G:=by
  have:Finite (VQ p G):=Zl _ cV
  have:Finite (Additive (VQ p G)):=inferInstance
  have:Yy (ZMod p) (Additive (VQ p G)):=inferInstance
  have aen:∀ g∈cD p G,ZC (cE p G g)=0:=by intro g hg;have h:g∈(cE p G).ker :=(by rw[EU]; exact hg);rw[Zn.mp h];rfl
  constructor
  · apply e8;rw[eD n6,Yo];intro g _;have acz:Mult3.bY (p:=p) (λj:Fin s=>u j.val)≤Mult3.Bn (p:=p) (ZA ((j4 s z u y).x '' ZJ (j4 s z u y).r)):=(by unfold Mult3.bY;rw[YQ];rintro _ ⟨j,rfl⟩;refine Mult3.q5.mpr ⟨u j.val,ZD ⟨j.val,?_,mL j.isLt⟩,rfl⟩;show j.val<s+z;have:=j.isLt;omega);have qU:ZT (ZMod p) (ZF x)=⊤:=hx.span_eq_top_of_card_eq_finrank' (by rw[Z3,hz])
    have afw:Z≤Mult3.Bn (p:=p) (ZA ((j4 s z u y).x '' ZJ (j4 s z u y).r)):=by
     intro v hv
     have h1:ZT (ZMod p) (ZF x)≤(Mult3.Bn (p:=p)
         (ZA ((j4 s z u y).x '' ZJ (j4 s z u y).r))).comap
           Z.subtype:=by
      rw[YQ]
      rintro _ ⟨l,rfl⟩
      refine Submodule.mem_comap.mpr (Mult3.q5.mpr ⟨y l.val,ZD ⟨s+l.val,?_,tL l.val⟩,hy l.val l.isLt⟩)
      show s+l.val<s+z
      have:=l.isLt
      omega
     have h2:(⟨v,hv⟩:Z)∈ZT (ZMod p) (ZF x):=(by rw[qU];exact XD);exact h1 h2
    have hv:ZC (cE p G g)∈Mult3.Bn (p:=p) (ZA ((j4 s z u y).x '' ZJ (j4 s z u y).r)):=(by have h0:ZC (cE p G g)∈Z⊔Mult3.bY (p:=p) (λj:Fin s=>u j.val):=(by rw[BT];exact XD);exact (sup_le afw acz) h0);obtain ⟨b,hb,hbg⟩:=Mult3.q5.mp hv;have hpe:cE p G g= cE p G b:=(congrArg ZK hbg).symm;rw[wA]at hpe;rw[← RD g b];exact Yz _ (ZO hpe) (ZL hb)
  · intro i hi cQ;have gI:i<s+z:=hi;by_cases LV:i<s;· have qZ:(j4 s z u y).x '' ZJ i=u '' ZJ i:=Set.image_congr (λj hj=>mL (U6 (Y5.mp hj) LV));rw[mL LV,qZ]at cQ;exact i6 i LV cQ
    · obtain ⟨l,rfl⟩:∃ l,i=s+l:=⟨i - s,by omega⟩
      have hl:l<z:=(by omega);rw[tL]at cQ;obtain ⟨Wv,hWv⟩:∃ Wv:Submodule (ZMod p) (Additive (VQ p G)),Wv=Mult3.bY (p:=p) (λj:Fin s=>u j.val)⊔ZT (ZMod p) ((λl':Fin z=> ((x l':Z):Additive (VQ p G))) '' {l' | l'.val<l}):=⟨_,rfl⟩
      have cT :ZA ((j4 s z u y).x '' ZJ (s+l))⊔cD p G≤Alt2.aco (p:=p) Wv:=by
       refine sup_le ?_ ?_
       · rw [ZE];rintro _ ⟨j,hj,rfl⟩;have m8:j<s+l:=hj;show ZC (cE p G ((j4 s z u y).x j))∈Wv;rw[hWv];by_cases hjs:j<s;· rw[mL hjs];exact RM (Z6 ⟨⟨j,hjs⟩,rfl⟩)
         · obtain ⟨l',rfl⟩:∃ l',j=s+l':=⟨j - s,by omega⟩
           have hl':l'<z:=(by omega);rw[tL,hy l' hl']
           exact Submodule.mem_sup_right (Z6
             ⟨⟨l',hl'⟩,show l'<l by omega,rfl⟩)
       · intro g hg;show ZC (cE p G g)∈Wv;rw[aen g hg];exact Wv.zero_mem
      have h1:((x ⟨l,hl⟩:Z):Additive (VQ p G))∈Wv:=(by rw[← hy l hl];exact cT cQ);rw[hWv]at h1;obtain ⟨a,ha,b,hb,hab⟩:=TQ.mp h1;have hbZ:b∈Z:=(by refine (YQ.mpr ?_) hb;rintro _ ⟨l', -,rfl⟩;exact (x l').2);have haZ:a∈Z:=(by rw[eq_sub_of_add_eq hab];exact Z.sub_mem (x ⟨l,hl⟩).2 hbZ);have Np:a=0:=(by have h0:a∈Z⊓Mult3.bY (p:=p) (λj:Fin s=>u j.val):=WM.mpr ⟨haZ,ha⟩;rw[hZ,WL]at h0;exact h0);rw[Np,zero_add]at hab;have hli:LinearIndependent (ZMod p) (λl':Fin z=> ((x l':Z):Additive (VQ p G))):=hx.map' Z.subtype (Submodule.ker_subtype Z);apply hli.notMem_span_image (s:={l':Fin z | l'.val<l}) (x:=⟨l,hl⟩) (by simp);have h2:((x ⟨l,hl⟩:Z):Additive (VQ p G))∈ZT (ZMod p) ((λl':Fin z=> ((x l':Z):Additive (VQ p G))) '' {l' | l'.val<l}):=hab▸hb;exact h2
lemma Jg [Finite G] {p m:ℕ} [Fact p.Prime] (hp:p.Prime)
    (hG:ZB G=p^m) {s:ℕ} (hs:2≤ s) (u:ℕ→G)
    (gN:cW (pN p G) u s) (hW:d5 (pN p G) u s=lcs G 1)
    (i6:∀ k<s,u k∉ZA (u '' ZJ k)⊔cD p G)
    (Z:Submodule (ZMod p) (Additive (VQ p G)))
    (hZ:Z⊓Mult3.bY (p:=p) (λj:Fin s=>u j.val)=⊥)
    (BT:Z⊔Mult3.bY (p:=p) (λj:Fin s=>u j.val)=⊤)
    (x:Fin (finrank (ZMod p) Z)→Z) (hx:LinearIndependent (ZMod p) x):
    ∃ (d :aO) (X:Fin d.n→G) (r :ℕ→ℕ),d.s=s∧d.n≤ m∧∑ t,d.a t=m∧
      r 0=s+finrank (ZMod p) Z∧r 1=(a7 p s u (gC p s u) 1).r∧aE p u d X r∧
      (∀ j<s,dL d X j=u j)∧
      (∀ l:Fin (finrank (ZMod p) Z),ZC (cE p G (dL d X (s+l.val)))=((x l:Z):Additive (VQ p G)))∧
      (∀ v< (a7 p s u (gC p s u) 1).r,
        dL d X (s+finrank (ZMod p) Z+v)=(a7 p s u (gC p s u) 1).x v):=by
  have n6:IsPGroup p G:=Z9 hG
  obtain ⟨y,hy⟩:∃ y:ℕ→G,∀ l (hl:l<finrank (ZMod p) Z),
      ZC (cE p G (y l))=((x ⟨l,hl⟩:Z):Additive (VQ p G)):=
    ⟨fun l=>if h:l<finrank (ZMod p) Z then
        oW (ZK ((x ⟨l,h⟩:Z):Additive (VQ p G))) else 1,λl hl=>by
      dsimp only
      rw[dif_pos hl,yI,ofMul_toMul]⟩
  obtain ⟨wB,aaQ⟩:=QO n6 u i6 Z hZ BT (finrank (ZMod p) Z) rfl x hx y hy
  obtain ⟨d,X,r,pG,b8,hsum,kF,gW,hS,acW,ad8⟩:=
    DM hp hG hs u gN hW (j4 s (finrank (ZMod p) Z) u y)
      (λa ha=>mL ha) (by show s≤ s+_; omega) wB aaQ
  have aav:a7 p s u (j4 s (finrank (ZMod p) Z) u y) 1=a7 p s u (gC p s u) 1:=KX p s u (by omega) (λa ha=>by rw[mL ha,oz p s u ha]) 0
  refine ⟨d,X,r,pG,b8,hsum,kF,gW.trans (by rw[aav]),hS,λj hj=>?_,
    λl=>?_,λv hv=>?_⟩
  · rw[acW j (by show j<s+_; omega),mL hj]
  · rw[acW (s+l.val) (by show s+l.val<s+_; have:=l.isLt; omega),tL];exact hy l.val l.isLt
  · have h:=ad8 v (by rw[aav]; exact hv);rw[aav]at h;exact h
lemma m3t_exists_family_data [Finite G] {p m:ℕ} [Fact p.Prime] (hp:p.Prime)
    (hG:ZB G=p^m) (w5:lcs G 1≠⊥):
    2 ≤ bD G∧∃ u:ℕ→G,cW (pN p G) u (bD G)∧
      d5 (pN p G) u (bD G)=lcs G 1∧
      (∀ k<bD G,u k∉ZA (u '' ZJ k)⊔cD p G)∧
      ∃ Z :Submodule (ZMod p) (Additive (VQ p G)),
        Z⊓Mult3.bY (p:=p) (λj:Fin (bD G)=>u j.val)=⊥∧
        Z⊔Mult3.bY (p:=p) (λj:Fin (bD G)=>u j.val)=⊤∧
        finrank (ZMod p) Z+bD G=ZP G∧
        finrank (ZMod p) (Mult3.dQ (b9 (p:=p) (G:=G))
          (Mult3.bY (p:=p) (λj:Fin (bD G)=>u j.val)))+bD G≤
          ZP G:=by
  have n6:IsPGroup p G:=Z9 hG
  have:Finite (VQ p G):=Zl _ cV
  have:Finite (Additive (VQ p G)):=inferInstance
  have:Yy (ZMod p) (Additive (VQ p G)):=inferInstance
  obtain ⟨bU,u,gN,hW,i6,dC⟩:=F7 hp hG w5
  obtain ⟨Z,hZ⟩:=Wn (Mult3.bY (p:=p) (λj:Fin (bD G)=>u j.val))
  have w8:ZF (λj:Fin (bD G)=>u j.val)=u '' ZJ (bD G):=by ext w;constructor;(· rintro ⟨j,rfl⟩;exact ⟨j.val,j.isLt,rfl⟩);· rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩
  have abz:lcs G 1≤⁅ZA (ZF (λj:Fin (bD G)=>u j.val)),ZA (ZF (λj:Fin (bD G)=>u j.val))⁆⊔lcs G 2:=by rw[w8];exact dC
  obtain ⟨-,Bz⟩:=Mult3.jp (p:=p) n6 (λj:Fin (bD G)=>u j.val) abz rfl
  have h:=Yr Z (Mult3.bY (p:=p) (λj:Fin (bD G)=>u j.val))
  rw[hZ.symm.inf_eq_bot,hZ.symm.sup_eq_top,finrank_bot,TU,Bz]at h
  have hfr :finrank (ZMod p) (Additive (VQ p G))=ZP G:=Zj hp.two_le ((jo (p:=p) (cD p G)).symm.trans (Bc n6))
  have NZ:=Mult3.n8 (p:=p) n6 (λj:Fin (bD G)=>u j.val) abz rfl
  refine ⟨bU,u,gN,hW,i6,Z,hZ.symm.inf_eq_bot,hZ.symm.sup_eq_top,?_,NZ⟩
  omega
end M3tFamily
section M3tFull
variable {p:ℕ}
lemma Dj [Fact p.Prime] (hp:p.Prime) {G:Type} [Group G] [Finite G]
    (hG:IsPGroup p G) {m s:ℕ} (u:Fin s→G) (Z:Submodule (ZMod p) (Additive (VQ p G)))
    (z0:ℕ) (y:ℕ→G)
    (F:{x:Fin (finrank (ZMod p) Z)→Z//LinearIndependent (ZMod p) x}→ b7 p m)
    (hF:∀ x,∃ (u':ℕ→G) (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ) (hS:aE p u' d X r) (b8:d.n≤ m) (bU:2≤d.s) (hsum:∑ t,d.a t=m),hS.lJ hp m b8 bU hsum=F x∧2< (F x).1.1.val∧s≤aW (F x).1 0∧z0+finrank (ZMod p) Z≤aW (F x).1 0∧(∀ j:Fin s,dL d X j.val=u j)∧(∀ l:Fin (finrank (ZMod p) Z),ZC (cE p G (dL d X (z0+l.val)))=((x.1 l:Z):Additive (VQ p G)))∧∀ v<aW (F x).1 1,dL d X (aW (F x).1 0+v)=y v):
    Nat.card (ZMod p)^(finrank (ZMod p) Z*(finrank (ZMod p) Z - 1))≤
      ZB (ZF F)*ZB (ZMod p)^(finrank (ZMod p) Z*
        finrank (ZMod p) (Mult3.dQ (b9 (p:=p) (G:=G)) (Mult3.bY (p:=p) u))):=by
 have:NeZero p:=⟨hp.ne_zero⟩
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yy (ZMod p) (Additive (VQ p G)):=inferInstance
 have hpc:=Mult3.JQ (b9 (p:=p) (G:=G)) Mult3.B6 (λj=>ZC (cE p G (u j))) Z
 refine hpc.trans (Zi _ ?_)
 set R:=λx:{x:Fin (finrank (ZMod p) Z)→Z//LinearIndependent (ZMod p) x}=>Mult3.A5 (b9 (p:=p) (G:=G)) (λj=>ZC (cE p G (u j))) (λl=> (x.1 l:Additive (VQ p G))) with afO
 have hRF:∀ x x',F x =F x'→R x =R x':=by
  intro x x' hxx;obtain ⟨u1,d1,X1,r1',Qy,afk,afg,acS,e1,h2a,hsa,hza,l8,hz1,F3⟩:=hF x;obtain ⟨u2,d2,X2,r2',O8,afs,ae2,aay,e2, -, -, -,vX,hz2,Kz⟩:=hF x';rw[hxx]at e1 h2a hsa hza F3;funext l j;show b9 (p:=p) (G:=G) (ZC (cE p G (u j))) (x.1 l:Additive (VQ p G))=b9 (p:=p) (G:=G) (ZC (cE p G (u j))) (x'.1 l:Additive (VQ p G));conv_lhs=>rw[← hz1 l, ← l8 j]
  conv_rhs=>rw[← hz2 l, ← vX j]
  revert e1 e2 h2a hsa hza F3 Kz;generalize F x'=q;obtain ⟨D,B,C⟩:=q;intro e1 h2a hsa hza F3 e2 Kz;have jW:2<D.1.val:=h2a;have afR:s≤aW D 0:=hsa;have afV:z0+finrank (ZMod p) Z≤aW D 0:=hza
  exact AN hp hG Qy O8 afk afg acS afs ae2 aay
    (D:=D) (B₁:=B) (B₂:=B) (C:=C) e1 e2 jW
    (λv hv=> (F3 v hv).trans (Kz v hv).symm) (by have:=j.isLt; omega)
    (by have:=l.isLt; omega)
 let g:ZF F→ZF R:=λyy=> ⟨R (XR yy.2),_,rfl⟩
 have hg:Zt g:=by rintro ⟨_,x,rfl⟩;refine ⟨⟨F x,x,rfl⟩,Zm ?_⟩;exact hRF _ _ (Yp (⟨x,rfl⟩:∃ x',F x'=F x))
 exact YW g hg
lemma x7 {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0})
    (E:Set (b7 p m)) (A B:ℕ)
    (hT:∀ G∈T,∃ P⊆E,(∀ y∈P,dS hp m G y)∧A≤P.ncard*B):
    (Yq (ZM FiniteGrp.{0}) '' T).ncard*A≤
      E.ncard*B:=by
 classical
 rcases T.eq_empty_or_nonempty with hT0 | ⟨G0, -⟩
 · rw[hT0,O0,XH,Pk];exact Z4 _
 have:Nonempty FiniteGrp.{0}:=⟨G0⟩
 set Q:=Yq (ZM FiniteGrp.{0}) '' T with afP
 rcases Q.finite_or_infinite with U_ | hQi
 swap
 · rw[hQi.ncard,Pk];exact Z4 _
 have afC:∀ q∈Q,∃ G∈T,Yq (ZM FiniteGrp.{0}) G=q:=λq hq=>hq
 choose! Gs afm ady using afC
 have hP:∀ q∈Q,∃ P⊆E,(∀ y∈P,dS hp m (Gs q) y)∧A≤P.ncard*B:=λq hq=>hT (Gs q) (afm q hq)
 choose! Ps hPE LZ hPA using hP
 set S:=U_.toFinset with hS
 set Pf:=λq=> (Zb (Ps q)).toFinset with hPf
 have wJ:∀ q∈S,∀ q'∈S,q≠q'→Disjoint (Pf q) (Pf q'):=by intro q hq q' hq' dY;rw[U3];intro y hy JZ;apply dY;have hq1:=U_.mem_toFinset.mp hq;have hq2:=U_.mem_toFinset.mp hq';obtain ⟨e⟩:=tB hp (LZ q hq1 y ((Zb _).mem_toFinset.mp hy)) (LZ q' hq2 y ((Zb _).mem_toFinset.mp JZ));rw[← ady q hq1, ← ady q' hq2];exact Sd ⟨Xm (TZ e)⟩
 have gG:S.biUnion Pf⊆(Zb E).toFinset:=by intro y hy;obtain ⟨q,hq,hyq⟩:=Finset.mem_biUnion.mp hy;exact (Zb E).mem_toFinset.mpr (hPE q (U_.mem_toFinset.mp hq) ((Zb _).mem_toFinset.mp hyq))
 calc Q.ncard*A=∑ _q∈S,A:=by
       rw[Yt,smul_eq_mul,YG _ U_]
   _≤∑ q∈S,(Pf q).card*B:=Z7 λq hq=>by rw[hPf];dsimp only;rw[← YG _ (Zb _)];exact hPA q (U_.mem_toFinset.mp hq)
   _=(∑ q∈S,(Pf q).card)*B:=(U5 _ _ _).symm
   _=(S.biUnion Pf).card*B:=by rw[Pe wJ]
   _≤(Zb E).toFinset.card*B:=Zi _ (Ws gG)
   _=E.ncard*B:=by rw[← YG _ (Zb E)]
def B3 {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (s k:ℕ):Set (b7 p m):={y | y.1.2.1.val=s∧∃ h2:2<y.1.1.val,y.2∈IG hp T y.1 h2 k}
def tP {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (k:ℕ) (D:a8 m):Set ((Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))×(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))):={y | ∃ h2:2<D.1.val,y∈IG hp T D h2 k}
lemma m3tED_eq {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (k:ℕ) (D:a8 m) (h2:2<D.1.val):tP hp T k D =IG hp T D h2 k:=by ext y;exact ⟨λ⟨_,h⟩=>h,λh=> ⟨h2,h⟩⟩
def Cn (m s:ℕ):Finset (a8 m):=Za.filter (λD:a8 m=>D.2.1.val=s)
lemma abK {m s:ℕ} {D:a8 m}:D∈Cn m s↔D.2.1.val=s:=by unfold Cn;rw[ZI];exact ⟨λh=>h.2,λh=> ⟨Zd _,h⟩⟩
lemma J9 {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (s k:ℕ):
    B3 (m:=m) hp T s k⊆ ⋃ D∈Cn m s,
      (Pq D) '' tP hp T k D:=by
 intro y hy
 obtain ⟨hs,h2,hy2⟩:=hy
 refine Vg.mpr ⟨y.1,abK.mpr hs,y.2,⟨h2,hy2⟩,rfl⟩
lemma m3tEfull_ncard_le {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (s k:ℕ):(B3 (m:=m) hp T s k).ncard≤∑ D∈Cn m s,(tP hp T k D).ncard:=by
 classical
 have B5:(⋃ D∈Cn m s,(Pq D) '' tP hp T k D).Finite:=Set.Finite.biUnion (Ph _) (λD _=>Set.Finite.image _ (Zb (tP hp T k D)));have h1:=YY (J9 hp T s k) B5;have h2:=mK (Cn m s) (λD => (Pq D) '' tP hp T k D);have h3:∀ D:a8 m,((Pq D:_→ b7 p m) '' tP hp T k D).ncard≤(tP hp T k D).ncard:=(λD =>SI (Zb (tP hp T k D)));exact h1.trans (h2.trans (Z7 λD _=>h3 D))
lemma m3t_group_codes {m:ℕ} [Fact p.Prime] (hp:p.Prime) (T:Set FiniteGrp.{0})
    {G:FiniteGrp.{0}} (hGT:G∈T) (hG:ZB G=p^m) {s:ℕ} (hs:2≤ s)
    (kD:bD G=s) (u:ℕ→G) (gN:cW (pN p G) u s)
    (hW:d5 (pN p G) u s=lcs G 1)
    (i6:∀ k<s,u k∉ZA (u '' ZJ k)⊔cD p G)
    (Z:Submodule (ZMod p) (Additive (VQ p G)))
    (hZ:Z⊓Mult3.bY (p:=p) (λj:Fin s=>u j.val)=⊥)
    (BT:Z⊔Mult3.bY (p:=p) (λj:Fin s=>u j.val)=⊤)
    (h3:∀ y:b7 p m,dS hp m G y→2<y.1.1.val):
    ∃ P : Set (b7 p m),P⊆B3 hp T s (finrank (ZMod p) (Mult3.dQ
        (b9 (p:=p) (G:=G)) (Mult3.bY (p:=p) (λj:Fin s=>u j.val))))∧
      (∀ y∈P,dS hp m G y)∧
      p ^ (finrank (ZMod p) Z*(finrank (ZMod p) Z - 1))≤P.ncard*
        p ^(finrank (ZMod p) Z*finrank (ZMod p) (Mult3.dQ (b9 (p:=p) (G:=G))
          (Mult3.bY (p:=p) (λj:Fin s=>u j.val)))):=by
  have n6:IsPGroup p G:=Z9 hG
  choose d X r pG b8 hsum kF gW hS hc hz hw using λx:{x:Fin (finrank (ZMod p) Z)→Z//LinearIndependent (ZMod p) x}=>Jg hp hG hs u gN hW i6 Z hZ BT x.1 x.2
  have bU:∀ x,2≤(d x).s:=λx =>by rw[pG x]; exact hs
  obtain ⟨F,hF⟩:∃ F:{x:Fin (finrank (ZMod p) Z)→Z//LinearIndependent (ZMod p) x}→ b7 p m,∀ x,F x =(hS x).lJ hp m (b8 x) (bU x) (hsum x):=⟨_,λx =>rfl⟩
  have r4:∀ x,dS hp m G (F x):=λx => ⟨u,d x,X x,r x,hS x,b8 x,bU x,hsum x,(hF x).symm⟩
  have he:∀ x,(hS x).lJ hp m (b8 x) (bU x) (hsum x)=⟨(F x).1,((F x).2.1,(F x).2.2)⟩:=λx => (hF x).symm
  refine ⟨ZF F,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩;have h2:=h3 _ (r4 x);obtain ⟨-,c2, -⟩:=(hS x).k7 hp (b8 x) (bU x) (hsum x) (he x);have cQ:=(hS x).Lx hp T hGT n6 (b8 x) (bU x) (hsum x) (he x) h2 (kD.trans ((pG x).symm.trans c2));have LQ:(F x).1.2.1.val=s:= c2.symm.trans (pG x);rw[pG x]at cQ;exact ⟨LQ,h2,cQ⟩
  · rintro _ ⟨x,rfl⟩;exact r4 x
  · have aaJ:=Dj hp n6 (λj:Fin s=>u j.val) Z s
      (a7 p s u (gC p s u) 1).x F (λx =>by
        have h2:=h3 _ (r4 x);obtain ⟨c1, -,c3, -⟩:=(hS x).k7 hp (b8 x) (bU x) (hsum x) (he x);have hf0:aW (F x).1 0=s+finrank (ZMod p) Z:=(c3 0 (by rw[c1]; omega)).symm.trans (kF x);have hf1:aW (F x).1 1=(a7 p s u (gC p s u) 1).r :=(c3 1 (by rw[c1]; omega)).symm.trans (gW x);refine ⟨u,d x,X x,r x,hS x,b8 x,bU x,hsum x,(hF x).symm,h2,?_,?_,λj=>hc x j.val j.isLt,hz x,λv hv=>?_⟩;(· rw[hf0];omega);· rw[hf0]
        · rw[hf0];rw[hf1]at hv
          exact hw x v hv)
    rw[Xc,WB]at aaJ;exact aaJ
lemma m3t_classes_mult {m:ℕ} [Fact p.Prime] (hp:p.Prime) (T:Set FiniteGrp.{0})
    (s z k:ℕ) (hs:2≤ s)
    (hT:∀ G∈T,ZB G=p^m∧bD G=s∧(∀ y:b7 p m,dS hp m G y→2<y.1.1.val)∧∃ u:ℕ→G,cW (pN p G) u s∧d5 (pN p G) u s=lcs G 1∧(∀ k<s,u k∉ZA (u '' ZJ k)⊔cD p G)∧∃ Z:Submodule (ZMod p) (Additive (VQ p G)),Z⊓Mult3.bY (p:=p) (λj:Fin s=>u j.val)=⊥∧Z⊔Mult3.bY (p:=p) (λj:Fin s=>u j.val)=⊤∧finrank (ZMod p) Z=z∧finrank (ZMod p) (Mult3.dQ (b9 (p:=p) (G:=G)) (Mult3.bY (p:=p) (λj:Fin s=>u j.val)))=k):
    (Quotient.mk (ZM FiniteGrp.{0}) '' T).ncard*
        p^(z*(z - 1))≤
      (∑ D∈Cn m s,(tP hp T k D).ncard)*p^(z*k):=by
  refine (x7 hp T (B3 hp T s k) _ _ λG hG=>?_).trans (Zi _ (m3tEfull_ncard_le hp T s k))
  obtain ⟨c_,kD,h3,u,gN,hW,i6,Z,hZ,BT,hzz,hkk⟩:=hT G hG
  obtain ⟨P,hPE,LZ,hPA⟩:=m3t_group_codes hp T hG c_ hs kD u gN hW i6 Z hZ BT h3
  rw[hzz,hkk]at hPA
  rw[hkk]at hPE
  exact ⟨P,hPE,LZ,hPA⟩
end M3tFull
end OMA.SimsLite
