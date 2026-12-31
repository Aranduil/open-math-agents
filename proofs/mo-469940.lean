import OMAStatements.S_mo_469940
import Mathlib
-- Credit: @Qwert-ly
-- Uses the construction and reductions of @Cameron-Lyons.

-- Local abbreviations keep this single file within the submission limit.
-- C stands for the complex field, Sg for Subgroup, Sm for Submodule and Nc for Nat.card.
noncomputable section
open _root_ renaming Complex->C,Subgroup->Sg,Submodule->Sm,Module->Mo,AddCommGroup->AG,Finite->Ft,FiniteDimensional->FD,map_smul->Ms,congrArg->Ca,smul_eq_mul->SM,LieSubalgebra->LS,smul_mul_assoc->Sa,map_mul->Mm,RootPairing->Rp,mul_assoc->MA,map_add->mA,Nontrivial->NO,map_one->MO,MulAut.conjNormal->Mn,mul_smul_comm->Mc,IsOfFinOrder->Io,isOfFinOrder_iff_pow_eq_one->iO,map_sub->MS,mul_inv_cancel->MC,inv_mul_cancel->Ic,sub_eq_zero->Sz,LieRingModule->Lm,mul_one->mO,LinearIndependent->LI,IsAlgClosed->IC,Group->Gr,smul_smul->SS,one_mul->Om,mul_right_cancel₀->mC,map_zero->Mz,LieAlgebra->Ac,smul_left_injective->si,Fintype->FI,LieModule->LM,smul_right_injective->Ie
open _root_ renaming Ne.symm->Ns,neg_neg->Nn,map_neg->MN,setLike_mul_comm->sC,zero_add->Za,smul_zero->SZ,add_zero->Az,pow_mul->Pm,IsPrimitiveRoot->Ir,mul_comm->mc,add_comm->AC,IsPGroup->Ip,IsPGroup.iff_card->iC,mul_inv_cancel₀->Af,inv_mul_cancel₀->ic,top_unique->Tu,sub_ne_zero->sZ,inferInstance->Ii,NeZero->NZ,eq_neg_iff_add_eq_zero->Ez,zero_smul->Zs,IsMulCommutative->Ce,eq_bot_iff->Ei,Prod.ext->Pe,map_pow->Mp,map_sum->mS,nsmul_eq_mul->NM,LieRing->Lr,congrFun->Cf,le_antisymm->la,mul_eq_zero->MZ,add_assoc->AA,neg_one_smul->nS,pow_card_eq_one'->Po,Pi.single->Ps,Subspace.dual_finrank_eq->SE,sub_mul->sM,add_neg_cancel->aC,one_ne_zero->Oz,finrank_top->FT
open _root_ renaming Relation.ReflTransGen->Rg,exists_prime_orderOf_dvd_card'->Ec,mul_left_cancel₀->Av,add_mul->AM,LieRingModule.compLieHom->Lh,sub_self->ss,mul_add->ma,iSup_le->Il,if_neg->IN,IsNoetherianRing->IR,sub_smul->AJ,pow_orderOf_eq_one->PO,exists_minimalFor_of_wellFoundedLT->El,sub_sub_cancel->sc,Pi.single_eq_of_ne->Pn,neg_add_cancel->nc,linearIndependent_iff_notMem_span->lS,pow_succ'->PS,exists_ne->EN,pow_succ->pS,smul_eq_zero->sz,mul_sub->ms,div_eq_one_iff_eq->De,Quotient.out->Qo,Pi.pow_apply->Pa,Finset->fI,inv_smul_smul₀->iS,smul_neg->SN,sub_eq_add_neg->sN,Pi.basisFun->Pf,IsAlgClosed.exists_pow_nat_eq->IE,if_pos->IP,one_pow->Op,Bool.false_eq_true->Bt,sq_eq_one_iff->AV,mul_inv_eq_iff_eq_mul->MM,Matrix.diag_apply->AX,Or.inl->Oi,Multiplicative.ofAdd->A2,mul_inv_eq_one->mo
open _root_ renaming finrank_span_eq_card->fc,inv_mul_cancel_right->iR,eq_neg_of_add_eq_zero_left->el,sub_neg_eq_add->SA,inv_inv->II,orderOf_dvd_of_pow_eq_one->Oo,mul_inv_cancel_left->Ml,smul_add->sa,add_smul->aS,exists_linearIndependent->EI,Disjoint->Di,lie_zero->Lz,Complex.ofReal_injective->Ci,map_inv->MI,pow_le_pow_left₀->Pl,inf_le_left->IL,QuotSMulTop->Qt,Nonempty->nO,Pi.add_apply->PA,inf_le_right->Rt,bot_lt_iff_ne_bot->BB,add_right_cancel->ac,DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top->Dt,IsOfFinOrder.one->Bh,Int.cast_natCast->Ct,Fin.sum_univ_two->Bi,DistribMulAction.toLinearEquiv->DE,le_iSup_of_le->Ll,CommRing->CR,Fact.out->Fo,inv_ne_zero->Iz,SetLike.exists_of_lt->Bk,neg_smul->ns,two_smul->Ts,neg_ne_zero->nZ,Int.toNat_of_nonneg->iN,Matrix.trace->Mt,Complex.isPrimitiveRoot_exp->CE,Neg.neg->Ng,IsIntegral->iI
open _root_ renaming inv_eq_of_mul_eq_one_right->Br,pow_right_comm->Pc,div_self->Ds,div_eq_div_iff->DI,LieIdeal->Bs,LinearIndependent.pair_iff->Bu,Subspace.finrank_add_finrank_dualCoannihilator_eq->Bw,LieRing.ofAssociativeRing->Bx,Fin.sum_univ_succ->By,mul_inv_rev->Mr,Algebra->aL,IsSl2Triple->BC,neg_eq_iff_eq_neg->nn,inv_smul_smul->BE,linearIndependent_iff_finset_linearIndependent->BF,neg_injective->nI,smul_inv_smul₀->BG,RingHom.id_apply->Ra,Int.natCast_dvd_natCast->BH,IsDomain->XD,mul_mul_mul_comm->BI,lie_skew->Sw,coe_basisOfLinearIndependentOfCardEqFinrank'->CF,orderOf->OO,Prod.fst_add->pA,Prod.snd_add->BK,inv_pow->iP,Subalgebra->Su,lt_of_not_ge->Lg,inv_mul_cancel_left₀->iL,Ring.lie_def->Rd,add_left_cancel->BN,orderOf_pos_iff->OI,commutatorElement_def->CD,basisOfLinearIndependentOfCardEqFinrank'->bF,le_of_mul_le_mul_left->lL,mul_lt_mul_of_lt_of_le_of_nonneg_of_pos->mP,Or.inr->oI,Multiplicative->Mu,DirectSum.IsInternal->dI
open _root_ renaming Matrix->BY,smul_sub->BZ,isIntegral_one->io,mul_ne_zero->mz,pow_ne_zero->Pz,div_eq_mul_inv->di,neg_zero->B1,neg_eq_zero->B3,sub_zero->B4,MulAction->B7,pow_add->B8,inv_one->B9,commutatorElement_eq_one_iff_mul_comm->Cc,isPrimitiveRoot_of_mem_nthRootsFinset->IF,Fin.cases->Cb,List.mem_cons->lC,le_rfl->lr,isIntegral_intCast->Cu,le_iSup->CG,pow_zero->PZ,Pi.one_apply->CJ,Pi.sub_apply->CL,LieSubmodule->CO,Int.cast_neg->CP,div_mul_cancel₀->Dc,Fin.sum_univ_four->CS,reduceIte->Ri,Complex.I->cI,NeZero.ne->CZ,finrank_eq_one_iff_of_nonzero'->fN,map_nsmul->mN,add_eq_left->al,Polynomial.mem_nthRootsFinset->PF,exists_dvd_and_dvd_of_dvd_mul->EM,mul_left_cancel->C8,Pi.single_apply->C9,pow_two->Pt,if_true->it,eq_neg_of_add_eq_zero_right->eR,le_trans->Dk
open _root_ renaming top_ne_bot->Tb,NeZero.pos->Dm,MulAut->Dn,Prod.fst->pF,orderOf_dvd_iff_pow_eq_one->oO,mul_nonneg->mn,zero_sub->ZS,injective_iff_map_eq_zero->IZ,eq_inv_of_mul_eq_one_left->Dw,smul_inv_smul->Dx,Pi.smul_apply->Dy,iSupIndep_def->ID,IsScalarTower->Tr,div_left_inj'->Ij,sub_right_inj->DA,iSupIndep->DC,Sylow.coe_mapSurjective->DG,map_ofNat->Nt,le_top->DJ,mul_pow->Pw,le_of_not_gt->LG,MulEquiv.ext->DK,geom_sum_mul->Gm,Pi.mul_apply->DL,dvd_pow_self->DS,Int.cast_det->iD,neg_eq_iff_add_eq_zero->DO,Int.cast_one->DQ,neg_add->Na,neg_lie->NL,Group.nilpotencyClass->Gc,map_commutatorElement->DV,zero_ne_one->ZO,Prod.snd->DY,Commute.all->cA,finrank_span_le_card->D0,pow_dvd_pow->Pp,zero_pow->Zp,Sum.elim->D3,mul_inv_cancel_right->MR
open _root_ renaming right_ne_zero_of_mul->Rm,neg_sub_neg->D4,neg_one_mul->nM,if_false->iF,orderOf_eq_prime_iff->oi,orderOf_dvd_natCard->Oc,dvd_mul_of_dvd_left->dL,spectrum.notMem_iff->D6,isAtom_iff_le_of_ge->Ig,IsUnit->Iu,eq_top_iff->Eg,orderOf_eq_one_iff->Ek,Int.natCast_natAbs->Ia,Subsingleton.elim->ED,Group.IsNilpotent->Gn,IsIntegral.of_pow->EH,eq_comm->ec,neg_sub->EQ,lt_top_iff_ne_top->ES,of_decide_eq_true->OT,add_add_add_comm->ET,Rat.cast_natCast->RC,dvd_trans->dT,Algebra.commutes->EX,Algebra.smul_def->aD,mul_dvd_mul_left->ML,IsAlgClosed.lift->EZ,sq_nonneg->sn,mul_right_cancel->E0,IsPGroup.of_card->E1,linearOrderOfSTO->E5
open Nat renaming card->Nc,card_eq_fintype_card->NC,card_coe_set_eq->NE,mul_le_mul->Nm,pow_le_pow_right->Nr,Prime->Np,card_pos->NP,card_le_card_of_injective->Ni,Prime.pow_dvd_iff_le_factorization->Nf,le_of_lt_succ->NS,finite_of_card_ne_zero->Nz,le_of_dvd->Nd,factorial_dvd_factorial->NF,dvd_prime_pow->nP,card_congr->nC,card_fin->nF,cast_smul_eq_nsmul->nN,card_prod->Pd,pow_lt_pow_iff_right->NR,cast_injective->NI,mul_le_mul_right->nR,mul_le_mul_left->Nl,pos_of_ne_zero->Zo,add_le_add_right->B6,bijective_iff_injective_and_card->Ck,factorial_pos->CK,cast_sum->CU,coprime_comm->CW,card_le_card_of_surjective->C0,Coprime->C4,pow_le_pow_iff_right->Dz,cast_one->DP,even_iff->DU,card_eq_two_iff'->D1,sub_add_cancel->Eh,card_zpowers->E2,cast_eq_zero->E4
open Function renaming Injective->Fi,Surjective->Fs,update_of_ne->FN,Involutive->Cj,comp_def->Df,comp_apply->D5,update->EO
open Subtype renaming ext->Se,val->Sv,range_coe_subtype->A5,val_injective->BS
open Module renaming finrank->Fr,End.mul_apply->Ma,End.mem_eigenspace_iff->Mi,End.one_apply->Aa,End.eigenspace->Me,Basis->Mb,Projective.exists_dual_eq_one->Oe,End.exists_eigenvalue->ME,End->mE,Finite.finite_basis->MB,Dual->Md,IsTorsionFree->Mf,finrank_pos->MP,Basis.repr_self->A4,finrank_fintype_fun_eq_card->Cd,finrank_linearMap->BT,Finite->MF,finrank_eq_card_basis->mB,Dual.lie_apply->CV,finBasis->C7,Basis.constr_basis->Dh,Basis.coord_apply->Du
open LieAlgebra renaming IsKilling.rootSystem->Ls,IsKilling->Lk,IsKilling.isSimple_iff_isIrreducible->AY,IsSimple->Bp,IsSimple.eq_bot_or_eq_top->Ch,IsKilling.lie_eq_smul_of_mem_rootSpace->CC
open LinearMap renaming smul_apply->La,ext->lE,congr_fun->Lf,add_apply->lA,comp_apply->Ay,sub_apply->Xt,mem_ker->LK,sum_apply->Ad,trace_mul_comm->Lc,smulRight_apply->Ae,zero_apply->Ai,neg_apply->Am,trace->lT,trace_smulRight->LR,id->lI,range->lR,trace_eq_matrix_trace->Te,injective_iff_surjective_of_finrank_eq_finrank->LF,toMatrix_apply->AO,trace_one->Lo,det_smul->AR,range_eq_top->Tp,ker_eq_top->A3,ker->lK,ker_eq_bot->LB,GeneralLinearGroup.toLinearEquiv->BL,finrank_le_finrank_of_surjective->BM,finrank_le_finrank_of_injective->BO,proj->Lp,injective_iff_surjective->Cw,det_id->CX,rTensor_tmul->Tl,trace_id->Ef
open LinearEquiv renaming mul_apply->LA,ext->Et,ofBijective->Lb,det->Ld,coe_det->LD,coe_coe->LC,toLinearMap_injective->AN,neg->LN,ofFinrankEq->A9,ofLinearMap->lM,finrank_map_eq->Dl,toLinearMap->DD,map_zero->LZ
open Submodule renaming subset_span->Ss,span_induction->SI,eq_of_le_of_finrank_le->sL,ne_bot_iff->sI,nontrivial_iff_ne_bot->Sb,mem_top->St,span_le->Aj,span->Al,mem_span_singleton_self->Au,finrank_lt_finrank_of_lt->AF,Quotient.mk->AL,mem_dualCoannihilator->AQ,linearMap_eq_iff_of_span_eq_top->ST,mem_smul_pointwise_iff_exists->A0,map_iSup->Bq,neg_mem->BD,disjoint_def->Sd,mem_span_singleton->BW,exists_mem_ne_zero_of_ne_bot->SB,span_singleton_le_iff_mem->Cn,mem_iInf->Cq,finrank_map_subtype_eq->CH,mem_bot->sB,mem_sup->CN,smul_mem->D8,map_comp->D9,map_top->EK,map_id->EU,map_injective_of_injective->E9
open exteriorPower renaming map->Em,ιMulti->Ah,linearMap_ext->EE,map_apply_ιMulti->At,alternatingMapLinearEquiv_apply_ιMulti->AI,finrank_eq->eE,map_comp->EC,alternatingMapLinearEquiv->Ev,map_id->ei
open Fintype renaming ofFinite->Ff,card->FC,card_fin->FF,equivOfCardEq->Fe,sum_prod_type->fT,linearIndependent_iff->Bj,exists_ne_map_eq_of_card_lt->FL,card_coe->C3,card_ne_zero->FZ,sum_equiv->EF,card_prod->fP,card_bool->Fb,sum_bool->FB
open Subgroup renaming centralizer->Sc,center->SC,mem_centralizer_iff->An,index_ker->Sk,index_comap_of_surjective->Ao,index_dvd_of_le->Ax,mem_center_iff->AH,commutator_eq_bot_iff_le_centralizer->Cr,index_ne_zero_of_finite->sF,subset_closure->Ba,mem_upperCentralSeries_succ_iff->BU,inclusion->Cx,eq_of_le_of_card_ge->SG,inclusion_injective->Da,upperCentralSeries->Dg,relIndex_mul_index->Ix,map_eq_bot_iff->DF,zpowers->Eo,commutator_mem_commutator->EW,mem_bot->EY,closure->E3,characteristic_iff_map_le->Fg
open Finset renaming sum_congr->Fc,sum_add_distrib->Fd,univ->Fu,sum_const->fC,card_univ->FU,mul_sum->FS,sum_sub_distrib->fD,mem_univ->fU,sum_le_sum->Ap,sum_mul->Fm,sum_eq_single->AB,sum_comm->Cm,mem_image_of_mem->FM,prod_mul_distrib->Db,mem_insert->AW,smul_sum->A8,sum_range_succ->Bf,mem_erase->FE,card_le_univ->Bn,induction_on->FO,sum_eq_zero->Fz,filter_mem_eq_inter->Bv,prod_congr->Bz,sum_filter->fF,prod_eq_single->BV,mem_coe->BX,add_sum_erase->fE,mem_singleton->B0,mem_powerset->Fp,prod_filter->Cy,subset_univ->Cz,prod_const->CI,mem_filter->CQ,univ_inter->CT,mem_image->CY,eq_of_subset_of_card_le->fL,card_insert_of_notMem->fM,nonempty_iff_ne_empty->Ey,sum_eq_single_of_mem->Dj,prod_inv_distrib->DH
open Finset renaming range->FR,sum_neg_distrib->DT,card_powerset->FP,card_eq_zero->fZ,card_eq_two->EB,sum_nonneg->EJ,sum_insert->EP
open Set renaming range->Sr,eq_of_subset_of_ncard_le->Sl,ncard_image_of_injective->Si,ncard_le_ncard->Sn,mem_range_self->sS,toFinite->Sf,mem_singleton_iff->If,ncard_singleton->Ag,ncard_insert_le->Ak,ncard_insert_of_notMem->Aq,disjoint_left->Ar,singleton_subset_iff->Aw,insert_subset->AD,ncard_union_eq->sE,ncard_pair->Sp,mem_insert_iff->AT,ncard_coe_finset->SF,ncard_compl->AU,mem_ofPred_eq->A1,Subset.antisymm->sA,finite_range->SR,ncard_range_of_injective->Bm,mem_smul_set_iff_inv_smul_mem->Bo,MapsTo->sT,ncard_pos->SP,ofPred_mem_eq->BA,ncard_sdiff->BP,univ->SU,exists_max_image->B2,finite_singleton->B5,ncard_univ->sU,ncard_image_le->Cv,rangeFactorization_surjective->CB,union_subset->C2,subset_univ->Dd,mem_insert->Do,Subset.rfl->sR,ncard_eq_toFinset_card->Dq,ncard_sdiff_singleton_of_mem->DB,rangeFactorization->DM
open Set renaming three_lt_ncard_iff->DR,ncard_le_ncard_of_injOn->So,ncard_eq_three->Ex,toFinset_card->EG,two_lt_ncard->E6,ncard_eq_two->E7
open LieModule renaming IsIrreducible->Li,compLieHom->LH,IsIrreducible.mk->Dp,weightSpace_le_genWeightSpace->D7,mem_weightSpace->Ew
open QuotientGroup renaming mk'_surjective->Qs,eq->Qe,eq_one_iff->Qi,ker_mk'->Qm,mk_surjective->QS,mk'->QM
open Equiv renaming swap_apply_of_ne_of_ne->En,swap->Es,Perm->Ep,ext->Ee,ofBijective->Eb,swap_apply_right->Er,swap_apply_left->eL,symm_apply_apply->Ea,addRight->ER,swap_apply_def->Ed,sum_comp->eC,apply_symm_apply->EA
open Classical renaming arbitrary->CA,choose_spec->Cs,choose->cC,byContradiction->Dv
open TensorProduct renaming induction_on->To,congr->Tc,congr_tmul->Tt,rid->TR
open AlternatingMap renaming map_coord_zero->AZ,map_eq_zero_of_eq->AE,map_add_swap->AS,ext->aE,map_update_smul->C1,map_smul_univ->aU
open Units renaming ext->Ue,val_pow_eq_pow_val->Uv,val->UV,val_one->Uo,mk0->Um
open Finite renaming of_surjective->fS,one_lt_card_iff_nontrivial->Fn,of_injective->A6,surjective_of_injective->Bg
open MonoidHom renaming range_comp->Cp,mem_ker->Mk,range_eq_top->MT,ofInjective->DW
open Ideal renaming span->IS,span_singleton_eq_top->iT,mem_span_singleton->A7,Quotient.mk->Im,Quotient.eq_zero_iff_mem->IM,mem_span_singleton'->Dr
open LieSubmodule renaming toSubmodule_injective->AK,toSubmodule->AP,ext->BJ,iSup_toSubmodule->C5
open Finsupp renaming single_apply->Fa,single_eq_same->Bc,sum_apply->CM,smul_apply->Ej
open LieSubalgebra renaming isNonZero_coe_root->Bd,mem_bot->lB,root->Eu
open RootPairing renaming IsIrreducible.eq_top_of_invtSubmodule_reflection->Rr,root_coroot'_eq_pairing->RP,IsReduced.eq_or_eq_neg->Rn,pairing_same->Rs,coroot'->Rc
open MulAction renaming injective->mI,mem_orbit_of_mem_orbit->Ot,stabilizer->BQ,mem_stabilizer_iff->BR,orbit->C6,index_stabilizer->DX
namespace OMA.MO469940

-- The construction and the abelian case share the same binary geometry.
-- The two orbits of quadratic refinements of a symplectic form in dimension six
-- have sizes 28 and 36. Analyze the possible actions with order prime to seven.
section
open Equiv MulAction Set
open scoped Pointwise
lemma pC(A:Type)[Ft A]:
  Nc (Ep A)=(Nc A).factorial:=by
 classical
 let:=Ff A
 simp[NC,Fintype.card_perm]
lemma oD{G X:Type}[Gr G][B7 G X](x:X):
  (C6 G x).ncard∣Nc G:=by
 rw[<-DX]
 exact Subgroup.index_dvd_card _
lemma rD{A:Type}[Ft A](K:Sg (Ep A))(S:Set A)
  (h:∀(g:K) x,g•x∈S↔x∈S):
  Nc K∣S.ncard.factorial*Sᶜ.ncard.factorial:=by
 let r:K→*Ep S×Ep (↥Sᶜ):={
  toFun:=λ g=>(g.val.subtypePerm (h g),
   g.val.subtypePerm (λ x=>not_congr (h g x)))
  map_one':=by
   apply Pe<;>ext<;>rfl
  map_mul':=by
   intro x y
   apply Pe<;>ext<;>rfl}
 have i:Fi r:=by
  intro g k e
  apply Se
  ext x
  by_cases a:x∈S
  ·exact Ca Sv (Ca (λ p=>p.1 (⟨x,a⟩:S)) e)
  ·exact Ca Sv (Ca (λ p=>p.2 (⟨x,a⟩:↥Sᶜ)) e)
 simpa only[Pd,pC,NE] using
  Subgroup.card_dvd_of_injective r i
lemma NX{A:Type}[Ft A](a:Nc A=8)
  (K:Sg (Ep A))(b:¬7∣Nc K)(i:A)(c:C6 K i≠univ):
  Nc K≤1440:=by
 have p:=(SP (by toFinite_tac)).mpr (show(C6 K i).Nonempty from⟨i,mem_orbit_self i⟩)
 have l:=ncard_lt_ncard (ssubset_univ_iff.mpr c)
 rw[ncard_univ,a] at l
 have d:=rD K (C6 K i) (by
  intro g x
  constructor
  ·intro e
   simpa using Ot g⁻¹ e
  ·exact Ot g)
 rw[AU,a] at d
 have f:=CW.mp ((show Np 7 by decide).coprime_iff_not_dvd.mpr b)
 have aux (h:Nc K∣5040):Nc K≤1440:=
  (Nd (by decide:0<720) (f.dvd_of_dvd_mul_right h)).trans (by decide)
 generalize (C6 K i).ncard=m at*
 interval_cases m
 ·exact aux d
 ·exact Nd (by decide:0<1440) d
 ·exact(Nd (by decide:0<720) d).trans (by decide)
 ·exact(Nd (by decide:0<576) d).trans (by decide)
 ·exact(Nd (by decide:0<720) d).trans (by decide)
 ·exact Nd (by decide:0<1440) d
 ·exact aux d
lemma NY{G A:Type}[Gr G][B7 G A]
  [Ft A](r:Nc A=8)(E:¬7∣Nc G)
  (F:Set A)(s:F.ncard=3)
  (ht:∀x∉F,∀y∉F,∃k:G,(∀z∈F,k•z=z)∧k•x=y)
  (i:A)(t:i∈F):
  ∃j,i≠j∧∀g:G,g•i∈F->g•j∈F:=by
 have f:=AU F
 rw[r,s] at f
 obtain⟨x,v⟩:=(SP (by toFinite_tac)).mp (show 0<Fᶜ.ncard by omega)
 let P:=BQ G i
 let S:=C6 P x
 have w:S⊆({i}:Set A)ᶜ:=by
  rintro y ⟨k,rfl⟩ e
  change(k.val:G)•x=i at e
  have eq:=(mI k.val) (e.trans (BR.mp k.property).symm)
  exact v (eq.symm▸t)
 have H:S≠({i}:Set A)ᶜ:=by
  intro e
  have B:S.ncard∣Nc G:=
   (oD (G:=P) x).trans P.card_subgroup_dvd_card
  rw[e,AU,r,Ag] at B
  exact E B
 obtain⟨j,I,a⟩:=(ssubset_iff_of_subset w).mp (ssubset_of_subset_of_ne w H)
 refine⟨j,Ns (show j≠i from I),?_⟩
 intro g b
 by_contra c
 have L:(g⁻¹•F).ncard=3:=by
  rw[show g⁻¹•F=(g⁻¹•·) '' F from rfl,Si F
   (mI _),s]
 have D:=ncard_union_le F (g⁻¹•F)
 have d:=AU (F∪g⁻¹•F)
 obtain⟨u,d⟩:=(SP (by toFinite_tac)).mp (show 0<(F∪g⁻¹•F)ᶜ.ncard by omega)
 have m:u∉F:=λ h=>d (Oi h)
 have n:g•u∉F:=λ h=>
  d (oI (mem_smul_set.mpr ⟨_,h,BE g u⟩))
 obtain⟨k,J,o⟩:=ht x v u m
 obtain⟨l,D,p⟩:=ht _ n _ c
 have K:g⁻¹*l*g*k∈P:=by
  rw[show P=BQ G i from rfl,BR]
  simp only[mul_smul,J i t,D _ b,BE]
 apply a
 refine⟨⟨_,K⟩,?_⟩
 change(g⁻¹*l*g*k)•x=j
 simp only[mul_smul,o,p,BE]
lemma N0{G A:Type}[Gr G][Ft G][B7 G A]
  [IsPretransitive G A](F:Set A)(B:F.ncard=3)
  (D:∀i∈F,∃j,i≠j∧∀g:G,g•i∈F->g•j∈F):
  IsBlock G F:=by
 let S:=λ i:A=>{g:G|g•i∈F}
 have pair (i:A) (d:i∈F):∃j∈F,i≠j∧S i=S j:=by
  obtain⟨j,m,h⟩:=D i d
  have f:j∈F:=by simpa using h 1 (by simpa)
  obtain⟨g,E⟩:=exists_smul_eq G j i
  have e:S i ≃ S j:=(Equiv.mulRight g).subtypeEquiv (by
   intro a
   change a•i∈F↔(a*g)•j∈F
   rw[mul_smul,E])
  exact⟨j,f,m,Sl (λ a=>h a)
   (by rw[<-NE,<-NE,nC e])⟩
 have eq (i:A) (d:i∈F) (j:A) (f:j∈F):S i=S j:=by
  obtain⟨k,H,o,y⟩:=pair i d
  obtain⟨l,I,p,b⟩:=pair j f
  by_contra n
  have r:i≠j:=λ h=>n (Ca S h)
  have s:i≠l:=λ h=>n ((Ca S h).trans b.symm)
  have t:k≠j:=λ h=>n (y.trans (Ca S h))
  have u:k≠l:=λ h=>n (y.trans ((Ca S h).trans b.symm))
  have v:=ncard_le_ncard (show({i,k,j,l}:Set A)⊆F by
   simp only[insert_subset_iff,singleton_subset_iff]
   exact⟨d,H,f,I⟩) (ht:=finite_of_ncard_pos (by omega))
  simp[ncard_insert_of_notMem,o,r,s,t,u,p,B] at v
 rw[isBlock_iff_smul_eq_of_mem]
 intro g a z c
 ext x
 rw[Bo]
 constructor
 ·intro w
  have h:g∈S (g⁻¹•x):=(eq a z _ w)▸(show g∈S a from c)
  simpa[S] using h
 ·intro w
  have h:g⁻¹∈S (g•a):=by simp[S,z]
  rw[eq _ c _ w] at h
  exact h
lemma N1{A:Type}[Ft A](a:Nc A=8)
  (K:Sg (Ep A))(e:¬7∣Nc K):Nc K≤1440:=by
 classical
 let _:=Ff A
 by_contra! b
 have trans:∀i:A,C6 K i=univ:=λ i=>
  by_contra λ s=>b.not_ge (NX a K e i s)
 have:IsPretransitive K A:=⟨λ i j=>mem_orbit_iff.mp (by
  rw[trans]
  exact mem_univ j)⟩
 have f:5∣Nc K:=by
  by_contra f
  have d:=K.card_subgroup_dvd_card
  rw[pC,a] at d
  have g:=CW.mp ((show Np 7 by decide).coprime_iff_not_dvd.mpr e)
  have l:=CW.mp ((show Np 5 by decide).coprime_iff_not_dvd.mpr f)
  have o:=Nd (by decide:0<1152)
   (l.dvd_of_dvd_mul_right (g.dvd_of_dvd_mul_right d))
  omega
 have:Fact (Np 5):=⟨by decide⟩
 obtain⟨c,g⟩:=Ec 5 f
 have p:OO c.val=5:=(orderOf_injective K.subtype BS c).trans g
 have cyc:c.val.IsCycle:=Perm.isCycle_of_prime_order (by rw[p];decide) (by
  have w:=Bn c.val.support
  rw[NC] at a
  omega)
 let F:=(c.val.support:Set A)ᶜ
 have m:F.ncard=3:=by
  unfold F
  rw[AU,a,SF,<-cyc.orderOf,p]
 have ht:∀x∉F,∀y∉F,∃k:K,(∀z∈F,k•z=z)∧k•x=y:=by
  simp only[F,mem_compl_iff,BX,Perm.notMem_support]
  intro x t y u
  obtain⟨n,r⟩:=cyc.exists_pow_eq t u
  refine⟨c^n,?_,?_⟩
  ·intro z v
   clear r
   induction n with
   | zero=>simp
   | succ n ih=>
    rw[PS,mul_smul,ih]
    exact v
  ·simpa only[Subgroup.smul_def,Subgroup.coe_pow,Perm.smul_def] using r
 have o:=N0 (G:=K) F m (NY a e F m ht)
 have d:=o.ncard_dvd_card ((SP (by toFinite_tac)).mp (by omega))
 rw[m,a] at d
 exact(by decide:¬3∣8) d
end
section
open Equiv Set MulAction
open scoped Pointwise
abbrev bI:=ZMod 2
abbrev OC:=bI×bI×bI
abbrev Ph:=OC×OC
lemma bC(a:bI):a=0∨a=1:=by
 revert a
 decide
lemma bT(a:bI):a+a=0:=by
 revert a
 decide
lemma Ka(a b:bI):a+b=0↔a=b:=by
 revert a b
 decide
lemma bo(a:bI):a=1↔a≠0:=by
 revert a
 decide
lemma Kb:Nc OC=8:=by
 simp[OC,bI]
lemma pc:Nc Ph=64:=by
 rw[Pd,Kb]
lemma ot(a:OC):a+a=0:=by
 ext<;>exact bT _
lemma pT(x:Ph):x+x=0:=
 Pe (ot _) (ot _)
lemma Je(x y:Ph):(x+y)+y=x:=by
 rw[AA,pT,Az]
def dO(a b:OC):bI:=a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2
lemma dl(a b c:OC):dO (a+b) c=dO a c+dO b c:=by
 simp only[dO,pA,BK,AM]
 ac_rfl
lemma dr(a b c:OC):dO a (b+c)=dO a b+dO a c:=by
 simp only[dO,pA,BK,ma]
 ac_rfl
lemma dE(a b:OC)(h:∀c,dO a c=dO b c):a=b:=
 Pe (by simpa[dO] using h (1,0,0))
  (Pe (by simpa[dO] using h (0,1,0)) (by simpa[dO] using h (0,0,1)))
lemma ds(a b:OC):dO a b=dO b a:=by
 unfold dO
 rw[mc a.1,mc a.2.1,mc a.2.2]
def form(x y:Ph):bI:=dO x.1 y.2+dO y.1 x.2
lemma fs(x y:Ph):form x y=form y x:=AC _ _
lemma fd(x:Ph):form x x=0:=bT _
lemma G6(x y z:Ph):form (x+y) z=form x z+form y z:=by
 simp only[form,pA,BK,dl,dr]
 ac_rfl
lemma fr(x y z:Ph):form x (y+z)=form x y+form x z:=by
 rw[fs,G6,fs y,fs z]
lemma N2(x:Ph):form 0 x=0:=by
 simp[form,dO]
lemma fe{x y:Ph}(h:∀z,form x z=form y z):x=y:=by
 apply Pe
 ·apply dE
  intro c
  simpa[form,dO] using h (0,c)
 ·apply dE
  intro c
  rw[ds,ds y.2]
  simpa[form,dO] using h (c,0)
lemma dD(f:OC->bI)(d:∀a b,f (a+b)=f a+f b):
  ∃c,∀a,f a=dO c a:=by
 have fz:f 0=0:=by simpa[bT] using d 0 0
 refine⟨(f (1,0,0),f (0,1,0),f (0,0,1)),?_⟩
 rintro⟨a,b,c⟩
 rw[show((a,b,c):OC)=(a,0,0)+(0,b,0)+(0,0,c) by simp,d,d]
 have aux (s:bI->OC) (h:s 0=0) (t:bI):f (s t)=f (s 1)*t:=by
  rcases bC t with rfl|rfl<;>simp[h,fz]
 rw[aux (λ t=>(t,0,0)) rfl a,aux (λ t=>(0,t,0)) rfl b,aux (λ t=>(0,0,t)) rfl c]
 simp[dO]
lemma N3(f:Ph->bI)(d:∀a b,f (a+b)=f a+f b):
  ∃c,∀a,f a=form c a:=by
 obtain⟨u,e⟩:=dD (λ t=>f (0,t)) (by
  intro a b
  simpa using d (0,a) (0,b))
 obtain⟨v,g⟩:=dD (λ t=>f (t,0)) (by
  intro a b
  simpa using d (a,0) (b,0))
 refine⟨(u,v),?_⟩
 rintro⟨a,b⟩
 have h:=d (0,b) (a,0)
 rw[e b,g a,ds v] at h
 simpa[form] using h
def PQ(x:Ph):bI:=dO x.1 x.2
def Mq(x:Ph):bI:=PQ x+form ((1,0,0),(1,0,0)) x
def Hp(q:Ph->bI):Prop:=
 ∀x y,q (x+y)=q x+q y+form x y
lemma Hf:Hp PQ:=by
 intro x y
 simp only[PQ,form,pA,BK,dl,dr]
 ac_rfl
lemma mR:Hp Mq:=by
 intro x y
 rw[Mq,Hf x y,fr]
 unfold Mq
 ac_rfl
lemma H6:{x|PQ x=0}.ncard=36:=by
 rw[<-NE,NC]
 decide+kernel
lemma Jf:{x|Mq x=0}.ncard=28:=by
 rw[<-NE,NC]
 decide+kernel
end
section
open Equiv Set MulAction
open scoped Pointwise
def SY:Sg (Ep Ph) where
 carrier:={g|∀x y,form (g x) (g y)=form x y}
 one_mem':=λ _ _=>rfl
 mul_mem':=by
  intro g h a b x y
  exact(a (h x) (h y)).trans (b x y)
 inv_mem':=by
  intro g a x y
  simpa using(a (g.symm x) (g.symm y)).symm
lemma sf(g:SY)(x y:Ph):
  form (g•x) (g•y)=form x y:=g.property x y
lemma Hq(g:SY)(x y:Ph):g•(x+y)=g•x+g•y:=by
 apply fe
 intro z
 obtain⟨w,rfl⟩:∃w:Ph,g•w=z:=⟨g⁻¹•z,Dx _ _⟩
 rw[sf,G6,G6,sf,sf]
lemma Kd(g:SY):g•(0:Ph)=0:=by
 simpa[pT] using Hq g 0 0
lemma Ke{g h:SY}(e:∀x:Ph,g•x=h•x):g=h:=
 Se (Perm.ext e)
def Sh(u x:Ph):=if form u x=0 then x else x+u
lemma N4(u:Ph):Cj (Sh u):=by
 intro x
 by_cases h:form u x=0
 ·simp[Sh,h]
 ·simp[Sh,fr,fd,h,Je]
def transv(u:Ph):SY:=
 ⟨(N4 u).toPerm _,by
  intro x y
  change form (Sh u x) (Sh u y)=form x y
  have h:=fs x u
  rcases bC (form u x) with a|a<;>rcases bC (form u y) with b|b<;>
   simp only[Sh,a,b,Oz,↓Ri,G6,fr,
    fd,h,Az]
  rw[AA,bT,Az]⟩
lemma TA(u x:Ph):
  transv u•x=if form u x=0 then x else x+u:=rfl
lemma tI(u:Ph):(transv u)⁻¹=transv u:=rfl
def OR(q:Ph->bI):Sg SY:=
 BQ SY {x|q x=0}
lemma bE{a b:bI}(h:a=0↔b=0):a=b:=by
 rcases bC a with c|c<;>rcases bC b with d|d<;>simp_all
lemma Jg(g:SY)(q:Ph->bI):
  g∈OR q↔∀x:Ph,q (g•x)=q x:=by
 rw[OR,mem_stabilizer_set]
 exact⟨λ h x=>bE (h x),λ h x=>by simp[h]⟩
lemma TO{q:Ph->bI}(a:Hp q){u:Ph}(b:q u=1):
  transv u∈OR q:=by
 rw[Jg]
 intro x
 rw[TA]
 split
 ·rfl
 ·rename_i h
  rw[a,b,fs,(bo _).mpr h,AA,bT,Az]
lemma ts{q:Ph->bI}(a:Hp q)
  {u:Ph}(b:q u=0)(x:Ph):q (transv u•x)=q x+form u x:=by
 rw[TA]
 split
 ·rename_i h
  rw[h,Az]
 ·rw[a,b,fs,Az]
lemma qs{q:Ph->bI}(a:Hp q)
  (d:{x|q x=0}.ncard≠32)(g:SY):
  ∃t:Ph,q t=0∧∀x,q (g•x)=q x+form t x:=by
 obtain⟨t,ht⟩:=N3 (λ x=>q (g•x)+q x) (by
  intro x y
  rw[Hq,a,a x y,sf,ET,bT,Az]
  ac_rfl)
 have c (x:Ph):q (g•x)=q x+form t x:=by
  rw[<-ht,AC (q (g•x)),<-AA,bT,Za]
 refine⟨t,?_,c⟩
 by_contra n
 let S:={x|q x=0}
 let e:Ep Ph:=(ER t).trans g.val
 have m (x:Ph):x∈Sᶜ↔e x∈S:=by
  change q x≠0↔q (g•(x+t))=0
  rw[c,a,fr,fd,Az,fs t,
   AA,bT,Az,Ka,(bo _).mpr n,bo]
 have b:=nC (show ↥Sᶜ ≃ S from e.subtypeEquiv m)
 rw[NE,NE,AU,pc] at b
 exact d (show S.ncard=32 by omega)
lemma QI{q:Ph->bI}(b:Hp q)
  (c:{x|q x=0}.ncard≠32):
  (OR q).index={x|q x=0}.ncard:=by
 rw[OR,DX]
 symm
 refine ncard_congr (λ t _=>{x|q x+form t x=0}) ?_ ?_ ?_
 ·intro t ht
  use transv t
  ext x
  rw[Bo,tI]
  simp only[A1,ts b (show q t=0 from ht)]
 ·intro s t _ _ e
  apply fe
  intro x
  apply BN (a:=q x)
  apply bE
  exact Set.ext_iff.mp e x
 ·rintro _ ⟨g,rfl⟩
  obtain⟨t,ht,e⟩:=qs b c g⁻¹
  refine⟨t,ht,?_⟩
  ext x
  simp only[Bo,A1,e]
lemma N5:(OR PQ).index=36:=
 (QI Hf (by rw[H6];decide)).trans H6
lemma N6:(OR Mq).index=28:=
 (QI mR (by rw[Jf];decide)).trans Jf
end
section
open Equiv Set MulAction
open scoped Pointwise
def vertex:Fin 8->Ph:=
 ![((0,0,0),(0,0,0)),
  ((1,0,0),(1,0,0)),
  ((1,1,0),(0,1,0)),
  ((0,1,1),(1,1,0)),
  ((1,1,1),(0,0,1)),
  ((0,0,1),(1,0,1)),
  ((1,0,1),(0,1,1)),
  ((0,1,0),(1,1,1))]
def eD(i j:Fin 8):Ph:=vertex i+vertex j
lemma ed(i:Fin 8):eD i i=0:=pT _
lemma GH(i j:Fin 8):eD i j=eD j i:=AC _ _
lemma eS(i j k:Fin 8):eD i j+eD i k=eD j k:=by
 unfold eD
 rw[ET,pT,Za]
lemma eQ(i j:Fin 8):PQ (eD i j)=1↔i≠j:=by
 revert i j
 decide+kernel
lemma eN{i j:Fin 8}(h:i≠j):eD i j≠0:=by
 have a:=(eQ i j).mpr h
 intro e
 rw[e] at a
 exact(by decide:PQ 0≠1) a
lemma Jh(i:Fin 8):Fi (eD i):=by
 intro j k h
 by_contra n
 exact eN n (by rw[<-eS i j k,h,pT])
lemma eT(v:Ph)(h:∀i,form v (eD 0 i)=0):v=0:=by
 revert v
 decide+kernel
lemma N7{g h:SY}(a:∀i j,g•eD i j=h•eD i j):g=h:=by
 apply Ke
 intro x
 have z:g⁻¹•(h•x)+x=0:=by
  apply eT
  intro i
  rw[G6,<-sf g (g⁻¹•(h•x)),Dx,a,sf,bT]
 have e:g⁻¹•(h•x)=x:=
  ac (z.trans (pT x).symm)
 rw[<-e,Dx,e]
lemma Kf{i j:Fin 8}(c:i≠j)(k:Fin 8):
  transv (eD i j)•eD i k=eD j (swap i j k):=by
 by_cases a:k=i
 ·subst k
  rw[swap_apply_left,ed,ed,Kd]
 by_cases b:k=j
 ·subst k
  rw[TA,fd,IP rfl,swap_apply_right,GH j]
 have d:form (eD i j) (eD i k)=1:=by
  have q:=Hf (eD i j) (eD i k)
  rw[eS,(eQ _ _).mpr (Ns b),(eQ _ _).mpr c,
   (eQ _ _).mpr (Ns a),bT,Za] at q
  exact q.symm
 rw[TA,d,IN Oz,En a b,eS,
  GH k]
lemma tE{i j:Fin 8}(h:i≠j)(k l:Fin 8):
  transv (eD i j)•eD k l=eD (swap i j k) (swap i j l):=by
 rw[<-eS i k l,Hq,Kf h,Kf h,eS]
lemma em{i j k l:Fin 8}(a:i≠j)(b:k≠l)
  (h:PQ (eD i j+eD k l)=1):i=k∨i=l∨j=k∨j=l:=by
 by_contra! n
 obtain⟨c,d,e,f⟩:=n
 have ht:=tE a k l
 rw[En c.symm e.symm,En d.symm f.symm,
  TA] at ht
 rw[Hf,(eQ _ _).mpr a,(eQ _ _).mpr b,bT,Za] at h
 rw[h,IN Oz] at ht
 exact eN a (BN (ht.trans (Az _).symm))
lemma ff(i j k l:Fin 8):
  ∃m:Fin 8,m≠i∧m≠j∧m≠k∧m≠l:=by
 let S:Set (Fin 8):={i,j,k,l}
 have h:S.ncard≤4:=by
  have c:=Ak i ({j,k,l}:Set (Fin 8))
  have d:=Ak j ({k,l}:Set (Fin 8))
  have a:=Ak k ({l}:Set (Fin 8))
  rw[Ag] at a
  unfold S
  omega
 obtain⟨m,b⟩:=(SP (by toFinite_tac)).mp (show 0<Sᶜ.ncard by
  rw[AU,nF];omega)
 exact⟨m,by simpa[S] using b⟩
lemma H7{i j k l:Fin 8}(n:i≠j)
  (f:eD i j=eD k l):i=k∨i=l:=by
 by_contra! e
 obtain⟨m,a,b,c,d⟩:=ff i j k l
 have ht:=tE a.symm k l
 rw[En e.1.symm c.symm,En e.2.symm d.symm,
  <-f,tE a.symm,swap_apply_left,En n.symm b.symm,
  GH m,GH i] at ht
 exact a (Jh j ht)
lemma Ji{v:Ph}(g:PQ v=1):
  ∃i j,i≠j∧v=eD i j:=by
 let A:={p:Fin 8×Fin 8|p.1<p.2}
 let f:=λ p:Fin 8×Fin 8=>eD p.1 p.2
 have b:InjOn f A:=by
  rintro⟨i,j⟩ (a:i<j) ⟨k,l⟩ (c:k<l) (e:eD i j=eD k l)
  rcases H7 a.ne e with h|h
  ·subst k
   rw[Jh i e]
  ·have o:=H7 c.ne e.symm
   omega
 have m:A.ncard=28:=by
  unfold A
  rw[<-NE,NC]
  decide+kernel
 have s:f '' A⊆{x|PQ x=0}ᶜ:=by
  rintro _ ⟨⟨i,j⟩,(a:i<j),rfl⟩
  exact(bo _).mp ((eQ i j).mpr a.ne)
 have d:=Sl s (by
  rw[AU,pc,H6,b.ncard_image,m])
 have n:v∈f '' A:=d.symm▸(show v∈{x|PQ x=0}ᶜ from(bo _).mp g)
 obtain⟨⟨i,j⟩,(a:i<j),rfl⟩:=n
 exact⟨i,j,a.ne,rfl⟩
end
section
open Equiv Set MulAction
open scoped Pointwise
def ca(g:SY)(p:Ep (Fin 8)):Prop:=
 ∀i j,g•eD i j=eD (p i) (p j)
lemma cu{g h:SY}{p:Ep (Fin 8)}
  (a:ca g p)(b:ca h p):g=h:=
 N7 λ i j=>(a i j).trans (b i j).symm
lemma lU{g:SY}{p r:Ep (Fin 8)}
  (c:ca g p)(d:ca g r):p=r:=by
 apply Perm.ext
 intro i
 by_contra e
 obtain⟨j,f,_,_,_⟩:=ff i i i i
 obtain⟨k,a,b,_,_⟩:=ff i j i j
 have aux (t:Fin 8) (h:t≠i):p i=r t:=
  (H7 (p.injective.ne h.symm) ((c i t).symm.trans (d i t))).resolve_left e
 exact b (r.injective ((aux k a).symm.trans (aux j f)))
lemma Kg(Y:Sg SY)(y:∀t,transv t∈Y)(p:Ep (Fin 8)):
  ∃g:SY,g∈Y∧g∈OR PQ∧ca g p:=by
 induction p using Perm.swap_induction_on with
 | one=>exact⟨1,Y.one_mem,(OR PQ).one_mem,λ _ _=>rfl⟩
 | swap_mul p i j a ih=>
  obtain⟨g,b,q,e⟩:=ih
  refine⟨transv (eD i j)*g,Y.mul_mem (y _) b,(OR PQ).mul_mem
   (TO Hf ((eQ i j).mpr a)) q,?_⟩
  intro k l
  rw[mul_smul,e k l,tE a]
  rfl
lemma mT{x y:Ph}(f:PQ x=1)(g:PQ y=1)
  (s:PQ (x+y)=1):
  ∃a b c,x=eD a b∧y=eD a c:=by
 obtain⟨i,j,d,rfl⟩:=Ji f
 obtain⟨k,l,e,rfl⟩:=Ji g
 rcases em d e s with rfl|rfl|rfl|rfl
 ·exact⟨_,_,_,rfl,rfl⟩
 ·exact⟨_,_,_,rfl,GH _ _⟩
 ·exact⟨_,_,_,GH _ _,rfl⟩
 ·exact⟨_,_,_,GH _ _,GH _ _⟩
lemma N8{a b c:Fin 8}(g:a≠b)(e:a≠c)(f:b≠c)
  {v:Ph}(l:PQ v=1)
  (m:PQ (eD a b+v)=1)(k:PQ (eD a c+v)=1)
  (n:v≠eD b c):∃j,v=eD a j:=by
 obtain⟨i,j,d,rfl⟩:=Ji l
 rcases em g d m with h|h|h|h
 ·exact⟨j,by rw[h]⟩
 ·exact⟨i,by rw[h,GH]⟩
 ·subst i
  rcases em e d k with h|h|h|h
  ·contradiction
  ·exact⟨b,by rw[h,GH]⟩
  ·exact(f h.symm).elim
  ·exact(n (by rw[h])).elim
 ·subst j
  rcases em e d k with h|h|h|h
  ·exact⟨b,by rw[h]⟩
  ·contradiction
  ·exact(n (by rw[h,GH])).elim
  ·exact(f h.symm).elim
lemma Kh(g:SY)(u:g∈OR PQ):
  ∃p,ca g p:=by
 have q (i j:Fin 8) (h:i≠j):PQ (g•eD i j)=1:=
  ((Jg g PQ).mp u _).trans ((eQ _ _).mpr h)
 have s (i j:Fin 8) (h:i≠j):PQ (g•eD 0 i+g•eD 0 j)=1:=by
  rw[<-Hq,eS]
  exact q _ _ h
 obtain⟨a,b,c,l,m⟩:=mT (q 0 1 (by decide)) (q 0 2 (by decide))
  (s 1 2 (by decide))
 have n:=(eQ a b).mp (l▸q 0 1 (by decide))
 have o:=(eQ a c).mp (m▸q 0 2 (by decide))
 have t:g•eD 1 2=eD b c:=by
  rw[<-eS 0 1 2,Hq,l,m,eS]
 have r:=(eQ b c).mp (t▸q 1 2 (by decide))
 have d:∀i,∃j,g•eD 0 i=eD a j:=by
  intro i
  by_cases e:i=0
  ·exact⟨a,by rw[e,ed,Kd,ed]⟩
  by_cases f:i=1
  ·exact⟨b,f.symm▸l⟩
  by_cases k:i=2
  ·exact⟨c,k.symm▸m⟩
  apply N8 n o r (q _ _ (Ns e))
  ·rw[<-l];exact s _ _ (Ns f)
  ·rw[<-m];exact s _ _ (Ns k)
  ·rw[<-t]
   intro h
   have v:=H7 (Ns e) (mI g h)
   omega
 choose p d using d
 have e:Fi p:=by
  intro i j h
  apply Jh 0
  apply mI g
  exact(d i).trans ((Ca (eD a) h).trans (d j).symm)
 refine⟨Eb p ⟨e,Bg e⟩,?_⟩
 intro i j
 rw[<-eS 0 i j,Hq,d,d,eS]
 rfl
lemma Ki:
  ∃f:Ep (Fin 8)→*SY,Fi f∧f.range=OR PQ:=by
 choose F _ht q e using Kg ⊤ (λ _=>Subgroup.mem_top _)
 let f:Ep (Fin 8)→*SY:={
  toFun:=F
  map_one':=cu (e 1) (λ _ _=>rfl)
  map_mul':=by
   intro p r
   apply cu (e (p*r))
   intro i j
   rw[mul_smul,e r i j,e p]
   rfl}
 refine⟨f,?_,?_⟩
 ·intro p r h
  apply lU (e p)
  change F p=F r at h
  rw[h]
  exact e r
 ·ext g
  constructor
  ·rintro⟨p,rfl⟩
   exact q p
  ·intro a
   obtain⟨p,b⟩:=Kh g a
   exact⟨p,cu (e p) b⟩
lemma N9(Y:Sg SY)(y:∀t,transv t∈Y)(g:SY):g∈Y:=by
 obtain⟨t,ht,e⟩:=qs Hf (by rw[H6];decide) g
 have h:g*transv t∈OR PQ:=by
  rw[Jg]
  intro x
  rw[mul_smul,e,<-ts Hf ht (transv t•x)]
  nth_rw 1 [<-tI t]
  rw[BE]
 obtain⟨p,c⟩:=Kh _ h
 obtain⟨v,b,_,a⟩:=Kg Y y p
 rw[cu a c] at b
 exact(Y.mul_mem_cancel_right (y t)).mp b
lemma Kj:Nc SY=1451520:=by
 obtain⟨f,a,e⟩:=Ki
 have l:Nc (OR PQ)=40320:=by
  rw[<-e,<-Subgroup.index_ker f,f.ker_eq_bot a,
   Subgroup.index_bot,pC,nF]
  decide
 rw[<-(OR PQ).index_mul_card,N5,l]
lemma Og:Nc (OR Mq)=51840:=by
 have h:=(OR Mq).index_mul_card
 rw[Kj,N6] at h
 omega
lemma symp_bound(H:Sg SY)(a:¬7∣Nc H):
  Nc H≤51840:=by
 obtain⟨f,c,_⟩:=Ki
 let K:=H.comap f
 have k:Nc K∣Nc H:=by
  rw[<-Subgroup.card_map_of_injective c]
  exact Subgroup.card_dvd_of_le (Subgroup.map_comap_le _ _)
 have d:=N1 (nF 8) K (λ h=>a (h.trans k))
 have i:K.index≤H.index:=by
  rw[show K=H.comap f from rfl,Subgroup.index_comap,<-H.relIndex_top_right]
  apply Subgroup.relIndex_le_of_le_right DJ
  rw[H.relIndex_top_right]
  exact Subgroup.index_ne_zero_of_finite
 have e:=K.index_mul_card
 rw[pC,nF,show Nat.factorial 8=40320 by decide] at e
 have b:28≤H.index:=by
  have:=Nm i d
  omega
 have g:=H.index_mul_card
 rw[Kj] at g
 have:=nR (Nc H) b
 omega
end
section
open Equiv Set MulAction
open scoped Pointwise
def G7(x:Ph):={u:Ph|form u x=0}
lemma Kk{x:Ph}(a:x≠0):(G7 x).ncard≤32:=by
 have:∃w,form w x≠0:=by
  by_contra! n
  exact a (fe λ z=>by rw[fs x,n,N2])
 obtain⟨w,b⟩:=this
 have h:(G7 x).ncard≤(G7 x)ᶜ.ncard:=by
  apply So (·+w) _ (ER w).injective.injOn
  intro u c
  change form (u+w) x≠0
  rw[G6,show form u x=0 from c,Za]
  exact b
 have s:=ncard_add_ncard_compl (G7 x)
 rw[pc] at s
 omega
def Gh:={u|Mq u=1}
lemma Oj{x:Ph}(a:x∈Gh):x≠0:=by
 intro e
 subst x
 exact(by decide:Mq 0≠1) a
lemma HF:Gh.ncard=36:=by
 have e:Gh={x|Mq x=0}ᶜ:=Set.ext λ x=>bo _
 rw[e,AU,pc,Jf]
lemma Kl{x:Ph}(a:x∈Gh):
  20≤(Gh \ G7 x).ncard:=by
 let P:=G7 x
 let T:=Gh∩P
 have m:T.ncard≤(P \ T).ncard:=by
  apply So (·+x) _ (ER x).injective.injOn
  rintro u ⟨b,p⟩
  change form u x=0 at p
  refine⟨show form (u+x) x=0 by rw[G6,p,fd,Za],?_⟩
  intro h
  have v:Mq (u+x)=1:=h.1
  rw[mR,show Mq u=1 from b,show Mq x=1 from a,
   bT,p,Za] at v
  exact ZO v
 rw[ncard_sdiff (show T⊆P from inter_subset_right)] at m
 have p:P.ncard≤32:=Kk (Oj a)
 have ht:T.ncard+(Gh \ P).ncard=36:=
  (ncard_inter_add_ncard_sdiff_eq_ncard _ _).trans HF
 change 20≤(Gh \ P).ncard
 omega
lemma Ok{x y:Ph}(c:x∈Gh)(d:y∈Gh):
  ∃z∈Gh,form z x≠0∧form z y≠0:=by
 let S:=Gh \ G7 x
 let T:=Gh \ G7 y
 have h:=ncard_union_add_ncard_inter S T
 have u:(S∪T).ncard≤36:=
  (ncard_le_ncard (union_subset sdiff_subset sdiff_subset)).trans HF.le
 have e:20≤S.ncard:=Kl c
 have f:20≤T.ncard:=Kl d
 obtain⟨z,b,a⟩:=(SP (by toFinite_tac)).mp (show 0<(S∩T).ncard by omega)
 exact⟨z,b.1,b.2,a.2⟩
lemma Oq(K:Set Ph)(k:∀u∈K,∀v∈K,u+v∈K)
  (m:∀g∈OR Mq,∀u∈K,g•u∈K):
  (∀u∈K,u=0)∨∀u,u∈K:=by
 by_cases h:∀u∈K,u=0
 ·exact Oi h
 right
 push Not at h
 obtain⟨x,o,n⟩:=h
 have step (u v:Ph) (l:u∈K) (a:v∈Gh) (p:form v u≠0):v∈K:=by
  have d:=m (transv v) (TO mR a) u l
  rw[TA,IN p] at d
  have b:=k _ d u l
  rwa[AC u v,Je] at b
 obtain⟨y,d,e⟩:=sdiff_nonempty_of_ncard_lt_ncard
  ((Kk n).trans_lt (show 32<Gh.ncard by rw[HF];decide))
 have f:=step x y o d e
 have sub:Gh⊆K:=by
  intro v a
  obtain⟨z,b,i,j⟩:=Ok d a
  exact step z v (step y z f b i) a (by rw[fs];exact j)
 intro u
 have c:((·+u) '' Gh).ncard=36:=
  (Si _ (ER u).injective).trans HF
 obtain⟨_,a,w,r,rfl⟩:=nonempty_inter_of_lt_ncard_add_ncard
  (show Nc Ph<Gh.ncard+((·+u) '' Gh).ncard by
   rw[pc,HF,c];decide)
 have b:=k _ (sub a) _ (sub r)
 change(w+u)+w∈K at b
 rwa[AC w u,Je] at b
end

-- Lower bound. On functions of three bits, translations and sign changes
-- give 64 independent operators. Lifts of transvections realize the orthogonal
-- action of minus type. Restrict determinants to make the group finite.
section
variable{dim:ℕ}
open OMA.S_mo_469940
open Submodule Module
abbrev Vd(n:ℕ):=Fin n->C
abbrev lD(n:ℕ):=Vd n ≃ₗ[C] Vd n
abbrev MD(n:ℕ):=Vd n→ₗ[C] Vd n
abbrev sD(n:ℕ):=Sm C (Vd n)
abbrev Fh:=lD 8
abbrev HG:=MD 8
lemma VD(n:ℕ):Fr C (Vd n)=n:=by
 rw[Cd,FF]
def sign2(t:bI):C:=if t=0 then 1 else -1
lemma GR:sign2 0=1:=by simp[sign2]
lemma HH:sign2 1=-1:=by simp[sign2]
lemma HI(a b:bI):sign2 (a+b)=sign2 a*sign2 b:=by
 rcases bC a with rfl|rfl<;>rcases bC b with rfl|rfl<;>
  simp[bT,GR,HH]
lemma HJ(a:bI):sign2 a*sign2 a=1:=by
 rw[<-HI,bT,GR]
lemma HK:Fi sign2:=by
 intro a b
 rcases bC a with rfl|rfl<;>rcases bC b with rfl|rfl<;>
  norm_num[GR,HH]
lemma vD:Fr C V=8:=by
 rw[Cd,FF]
lemma mD:Fr C HG=64:=by
 rw[BT,vD]
lemma lN[NZ dim](g:(lD dim)):g.toLinearMap≠(0:(MD dim)):=by
 obtain⟨v,a⟩:=EN (0:(Vd dim))
 intro h
 exact a (g.injective (by rw[Mz];exact DFunLike.congr_fun h v))
lemma SW{M I J:Type}[AG M][Mo C M][Ft I]
  (A:J->M→ₗ[C] M)(v:I->M)(w:I->J->C)
  (e:∀i j,A j (v i)=w i j•v i)
  (u:M)(g:u≠0)(a:J->C)(l:∀j,A j u=a j•u)
  (S:Set I)(m:u∈Al C (v '' S)):∃i∈S,∀j,a j=w i j:=by
 classical
 by_contra! h
 have sep (s:fI I) (b:(s:Set I)⊆S):
   ∃T:M→ₗ[C] M,T u≠0∧∀i∈s,T (v i)=0:=by
  induction s using FO with
  | empty=>exact⟨lI,g,by simp⟩
  | @insert i s _ ih=>
   obtain⟨T,d,n⟩:=ih (λ k c=>b (Finset.mem_insert_of_mem c))
   obtain⟨j,o⟩:=h i (b (Finset.mem_insert_self _ _))
   let B:=A j-w i j•lI
   refine⟨T.comp B,?_,?_⟩
   ·have f:B u=(a j-w i j)•u:=by
     simp[B,l,AJ]
    rw[Ay,f,Ms]
    exact smul_ne_zero (sZ.mpr o) d
   ·intro k c
    rw[Ay]
    have f:B (v k)=(w k j-w i j)•v k:=by
     simp[B,e,AJ]
    rw[f,Ms]
    rcases AW.mp c with rfl|c
    ·simp
    ·rw[n k c,SZ]
 let _:=Ff I
 obtain⟨T,d,ht⟩:=sep S.toFinset (by simp)
 have p:Al C (v '' S)≤lK T:=by
  rw[Aj]
  rintro _ ⟨i,r,rfl⟩
  exact LK.mpr (ht i (by simpa))
 exact d (LK.mp (p m))
lemma wL{M I J:Type}[AG M][Mo C M][Ft I]
  (A:J->M→ₗ[C] M)(v:I->M)(w:I->J->C)
  (e:∀i j,A j (v i)=w i j•v i)(nz:∀i,v i≠0)
  (inj:Fi w):LI C v:=by
 rw[lS]
 intro i a
 obtain⟨k,b,c⟩:=SW A v w e (v i) (nz i) (w i) (e i) _ a
 exact b.2 (inj (funext c)).symm
def cR(P:Ph->Fh):Prop:=
 ∀x y v,P x (P y v)=sign2 (form x y)•P y (P x v)
lemma cW(g h:(lD dim))(c:C)(a:∀v,g (h v)=c•h (g v)):
  g.conj.toLinearMap h.toLinearMap=c•h.toLinearMap:=by
 apply lE
 intro v
 change g (h (g.symm v))=c•h v
 rw[a,g.apply_symm_apply]
lemma Ou:Fi (λ x y=>sign2 (form y x)):=by
 intro x y h
 apply fe
 intro z
 rw[fs x,fs y]
 exact HK (Cf h z)
lemma Km{P:Ph->Fh}(p:cR P):
  LI C (λ i=>(P i).toLinearMap):=
 wL (λ j=>(P j).conj.toLinearMap) _ _
  (λ i j=>cW _ _ _ (p j i)) (λ _=>lN _) Ou
lemma Jj{P:Ph->Fh}(p:cR P):
  Al C (Sr λ i=>(P i).toLinearMap)=⊤:=
 (Km p).span_eq_top_of_card_eq_finrank (by
  rw[<-NC,pc,mD])
lemma Kn{P:Ph->Fh}(p:cR P)(g:Fh)
  (b:∀i v,P i (g v)=g (P i v)):∃c:C,∀v,g v=c•v:=by
 have h:g.toLinearMap∈Set.center (mE C V):=by
  rw[Semigroup.mem_center_iff]
  intro A
  have m:A∈Al C (Sr λ i=>(P i).toLinearMap):=by
   rw[Jj p]
   exact St
  induction m using SI with
  | mem B d=>
   obtain⟨i,rfl⟩:=d
   exact lE (b i)
  | zero=>rw[zero_mul,mul_zero]
  | add B C' _ _ a e=>rw[AM,ma,a,e]
  | smul c B _ a=>rw[Sa,Mc,a]
 obtain⟨c,j,f⟩:=Module.End.mem_center_iff.mp h
 exact⟨c,λ v=>DFunLike.congr_fun f v⟩
lemma Kp{P:Ph->Fh}(p:cR P)(W:Sm C V)
  (d:∀i,W.map (P i).toLinearMap≤W):W=⊥∨W=⊤:=by
 by_cases h:W=⊥
 ·exact Oi h
 right
 obtain⟨v,e,n⟩:=SB h
 have f (A:HG):A v∈W:=by
  have m:A∈Al C (Sr λ i=>(P i).toLinearMap):=by
   rw[Jj p]
   exact St
  induction m using SI with
  | mem B g=>
   obtain⟨i,rfl⟩:=g
   exact d i ⟨v,e,rfl⟩
  | zero=>exact W.zero_mem
  | add B C' _ _ a j=>exact W.add_mem a j
  | smul c B _ a=>exact W.smul_mem c a
 obtain⟨i,k⟩:∃i,v i≠0:=by
  by_contra! l
  exact n (funext l)
 apply Tu
 intro w _
 have b:=f ((Lp i:V→ₗ[C] C).smulRight ((v i)⁻¹•w))
 change v i•(v i)⁻¹•w∈W at b
 rwa[BG k] at b
end
section
variable{dim:ℕ}
open OMA.S_mo_469940
open Submodule Module
def PR(g h:(lD dim)):Prop:=∃c:C,∀v,g v=c•h v
lemma Gp(g:(lD dim)):PR g g:=⟨1,by simp⟩
lemma pn[NZ dim]{g h:(lD dim)}{c:C}(e:∀v,g v=c•h v):c≠0:=by
 intro a
 apply lN g
 apply lE
 intro v
 change g v=0
 rw[e,a,Zs]
lemma ps[NZ dim]{g h:(lD dim)}(e:PR g h):PR h g:=by
 obtain⟨c,a⟩:=e
 exact⟨c⁻¹,λ v=>by rw[a,iS (pn a)]⟩
lemma PT{g h k:(lD dim)}(e:PR g h)(f:PR h k):
  PR g k:=by
 obtain⟨a,c⟩:=e
 obtain⟨b,d⟩:=f
 exact⟨a*b,λ v=>by rw[c,d,mul_smul]⟩
lemma pm{g h k l:(lD dim)}(e:PR g h)(f:PR k l):
  PR (g*k) (h*l):=by
 obtain⟨a,c⟩:=e
 obtain⟨b,d⟩:=f
 exact⟨a*b,λ v=>by rw[LA,LA,c,
  d,Ms,mul_smul]⟩
lemma Jk{g h k:(lD dim)}(e:PR (g*k) (h*k)):PR g h:=by
 simpa using pm e (Gp k⁻¹)
lemma Hg{g:(lD dim)}(e:PR g 1)(h:(lD dim)):h*g=g*h:=by
 obtain⟨c,a⟩:=e
 ext v:1
 change h (g v)=g (h v)
 simp[a]
lemma pD{P:Ph->Fh}(p:cR P){x y:Ph}
  (h:PR (P x) (P y)):x=y:=by
 by_contra n
 obtain⟨c,e⟩:=h
 apply lS.mp (Km p) x
 have m:(P y).toLinearMap∈Al C
   ((λ i=>(P i).toLinearMap) '' (SU \ {x})):=
  Ss ⟨y,⟨Set.mem_univ _,Ns n⟩,rfl⟩
 rw[show(P x).toLinearMap=c•(P y).toLinearMap from lE e]
 exact D8 _ c m
lemma Oy{P:Ph->Fh}(p:cR P)(g:Fh)
  (e:∀i,PR (P i*g) (g*P i)):
  ∃t,PR g (P t):=by
 choose a d using e
 have s:g.toLinearMap∈Al C ((λ i=>(P i).toLinearMap) '' SU):=by
  rw[Set.image_univ,Jj p]
  exact St
 obtain⟨t,_,ht⟩:=SW (λ j=>(P j).conj.toLinearMap)
  (λ i=>(P i).toLinearMap) (λ i j=>sign2 (form j i))
  (λ i j=>cW _ _ _ (p j i)) g.toLinearMap (lN g) a
  (λ i=>cW (P i) g _ (d i)) _ s
 have f (i:Ph) (v:V):P i (g v)=sign2 (form i t)•g (P i v):=by
  rw[<-ht i]
  exact d i v
 have invP (v:V):(P t)⁻¹ (P t v)=v:=(P t).symm_apply_apply v
 have b (i:Ph) (v:V):P i ((g*(P t)⁻¹) v)=(g*(P t)⁻¹) (P i v):=by
  obtain⟨w,rfl⟩:=(P t).surjective v
  rw[LA,LA,invP,f,
   p i t,Ms,Ms,invP]
 obtain⟨c,b⟩:=Kn p _ b
 exact⟨t,c,λ v=>by simpa only[LA,invP] using b (P t v)⟩
def iM(P:Ph->Fh)(g:Fh)(s:SY):Prop:=
 ∀x,PR (P (s•x)*g) (g*P x)
lemma im{P:Ph->Fh}{g h:Fh}{s t:SY}
  (a:iM P g s)(b:iM P h t):iM P (g*h) (s*t):=by
 intro x
 rw[mul_smul,<-MA,MA g h]
 apply PT (pm (a (t•x)) (Gp h))
 rw[MA]
 exact pm (Gp _) (b x)
lemma ii{P:Ph->Fh}{g:Fh}{s:SY}(a:iM P g s):
  iM P g⁻¹ s⁻¹:=by
 intro x
 have h:=pm (Gp g⁻¹) (pm (ps (a (s⁻¹•x))) (Gp g⁻¹))
 simpa[MA] using h
lemma iU{P:Ph->Fh}(p:cR P){g:Fh}{s t:SY}
  (a:iM P g s)(b:iM P g t):s=t:=
 Ke λ x=>pD p (Jk (PT (a x) (ps (b x))))
end
section
open OMA.S_mo_469940
def FX:OC ≃ Fin 8:=
 Fe (by rw[<-NC,Kb,FF])
def Fv(x:Ph):Fh where
 toFun v i:=sign2 (dO (FX.symm i) x.2)*v (FX (FX.symm i+x.1))
 invFun v i:=sign2 (dO (FX.symm i+x.1) x.2)*v (FX (FX.symm i+x.1))
 left_inv v:=by
  funext i
  simp only[Ea,AA,ot,Az,
   <-MA,HJ,Om,EA]
 right_inv v:=by
  funext i
  simp only[Ea,AA,ot,Az,
   <-MA,HJ,Om,EA]
 map_add' v w:=by
  funext i
  simp only[PA,ma]
 map_smul' c v:=by
  funext i
  simp only[Dy,Ra,SM]
  ring
lemma H8(x:Ph)(v:V)(i:OC):
  Fv x v (FX i)=sign2 (dO i x.2)*v (FX (i+x.1)):=by
 change sign2 (dO (FX.symm (FX i)) x.2)*v (FX (FX.symm (FX i)+x.1))=_
 rw[Ea]
lemma pO:Fv 0=1:=by
 apply Et
 intro v
 funext i
 obtain⟨i,rfl⟩:=FX.surjective i
 rw[H8]
 simp[dO,GR]
lemma HL(x y:Ph)(v:V):
  Fv x (Fv y v)=sign2 (dO x.1 y.2)•Fv (x+y) v:=by
 funext i
 obtain⟨i,rfl⟩:=FX.surjective i
 rw[H8,H8,Dy,H8,SM,pA,
  BK,dl,dr,HI,HI,AA]
 ring
lemma pP(x y:Ph):
  PR (Fv x*Fv y) (Fv (x+y)):=
 ⟨_,λ v=>HL x y v⟩
lemma GS:cR Fv:=by
 intro x y v
 rw[HL,HL,AC y x,SS,form,HI,MA,HJ,mO]
lemma Jl(x:Ph)(v:V):
  Fv x (Fv x v)=sign2 (PQ x)•v:=by
 rw[HL,pT,pO]
 rfl
lemma pp(x:Ph):Fv x^8=1:=by
 have h:Fv x^4=1:=by
  apply Et
  intro v
  rw[show 4=2+2 by rfl,B8,Pt,LA,LA,
   LA,Jl,Jl,SS,HJ,one_smul]
  rfl
 change Fv x^(4+4)=1
 rw[B8,h,Om]
lemma Jm(x:Ph):iM Fv (Fv x) 1:=by
 intro y
 rw[one_smul]
 exact⟨_,GS y x⟩
end
section
open OMA.S_mo_469940
def TW(t:Ph):C:=
 if PQ t=0 then cI else 1
lemma OA(t:Ph):TW t*TW t*sign2 (PQ t)=-1:=by
 rcases bC (PQ t) with h|h<;>simp[TW,h,GR,HH]
def SK(t:Ph):HG:=TW t•(Fv t).toLinearMap
lemma HM(t:Ph)(v:V):SK t v=TW t•Fv t v:=rfl
lemma Jn(t:Ph)(v:V):SK t (SK t v)=-v:=by
 rw[HM,HM,Ms,Jl,SS,SS,
  OA,nS]
lemma Kq(t x:Ph)(v:V):
  SK t (Fv x v)=sign2 (form t x)•Fv x (SK t v):=by
 rw[HM,HM,GS,Ms,smul_comm]
def Hi:C:=(1+cI)/2
lemma OG:Hi*Hi+Hi*Hi=cI:=by
 unfold Hi
 linear_combination (1/2:C)*Complex.I_mul_I
def RO(t:Ph):HG:=Hi•(lI+SK t)
lemma ra(t:Ph)(v:V):RO t v=Hi•(v+SK t v):=rfl
lemma rS(t:Ph)(v:V):
  RO t (RO t v)=cI•SK t v:=by
 rw[ra,ra,Ms,mA,Jn,<-sa,SS,
  show v+SK t v+(SK t v+-v)=SK t v+SK t v by abel,
  sa,<-aS,OG]
lemma Rf(t:Ph)(v:V):RO t (RO t (RO t (RO t v)))=v:=by
 rw[rS,rS,Ms,Jn,SS,Complex.I_mul_I,nS,Nn]
def HN(t:Ph):Fh:=
 { RO t with
  invFun:=λ v=>RO t (RO t (RO t v))
  left_inv:=Rf t
  right_inv:=Rf t}
lemma lP(t:Ph):HN t^8=1:=by
 have h:HN t^4=1:=by
  apply Et
  intro v
  rw[show 4=2+2 by rfl,B8,Pt,LA,
   LA,LA]
  exact Rf t v
 change HN t^(4+4)=1
 rw[B8,h,Om]
lemma OH{t x:Ph}(h:form t x=1)(v:V):
  RO t (Fv x v)=SK t (Fv x (RO t v)):=by
 have a:SK t (Fv x (SK t v))=Fv x v:=by
  rw[Kq,h,HH,Jn,MN,nS,Nn]
 rw[ra,ra,Ms,mA,Ms,mA,a,AC]
lemma OJ(t:Ph):iM Fv (HN t) (transv t):=by
 intro x
 apply ps
 rw[TA]
 split
 ·rename_i h
  refine⟨1,λ v=>?_⟩
  change RO t (Fv x v)=(1:C)•Fv x (RO t v)
  rw[ra,ra,Kq,h,GR,one_smul,one_smul,Ms,mA]
 ·rename_i h
  refine⟨TW t*sign2 (dO t.1 x.2),λ v=>?_⟩
  change RO t (Fv x v)=_•Fv (x+t) (RO t v)
  rw[OH ((bo _).mpr h),HM,HL,AC t x,SS]
end
section
open OMA.S_mo_469940
open Subgroup
lemma Kr{G:Sg Fh}{P:Ph->Fh}
  (p:cR P)(a:∀x,P x∈G)(g:G):
  g∈SC G↔PR g.val 1:=by
 rw[AH]
 constructor
 ·intro h
  apply Kn p
  intro i v
  exact Ca (λ k:G=>k.val v) (h ⟨_,a i⟩)
 ·intro h k
  exact Se (Hg h k.val)
lemma iA{G:Sg Fh}{P:Ph->Fh}(p:cR P)
  (b:∀g:G,∃s,iM P g.val s):
  ∃ρ:G→*SY,∀g:G,iM P g.val (ρ g):=by
 choose f a using b
 let ρ:G→*SY:={
  toFun:=f
  map_one':=by
   apply iU p (a 1)
   intro x
   simp only[one_smul,coe_one,mO,Om]
   exact Gp _
  map_mul':=λ g h=>iU p (a (g*h)) (im (a g) (a h))}
 exact⟨ρ,a⟩
lemma ON{G:Sg Fh}{P:Ph->Fh}(p:cR P)
  {ρ:G→*SY}(r:∀g:G,iM P g.val (ρ g))
  {g:G}(a:g∈ρ.ker):∃t,PR g.val (P t):=by
 have h:=r g
 rw[show ρ g=1 from a] at h
 apply Oy p
 intro i
 simpa only[one_smul] using h i
lemma kI{G:Sg Fh}{P:Ph->Fh}
  (p:cR P)(i:∀x,P x∈G)(c:PR (P 0) 1)
  (m:∀x y,PR (P x*P y) (P (x+y)))(ρ:G→*SY)
  (r:∀g:G,iM P g.val (ρ g)):
  (SC G).relIndex ρ.ker=64:=by
 have h:∀g:ρ.ker,∃t,PR g.val.val (P t):=
  λ g=>ON p r g.property
 choose f a using h
 let ψ:ρ.ker→*Mu Ph:={
  toFun:=λ g=>A2 (f g)
  map_one':=by
   exact Ca A2 (pD p
    (PT (ps (a 1)) (ps c)))
  map_mul':=by
   intro g k
   have e:PR (P (f (g*k))) (P (f g+f k)):=
    PT (ps (a (g*k))) (PT (pm (a g) (a k)) (m _ _))
   exact Ca A2 (pD p e)}
 have b:ψ.ker=(SC G).subgroupOf ρ.ker:=by
  ext g
  change f g=0↔g.val∈SC G
  rw[Kr p i]
  constructor
  ·intro e
   have ht:=a g
   rw[e] at ht
   exact PT ht c
  ·intro e
   exact pD p (PT (ps (a g)) (PT e (ps c)))
 have s:Fs ψ:=by
  intro t
  let k:G:=⟨P t.toAdd,i _⟩
  have d:k∈ρ.ker:=by
   apply iU p (r k)
   intro x
   rw[one_smul]
   exact⟨_,p x t.toAdd⟩
  refine⟨⟨k,d⟩,?_⟩
  have ht:f ⟨k,d⟩=t.toAdd:=pD p (ps (a ⟨k,d⟩))
  exact Ca A2 ht
 rw[relIndex,<-b,Sk,ψ.range_eq_top_of_surjective s,card_top]
 exact(nC (Multiplicative.toAdd:Mu Ph ≃ Ph)).trans pc
lemma Ks{G:Sg Fh}{P:Ph->Fh}
  (p:cR P)(i:∀x,P x∈G)(a:PR (P 0) 1)
  (m:∀x y,PR (P x*P y) (P (x+y)))(ρ:G→*SY)
  (r:∀g:G,iM P g.val (ρ g)):
  (SC G).index=64*Nc ρ.range:=by
 have z:SC G≤ρ.ker:=by
  intro g b
  apply iU p (r g)
  intro x
  rw[one_smul]
  have e:P x*g.val=g.val*P x:=
   Ca Sv (AH.mp b ⟨_,i x⟩)
  rw[e]
  exact Gp _
 rw[<-Ix z,kI p i a m ρ r,Sk]
end
section
open OMA.S_mo_469940
open Subgroup
def OK(g:Fh):Prop:=Ld g^8=1
lemma dP{g:Fh}(a:g^8=1):OK g:=by
 unfold OK
 rw[<-Mp,a,MO]
lemma dM{g h:Fh}(a:OK g)(b:OK h):OK (g*h):=by
 unfold OK at*
 rw[Mm,Pw,a,b,Om]
lemma Kt{g:Fh}(a:OK g):OK g⁻¹:=by
 unfold OK at*
 rw[MI,iP,a,B9]
lemma OP(s:SY):∃g,OK g∧iM Fv g s:=by
 let Y:Sg SY:={
  carrier:={p|∃g,OK g∧iM Fv g p}
  one_mem':=⟨_,dP (pp 0),Jm 0⟩
  mul_mem':=by
   rintro a b ⟨g,c,eg⟩ ⟨h,d,eh⟩
   exact⟨g*h,dM c d,im eg eh⟩
  inv_mem':=by
   rintro a ⟨g,c,eg⟩
   exact⟨g⁻¹,Kt c,ii eg⟩}
 exact N9 Y (λ t=>⟨HN t,dP (lP t),OJ t⟩) s
def witness:Sg Fh where
 carrier:={g|OK g∧∃s∈OR Mq,iM Fv g s}
 one_mem':=by
  refine⟨dP (Op _),1,(OR Mq).one_mem,?_⟩
  simpa only[pO] using Jm 0
 mul_mem':=by
  rintro g h ⟨a,s,b,eg⟩ ⟨c,t,ht,eh⟩
  exact⟨dM a c,s*t,(OR Mq).mul_mem b ht,im eg eh⟩
 inv_mem':=by
  rintro g ⟨a,s,b,eg⟩
  exact⟨Kt a,s⁻¹,(OR Mq).inv_mem b,ii eg⟩
lemma HO(x:Ph):Fv x∈witness:=
 ⟨dP (pp x),1,(OR Mq).one_mem,Jm x⟩
lemma Ku(s:SY)(a:s∈OR Mq):
  ∃g:witness,iM Fv g.val s:=by
 obtain⟨g,b,e⟩:=OP s
 exact⟨⟨g,b,s,a,e⟩,e⟩
lemma witness_index:(SC witness).index=3317760:=by
 have e (g:witness):∃s,iM Fv g.val s:=by
  obtain⟨s,_,a⟩:=g.property.2
  exact⟨s,a⟩
 obtain⟨ρ,b⟩:=iA GS e
 have r:ρ.range=OR Mq:=by
  ext s
  constructor
  ·rintro⟨g,rfl⟩
   obtain⟨t,ht,a⟩:=g.property.2
   rwa[iU GS (b g) a]
  ·intro c
   obtain⟨g,d⟩:=Ku s c
   exact⟨g,iU GS (b g) d⟩
 have z:PR (Fv 0) 1:=by rw[pO];exact Gp _
 rw[Ks GS HO z pP ρ b,r,Og]
lemma OQ(z:SC witness):
  ∃c:C,c^64=1∧∀v,z.val.val v=c•v:=by
 obtain⟨c,b⟩:=(Kr GS HO z.val).mp z.property
 have a (v:V):z.val.val v=c•v:=b v
 refine⟨c,?_,a⟩
 have d:Ld z.val.val^8=1:=z.val.property.1
 have e:=Ca UV d
 have l:z.val.val.toLinearMap=c•(lI:HG):=lE a
 rw[Uv,LD,l,AR,vD,
  CX,mO,<-Pm,Uo] at e
 exact e
lemma WC:∃a:ℕ,Nc (SC witness)=2^a:=by
 choose c p b using OQ
 let e:=λ z:SC witness=>rootsOfUnity.mkOfPowEq (c z) (p z)
 have einj:Fi e:=by
  intro z w f
  have d:c z=c w:=Ca (λ r:rootsOfUnity 64 C=>r.val.val) f
  apply Se
  apply Se
  apply Et
  intro v
  rw[b,b,d]
 have:Ft (SC witness):=A6 e einj
 rw[<-iC]
 intro z
 refine⟨6,?_⟩
 have m (n:ℕ) (v:V):(z.val.val^n) v=c z^n•v:=by
  induction n with
  | zero=>simp
  | succ n ih=>
   rw[PS,LA,b,ih,SS,PS]
 apply Se
 apply Se
 apply Et
 intro v
 change(z.val.val^64) v=v
 rw[m,p,one_smul]
lemma witness_order:
  Ft witness∧∃a b c:ℕ,Nc witness=2^a*3^b*5^c:=by
 obtain⟨a,d⟩:=WC
 have h:=(SC witness).card_mul_index
 rw[d,witness_index] at h
 refine⟨Nz (h▸(by positivity:2^a*3317760≠(0:ℕ))),
  a+13,4,1,?_⟩
 rw[<-h,B8]
 ring
end
section
variable{dim:ℕ}
open OMA.S_mo_469940
abbrev HP:=Sm C V
def IU(g:(lD dim))(W:(sD dim)):(sD dim):=W.map g.toLinearMap
lemma HQ(W:(sD dim)):IU 1 W=W:=EU W
lemma mm(g h:(lD dim))(W:(sD dim)):
  IU (g*h) W=IU g (IU h W):=
 D9 h.toLinearMap g.toLinearMap W
lemma Kv{g h:Fh}(e:PR g h)(W:HP):
  IU g W=IU h W:=by
 have le (a b:Fh) (d:PR a b):IU a W≤IU b W:=by
  obtain⟨c,f⟩:=d
  rintro _ ⟨v,i,rfl⟩
  exact⟨c•v,W.smul_mem _ i,(b.map_smul c v).trans (f v).symm⟩
 exact la (le g h e) (le h g (ps e))
lemma Hr(x y:Ph)(W:HP):
  IU (Fv x) (IU (Fv y) W)=IU (Fv (x+y)) W:=by
 rw[<-mm,Kv (pP x y)]
lemma OU{W:HP}(w:W≠⊥):
  (⨆x,IU (Fv x) W)=⊤:=by
 let U:=⨆x,IU (Fv x) W
 have i (y:Ph):U.map (Fv y).toLinearMap≤U:=by
  unfold U
  rw[Bq]
  apply Il
  intro x
  change IU (Fv y) (IU (Fv x) W)≤_
  rw[Hr]
  exact CG (λ z:Ph=>IU (Fv z) W) (y+x)
 rcases Kp GS U i with h|h
 ·have e:IU (Fv 0) W≤U:=CG (λ z:Ph=>IU (Fv z) W) 0
  rw[pO,HQ,h] at e
  exact(w (bot_unique e)).elim
 ·exact h
lemma Kw{r:ℕ}(W:Fin r->HP)
  (n:∀i,W i≠⊥)(d:DC W)
  (c:∀(g:witness) i,∃j,IU g.val (W i)=W j)(i j:Fin r):
  ∃x,IU (Fv x) (W i)=W j:=by
 by_contra! m
 apply n j
 apply(d j).eq_bot_of_le
 refine Dk (DJ:W j≤⊤) ?_
 rw[<-OU (n i)]
 apply Il
 intro x
 obtain⟨k,a⟩:=c ⟨_,HO x⟩ i
 change IU (Fv x) (W i)=W k at a
 have b:k≠j:=λ e=>m x (a.trans (Ca W e))
 rw[a]
 exact Ll k (Ll b lr)
lemma OV{r:ℕ}(W:Fin r->HP)
  (w:∀i,W i≠⊥)(z:DC W)
  (d:∀(g:witness) i,∃j,IU g.val (W i)=W j)(i:Fin r):
  ∀t,IU (Fv t) (W i)=W i:=by
 let K:={t|IU (Fv t) (W i)=W i}
 have a (x:Ph) (e:x∈K) (y:Ph) (k:y∈K):x+y∈K:=by
  change IU (Fv (x+y)) (W i)=W i
  rw[<-Hr,show IU (Fv y) (W i)=W i from k]
  exact e
 have b (s:SY) (B:s∈OR Mq) (x:Ph) (e:x∈K):s•x∈K:=by
  obtain⟨g,D⟩:=Ku s B
  obtain⟨j,E⟩:=d g⁻¹ i
  obtain⟨y,k⟩:=Kw W w z d i j
  have c:IU (Fv x) (W j)=W j:=by
   rw[<-k,Hr,AC,<-Hr,show IU (Fv x) (W i)=W i from e]
  have l:IU g.val (W j)=W i:=by
   rw[<-E,<-mm,Subgroup.coe_inv,MC,HQ]
  change IU (Fv (s•x)) (W i)=W i
  rw[<-l,<-mm,Kv (D x),mm,c]
 rcases Oq K a b with zero|full
 ·choose v F m using λ j=>SB (w j)
  have G:=(z.linearIndependent W F m).fintype_card_le_finrank
  rw[FF,vD] at G
  choose f A using λ x=>d ⟨_,HO x⟩ i
  have n:FC (Fin r)<FC Ph:=by
   rw[FF,<-NC,pc]
   omega
  obtain⟨x,y,o,l⟩:=FL f n
  have p:IU (Fv x) (W i)=IU (Fv y) (W i):=
   (A x).trans ((Ca W l).trans (A y).symm)
  have u:x+y∈K:=by
   change IU (Fv (x+y)) (W i)=W i
   rw[AC,<-Hr,p,Hr,pT,pO,HQ]
  exact(o (ac ((zero _ u).trans (pT y).symm))).elim
 ·exact full
lemma witness_primitive:IsPrimitive witness:=by
 constructor
 ·intro W h
  exact Kp GS W (λ x=>h ⟨_,HO x⟩)
 ·rintro r c ⟨W,n,d,b⟩
  let i:Fin r:=⟨0,by omega⟩
  let j:Fin r:=⟨1,c⟩
  have a:i≠j:=by simp[i,j]
  have h:=d.submodule_iSupIndep
  obtain⟨x,e⟩:=Kw W n h b i j
  have f:=(OV W n h b i x).symm.trans e
  exact n i ((h.pairwiseDisjoint a).eq_bot_of_le f.le)
lemma attained:
  ∃G:Sg (V ≃ₗ[C] V),Ft G∧IsPrimitive G∧
   (∃a b c:ℕ,Nc G=2^a*3^b*5^c)∧
   (Subgroup.center G).index=3317760:=
 ⟨witness,witness_order.1,witness_primitive,witness_order.2,witness_index⟩
end

-- Upper bound. Schur's lemma and density identify the scalar kernel.
-- For an abelian minimal normal subgroup downstairs, commutator signs
-- give a nondegenerate alternating pairing. Apply the binary bounds above.
section
open Submodule Module
open scoped Pointwise
section
variable{U J:Type}[AG U][Mo C U]
def irFamily(R:J->(U ≃ₗ[C] U)):Prop:=
 ∀W:Sm C U,(∀i,∀v∈W,R i v∈W)->W=⊥∨W=⊤
variable[FD C U][NO U]
lemma GU[IC C]{R:J->(U ≃ₗ[C] U)}(a:irFamily R)
  (T:U→ₗ[C] U)(d:∀i v,T (R i v)=R i (T v)):∃c:C,∀v,T v=c•v:=by
 obtain⟨c,e⟩:=ME T
 have h:Me T c=⊤:=by
  apply Or.resolve_left (a _ _) e
  intro i v b
  rw[Mi] at b ⊢
  rw[d,b,Ms]
 exact⟨c,λ v=>Mi.mp (h.symm▸St:
  v∈Me T c)⟩
omit [NO U] in
lemma aF[IC C](B:Su C (mE C U))
  [IsSimpleModule B U](f:mE C U):f∈B:=by
 classical
 let g:mE (mE B U) U:={
  toFun:=f
  map_add':=f.map_add
  map_smul':=by
   intro t v
   obtain⟨c,rfl⟩:=(IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed C).2 t
   exact f.map_smul c v}
 let b:=C7 C U
 obtain⟨a,d⟩:=jacobson_density g (Finset.univ.image b)
 have e:f=a.val:=b.ext λ i=>d _ (FM b (fU i))
 exact e.symm▸a.property
omit [FD C U] [NO U] in
lemma Kx[Gr J](R:J→*(U ≃ₗ[C] U)):
  let S:=Sr (λ i=>(R i).toLinearMap)
  (1:mE C U)∈Al C S∧
   ∀x y:mE C U,x∈Al C S->y∈Al C S->x*y∈Al C S:=by
 intro S
 have h:(Al C S)*(Al C S)≤Al C S:=by
  rw[span_mul_span]
  apply span_mono
  rintro _ ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
  exact⟨x*y,Ca DD (R.map_mul x y)⟩
 exact⟨Ss ⟨1,Ca DD R.map_one⟩,λ _ _ a b=>h (mul_mem_mul a b)⟩
omit [FD C U] [NO U] in
def H9[Gr J](R:J→*(U ≃ₗ[C] U)):
  Su C (mE C U):=
 (Al C (Sr λ i=>(R i).toLinearMap)).toSubalgebra
  (Kx R).1 (Kx R).2
omit [FD C U] [NO U] in
lemma OX[Gr J](R:J→*(U ≃ₗ[C] U))(i:J):
  (R i).toLinearMap∈H9 R:=Ss (sS i)
omit [FD C U] in
lemma simple_span[Gr J](R:J→*(U ≃ₗ[C] U))(a:irFamily R):
  IsSimpleModule (H9 R) U:=by
 rw[isSimpleModule_iff]
 refine{ eq_bot_or_eq_top:=λ W=>?_}
 have h:=a (W.restrictScalars C) (λ i v b=>
  W.smul_mem (⟨_,OX R i⟩:H9 R) b)
 simpa only[restrictScalars_eq_bot_iff,restrictScalars_eq_top_iff] using h
lemma Jp[IC C][Gr J](R:J→*(U ≃ₗ[C] U))(a:irFamily R):
  Al C (Sr λ i=>(R i).toLinearMap)=⊤:=by
 have:=simple_span R a
 exact Tu λ f _=>aF (H9 R) f
end
end
section
open OMA.S_mo_469940 Subgroup Module
def primLinear{U:Type}[AG U][Mo C U]
  (A:Sg (U ≃ₗ[C] U)):Prop:=
 (∀W:Sm C U,(∀g:A,W.map g.val.toLinearMap≤W)->W=⊥∨W=⊤)∧
 ∀r:ℕ,1<r->¬∃L:Fin r->Sm C U,
  (∀i,L i≠⊥)∧dI L∧
   ∀(a:A) (i:Fin r),∃j,(L i).map a.val.toLinearMap=L j
end
section
variable{dim:ℕ}
open OMA.S_mo_469940
open Subgroup Submodule Module
abbrev Proj(G:Sg (lD dim)):=G⧸SC G
def qmap(G:Sg (lD dim)):G→*Proj G:=QM (SC G)
def Rl{G:Sg (lD dim)}(x:Proj G):G:=
 (Qs (SC G) x).choose
lemma Ql{G:Sg (lD dim)}(x:Proj G):qmap G (Rl x)=x:=
 (Qs (SC G) x).choose_spec
lemma to_ir{G:Sg (lD dim)}(h:primLinear G):irFamily G.subtype:=by
 intro W w
 apply h.1
 intro g
 rintro _ ⟨v,a,rfl⟩
 exact w g v a
lemma HR[NZ dim][IC C]{G:Sg (lD dim)}(a:irFamily G.subtype)
  (g:G):g∈SC G↔PR g.val 1:=by
 rw[AH]
 constructor
 ·intro h
  apply GU a g.val.toLinearMap
  intro i v
  exact Ca (λ k:G=>k.val v) (h i).symm
 ·exact λ e k=>Se (Hg e k.val)
lemma peq[NZ dim][IC C]{G:Sg (lD dim)}(i:irFamily G.subtype)(a b:G):
  qmap G a=qmap G b↔PR a.val b.val:=by
 rw[<-mo,<-MI,<-Mm]
 change a*b⁻¹∈(qmap G).ker↔_
 rw[show(qmap G).ker=SC G from Qm _,HR i,coe_mul,coe_inv]
 constructor
 ·intro h
  simpa using pm h (Gp b.val)
 ·intro h
  simpa using pm h (Gp b.val⁻¹)
def lifted{G:Sg (lD dim)}(N:Sg (Proj G)):
  N.comap (qmap G)→*(lD dim):=G.subtype.comp (N.comap (qmap G)).subtype
def FV{G:Sg (lD dim)}{N:Sg (Proj G)}(x:N):(lD dim):=
 (Rl x.val).val
lemma O0{G:Sg (lD dim)}{N:Sg (Proj G)}(x:N):
  FV x∈G:=(Rl x.val).property
lemma lm[NZ dim][IC C]{G:Sg (lD dim)}(i:irFamily G.subtype)
  {N:Sg (Proj G)}(x y:N):
  PR (FV x*FV y) (FV (x*y)):=by
 apply(peq i (Rl x.val*Rl y.val) (Rl (x*y).val)).mp
 rw[Mm,Ql,Ql,Ql,coe_mul]
lemma LO[NZ dim][IC C]{G:Sg (lD dim)}(i:irFamily G.subtype)
  (N:Sg (Proj G)):PR (FV (1:N)) 1:=by
 apply(peq i (Rl (1:N).val) 1).mp
 rw[Ql,MO,coe_one]
lemma ld[NZ dim][IC C]{G:Sg (lD dim)}(i:irFamily G.subtype)
  {N:Sg (Proj G)}{x y:N}(h:PR (FV x) (FV y)):x=y:=by
 apply Se
 have e:=(peq i (Rl x.val) (Rl y.val)).mpr h
 rwa[Ql,Ql] at e
lemma Ky[NZ dim][IC C]{G:Sg (lD dim)}(i:irFamily G.subtype)
  {N:Sg (Proj G)}(a:N.comap (qmap G)):
  ∃t:N,PR (lifted N a) (FV t):=by
 refine⟨⟨qmap G a.val,a.property⟩,(peq i a.val (Rl (qmap G a.val))).mp ?_⟩
 rw[Ql]
lemma Jq[NZ dim][IC C]{G:Sg (lD dim)}(a:irFamily G.subtype)
  {N:Sg (Proj G)}(n:irFamily (lifted N)):irFamily (λ x:N=>FV x):=by
 intro W w
 apply n W
 intro i v b
 obtain⟨t,c,d⟩:=Ky a i
 rw[d]
 exact W.smul_mem _ (w t v b)
lemma O1[NZ dim][IC C]{G:Sg (lD dim)}(i:irFamily G.subtype)
  {N:Sg (Proj G)}(n:irFamily (lifted N)):
  Al C (Sr λ x:N=>(FV x).toLinearMap)=⊤:=by
 apply Tu
 rw[<-Jp (lifted N) n,Aj]
 rintro _ ⟨a,rfl⟩
 obtain⟨t,c,b⟩:=Ky i a
 change(lifted N a).toLinearMap∈Al C (Sr λ x:N=>(FV x).toLinearMap)
 rw[show(lifted N a).toLinearMap=c•(FV t).toLinearMap from lE b]
 exact D8 _ c (Ss ⟨t,rfl⟩)
lemma HS[NZ dim]{g h:(lD dim)}{a b:C}
  (c:∀v,g v=a•h v)(d:∀v,g v=b•h v):a=b:=by
 obtain⟨w,e⟩:=EN (0:(Vd dim))
 obtain⟨v,rfl⟩:=h.surjective w
 exact si C e ((c v).symm.trans (d v))
lemma Kz[NZ dim][IC C]{J:Type}{P:J->(lD dim)}
  (p:irFamily P)(a b:(lD dim))(w:J->C)
  (e:∀j v,P j (a v)=w j•a (P j v))
  (f:∀j v,P j (b v)=w j•b (P j v)):PR a b:=by
 have d (j:J) (v:(Vd dim)):(a*b⁻¹) (P j v)=P j ((a*b⁻¹) v):=by
  obtain⟨u,rfl⟩:=b.surjective v
  have invB (z:(Vd dim)):b⁻¹ (b z)=z:=b.symm_apply_apply z
  rw[LA,LA,invB,e,f,Ms,Ms,invB]
 obtain⟨c,d⟩:=GU p (a*b⁻¹).toLinearMap d
 refine⟨c,λ v=>?_⟩
 have g:a (b⁻¹ (b v))=c•b v:=d (b v)
 rwa[show b⁻¹ (b v)=v from b.symm_apply_apply v] at g
lemma ab_card[NZ dim][IC C]{G:Sg (lD dim)}(a:irFamily G.subtype)
  {N:Sg (Proj G)}[Ft N](n:irFamily (lifted N))
  (b:∀x y:N,x*y=y*x):Nc N=dim*dim:=by
 have e (i j:N):∃c:C,∀v,FV j (FV i v)=c•FV i (FV j v):=by
  have h:=lm a j i
  rw[b] at h
  exact PT h (ps (lm a i j))
 choose w d using e
 have f:Fi w:=by
  intro x y h
  apply ld a
  exact Kz (Jq a n) _ _ (w x) (d x) (by rw[h];exact d y)
 have l:LI C (λ i:N=>(FV i).toLinearMap):=
  wL (λ j=>(FV j).conj.toLinearMap) _ w
   (λ i j=>cW _ _ _ (d i j)) (λ _=>lN _) f
 let _:=Ff N
 rw[NC,<-fc l,O1 a n,
  FT,BT,VD]
end
section
structure Gt(N:Type)[Gr N] where
 b:N->N->bI
 mul:∀x y z,b (x*y) z=b x z+b y z
 diag:∀x,b x x=0
 sym:∀x y,b x y=b y x
 nd:∀x,(∀y,b x y=0)->x=1
section
variable{N:Type}[Gr N](B:Gt N)
lemma Gt.one(x:N):B.b 1 x=0:=by
 simpa[bT] using B.mul 1 1 x
lemma Gt.inv(x y:N):B.b x⁻¹ y=B.b x y:=
 (Ka _ _).mp (by rw[<-B.mul,Ic,B.one])
lemma Gt.sep{x y:N}(h:∀z,B.b x z=B.b y z):x=y:=by
 apply mo.mp
 exact B.nd _ λ z=>by rw[B.mul,B.inv,h,bT]
def Gt.rest(u v:N):Sg N where
 carrier:={x|B.b x u=0∧B.b x v=0}
 one_mem':=⟨B.one _,B.one _⟩
 mul_mem':=by
  rintro a c ⟨d,e⟩ ⟨f,g⟩
  exact⟨by rw[B.mul,d,f,Za],by rw[B.mul,e,g,Za]⟩
 inv_mem':=by
  rintro a ⟨d,e⟩
  exact⟨by rw[B.inv,d],by rw[B.inv,e]⟩
def Hh(u:N)(i:bI):N:=if i=0 then 1 else u
def GJ(u v:N)(i j:bI)(x:N):N:=Hh u i*Hh v j*x
lemma Gt.Vx(u z:N)(i:bI):B.b (Hh u i) z=i*B.b u z:=by
 rcases bC i with rfl|rfl<;>simp[Hh,B.one]
lemma Gt.Vy(u v:N)(i j:bI)(x z:N):
  B.b (GJ u v i j x) z=i*B.b u z+j*B.b v z+B.b x z:=by
 rw[GJ,B.mul,B.mul,B.Vx,B.Vx]
variable{B}{u v:N}
lemma rm(h:B.b u v=1)(x:N):
  GJ u v (B.b x v) (B.b x u) x∈B.rest u v:=by
 constructor<;>simp only[B.Vy,B.diag,B.sym v u,h,mul_zero,
  mO,Za,Az,bT]
lemma RN(h:B.b u v=1)(x:B.rest u v)
  (a:∀y:B.rest u v,B.b x.val y.val=0):x=1:=by
 apply Se
 apply B.nd
 intro y
 have e:=a ⟨_,rm h y⟩
 change B.b x.val (GJ u v _ _ y)=0 at e
 rwa[B.sym,B.Vy,B.sym u,B.sym v,x.property.1,x.property.2,
  mul_zero,mul_zero,Za,Za,B.sym] at e
def Ih(h:B.b u v=1):Gt (B.rest u v) where
 b x y:=B.b x.val y.val
 mul x y z:=B.mul x.val y.val z.val
 diag x:=B.diag x.val
 sym x y:=B.sym x.val y.val
 nd:=RN h
def eP(_h:B.b u v=1)(i j:bI)(x:B.rest u v):N:=
 GJ u v i j x.val
lemma Jr(h:B.b u v=1)(i j k l:bI)(x y:B.rest u v):
  B.b (eP h i j x) (eP h k l y)=
   i*l+k*j+(Ih h).b x y:=by
 have a:B.b (eP h k l y) u=l:=by
  rw[eP,B.Vy,B.diag,B.sym v u,h,y.property.1]
  ring
 have c:B.b (eP h k l y) v=k:=by
  rw[eP,B.Vy,B.diag,h,y.property.2]
  ring
 have d:B.b x.val (eP h k l y)=(Ih h).b x y:=by
  rw[B.sym,eP,B.Vy,B.sym u,B.sym v,
   x.property.1,x.property.2,mul_zero,mul_zero,Za,Za,B.sym]
  rfl
 change B.b (GJ u v i j x.val) (eP h k l y)=_
 rw[B.Vy,d,B.sym u,B.sym v,a,c,mc j k]
lemma rC(h:B.b u v=1):
  Nc N=4*Nc (B.rest u v):=by
 let E:(bI×bI)×B.rest u v ≃ N:={
  toFun:=λ p=>eP h p.1.1 p.1.2 p.2
  invFun:=λ x=>((B.b x v,B.b x u),⟨_,rm h x⟩)
  right_inv:=by
   intro x
   apply B.sep
   intro z
   change B.b (GJ u v _ _ (GJ u v _ _ x)) z=B.b x z
   rw[B.Vy,B.Vy,<-AA,bT,Za]
  left_inv:=by
   rintro⟨⟨i,j⟩,x⟩
   have a:B.b (eP h i j x) v=i:=by
    rw[eP,B.Vy,B.diag,h,x.property.2]
    ring
   have c:B.b (eP h i j x) u=j:=by
    rw[eP,B.Vy,B.diag,B.sym v u,h,x.property.1]
    ring
   apply Pe
   ·exact Pe a c
   ·apply Se
    apply B.sep
    intro z
    change B.b (GJ u v (B.b (eP h i j x) v) (B.b (eP h i j x) u)
     (eP h i j x)) z=B.b x.val z
    rw[a,c,eP,B.Vy,B.Vy,<-AA,bT,Za]}
 rw[<-nC E,Pd,Pd]
 simp[bI]
lemma Ik[Ft N](B:Gt N)(c:1<Nc N):
  ∃u v,B.b u v=1:=by
 have:NO N:=Fn.mp c
 obtain⟨x,a⟩:=EN (1:N)
 by_contra! e
 apply a
 apply B.nd
 intro y
 exact(bC (B.b x y)).resolve_right (e x y)
lemma O3(B:Gt N)[Ft N](j:Nc N=64):
  ∃e:Ph ≃ N,∀x y,B.b (e x) (e y)=form x y:=by
 obtain⟨u,v,h⟩:=Ik B (by omega)
 have o:=rC h
 obtain⟨a,b,k⟩:=Ik (Ih h) (by omega)
 have p:=rC k
 obtain⟨c,d,l⟩:=Ik (Ih k) (by omega)
 let f:Ph->N:=λ x=>
  eP h x.1.1 x.2.1 (eP k x.1.2.1 x.2.2.1
   (eP l x.1.2.2 x.2.2.2 1))
 have g (x y:Ph):B.b (f x) (f y)=form x y:=by
  unfold f
  rw[Jr,Jr,Jr,Gt.one]
  unfold form dO
  ring
 have m:Fi f:=by
  intro x y i
  apply fe
  intro z
  rw[<-g,<-g,i]
 have n:Function.Bijective f:=
  (Ck f).mpr ⟨m,pc.trans j.symm⟩
 exact⟨Eb f n,g⟩
lemma KA(B:Gt N){e:Ph ≃ N}
  (a:∀x y,B.b (e x) (e y)=form x y)(x y:Ph):
  e (x+y)=e x*e y:=by
 apply B.sep
 intro z
 obtain⟨z,rfl⟩:=e.surjective z
 rw[B.mul,a,a,a,G6]
end
end
section
variable{dim:ℕ}
open OMA.S_mo_469940
open Subgroup
def minNormal{D:Type}[Gr D](N:Sg D):Prop:=
 N≠⊥∧N.Normal∧∀K:Sg D,K.Normal->K≤N->K≠⊥->N≤K
lemma O4{D:Type}[Gr D]{N:Sg D}[Ft N]
  (i:minNormal N)(d:∀x y:N,x*y=y*x)(l:2∣Nc N)
  (x:N):x*x=1:=by
 let K:Sg D:={
  carrier:={g|g∈N∧g^2=1}
  one_mem':=⟨N.one_mem,Op _⟩
  mul_mem':=by
   rintro a b ⟨c,ea⟩ ⟨j,eb⟩
   have h:Commute a b:=Ca Sv (d ⟨a,c⟩ ⟨b,j⟩)
   exact⟨N.mul_mem c j,by rw[h.mul_pow,ea,eb,Om]⟩
  inv_mem':=by
   rintro a ⟨c,ea⟩
   exact⟨N.inv_mem c,by rw[iP,ea,B9]⟩}
 have o:K.Normal:=by
  constructor
  rintro a ⟨c,e⟩ g
  exact⟨i.2.1.conj_mem _ c _,by rw[conj_pow,e,mO,MC]⟩
 obtain⟨y,k⟩:=Ec 2 l
 have e:y^2=1:=by rw[<-k,PO]
 have n:K≠⊥:=by
  intro h
  have m:y.val∈K:=⟨y.property,Ca Sv e⟩
  rw[h,mem_bot] at m
  have f:y=1:=Se m
  simp[f] at k
 have ht:=i.2.2 K o (λ _ h=>h.1) n x.property
 apply Se
 exact(Pt x.val).symm.trans ht.2
lemma O5[NZ dim]{a b:(lD dim)}(f:PR (a*a) 1)
  (e:PR (a*b) (b*a)):
  ∃k:bI,∀v,a (b v)=sign2 k•b (a v):=by
 obtain⟨c,d⟩:=e
 change ∀v,a (b v)=c•b (a v) at d
 have i:c*c=1:=by
  apply HS (g:=a*a*b) (h:=b*(a*a))
  ·intro v
   change a (a (b v))=_•b (a (a v))
   rw[d,Ms,d,SS]
  ·intro v
   rw[Hg f,one_smul]
 rcases mul_self_eq_one_iff.mp i with h|h
 ·exact⟨0,by rw[h] at d;simpa only[GR] using d⟩
 ·exact⟨1,by rw[h] at d;simpa only[HH] using d⟩
lemma O6[NZ dim][IC C]{N:Type}[Gr N]{P:N->(lD dim)}
  (i:irFamily P)(e:∀{x y},PR (P x) (P y)->x=y)
  (f:PR (P 1) 1)(m:∀x y,PR (P x*P y) (P (x*y)))
  (b:N->N->bI)(a:∀x y v,P x (P y v)=sign2 (b x y)•P y (P x v)):
  ∃B:Gt N,B.b=b:=by
 refine⟨⟨b,?_,?_,?_,?_⟩,rfl⟩
 ·intro x y z
  obtain⟨c,d⟩:=ps (m x y)
  change ∀v,P (x*y) v=c•P x (P y v) at d
  apply HK
  apply HS (g:=P (x*y)*P z) (h:=P z*P (x*y)) (a _ _)
  intro v
  change P (x*y) (P z v)=_•P z (P (x*y) v)
  rw[d,d,a y z,Ms,a x z,Ms,HI]
  simp only[SS]
  congr 1
  ring
 ·intro x
  apply HK
  apply HS (g:=P x*P x) (h:=P x*P x) (a _ _)
  intro v
  rw[GR,one_smul]
 ·intro x y
  apply HK
  apply HS (g:=P x*P y) (h:=P y*P x) (a _ _)
  intro v
  change P x (P y v)=_•P y (P x v)
  rw[a y x,SS,HJ,one_smul]
 ·intro x j
  have k:PR (P x) 1:=by
   apply GU i (P x).toLinearMap
   intro y v
   change P x (P y v)=P y (P x v)
   rw[a x y,j,GR,one_smul]
  exact e (PT k (ps f))
lemma Pg[NZ dim][IC C](d:2∣dim*dim){G:Sg (lD dim)}(i:irFamily G.subtype)
  {N:Sg (Proj G)}[Ft N](n:irFamily (lifted N))
  (m:minNormal N)(a:∀x y:N,x*y=y*x):
  ∃B:Gt N,∀x y:N,∀v,FV x (FV y v)=
   sign2 (B.b x y)•FV y (FV x v):=by
 have g:2∣Nc N:=(ab_card i n a).symm▸d
 have c:=LO i N
 have e (x y:N):∃k:bI,∀v,FV x (FV y v)=
   sign2 k•FV y (FV x v):=by
  apply O5
  ·have h:=lm i x x
   rw[O4 m a g] at h
   exact PT h c
  ·have h:=lm i x y
   rw[a x y] at h
   exact PT h (ps (lm i y x))
 choose b f using e
 obtain⟨B,j⟩:=O6 (Jq i n) (λ h=>ld i h)
  c (lm i) b f
 exact⟨B,by rw[j];exact f⟩
end
section
open OMA.S_mo_469940
open Subgroup
lemma KB{dim:ℕ}[NZ dim]{I:Type}
  {P:I->lD dim}{B:I->I->bI}
  (p:∀x y v,P x (P y v)=sign2 (B x y)•P y (P x v))
  {g:lD dim}{f:I->I}
  (b:∀x,PR (P (f x)*g) (g*P x))(x y:I):
  B (f x) (f y)=B x y:=by
 choose c a using b
 change ∀z v,P (f z) (g v)=c z•g (P z v) at a
 apply HK
 apply HS (g:=P (f x)*P (f y)) (h:=P (f y)*P (f x)) (p _ _)
 intro w
 obtain⟨v,rfl⟩:=g.surjective w
 change P (f x) (P (f y) (g v))=_•P (f y) (P (f x) (g v))
 rw[a,Ms,a,a,Ms,a,p x y,Ms]
 simp only[SS]
 congr 1
 ring
lemma na{P:Ph->Fh}(p:cR P)
  {g:Fh}(b:∀x,∃y,PR (P y*g) (g*P x)):
  ∃s,iM P g s:=by
 choose f a using b
 have e:=KB (B:=form) (P:=P) p a
 have i:Fi f:=by
  intro x y h
  apply fe
  intro z
  rw[<-e x z,<-e y z,h]
 exact⟨⟨Eb f ⟨i,Bg i⟩,e⟩,a⟩
lemma O7[IC C]{G:Sg Fh}(i:irFamily G.subtype)
  {N:Sg (Proj G)}(n:N.Normal)(e:Ph ≃ N)(g:G)(x:Ph):
  ∃y:Ph,PR (FV (e y)*g.val) (g.val*FV (e x)):=by
 let t:N:=⟨qmap G g*(e x).val*(qmap G g)⁻¹,n.conj_mem _ (e x).property _⟩
 refine⟨e.symm t,?_⟩
 rw[e.apply_symm_apply]
 apply(peq i (Rl t.val*g) (g*Rl (e x).val)).mp
 rw[Mm,Mm,Ql,Ql]
 exact iR _ _
lemma ab_upper[IC C]{G:Sg Fh}[Ft G]
  (p:IsPrimitive G)(f:¬7∣Nc G)
  {N:Sg (Proj G)}(d:minNormal N)(n:irFamily (lifted N))
  (a:∀x y:N,x*y=y*x):(SC G).index≤3317760:=by
 have i:=to_ir p
 obtain⟨B,j⟩:=Pg (by decide) i n d a
 obtain⟨e,b⟩:=O3 B (ab_card i n a)
 let P:Ph->Fh:=λ x=>FV (e x)
 have c:cR P:=by
  intro x y v
  unfold P
  rw[j,b]
 have ez:e 0=1:=by
  have h:=KA B b 0 0
  rw[Za] at h
  exact C8 (h.symm.trans (mO _).symm)
 have k:PR (P 0) 1:=by
  unfold P
  rw[ez]
  exact LO i _
 have m (x y:Ph):PR (P x*P y) (P (x+y)):=by
  unfold P
  rw[KA B b]
  exact lm i _ _
 have l (g:G):∃s,iM P g.val s:=
  na c (O7 i d.2.1 e g)
 obtain⟨ρ,r⟩:=iA c l
 rw[Ks c (λ _=>O0 _) k m ρ r]
 exact Nl 64 (symp_bound ρ.range (λ h=>f (h.trans (card_range_dvd ρ))))
end

-- A perfect subgroup acting irreducibly upstairs has trivial projective
-- centralizer. Reducible restrictions will instead give tensor factors.
section
variable{dim:ℕ}
open OMA.S_mo_469940
open Subgroup
open scoped commutatorElement
lemma perfect_min{D:Type}[Gr D]{N:Sg D}
  (m:minNormal N)(n:¬∀x y:N,x*y=y*x):⁅N,N⁆=N:=by
 have:N.Normal:=m.2.1
 apply la N.commutator_le_self
 apply m.2.2 _ (by infer_instance) N.commutator_le_self
 intro h
 apply n
 intro a b
 apply Se
 have c:=EW a.property b.property
 rw[h,mem_bot,Cc] at c
 exact c
lemma O8{G D:Type}[Gr G][Gr D](q:G→*D)
  (b:Fs q)(k:q.ker=SC G){N:Sg D}
  (p:⁅N,N⁆=N):
  N.comap q≤Sc ((Sc (N:Set D)).comap q:Set G):=by
 let A:=N.comap q
 let K:=(Sc (N:Set D)).comap q
 have c:A.map q=N:=map_comap_eq_self_of_surjective b N
 have e:K.map q=Sc (N:Set D):=map_comap_eq_self_of_surjective b _
 have f:⁅A,A⁆⊔SC G=A:=by
  rw[<-k,<-comap_map_eq,map_commutator,c,p]
 have g:⁅K,A⁆≤SC G:=by
  rw[<-k,<-DF,map_commutator,e,c,Cr]
 have d:⁅⁅K,A⁆,A⁆=⊥:=
  le_bot_iff.mp ((commutator_mono g lr).trans (commutator_center_left A).le)
 have a:⁅⁅A,A⁆,K⁆=⊥:=
  commutator_commutator_eq_bot_of_rotate (by rw[commutator_comm A K];exact d) d
 exact f.ge.trans (sup_le (Cr.mp a)
  (center_le_centralizer _))
lemma perfect_cent[NZ dim][IC C]{G:Sg (lD dim)}(a:irFamily G.subtype)
  {N:Sg (Proj G)}(n:irFamily (lifted N))(p:⁅N,N⁆=N):
  Sc (N:Set (Proj G))=⊥:=by
 have h:=O8 (qmap G) (Qs _) (Qm _) p
 apply Ei.mpr
 intro x b
 let g:=Rl x
 have c:g∈(Sc (N:Set (Proj G))).comap (qmap G):=by
  rw[mem_comap,show qmap G g=x from Ql x]
  exact b
 have d:PR g.val 1:=by
  apply GU n g.val.toLinearMap
  intro i v
  exact Ca (λ k:G=>k.val v) (h i.property g c)
 have z:g∈SC G:=(HR a g).mpr d
 rw[mem_bot,<-Ql x]
 exact(Qi _).mpr z
end
section
open Subgroup
lemma some_min{D:Type}[Gr D][Ft D][NO D]:∃N:Sg D,minNormal N:=by
 let F (T:Sg D):=T≠⊥∧T.Normal
 obtain⟨T,h⟩:=El F (λ T=>Nc T)
  ⟨⊤,Tb,Ii⟩
 exact⟨T,h.1.1,h.1.2,λ U u l e=>
  (SG l (LG (h.not_lt ⟨e,u⟩))).ge⟩
end
def smooth235(m:ℕ):=∃a b c:ℕ,m∣2^a*3^b*5^c
lemma smooth_dvd{m n:ℕ}(h:smooth235 m)(d:n∣m):smooth235 n:=by
 obtain⟨a,b,c,e⟩:=h
 exact⟨a,b,c,d.trans e⟩
lemma smooth_seven{m:ℕ}(h:smooth235 m):¬7∣m:=by
 obtain⟨a,b,c,e⟩:=h
 intro d
 have p:Np 7:=by decide
 rcases p.dvd_mul.mp (d.trans e) with h|h
 ·rcases p.dvd_mul.mp h with h|h
  ·exact(by decide:¬7∣2) (p.dvd_of_dvd_pow h)
  ·exact(by decide:¬7∣3) (p.dvd_of_dvd_pow h)
 ·exact(by decide:¬7∣5) (p.dvd_of_dvd_pow h)
section
variable{dim:ℕ}
open OMA.S_mo_469940
open Subgroup Module
open scoped commutatorElement
lemma SH[IC C](a:(lD dim))(W:Sm C (Vd dim))(j:W≠⊥)
  (h:∀v∈W,a v∈W)(n:¬∃c:C,∀v∈W,a v=c•v):
  ∃L:Sm C (Vd dim),L≠⊥∧2*Fr C L≤Fr C W∧
   ∀t:(lD dim),t*a=a*t->(∀v∈W,t v∈W)->∀v∈L,t v∈L:=by
 have:NO W:=Sb.mpr j
 let f:mE C W:=a.toLinearMap.restrict (p:=W) (q:=W) h
 obtain⟨c,k⟩:=ME f
 let T:W→ₗ[C] (Vd dim):=a.toLinearMap.domRestrict W-c•W.subtype
 have ht (w:W):T w=a w.val-c•w.val:=rfl
 have s (t:(lD dim)) (b:t*a=a*t) (e:∀v∈W,t v∈W) (w:W):
   T ⟨t w.val,e _ w.property⟩=t (T w):=by
  have l:t (a w.val)=a (t w.val):=Ca (λ r:(lD dim)=>r w.val) b
  rw[ht,ht,MS,Ms,l]
 have u:=T.finrank_range_add_finrank_ker
 by_cases m:2*Fr C (lR T)≤Fr C W
 ·refine⟨lR T,?_,m,?_⟩
  ·intro z
   apply n
   refine⟨c,λ v o=>?_⟩
   have g:T ⟨v,o⟩=0:=by rw[LinearMap.range_eq_bot.mp z];rfl
   exact Sz.mp g
  ·rintro t b e _ ⟨w,rfl⟩
   exact⟨_,s t b e w⟩
 ·refine⟨(lK T).map W.subtype,?_,?_,?_⟩
  ·obtain⟨w,d⟩:=k.exists_hasEigenvector
   apply(sI _).mpr
   have i:a w.val=c•w.val:=Ca Sv d.apply_eq_smul
   exact⟨w.val,⟨w,LK.mpr (Sz.mpr i),rfl⟩,
    λ z=>d.2 (Se z)⟩
  ·rw[CH]
   omega
  ·rintro t b e _ ⟨w,d,rfl⟩
   refine⟨⟨t w.val,e _ w.property⟩,LK.mpr ?_,rfl⟩
   rw[s t b e,LK.mp d,Mz]
end
section
open Module
variable{U:Type}[AG U][Mo C U][FD C U]
 {A:Sg (U ≃ₗ[C] U)}
lemma KC{g:U ≃ₗ[C] U}{K:Sm C U}
  (h:∀v∈K,g v∈K):K.map g.toLinearMap=K:=by
 apply sL _ (Dl g K).ge
 rintro _ ⟨v,a,rfl⟩
 exact h _ a
omit [FD C U] in
lemma prim_ir(p:primLinear A):irFamily A.subtype:=by
 intro W h
 apply p.1
 rintro g _ ⟨v,a,rfl⟩
 exact h g v a
end
section
open Subgroup Module
section
variable{dim:ℕ}{G:Sg (lD dim)}{W:sD dim}
lemma Ju(i:irFamily G.subtype)(w:W≠⊥):
  (⨆g:G,IU g.val W)=⊤:=by
 let U:=⨆g:G,IU g.val W
 have s (g:G):U.map g.val.toLinearMap≤U:=by
  unfold U
  rw[Bq]
  apply Il
  intro a
  exact(mm g.val a.val W).ge.trans
   (CG (λ b:G=>IU b.val W) (g*a))
 have h:=CG (λ b:G=>IU b.val W) 1
 have l:W≤U:=(HQ W).ge.trans h
 exact(i U (λ g v c=>s g ⟨v,c,rfl⟩)).resolve_left
  (λ z=>w (Ei.mpr (l.trans z.le)))
lemma O9{T:Type}[AG T][Mo C T]
  (i:irFamily G.subtype){p:Vd dim→ₗ[C] T}(d:p≠0)
  (v:Vd dim)(h:∀g:G,p (g.val v)=0):v=0:=by
 let K:sD dim:={
  carrier:={w|∀g:G,p (g.val w)=0}
  zero_mem':=by simp
  add_mem':=by
   intro x y b e g
   rw[mA,mA,b g,e g,Za]
  smul_mem':=by
   intro c x b g
   rw[Ms,Ms,b g,SZ]}
 have f:K=⊥:=by
  apply(i K (λ g w j a=>j (a*g))).resolve_right
  intro ht
  apply d
  apply lE
  intro x
  have b:x∈K:=ht.symm▸St
  exact b 1
 exact(show v∈(⊥:sD dim) from f▸(show v∈K from h))
lemma nB{I:Type}[Ft I](p:primLinear G)
  (L:I->sD dim)(n:∀i,L i≠⊥)(a:DC L)
  (ht:iSup L=⊤)(s:∀g:G,∀i,∃j,IU g.val (L i)=L j):
  Subsingleton I:=by
 classical
 let:=Ff I
 by_contra! h
 let e:=(Fintype.equivFin I).symm
 apply p.2 (FC I) (Fintype.one_lt_card_iff_nontrivial.mpr h)
 refine⟨L∘e,λ i=>n _,?_,?_⟩
 ·apply Dt (a.comp e.injective)
  exact(e.surjective.iSup_comp L).trans ht
 ·intro g i
  obtain⟨j,b⟩:=s g (e i)
  exact⟨e.symm j,by simpa only[D5,e.apply_symm_apply] using! b⟩
lemma Pj[Ft G](d:primLinear G)(r:W≠⊥)
  (K:Sg G){p:Vd dim→ₗ[C] W}(u:p≠0)
  (z:∀g:G,g∉K->∀w:W,p (g.val w.val)=0):K=⊤:=by
 let q:G->G⧸K:=QuotientGroup.mk
 let L:(G⧸K)->sD dim:=λ i=>⨆g:G,⨆_:q g=i,IU g.val W
 have l (g:G):IU g.val W≤L (q g):=
  Ll g (Ll rfl lr)
 have n (i:G⧸K):L i≠⊥:=by
  obtain⟨g,rfl⟩:=QS i
  intro h
  apply r
  exact Submodule.map_eq_bot_iff.mp (Ei.mpr ((l g).trans h.le))
 have t:iSup L=⊤:=Tu ((Ju (to_ir d) r).ge.trans
  (Il λ g=>(l g).trans (CG L (q g))))
 have m (g:G) (i:G⧸K):IU g.val (L i)≤L (g•i):=by
  unfold IU L
  rw[Bq]
  apply Il
  intro a
  rw[Bq]
  apply Il
  rintro rfl
  exact(mm g.val a.val W).ge.trans (l (g*a))
 have x (g:G) (i:G⧸K):IU g.val (L i)=L (g•i):=by
  refine la (m g i) ?_
  have c:=m g⁻¹ (g•i)
  rw[BE] at c
  have b:=Submodule.map_mono (f:=g.val.toLinearMap) c
  change IU g.val (IU (g⁻¹).val _)≤_ at b
  rw[<-mm,coe_inv,MC,HQ] at b
  exact b
 have s (i:G⧸K) (g:G) (h:i≠q g⁻¹):
   L i≤lK (p.comp g.val.toLinearMap):=by
  apply Il
  intro a
  apply Il
  rintro rfl
  have b:g*a∉K:=by
   intro e
   apply h
   symm
   exact Qe.mpr (by rw[II];exact e)
  rintro _ ⟨w,k,rfl⟩
  exact z (g*a) b ⟨w,k⟩
 have y:DC L:=by
  rw[ID]
  intro i
  apply Sd.mpr
  intro v A o
  apply O9 (to_ir d) u
  intro g
  by_cases e:i=q g⁻¹
  ·have c:(⨆j,⨆_:j≠i,L j)≤lK (p.comp g.val.toLinearMap):=
    Il λ j=>Il λ h=>s j g (e▸h)
   exact c o
  ·exact s i g e A
 have:=nB d L n y t (λ g i=>⟨_,x g i⟩)
 apply Tu
 intro g _
 have h:=Qe.mp (show q 1=q g from ED _ _)
 simpa using h
end
end
section
open Module
open scoped TensorProduct
section
variable{U W V:Type}[AG U][AG W][AG V]
 [Mo C U][Mo C W][Mo C V]
def Hj(e:U⊗[C] W ≃ₗ[C] V)(l:W→ₗ[C] C):
  V→ₗ[C] U:=(TR C U).toLinearMap.comp
   ((l.lTensor U).comp e.symm.toLinearMap)
lemma HT(e:U⊗[C] W ≃ₗ[C] V)(l:W→ₗ[C] C)(u:U)(w:W):
  Hj e l (e (u⊗ₜ[C] w))=l w•u:=by
 change(TR C U) (l.lTensor U (e.symm (e _)))=_
 rw[e.symm_apply_apply,LinearMap.lTensor_tmul,TensorProduct.rid_tmul]
lemma Pk(e:U⊗[C] W ≃ₗ[C] V)(v:V)
  (h:∀l,Hj e l v=0):v=0:=by
 classical
 let b:=Module.Basis.ofVectorSpace C W
 apply e.symm.injective
 rw[Mz]
 apply(TensorProduct.equivFinsuppOfBasisRight (M:=U) b).injective
 rw[LZ]
 apply Finsupp.ext
 intro i
 rw[TensorProduct.equivFinsuppOfBasisRight_apply]
 exact h (b.coord i)
def Re(e:U⊗[C] W ≃ₗ[C] V)(L:Sm C U):Sm C V:=
 Al C {v|∃u∈L,∃w:W,e (u⊗ₜ[C] w)=v}
lemma rM(e:U⊗[C] W ≃ₗ[C] V){L:Sm C U}{u:U}
  (a:u∈L)(w:W):e (u⊗ₜ[C] w)∈Re e L:=
 Ss ⟨u,a,w,rfl⟩
lemma Jv(e:U⊗[C] W ≃ₗ[C] V)(l:W→ₗ[C] C)(L:Sm C U):
  Re e L≤L.comap (Hj e l):=by
 rw[Re,Aj]
 rintro _ ⟨u,a,w,rfl⟩
 rw[SetLike.mem_coe,Submodule.mem_comap,HT]
 exact L.smul_mem _ a
lemma Rb[NO W](e:U⊗[C] W ≃ₗ[C] V){L:Sm C U}
  (h:Re e L=⊥):L=⊥:=by
 obtain⟨w,c⟩:=EN (0:W)
 obtain⟨l,d⟩:=Oe C c
 apply Ei.mpr
 intro u f
 have v:e (u⊗ₜ[C] w)=0:=by
  have a:=rM e f w
  rw[h,sB] at a
  exact a
 have b:=HT e l u w
 rw[v,Mz,d,one_smul] at b
 exact b.symm
lemma rT[NO W](e:U⊗[C] W ≃ₗ[C] V){L:Sm C U}
  (h:Re e L=⊤):L=⊤:=by
 obtain⟨w,a⟩:=EN (0:W)
 obtain⟨l,b⟩:=Oe C a
 apply Tu
 intro u _
 have v:Hj e l (e (u⊗ₜ[C] w))∈L:=
  Jv e l L (show e (u⊗ₜ[C] w)∈Re e L by rw[h];exact St)
 rwa[HT,b,one_smul] at v
lemma Jw{e:U⊗[C] W ≃ₗ[C] V}{a:U ≃ₗ[C] U}{b:W ≃ₗ[C] W}{g:V ≃ₗ[C] V}
  (h:∀u w,e (a u⊗ₜ[C] b w)=g (e (u⊗ₜ[C] w)))(L:Sm C U):
  (Re e L).map g.toLinearMap=Re e (L.map a.toLinearMap):=by
 apply la
 ·rw[Submodule.map_le_iff_le_comap,Re,Aj]
  rintro _ ⟨u,c,w,rfl⟩
  change g (e (u⊗ₜ[C] w))∈Re e (L.map a.toLinearMap)
  rw[<-h]
  exact rM e (L:=L.map a.toLinearMap) (u:=a u) ⟨u,c,rfl⟩ (b w)
 ·unfold Re
  rw[Aj]
  rintro _ ⟨_,⟨u,c,rfl⟩,w,rfl⟩
  obtain⟨w,rfl⟩:=b.surjective w
  exact⟨_,rM e c w,(h u w).symm⟩
lemma Pu{I:Type}[DecidableEq I](e:U⊗[C] W ≃ₗ[C] V){L:I->Sm C U}
  (h:dI L):dI (λ i=>Re e (L i)):=by
 classical
 apply Dt
 ·rw[ID]
  intro i
  apply Sd.mpr
  intro v a b
  apply Pk e
  intro l
  have c:Hj e l v∈L i:=Jv e l _ a
  have s:(⨆j,⨆_:j≠i,Re e (L j))≤
    (⨆j,⨆_:j≠i,L j).comap (Hj e l):=
   Il λ j=>Il λ d=>(Jv e l (L j)).trans
    (Submodule.comap_mono (Ll j (Ll d lr)))
  exact Sd.mp
   (ID.mp h.submodule_iSupIndep i) _ c (s b)
 ·let M:=⨆i,Re e (L i)
  have ht (w:W):⊤≤M.comap
    (e.toLinearMap.comp ((TensorProduct.mk C U W).flip w)):=by
   rw[<-h.submodule_iSup_eq_top]
   apply Il
   intro i u f
   exact(CG (λ j=>Re e (L j)) i) (rM e f w)
  apply Tu
  intro v a
  clear a
  obtain⟨x,rfl⟩:=e.surjective v
  change e x∈M
  induction x using To with
  | zero=>rw[Mz];exact M.zero_mem
  | tmul u w=>exact ht w (show u∈(⊤:Sm C U) from St)
  | add x y c g=>rw[mA];exact M.add_mem c g
end
end
section
open Module Subgroup
open scoped TensorProduct
section
variable{U W V:Type}[AG U][AG W][AG V]
 [Mo C U][Mo C W][Mo C V]
 {J:Type}[Gr J]{G:Sg (V ≃ₗ[C] V)}
 {p:J→*G}{a:J→*(U ≃ₗ[C] U)}{b:J→*(W ≃ₗ[C] W)}
 {e:U⊗[C] W ≃ₗ[C] V}
def Ta(p:J→*G)(a:J→*(U ≃ₗ[C] U))(b:J→*(W ≃ₗ[C] W))
  (e:U⊗[C] W ≃ₗ[C] V):Prop:=
 ∀j u w,e (a j u⊗ₜ[C] b j w)=(p j).val (e (u⊗ₜ[C] w))
lemma Tf(h:Ta p a b e):
  Ta p b a ((TensorProduct.comm C W U).trans e):=λ j w u=>h j u w
lemma TP[NO W][FD C U](c:primLinear G)(s:Fs p)
  (h:Ta p a b e):primLinear a.range:=by
 constructor
 ·intro L l
  have d (g:G):(Re e L).map g.val.toLinearMap≤Re e L:=by
   obtain⟨j,rfl⟩:=s g
   have f:=KC (K:=L) (g:=a j) (λ v m=>
    l (a.rangeRestrict j) ⟨v,m,rfl⟩)
   rw[Jw (h j),f]
  exact(c.1 _ d).imp (Rb e) (rT e)
 ·rintro r o ⟨L,n,t,u⟩
  apply c.2 r o
  refine⟨λ i=>Re e (L i),λ i h=>n i (Rb e h),Pu e t,?_⟩
  intro g i
  obtain⟨j,rfl⟩:=s g
  obtain⟨k,w⟩:=u (a.rangeRestrict j) i
  exact⟨k,(Jw (h j) _).trans (Ca (Re e) w)⟩
lemma KD{A:Sg (U ≃ₗ[C] U)}{g:A}
  (h:∃c:C,∀v:U,g.val v=c•v):g∈SC A:=by
 obtain⟨c,d⟩:=h
 rw[AH]
 intro a
 apply Se
 apply Et
 intro v
 change a.val (g.val v)=g.val (a.val v)
 rw[d,d,Ms]
lemma scalar_in_prim[IC C][NO V][FD C V]
  (d:irFamily G.subtype){g:G}(f:g∈SC G):∃c:C,∀v,g.val v=c•v:=by
 apply GU d g.val.toLinearMap
 intro a v
 exact Ca (λ t:G=>t.val v) (AH.mp f a).symm
lemma tC[IC C][NO V][FD C V]
  [NO W](f:irFamily G.subtype)(h:Ta p a b e):
  (SC G).comap p≤(SC a.range).comap a.rangeRestrict:=by
 intro j i
 obtain⟨c,k⟩:=scalar_in_prim f (g:=p j) i
 obtain⟨w,m⟩:=EN (0:W)
 have n:b j w≠0:=(map_ne_zero_iff _ (b j).injective).mpr m
 obtain⟨l,o⟩:=Oe C n
 apply KD (g:=a.rangeRestrict j)
 refine⟨c*l w,λ u=>?_⟩
 have d:=Ca (Hj e l) (h j u w)
 rw[HT,o,one_smul,k,Ms,HT,SS] at d
 exact d
lemma Pv[IC C][NO U][FD C U]
  [NO W][FD C W](l:primLinear a.range)(m:primLinear b.range)
  (h:Ta p a b e):
  (SC a.range).comap a.rangeRestrict⊓
   (SC b.range).comap b.rangeRestrict≤(SC G).comap p:=by
 intro j f
 obtain⟨c,i⟩:=scalar_in_prim (prim_ir l) (g:=a.rangeRestrict j) f.1
 obtain⟨d,k⟩:=scalar_in_prim (prim_ir m) (g:=b.rangeRestrict j) f.2
 change ∀u,a j u=c•u at i
 change ∀w,b j w=d•w at k
 apply KD (g:=p j)
 refine⟨c*d,λ v=>?_⟩
 obtain⟨x,rfl⟩:=e.surjective v
 induction x using To with
 | zero=>simp
 | tmul u w=>
  rw[<-h j u w,i,k,TensorProduct.smul_tmul_smul,Ms]
 | add x y n o=>rw[mA,mA,n,o,sa]
lemma tensor_indices[IC C][NO V][FD C V]
  [NO U][FD C U][NO W][FD C W]
  (c:primLinear G)(s:Fs p)(h:Ta p a b e):
  (SC a.range).index∣(SC G).index∧(SC b.range).index∣(SC G).index∧
   (SC G).index≤(SC a.range).index*(SC b.range).index:=by
 let A:=(SC a.range).comap a.rangeRestrict
 let B:=(SC b.range).comap b.rangeRestrict
 have d:(SC G).comap p=A⊓B:=
  la (le_inf (tC (prim_ir c) h) (tC (prim_ir c) (Tf h)))
   (Pv (TP c s h) (TP c s (Tf h)) h)
 have f:A.index=(SC a.range).index:=
  Ao _ a.rangeRestrict_surjective
 have g:B.index=(SC b.range).index:=
  Ao _ b.rangeRestrict_surjective
 rw[<-Ao _ s,d,<-f,<-g]
 exact⟨Ax IL,Ax Rt,index_inf_le⟩
end
end
section
open Module Subgroup
open scoped TensorProduct
section
variable{U W V:Type}[AG U][AG W][AG V]
 [Mo C U][Mo C W][Mo C V]
 {J:Type}[Gr J]{G:Sg (V ≃ₗ[C] V)}
 {p:J→*G}{a:J→*(U ≃ₗ[C] U)}{b:J→*(W ≃ₗ[C] W)}
 {e:U⊗[C] W ≃ₗ[C] V}
def Hk(a:J→*(U ≃ₗ[C] U)){r:ℕ}
  (u:U ≃ₗ[C] Vd r):J→*lD r where
 toFun j:=(u.symm.trans (a j)).trans u
 map_one':=by
  apply Et
  intro x
  rw[MO]
  exact u.apply_symm_apply x
 map_mul':=by
  intro x y
  apply Et
  intro z
  change u (a (x*y) (u.symm z))=u (a x (u.symm (u (a y (u.symm z)))))
  rw[u.symm_apply_apply,Mm,LA]
lemma leftCoord(u:U ≃ₗ[C] Vd 2)
  (h:Ta p a b e):
  Ta p (Hk a u) b
   ((Tc u.symm (LinearEquiv.refl C W)).trans e):=by
 intro j x y
 change e (Tc u.symm (LinearEquiv.refl C W)
  ((u (a j (u.symm x)))⊗ₜ[C] (b j y)))=
  (p j).val (e (Tc u.symm (LinearEquiv.refl C W) (x⊗ₜ[C] y)))
 rw[Tt,Tt,u.symm_apply_apply]
 exact h j _ _
lemma tc{r s:ℕ}(u:U ≃ₗ[C] Vd r)(w:W ≃ₗ[C] Vd s)
  (h:Ta p a b e):
  Ta p (Hk a u) (Hk b w)
   ((Tc u.symm w.symm).trans e):=by
 intro j x y
 change e (Tc u.symm w.symm
  ((u (a j (u.symm x)))⊗ₜ[C] (w (b j (w.symm y)))))=
  (p j).val (e (Tc u.symm w.symm (x⊗ₜ[C] y)))
 rw[Tt,Tt,u.symm_apply_apply,
  w.symm_apply_apply,h j]
lemma tensor_images[IC C][Ft J]
  [FD C V][NO V]{d:ℕ}[NZ d]
  (c:primLinear G)(s:Fs p)(h:Ta p a b e)
  (f:Fr C U=2)(g:Fr C W=d):
  ∃(A:Sg (lD 2)) (B:Sg (lD d)),
   Ft A∧Ft B∧primLinear A∧primLinear B∧
   (SC A).index∣(SC G).index∧(SC B).index∣(SC G).index∧
   (SC G).index≤(SC A).index*(SC B).index:=by
 have:FD C U:=.of_finrank_pos (by rw[f];decide)
 have:FD C W:=.of_finrank_pos (by rw[g];exact Dm d)
 let u:=A9 U (Vd 2) (f.trans (VD 2).symm)
 let w:=A9 W (Vd d) (g.trans (VD d).symm)
 have ht:=tc u w h
 refine⟨(Hk a u).range,(Hk b w).range,?_,?_,
  TP c s ht,TP c s (Tf ht),tensor_indices c s ht⟩
 ·exact fS _ (Hk a u).rangeRestrict_surjective
 ·exact fS _ (Hk b w).rangeRestrict_surjective
end
end
section
open Module Subgroup
open scoped TensorProduct
lemma Py{a b d:ℕ}(g:d=2∨d=4)
  (i:1<a)(l:a<2*d)(e:a*b=2*d):
  (a=2∧b=d)∨(b=2∧a=d):=by
 have j:1<b:=by
  by_contra! h
  have:=Nl a h
  omega
 by_cases f:a=2
 ·left;rw[f] at e;omega
 by_cases c:b=2
 ·right;rw[c] at e;omega
 have:=Nm (by omega:3≤a) (by omega:3≤b)
 omega
lemma cr{U V:Type}[AG U][AG V]
  [Mo C U][Mo C V]{n:ℕ}(e:U⊗[C] V ≃ₗ[C] Vd n):
  Fr C U*Fr C V=n:=by
 calc
  _=Fr C (U⊗[C] V):=Module.finrank_tensorProduct.symm
  _=n:=e.finrank_eq.trans (VD n)
end
section
open Subgroup MulAction
lemma fp{N:Type}[Gr N][Ft N](B:Gt N)
  (d:Nc N=16)(H:Sg (Dn N))
  (m:∀g:H,∀x y,B.b (g.val x) (g.val y)=B.b x y):
  Nc H≤1536:=by
 classical
 obtain⟨u,v,h⟩:=Ik B (by omega)
 let K:=BQ H (u,v)
 have c (g:K):g.val.val u=u∧g.val.val v=v:=
  ⟨Ca pF (BR.mp g.property),
   Ca DY (BR.mp g.property)⟩
 let Z:Set N:=(B.rest u v:Set N) \ {1}
 have z:Nc Z=3:=by
  rw[NE,Set.ncard_sdiff_singleton_of_mem (B.rest u v).one_mem,
   <-NE]
  change Nc (B.rest u v)-1=3
  have:=rC h
  omega
 have e (g:K) (x:N):g.val.val x∈Z↔x∈Z:=by
  have n:=m g.val x u
  have o:=m g.val x v
  rw[(c g).1] at n
  rw[(c g).2] at o
  change(B.b (g.val.val x) u=0∧B.b (g.val.val x) v=0)∧g.val.val x≠1↔
   (B.b x u=0∧B.b x v=0)∧x≠1
  rw[n,o,map_ne_one_iff _ g.val.val.injective]
 let p (g:K):=Equiv.Perm.subtypePerm g.val.val.toEquiv (e g)
 have w:Fi p:=by
  intro g k A
  have r (x:N) (D:x∈B.rest u v):g.val.val x=k.val.val x:=by
   by_cases i:x=1
   ·rw[i,MO,MO]
   exact Ca (λ f:Ep Z=>(f ⟨x,D,i⟩).val) A
  have ht (a:K) (x:N):
    a.val.val (GJ u v (B.b x v) (B.b x u) x)=
    Hh u (B.b x v)*Hh v (B.b x u)*a.val.val x:=by
   simp only[GJ,Hh,Mm,apply_ite (a.val.val),MO,(c a).1,(c a).2]
  apply Se
  apply Se
  apply DK
  intro x
  have j:=r _ (rm h x)
  rw[ht,ht] at j
  exact C8 j
 have E:Nc K≤6:=by
  have s:=Ni p w
  rw[pC,z] at s
  exact s
 have l:K.index≤256:=by
  have t:Nc (C6 H (u,v))≤Nc (N×N):=
   Ni _ BS
  rw[Pd,d,NE,<-DX] at t
  exact t
 rw[<-K.card_mul_index]
 exact Nm E l
end
section
open Module Subgroup
lemma capacity[IC C]{dim:ℕ}[NZ dim]{G:Sg (lD dim)}
  (a:irFamily G.subtype){N:Sg (Proj G)}(n:irFamily (lifted N))
  (K:Sg (Proj G))[Ft K]
  (h:∀g:K,∀x:N,x.val*g.val=g.val*x.val):Nc K≤dim*dim:=by
 have e (g:K) (x:N):∃c:C,∀v,FV x (FV g v)=c•FV g (FV x v):=by
  apply(peq a (Rl x.val*Rl g.val) (Rl g.val*Rl x.val)).mp
  rw[Mm,Mm,Ql,Ql,h g x]
 choose w b using e
 have f:Fi w:=by
  intro x y h
  apply ld a
  exact Kz (Jq a n) _ _ (w x) (b x) (by rw[h];exact b y)
 have l:LI C (λ i:K=>(FV i).toLinearMap):=
  wL (λ j:N=>(FV j).conj.toLinearMap) _ w
   (λ i j=>cW _ _ _ (b i j)) (λ _=>lN _) f
 let:=Ff K
 have d:=l.fintype_card_le_finrank
 rw[<-NC,BT,VD] at d
 exact d
lemma ab_four[IC C]{G:Sg (lD 4)}[Ft G]
  (p:primLinear G){N:Sg (Proj G)}(m:minNormal N)
  (n:irFamily (lifted N))(a:∀x y:N,x*y=y*x):
  (SC G).index≤51840:=by
 have i:=to_ir p
 obtain⟨B,c⟩:=Pg (by decide) i n m a
 have:N.Normal:=m.2.1
 let ρ:Proj G→*Dn N:=Mn
 have k:Nc ρ.ker≤16:=by
  apply capacity i n
  intro g x
  have e:ρ g.val=1:=g.property
  have:g.val*x.val*g.val⁻¹=x.val:=Ca (λ f:Dn N=>(f x).val) e
  exact(MM.mp this).symm
 have r:Nc ρ.range≤1536:=by
  apply fp B (ab_card i n a)
  rintro⟨_,g,rfl⟩ x y
  have e (z:N):PR (FV (ρ g z)*(Rl g).val)
    ((Rl g).val*FV z):=by
   apply(peq i (Rl (ρ g z).val*Rl g) (Rl g*Rl z.val)).mp
   rw[Mm,Mm,Ql,Ql,Ql]
   exact iR _ _
  exact KB (P:=λ z:N=>FV z) (B:=B.b) c (f:=ρ g) e x y
 change Nc (Proj G)≤51840
 rw[<-ρ.ker.card_mul_index,Sk]
 exact(Nm k r).trans (by decide)
end

-- Average matrix coefficients to prove that each irreducible degree divides
-- the group order. In degree eight the exterior square and fourth power
-- have dimensions 28 and 70, so both representations must split.
section
open Module Submodule
variable{U J:Type}[AG U][Mo C U][FD C U]
 [NO U][Gr J]
lemma PH[FI J](R:J→*(U ≃ₗ[C] U))(b:irFamily R)
  (v:U)(f:Md C U)(g h:J):
  (FC J/(Fr C U:C))*(f (R g v)*f (R h v))=
   ∑i:J,f (R (i*g) v)*f (R (i⁻¹*h) v):=by
 classical
 let T:=f.smulRight (R g v)
 let S:U→ₗ[C] U:=∑i:J,(R i).conj T
 have d (i:J) (u:U):(R i).conj T u=R i (T (R i⁻¹ u)):=by
  rw[MI]
  rfl
 obtain⟨c,e⟩:=GU b S (by
  intro j u
  simp only[S,Ad,mS,d]
  refine EF (Equiv.mulLeft j).symm _ _ ?_
  intro i
  change R i (T (R i⁻¹ (R j u)))=R j (R (j⁻¹*i) (T (R (j⁻¹*i)⁻¹ u)))
  rw[Mr,II,Mm R,Mm R,MI R j]
  simp)
 have k:S=c•lI:=lE e
 have l:(Fr C U:C)≠0:=by exact_mod_cast (finrank_pos (R:=C) (M:=U)).ne'
 have t:=Ca (lT C U) k
 simp only[S,mS,LinearMap.trace_conj',T,LR,
  fC,FU,NM,Ms,Ef,
  SM] at t
 have a:=Ca (λ z=>f z) (e (R h v))
 simp only[S,Ad,mS,d,T,Ae,
  Ms,SM] at a
 simp only[Mm R,LA]
 rw[show c=FC J*f (R g v)/Fr C U from(eq_div_iff l).mpr t.symm] at a
 simp only[mc (f (R _ (R g v)))]
 rw[a]
 ring
lemma dim_dvd_card[Ft J](R:J→*(U ≃ₗ[C] U))(b:irFamily R):
  Fr C U∣Nc J:=by
 classical
 let:=Ff J
 rw[NC]
 obtain⟨v,j⟩:=EN (0:U)
 obtain⟨f,l⟩:=Oe C j
 let s:=Sr λ i:J×J=>f (R i.1 v)*f (R i.2 v)
 let L:=Al ℤ s
 have m (g h:J):f (R g v)*f (R h v)∈L:=Ss ⟨(g,h),rfl⟩
 have o:(1:C)∈L:=by simpa[l] using m 1 1
 have c:L≠⊥:=by
  intro h
  rw[h,sB] at o
  exact Oz o
 have p:iI ℤ (FC J/(Fr C U:ℚ)):=by
  apply isIntegral_of_smul_mem_submodule L c (fg_span (SR _))
  intro n d
  induction d using SI with
  | mem n d=>
   obtain⟨⟨g,h⟩,rfl⟩:=d
   rw[<-Rat.cast_smul_eq_qsmul C,SM,Rat.cast_div,RC,
    RC,PH R b]
   exact L.sum_mem λ i _=>m _ _
  | zero=>rw[SZ];exact L.zero_mem
  | add x y _ _ r t=>rw[sa];exact L.add_mem r t
  | smul a n _ h=>rw[smul_comm];exact L.smul_mem a h
 obtain⟨k,e⟩:=IsIntegrallyClosed.algebraMap_eq_of_integral p
 have u:(Fr C U:ℚ)≠0:=by exact_mod_cast (finrank_pos (R:=C) (M:=U)).ne'
 change(k:ℚ)=_ at e
 rw[eq_div_iff u,mc] at e
 have w:(FC J:ℤ)=Fr C U*k:=by exact_mod_cast e.symm
 exact BH.mp ⟨k,w⟩
end
section
open Module
variable{U J:Type}[AG U][Mo C U][Gr J]
def Ow(n:ℕ)(R:J→*(U ≃ₗ[C] U)):
  J→*((⋀[C]^n U) ≃ₗ[C] (⋀[C]^n U)) where
 toFun g:=lM (Em n (R g).toLinearMap)
   (Em n (R g).symm.toLinearMap)
   (by rw[<-EC];simp) (by rw[<-EC];simp)
 map_one':=by
  apply AN
  change Em n (R 1).toLinearMap=lI
  rw[MO]
  exact ei
 map_mul' g h:=by
  apply AN
  change Em n (R (g*h)).toLinearMap=
   (Em n (R g).toLinearMap)∘ₗ (Em n (R h).toLinearMap)
  rw[Mm]
  exact EC _ _
lemma split_wedge[Ft J][FD C U](R:J→*(U ≃ₗ[C] U))
  (b:Fr C U=8)(c:¬7∣Nc J)(n:ℕ)(a:n=2∨n=4):
  ∃W:Sm C (⋀[C]^n U),W≠⊥∧W≠⊤∧
   ∀g:J,∀v∈W,Em n (R g).toLinearMap v∈W:=by
 have e:Fr C (⋀[C]^n U)=Nat.choose 8 n:=by rw[eE,b]
 have:NO (⋀[C]^n U):=finrank_pos_iff.mp (by rw[e];rcases a with rfl|rfl<;>decide)
 have h:¬irFamily (Ow n R):=by
  intro i
  have d:=dim_dvd_card _ i
  rw[e] at d
  exact c (dT (by rcases a with rfl|rfl<;>decide) d)
 unfold irFamily at h
 push Not at h
 obtain⟨W,f,j,ht⟩:=h
 exact⟨W,j,ht,f⟩
end

-- Sylow estimates. Reduction modulo a cyclotomic uniformizer over p
-- has normal p-group kernel in the finite group. For a quotient with no
-- nontrivial normal p-subgroup, choose a self-centralizing abelian normal
-- subgroup in a Sylow subgroup. With r weights, its image has order below
-- p^r. The remaining index divides r factorial by permutation of weights.
section
open Subgroup
open scoped commutatorElement Pointwise
lemma no_pcore{D:Type}[Gr D][Ft D]{N:Sg D}
  (m:minNormal N)(c:Sc (N:Set D)=⊥)
  {p:ℕ}[Fact p.Prime](K:Sg D)[K.Normal](k:Ip p K):
  K=⊥:=by
 have:N.Normal:=m.2.1
 have d:K⊓N=⊥:=by
  by_contra u
  have b:=k.to_le ((m.2.2 _ (by infer_instance) Rt u).trans IL)
  have:NO N:=(N.one_lt_card_iff_ne_bot.mpr m.1)|>Fn.mp
  have ht:=b.bot_lt_center
  apply ht.ne'
  apply Ei.mpr
  intro x e
  have a:(x:D)∈Sc (N:Set D):=by
   rw[An]
   exact λ y f=>Ca Sv ((AH.mp e) ⟨y,f⟩)
  rw[c,mem_bot] at a
  exact Se a
 rw[Ei,<-c,<-Cr]
 exact Ei.mpr ((commutator_le_inf K N).trans d.le)
section
variable{R E:Type}[CR R][XD R][IR R]
 [Ring E][aL R E][Mf R E][MF R E]
 {t:R}
lemma PJ(ht:¬Iu t)(x:E)
  (h:∀n:ℕ,∃y:E,t^n•y=x):x=0:=by
 rw[<-sB R,
  <-Ideal.iInf_pow_smul_eq_bot_of_isTorsionFree (IS {t}) (iT.not.mpr ht)]
 rw[Cq]
 intro n
 obtain⟨y,a⟩:=h n
 rw[Ideal.span_singleton_pow,Submodule.ideal_span_singleton_smul]
 exact(A0 _ _ _).mpr ⟨y,St,a⟩
lemma PK(ht:¬Iu t){x:E}(c:∃a:E,t•a=x-1)
  {m:ℕ}(d:x^m=1)(e:IsCoprime (m:R) t):x=1:=by
 obtain⟨a,f⟩:=c
 obtain⟨r,s,g⟩:=e
 have j:∀i:ℕ,∃b:E,t•b=x^i-1:=by
  intro i
  exact⟨a*∑k∈FR i,x^k,by rw[<-Sa,f,mul_geom_sum]⟩
 choose b l using j
 let S:=∑i∈FR m,b i
 have o:t•S=(∑i∈FR m,x^i)-(m:E):=by
  simp only[S,A8,l,fD,fC,
   Finset.card_range,NM,mO]
 have z:(t•S+(m:E))*(x-1)=0:=by
  rw[o,sub_add_cancel,Gm,d,ss]
 rw[AM,<-NM,<-nN R,
  Sa] at z
 have p:x-1=t•(s•(x-1)-r•(S*(x-1))):=by
  have u:(m:R)•(x-1)=-(t•(S*(x-1))):=el
   ((AC ..).trans z)
  calc
   x-1=(r*m+s*t)•(x-1):=by rw[g,one_smul]
   _=_:=by
    rw[aS,mul_smul,mul_smul,u,SN,smul_comm r t,smul_comm s t,BZ t]
    abel
 apply Sz.mp
 apply PJ ht
 intro n
 induction n with
 | zero=>exact⟨x-1,by simp⟩
 | succ n ih=>
  obtain⟨y,v⟩:=ih
  refine⟨s•y-r•(S*y),?_⟩
  rw[PS,mul_smul,BZ,smul_comm _ s,smul_comm _ r,<-Mc,v]
  exact p.symm
omit [XD R] [IR R] [Mf R E] [MF R E] in
lemma PU(u:R):
  (IS {algebraMap R E u}).IsTwoSided:=by
 constructor
 intro a b d
 rw[Dr] at d ⊢
 obtain⟨c,rfl⟩:=d
 exact⟨c*b,by rw[MA,MA,EX]⟩
lemma congruence_group{J:Type}[Gr J][Ft J]
  (T:J→*E)(i:Fi T)(ht:¬Iu t){p:ℕ}[e:Fact p.Prime]
  (d:t∣(p:R)):
  ∃K:Sg J,K.Normal∧Ip p K∧∀a b:J,
   (∃y:E,t•y=T a-T b)->a*b⁻¹∈K:=by
 let I:Ideal E:=IS {algebraMap R E t}
 have:I.IsTwoSided:=PU t
 let q:J→*E⧸I:=(Im I).toMonoidHom.comp T
 have f (a b:J):q a=q b↔∃y:E,t•y=T a-T b:=by
  change Im I _=Im I _↔_
  rw[Ideal.Quotient.eq,Dr]
  simp only[aD,EX]
 refine⟨q.ker,Ii,?_,λ a b h=>?_⟩
 ·intro g
  obtain⟨k,m,j,l⟩:=Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g.val).ne' p e.out.ne_one
  have n:q (g.val^p^k)=q 1:=by rw[Mp,show q g.val=1 from g.property,Op,MO]
  have c:=(f _ _).mp n
  rw[MO] at c
  refine⟨k,Se (i ?_)⟩
  change T (g.val^p^k)=T 1
  rw[MO]
  apply PK (m:=m) ht c
  ·rw[<-Mp,<-Pm,<-l,PO,MO]
  ·exact((e.out.coprime_iff_not_dvd.mpr j).symm.cast (R:=R)).of_isCoprime_of_dvd_right d
 ·rw[Mk,Mm,(f a b).mpr h,<-Mm,MC,MO]
end
end
section
open Module Submodule
open scoped Pointwise
variable{R:Type}[CR R][XD R][IR R]
 {t:R}[hp:(IS {t}).IsMaximal]
lemma PX{I U:Type}[FI I][AG U][Mo R U]
  [Mf R U](ht:t≠0)
  (f:I->U)(l:LI (R⧸IS {t})
   (λ i=>(AL (f i):Qt t U))):
  LI R f:=by
 classical
 have u:¬Iu t:=iT.not.mp hp.ne_top
 have step (a:I->R) (e:∑i,a i•f i=0):∀i,t∣a i:=by
  have g:(∑i,Im (IS {t}) (a i)•
    (AL (f i):Qt t U))=0:=by
   let q:=(t•(⊤:Sm R U)).mkQ
   change(∑i,q (a i•f i))=0
   rw[<-mS,e,Mz]
  intro i
  exact A7.mp (IM.mp
   (Bj.mp l _ g i))
 rw[Bj]
 intro a e i
 by_contra m
 have d (n:ℕ) (b:I->R) (j:∑i,b i•f i=0):t^n∣b i:=by
  induction n generalizing b with
  | zero=>simp
  | succ n ih=>
   choose c k using step b j
   have g:t•(∑i,c i•f i)=(0:U):=by
    rw[A8]
    simp only[SS,<-k]
    exact j
   have v:=ih c ((sz.mp g).resolve_left ht)
   rw[PS,k]
   exact ML _ v
 exact FiniteMultiplicity.not_iff_forall.mpr (λ n=>d n a e)
  (.of_not_isUnit u m)
lemma mb{I:Type}[FI I](ht:t≠0)
  (a:Ft (R⧸IS {t}))(M:Sm R (I->R)):
  Ft (Qt t M)∧Nc (Qt t M)≤
   Nc (R⧸IS {t})^FC I:=by
 classical
 let K:=R⧸IS {t}
 let:Field K:=Ideal.Quotient.field _
 let Q:=Qt t M
 have:MF K Q:=by
  let:Tr R K Q:=⟨λ r k z=>by
   obtain⟨u,rfl⟩:=Ideal.Quotient.mk_surjective k
   obtain⟨v,rfl⟩:=(t•(⊤:Sm R M)).mkQ_surjective z
   change AL ((r*u)•v)=
    (AL (r•(u•v)):Qt t M)
   rw[mul_smul]⟩
  exact Module.Finite.of_restrictScalars_finite R K Q
 have d:Ft Q:=Module.finite_of_finite K
 let b:=C7 K Q
 choose f e using λ i=>(t•(⊤:Sm R M)).mkQ_surjective (b i)
 have g:LI R f:=by
  apply PX ht
  have h:(λ i=>(AL (f i):Qt t M))=b:=funext e
  rw[h]
  exact b.linearIndependent
 have c:=(g.map' M.subtype (Submodule.ker_subtype M)).fintype_card_le_finrank
 rw[FF,Cd] at c
 refine⟨d,?_⟩
 change Nc Q≤Nc K^FC I
 rw[Module.natCard_eq_pow_finrank (K:=K)]
 exact Nr (NP) c
end
section
open Subgroup
open scoped commutatorElement
lemma KF{J:Type}[Gr J][Ft J]{p:ℕ}[Fact p.Prime]
  (m:Ip p J):
  ∃A:Sg J,A.Normal∧Ce A∧Sc (A:Set J)≤A:=by
 classical
 have:Gn J:=m.isNilpotent
 let P (A:Sg J):=A.Normal∧Ce A
 obtain⟨A,i⟩:=El P (λ A=>Nc J-Nc A)
  ⟨⊥,Ii,Ii⟩
 obtain⟨j,o⟩:=i.1
 refine⟨A,j,o,?_⟩
 let C':=Sc (A:Set J)
 suffices h:∀n,C'⊓Dg J n≤A by
  simpa using h (Gc J)
 intro n
 induction n with
 | zero=>simp
 | succ n ih=>
  rintro x ⟨c,d⟩
  let s:=insert x (A:Set J)
  have a:A≤closure s:=λ y b=>subset_closure (Set.mem_insert_of_mem _ b)
  have r:(closure s).Normal:=by
   rw[<-normalizer_eq_top_iff]
   apply Tu
   rw[le_normalizer_closure_iff]
   rintro g _ y (t|b)
   ·subst y
    have k:⁅x,g⁆∈A:=ih ⟨EW c (mem_top g)|>
     (commutator_le_left C' ⊤),BU.mp d g⟩
    have e:=(closure s).mul_mem ((closure s).inv_mem (a k))
     (subset_closure (Do x (A:Set J)))
    rw[CD] at e
    convert e using 1
    group
   ·exact a (j.conj_mem y b g)
  have f:Ce (closure s):=by
   apply isMulCommutative_closure
   rintro y (rfl|b) z (rfl|l)
   ·rfl
   ·exact((An.mp c) z l).symm
   ·exact(An.mp c) y b
   ·exact sC b l
  have k:=LG (i.not_lt (show P (closure s) from⟨r,f⟩))
  have e:=(closure s).card_le_card_group
  have u:=SG a (by omega)
  exact u.symm▸subset_closure (Do x (A:Set J))
end
section
open Module
variable{J U:Type}[Gr J][AG U][Mo C U]
 (T:J→*End C U)
abbrev WS(w:J->C):=⨅i:J,Me (T i) (w i)
abbrev We:={w:J->C//WS T w≠⊥}
lemma Wm{w:J->C}{v:U}:
  v∈WS T w↔∀x:J,T x v=w x•v:=by
 simp only[WS,Cq,Mi]
lemma Wv(w:We T):
  ∃v:U,v≠0∧∀x:J,T x v=w.val x•v:=by
 obtain⟨v,a,n⟩:=(sI _).mp w.property
 exact⟨v,n,(Wm T).mp a⟩
lemma Wo(w:We T):w.val 1=1:=by
 obtain⟨v,h,a⟩:=Wv T w
 apply si C h
 dsimp only
 rw[<-a,MO,Aa,one_smul]
lemma wM(w:We T)(a b:J):w.val (a*b)=w.val a*w.val b:=by
 obtain⟨v,h,c⟩:=Wv T w
 apply si C h
 dsimp only
 rw[<-c,Mm,Ma,c,Ms,c,SS,mc]
lemma wP(w:We T)(a:J)(n:ℕ):w.val (a^n)=w.val a^n:=by
 induction n with
 | zero=>simp only[PZ,Wo]
 | succ n ih=>rw[pS,wM,ih,pS]
variable[FD C U]
lemma WL:Ft (We T)∧Nc (We T)≤Fr C U:=by
 classical
 choose v a e using Wv T
 have i:LI C v:=by
  rw[BF]
  intro s
  exact wL T _ (λ w:s=>w.val.val)
   (λ w=>e w.val) (λ w=>a w.val)
   (λ _ _ h=>Se (Se h))
 have f:=i.finite
 let:=Ff (We T)
 exact⟨f,by rw[NC];exact i.fintype_card_le_finrank⟩
omit [FD C U] in
lemma lp{g:End C U}{n:ℕ}(a:n≠0)(b:g^n=1):
  g.IsSemisimple:=by
 apply End.isSemisimple_of_squarefree_aeval_eq_zero
  (Polynomial.separable_X_pow_sub_C (1:C) (show(n:C)≠0 by exact_mod_cast a) Oz).squarefree
 simp[b]
lemma WT[Ft J](c:∀a b:J,a*b=b*a):
  (⨆w:We T,WS T w.val)=⊤:=by
 have s (i:J):=lp (g:=T i) (NP (α:=J)).ne'
  (by rw[<-Mp,Po,MO])
 have h:=End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
  T (λ i j _=>by change T i*T j=T j*T i;rw[<-Mm,<-Mm,c])
  (λ i=>End.iSup_maxGenEigenspace_eq_top (T i))
 refine Tu ?_
 rw[<-h]
 apply Il
 intro w
 simp only[λ i=>(s i).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]
 by_cases h:WS T w=⊥
 ·exact h.le.trans bot_le
 exact CG (λ a:We T=>WS T a.val) ⟨w,h⟩
lemma wE[Ft J](c:∀a b:J,a*b=b*a){f g:End C U}
  (h:∀w:We T,∀v∈WS T w.val,f v=g v):f=g:=by
 rw[<-Sz,<-A3,Eg,<-WT T c]
 refine Il λ w v d=>LK.mpr ?_
 exact Sz.mpr (h w v d)
section
variable(A:Sg J)[A.Normal]
abbrev Wr:=T.comp A.subtype
omit [FD C U] in
lemma PY(g:J)(w:We (Wr T A)):
  WS (Wr T A) (λ a=>w.val (Mn g⁻¹ a))≠⊥:=by
 obtain⟨v,h,b⟩:=Wv (Wr T A) w
 apply(sI _).mpr
 refine⟨T g v,(Wm _).mpr ?_,?_⟩
 ·intro a
  rw[<-Ms,<-b,<-Ma]
  change _=(T g*T (g⁻¹*a.val*(g⁻¹)⁻¹)) v
  rw[<-Mm,II,<-MA,<-MA,MC,Om,Mm]
  rfl
 ·intro e
  apply h
  simpa[<-Ma,<-Mm] using Ca (T g⁻¹) e
def Wp:J→*Ep (We (Wr T A)):=by
 let f:=λ g (w:We (Wr T A))=>
  (⟨_,PY T A g w⟩:We (Wr T A))
 have o (w):f 1 w=w:=by
  apply Se
  funext a
  simp[f]
 have m (g h:J) (w):f (g*h) w=f g (f h w):=by
  apply Se
  funext a
  simp[f]
 exact{
  toFun:=λ g=>⟨f g,f g⁻¹,λ w=>by rw[<-m,Ic,o],
   λ w=>by rw[<-m,MC,o]⟩
  map_one':=Ee o
  map_mul':=λ g h=>Ee (m g h)}
lemma Wk[Ft J](k:Fi T)(n:Ce A)
  (c:Sc (A:Set J)≤A):(Wp T A).ker≤A:=by
 intro x l
 have h:Wp T A x=1:=l
 apply c
 rw[Subgroup.mem_centralizer_iff]
 intro a c
 suffices m:T (x⁻¹*a*x)=T a by
  have d:=k m
  calc
   a*x=x*(x⁻¹*a*x):=by group
   _=x*a:=by rw[d]
 apply wE (Wr T A) (λ a b=>Se (sC a.property b.property))
 intro w v e
 have g:=Ca (λ f:Ep (We (Wr T A))=>(f w).val ⟨a,c⟩) h
 change w.val (Mn x⁻¹ ⟨a,c⟩)=w.val ⟨a,c⟩ at g
 have i:=(Wm _).mp e (Mn x⁻¹ ⟨a,c⟩)
 rw[g] at i
 have j:=i.trans ((Wm _).mp e ⟨a,c⟩).symm
 change T (x⁻¹*a*(x⁻¹)⁻¹) v=T a v at j
 rwa[II] at j
end
end
section
open Module Submodule
open scoped Pointwise
variable{R E J G D U:Type}[CR R][Ring E][aL R E][Gr J][Gr G][Gr D]
 [AG U][Mo C U]
abbrev Ws(R:Type)[CR R][aL R E](f:J→*E):=
 Al R (Sr f)
def wA(R:Type)[CR R][aL R E](f:J→*E):Su R E:=by
 have h:(Ws R f)*(Ws R f)≤Ws R f:=by
  rw[Ws,span_mul_span]
  apply span_mono
  rintro _ ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
  exact⟨x*y,Mm f x y⟩
 exact(Ws R f).toSubalgebra (Ss ⟨1,MO f⟩)
  (λ _ _ a b=>h (mul_mem_mul a b))
lemma wm(R:Type)[CR R][aL R E](f:J→*E)(x:J):
  f x∈Ws R f:=Ss ⟨x,rfl⟩
variable[XD R][IR R]{t:R}{p:ℕ}[hp:Fact p.Prime]
 [Ft G][Ft D]{N:Sg D}
variable(T:G→*End C U)(ι:J→*G)
omit [XD R] [IR R] [Ft G] in
lemma P0[aL R C][aL R (End C U)][Tr R C (End C U)]
  (f:J→*((We (T.comp ι))->R))(e:∀a i,algebraMap R C (f a i)=i.val a)
  (u:(We (T.comp ι))->R)(g:u∈Ws R f):
  ∃x∈Ws R T,∀i:(We (T.comp ι)),∀v∈WS (T.comp ι) i.val,
   x v=(algebraMap R C (u i))•v:=by
 induction g using SI with
 | mem z j=>
  obtain⟨a,rfl⟩:=j
  exact⟨T (ι a),wm R T _,λ i v c=>(e a i).symm▸(Wm _).mp c a⟩
 | zero=>exact⟨0,zero_mem _,λ _ _ _=>by simp⟩
 | add x y _ _ ih ik=>
  obtain⟨a,d,ea⟩:=ih
  obtain⟨b,k,eb⟩:=ik
  exact⟨a+b,add_mem d k,λ i v c=>by rw[lA,ea i v c,eb i v c,
   PA,mA,aS]⟩
 | smul r x _ ih=>
  obtain⟨a,d,ea⟩:=ih
  refine⟨r•a,smul_mem _ _ d,λ i v c=>?_⟩
  rw[<-IsScalarTower.algebraMap_smul C r a,La,
   ea i v c,Dy,SM,Mm,SS]
end
section
open Module Submodule
open scoped Pointwise
variable{R I J D:Type}[CR R][Gr J][Gr D][FI I]
 {t:R}{p:ℕ}[hp:Fact p.Prime]
 (f:J→*(I->R))(g:J→*D)
lemma dB[XD R][IR R][Ft D][nO I]
  [h:(IS {t}).IsMaximal]
  (ht:t≠0)(k:Nc (R⧸IS {t})=p)
  (l:∀a i,t∣f a i-1)
  (m:∀a b:J,∀y∈Ws R f,t•y=f a-f b->g a=g b):
  Nc g.range<p^FC I:=by
 classical
 let M:=Ws R f
 let Q:=Qt t M
 obtain⟨A,d⟩:=mb ht
  (Nz (k.trans_ne hp.out.ne_zero)) M
 rw[k] at d
 let q:=(t•(⊤:Sm R M)).mkQ
 choose a e using λ x:g.range=>x.property
 let u:g.range->M:=λ x=>⟨f (a x),wm R f _⟩
 have n:Fi (q∘u):=by
  intro x y o
  have v:=(Submodule.Quotient.eq _).mp (show q (u x)=q (u y) from o)
  obtain⟨w,_,c⟩:=(A0 _ _ _).mp v
  exact Se ((e x).symm.trans ((m _ _ w.val w.property
   (Ca Sv c)).trans (e y)))
 have z:(0:Q)∉Sr (q∘u):=by
  rintro⟨x,r⟩
  have v:=(Submodule.Quotient.mk_eq_zero _).mp (show q (u x)=0 from r)
  obtain⟨w,_,c⟩:=(A0 _ _ _).mp v
  let i:I:=CA _
  have s:t∣f (a x) i:=⟨w.val i,(Cf (Ca Sv c) i).symm⟩
  have j:=dvd_sub s (l (a x) i)
  rw[sc] at j
  exact h.ne_top (iT.mpr (isUnit_of_dvd_one j))
 apply lt_of_lt_of_le _ d
 let:=Ff g.range
 let:=Ff Q
 change Nc g.range<Nc Q
 rw[NC,NC]
 exact Fintype.card_lt_of_injective_of_notMem _ n z
lemma P1(d:t∣(p:R))(w:∀a i,t∣f a i-1)
  (A:∀a b:J,∀y∈Ws R f,t•y=f a-f b->g a=g b)
  (a:J)(k:ℕ)(n:Nc (Sr (f a))≤p^k):
  g a^p^k=1:=by
 classical
 let B:=wA R f
 let x:B:=⟨f a,wm R f _⟩
 let u:=algebraMap R B
 let q:=Im (IS {u t})
 have c (r:R) (E:t∣r):q (u r)=0:=by
  exact IM.mpr (A7.mpr (map_dvd u E))
 have F:q (x^(p^k)-1)=0:=by
  suffices h:∀(C':Type) [CR C'] (e:B→+*C'),
    (∀r,t∣r->e (u r)=0)->e (x^(p^k)-1)=0 from
   h (B⧸IS {u t}) q c
  intro C' _ q c
  rcases subsingleton_or_nontrivial C' with h|h
  ·exact ED _ _
  have:CharP C' p:=
   (CharP.charP_iff_prime_eq_zero hp.out).mpr (by simpa only[map_natCast] using c _ d)
  let s:=Finset.univ.image (f a)
  have G:s.card≤p^k:=by
   rw[NC,<-EG,Set.toFinset_range] at n
   exact n
  have j:∏z∈s,(x-u z)=0:=by
   apply Se
   change B.val (∏z∈s,(x-u z))=B.val 0
   rw[map_prod,Mz]
   funext i
   rw[Finset.prod_apply]
   exact Finset.prod_eq_zero (FM (f a) (fU i))
    (show f a i-f a i=(0:R) from ss _)
  have H:(q x-1)^s.card=0:=by
   refine(CI (s:=s) (q x-1)).symm.trans ?_
   refine Eq.trans ?_ ((Ca q j).trans (Mz q))
   refine Eq.trans ?_ (map_prod q (λ z=>x-u z) s).symm
   refine Bz rfl ?_
   intro z j
   obtain⟨i,_,rfl⟩:=CY.mp j
   have o:=c _ (w a i)
   rw[MS,MO,MS,MO,Sz] at o
   rw[MS,o]
  have l:=pow_eq_zero_of_le G H
  rw[MS,Mp,MO]
  have v:=(sub_pow_char_pow (p:=p) (q x) 1 k).symm.trans l
  rw[Op] at v
  exact v
 obtain⟨y,K⟩:=A7.mp (IM.mp F)
 rw[<-Mp,<-MO g]
 apply A _ _ y.val y.property
 rw[Mp,MO]
 have m:t•y=x^(p^k)-1:=(aD t y).trans K.symm
 exact Ca Sv m
end
section
open Module Submodule
open scoped NumberField
open IsCyclotomicExtension.Rat NumberField
variable{J G D U:Type}[Gr J][Gr G][Gr D][AG U][Mo C U]
 [Ft J][Ft G][Ft D][FD C U][NO U]
 {N:Sg D}{p:ℕ}[hp:Fact p.Prime]
def dR(T:J→*End C U)(g:J→*D)(p:ℕ):Prop:=
  Nc g.range<p^Nc (We T)∧
  ∀(a:J) (k:ℕ),Nc (Sr (λ w:We T=>w.val a))≤p^k->
   g a^p^k=1
end
section
open Subgroup
def coreFree(D:Type)[Gr D](p:ℕ):Prop:=
 ∀K:Sg D,∀[K.Normal],Ip p K->K=⊥
lemma P2{D:Type}[Gr D]{p:ℕ}[Fact p.Prime](h:coreFree D p)
  (K:Sg D)[K.Normal]:coreFree K p:=by
 let S:={M:Sg K|M.Normal∧Ip p M}
 let C':=sSup S
 have c:Ip p C':=Sylow.sSup_of_normal S (λ _ a=>a.2) (λ _ a=>a.1)
 have n:C'.Characteristic:=by
  apply Fg.mpr
  intro f
  apply map_le_iff_le_comap.mpr
  apply sSup_le
  intro M m
  apply map_le_iff_le_comap.mp
  exact le_sSup (show M.map f.toMonoidHom∈S from
   ⟨m.1.map _ f.surjective,m.2.map _⟩)
 have o:(C'.map K.subtype).Normal:=by
  refine⟨?_⟩
  rintro _ ⟨x,b,rfl⟩ y
  exact⟨Mn y x,
   (Fg.mp n (Mn y)) ⟨_,b,rfl⟩,rfl⟩
 have d:=h _ (c.map K.subtype)
 intro M m ht
 apply Ei.mpr
 intro x b
 have e:x∈C':=(show M≤C' from le_sSup (show M∈S from⟨m,ht⟩)) b
 exact mem_bot.mpr (Se (mem_bot.mp (d▸(show x.val∈C'.map K.subtype from⟨x,e,rfl⟩))))
end
section
open Module Submodule
open scoped Pointwise
variable{R E J G D U:Type}[CR R][Ring E][aL R E][Gr J][Gr G][Gr D]
 [AG U][Mo C U]
variable[XD R][IR R]{t:R}{p:ℕ}[hp:Fact p.Prime]
 [Ft G][Ft D]{N:Sg D}
omit [Ft D] in
lemma P3[Mf R E](T:G→*E)(i:Fi T)
  (q:G→*D)(s:Fs q)(n:coreFree D p)(ht:¬Iu t)
  (c:t∣(p:R)){a b:G}{x:E}(e:x∈Ws R T)(f:t•x=T a-T b):
  q a=q b:=by
 let B:=wA R T
 let T':G→*B:=T.codRestrict B (wm R T)
 have d:Fi T':=λ x y h=>i (Ca Sv h)
 have:MF R B:=Module.Finite.of_fg (Submodule.fg_span (SR T))
 obtain⟨K,k,u,h⟩:=congruence_group T' d ht c
 have:(K.map q).Normal:=k.map q s
 have g:=n (K.map q) (u.map q)
 rw[<-mo,<-MI,<-Mm]
 exact EY.mp (g▸(show q (a*b⁻¹)∈K.map q from
  ⟨a*b⁻¹,h a b ⟨⟨x,e⟩,Se f⟩,rfl⟩))
end
section
open Module Submodule
open scoped NumberField
open IsCyclotomicExtension.Rat NumberField
variable{J G D U:Type}[Gr J][Gr G][Gr D][AG U][Mo C U]
 [Ft J][Ft G][Ft D][FD C U][NO U]
 {N:Sg D}{p:ℕ}[hp:Fact p.Prime]
lemma P4(T:G→*End C U)(E:Fi T)
  (q:G→*D)(F:Fs q)(j:coreFree D p)
  (ι:J→*G)(o:∀a b:J,a*b=b*a)
  {n:ℕ}(H:Nc J∣n)(R:Type)[CR R][XD R][IR R]
  (σ:R→+*C)(c:Fi σ)(t:R)[h:(IS {t}).IsMaximal]
  (ht:t≠0)(d:t∣(p:R))(K:Nc (R⧸IS {t})=p)
  (L:∀z:C,z^n=1->∃x:R,σ x=z∧t∣x-1):
  dR (T.comp ι) (q.comp ι) p:=by
 classical
 let:aL R C:=σ.toAlgebra
 let:aL R (End C U):=Algebra.compHom (End C U) σ
 have:Tr R C (End C U):=IsScalarTower.of_algebraMap_eq λ _=>rfl
 have:Mf R C:=Module.isTorsionFree_iff_algebraMap_injective.mpr c
 have:Mf R (End C U):=Mf.trans C
 let I:=We (T.comp ι)
 have:nO I:=by
  by_contra! V
  have g:=WT (T.comp ι) o
  exact bot_ne_top ((iSup_of_empty _).symm.trans g)
 have:Ft I:=(WL (T.comp ι)).1
 let:=Ff I
 have M (a:J) (w:I):(w.val a)^n=1:=by
  rw[<-wP,oO.mp (Oc a|>.trans H),Wo]
 choose u e r using λ a w=>L _ (M a w)
 let f:J→*(I->R):={
  toFun:=u
  map_one':=funext λ i=>c (by rw[e,Wo,CJ,MO])
  map_mul':=λ x y=>funext λ i=>c (by rw[e,wM,DL,Mm,e,e])}
 have s (a b:J) (y:I->R) (O:y∈Ws R f) (ey:t•y=f a-f b):
   q (ι a)=q (ι b):=by
  obtain⟨x,P,ex⟩:=P0 T ι f e y O
  apply P3 T E q F j (iT.not.mp h.ne_top) d P
  apply wE (T.comp ι) o
  intro w v l
  have A:∀a,σ (f a w)=w.val a:=λ a=>e a w
  have S:t*y w=f a w-f b w:=Cf ey w
  change(σ t)•x v=(T.comp ι) a v-(T.comp ι) b v
  rw[ex w v l,(Wm _).mp l a,(Wm _).mp l b,SS,<-AJ]
  change(σ t*σ (y w))•v=_
  rw[<-Mm,S,MS,A,A]
 refine⟨?_,λ a k B=>P1 f (q.comp ι) d r s a k ?_⟩
 ·change _<p^Nc I
  rw[NC (α:=I)]
  exact dB f (q.comp ι) ht K r s
 ·have m:(λ w:I=>w.val a)=σ∘f a:=funext λ w=>(e a w).symm
  rw[m,Set.range_comp,NE,Si _ c] at B
  exact B
lemma dc(T:G→*End C U)(e:Fi T)
  (q:G→*D)(s:Fs q)(f:coreFree D p)
  (ι:J→*G)(g:∀a b:J,a*b=b*a)(j:Ip p J):
  dR (T.comp ι) (q.comp ι) p:=by
 obtain⟨k,l⟩:=iC.mp j
 let K:=CyclotomicField (p^(k+1)) ℚ
 have:IsCyclotomicExtension {p^(k+1)} ℚ K:=
  CyclotomicField.isCyclotomicExtension (p^(k+1)) ℚ
 have c:=IsCyclotomicExtension.zeta_spec (p^(k+1)) ℚ K
 let σ:=(EZ:K→ₐ[ℚ] C).toRingHom.comp (algebraMap (𝓞 K) K)
 have d:Fi σ:=(EZ:K→ₐ[ℚ] C).injective.comp
  RingOfIntegers.coe_injective
 have:(IS {c.toInteger-1}).IsMaximal:=
  (isPrime_span_zeta_sub_one p k c).isMaximal (span_zeta_sub_one_ne_bot p k c)
 refine P4 T e q s f ι g (n:=p^(k+1))
  (by rw[l,pS];exact dvd_mul_right _ _)
  (𝓞 K) σ d (c.toInteger-1) c.zeta_sub_one_prime.ne_zero
  (A7.mp (p_mem_span_zeta_sub_one p k c)) ?_ ?_
 ·rw[<-Submodule.cardQuot_apply,<-Ideal.absNorm_apply]
  exact absNorm_span_zeta_sub_one p k c
 ·intro z m
  obtain⟨i,_,e⟩:=(c.toInteger_isPrimitiveRoot.map_of_injective d).eq_pow_of_pow_eq_one m
  exact⟨c.toInteger^i,(Mp σ _ _).trans e,sub_one_dvd_pow_sub_one _ _⟩
end
section
open Module Subgroup
variable{p:ℕ}[Fact p.Prime]{G D U:Type}[Gr G][Ft G][Gr D][Ft D]
 [AG U][Mo C U][FD C U][NO U]
lemma group_estimate(T:G→*End C U)(i:Fi T)
  (q:G→*D)(s:Fs q)(z:q.ker≤SC G)
  (n:coreFree D p)
  (P:Sylow p G):
  ∃A:Sg P,∃_hA:A.Normal,Ce A∧
   Sc (A:Set P)≤A∧
   dR (Wr (T.comp P.toSubgroup.subtype) A) ((q.comp P.toSubgroup.subtype).comp A.subtype) p∧
   Nc (We (Wr (T.comp P.toSubgroup.subtype) A))≤(Fr C U)∧
   A.index∣(Nc (We (Wr (T.comp P.toSubgroup.subtype) A))).factorial∧
   p^(Nc D).factorization p=
    Nc ((q.comp P.toSubgroup.subtype).comp A.subtype).range*A.index:=by
 obtain⟨A,d,u,e⟩:=KF P.isPGroup'
 have f:Fi (T.comp P.toSubgroup.subtype):=i.comp P.toSubgroup.subtype_injective
 have g:=dc T i q s n (P.toSubgroup.subtype.comp A.subtype)
  (λ a b=>Se (sC a.property b.property)) (P.isPGroup'.to_subgroup A)
 refine⟨A,d,u,e,g,?_,?_,?_⟩
 ·exact(WL (Wr (T.comp P.toSubgroup.subtype) A)).2
 ·have v:=Ax (Wk (T.comp P.toSubgroup.subtype) A f u e)
  have:=(WL (Wr (T.comp P.toSubgroup.subtype) A)).1
  rw[Sk] at v
  rw[<-pC]
  exact v.trans (card_subgroup_dvd_card _)
 ·have k:(q.comp P.toSubgroup.subtype).ker≤A:=by
   intro x j
   have l:x.val∈SC G:=z j
   exact e (An.mpr λ a _=>
    Se ((AH.mp l) a.val))
  rw[<-(P.mapSurjective s).card_eq_multiplicity,DG]
  have c:(q.comp P.toSubgroup.subtype).range=P.toSubgroup.map q:=by
   rw[Cp,range_subtype]
  rw[<-c,<-Sk,<-Ix k,relIndex_ker,
   Cp,range_subtype]
lemma group_syl(T:G→*End C U)(i:Fi T)
  (q:G→*D)(s:Fs q)(z:q.ker≤SC G)
  (n:coreFree D p)
  :
  (Nc D).factorization p<(Fr C U)+((Fr C U).factorial.factorization p):=by
 let P:Sylow p G:=CA _
 obtain⟨A,l,u,m,f,w,g,d⟩:=group_estimate T i q s z n P
 have e:A.index∣Nc P:=A.index_dvd_card
 obtain⟨k,j⟩:=iC.mp P.isPGroup'
 obtain⟨a,_,b⟩:=(nP (Fo:p.Prime)).mp (j▸e:A.index∣p^k)
 have c:a≤(Fr C U).factorial.factorization p:=
  (Nf (Fo:p.Prime)
   (CK (Fr C U)).ne').mp (b▸(g.trans (NF w)))
 apply(NR (Fo:p.Prime).one_lt).mp
 rw[d,B8,b]
 exact mP
  (f.1.trans_le (Nr (Fo:p.Prime).pos w))
  (Nr (Fo:p.Prime).pos c) (Nat.zero_le _) (pow_pos (Fo:p.Prime).pos _)
end
section
open Subgroup
variable{p d:ℕ}[Fact p.Prime]{G:Sg (lD d)}[Ft G]
def GM(G:Sg (lD d)):G→*MD d where
 toFun g:=g.val.toLinearMap
 map_one':=rfl
 map_mul' _ _:=rfl
lemma GI(G:Sg (lD d)):Fi (GM G):=
 λ _ _ h=>Se (Et (Lf h))
abbrev pM(P:Sylow p G):=(GM G).comp P.toSubgroup.subtype
abbrev pQ(P:Sylow p G):=(qmap G).comp P.toSubgroup.subtype
lemma syl_estimate[NZ d]{N:Sg (Proj G)}
  (m:minNormal N)(c:Sc (N:Set (Proj G))=⊥)
  (P:Sylow p G):
  ∃A:Sg P,∃_hA:A.Normal,Ce A∧
   Sc (A:Set P)≤A∧
   dR (Wr (pM P) A) ((pQ P).comp A.subtype) p∧
   Nc (We (Wr (pM P) A))≤d∧
   A.index∣(Nc (We (Wr (pM P) A))).factorial∧
   p^(Nc (Proj G)).factorization p=
    Nc ((pQ P).comp A.subtype).range*A.index:=by
 have h:=group_estimate (GM G) (GI G) (qmap G) (Qs _)
  (Qm _).le (λ K _=>no_pcore m c K) P
 rw[VD] at h
 exact h
lemma syl_bound[NZ d]{N:Sg (Proj G)}
  (m:minNormal N)(c:Sc (N:Set (Proj G))=⊥)
  (p s:ℕ)[h:Fact p.Prime](a:¬p^(s+1)∣d.factorial):
  (Nc (Proj G)).factorization p<d+s:=by
 have ht:=group_syl (p:=p) (GM G) (GI G) (qmap G) (Qs _)
  (Qm _).le (λ K _=>no_pcore m c K)
 rw[VD] at ht
 have b:d.factorial.factorization p<s+1:=Lg λ l=>
  a ((h.out.pow_dvd_iff_le_factorization (CK d).ne').mpr l)
 omega
end

-- Degree four. Extremal diagonal subgroups yield coordinate reflections.
-- Test products of two such reflections and use moments of their axes.
-- The kernel checks exclude the order-five reflections. Order-three
-- reflections force rational overlaps, restricting the 5-part.
section
open NumberField IntermediateField
open scoped ComplexConjugate
lemma fi{K:Type}[Field K]{a:K}(h:Io a):
  Io a⁻¹:=by
 obtain⟨n,b,e⟩:=h.exists_pow_eq_one
 exact iO.mpr ⟨n,b,by rw[iP,e,B9]⟩
lemma KG{K:Type}[Field K]{a:K}(h:Io a)(σ:K→+*C):
  Io (σ a):=by
 obtain⟨n,b,e⟩:=h.exists_pow_eq_one
 exact iO.mpr ⟨n,b,by rw[<-Mp,e,MO]⟩
lemma fn{a:C}(h:Io a):a≠0:=by
 intro b
 have:=h.norm_eq_one
 rw[b,norm_zero] at this
 exact ZO this
def cd{K:Type}[Field K](a:K):=2-(a+a⁻¹)
lemma KH{a:C}(b:Io a):
  ∃x:ℝ,0≤x∧cd a=x:=by
 have n:‖a‖=1:=b.norm_eq_one
 refine⟨2-2*a.re,by linarith[a.re_le_norm],?_⟩
 have i:a⁻¹=conj a:=by simp[Complex.inv_def,Complex.normSq_eq_norm_sq,n]
 rw[cd,i,Complex.add_conj]
 push_cast
 rfl
lemma P5{x:ℝ}(h:0≤x)(k:x≤9/4):
  |x*(x-1)*(x-2)|<1:=by
 suffices b:∀y:ℝ,0≤y->y≤5/4->|y^3-y|<1 by
  rcases le_total 1 x with l|l
  ·convert b (x-1) (by linarith) (by linarith) using 2
   ring
  ·rw[<-abs_neg]
   convert b (1-x) (by linarith) (by linarith) using 2
   ring
 intro y a c
 rw[abs_lt]
 constructor
 ·rcases lt_or_ge y 1 with l|l
  ·linarith[pow_nonneg a 3]
  ·nlinarith[mn a (sub_nonneg.mpr (show 1≤y^2 by nlinarith))]
 ·nlinarith[mn a (show 0≤(5/4)^2-y^2 by nlinarith)]
def aP{K:Type}[Field K](b:Bool)(x y:K):K:=
 if b then x*y*(x*y-1)*(x*y-2)
 else (4-x-y)*x*y*((4-x-y)*x*y-1)
def aR{K:Type}[Field K](b:Bool)(x y:K):Prop:=
 if b then x+y=3 else (x+y)^2=5*(x+y)-5
lemma P6{x y:ℝ}(b:Bool)(d:0≤x)(e:0≤y)
  (h:aR b x y):|aP b x y|<1:=by
 have c:=sn (x-y)
 cases b<;>simp only[aP,aR,Bt,↓Ri] at*
 ·have u:0≤4-x-y:=by nlinarith
  have m:0≤(4-x-y)*x*y:=by positivity
  have f:(4-x-y)*(x+y)^2=5:=by linear_combination (-1-x-y)*h
  have M:(4-x-y)*x*y≤5/4:=by nlinarith[mn u c]
  generalize (4-x-y)*x*y=a at m M ⊢
  rw[abs_lt]
  constructor<;>nlinarith[sn (a-1/2)]
 ·apply P5 (mn d e)
  nlinarith[Ca (λ z:ℝ=>z^2) h]
lemma aZ{K:Type}[Field K][NumberField K]{a c:K}
  (l:Io a)(m:Io c)
  (b:Bool)(h:aR b (cd a) (cd c)):aP b (cd a) (cd c)=0:=by
 have p (z:K) (n:Io z):iI ℤ z:=
  EH (OI.mpr n) (by rw[PO];exact io)
 have j (z:K) (n:Io z):iI ℤ (cd z):=
  IsIntegral.sub (by simpa using(Cu (R:=ℤ) (B:=K) (2:ℤ)))
   ((p z n).add (p _ (fi n)))
 have o:=(j a l).mul (j c m)
 have r:iI ℤ (aP b (cd a) (cd c)):=by
  have i2:iI ℤ (2:K):=by simpa using(Cu (R:=ℤ) (B:=K) (2:ℤ))
  have i4:iI ℤ (4:K):=by simpa using(Cu (R:=ℤ) (B:=K) (4:ℤ))
  unfold aP
  split
  ·exact(o.mul (o.sub io)).mul (o.sub i2)
  ·have u:=(((i4.sub (j a l)).sub (j c m)).mul (j a l)).mul (j c m)
   exact u.mul (u.sub io)
 by_contra e
 obtain⟨σ,d⟩:=NumberField.exists_conjugate_one_le_norm (K:=K)
  (α:=⟨_,r⟩) (λ ht=>e (Ca Sv ht))
 change 1≤‖σ (aP b (cd a) (cd c))‖ at d
 have f (z:K):σ (cd z)=cd (σ z):=by simp[cd,Nt]
 obtain⟨x,s,g⟩:=KH (KG l σ)
 obtain⟨y,t,i⟩:=KH (KG m σ)
 have v:aR b x y:=by
  cases b<;>simp only[aR,Bt,↓Ri] at*
  ·have e:=Ca σ h
   simp only[Mp,mA,MS,Mm,Nt,f,g,i] at e
   exact_mod_cast e
  ·have e:=Ca σ h
   simp only[mA,Nt,f,g,i] at e
   exact_mod_cast e
 have k:σ (aP b (cd a) (cd c))=((aP b x y:ℝ):C):=by
  cases b<;>simp[aP,Nt,f,g,i]
 rw[k,Complex.norm_real,Real.norm_eq_abs] at d
 exact(P6 b s t v).not_ge d
lemma P7{a c:C}
  (d:Io a)(e:Io c)
  (b:Bool)(h:aR b (cd a) (cd c)):aP b (cd a) (cd c)=0:=by
 let K:=ℚ⟮a,c⟯
 have f (z:C) (g:Io z):iI ℚ z:=
  EH (OI.mpr g) (by rw[PO];exact io)
 have:FD ℚ K:=finiteDimensional_adjoin_pair (f a d) (f c e)
 have:NumberField K:=NumberField.mk
 let u:K:=⟨a,subset_adjoin ℚ _ (by simp)⟩
 let v:K:=⟨c,subset_adjoin ℚ _ (by simp)⟩
 have x:Io u:=(iO).mpr
  ⟨_,OI.mpr d,Se (PO a)⟩
 have y:Io v:=(iO).mpr
  ⟨_,OI.mpr e,Se (PO c)⟩
 have i:aR b (cd u) (cd v):=by
  cases b<;>simp only[aR,Bt,↓Ri] at h ⊢<;>
   apply Se<;>exact h
 have j:=Ca Sv (aZ x y b i)
 cases b<;>exact j
end
section
open Module Submodule
variable{d:ℕ}{G:Sg (lD d)}
def eG(G:Sg (lD d))(T:MD d):=
 ∃(g:G) (c:C),Io c∧T=c•GM G g
lemma eM{T U:MD d}(h:eG G T)(k:eG G U):eG G (T*U):=by
 obtain⟨g,c,h,rfl⟩:=h
 obtain⟨u,b,k,rfl⟩:=k
 exact⟨g*u,c*b,(cA c b).isOfFinOrder_mul h k,by
  rw[Sa,Mc,Mm,mul_smul]⟩
lemma KI{T:MD d}(h:eG G T){c:C}(k:Io c):
  eG G (c•T):=by
 obtain⟨g,b,h,rfl⟩:=h
 exact⟨g,c*b,(cA c b).isOfFinOrder_mul k h,SS ..⟩
lemma P8(G:Sg (lD d)):eG G 1:=
 ⟨1,1,Bh,by rw[MO,one_smul]⟩
lemma ep{T:MD d}(h:eG G T)(n:ℕ):eG G (T^n):=by
 induction n with
 | zero=>rw[PZ];exact P8 G
 | succ n ih=>rw[pS];exact eM ih h
lemma eO[Ft G]{T:MD d}(h:eG G T):Io T:=by
 obtain⟨g,c,h,rfl⟩:=h
 obtain⟨n,a,e⟩:=h.exists_pow_eq_one
 refine iO.mpr ⟨n*Nc G,mul_pos a NP,?_⟩
 rw[smul_pow,<-Mp,Pm,e,Op,one_smul,Nat.mul_comm,Pm,Po,
  Op,MO]
structure aX(d:ℕ) where
 v:Vd d
 f:Module.Dual C (Vd d)
 key:f v=1
def PL(P:aX d):MD d:=P.f.smulRight P.v
def RA(P:aX d)(a:C):MD d:=1+(a-1)•PL P
def ov(P Q:aX d):C:=P.f Q.v*Q.f P.v
def axes(G:Sg (lD d))(a:C):={P:aX d|eG G (RA P a)}
lemma aN(P:aX d):P.v≠0:=λ h=>by
 have:=P.key
 rw[h,Mz] at this
 exact ZO this
lemma GK(P:aX d)(x:Vd d):PL P x=P.f x•P.v:=rfl
lemma rA(P:aX d)(a:C)(x:Vd d):
  RA P a x=x+(a-1)•P.f x•P.v:=rfl
lemma KJ(P:aX d):PL P P.v=P.v:=by rw[GK,P.key,one_smul]
lemma P9(P Q:aX d):PL P*PL Q*PL P=ov P Q•PL P:=by
 apply lE
 intro x
 simp only[Ma,GK,La,Ms,ov,SS]
 ring_nf
lemma Qa(P:aX d):PL P*PL P=PL P:=by
 apply lE
 intro x
 rw[Ma,GK P x,Ms,KJ]
lemma RM(P:aX d)(a b:C):RA P a*RA P b=RA P (a*b):=by
 simp only[RA,AM,ma,Om,mO,Sa,Mc,Qa]
 module
lemma Jy(P:aX d)(a:C)(n:ℕ):RA P a^n=RA P (a^n):=by
 induction n with
 | zero=>simp[RA]
 | succ n ih=>rw[pS,ih,RM,pS]
lemma rI(P:aX d){a:C}(b:a≠0):RA P a*RA P a⁻¹=1:=by
 rw[RM,Af b];simp[RA]
lemma IA{P:aX d}{a:C}(b:Io a)
  (h:P∈axes G a):eG G (RA P a⁻¹):=by
 obtain⟨n,c,e⟩:=b.exists_pow_eq_one
 have f:a⁻¹=a^(n-1):=by
  apply Av (fn b)
  rw[Af (fn b),<-PS,Eh c,e]
 rw[f,<-Jy]
 exact ep h _
lemma Qb(P Q:aX d):ov P Q=ov Q P:=mc _ _
lemma rs(P Q:aX d){a b:C}(c:a≠0)(e:b≠0):
  (RA P a*RA Q b+(a*b)•(RA Q b⁻¹*RA P a⁻¹)) P.v=
   (a+b+(a-1)*(b-1)*ov P Q)•P.v:=by
 have f (R:aX d) (x:Vd d) (z:C) (g:z≠0):
   z•RA R z⁻¹ x=z•x+(1-z)•PL R x:=by
  change z•(x+(z⁻¹-1)•PL R x)=_
  rw[sa,SS,ms,Af g,mO]
 have i (P:aX d) (a:C):RA P a P.v=a•P.v:=by
  change P.v+(a-1)•PL P P.v=_
  rw[KJ,AJ,one_smul]
  abel
 rw[lA,La,Ma,Ma,i P a⁻¹,
  Ms,mc a b,mul_smul,SS a a⁻¹,Af c,one_smul,f Q _ _ e]
 simp only[rA,mA,Ms,P.key,GK,ov]
 module
lemma Qd{A B:MD d}(h:Io A)(l:A*B=1)
  (g:B*A=1){v:Vd d}(m:v≠0){z:C}(p:(A+B) v=(2-z)•v):
  ∃a:C,Io a∧cd a=z:=by
 let W:=Me (A+B) (2-z)
 have D:NO W:=⟨⟨⟨v,Mi.mpr p⟩,0,λ h=>m (Ca Sv h)⟩⟩
 have s:∀x∈W,A x∈W:=by
  intro x r
  apply Mi.mpr
  rw[<-Ma,AM,g,<-l,<-ma,Ma,Mi.mp r,Ms]
 obtain⟨a,c⟩:=ME (A.restrict s)
 obtain⟨w,t,f⟩:=c.exists_hasEigenvector
 have b:A w.val=a•w.val:=Ca Sv (Mi.mp t)
 have i:w.val≠0:=λ b=>f (Se b)
 have o:Io a:=by
  obtain⟨k,u,e⟩:=h.exists_pow_eq_one
  refine iO.mpr ⟨k,u,?_⟩
  have y (n:ℕ):(A^n) w.val=a^n•w.val:=by
   induction n with
   | zero=>simp
   | succ n ih=>rw[pS,Ma,b,Ms,ih,SS,PS]
  apply si C i
  dsimp only
  rw[<-y,e,Aa,one_smul]
 have e:B w.val=a⁻¹•w.val:=by
  calc
   B w.val=a⁻¹•B (A w.val):=by rw[b,Ms,iS (fn o)]
   _=_:=by rw[<-Ma,g,Aa]
 have j:=Mi.mp w.property
 rw[lA,b,e,<-aS] at j
 exact⟨a,o,by rw[cd,si C i j,sc]⟩
end
section
open Module Submodule
variable{d:ℕ}{G:Sg (lD d)}[Ft G]
 {a b c:C}{P Q:aX d}
lemma rt(i:Io a)(j:Io b)(k:Io c)
  (g:c*c*(a*b)=1)(l:P∈axes G a)(m:Q∈axes G b):
  ∃w:C,Io w∧cd w=2-c*(a+b+(a-1)*(b-1)*ov P Q):=by
 let A:=c•(RA P a*RA Q b)
 let B:=(c*(a*b))•(RA Q b⁻¹*RA P a⁻¹)
 have n:=eO (KI (eM l m) k)
 have e:=fn i
 have f:=fn j
 have o:A*B=1:=by
  dsimp only[A,B]
  rw[Sa,Mc,SS,<-MA c c,g,one_smul,
   MA,<-MA (RA Q b),rI Q f,Om,rI P e]
 have p:B*A=1:=by
  dsimp only[A,B]
  rw[Sa,Mc,SS,mc (c*_:C),<-MA c c,
   g,one_smul,MA,<-MA (RA P a⁻¹),RM,ic e,
   show RA P 1=1 by simp[RA],Om,RM,ic f]
  simp[RA]
 apply Qd n o p (aN P)
 dsimp only[A,B]
 rw[sc,mul_smul c (a*b),<-sa,La,rs _ _ e f,SS]
lemma ray_angles(i:Io a)(n:P∈axes G a)(o:Q∈axes G a)
  (k:Bool)(l:if k then cd a=3 else cd a^2=5*cd a-5):
  ov P Q=0∨ov P Q=1∨
   if k then (3*ov P Q=1∨3*ov P Q=2∨9*ov P Q*(1-ov P Q)=1)
   else 5*ov P Q*(1-ov P Q)=1:=by
 have j:=fn i
 have p:=fi i
 obtain⟨u,t,A⟩:=rt i i p
  (by rw[BI,ic j,mO]) n o
 obtain⟨v,B,D⟩:=rt i p Bh
  (by rw[Om,Om,Af j]) n (IA i o)
 have e:cd u=cd a*ov P Q:=by rw[A,cd];field_simp;ring
 have f:cd v=cd a*(1-ov P Q):=by rw[D,cd];field_simp;ring
 have s:cd u+cd v=cd a:=by rw[e,f];ring
 have z:=P7 t B k (by rw[aR,s];exact l)
 by_cases x:ov P Q=0
 ·exact Oi x
 by_cases y:ov P Q=1
 ·exact oI (Oi y)
 have r (w:C) (E:w≠0):w*ov P Q*(1-ov P Q)≠0:=
  mz (mz E x) (sZ.mpr (Ns y))
 right;right
 cases k<;>simp only[aP,Bt,↓Ri] at z l ⊢
 ·have m:(4-cd a)*cd a^2=5:=by
   linear_combination (-1-cd a)*l
  have ht:(4-cd u-cd v)*cd u*cd v=5*ov P Q*(1-ov P Q):=by
   rw[sub_sub,s,e,f,<-m]
   ring
  rw[ht] at z
  exact Sz.mp ((MZ.mp z).resolve_left (r 5 (by norm_num)))
 ·have ht:cd u*cd v=9*ov P Q*(1-ov P Q):=by rw[e,f,l];ring
  rw[ht] at z
  rcases MZ.mp z with ht|ht
  ·exact oI (oI (Sz.mp ((MZ.mp ht).resolve_left (r 9 (by norm_num)))))
  ·have g:(3*ov P Q-1)*(3*ov P Q-2)=0:=by linear_combination -ht
   exact((MZ.mp g).imp Sz.mp λ h=>Oi (Sz.mp h))
end
section
open Module Subgroup Submodule
variable{d:ℕ}[NZ d]{G:Sg (lD d)}[Ft G]{N:Sg (Proj G)}
lemma KL{D:Type}[Gr D]{S H:Sg D}
  (m:minNormal S)(c:Sc (S:Set D)=⊥)(n:H.Normal)(k:H≠⊥):
  S≤H:=by
 have:S.Normal:=m.2.1
 by_cases h:H⊓S=⊥
 ·have a:=(commutator_le_inf H S).trans h.le
  exact(k (Ei.mpr ((Cr.mp
   (Ei.mpr a)).trans c.le))).elim
 exact(m.2.2 _ (by infer_instance) Rt h).trans IL
lemma Qf(e:irFamily G.subtype)(m:minNormal N)
  (f:Sc (N:Set (Proj G))=⊥)(l:irFamily (lifted N))
  (S:Sm C (MD d))(z:(1:MD d)∈S)
  (u:∀x∈S,∀y∈S,x*y∈S)
  (ht:∀g:G,∀x∈S,GM G g*x*GM G g⁻¹∈S)
  (x:G)(o:GM G x∈S)(p:qmap G x≠1):S=⊤:=by
 let K:Sg G:={
  carrier:={g|GM G g∈S}
  one_mem':=by change GM G 1∈S;rwa[MO]
  mul_mem':=λ{a b} j r=>by
   change GM G (a*b)∈S
   rw[Mm];exact u _ j _ r
  inv_mem':=λ{a} j=>by
   change GM G a⁻¹∈S
   have i:a⁻¹=a^(Nc G-1):=
    Br (by rw[<-PS,Eh NP,Po])
   rw[i,Mp]
   suffices s:∀n:ℕ,(GM G a)^n∈S from s _
   intro n
   induction n with
   | zero=>rwa[PZ]
   | succ n ih=>rw[pS];exact u _ ih _ j}
 have t:K.Normal:=⟨λ g v a=>by
  change GM G (a*g*a⁻¹)∈S
  rw[Mm,Mm]
  exact ht a _ v⟩
 have nh:=KL m f (t.map (qmap G) (Qs _))
  (λ h=>p (EY.mp (h▸(show qmap G x∈K.map (qmap G) from⟨x,o,rfl⟩))))
 apply Tu
 rw[<-Jp (lifted N) l,Aj]
 rintro _ ⟨a,rfl⟩
 obtain⟨y,w,k⟩:=nh (show qmap G a.val∈N from a.property)
 obtain⟨c,f⟩:=(peq e _ _).mp k.symm
 change(lifted N a).toLinearMap∈S
 rw[show(lifted N a).toLinearMap=c•GM G y from lE f]
 exact S.smul_mem _ w
end
section
open Module Submodule
variable{d:ℕ}{G:Sg (lD d)}{a:C}
def F2(G:Sg (lD d))(a:C):Sm C (MD d):=
 Al C (PL '' axes G a)
lemma aB{P:aX d}(h:P∈axes G a):PL P∈F2 G a:=
 Ss (Set.mem_image_of_mem _ h)
lemma aI{A B:MD d}(c:eG G A)(g:eG G B)(u:A*B=1)
  (i:B*A=1)(x:MD d)(b:x∈F2 G a):A*x*B∈F2 G a:=by
 induction b using SI with
 | zero=>simp
 | add x y _ _ ih ik=>rw[ma,AM];exact add_mem ih ik
 | smul r x _ ih=>rw[Mc,Sa];exact smul_mem _ _ ih
 | mem x b=>
  obtain⟨P,j,rfl⟩:=b
  let Q:aX d:=⟨A P.v,P.f.comp B,by rw[Ay,<-Ma,i,Aa,P.key]⟩
  have e:A*PL P*B=PL Q:=by
   apply lE
   intro v
   rw[Ma,Ma,GK,Ms]
   rfl
  rw[e]
  apply aB
  have h:=eM (eM c j) g
  rw[RA,ma,AM,mO,u,Mc,Sa,e] at h
  exact h
lemma KM(P Q:aX d)(b:C)(g:PL P∈F2 G a)
  (c:PL Q∈F2 G a)(e:b≠0)
  (h:eG G (RA P b))(i:eG G (RA P b⁻¹)):
  (b-1)•(PL P*PL Q)+(b⁻¹-1)•(PL Q*PL P)∈F2 G a:=by
 have j:=aI h i (rI _ e) (by simpa only[II] using rI P (Iz e))
  _ c
 have f:=sub_mem (sub_mem j c)
  ((F2 G a).smul_mem ((b-1)*(b⁻¹-1)*ov P Q) g)
 simp only[RA,AM,ma,mO,Om,Sa,Mc,P9] at f
 convert f using 1
 module
lemma Qg(f:Io a)(j:a≠1)(k:a≠a⁻¹)
  {P Q:aX d}(b:P∈axes G a)(g:Q∈axes G a):
  PL P*PL Q∈F2 G a:=by
 have n:=fn f
 have i:=IA f b
 have x:=KM P Q a (aB b) (aB g) n b i
 have y:=KM P Q a⁻¹ (aB b) (aB g) (Iz n)
  i (by rw[II];exact b)
 rw[II] at y
 let c:=(a-1)^2-(a⁻¹-1)^2
 have e:c≠0:=by
  have l:c=(a-a⁻¹)*(a-1)^2/a:=by unfold c;field_simp;ring
  rw[l]
  exact div_ne_zero (mz (sZ.mpr k)
   (Pz _ (sZ.mpr j))) n
 have z:c•(PL P*PL Q)∈F2 G a:=by
  convert sub_mem ((F2 G a).smul_mem (a-1) x) ((F2 G a).smul_mem (a⁻¹-1) y) using 1
  dsimp only[c]
  module
 simpa only[iS e] using(F2 G a).smul_mem c⁻¹ z
lemma aa[NZ d][Ft G]{N:Sg (Proj G)}
  (i:irFamily G.subtype)(z:minNormal N)
  (A:Sc (N:Set (Proj G))=⊥)(B:irFamily (lifted N))
  (D:Io a)(n:a≠1)(E:a≠a⁻¹)
  (U:(1:MD d)∈F2 G a)
  {P:aX d}(o:P∈axes G a)
  (v:Vd d)(F:v≠0)(H:P.f v=0):
  F2 G a=⊤:=by
 obtain⟨g,c,k,p⟩:=(show eG G (RA P a) from o)
 have m:GM G g∈F2 G a:=by
  have t:RA P a∈F2 G a:=add_mem U ((F2 G a).smul_mem (a-1) (aB o))
  rw[p] at t
  simpa only[iS (fn k)] using(F2 G a).smul_mem c⁻¹ t
 refine Qf i z A B _ U ?_ ?_ g m ?_
 ·intro x b y l
  induction b using SI with
  | zero=>simp
  | add x y _ _ ih ik=>rw[AM];exact add_mem ih ik
  | smul r x _ ih=>rw[Sa];exact smul_mem _ _ ih
  | mem x b=>
   obtain⟨R,I,rfl⟩:=b
   induction l using SI with
   | zero=>simp
   | add x y _ _ ih ik=>rw[ma];exact add_mem ih ik
   | smul r x _ ih=>rw[Mc];exact smul_mem _ _ ih
   | mem y l=>
    obtain⟨Q,J,rfl⟩:=l
    exact Qg D n E I J
 ·intro g
  have u (g:G):eG G (GM G g):=
   ⟨g,1,Bh,(one_smul _ _).symm⟩
  exact aI (u g) (u g⁻¹) (by rw[<-Mm,MC,MO])
   (by rw[<-Mm,Ic,MO])
 ·intro K
  obtain⟨s,L⟩:=(peq i g 1).mp (K.trans (MO _).symm)
  have b (w):RA P a w=(c*s)•w:=by
   rw[p,La]
   change c•g.val w=_
   rw[L,SS]
   rfl
  have e:=b v
  rw[rA,H,Zs,SZ,Az] at e
  have j:c*s=1:=si C F (e.symm.trans (one_smul _ _).symm)
  have ht:=b P.v
  rw[rA,P.key,one_smul,j,one_smul,al] at ht
  exact n (Sz.mp ((sz.mp ht).resolve_right (aN _)))
end
section
abbrev pZ:=ℤ×ℤ
def Hs(k:ℤ)(x y:pZ):pZ:=
 (x.1*y.1-k*x.2*y.2,x.1*y.2+x.2*y.1+k*x.2*y.2)
def pN(k:ℤ)(x:pZ):Bool:=
 decide (x.1*x.1+k*x.1*x.2+k*x.2*x.2≠0)
def pt(k p:ℤ)(x s q:pZ):Bool:=
 let m:=Hs k
 let d:=m (0,1) x
 pN k (m (k*k,0) (m (p,0) q-m s s) -
  m (2*p,0) (m d (m (k,0) s-m (p,0) d)))
def HU(k:ℤ)(l:List pZ)(f:pZ->pZ->Bool):
  ℕ->pZ->pZ->Bool
 | 0,s,q=>f s q
 | n+1,s,q=>l.all (λ z=>HU k l f n (s+z) (q+Hs k z z))
def TE(k:ℤ)(p:ℕ):List pZ->Bool
 | []=>true
 | x::l=>HU k (0::x::l) (pt k p x) p 0 0 && TE k p l
lemma Qh:TE 9 3 [(0,1),(6,0),(3,0),(9,-1)]=true:=by decide+kernel
lemma Qj:TE 5 5 [(0,1),(5,-1)]=true:=by decide+kernel
def PE(a:C)(u:pZ):C:=u.1+u.2*a
lemma Qk{k:ℤ}{a:C}(b:a^2=k*a-k)(x y:pZ):
  PE a (Hs k x y)=PE a x*PE a y:=by
 simp only[PE,Hs]
 push_cast
 linear_combination -(x.2:C)*y.2*b
lemma Qn{k:ℤ}{a:C}(b:a^2=k*a-k){u:pZ}
  (h:pN k u=true):PE a u≠0:=by
 simp only[pN,decide_eq_true_eq] at h
 intro e
 apply h
 apply Int.cast_injective (α:=C)
 push_cast
 unfold PE at e
 linear_combination (u.1+u.2*((k:C)-a))*e+(u.2:C)^2*b
lemma Qp{k:ℤ}{l:List pZ}{f:pZ->pZ->Bool}(n:ℕ)
  (s q:pZ)(h:HU k l f n s q=true)
  (u:Fin n->pZ)(a:∀i,u i∈l):
  f (s+∑i,u i) (q+∑i,Hs k (u i) (u i))=true:=by
 induction n generalizing s q with
 | zero=>simpa[HU] using h
 | succ n ih=>
  have ht:=List.all_eq_true.mp h _ (a 0)
  rw[By,By (f:=λ i=>Hs k (u i) (u i)),
   <-AA,<-AA]
  exact ih _ _ ht (λ i=>u i.succ) (λ i=>a _)
lemma Qq{p:ℕ}(a:C)(u:Fin p->pZ):
  PE a (∑i,u i)=∑i,PE a (u i):=by
 simp[PE,Prod.fst_sum,Prod.snd_sum,Fd,Fm]
lemma Qu{k:ℤ}{a:C}(c:a^2=k*a-k){p:ℕ}
  {x:pZ}{u:Fin p->pZ}{l:List pZ}(e:∀i,u i∈l)
  (h:HU k l (pt k p x) p 0 0=true):
  (k:C)^2*((p:C)*∑i,PE a (u i)^2-(∑i,PE a (u i))^2)≠
   2*p*(a*PE a x)*(k*(∑i,PE a (u i))-p*(a*PE a x)):=by
 have d:=Qp _ _ _ h u e
 rw[Za,Za] at d
 have n:=Qn c d
 have b (r s):PE a (r-s)=PE a r-PE a s:=by simp[PE];ring
 have f (z:ℤ):PE a (z,0)=z:=by simp[PE]
 have g:PE a (0,1)=a:=by simp[PE]
 simp only[b,Qk c,f,g,Qq,Int.cast_mul,Ct,Int.cast_ofNat] at n
 intro j
 apply n
 rw[Sz]
 simpa only[sq,MA] using j
lemma md{k:ℤ}{t:C}(m:k≠0)(ht:(k*t)^2=k*(k*t)-k)
  {p:ℕ}{X:Set C}(o:∀x∈X,∃y:Fin p->C,(∀i,y i∈X)∧
   (p:C)*(∑i,y i^2)-(∑i,y i)^2=
    2*p*t*x*((∑i,y i)-p*t*x))
  {l:List pZ}(r:TE k p l=true)
  (e:∀x∈X,∃u∈(0::l),PE (k*t) u=k*x):
  ∀x∈X,x=0:=by
 induction l with
 | nil=>
  intro x d
  obtain⟨u,f,h⟩:=e x d
  simp only[List.mem_singleton] at f
  subst u
  simpa[PE,m,ec] using h
 | cons b l ih=>
  obtain⟨s,v⟩:=Bool.and_eq_true_iff.mp r
  apply ih v
  intro x d
  obtain⟨a,j,c⟩:=e x d
  rw[lC,lC] at j
  rcases j with h|h|h
  ·exact⟨a,lC.mpr (.inl h),c⟩
  ·subst a
   obtain⟨y,w,z⟩:=o x d
   choose u f g using λ i=>e (y i) (w i)
   have n:=Qu ht f s
   simp only[g,c,Pw,<-FS] at n
   exact(n (by linear_combination (k:C)^4*z)).elim
  ·exact⟨a,lC.mpr (.inr h),c⟩
end
section
open Module Submodule
variable{d p:ℕ}{G:Sg (lD d)}{a:C}
lemma Qv(o:1<p)(g:C4 2 p)(f:Ir a p)
  (b c u v:C){y:Fin p->C}
  (t:∀i,y i=(u+a^i.val*b)*(v+(a⁻¹)^i.val*c)):
  (p:C)*(∑i,y i^2)-(∑i,y i)^2=
   2*p*(b*c)*((∑i,y i)-p*(b*c)):=by
 have e (z:C) (w:Ir z p):∑i:Fin p,z^i.val=0:=by
  rw[<-Finset.sum_range (λ i=>z^i)]
  exact w.geom_sum_eq_zero o
 let m:=u*v+b*c
 let r:=b*v
 let s:=u*c
 have l (i:Fin p):a^i.val*(a⁻¹)^i.val=1:=by
  rw[<-Pw,Af (f.ne_zero (by omega)),Op]
 have n (i):y i=m+a^i.val*r+(a⁻¹)^i.val*s:=by
  rw[t];dsimp only[m,r,s]
  linear_combination b*c*l i
 have j (i):y i^2=m^2+2*r*s+a^i.val*(2*m*r)+(a⁻¹)^i.val*(2*m*s)+
   (a^2)^i.val*r^2+((a⁻¹)^2)^i.val*s^2:=by
  rw[n,Pc a 2 i.val,Pc a⁻¹ 2 i.val]
  linear_combination 2*r*s*l i
 have x:(∑i,y i)=p*m:=by
  simp only[n,Fd,<-Fm,e _ f,e _ f.inv,
   fC,FU,FF,NM,zero_mul,Az]
 have k:(∑i,y i^2)=p*(m^2+2*r*s):=by
  simp only[j,Fd,<-Fm,e _ f,e _ f.inv,
   e _ (f.pow_of_coprime 2 g),e _ (f.inv.pow_of_coprime 2 g),
   fC,FU,FF,NM,zero_mul,Az]
  ring
 rw[k,x]
 unfold m r s
 ring
def sP(P Q:aX d)(z:C)(b:z≠0):aX d where
 v:=RA P z Q.v
 f:=Q.f.comp (RA P z⁻¹)
 key:=by
  rw[Ay,<-Ma,RM,ic b,
   show RA P 1=1 by simp[RA],Aa,Q.key]
lemma Qw(b:Io a){P Q:aX d}
  (c:P∈axes G a)(e:Q∈axes G a)(n:ℕ):
  sP P Q (a^n) (Pz _ (fn b))∈axes G a:=by
 have x:=ep c n
 have y:=ep (IA b c) n
 rw[Jy] at x
 rw[Jy,iP] at y
 have h:=eM (eM x e) y
 let T:=sP P Q (a^n) (Pz _ (fn b))
 have f:RA P (a^n)*PL Q*RA P (a^n)⁻¹=PL T:=by
  apply lE
  intro v
  rw[Ma,Ma,GK,Ms]
  rfl
 rw[show RA Q a=1+(a-1)•PL Q from rfl,ma,AM,mO,rI _ (Pz _ (fn b)),
  Mc,Sa,f] at h
 exact h
lemma Qx(P Q:aX d)(z:C)(b:z≠0):ov (sP P Q z b) P=ov P Q:=by
 simp only[ov,sP,Ay,rA,mA,Ms,SM,P.key]
 field_simp
 ring
def Ox(G:Sg (lD d))(a t:C)
  (U:Sm C (Vd d))(R:aX d):Set C:=
 {x|∃P∈axes G a,∃Q∈axes G a,P.v∈U∧Q.v∈U∧ov P Q=t∧ov P R=x}
lemma Qy(l:1<p)(g:C4 2 p)(j:Ir a p)
  {t:C}(U:Sm C (Vd d))(R:aX d):
  ∀x∈Ox G a t U R,∃y:Fin p->C,(∀i,y i∈Ox G a t U R)∧
   (p:C)*(∑i,y i^2)-(∑i,y i)^2=
    2*p*t*x*((∑i,y i)-p*t*x):=by
 rintro _ ⟨P,k,Q,m,e,q,rfl,rfl⟩
 have o:=iO.mpr ⟨p,by omega,j.pow_eq_one⟩
 let T (i:Fin p):=sP P Q (a^i.val) (Pz _ (fn o))
 refine⟨λ i=>ov (T i) R,λ i=>⟨T i,Qw o k m _,P,k,?_,e,
  Qx _ _ _ _,rfl⟩,?_⟩
 ·change RA P _ Q.v∈U
  rw[rA]
  exact add_mem q (smul_mem _ _ (smul_mem _ _ e))
 ·let b:=P.f Q.v*R.f P.v
  let c:=Q.f P.v*P.f R.v
  have n:ov P Q*ov P R=b*c:=by unfold ov b c;ring
  rw[MA (2*(p:C)),MA (p:C),n]
  apply Qv l g j b c (R.f Q.v-b) (Q.f R.v-c)
  intro i
  simp only[T,sP,ov,Ay,rA,mA,Ms,
   SM,b,c,iP]
  ring
end
section
open Module Submodule
variable{d:ℕ}{G:Sg (lD d)}[Ft G]
 {a b c:C}{P Q:aX d}
lemma KN{A B:MD d}(h:Io A)(f:A*B=1)
  {v:Vd d}(z:(A+B) v=(2:C)•v):A v=v:=by
 have g:A (A v-v)=A v-v:=by
  have e:=Ca A z
  rw[lA,mA,<-Ma A B,f,Aa,Ms] at e
  rw[MS,eq_sub_of_add_eq e]
  module
 have u (n:ℕ):(A^n) v=v+(n:C)•(A v-v):=by
  induction n with
  | zero=>simp
  | succ n ih=>
   rw[PS,Ma,ih,mA,Ms,g,Nat.cast_succ,aS,one_smul]
   abel
 obtain⟨n,i,j⟩:=h.exists_pow_eq_one
 have ht:=u n
 rw[j,Aa,ec,al] at ht
 exact Sz.mp ((sz.mp ht).resolve_left (by exact_mod_cast i.ne'))
lemma KO(i:Io a)(j:Io b)(k:Io c)
  (l:c*c*(a*b)=1)(m:P∈axes G a)(n:Q∈axes G b)
  (o:c*(a+b+(a-1)*(b-1)*ov P Q)=2):
  c•RA Q b P.v=a⁻¹•P.v:=by
 let A:=c•(RA P a*RA Q b)
 let B:=(c*(a*b))•(RA Q b⁻¹*RA P a⁻¹)
 have p:=eO (KI (eM m n) k)
 have e:=fn i
 have f:=fn j
 have r:A*B=1:=by
  dsimp only[A,B]
  rw[Sa,Mc,SS,<-MA c c,l,one_smul,
   MA,<-MA (RA Q b),rI Q f,Om,rI P e]
 have z:(A+B) P.v=(2:C)•P.v:=by
  dsimp only[A,B]
  rw[mul_smul c (a*b),<-sa,La,rs _ _ e f,SS,o]
 have g:=Ca (RA P a⁻¹) (KN p r z)
 rw[La,Ma,Ms,<-Ma,RM,ic e,
  show RA P 1=1 by simp[RA],Aa] at g
 rw[g,rA,P.key,one_smul,AJ,one_smul]
 abel
lemma zo(e:Io a)(n:a≠1)
  (j:P∈axes G a)(k:Q∈axes G a)(z:ov P Q=0):Q.f P.v=0:=by
 have g:=fn e
 have ht:=KO e e (fi e)
  (by rw[BI,ic g,mO]) j k
  (by rw[z];field_simp;ring)
 have i:=Ie (Vd d) (Iz g) ht
 rw[rA,al] at i
 exact(sz.mp ((sz.mp i).resolve_left (sZ.mpr n))).resolve_right
  (aN Q)
lemma oo(e:Io a)(n:a≠1)
  (g:P∈axes G a)(i:Q∈axes G a)(z:ov P Q=1):
  P.v=Q.f P.v•Q.v:=by
 have j:=fn e
 have ht:=KO e (fi e) Bh
  (by rw[Om,Om,Af j]) g (IA e i)
  (by rw[z];field_simp;ring)
 rw[one_smul,rA] at ht
 apply Ie (Vd d) (sZ.mpr (inv_ne_one.mpr n))
 dsimp only
 rw[AJ,one_smul,<-ht]
 abel
end
section
open Module Submodule
variable{d p:ℕ}{G:Sg (lD d)}[Ft G]{a:C}
lemma KP(b:Ir a 3){P Q:aX d}
  (c:P∈axes G a)(f:Q∈axes G a):
  ov P Q=0∨ov P Q=1∨3*ov P Q=1∨3*ov P Q=2∨9*ov P Q*(1-ov P Q)=1:=by
 have n:=b.ne_zero (by decide)
 have e:=b.geom_sum_eq_zero (by decide)
 norm_num[Bf] at e
 have u:cd a=3:=by unfold cd;field_simp;linear_combination -e
 exact ray_angles (iO.mpr ⟨3,by decide,b.pow_eq_one⟩) c f true u
lemma KQ(b:Ir a 5){P Q:aX d}
  (c:P∈axes G a)(f:Q∈axes G a):
  ov P Q=0∨ov P Q=1∨5*ov P Q*(1-ov P Q)=1:=by
 have n:=b.ne_zero (by decide)
 have e:=b.geom_sum_eq_zero (by decide)
 norm_num[Bf] at e
 have u:cd a^2=5*cd a-5:=by unfold cd;field_simp;linear_combination e
 exact ray_angles (iO.mpr ⟨5,by decide,b.pow_eq_one⟩) c f false u
lemma KR(E:2<d)(s:1<p)(m:C4 2 p)
  (n:Ir a p)(F:F2 G a=⊤){P Q:aX d}
  (w:P∈axes G a)(H:Q∈axes G a)
  (k:ℤ)(I:k≠0)(l:List pZ)(J:TE k p l=true)
  (ht:k*ov P Q*(1-ov P Q)=1)
  (K:∀A∈axes G a,∀B∈axes G a,ov A B≠1->
   ∃u∈0::l,PE (k*ov P Q) u=k*ov A B):False:=by
 classical
 have z:=iO.mpr ⟨p,by omega,n.pow_eq_one⟩
 have c:=n.ne_one s
 let U:=Al C ({P.v,Q.v}:Set (Vd d))
 have L:P.v∈U:=Ss (by simp)
 have M:Q.v∈U:=Ss (by simp)
 have N (R:aX d) (e:R∈axes G a) (O:R.v∉U):R.f P.v=0:=by
  have S (x:C) (b:x∈Ox G a (ov P Q) U R):
    ∃u∈0::l,PE (k*ov P Q) u=k*x:=by
   obtain⟨A,D,B,W,T,_,_,rfl⟩:=b
   apply K A D R e
   intro V
   apply O
   rw[oo z c e D ((Qb ..).trans V)]
   exact U.smul_mem _ T
  have b:=md I (t:=ov P Q) (by linear_combination -(k:C)*ht)
   (Qy s m n U R) J S _ ⟨P,w,Q,H,L,M,rfl,rfl⟩
  exact zo z c w e b
 have g (x:MD d) (b:x∈F2 G a):x P.v∈U:=by
  induction b using SI with
  | zero=>exact U.zero_mem
  | add x y _ _ ih ik=>exact add_mem ih ik
  | smul r x _ ih=>exact U.smul_mem _ ih
  | mem x b=>
   obtain⟨R,e,rfl⟩:=b
   rw[GK]
   by_cases j:R.v∈U
   ·exact U.smul_mem _ j
   rw[N R e j,Zs]
   exact U.zero_mem
 have o:U=⊤:=by
  apply Tu
  intro x _
  have j:=g (P.f.smulRight x) (by rw[F];exact mem_top)
  rwa[Ae,P.key,one_smul] at j
 have i:Fr C U≤2:=(D0 _).trans (by
  rw[Set.toFinset_insert,Set.toFinset_singleton]
  exact Finset.card_insert_le ..|>.trans (by simp))
 rw[o,FT,VD] at i
 exact E.not_ge i
lemma Qz(g:2<d)(b:Ir a 3)
  (s:F2 G a=⊤){P Q:aX d}(c:P∈axes G a)(f:Q∈axes G a):
  ∃r:ℚ,ov P Q=r:=by
 rcases KP b c f with h|h|h|h|h
 ·exact⟨0,by simpa using h⟩
 ·exact⟨1,by simpa using h⟩
 ·exact⟨1/3,by push_cast;linear_combination h/3⟩
 ·exact⟨2/3,by push_cast;linear_combination h/3⟩
 exfalso
 refine KR g (by decide:1<3) (by decide) b s c f _ (by decide:(9:ℤ)≠0)
  _ Qh (by norm_num;exact h) ?_
 intro A i B j n
 rcases KP b i j with u|u|u|u|u
 ·exact⟨0,by simp,by simp[PE,u]⟩
 ·contradiction
 ·exact⟨(3,0),by simp,by norm_num[PE];linear_combination -3*u⟩
 ·exact⟨(6,0),by simp,by norm_num[PE];linear_combination -3*u⟩
 have e:(ov P Q-ov A B)*(1-ov P Q-ov A B)=0:=by linear_combination (h-u)/9
 rcases MZ.mp e with e|e
 ·exact⟨(0,1),by simp,by simp[PE,Sz.mp e]⟩
 exact⟨(9,-1),by simp,by norm_num[PE];linear_combination 9*e⟩
lemma QA(m:2<d)(c:Ir a 5)(s:F2 G a=⊤)
  {P:aX d}(e:P∈axes G a){Q:aX d}(l:Q∈axes G a)
  (q:P.f Q.v=0):False:=by
 have o:=iO.mpr ⟨5,by decide,c.pow_eq_one⟩
 have b:=c.ne_one (by decide)
 have g (x:MD d) (k:x∈F2 G a):P.f (x Q.v)=0:=by
  induction k using SI with
  | zero=>simp
  | add x y _ _ ih ik=>rw[lA,mA,ih,ik,Az]
  | smul r x _ ih=>rw[La,Ms,ih,SZ]
  | mem x k=>
   obtain⟨R,i,rfl⟩:=k
   rw[GK,Ms,SM]
   rcases KQ c i e with h|h|h
   ·rw[zo o b i e h,mul_zero]
   ·have n:=oo o b i e h
    have u:Q.f R.v=0:=by
     rw[n,Ms,zo o b e l (by rw[ov,q,zero_mul]),SZ]
    rw[zo o b l i (by rw[ov,u,zero_mul]),zero_mul]
   exfalso
   refine KR m (by decide:1<5) (by decide) c s i e _ (by decide:(5:ℤ)≠0)
    _ Qj (by norm_num;exact h) ?_
   intro A t B w z
   rcases KQ c t w with u|u|u
   ·exact⟨0,by simp,by simp[PE,u]⟩
   ·contradiction
   have j:(ov R P-ov A B)*(1-ov R P-ov A B)=0:=by linear_combination (h-u)/5
   rcases MZ.mp j with j|j
   ·exact⟨(0,1),by simp,by simp[PE,Sz.mp j]⟩
   exact⟨(5,-1),by simp,by norm_num[PE];linear_combination 5*j⟩
 have h:=g (Q.f.smulRight P.v) (by rw[s];exact mem_top)
 rw[Ae,Q.key,one_smul,P.key] at h
 exact Oz h
end
section
open Module Submodule
variable{d:ℕ}{G:Sg (lD d)}{a:C}
lemma QB{x:MD d}
  (e:∀y:MD d,lT C _ (x*y)=0):x=0:=by
 apply lE
 intro v
 change x v=0
 by_contra h
 obtain⟨f,b⟩:=Oe C h
 have ht:=e (f.smulRight v)
 rw[show x*f.smulRight v=f.smulRight (x v) from lE λ w=>x.map_smul _ _,
  LR,b] at ht
 exact Oz ht
lemma QT(S:Set (MD d))(m:Al C S=⊤)
  (q:∀x∈S,∀y∈S,∃r:ℚ,lT C _ (x*y)=r)
  (F:End C (MD d))(u:∀x∈S,F x∈S):
  ∃r:ℚ,lT C _ F=r:=by
 classical
 obtain⟨v,w,e,l⟩:=EI C S
 rw[m] at e
 let b:Mb v C (MD d):=Basis.mk l (by rw[<-e,A5,BA])
 have n (i:v):b i∈S:=by simpa[b] using w i.property
 have z:Ft v:=MB b
 let:=Ff v
 obtain⟨f,A⟩:=Oe ℚ (Oz:(1:C)≠0)
 have o (r:ℚ) (c:C):f (c*r)=f c*r:=by
  rw[mc,<-Rat.smul_def,Ms,SM,mc]
 have k (r:ℚ):f r=r:=by simpa only[Om,A] using o r 1
 have B (x:MD d) (D:x∈S):
   ∑i:v,(f (b.repr x i):C)•b i=x:=by
  rw[<-Sz]
  apply QB
  suffices ht:∀y∈Al C S,
    lT C _ (((∑i:v,(f (b.repr x i):C)•b i)-x)*y)=0 by
   rw[m] at ht
   exact λ y=>ht y mem_top
  intro y j
  induction j using SI with
  | zero=>simp
  | add a b _ _ ih ik=>rw[ma,mA,ih,ik,Az]
  | smul r x _ ih=>rw[Mc,Ms,ih,SZ]
  | mem y j=>
   choose t ht using λ i=>q (b i) (n i) y j
   obtain⟨s,g⟩:=q _ D y j
   have p:=Ca f (show lT C _ ((∑i,b.repr x i•b i)*y)=s
    by rw[b.sum_repr];exact g)
   simp only[Fm,Sa,mS,Ms,ht,SM,o,k] at p
   simp only[sM,MS,Fm,Sa,mS,Ms,ht,
    SM,g,Sz]
   exact_mod_cast p
 refine⟨∑i,f (b.repr (F (b i)) i),?_⟩
 rw[Te C b,Mt,Rat.cast_sum]
 refine Fc rfl λ i _=>?_
 rw[AX,AO]
 exact(show(f (b.repr (F (b i)) i):C)=b.repr (F (b i)) i by
  have E:=Ca (λ x=>b.repr x i) (B _ (u _ (n i)))
  simpa[mS,b.repr_self,Fa] using E).symm
def Jz(A B:MD d):End C (MD d) where
 toFun x:=A*x*B
 map_add' x y:=by rw[ma,AM]
 map_smul' r x:=by rw[Mc,Sa];rfl
lemma QC[Ft G](j:2<d)(k:Ir a 3)
  (s:F2 G a=⊤)(g:G):
  ∃r:ℚ,lT C _ (Jz (GM G g) (GM G g⁻¹))=r:=by
 refine QT (PL '' axes G a) s ?_ _ ?_
 ·rintro _ ⟨P,b,rfl⟩ _ ⟨Q,l,rfl⟩
  have ht:PL P*PL Q=Q.f.smulRight (PL P Q.v):=
   lE λ x=>(PL P).map_smul _ _
  rw[ht,LR,GK,Ms,SM]
  exact Qz j k s b l
 ·rintro _ ⟨P,b,rfl⟩
  let A:=GM G g
  let B:=GM G g⁻¹
  have u:A*B=1:=by rw[<-Mm,MC,MO]
  have c:B*A=1:=by rw[<-Mm,Ic,MO]
  let Q:aX d:=⟨A P.v,P.f.comp B,by rw[Ay,<-Ma,c,Aa,P.key]⟩
  have e:A*PL P*B=PL Q:=by
   apply lE
   intro v
   rw[Ma,Ma,GK,Ms]
   rfl
  refine⟨Q,?_,e.symm⟩
  have i (g:G):eG G (GM G g):=
   ⟨g,1,Bh,(one_smul _ _).symm⟩
  have h:eG G (A*RA P a*B):=eM (eM (i g) b) (i _)
  rw[RA,ma,AM,mO,u,Mc,Sa,e] at h
  exact h
end
section
open Module Submodule
variable{J:Type}[Gr J]{d:ℕ}(T:J→*MD d)
lemma Ht[Ft J](f:∀a b:J,a*b=b*a):
  ∃b:Mb (Fin d) C (Vd d),∃w:Fin d->We T,
   ∀a i,T a (b i)=(w i).val a•b i:=by
 classical
 let S:={v:Vd d|∃w:We T,v∈WS T w.val}
 have g:Al C S=⊤:=by
  apply Tu
  rw[<-WT T f]
  exact Il (λ w v c=>Ss ⟨w,c⟩)
 obtain⟨v,c,s,l⟩:=EI C S
 rw[g] at s
 let b:Mb v C (Vd d):=Basis.mk l (by rw[<-s,A5,BA])
 have j:Ft v:=MB b
 let:=Ff v
 let e:Fin d ≃ v:=Fe (by
  rw[FF,<-mB b,VD])
 choose w k using λ i:Fin d=>c (e i).property
 exact⟨b.reindex e.symm,w,λ a i=>by
  rw[Basis.reindex_apply,Equiv.symm_symm]
  simpa only[b,Basis.coe_mk] using(Wm _).mp (k i) a⟩
lemma Wn[Ft J](w:We T)(a:J):w.val a≠0:=
 fn (iO.mpr
  ⟨Nc J,NP,by rw[<-wP,Po,Wo]⟩)
lemma wi[Ft J](w:We T)(a:J):w.val a⁻¹=(w.val a)⁻¹:=
 by
  apply mC (Wn T w a)
  rw[ic (Wn T w a),<-wM,Ic,Wo]
def Rw(i j:We T):J→*C where
 toFun a:=i.val a/j.val a
 map_one':=by rw[Wo,Wo,div_one]
 map_mul' a b:=by rw[wM,wM,div_mul_div_comm]
lemma KS[Ft J](i:We T)(a:J):Rw T i i a=1:=
 Ds (Wn _ i a)
variable{G:Sg (lD d)}[NZ d][Ft J](ι:J→*G)
omit [Ft J] in
lemma QD(e:irFamily G.subtype)
  {a b:J}(k:(qmap G) (ι a)=(qmap G) (ι b))(i j:We ((GM G).comp ι)):
  Rw ((GM G).comp ι) i j a=Rw ((GM G).comp ι) i j b:=by
 obtain⟨c,f⟩:=(peq e _ _).mp k
 have u (w:We ((GM G).comp ι)):w.val a=c*w.val b:=by
  obtain⟨v,l,g⟩:=Wv _ w
  apply si C l
  dsimp only
  rw[<-g,mul_smul,<-g]
  exact f _
 change i.val a/j.val a=i.val b/j.val b
 rw[u,u (j),mul_div_mul_left _ _ (pn f)]
lemma QE(e:irFamily G.subtype)
  (k:∀a b:J,a*b=b*a){a b:J}(j:We ((GM G).comp ι))
  (l:∀i,Rw ((GM G).comp ι) i j a=Rw ((GM G).comp ι) i j b):qmap G (ι a)=qmap G (ι b):=by
 apply(peq e _ _).mpr
 let c:=j.val a/j.val b
 have f:((GM G).comp ι) a=c•((GM G).comp ι) b:=by
  refine wE ((GM G).comp ι) k ?_
  intro i v g
  rw[La,(Wm _).mp g,(Wm _).mp g,SS]
  have h:i.val a/j.val a=i.val b/j.val b:=l i
  rw[DI (Wn _ _ _) (Wn _ _ _)] at h
  unfold c
  congr 1
  field_simp[Wn _ j b]
  rw[h,mc]
 exact⟨c,Lf f⟩
omit [Ft J] in
lemma rp(c:irFamily G.subtype){n:ℕ}
  {a:J}(e:(qmap G (ι a))^n=1)(i j:We ((GM G).comp ι)):
  (Rw ((GM G).comp ι) i j a)^n=1:=by
 rw[<-Mp,QD ι c (a:=a^n) (b:=1) (by rw[Mp,Mp,e,MO,MO]),MO]
end
section
open Module
def zw(z:C):=z+z⁻¹
lemma Zq{z:C}(a:z^5=1)(n:z≠1):
  (zw z)^2+zw z=1:=by
 have h:=Gm z 5
 rw[a,ss] at h
 replace h:=(MZ.mp h).resolve_right (sZ.mpr n)
 norm_num[Bf] at h
 have c:z≠0:=by intro b;simp[b] at a
 unfold zw
 field_simp
 linear_combination h
lemma Zc{r:C}(a:r^2+r=1)(s:ℚ)(e:r=s):False:=by
 rw[e] at a
 have h:s^2+s=1:=by exact_mod_cast a
 apply(by decide:Np 5).not_isSquare
 apply Rat.isSquare_natCast_iff.mp
 exact⟨2*s+1,by norm_num;linear_combination -4*h⟩
lemma ZP{u v:C}(f:u^5=1)(d:v^5=1)
  (q:ℚ)(a:6+2*zw u+2*zw v+zw (u/v)=q):u=1∧v=1:=by
 have n:v≠0:=by intro j;simp[j] at d
 by_cases h:u=v
 ·subst u
  rw[Ds n,show zw 1=2 by norm_num[zw]] at a
  by_cases h:v=1
  ·exact⟨h,h⟩
  exact(Zc (Zq d h) ((q-8)/4)
   (by push_cast;linear_combination a/4)).elim
 let r:=zw (u/v)
 have b:r^2+r=1:=Zq (by rw[div_pow,f,d,div_one])
  (mt (De n).mp h)
 have c (z:C) (k:z^5=1):zw z=2∨zw z=r∨zw z=-1-r:=by
  by_cases i:z=1
  ·left;norm_num[zw,i]
  have l:=Zq k i
  have m:(zw z-r)*(zw z+1+r)=0:=by linear_combination l-b
  rcases MZ.mp m with e|e
  ·exact oI (.inl (Sz.mp e))
  exact oI (.inr (by linear_combination e))
 change 6+2*zw u+2*zw v+r=q at a
 exfalso
 rcases c u f with h|h|h<;>rw[h] at a<;>
  rcases c v d with g|g|g<;>rw[g] at a
 ·exact Zc b (q-14) (by push_cast;linear_combination a)
 ·exact Zc b ((q-10)/3) (by push_cast;linear_combination a/3)
 ·exact Zc b (8-q) (by push_cast;linear_combination -a)
 ·exact Zc b ((q-10)/3) (by push_cast;linear_combination a/3)
 ·exact Zc b ((q-6)/5) (by push_cast;linear_combination a/5)
 ·exact Zc b (q-4) (by push_cast;linear_combination a)
 ·exact Zc b (8-q) (by push_cast;linear_combination -a)
 ·exact Zc b (q-4) (by push_cast;linear_combination a)
 ·exact Zc b ((2-q)/3) (by push_cast;linear_combination -a/3)
lemma QF{d:ℕ}(b:Mb (Fin d) C (Vd d))
  {A B:MD d}(h:B*A=1)(w:Fin d->C)(n:∀i,w i≠0)
  (e:∀i,A (b i)=w i•b i):
  lT C _ (Jz A B)=∑i,∑j,w i/w j:=by
 have f (j):B (b j)=(w j)⁻¹•b j:=by
  calc
   B (b j)=(w j)⁻¹•B (A (b j)):=by rw[e,Ms,iS (n j)]
   _=_:=by rw[<-Ma,h,Aa]
 rw[Te C b.end,Mt,fT]
 refine Fc rfl λ i _=>Fc rfl λ j _=>?_
 rw[AX,AO]
 have ht:Jz A B (b.end (i,j))=(w i/w j)•b.end (i,j):=by
  apply b.ext
  intro k
  change(A*b.end (i,j)*B) (b k)=_
  rw[Ma,Ma,f,Ms,Ms,La,b.end_apply_apply]
  dsimp only
  split
  ·subst k
   rw[e,SS,di,mc]
  ·simp
 rw[ht,Ms,A4,Ej,Bc,SM,mO]
lemma QG{l:Fin 4->C}(n:∀i,l i≠0)
  (p:∀i j,(l i/l j)^5=1)
  (e:l 0=l 1)(q:ℚ)(a:∑i,∑j,l i/l j=q):∀i,l i=l 0:=by
 have z:6+2*zw (l 2/l 0)+2*zw (l 3/l 0)+zw ((l 2/l 0)/(l 3/l 0))=q:=by
  rw[<-a,div_div_div_cancel_right₀ (n 0)]
  simp[By,<-e,zw,inv_div,Ds,n]
  ring
 obtain⟨h,g⟩:=ZP (p 2 0) (p 3 0) q z
 rw[De (n 0)] at h g
 intro i
 fin_cases i<;>first|exact h|exact g|exact e.symm|rfl
end
section
open Module Submodule
abbrev RS(p:ℕ):={z:C//z^p=1}
lemma nr(p:ℕ)[NZ p]:Nc (RS p)=p∧Ft (RS p):=by
 let a:=Complex.exp (2*Real.pi*cI/p)
 have b:Ir a p:=CE _ (CZ p)
 let u:Fin p->RS p:=λ i=>⟨a^i.val,by rw[Pc,b.pow_eq_one,Op]⟩
 have c:Fi u:=λ i j e=>Fin.ext
  (b.pow_inj i.isLt j.isLt (Ca Sv e))
 have s:Fs u:=by
  intro x
  obtain⟨i,c,d⟩:=b.eq_pow_of_pow_eq_one x.property
  exact⟨⟨i,c⟩,Se d⟩
 exact⟨(nC (Eb u ⟨c,s⟩)).symm.trans (nF p),
  fS _ s⟩
lemma ct{J D I:Type}[Gr J][Gr D][Ft I]
  (g:J→*D)(u:J->I)(h:∀a b,u a=u b->g a=g b):
  Nc g.range≤Nc I:=by
 choose a d using λ y:g.range=>y.property
 exact Ni (λ y=>u (a y))
  (λ x y c=>Se ((d x).symm.trans ((h _ _ c).trans (d y))))
lemma QH{G:Sg (lD 4)}[Ft G]{z:C}
  (c:irFamily G.subtype)(o:Ir z 3)(s:F2 G z=⊤)
  {J:Type}[Gr J][Ft J](ι:J→*G)(r:∀a b:J,a*b=b*a)
  (p:∀a,qmap G (ι a)^5=1):Nc ((qmap G).comp ι).range≤5:=by
 let T:=(GM G).comp ι
 obtain⟨b,w,m⟩:=Ht T r
 let χ:=Rw T (w 0) (w 1)
 have g (x):(χ x)^5=1:=rp ι c (p x) _ _
 have t (x) (u:χ x=1):qmap G (ι x)=1:=by
  obtain⟨q,v⟩:=QC (by decide) o s (ι x)
  let f (i):=(w i).val x
  have A:GM G (ι x)⁻¹*GM G (ι x)=1:=by rw[<-Mm,Ic,MO]
  have n (i):f i≠0:=Wn T (w i) x
  have ht:=(QF b A f n (m x)).symm.trans v
  have k:f 0=f 1:=(De (n 1)).mp u
  have B:=QG n (λ i j=>rp ι c (p x) (w i) (w j)) k q ht
  rw[<-MO (qmap G)]
  apply(peq c _ _).mpr
  have l:T x=f 0•(1:MD 4):=by
   apply b.ext
   intro i
   rw[m,La,Aa,<-B i]
  exact⟨f 0,Lf l⟩
 obtain⟨D,F⟩:=nr 5
 rw[<-D]
 apply ct _ (λ x=>(⟨χ x,g x⟩:RS 5))
 intro x y e
 have k:χ x=χ y:=Ca Sv e
 have d:=t (x*y⁻¹) (by rw[Mm,k,<-Mm,MC,MO])
 simp only[Mm,MI,mo] at d
 exact d
end
section
lemma QJ{I R:Type}[Ft I](O:Nc I=4)
  (s:Ep I)(t:s^3=1)(n:s≠1)(f:I->R)
  (c:∀i j,f i=f j->f (s i)=f (s j))
  {i j:I}(A:i≠j)(B:f i=f j):
  ∃u v:I,∀k,f k=f u∨f k=f v:=by
 classical
 let:=Ff I
 obtain⟨x,d⟩:=Function.ne_iff.mp (show(⇑s)≠id from λ h=>n (Ee (Cf h)))
 change s x≠x at d
 let y:=s x
 let z:=s y
 have p:s z=x:=by
  change(s^3) x=x
  rw[t];rfl
 have D:z≠y:=s.injective.ne d
 have g:z≠x:=λ e=>d (by rwa[e] at p)
 have l:({x,y,z}:fI I).card=3:=by
  simp[g.symm,D.symm,show x≠y from d.symm]
 have r:FC I=4:=by rwa[<-NC]
 have o:∃w,w∉({x,y,z}:fI I):=by
  by_contra! h
  have E:({x,y,z}:fI I)=Fu:=Finset.eq_univ_of_forall h
  rw[E,FU,r] at l
  contradiction
 obtain⟨w,a⟩:=o
 have b:({w,x,y,z}:fI I)=Fu:=Finset.eq_univ_of_card _ (by
  rw[fM a,l,r])
 have m (k:I):k=w∨k=x∨k=y∨k=z:=by
  simpa using(show k∈({w,x,y,z}:fI I) from b.symm▸fU _)
 have F:s w=w:=by
  simp only[AW,B0,not_or] at a
  rcases m (s w) with h|h|h|h
  ·exact h
  ·exact(a.2.2 (s.injective (h.trans p.symm))).elim
  ·exact(a.1 (s.injective h)).elim
  ·exact(a.2.1 (s.injective h)).elim
 have ht:f x=f y:=by
  have G:s x=y:=rfl
  have H:s y=z:=rfl
  have J:=c i j B
  have K:=c _ _ J
  have l:=c _ _ K
  have L:=m i
  have M:=m j
  grind only
 have N:f y=f z:=c _ _ ht
 refine⟨w,x,λ k=>?_⟩
 rcases m k with rfl|rfl|rfl|rfl<;>simp_all
lemma fW{I:Type}[Ft I](b:Nc I=4)
  (f:I->C){i j:I}(a:i≠j)(c:f i=f j):
  Nc (Sr f)≤3:=by
 classical
 let:=Ff I
 rw[NE]
 have e:Sr f=f '' ({i}ᶜ:Set I):=by
  refine la ?_ (Set.image_subset_range _ _)
  rintro _ ⟨k,rfl⟩
  by_cases h:k=i
  ·subst k;exact⟨j,a.symm,c.symm⟩
  exact⟨k,h,rfl⟩
 rw[e]
 have m:=Cv (s:=({i}ᶜ:Set I)) (f:=f)
 refine m.trans ?_
 rw[Set.ncard_compl,b,Ag]
end
section
open Module
variable{J:Type}[Gr J][Ft J]{G:Sg (lD 4)}
  (ι:J→*G)
lemma RB{I:Type}[Ft I](f:I->C):
  Nc (Sr f)≤Nc I:=
 C0 (DM f) CB
lemma QK(e:irFamily G.subtype)(S:∀a b:J,a*b=b*a)
  (U:dR ((GM G).comp ι) ((qmap G).comp ι) 3)
  (m:Nc (We ((GM G).comp ι))=4)
  (Z:9<Nc ((qmap G).comp ι).range)
  (s:Ep (We ((GM G).comp ι)))(Q:s^3=1)(H:s≠1)
  (o:∀i j:We ((GM G).comp ι),
   (∀a,qmap G (ι a)^3=1->i.val a=j.val a)->
   ∀a,qmap G (ι a)^3=1->(s i).val a=(s j).val a)(x:J):
  qmap G (ι x)^3=1:=by
 classical
 let T:=(GM G).comp ι
 let g:=(qmap G).comp ι
 let I:=We T
 have:Ft I:=(WL T).1
 let:=Ff I
 let co (a:J) (i:I):=i.val a
 have V (a):(g a)^9=1:=by
  apply U.2 a 2
  exact(RB (co a)).trans (m.trans_le (by decide))
 let B:={a:J//g a^3=1}
 let f (i:I):=λ a:B=>i.val a.val
 have hf (i j:I) (h:f i=f j):f (s i)=f (s j):=
  funext λ a=>o i j (λ y hy=>Cf h ⟨y,hy⟩) a.val a.property
 have K (y) {i j:I} (c:i≠j) (l:i.val y=j.val y):g y^3=1:=
  U.2 y 1 (fW m (co y) c l)
 by_contra hx
 have r:g x^3≠1:=hx
 have L:g (x^3)^3=1:=by rw[Mp,<-Pm];exact V x
 have:nO I:=(Nat.card_pos_iff.mp (by rw[show Nc I=4 from m];decide)).1
 let w:I:=CA _
 obtain⟨t,hfi⟩:=nr 3
 let:=Ff (RS 3)
 obtain⟨i,j,c,A⟩:=FL
  (λ i:I=>(⟨Rw T i w (x^3),rp ι e L i w⟩:RS 3))
  (by rw[<-NC,<-NC,t,m];decide)
 let χ:=Rw T i j
 have d (a:J):χ a=1↔i.val a=j.val a:=De (Wn T j a)
 have D:χ x^3=1:=by
  rw[<-Mp,d]
  exact(Ij (Wn T w (x^3))).mp (Ca Sv A)
 have E:χ x≠1:=λ h=>r (K x c ((d _).mp h))
 have hp:Ir (χ x) 3:=IF (by decide:Np 3)
  ((PF (by decide:0<3) _).mpr D) E
 have W (a:J) (X:g a^3=1):χ a=1:=by
  by_contra h
  have M:Ir (χ a) 3:=IF
   (by decide:Np 3)
   ((PF (by decide:0<3) _).mpr (rp ι e X i j)) h
  obtain⟨k,_,hk⟩:=M.eq_pow_of_pow_eq_one D
  have N:χ (x*(a^k)⁻¹)=1:=by
   rw[Mm,<-show χ (a^k)=χ x from(Mp χ _ _).trans hk,<-Mm,
    MC,MO]
  have l:=K _ c ((d _).mp N)
  have hu:Commute x (a^k)⁻¹:=S _ _
  rw[<-Mp,hu.mul_pow,iP,Pc a k 3,Mm,MI,Mp,Mp,Mp,X,
   Op,B9,mO] at l
  exact r l
 have N:f i=f j:=funext λ a=>(d _).mp (W _ a.property)
 obtain⟨u,v,p⟩:=QJ m s Q H f hf c N
 have F (a):∃n:Fin 3,g (a*(x^n.val)⁻¹)^3=1:=by
  have h:χ a^3=1:=by rw[<-Mp];exact W _ (by rw[Mp,<-Pm];exact V a)
  obtain⟨n,O,l⟩:=hp.eq_pow_of_pow_eq_one h
  refine⟨⟨n,O⟩,K _ c ((d _).mp ?_)⟩
  rw[Mm,<-show χ (x^n)=χ a from(Mp χ _ _).trans l,<-Mm,
   MC,MO]
 choose n O using F
 let y (a:J):B:=⟨_,O a⟩
 let code (a:J):Fin 3×RS 3:=
  (n a,⟨Rw T u v (y a).val,rp ι e (y a).property u v⟩)
 apply Z.not_ge
 suffices Y:Nc g.range≤Nc (Fin 3×RS 3) by
  rw[Pd,nF,t] at Y
  exact Y
 apply ct g code
 intro a b l
 have P:n a=n b:=Ca pF l
 have hv:Rw T u v (y a).val=Rw T u v (y b).val:=
  Ca (λ q:Fin 3×RS 3=>q.2.val) l
 have R:g (y a).val=g (y b).val:=by
  apply QE ι e S v
  intro z
  rcases p z with h|h
  ·change f z (y a)/f v (y a)=f z (y b)/f v (y b)
   rw[h]
   exact hv
  ·change f z (y a)/f v (y a)=f z (y b)/f v (y b)
   rw[h]
   exact(KS T v _).trans (KS T v _).symm
 dsimp only[y] at R
 rw[P,Mm,Mm] at R
 exact E0 R
end
section
open Module Submodule Subgroup
variable{G:Sg (lD 4)}{J:Type}[Gr J][Ft J]
 {p:ℕ}[NZ p]{z:C}
def GW(b:Mb (Fin 4) C (Vd 4))(i:Fin 4):
  aX 4:=⟨b i,b.coord i,by simp⟩
lemma full_axes(e:irFamily G.subtype)(ι:J→*G)
  (I:∀a b:J,a*b=b*a)(f:∀a,qmap G (ι a)^p=1)
  (o:p^3≤Nc ((qmap G).comp ι).range)(D:Ir z p):
  ∃b:Mb (Fin 4) C (Vd 4),∀i,GW b i∈axes G z:=by
 classical
 let T:=(GM G).comp ι
 let g:=(qmap G).comp ι
 obtain⟨b,w,m⟩:=Ht T I
 obtain⟨K,P⟩:=nr p
 let E:=Fin 3->RS p
 let r (x:J):E:=λ i=>
  ⟨Rw T (w i.succ) (w 0) x,rp ι e (f x) _ _⟩
 have L (x y:J) (n:r x=r y):g x=g y:=by
  apply(peq e _ _).mpr
  let c:=(w 0).val x/(w 0).val y
  have s (i:Fin 4):(w i).val x/(w 0).val x=(w i).val y/(w 0).val y:=by
   refine Cb ?_ (λ j=>?_) i
   ·rw[Ds (Wn _ _ _),Ds (Wn _ _ _)]
   ·exact Ca Sv (Cf n j)
  have t:T x=c•T y:=by
   apply b.ext
   intro i
   rw[m,La,m,SS]
   have d:=(DI (Wn _ _ _) (Wn _ _ _)).mp (s i)
   unfold c
   congr 1
   field_simp[Wn T (w 0) y]
   rw[d,mc]
  exact⟨c,Lf t⟩
 have M:Fs r:=by
  choose a F using λ y:g.range=>y.property
  have l:Fi (r∘a):=λ x y h=>Se
   ((F x).symm.trans ((L _ _ h).trans (F y)))
  have n:Nc g.range=Nc E:=la
   (Ni _ l) (by
    dsimp only[E]
    rw[Nat.card_fun,nF,K]
    exact o)
  exact Function.Surjective.of_comp ((Ck _).mpr ⟨l,n⟩).2
 refine⟨b,λ i=>?_⟩
 let u (j:Fin 4):C:=if i=j then z else 1
 have A (j):(u j)^p=1:=by unfold u;split;exact D.pow_eq_one;exact Op _
 have H (j):u j≠0:=by unfold u;split;exact D.ne_zero (CZ _);exact Oz
 obtain⟨x,N⟩:=M (λ j=>⟨u j.succ/u 0,by rw[div_pow,A,A,div_one]⟩)
 have s (j:Fin 4):(w j).val x/(w 0).val x=u j/u 0:=by
  refine Cb ?_ (λ k=>?_) j
  ·rw[Ds (Wn _ _ _),Ds (H _)]
  ·exact Ca Sv (Cf N k)
 have O:Io ((w 0).val x):=by
  exact iO.mpr
   ⟨Nc J,NP,by rw[<-wP,Po,Wo]⟩
 have B:Io (u 0):=iO.mpr ⟨_,Dm _,A 0⟩
 refine⟨ι x,u 0/(w 0).val x,?_,?_⟩
 ·rw[di]
  exact(cA ..).isOfFinOrder_mul B (fi O)
 ·apply b.ext
  intro j
  have v:RA (GW b i) z (b j)=u j•b j:=by
   by_cases l:i=j
   ·subst j
    simp only[rA,GW,Du,A4,Bc,
     one_smul,u,it,AJ]
    abel
   simp[rA,GW,u,l]
  rw[v,La]
  change _=_•T x (b j)
  rw[m,SS]
  have d:=(DI (Wn T (w 0) x) (H 0)).mp (s j)
  congr 1
  field_simp[Wn T (w 0) x]
  rw[<-d,mc]
omit [NZ p] in
lemma KU[Ft G]{N:Sg (Proj G)}
  (c:irFamily G.subtype)(m:minNormal N)
  (d:Sc (N:Set (Proj G))=⊥)(e:irFamily (lifted N))
  (g:2<p)(a:Ir z p)
  (b:Mb (Fin 4) C (Vd 4))(f:∀i,GW b i∈axes G z):
  F2 G z=⊤:=by
 have j:(∑i,PL (GW b i))=1:=by
  apply lE
  intro v
  rw[Ad]
  exact b.sum_repr v
 have s:(1:MD 4)∈F2 G z:=
  j▸(show ∑i,PL (GW b i)∈F2 G z from
   sum_mem (λ i _=>aB (f i)))
 have n:z≠z⁻¹:=by
  intro h
  apply a.pow_ne_one_of_pos_of_lt (by decide:2≠0) g
  rw[sq]
  exact(Ca (λ x=>z*x) h).trans (Af (a.ne_zero (by omega)))
 exact aa c m d e (iO.mpr
  ⟨p,by omega,a.pow_eq_one⟩) (a.ne_one (by omega)) n s (f 0) (b 1)
   (b.ne_zero 1) (by simp[GW])
end
section
open Subgroup Module
lemma sm_est{n a b c:ℕ}(g:n≠0)(s:smooth235 n)
  (d:n.factorization 2≤a)(e:n.factorization 3≤b)
  (f:n.factorization 5≤c):n≤2^a*3^b*5^c:=by
 obtain⟨l,m,r,h⟩:=s
 obtain⟨u,v,o,p,t⟩:=EM h
 obtain⟨y,z,w,x,A⟩:=EM o
 obtain⟨i,_,B⟩:=(nP (by decide:Np 2)).mp w
 obtain⟨j,_,D⟩:=(nP (by decide:Np 3)).mp x
 obtain⟨k,_,E⟩:=(nP (by decide:Np 5)).mp p
 have ht:n=2^i*3^j*5^k:=by rw[t,A,B,D,E]
 have F:i≤a:=Dk ((Nf
  (by decide:Np 2) g).mp (by rw[ht];exact dL (dvd_mul_right ..) _)) d
 have G:j≤b:=Dk ((Nf
  (by decide:Np 3) g).mp (by rw[ht];exact dL (dvd_mul_left ..) _)) e
 have H:k≤c:=Dk ((Nf
  (by decide:Np 5) g).mp (by rw[ht];exact dvd_mul_left ..)) f
 rw[ht]
 gcongr<;>norm_num
variable{G:Sg (lD 4)}[Ft G]{N:Sg (Proj G)}
lemma KV(e:minNormal N)(g:Sc (N:Set (Proj G))=⊥)
  (m:ℕ)(l:m≤(Nc (Proj G)).factorization 5):
  ∃(J:Type) (_:Gr J) (_:Ft J) (ι:J→*G),(∀a b:J,a*b=b*a)∧
   (∀a,qmap G (ι a)^5=1)∧5^m≤Nc ((qmap G).comp ι).range:=by
 have:Fact (Np 5):=⟨by decide⟩
 let P:Sylow 5 G:=CA _
 obtain⟨A,r,u,s,i,w,j,p⟩:=syl_estimate e g P
 have f:A.index∣24:=j.trans (NF w)
 obtain⟨k,n⟩:=iC.mp P.isPGroup'
 have d:=A.index_dvd_card
 rw[n] at d
 obtain⟨a,_,c⟩:=(nP (by decide:Np 5)).mp d
 have o:A.index=1:=by
  cases a with
  | zero=>exact c
  | succ a=>
   rw[c] at f
   exact((by decide:¬5∣24) ((DS _ (Nat.succ_ne_zero _)).trans f)).elim
 rw[o,mO] at p
 refine⟨A,Ii,Ii,P.toSubgroup.subtype.comp A.subtype,
  λ a b=>Se (sC a.property b.property),?_,
  (Nr (by decide:0<5) l).trans p.le⟩
 intro x
 apply i.2 x 1
 have:=(WL (Wr (pM P) A)).1
 exact(RB _).trans (w.trans (by decide))
lemma QL(n:irFamily G.subtype)(D:minNormal N)
  (E:Sc (N:Set (Proj G))=⊥)
  (F:4≤(Nc (Proj G)).factorization 3):
  ∃(J:Type) (_:Gr J) (_:Ft J) (ι:J→*G),(∀a b:J,a*b=b*a)∧
   (∀a,qmap G (ι a)^3=1)∧3^3≤Nc ((qmap G).comp ι).range:=by
 have:Fact (Np 3):=⟨by decide⟩
 let P:Sylow 3 G:=CA _
 obtain⟨A,S,H,I,o,w,K,L⟩:=syl_estimate D E P
 have f:A.index∣24:=K.trans (NF w)
 obtain⟨k,M⟩:=iC.mp P.isPGroup'
 have y:=A.index_dvd_card
 rw[M] at y
 obtain⟨a,_,d⟩:=(nP (by decide:Np 3)).mp y
 have O:A.index=1∨A.index=3:=by
  cases a with
  | zero=>exact .inl d
  | succ a=>
   cases a with
   | zero=>exact .inr d
   | succ a=>
    rw[d] at f
    exact((by decide:¬9∣24) ((Pp 3
     (by omega:2≤a+1+1)).trans f)).elim
 let ι:A→*G:=P.toSubgroup.subtype.comp A.subtype
 let T:=Wr (pM P) A
 let g:=(pQ P).comp A.subtype
 have lo:81≤Nc g.range*A.index:=
  (Nr (by decide:0<3) F).trans L.le
 have U:Nc g.range<81:=o.1.trans_le (Nr (by decide) w)
 have e:A.index=3:=O.resolve_left (λ h=>by rw[h,mO] at lo;omega)
 rw[e] at lo
 have z:27≤Nc g.range:=by omega
 have p:Nc (We T)=4:=by
  by_contra! h
  have R:Nc (We T)≤3:=by change Nc (We T)≤4 at w;omega
  exact(o.1.trans_le (Nr (by decide) R)).not_ge z
 have c:∀a b:A,a*b=b*a:=λ a b=>Se (sC a.property b.property)
 refine⟨A,Ii,Ii,ι,c,?_,z⟩
 let π:=Wp (pM P) A
 have r:Fi (pM P):=(GI G).comp P.toSubgroup.subtype_injective
 have l:=Ax (Wk (pM P) A r H I)
 rw[Sk,e] at l
 have:=(WL T).1
 obtain⟨σ,m⟩:=Ec 3 l
 have t:σ.val^3=1:=Ca Sv (show σ^3=1 by exact(Ca (λ k:ℕ=>σ^k) m.symm).trans (PO σ))
 have u:σ.val≠1:=λ h=>by
  rw[show σ=1 from Se h,orderOf_one] at m
  contradiction
 apply QK ι n c o p (by change 9<Nc g.range;omega) σ.val t u
 intro i j v x B
 obtain⟨s,t⟩:=σ.property
 rw[<-t]
 apply v (Mn s⁻¹ x)
 change(pQ P (s⁻¹*x.val*(s⁻¹)⁻¹))^3=1
 change(pQ P x.val)^3=1 at B
 rw[Mm,Mm,MI (pQ P) s⁻¹,conj_pow,B,mO,MC]
lemma simple4(i:irFamily G.subtype)(m:minNormal N)
  (c:Sc (N:Set (Proj G))=⊥)(s:irFamily (lifted N))
  (t:smooth235 (Nc (Proj G))):
  Nc (Proj G)≤51840:=by
 have:Fact (Np 3):=⟨by decide⟩
 have a:(Nc (Proj G)).factorization 2≤6:=by
  have h:=syl_bound m c 2 3 (by decide)
  omega
 have j:(Nc (Proj G)).factorization 3≤4:=by
  have h:=syl_bound m c 3 1 (by decide)
  omega
 by_cases k:(Nc (Proj G)).factorization 5≤1
 ·exact(sm_est NP.ne' t a j k).trans (by decide)
 have d:(Nc (Proj G)).factorization 5≤2:=by
  by_contra! h
  obtain⟨J,u,v,ι,e,p,o⟩:=KV m c 3 h
  have z:=CE 5 (by decide)
  obtain⟨b,l⟩:=full_axes i ι e p o z
  exact QA (by decide) z (KU i m c s (by decide) z b l)
   (l 0) (l 1) (by simp[GW])
 by_cases f:(Nc (Proj G)).factorization 3≤3
 ·exact(sm_est NP.ne' t a f d).trans (by decide)
 obtain⟨J,u,v,ι,e,p,o⟩:=QL i m c (by omega)
 have z:=CE 3 (by decide)
 obtain⟨b,l⟩:=full_axes i ι e p o z
 obtain⟨K,x,w,ι',n,g,r⟩:=KV m c 2 (by omega)
 have y:=QH i z (KU i m c s (by decide) z b l) ι' n g
 omega
end

-- In degree eight, equal products of pairs of weights give integral relations.
-- When the corresponding additive equations have only constant solutions,
-- determinants bound the size of the diagonal group modulo scalars.
section
open Module Matrix Submodule
variable{d:ℕ}
lemma KW[NZ d](M:BY (Fin d) (Fin d) ℝ):
  M.det^2≤((∑i,∑j,(M i j)^2)/d)^d:=by
 have h:=Matrix.posSemidef_self_mul_conjTranspose M
 have w:(0:ℝ)<∑_:Fin d,(1:ℝ):=by simpa using Dm d
 have s:=Real.geom_mean_le_arith_mean Fu (λ _:Fin d=>1)
  h.1.eigenvalues (λ _ _=>zero_le_one) w (λ i _=>h.eigenvalues_nonneg i)
 simp only[Real.rpow_one,Om,fC,FU,FF,
  NM,mO] at s
 have n:0≤∏i,h.1.eigenvalues i:=Finset.prod_nonneg (λ i _=>h.eigenvalues_nonneg i)
 have p:=Pl (Real.rpow_nonneg n _) s d
 rw[Real.rpow_inv_natCast_pow n (CZ d)] at p
 have ht:=h.1.trace_eq_sum_eigenvalues
 have a:=h.1.det_eq_prod_eigenvalues
 simp only[RCLike.ofReal_real_eq_id,id_eq] at ht a
 rw[<-ht,<-a] at p
 simpa[Mt,AX,Matrix.mul_apply,Pt] using p
def Hu(M:BY (Fin d) (Fin d) ℤ):=
 Al ℤ (Sr M.row)
lemma QO(M:BY (Fin d) (Fin d) ℤ)(m:M.det≠0):
  M.det.natAbs=Nc ((Fin d->ℤ)⧸Hu M):=by
 have l:=M.linearIndependent_rows_of_det_ne_zero m
 have h:=Submodule.natAbs_det_basis_change (Pf ℤ (Fin d))
  (Hu M) (Basis.span l)
 rw[Pi.basisFun_det_apply] at h
 erw [show((↑)∘(Basis.span l))=M.row by
  funext i;exact Basis.coe_span_apply _ i] at h
 exact h
def KX(z:Fin d->Cˣ):
  (Fin d->ℤ)→+Additive Cˣ where
 toFun x:=Additive.ofMul (∏j,z j^x j)
 map_zero':=by simp
 map_add' x y:=by simp[add_zsmul,Fd]
lemma KY{ι:Type}[Ft ι](M:BY (Fin d) (Fin d) ℤ)
  (m:M.det≠0)(z:ι->Fin d->Cˣ)(b:Fi z)
  (e:∀i j,∏k,z i k^M j k=1):
  Nc ι≤M.det.natAbs:=by
 let U:=(Fin d->ℤ)⧸Hu M
 have c:M.det.natAbs=Nc U:=QO M m
 have:Ft U:=Nz (by rw[<-c];exact Int.natAbs_ne_zero.mpr m)
 let f (i:ι):U→+Additive Cˣ:=QuotientAddGroup.lift (Hu M).toAddSubgroup
  (KX (z i)) (by
   change Hu M≤(KX (z i)).ker.toIntSubmodule
   apply Aj.mpr
   rintro _ ⟨j,rfl⟩
   exact Ca Additive.ofMul (e i j))
 let g (i:ι):Mu U→*C:={
  toFun:=λ x=>((f i x.toAdd).toMul:Cˣ)
  map_one':=by simp
  map_mul':=by simp}
 have a (i:ι) (k:Fin d):g i (A2
   (AL (p:=Hu M) (Ps k 1)))=(z i k:C):=by
  change(↑(∏j,z i j^((Ps k 1:Fin d->ℤ) j)):C)=_
  rw[BV k]
  ·simp
  ·intro j _ l
   simp[Pn l]
  ·simp
 have n:Fi g:=λ i j h=>b <|funext λ k=>Ue <|by
  rw[<-a,<-a,h]
 let:=Ff ι
 let:=Ff U
 have o:=((linearIndependent_monoidHom (Mu U) C).comp g n).fintype_card_le_finrank
 rw[c,NC,NC]
 simpa using o
end
section
open Matrix Module Submodule
variable{d:ℕ}
def Zr{K:Type}[Ring K](v:Fin d->ℤ):Fin d->K:=
 λ i=>v i
lemma JA(s:Set (Fin d->ℤ))
  (j:∀f:Md C (Fin d->C),(∀v∈s,f (Zr v)=0)->f=0):
  ∃M:BY (Fin d) (Fin d) ℤ,M.det≠0∧∀i,M.row i∈s:=by
 classical
 let t:=(Zr (K:=C)) '' s
 have h:Al C t=⊤:=by
  by_contra! ht
  obtain⟨f,k,m⟩:=(Al C t).exists_le_ker_of_lt_top ht.lt_top
  exact k (j f λ v c=>m <|Ss ⟨v,c,rfl⟩)
 obtain⟨v,c,a,l⟩:=EI C t
 rw[h] at a
 let b:Mb v C (Fin d->C):=
  Basis.mk l (by rw[<-a,A5,BA])
 have:Ft v:=MB b
 let:=Ff v
 let e:Fin d ≃ v:=Fe (by
  rw[FF,<-mB b,Module.finrank_pi,FF])
 choose w n o using λ i:Fin d=>c (e i).property
 let M:=Matrix.of w
 refine⟨M,?_,n⟩
 have p:LI C (M.map (Int.cast:ℤ->C)).row:=by
  change LI C (λ i=>Zr (w i))
  simp_rw[o]
  exact l.comp e e.injective
 have g:=(Matrix.isUnit_iff_isUnit_det _).mp
  (Matrix.linearIndependent_rows_iff_isUnit.mp p)
 rw[<-iD] at g
 exact λ r=>g.ne_zero (by rw[r,Int.cast_zero])
lemma cE{ι:Type}[Ft ι][NZ d](s:Set (Fin d->ℤ))
  (e:∀f:Md C (Fin d->C),(∀v∈s,f (Zr v)=0)->f=0)
  (z:ι->Fin d->Cˣ)(g:Fi z)
  (l:∀i,∀v∈s,∏k,z i k^v k=1)
  (b:ℝ)(n:∀M:BY (Fin d) (Fin d) ℤ,M.det≠0->
   (∀i,M.row i∈s)->∑i,∑j,(M i j:ℝ)^2≤b):
  (Nc ι:ℝ)^2≤(b/d)^d:=by
 obtain⟨M,m,a⟩:=JA s e
 have o:=KY M m z g (λ i j=>l i _ (a j))
 have c:(Nc ι:ℝ)^2≤(M.det.natAbs:ℝ)^2:=by gcongr
 rw[Nat.cast_natAbs,Int.cast_abs,sq_abs,iD] at c
 refine(c.trans (KW _)).trans ?_
 change((∑i,∑j,(M i j:ℝ)^2)/d)^d≤(b/d)^d
 exact Pl (by positivity) (div_le_div_of_nonneg_right (n M m a) (by positivity)) d
end
section
open Module Submodule Matrix
variable{d:ℕ}
def Qr(i j k l:Fin d):Fin d->ℤ:=
 (Ps i 1+Ps j 1)-(Ps k 1+Ps l 1)
lemma Qc{R:Type}[Ring R](i j k l:Fin d):
  Zr (K:=R) (Qr i j k l)=
   (Ps i 1+Ps j 1)-(Ps k 1+Ps l 1):=by
 funext x
 simp only[Zr,Qr,PA,CL,Int.cast_add,Int.cast_sub,C9]
 split_ifs<;>simp
lemma qE(z:Fin d->Cˣ){i j k l:Fin d}
  (e:z i*z j=z k*z l):
  ∏a,z a^Qr i j k l a=1:=by
 have u (b:Fin d):∏a,z a^((Ps b 1:Fin d->ℤ) a)=z b:=by
  rw[BV b]
  ·simp
  ·intro a _ c
   simp[Pn c]
  ·simp
 simp only[Qr,CL,PA,_root_.zpow_sub,_root_.zpow_add,
  DH,Db,u,e,MC]
lemma qN(i j k l:Fin d):
  ∑a,(Qr i j k l a:ℝ)^2≤4+
   (if i=j then (2:ℝ) else 0)+(if k=l then (2:ℝ) else 0):=by
 let u (a b:Fin d):Fin d->ℝ:=Ps a 1+Ps b 1
 have f (a b:Fin d):
   u a b⬝ᵥ u a b=2+(if a=b then (2:ℝ) else 0):=by
  simp only[u,add_dotProduct,dotProduct_add,single_dotProduct]
  by_cases h:a=b
  ·norm_num[h]
  ·norm_num[Pn h,Pn (Ns h),h]
 have n (a b c e:Fin d):0≤u a b⬝ᵥ u c e:=by
  apply EJ
  intro x _
  simp only[u,PA,C9]
  positivity
 simp_rw[sq]
 change(Zr (K:=ℝ) (Qr i j k l))⬝ᵥ (Zr (Qr i j k l))≤_
 rw[Qc]
 change(u i j-u k l)⬝ᵥ (u i j-u k l)≤_
 rw[sub_dotProduct,dotProduct_sub,dotProduct_sub,f,f]
 linarith[n i j k l,n k l i j]
variable{J:Type}
def rP{I:Type}(s:I->I->Prop)(w:J->I->C):Prop:=
 ∀u:I->C,(∀i j k l,s i j->s k l->
  (∀x,w x i*w x j=w x k*w x l)->u i+u j=u k+u l)->
  ∀a b,u a=u b
def qS(s:Fin d->Fin d->Prop)(w:J->Fin d->C):
  Set (Fin d->ℤ):={v|v=(λ _=>1)∨∃i j k l,s i j∧s k l∧
   (∀x,w x i*w x j=w x k*w x l)∧v=Qr i j k l}
variable[NZ d]
lemma QP{s:Fin d->Fin d->Prop}{w:J->Fin d->C}
  (r:rP s w)(f:Md C (Fin d->C))
  (b:∀v∈qS s w,f (Zr v)=0):f=0:=by
 let u (i:Fin d):=f (Ps i 1)
 have c:∀i j,u i=u j:=by
  apply r
  intro i j k l a e g
  have:=b _ (oI ⟨i,j,k,l,a,e,g,rfl⟩)
  rw[Qc,MS,mA,mA,Sz] at this
  exact this
 have a:=b _ (Oi rfl)
 have z:f (1:Fin d->C)=0:=by
  have m:Zr (K:=C) (λ _:Fin d=>1)=1:=by funext i;simp[Zr]
  rwa[m] at a
 rw[<-Finset.univ_sum_single (1:Fin d->C),mS] at z
 have n:∑i,u i=0:=z
 have o:∀i,u i=0:=λ i=>by
  have p:=(Fc (rfl:(Fu:fI (Fin d))=Fu) (λ j _=>c j i)).symm.trans n
  simpa[CZ d] using p
 apply(Pf C (Fin d)).ext
 intro i
 simpa[u] using o i
lemma qB(s:Fin d->Fin d->Prop)(w:J->Fin d->C)
  {c e:ℝ}(m:∀i j k l,s i j->s k l->4+
   (if i=j then (2:ℝ) else 0)+(if k=l then (2:ℝ) else 0)≤c)
  (n:0≤e)(o:(d:ℝ)≤c+e)
  (M:BY (Fin d) (Fin d) ℤ)(p:M.det≠0)(v:∀i,M.row i∈qS s w):
  ∑i,∑j,(M i j:ℝ)^2≤d*c+e:=by
 obtain⟨b,f⟩:∃b:Fin d,∀i,M.row i=(λ _=>1)->i=b:=by
  by_cases h:∃b,M.row b=(λ _=>1)
  ·obtain⟨b,f⟩:=h
   exact⟨b,λ i g=>(M.linearIndependent_rows_of_det_ne_zero p).injective (g.trans f.symm)⟩
  exact⟨0,λ i g=>(h ⟨i,g⟩).elim⟩
 calc
  _≤∑i:Fin d,(c+if i=b then e else 0):=by
   refine Ap λ i _=>?_
   change(∑j,(M.row i j:ℝ)^2)≤_
   rcases v i with h|⟨a,x,y,z,r,t,_,h⟩
   ·rw[IP (f i h),h]
    simpa using o
   rw[h]
   apply(qN a x y z).trans
   exact(m _ _ _ _ r t).trans (le_add_of_nonneg_right (by split<;>simp[n]))
  _=_:=by simp[Fd]
end
section
open Module
variable{J D:Type}[Gr J][Ft J][Gr D]{d:ℕ}[NZ d]
 {s:Fin d->Fin d->Prop}{w:J->Fin d->C}
lemma QQ(F:rP s w)(f:∀x i,w x i≠0)(g:J→*D)
  (G:∀x y,(∃r:C,∀i,w x i=r*w y i)->g x=g y)
  {c e:ℝ}(H:∀i j k l,s i j->s k l->4+
   (if i=j then (2:ℝ) else 0)+(if k=l then (2:ℝ) else 0)≤c)
  (I:0≤e)(K:(d:ℝ)≤c+e):
  ((Nc g.range:ℝ)*d)^2≤((d*c+e)/d)^d:=by
 choose a A using λ x:g.range=>x.property
 choose r m using λ x:g.range=>
  IE (∏i,w (a x) i)⁻¹ (Dm d)
 have B (x):(∏i,w (a x) i)≠0:=Finset.prod_ne_zero_iff.mpr (λ i _=>f _ _)
 obtain⟨n,P⟩:=nr d
 have:Ft g.range:=fS _ g.rangeRestrict_surjective
 let t (x:g.range×RS d):=r x.1*x.2.val
 have ht (x):t x^d=(∏i,w (a x.1) i)⁻¹:=by
  unfold t
  rw[Pw,m,x.2.property,mO]
 have b (x):t x≠0:=λ n=>Iz (B x.1)
  ((ht x).symm.trans (by rw[n,Zp (CZ d)]))
 let z (x:g.range×RS d) (i:Fin d):=Um
  (t x*w (a x.1) i) (mz (b x) (f _ _))
 have L:Fi z:=by
  rintro⟨x,y⟩ ⟨u,v⟩ h
  have E (i):t (x,y)*w (a x) i=t (u,v)*w (a u) i:=
   Ca UV (Cf h i)
  have R:x=u:=by
   apply Se
   rw[<-A,<-A u]
   refine G _ _ ⟨(t (x,y))⁻¹*t (u,v),λ i=>?_⟩
   rw[MA,<-E,iL (b _)]
  subst u
  have M:r x*y.val=r x*v.val:=mC (f _ _) (E 0)
  have o:r x≠0:=left_ne_zero_of_mul (b (x,y))
  rw[show y=v from Se (Av o M)]
 have p (x) (v) (N:v∈qS s w):∏i,z x i^v i=1:=by
  rcases N with rfl|⟨i,j,k,l,_,_,O,rfl⟩
  ·apply Ue
   simp[z,Db,ht,B]
  apply qE
  apply Ue
  simp only[z,Units.val_mul,Units.val_mk0]
  rw[BI,O _,BI]
 have h:=cE _ (QP F) z L p _ (qB s w H I K)
 rw[Pd,n,Nat.cast_mul] at h
 exact h
lemma QR{w:J->Fin 8->C}
  (a:rP (·≠·) w)(b:∀x i,w x i≠0)(g:J→*D)
  (f:∀x y,(∃r:C,∀i,w x i=r*w y i)->g x=g y):
  Nc g.range<64:=by
 have h:=QQ a b g f (c:=4) (e:=4)
  (λ i j k l m n=>by simp[m,n]) (by norm_num) (by norm_num)
 by_contra! o
 have p:(64:ℝ)≤Nc g.range:=by exact_mod_cast o
 have t:(64*8:ℝ)^2≤((Nc g.range:ℝ)*8)^2:=by gcongr
 norm_num at h
 norm_num at t
 linarith
end
section
open Equiv Perm Subgroup Module
open scoped commutatorElement
variable{I:Type}[Ft I]{p:ℕ}[hp:Fact p.Prime]
lemma QU(H:Sg (Ep I))(e:Ip p H)
  (k:p∣Nc H)(i:¬p∣H.index):
  ∃g∈H,g.IsCycle:=by
 classical
 let:=Ff I
 obtain⟨f,a⟩:=Ec p (k.trans H.card_subgroup_dvd_card)
 have b:f≠1:=by
  intro h
  rw[h,orderOf_one] at a
  exact hp.out.ne_one a.symm
 obtain⟨x,l⟩:∃x,f x≠x:=by
  by_contra! h
  exact b (Ee h)
 let c:=f.cycleOf x
 have j:c.IsCycle:=isCycle_cycleOf f l
 have m:OO c=p:=(Nat.dvd_prime hp.out).mp
  ((f.orderOf_cycleOf_dvd_orderOf x).trans a.dvd)|>.resolve_left
   (λ h=>j.ne_one (Ek.mp h))
 have d:Ip p (Eo c):=E1
  (show Nc (Eo c)=p^1 by rw[E2,m,pow_one])
 obtain⟨P,n⟩:=d.exists_le_sylow
 obtain⟨g,o⟩:=MulAction.exists_smul_eq (Ep I) P (e.toSylow i)
 refine⟨g*c*g⁻¹,?_,j.conj⟩
 change g*c*g⁻¹∈e.toSylow i
 rw[<-o,Sylow.smul_def]
 exact⟨c,n (mem_zpowers _),rfl⟩
lemma oB{d:ℕ}{J:Type}{w:J->Fin d->C}
  (r:rP (·≠·) w)(a:J)(z:C)
  (e:z≠0)(f:z^2≠1)(b:∀i,w a i=1∨w a i=z):
  ∀i j,w a i=w a j:=by
 classical
 let u (i):=if w a i=z then (1:C) else 0
 have n:z≠1:=λ h=>f (by rw[h,Op])
 have h (i j):(w a i*w a j=1∧u i+u j=0)∨
   (w a i*w a j=z∧u i+u j=1)∨(w a i*w a j=z^2∧u i+u j=2):=by
  rcases b i with h|h<;>rcases b j with k|k<;>simp[u,h,k,n.symm,sq,one_add_one_eq_two]
 have t:z^2≠z:=λ o=>n (Av e (by rw[<-sq,o,mO]))
 have s:∀i j,u i=u j:=by
  apply r
  intro i j k l _ _ m
  have:=m a
  rcases h i j with c|c|c<;>rcases h k l with g|g|g<;>grind
 intro i j
 have:=s i j
 unfold u at this
 split_ifs at this<;>grind
end
section
open Equiv Perm Subgroup Module
open scoped commutatorElement
variable{P:Type}[Gr P][Ft P]{p:ℕ}[hp:Fact p.Prime]
lemma QV(o:Ip p P)(y:¬p∣8)
  (T:P→*MD 8)(z:Fi T)
  (A:Sg P)[A.Normal]
  (b:Mb (Fin 8) C (Vd 8))(w:Fin 8->We (Wr T A))
  (B:∀a i,Wr T A a (b i)=(w i).val a•b i)
  (D:rP (·≠·) (λ a i=>(w i).val a))
  (g:P)(r:(Wp T A g).IsCycle):False:=by
 classical
 have:Gn P:=o.isNilpotent
 let ρ:Dn A:=Mn g⁻¹
 let f:=Wp T A g
 let S:=Wr T A
 have:=(WL S).1
 obtain⟨x,t⟩:∃x,f x≠x:=r.imp λ _ h=>h.1
 have E:C4 (Nc A) 8:=by
  obtain⟨n,F⟩:=iC.mp (o.to_subgroup A)
  rw[F]
  exact(hp.out.coprime_pow_of_not_dvd y).symm
 have ht (i:We S) (a:A) (h:i.val a^8=1):i.val a=1:=by
  apply Ek.mp
  exact Nat.eq_one_of_dvd_coprimes E (Oo (by
   rw[<-wP,Po,Wo])) (Oo h)
 suffices G:∀n,∀a:A,a.val∈Dg P n->ρ a=a by
  apply t
  refine Se (funext λ a=>?_)
  change x.val (ρ a)=x.val a
  rw[G (Gc P) a (by simp)]
 intro n
 induction n with
 | zero=>
  intro a d
  have e:a=1:=Se (by simpa using d)
  rw[e,MO]
 | succ n ih=>
  intro a d
  let u:=a*(ρ a)⁻¹
  have e:u.val=⁅a.val,g⁻¹⁆:=by
   change a.val*(g⁻¹*a.val*(g⁻¹)⁻¹)⁻¹=_
   rw[CD];group
  have H:=ih u (by rw[e];exact BU.mp d g⁻¹)
  have l (i:We S):(f i).val u=i.val u:=by
   change i.val (ρ u)=i.val u
   rw[H]
  have m (i:We S):i.val u=1∨i.val u=x.val u:=by
   by_cases h:f i=i
   ·left
    have c:i.val (ρ a)=i.val a:=Ca (λ j:We S=>j.val a) h
    unfold u
    rw[wM,wi,c,Af (Wn _ _ _)]
   right
   obtain⟨k,rfl⟩:=r.exists_pow_eq t h
   clear h
   induction k with
   | zero=>rfl
   | succ k I=>rw[PS,Perm.mul_apply,l,I]
  have J (i j:Fin 8):(w i).val u=(w j).val u:=by
   by_cases h:x.val u^2=1
   ·have c:=ht x u (by change x.val u^(2*4)=1;rw[Pm,h,Op])
    exact((m (w i)).elim id (·.trans c)).trans ((m (w j)).elim id (·.trans c)).symm
   exact oB D u _ (Wn _ x _) h (λ k=>m (w k)) i j
  have s:T u.val=(w 0).val u•(1:MD 8):=by
   apply b.ext
   intro i
   rw[La,Aa,<-J i]
   exact B u i
  have v:LinearMap.det (T u.val)=1:=by
   rw[e,CD]
   let φ:P→*C:=(LinearMap.det:MD 8→*C).comp T
   change φ (a.val*g⁻¹*a.val⁻¹*(g⁻¹)⁻¹)=1
   rw[Mm,Mm,Mm,mul_right_comm (φ a.val),<-Mm,MC,
    MO,Om,<-Mm,MC,MO]
  rw[s,AR,VD,MO,mO] at v
  rw[ht _ _ v,one_smul] at s
  have K:u=1:=Se (z (s.trans (MO T).symm))
  exact(mo.mp K).symm
end
section
open Module Subgroup Equiv
def tightDiag(G:Sg (lD 8)):Prop:=
 ∀{J I:Type} (ι:J->G) (b:Mb I C (Vd 8))
  (w:J->I->C),(∀x i,GM G (ι x) (b i)=w x i•b i)->
   rP (·≠·) w
variable{G:Sg (lD 8)}[Ft G]{N:Sg (Proj G)}
 {p:ℕ}[hp:Fact p.Prime]
omit [Ft G] in
lemma tB(c:irFamily G.subtype)(ht:tightDiag G)
  {J:Type}[Gr J][Ft J](ι:J→*G)(e:∀a b:J,a*b=b*a):
  Nc ((qmap G).comp ι).range<64:=by
 let T:=(GM G).comp ι
 obtain⟨b,w,d⟩:=Ht T e
 refine QR (ht ι b (λ x i=>(w i).val x) d)
  (λ x i=>Wn T (w i) x) _ ?_
 rintro x y ⟨r,f⟩
 apply(peq c _ _).mpr
 have v:T x=r•T y:=by
  apply b.ext
  intro i
  rw[d,La,d,SS,f]
 exact⟨r,Lf v⟩
lemma QW{s:ℕ}
  (ht:tightDiag G)(o:¬p∣8)(l:¬p^(s+1)∣(8:ℕ).factorial)
  (P:Sylow p G)(A:Sg P)[A.Normal](u:Ce A)
  (m:Sc (A:Set P)≤A)
  (n:Nc (We (Wr (pM P) A))≤8):
  A.index≤p^(s-1):=by
 by_contra! r
 have:=(WL (Wr (pM P) A)).1
 let π:=Wp (pM P) A
 have f:Fi (pM P):=(GI G).comp P.toSubgroup.subtype_injective
 have v:=Ax (Wk (pM P) A f u m)
 rw[Sk] at v
 have g:p^(s-1)<Nc π.range:=r.trans_le (Nd NP v)
 have c:Ip p π.range:=
  P.isPGroup'.of_surjective π.rangeRestrict π.rangeRestrict_surjective
 obtain⟨k,e⟩:=iC.mp c
 rw[e] at g
 have t:=(NR hp.out.one_lt).mp g
 have y:p∣Nc π.range:=by rw[e];exact DS _ (by omega)
 have z:¬p∣π.range.index:=by
  intro h
  apply l
  have j:=NF n
  rw[<-pC,<-π.range.card_mul_index,e] at j
  rw[pS]
  exact(Nat.mul_dvd_mul (Pp _ (by omega:s≤k)) h).trans j
 obtain⟨_,⟨x,rfl⟩,B⟩:=QU π.range c y z
 obtain⟨b,w,d⟩:=Ht (Wr (pM P) A)
  (λ a b=>Se (sC a.property b.property))
 exact QV P.isPGroup' o _ f A b w d
  (ht (P.toSubgroup.subtype.comp A.subtype) b (λ a i=>(w i).val a) d) x B
lemma tO(i:irFamily G.subtype)(ht:tightDiag G)
  (m:minNormal N)(d:Sc (N:Set (Proj G))=⊥)
  {s t:ℕ}(o:¬p∣8)(e:¬p^(s+1)∣(8:ℕ).factorial)
  (c:64≤p^t):
  (Nc (Proj G)).factorization p<t+(s-1):=by
 let P:Sylow p G:=CA _
 obtain⟨A,l,u,f,n,w,r,k⟩:=syl_estimate m d P
 have g:=tB i ht (P.toSubgroup.subtype.comp A.subtype)
  (λ a b=>Se (sC a.property b.property))
 have j:=QW ht o e P A u f w
 apply(NR hp.out.one_lt).mp
 rw[k,B8]
 exact mP (g.trans_le c) j
  (Nat.zero_le _) (pow_pos hp.out.pos _)
lemma tF(i:irFamily G.subtype)(ht:tightDiag G)
  (m:minNormal N)(c:Sc (N:Set (Proj G))=⊥)
  (o:smooth235 (Nc (Proj G)))(a:(Nc (Proj G)).factorization 2≤10):
  Nc (Proj G)≤3317760:=by
 have:Fact (Np 3):=⟨by decide⟩
 have:Fact (Np 5):=⟨by decide⟩
 have b:(Nc (Proj G)).factorization 3≤4:=
  NS (tO (p:=3) (s:=2) (t:=4) i ht m c
   (by decide) (by decide) (by decide))
 have d:(Nc (Proj G)).factorization 5≤2:=
  NS (tO (p:=5) (s:=1) (t:=3) i ht m c
   (by decide) (by decide) (by decide))
 exact(sm_est NP.ne' o a b d).trans (by decide)
end
section
open Subgroup
variable{K:Type}[Gr K][Ft K]
lemma fK(H:Fin 4->Sg K)[∀i,(H i).Normal]
  (o:∀i,(H i).index≤4)
  (E:∀i j:Fin 4,i≠j->∀x y:K,
   (∀k,k≠i->k≠j->x∈H k)->
   y∈H j->x⁻¹*y∈H i->x∈H i):
  (⨅i,H i).index≤16:=by
 by_contra! h
 let q:=QM (H 0)
 have s (j k l:Fin 4) (F:j≠0) (G:∀u:Fin 4,u=0∨u=j∨u=k∨u=l):
   ∃x,q x≠1∧(∀u,u≠0->u≠j->x∈H u)∧q x∉(H j).map q:=by
  obtain⟨x,m,p⟩:=Bk (show(⨅i,H i)<H k⊓H l from
   lt_of_le_of_ne (le_inf (iInf_le _ _) (iInf_le _ _)) λ e=>by
    rw[e] at h
    exact h.not_ge (index_inf_le.trans (Nm (o k) (o l))))
  have d:∀u,u≠0->u≠j->x∈H u:=by
   intro u n f
   rcases G u with rfl|rfl|rfl|rfl
   ·contradiction
   ·contradiction
   ·exact m.1
   ·exact m.2
  have r:x∉H 0:=by
   intro I
   apply p
   rw[mem_iInf]
   intro u
   rcases G u with rfl|rfl|rfl|rfl
   ·exact I
   ·exact E _ 0 F x x (λ u f n=>d u n f)
     I (by simp)
   ·exact m.1
   ·exact m.2
  refine⟨x,λ w=>r ((Qi _).mp w),d,?_⟩
  rintro⟨y,J,L⟩
  exact r (E 0 j F.symm x y d J (Qe.mp L.symm))
 obtain⟨a,_,_,M⟩:=s 1 2 3 (by decide) (by decide)
 obtain⟨b,z,n,g⟩:=s 2 3 1 (by decide) (by decide)
 obtain⟨c,A,f,_⟩:=s 3 1 2 (by decide) (by decide)
 let R:=(H 1).map q
 have N:R≠⊤:=λ t=>M (show q a∈R by rw[t];trivial)
 have P:Nc R*R.index≤4:=R.card_mul_index.le.trans (o 0)
 have S:=one_lt_index_of_ne_top N
 let u:R:=⟨q b,⟨b,n 1 (by decide) (by decide),rfl⟩⟩
 let v:R:=⟨q c,⟨c,f 1 (by decide) (by decide),rfl⟩⟩
 have d:u≠1:=λ e=>z (Ca Sv e)
 have O:v≠1:=λ e=>A (Ca Sv e)
 have:NO R:=⟨u,1,d⟩
 have B:Nc R=2:=by
  have r:1<Nc R:=Finite.one_lt_card
  nlinarith
 have D:=((D1 (1:R)).mp B).unique d O
 exact g ⟨c,f 2 (by decide) (by decide),Ca Sv D.symm⟩
end
section
abbrev Bl:=Fin 4
abbrev Fx:=Bl×Fin 2
def Tw(a:Fx):Fx:=(a.1,1-a.2)
@[simp] theorem tf (a:Fx):(Tw a).1=a.1:=rfl
@[simp] theorem tt (a:Fx):Tw (Tw a)=a:=by
 simp[Tw]
@[simp] theorem Tn:∀a:Fx,Tw a≠a:=by decide
lemma NT{a b:Fx}(h:a.1=b.1)(c:a≠b):b=Tw a:=
 (by decide:∀a b:Fx,a.1=b.1->a≠b->b=Tw a) a b h c
def bS(i:Bl)(a:Fx):C:=
 if i=a.1 then -1 else 1
lemma QX{a b c d:Fx}
  (h:∀i,bS i a*bS i b=bS i c*bS i d):
  (a.1=b.1∧c.1=d.1)∨(a.1=c.1∧b.1=d.1)∨(a.1=d.1∧b.1=c.1):=by
 have e:=h a.1
 have f:=h b.1
 have g:=h c.1
 simp[bS] at e f g
 grind
variable{J:Type}{w:J->Fx->C}
def pR(w:J->Fx->C)(a:Fx)(x:J):=
 w x a/w x (Tw a)
lemma IB(a:Fx):pR w (Tw a)=(pR w a)⁻¹:=by
 funext x
 simp[pR]
lemma KZ(v:rP (·≠·) w)
  (n:∀x i,w x i≠0)(A:∀i,∃x,w x=bS i)
  (u:Fx->C)(c:∀i,u (Tw i)=-u i)
  (B:∀i,pR w i=1->u i=0)
  (D:∀i j,i.1≠j.1->pR w i=pR w j->u i=u j)(a:Fx):
  u a=0:=by
 have p (i j:Fx) (o:i.1=j.1) (y:∀x,w x i=w x j):
   u i=u j:=by
  by_cases h:i=j
  ·rw[h]
  rw[NT o h] at y ⊢
  have r:pR w i=1:=by
   funext x
   simp[pR,y x,n]
  rw[c,B _ r,B1]
 have b (i j k l:Fx) (h:i.1≠j.1)
   (s:i.1=k.1) (t:j.1=l.1) (e:∀x,w x i*w x j=w x k*w x l):
   u i+u j=u k+u l:=by
  by_cases E:i=k
  ·subst k
   rw[p j l t (λ x=>Av (n _ _) (e x))]
  by_cases F:j=l
  ·subst l
   rw[p i k s (λ x=>mC (n _ _) (e x))]
  rw[NT s E,NT t F] at e ⊢
  have G:pR w i=pR w (Tw j):=by
   funext x
   simp only[pR,tt]
   rw[DI (n _ _) (n _ _),e,mc (w x (Tw i))]
  have m:=D i (Tw j) h G
  rw[c] at m
  rw[c,c,m]
  ring
 have H:∀i j,u i=u j:=by
  apply v
  intro i j k l d f e
  have h:∀z,bS z i*bS z j=bS z k*bS z l:=by
   intro z
   obtain⟨x,o⟩:=A z
   rw[<-o,e]
  rcases QX h with h|h|h
  ·rw[NT h.1 d,NT h.2 f,c,c,aC,aC]
  ·by_cases g:i.1=j.1
   ·rw[NT g d,NT (h.1.symm.trans (g.trans h.2)) f,c,c,
     aC,aC]
   exact b _ _ _ _ g h.1 h.2 e
  ·by_cases g:i.1=j.1
   ·rw[NT g d,NT (h.2.symm.trans (g.symm.trans h.1)) f,c,c,
     aC,aC]
   rw[AC (u k)]
   exact b _ _ _ _ g h.1 h.2 (λ x=>(e x).trans (mc ..))
 have e:=(H a (Tw a)).trans (c a)
 linear_combination e/2
lemma K0(r:rP (·≠·) w)
  (n:∀x i,w x i≠0)(c:∀i,∃x,w x=bS i)(a:Fx):
  (pR w a)⁻¹=pR w a:=by
 classical
 by_contra h
 let v (i):C:=if pR w i=pR w a then 1 else 0
 have e:=KZ r n c (λ i=>v i-v (Tw i))
  (λ i=>by simp) (λ i d=>by simp[v,IB,d])
  (λ i j _ b=>by simp[v,IB,b]) a
 simp[v,IB,h] at e
lemma QY(r:rP (·≠·) w)
  (n:∀x i,w x i≠0)(l:∀i,∃x,w x=bS i)
  (a:Fx)(o:pR w a≠1):
  ∃j,j.1≠a.1∧pR w j=pR w a:=by
 classical
 by_contra! h
 let v (i:Fx):C:=if i=a then 1 else 0
 have b (i) (c:pR w i≠pR w a):v i-v (Tw i)=0:=by
  have d:i≠a:=λ e=>c (by rw[e])
  have f:Tw i≠a:=λ e=>c (by
   rw[<-e,IB,K0 r n l])
  simp[v,d,f]
 have ht:=KZ r n l (λ i=>v i-v (Tw i))
  (λ i=>by simp) (λ i c=>b i (by rw[c];exact o.symm))
  (λ i j g d=>by
   have m:pR w j≠pR w a:=λ e=>g <|
    (not_not.mp λ k=>h i k (d.trans e)).trans
     (not_not.mp λ k=>h j k e).symm
   rw[b _ m,b _ (by rw[d];exact m)]) a
 simp[v] at ht
end
section
open Subgroup Module
variable{K:Type}[Gr K]{d:ℕ}[NZ d]
def sK(r:K→*lD d):Sg K where
 carrier:={x|PR (r x) 1}
 one_mem':=by change PR (r 1) 1;rw[MO];exact Gp _
 mul_mem':=by
  intro x y a b
  change PR (r (x*y)) 1
  rw[Mm]
  simpa using pm (show PR (r x) 1 from a) (show PR (r y) 1 from b)
 inv_mem':=by
  intro x a
  change PR (r x⁻¹) 1
  apply Jk (k:=r x)
  rw[<-Mm,Ic,MO,Om]
  exact ps a
lemma QZ(r:K→*lD d):(sK r).Normal:=by
 refine⟨λ x a y=>?_⟩
 change PR (r (y*x*y⁻¹)) 1
 rw[Mm,Mm,MI]
 simpa using pm (pm (Gp (r y))
  (show PR (r x) 1 from a)) (Gp (r y)⁻¹)
lemma Q0[Ft K](r:K→*lD 2)
  (ht:∀x,x∉sK r->lT C _ (r x).toLinearMap=0):
  (sK r).index≤4:=by
 classical
 let D:=K⧸sK r
 let:=Ff D
 let a:D->K:=Qo
 let T:K→*MD 2:={
  toFun:=λ x=>(r x).toLinearMap
  map_one':=by simp;rfl
  map_mul':=by intros;rw[Mm];rfl}
 have l:LI C (λ i:D=>T (a i)):=by
  apply Bj.mpr
  intro c e i
  have b:=Ca (λ v=>lT C _ (T (a i)⁻¹*v)) e
  rw[FS,mS,mul_zero,Mz,AB i] at b
  ·rw[Mc,<-Mm,Ic,MO,Ms] at b
   simpa[show(1:MD 2)=lI from rfl,Ef,VD] using b
  ·intro j _ f
   rw[Mc,<-Mm,Ms,show lT C _
    (T ((a i)⁻¹*a j))=0 from ht _ (λ h=>f (by
     have g:(↑(a i):D)=↑(a j):=Qe.mpr h
     simpa[a] using g.symm)),SZ]
  ·simp
 have h:=l.fintype_card_le_finrank
 rw[BT,VD,<-NC] at h
 exact h
lemma K1(r:K→*lD 2){x:K}
  (b:Mb (Fin 2) C (Vd 2))(w:Fin 2->C)
  (a:∀i,r x (b i)=w i•b i):
  x∈sK r↔w 0=w 1:=by
 constructor
 ·rintro⟨c,f⟩
  have e (i):w i=c:=
   si C (b.ne_zero i) ((a i).symm.trans (f (b i)))
  rw[e,e]
 ·intro g
  have h:(r x).toLinearMap=w 0•(1:MD 2):=by
   apply b.ext
   intro i
   change r x (b i)=w 0•b i
   rw[a]
   fin_cases i
   ·rfl
   ·rw[g];rfl
  exact⟨w 0,Lf h⟩
end

-- For the 2-part, analyze the permutation of pairs of eigenlines and
-- the signs in the kernel. Together with the odd-prime estimates this
-- gives tight_eight for rigid diagonal systems.
section
open Module Submodule Subgroup
variable{G:Sg Fh}{K:Type}[Gr K][Ft K]
structure bL(ι:K→*G) where
 r:Bl->K→*lD 2
 e:Bl->Vd 2→ₗ[C] Vd 8
 total:⊤≤⨆i,lR (e i)
 intertw:∀x i v,GM G (ι x) (e i v)=e i (r i x v)
variable{ι:K→*G}(B:bL ι)
omit [Ft K] in
lemma bL.Vz(S T:MD 8)(h:∀i v,S (B.e i v)=T (B.e i v)):
  S=T:=by
 rw[<-Sz,<-A3,Eg]
 refine B.total.trans (Il λ i _ a=>?_)
 obtain⟨v,rfl⟩:=a
 exact LK.mpr (Sz.mpr (h i v))
omit [Ft K] in
lemma bL.basis(b:Bl->Mb (Fin 2) C (Vd 2)):
  ∃c:Mb Fx C (Vd 8),∀a,c a=B.e a.1 (b a.1 a.2):=by
 let f (a:Fx):=B.e a.1 (b a.1 a.2)
 have s:⊤≤Al C (Sr f):=by
  refine B.total.trans (Il λ i=>?_)
  rw[<-EK,<-(b i).span_eq,map_span]
  exact span_mono (by rintro _ ⟨_,⟨j,rfl⟩,rfl⟩;exact⟨(i,j),rfl⟩)
 exact⟨basisOfTopLeSpanOfCardEqFinrank f s (by rw[VD];decide),
  λ a=>by simp[f]⟩
def bL.signs:Prop:=
 ∀i:Bl,∃x:K,∀j v,B.r j x v=bS i (j,0)•v
omit [Ft K] in
lemma bL.comm(a:Fi ι){x y:K}
  (h:∀i,B.r i x*B.r i y=B.r i y*B.r i x):x*y=y*x:=by
 apply a
 apply GI
 apply B.Vz
 intro i v
 simp only[Mm,Ma,B.intertw]
 exact Ca (B.e i) (Ca (λ z:lD 2=>z v) (h i))
def bL.dmap(B:bL ι)(A:Sg K)(i:Bl):A→*MD 2 where
 toFun x:=(B.r i x.val).toLinearMap
 map_one':=by simp;rfl
 map_mul' x y:=by rw[Subgroup.coe_mul,Mm];rfl
lemma bL.diag(ht:tightDiag G)(f:B.signs)(A:Sg K)
  (g:∀x y:A,x*y=y*x):
  ∃(b:Bl->Mb (Fin 2) C (Vd 2)) (w:Bl ⊕ A->Fx->C),
   rP (·≠·) w∧
   (∀x i,w x i≠0)∧(∀i,∃x,w x=bS i)∧
   ∀x:A,∀i j,B.r i x.val (b i j)=w (.inr x) (i,j)•b i j:=by
 choose b u d using λ i=>Ht (B.dmap A i) g
 obtain⟨c,e⟩:=B.basis b
 choose a l using f
 let w (x:Bl ⊕ A) (i:Fx):C:=
  D3 (λ j=>bS j i) (λ y=>(u i.1 i.2).val y) x
 refine⟨b,w,ht (λ x=>ι (D3 a A.subtype x)) c w ?_,?_,
  λ i=>⟨.inl i,rfl⟩,λ x i j=>d i x j⟩
 ·rintro(i|x) ⟨j,k⟩
  ·rw[e,B.intertw,show D3 a A.subtype (.inl i)=a i from rfl,l,Ms];rfl
  ·rw[e,B.intertw]
   have m:B.r j x.val (b j k)=(u j k).val x•b j k:=d j x k
   rw[show D3 a A.subtype (.inr x)=x.val from rfl,m,Ms]
   rfl
 ·rintro(j|x) i
  ·simp[w,bS];split<;>simp
  ·exact Wn _ (u i.1 i.2) x
omit [Ft K] in
lemma K2{x y:K}(e:x*y=y*x):
  ∃A:Sg K,x∈A∧y∈A∧∀a b:A,a*b=b*a:=by
 let s:Set K:={x,y}
 have:Ce (E3 s):=by
  apply Subgroup.isMulCommutative_closure
  simp only[s,AT,If]
  rintro a (rfl|rfl) b (rfl|rfl)<;>first|rfl|exact e|exact e.symm
 exact⟨E3 s,Ba (by simp[s]),
  Ba (by simp[s]),λ a b=>Se (sC a.property b.property)⟩
end
section
open Module Subgroup
variable{G:Sg Fh}{K:Type}[Gr K][Ft K]
 {ι:K→*G}(B:bL ι)(ht:tightDiag G)(hb:B.signs)
omit [Ft K] in
lemma Q1(A:Sg K)(b:Bl->Mb (Fin 2) C (Vd 2))
  (w:Bl ⊕ A->Fx->C)(n:∀x i,w x i≠0)
  (e:∀x:A,∀i j,B.r i x.val (b i j)=w (.inr x) (i,j)•b i j)
  (x:A)(a:Fx):
  x.val∈sK (B.r a.1)↔pR w a (.inr x)=1:=by
 rw[K1 _ _ _ (e x a.1),pR,De (n _ _)]
 rcases a with⟨i,j⟩
 fin_cases j
 ·rfl
 ·exact ec
include ht hb in
lemma bL.lb(i:Bl):(sK (B.r i)).index≤4:=by
 apply Q0
 intro x f
 obtain⟨A,a,_,g⟩:=K2 (x:=x) (y:=x) rfl
 obtain⟨b,w,k,n,s,d⟩:=B.diag ht hb A g
 let u:A:=⟨x,a⟩
 let v:=w (.inr u)
 have c:v (i,0)≠v (i,1):=mt (K1 _ _ _ (d u i)).mpr f
 have e:(v (i,0)/v (i,1))⁻¹=v (i,0)/v (i,1):=
  Cf (K0 k n s (i,0)) (.inr u)
 rw[inv_div,DI (n _ _) (n _ _)] at e
 have z:v (i,0)+v (i,1)=0:=by
  apply(MZ.mp (show(v (i,0)-v (i,1))*(v (i,0)+v (i,1))=0 by
   linear_combination -e)).resolve_left (sZ.mpr c)
 rw[Te C (b i),Mt]
 have l (j):(B.r i x).toLinearMap (b i j)=v (i,j)•b i j:=d u i j
 simpa[AX,AO,l,Bi] using z
include ht hb in
lemma bL.kB(E:Fi ι):
  (⨅i,sK (B.r i)).index≤16:=by
 have n (i:Bl):=QZ (B.r i)
 apply fK _ (B.lb ht hb)
 intro i j F x y s t z
 by_contra h
 have H:x*y=y*x:=by
  apply B.comm E
  intro k
  by_cases I:k=i
  ·subst k
   have d:PR (B.r i (x⁻¹*y)) 1:=z
   have f:=Hg d (B.r i x)
   rw[<-Mm,Ml] at f
   rw[f,<-MA,<-Mm (B.r i) x (x⁻¹*y),Ml,<-f]
  by_cases J:k=j
  ·subst k
   exact Hg t _
  exact(Hg (s k I J) _).symm
 obtain⟨A,g,l,L⟩:=K2 H
 obtain⟨b,w,M,D,N,O⟩:=B.diag ht hb A L
 have m:=Q1 B A b w D O
 let a:Fx:=(i,0)
 let u:A:=⟨x,g⟩
 let v:A:=⟨y,l⟩
 have o:pR w a≠1:=λ e=>h ((m u a).mpr (Cf e _))
 obtain⟨k,P,d⟩:=QY M D N a o
 by_cases c:k.1=j
 ·have p:y∈sK (B.r i):=(m v a).mpr (by
   rw[<-d,<-m];exact c.symm▸t)
  exact h ((sK _).inv_mem_iff.mp (by
   simpa using(sK (B.r i)).mul_mem z ((sK _).inv_mem p)))
 exact h ((m u a).mpr (by rw[<-d,<-m];exact s _ P c))
end
section
open Subgroup Module
variable{K J D:Type}[Gr K][Gr J][Gr D][Ft K]
lemma il(g:K→*D)(C':Sg K):
  Nc g.range≤Nc (g.comp C'.subtype).range*C'.index:=by
 rw[Cp,range_subtype,<-relIndex_ker,<-inf_relIndex_right,
  Ix Rt,<-Sk]
 exact Nd (Zo sF) (Ax IL)
lemma Wb{I L:Type}[Ft L](T:J→*MD 8)
  (b:Mb I C (Vd 8))(u:I->L)(z:L->J->C)
  (d:∀x i,T x (b i)=z (u i) x•b i):
  Nc (We T)≤Nc L:=by
 classical
 have:Ft I:=MB b
 let:=Ff I
 have h (w:We T):∃k,w.val=z k:=by
  obtain⟨v,f,e⟩:=Wv T w
  obtain⟨i,g⟩:∃i,b.repr v i≠0:=by
   by_contra! a
   exact f (b.repr.injective (by ext i;simp[a]))
  refine⟨u i,funext λ x=>mC g ?_⟩
  have a:T x v=∑j,b.repr v j•z (u j) x•b j:=by
   conv_lhs=>rw[<-b.sum_repr v]
   simp_rw[mS,Ms,d]
  have l:=Ca (λ y=>b.repr y i) ((e x).symm.trans a)
  simpa[CM,A4,Fa,mc] using l
 choose k c using h
 exact Ni k λ i j e=>Se
  ((c i).trans ((Ca z e).trans (c j).symm))
variable{G:Sg Fh}[Ft G]{N:Sg (Proj G)}
  {ι:K→*G}(B:bL ι)
abbrev bL.central(B:bL ι):=⨅i,sK (B.r i)
lemma bL.small(a:Fi ι)(c:Ip 2 K)
  (m:minNormal N)(d:Sc (N:Set (Proj G))=⊥):
  Nc (((qmap G).comp ι).comp B.central.subtype).range<16:=by
 let C':=B.central
 let f:=ι.comp C'.subtype
 have s (x:C') (i:Bl):PR (B.r i x.val) 1:=(mem_iInf.mp x.property) i
 have j (x y:C'):x*y=y*x:=
  Se (B.comm a λ i=>Hg (s y i) _)
 have e:=dc (GM G) (GI G) (qmap G) (Qs _)
  (λ K _=>no_pcore m d K) f j (c.to_subgroup C')
 choose z g using λ i (x:C')=>s x i
 let T:=(GM G).comp f
 obtain⟨b,k⟩:=B.basis (λ _=>Pf C (Fin 2))
 have l:Nc (We T)≤4:=by
  refine(Wb T b pF z ?_).trans (by simp[Bl])
  intro x i
  change GM G (ι x.val) (b i)=_
  rw[k,B.intertw,g,Ms]
  rfl
 exact e.1.trans_le (Nr (by decide) l)
lemma bL.bound(i:Fi ι)(a:Ip 2 K)
  (m:minNormal N)(c:Sc (N:Set (Proj G))=⊥)
  (ht:tightDiag G)(b:B.signs):
  Nc ((qmap G).comp ι).range<256:=by
 have h:=il ((qmap G).comp ι) B.central
 exact h.trans_lt (lt_of_le_of_lt (Nm (NS
  (B.small i a m c:_<15+1)) (B.kB ht b i)) (by decide))
end
section
open Equiv Subgroup
def F6:Sg (Ep Fx) where
 carrier:={f|∃p:Ep Bl,∀i,(f i).1=p i.1}
 one_mem':=⟨1,λ _=>rfl⟩
 mul_mem':=by
  rintro x y ⟨p,a⟩ ⟨q,b⟩
  exact⟨p*q,λ i=>by rw[Perm.mul_apply,a,b];rfl⟩
 inv_mem':=by
  rintro x ⟨p,a⟩
  refine⟨p⁻¹,λ i=>?_⟩
  apply p.injective
  rw[<-a]
  simp
def PM:F6→*Ep Bl where
 toFun f:=cC f.property
 map_one':=by
  apply Ee
  intro i
  exact(Cs (one_mem F6) (i,0)).symm
 map_mul' x y:=by
  apply Ee
  intro i
  have h (f:F6):∀i,(f.val i).1=cC f.property i.1:=
   Cs f.property
  exact(h (x*y) (i,0)).symm.trans ((h x (y.val (i,0))).trans
   (Ca (λ j:Bl=>(cC (show ∃p:Ep Bl,∀a,(x.val a).1=p a.1 from x.property):Ep Bl) j) (h y (i,0))))
lemma G8(f:F6)(a:Fx):
  (f.val a).1=PM f a.1:=Cs f.property a
def Hv(p:Bl->Ep (Fin 2)):F6:=
 ⟨Equiv.prodCongrRight p,1,λ _=>rfl⟩
lemma TM(p:Bl->Ep (Fin 2)):Hv p∈PM.ker:=by
 apply Mk.mpr
 exact Ee λ i=>(G8 (Hv p) (i,0)).symm
lemma K3:Nc PM.ker=16:=by
 let f (p:Bl->Ep (Fin 2)):PM.ker:=⟨Hv p,TM p⟩
 have b:Fi f:=by
  intro p q h
  exact funext λ i=>Ee λ j=>
   Ca (λ g:PM.ker=>(g.val.val (i,j)).2) h
 have s:Fs f:=by
  intro g
  have a (i:Bl) (j):(g.val.val (i,j)).1=i:=by
   rw[G8,show PM g.val=1 from g.property];rfl
  let u (i:Bl) (j:Fin 2):=(g.val.val (i,j)).2
  have c (i):Fi (u i):=by
   intro j k h
   have e:g.val.val (i,j)=g.val.val (i,k):=
    Pe ((a i j).trans (a i k).symm) h
   exact Ca DY (g.val.val.injective e)
  refine⟨λ i=>Eb (u i) (Finite.injective_iff_bijective.mp (c i)),?_⟩
  apply Se
  apply Se
  exact Ee λ⟨i,j⟩=>Pe (a i j).symm rfl
 rw[<-nC (Eb f ⟨b,s⟩),Nat.card_fun,pC,nF,show Nc Bl=4 by simp[Bl]]
 decide
lemma po:¬2∣F6.index:=by
 have s:Fs PM:=by
  intro p
  let f:F6:=⟨Equiv.prodCongr p (Equiv.refl _),p,λ _=>rfl⟩
  exact⟨f,Ee λ i=>(G8 f (i,0)).symm⟩
 have c:=F6.card_mul_index
 rw[<-PM.ker.card_mul_index,K3,Sk,
  PM.range_eq_top_of_surjective s,card_top,pC,pC] at c
 rw[show Nc Bl=4 by simp[Bl],show Nc Fx=8 by simp[Fx,Bl]] at c
 change 16*24*F6.index=40320 at c
 omega
def F5(i:Bl):F6:=
 Hv (λ j=>if j=i then Es 0 1 else 1)
lemma fB(i:Bl):F5 i∈PM.ker:=TM _
lemma ba(i:Bl)(a:Fx):
  (F5 i).val a=if a.1=i then Tw a else a:=by
 rcases a with⟨j,k⟩
 by_cases h:j=i
 ·subst j;fin_cases k<;>simp[F5,Hv,Tw]
 simp[F5,Hv,h]
lemma Q2(i:Bl):F5 i*F5 i=1:=by
 apply Se
 apply Ee
 intro a
 change(F5 i).val ((F5 i).val a)=a
 by_cases h:a.1=i<;>simp[ba,h]
lemma Q3(f:F6)(i:Bl):
  f*F5 i*f⁻¹=F5 (PM f i):=by
 rw[MM]
 apply Se
 apply Ee
 intro a
 change f.val ((F5 i).val a)=(F5 (PM f i)).val (f.val a)
 rw[ba,ba,G8]
 by_cases h:a.1=i
 ·rw[IP h,IP (by rw[h])]
  exact NT (by rw[G8,G8,tf]) (λ h=>
   Tn a (f.val.injective h.symm))
 rw[IN h,IN (λ e=>h ((PM f).injective e))]
end
section
open Equiv Subgroup MulAction
variable{P I:Type}[Gr P]
lemma Q4[Ft I](b:Nc I=8)
  (π:P→*Ep I)(d:Ip 2 P):
  ∃(e:Fx ≃ I) (ψ:P→*F6),ψ.ker=π.ker∧
   ∀x a,π x (e a)=e ((ψ x).val a):=by
 classical
 let:=Ff I
 let u:Fx ≃ I:=Fe (by rw[<-NC (α:=I),b];decide)
 let f:=u.symm.permCongrHom.toMonoidHom.comp π
 have F:=d.of_surjective f.rangeRestrict f.rangeRestrict_surjective
 obtain⟨z,g⟩:=F.nonempty_fixed_point_of_prime_not_dvd_card
  (Ep Fx⧸F6) po
 obtain⟨c,rfl⟩:=QS z
 have i (x:P):c⁻¹*(f x*c)∈F6:=by
  apply Qe.mp
  change(↑c:Ep Fx⧸F6)=(f.rangeRestrict x)•(↑c:Ep Fx⧸F6)
  exact(g (f.rangeRestrict x)).symm
 let ψ:P→*F6:={
  toFun x:=⟨c⁻¹*(f x*c),i x⟩
  map_one':=Se (by simp)
  map_mul' x y:=Se (by
   change c⁻¹*(f (x*y)*c)=c⁻¹*(f x*c)*(c⁻¹*(f y*c))
   rw[Mm];group)}
 refine⟨c.trans u,ψ,?_,?_⟩
 ·ext x
  rw[Mk,Mk,Subtype.ext_iff]
  change c⁻¹*(f x*c)=1↔π x=1
  rw[inv_mul_eq_one]
  constructor
  ·intro h
   apply u.symm.permCongrHom.injective
   rw[MO]
   change f x=1
   exact E0 (h.symm.trans (Om c).symm)
  intro h
  rw[show f x=1 from(Ca u.symm.permCongrHom h).trans (MO _),Om]
 ·intro x a
  change π x (u (c a))=u (c (c⁻¹ ((f x) (c a))))
  rw[show c⁻¹=c.symm from rfl,apply_symm_apply]
  change _=u (u.symm (π x (u (c a))))
  rw[apply_symm_apply]
lemma pow_index{p:ℕ}[a:Fact p.Prime][Ft P]
  (b:Ip p P)(A:Sg P):∃k,A.index=p^k:=by
 obtain⟨n,c⟩:=iC.mp b
 obtain⟨k,_,d⟩:=(nP a.out).mp (A.index_dvd_card.trans c.dvd)
 exact⟨k,d⟩
lemma order_pow_bound{n p b:ℕ}[a:Fact p.Prime]
  (c:∃k,n=p^k){d:ℕ}(e:n∣d)(f:¬p^(b+1)∣d):n≤p^b:=by
 obtain⟨k,rfl⟩:=c
 apply Nr a.out.pos
 by_contra! h
 exact f ((Pp _ h).trans e)
end
section
open Equiv Subgroup MulAction Set
lemma K4(H:Sg (Ep Bl))(c:8∣Nc H)
  (i j:Bl):∃f∈H,f i=j:=by
 have u:C6 H i=univ:=by
  by_contra h
  have p:=(SP (by toFinite_tac)).mpr (show(C6 H i).Nonempty from⟨i,mem_orbit_self i⟩)
  have l:=ncard_lt_ncard (ssubset_univ_iff.mpr h)
  have b:Nc Bl=4:=by simp[Bl]
  rw[ncard_univ,b] at l
  have d:=c.trans (rD H (C6 H i) (by
   intro g x
   exact⟨λ a=>by simpa using Ot g⁻¹ a,Ot g⟩))
  rw[AU,b] at d
  generalize (C6 H i).ncard=m at*
  interval_cases m<;>revert d<;>decide
 obtain⟨x,a⟩:=(show j∈C6 H i by rw[u];trivial)
 exact⟨x.val,x.property,a⟩
lemma K5{P:Type}[Gr P](a:Ip 2 P)(ψ:P→*F6):
  Nc (PM.comp ψ).range≤8:=by
 let f:=PM.comp ψ
 have F:=a.of_surjective f.rangeRestrict f.rangeRestrict_surjective
 have d:=f.range.card_subgroup_dvd_card
 rw[pC,show Nc Bl=4 by simp[Bl]] at d
 exact order_pow_bound (p:=2) (b:=3) (iC.mp F) d (by decide)
lemma Q5{P:Type}[Gr P](r:Ip 2 P)(ψ:P→*F6)
  (B:64≤Nc ψ.range):
  (∀i,F5 i∈ψ.range)∨
   (Nc ψ.range≤64∧(∀i j,F5 i*F5 j∈ψ.range)∧
    ∀i j,∃g:P,PM (ψ g) i=j):=by
 classical
 by_cases h:∀i,F5 i∈ψ.range
 ·exact Oi h
 push Not at h
 obtain⟨i,l⟩:=h
 let F:=ψ.range.subgroupOf PM.ker
 let f:=PM.comp ψ.range.subtype
 have s:f.range=(PM.comp ψ).range:=by simp[f,Cp]
 have t:Nc f.ker=Nc F:=nC {
  toFun a:=⟨⟨a.val.val,a.property⟩,a.val.property⟩
  invFun a:=⟨⟨a.val.val,a.property⟩,a.val.property⟩
  left_inv _:=rfl
  right_inv _:=rfl}
 have u:F≠⊤:=λ h=>l (show(⟨F5 i,fB i⟩:PM.ker)∈F by
  rw[h];trivial)
 have w:=F.one_lt_index_of_ne_top u
 have m:=F.card_mul_index
 rw[K3] at m
 have v:=f.ker.card_mul_index
 rw[t,Sk,s] at v
 have D:=K5 r ψ
 have E:8≤Nc F:=by nlinarith
 have n:F.index=2:=by nlinarith
 rw[n] at m
 have e:Nc (PM.comp ψ).range=8:=by
  rw[show Nc F=8 by omega] at v
  omega
 have c (j):F5 j∉ψ.range:=by
  obtain⟨_,⟨x,rfl⟩,c⟩:=K4 _ e.symm.dvd j i
  intro z
  have d:ψ x∈ψ.range:=⟨x,rfl⟩
  have:=ψ.range.mul_mem (ψ.range.mul_mem d z) (ψ.range.inv_mem d)
  rw[Q3,<-MonoidHom.comp_apply,c] at this
  exact l this
 right
 refine⟨by rw[e] at v;omega,(λ j k=>?_),?_⟩
 case refine_2=>
  intro a b
  obtain⟨_,⟨x,rfl⟩,c⟩:=K4 _ e.symm.dvd a b
  exact⟨x,c⟩
 let y (j):PM.ker:=⟨F5 j,fB j⟩
 let o:PM.ker⧸F:=↑(1:PM.ker)
 have p (j):(↑(y j):PM.ker⧸F)≠o:=
  λ h=>c j (show y j∈F by simpa using
   (show(1:PM.ker)⁻¹*y j∈F from Qe.mp h.symm))
 have A:=((D1 o).mp n).unique (p j) (p k)
 have d:(F5 j)⁻¹*F5 k∈ψ.range:=
  (show(y j)⁻¹*y k∈F from Qe.mp A)
 rwa[Br (Q2 j)] at d
end
section
open Module Submodule Subgroup
variable{G:Sg Fh}{K:Type}[Gr K]{ι:K→*G}
lemma bB(b:Mb Fx C (Vd 8))
  (h:∀x:K,∀i j,∃(k:Fin 2) (z:C),GM G (ι x) (b (i,j))=z•b (i,k)):
  ∃B:bL ι,∀i,Fi (B.e i)∧
   ∀j,B.e i (Pf C (Fin 2) j)=b (i,j):=by
 let a:=Pf C (Fin 2)
 let e (i:Bl):=a.constr C (λ j=>b (i,j))
 let l (i:Bl):=b.constr C (λ t=>if t.1=i then a t.2 else 0)
 have d (i j):e i (a j)=b (i,j):=Dh _ _ _ _
 have n (i j):l i (b (i,j))=a j:=by
  unfold l
  rw[Dh,IP rfl]
 have c (i):l i∘ₗ e i=lI:=a.ext (λ j=>by
  rw[Ay,d,n];rfl)
 have p (i):Fi (e i):=
  Function.LeftInverse.injective (g:=l i) (λ v=>Lf (c i) v)
 let f (i) (x):=l i∘ₗ GM G (ι x)∘ₗ e i
 have s (i x):e i∘ₗ f i x=GM G (ι x)∘ₗ e i:=by
  apply a.ext
  intro j
  obtain⟨k,z,w⟩:=h x i j
  simp only[f,Ay,d,w,Ms,n]
 have u (i x v):e i (f i x v)=GM G (ι x) (e i v):=Lf (s i x) v
 have m (i x y):f i x∘ₗ f i y=f i (x*y):=by
  apply lE
  intro v
  apply p i
  rw[Ay,u,u,u,Mm,Mm,Ma]
 have o (i):f i 1=lI:=by
  unfold f
  rw[MO,MO]
  exact c i
 let r (i):K→*lD 2:={
  toFun x:=lM (f i x) (f i x⁻¹)
   (by rw[m,MC,o]) (by rw[m,Ic,o])
  map_one':=AN (o i)
  map_mul' x y:=AN (m i x y).symm}
 refine⟨⟨r,e,?_,λ x i v=>(u i x v).symm⟩,λ i=>⟨p i,d i⟩⟩
 rw[<-b.span_eq,Aj]
 rintro _ ⟨⟨i,j⟩,rfl⟩
 exact mem_iSup_of_mem i ⟨a j,d i j⟩
lemma Q6(B:bL ι)(b:Mb Fx C (Vd 8))
  (c:∀i,Fi (B.e i)∧∀j,B.e i (Pf C (Fin 2) j)=b (i,j))
  (h:∀i,∃x,∀a,GM G (ι x) (b a)=bS i a•b a):B.signs:=by
 intro i
 obtain⟨x,d⟩:=h i
 refine⟨x,λ j v=>?_⟩
 have ht:(B.r j x).toLinearMap=bS i (j,0)•(1:MD 2):=by
  apply(Pf C (Fin 2)).ext
  intro k
  apply(c j).1
  rw[LC,<-B.intertw,La,Aa,Ms,(c j).2,d]
  rfl
 exact Lf ht v
end
section
lemma Q7{z:C}(a:z≠1){m:ℕ}(e:z^(2^m)=1):
  ∃n:ℕ,z^n=-1:=by
 induction m with
 | zero=>exact(a (by simpa using e)).elim
 | succ m ih=>
  rw[pS,Pm] at e
  rcases AV.mp e with h|h
  ·exact ih h
  exact⟨_,h⟩
def tU(p:F6)(s:Bl->Prop)[DecidablePred s]:=
 ∀a,p.val a=if s a.1 then Tw a else a
lemma tT{i j:Bl}(h:i≠j):
  tU (F5 i*F5 j) (λ k=>k=i∨k=j):=by
 intro a
 change(F5 i).val ((F5 j).val a)=_
 rw[ba,ba]
 by_cases b:a.1=i<;>by_cases c:a.1=j<;>
  simp[b,c]<;>grind
variable{A:Type}[Gr A]{w:A->Fx->C}{R:Sg F6}
def rr(w:A->Fx->C)(x:A)(i:Bl):=
 w x (i,0)/w x (i,1)
def gS(w:A->Fx->C)(i:Bl):=∃x,w x=bS i
omit [Gr A] in
lemma gT(n:∀x i,w x i≠0)
  (c:∀p∈R,∀x,∃y,∀a,w y a=w x a/w x (p.val a))
  (x:A){p:F6}(d:p∈R){s:Bl->Prop}[DecidablePred s](ht:tU p s):
  ∃y,∀k,(w y (k,0)=if s k then rr w x k else 1)∧
   w y (k,1)=(w y (k,0))⁻¹:=by
 obtain⟨y,b⟩:=c _ d x
 refine⟨y,λ k=>?_⟩
 have e:Tw (k,0)=(k,1):=rfl
 have f:Tw (k,1)=(k,0):=rfl
 rw[b,b,ht,ht]
 by_cases h:s k<;>simp[h,e,f,rr,n]
lemma K6(e:Ip 2 A)
  (p:∀x n a,w (x^n) a=w x a^n)
  (i:Bl){x:A}(f:w x (i,0)≠1)
  (y:∀j,j≠i->w x (j,0)=1)
  (b:∀j,w x (j,1)=(w x (j,0))⁻¹):gS w i:=by
 obtain⟨m,g⟩:=e x
 obtain⟨n,c⟩:=Q7 f (m:=m) (by
  rw[<-p,g,<-PZ x,p,PZ])
 refine⟨x^n,funext λ⟨j,k⟩=>?_⟩
 rw[p]
 by_cases h:i=j
 ·subst j
  simp only[bS]
  fin_cases k
  ·exact c
  ·change w x (i,1)^n=-1
   rw[b,iP,c,inv_neg_one]
 have d:=y j (Ns h)
 fin_cases k
 ·simpa[bS,h] using Ca (λ z:C=>z^n) d
 ·change w x (j,1)^n=bS i (j,1)
  simp[b,d,bS,h]
lemma Q8(r:Ip 2 A)
  (m:∀x i,w x i≠0)
  (t:∀x n a,w (x^n) a=w x a^n)
  (o:∀p∈R,∀x,∃y,∀a,w y a=w x a/w x (p.val a))
  (ht:∀i j,F5 i*F5 j∈R):
  (∃i,gS w i)∨∀x i j,rr w x i=rr w x j∧(rr w x i)^2=1:=by
 by_cases h:∃i,gS w i
 ·exact Oi h
 right
 have l (x i j) (c:i≠j) (v:rr w x j=1):rr w x i=1:=by
  obtain⟨y,b⟩:=gT m o x (ht i j) (tT c)
  by_contra e
  refine h ⟨i,K6 r t i (x:=y) ?_ ?_ (λ k=>(b k).2)⟩
  ·simpa[(b i).1] using e
  ·intro k z
   by_cases d:k=j
   ·subst k;simp[(b j).1,v]
   simp[(b k).1,z,d]
 have u (x i):rr w x i^2=1:=by
  obtain⟨j,k,c,f,d⟩:=(by decide:
   ∀i:Bl,∃j k:Bl,i≠j∧i≠k∧k≠j) i
  obtain⟨y,b⟩:=gT m o x (ht i j) (tT c)
  have s:=l y i k f (by simp[rr,(b k).2,(b k).1,Ns f,d])
  unfold rr at s
  rw[(b i).2,div_inv_eq_mul,(b i).1,IP (Oi rfl)] at s
  rwa[sq]
 intro x i j
 refine⟨?_,u x i⟩
 rcases eq_or_ne i j with h|h
 ·rw[h]
 rcases AV.mp (u x i) with e|e
 ·exact e.trans (l x j i (Ns h) e).symm
 rcases AV.mp (u x j) with g|g
 ·exact(l x i j h g).trans g.symm
 exact e.trans g.symm
end
section
open Module Submodule Subgroup
variable{A P:Type}[Gr A][Gr P]
lemma WB(T:A→*MD 8)(e:Fx ≃ We T):
  ∃b:Mb Fx C (Vd 8),∀x a,T x (b a)=(e a).val x•b a:=by
 choose v d c using λ a=>Wv T (e a)
 have h:LI C v:=
  wL T _ (λ a=>(e a).val) c d (Subtype.val_injective.comp e.injective)
 let b:=basisOfLinearIndependentOfCardEqFinrank h (by rw[VD];decide)
 exact⟨b,λ x a=>by simpa only[b,coe_basisOfLinearIndependentOfCardEqFinrank] using c a x⟩
lemma Q9(T:A→*MD 8)(e:Fx ≃ We T)
  (b:Mb Fx C (Vd 8))(d:∀x a,T x (b a)=(e a).val x•b a)
  {a:Fx}{v:Vd 8}(h:∀x,T x v=(e a).val x•v):
  ∃z:C,v=z•b a:=by
 refine⟨b.repr v a,?_⟩
 calc
  v=∑i,b.repr v i•b i:=(b.sum_repr v).symm
  _=_:=by
   refine AB a ?_ (by simp)
   intro i _ f
   suffices c:b.repr v i=0 by rw[c,Zs]
   by_contra c
   refine f (e.injective (Se (funext λ x=>mC c ?_)))
   have g:T x v=∑j,b.repr v j•(e j).val x•b j:=by
    conv_lhs=>rw[<-b.sum_repr v]
    simp_rw[mS,Ms,d]
   have k:=Ca (λ y=>b.repr y i) (g.symm.trans (h x))
   simpa[CM,A4,Fa,mc] using k
lemma Rh(T:P→*MD 8)(A:Sg P)[A.Normal]
  (e:Fx ≃ We (Wr T A))(ψ:P→*F6)
  (d:∀x a,Wp T A x (e a)=e ((ψ x).val a))
  (b:Mb Fx C (Vd 8))(c:∀x a,Wr T A x (b a)=(e a).val x•b a)
  (x:P)(a:Fx):∃z:C,T x (b a)=z•b ((ψ x).val a):=by
 apply Q9 (Wr T A) e b c
 intro y
 rw[<-d]
 change T y.val (T x (b a))=(e a).val (Mn x⁻¹ y)•T x (b a)
 rw[<-Ms,<-c]
 change _=T x (T (x⁻¹*y.val*(x⁻¹)⁻¹) (b a))
 rw[<-Ma,<-Ma,<-Mm,<-Mm,II,<-MA x,Ml]
variable[Ft A]{G:Sg Fh}[Ft G]{N:Sg (Proj G)}
lemma Rj(m:minNormal N)(k:Sc (N:Set (Proj G))=⊥)
  (ι:A→*G)(l:∀a b:A,a*b=b*a)(n:Ip 2 A)
  (b:Mb Fx C (Vd 8))(e:Fx ≃ We ((GM G).comp ι))
  (d:∀x a,(GM G).comp ι x (b a)=(e a).val x•b a)
  (f:∀x i j,rr (λ x a=>(e a).val x) x i=rr (λ x a=>(e a).val x) x j∧
         rr (λ x a=>(e a).val x) x i^2=1):
  Nc ((qmap G).comp ι).range<32:=by
 let T:=(GM G).comp ι
 let g:=(Rw T (e (0,0)) (e (0,1))).toHomUnits
 have o:g.ker.index≤2:=by
  obtain⟨c,s⟩:=nr 2
  let v (x):RS 2:=⟨g x,(f x 0 0).2⟩
  rw[Sk,<-c]
  exact ct g v λ x y h=>Ue (Ca Sv h)
 have p (x:g.ker) (i:Bl):(e (i,0)).val x.val=(e (i,1)).val x.val:=by
  apply(De (Wn _ _ _)).mp
  exact(f x.val i 0).1.trans (Ca UV (show g x.val=1 from x.property))
 have r:=dc (GM G) (GI G) (qmap G) (Qs _)
  (λ K _=>no_pcore m k K) (ι.comp g.ker.subtype) (λ a b=>Se (l a.val b.val)) (n.to_subgroup g.ker)
 have w:Nc (We (T.comp g.ker.subtype))≤4:=by
  apply(Wb _ b pF (λ i x=>(e (i,0)).val x.val) ?_).trans (by simp[Bl])
  rintro x ⟨i,j⟩
  change T x.val (b (i,j))=(e (i,0)).val x.val•b (i,j)
  fin_cases j
  ·exact d _ _
  rw[p]
  exact d _ _
 have c:=r.1.trans_le (Nr (by decide) w)
 exact(il ((qmap G).comp ι) g.ker).trans_lt
  ((Nm (NS (show _<15+1 from c)) o).trans_lt (by decide))
end
section
open Subgroup Module
variable{P:Type}[Gr P][Ft P](T:P→*MD 8)(A:Sg P)
 [A.Normal](ψ:P→*F6)(e:Fx ≃ We (Wr T A))
lemma Rq(k:Ip 2 P)
  (t:∀x a,Wp T A x (e a)=e ((ψ x).val a))
  (u:64≤Nc ψ.range)
  (f:Nc ψ.range≤64->
   ¬∀x i j,rr (λ x a=>(e a).val x) x i=rr (λ x a=>(e a).val x) x j∧
         rr (λ x a=>(e a).val x) x i^2=1):
  ∀i,gS (λ x a=>(e a).val x) i:=by
 let w (x:A) (a:Fx):=(e a).val x
 have b (x i):w x i≠0:=Wn _ _ _
 have l (x:A) (n:ℕ) (a):w (x^n) a=w x a^n:=wP _ _ _ _
 have m (g:P) (x:A) (a:Fx):
   w (Mn g⁻¹ x) a=w x ((ψ g).val a):=
  Ca (λ i:We (Wr T A)=>i.val x) (t g a)
 have o:∀p∈ψ.range,∀x,∃y,∀a,w y a=w x a/w x (p.val a):=by
  rintro _ ⟨g,rfl⟩ x
  refine⟨x*(Mn g⁻¹ x)⁻¹,λ a=>?_⟩
  rw[<-m,di]
  unfold w
  rw[wM,wi]
 have r:=k.to_subgroup A
 rcases Q5 k ψ u with h|⟨v,z,B⟩
 ·intro i
  obtain⟨x,c⟩:∃x,rr w x i≠1:=by
   by_contra! h
   have D:e (i,0)=e (i,1):=Se (funext λ x=>
    (De (b x (i,1))).mp (h x))
   exact(by decide:(0:Fin 2)≠1) (Ca DY (e.injective D))
  obtain⟨y,d⟩:=gT b o x (h i) (s:=(·=i)) (ba i)
  refine K6 r l i (x:=y) ?_ (λ j E=>?_) (λ j=>(d j).2)
  ·simpa[(d i).1] using c
  ·simp[(d j).1,E]
 obtain⟨i,x,c⟩:=(Q8 r b l o z).resolve_right (f v)
 intro j
 obtain⟨g,F⟩:=B j i
 refine⟨Mn g⁻¹ x,funext λ a=>?_⟩
 change w _ a=_
 rw[m,c,bS,G8,<-F,bS]
 simp
end
section
open Subgroup Module
variable{G:Sg Fh}[Ft G]{N:Sg (Proj G)}
lemma Ru(_hir:irFamily G.subtype)(o:minNormal N)
  (p:Sc (N:Set (Proj G))=⊥)(ht:tightDiag G)
  (P:Sylow 2 G)(A:Sg P)[A.Normal](v:Ce A)
  (w:Sc (A:Set P)≤A)
  (D:Nc (We (Wr (pM P) A))=8)
  (E:64≤A.index)
  (F:2048≤Nc ((pQ P).comp A.subtype).range*A.index):
  Nc (pQ P).range<2048:=by
 let T:=pM P
 have:Ft (We (Wr T A)):=(WL _).1
 let π:=Wp T A
 have f:π.ker=A:=by
  apply la (Wk T A ((GI G).comp P.toSubgroup.subtype_injective) v w)
  intro x g
  apply Mk.mpr
  apply Ee
  intro a
  apply Se
  funext y
  change a.val (Mn x⁻¹ y)=a.val y
  apply Ca a.val
  apply Se
  change x⁻¹*y.val*(x⁻¹)⁻¹=_
  rw[sC (A.inv_mem g) y.property,MR]
 obtain⟨e,ψ,l,r⟩:=Q4 D π P.isPGroup'
 have c:ψ.ker=A:=l.trans f
 have t:Nc ψ.range=A.index:=by rw[<-Sk,c]
 have H (x y:A):x*y=y*x:=Se (sC x.property y.property)
 obtain⟨b,m⟩:=WB (Wr T A) e
 have d:=Rq T A ψ e P.isPGroup' r (t.symm▸E) (by
  intro u I
  have s:=Rj o p (P.toSubgroup.subtype.comp A.subtype) H
   (P.isPGroup'.to_subgroup A) b e m I
  rw[t] at u
  exact F.not_gt ((Nm (NS s) u).trans_lt (by decide)))
 let K:=(PM.comp ψ).ker
 let ι:=P.toSubgroup.subtype.comp K.subtype
 have J:Fi ι:=P.toSubgroup.subtype_injective.comp K.subtype_injective
 obtain⟨B,L⟩:∃B:bL ι,∀i,Fi (B.e i)∧
   ∀j,B.e i (Pf C (Fin 2) j)=b (i,j):=by
  apply bB b
  intro x i j
  obtain⟨z,M⟩:=Rh T A e ψ r b m x.val (i,j)
  have h:PM (ψ x.val)=1:=x.property
  refine⟨((ψ x.val).val (i,j)).2,z,?_⟩
  change T x.val (b (i,j))=_
  rw[M,show(i,((ψ x.val).val (i,j)).2)=(ψ x.val).val (i,j)
   from Pe (by rw[G8,h];rfl) rfl]
 have n:B.signs:=by
  apply Q6 B b L
  intro i
  obtain⟨a,O⟩:=d i
  have g:a.val∈K:=by
   show PM (ψ a.val)=1
   rw[Mk.mp (show a.val∈ψ.ker by rw[c];exact a.property),MO]
  refine⟨⟨a.val,g⟩,λ k=>?_⟩
  exact(m a k).trans (Ca (λ z:C=>z•b k) (Cf O k))
 have R:=B.bound J (P.isPGroup'.to_subgroup K) o p ht n
 have S:K.index≤8:=by rw[Sk];exact K5 P.isPGroup' ψ
 exact(il (pQ P) K).trans_lt
  ((Nm (NS (show _<255+1 from R)) S).trans_lt (by decide))
lemma tight_eight(i:irFamily G.subtype)(m:minNormal N)
  (c:Sc (N:Set (Proj G))=⊥)(ht:tightDiag G)
  (o:smooth235 (Nc (Proj G))):
  Nc (Proj G)≤3317760:=by
 apply tF i ht m c o
 by_contra! h
 let P:Sylow 2 G:=CA _
 obtain⟨A,w,u,j,x,y,n,p⟩:=syl_estimate m c P
 have e:2048≤Nc ((pQ P).comp A.subtype).range*A.index:=
  (Nr (by decide:0<2) (show 11≤_ from h)).trans p.le
 have r:=tB i ht (P.toSubgroup.subtype.comp A.subtype)
  (λ a b=>Se (sC a.property b.property))
 have f:64≤A.index:=by
  obtain⟨k,g⟩:=pow_index P.isPGroup' A
  rw[g]
  change 2^6≤2^k
  apply Nr (by decide)
  by_contra! d
  apply e.not_gt
  have l:A.index≤32:=g.le.trans (Nr (by decide) (show k≤5 by omega))
  exact(Nm (NS r) l).trans_lt (by decide)
 have s:Nc (We (Wr (pM P) A))=8:=by
  by_contra! d
  apply f.not_gt
  have t:=n.trans (NF (show Nc
   (We (Wr (pM P) A))≤7 by omega))
  exact(order_pow_bound (b:=4) (pow_index P.isPGroup' A) t (by decide)).trans_lt (by decide)
 have d:=Ru i m c ht P A u j s f e
 apply d.not_ge
 have v:=(P.mapSurjective (Qs (SC G))).card_eq_multiplicity
 rw[DG] at v
 rw[pQ,Cp,range_subtype]
 exact(Nr (by decide:0<2) (show 11≤_ from h)).trans v.ge
end
namespace Wq
open Subgroup Module
variable{dim:ℕ}
structure Gu(G:Sg (lD dim)) where
 H:Sg (lD dim)
 norm:∀g:G,∀t∈H,g.val*t*g.val⁻¹∈H
variable{G:Sg (lD dim)}
def sO(S:Gu G)(W:sD dim):=
 ∀g:lD dim,g∈S.H->∀v∈W,g v∈W
section
variable{S:Gu G}{W:sD dim}
def GB(S:Gu G)(W:Sm C (Vd dim)):Prop:=
 W≠⊥∧sO S W∧
 ∀L:Sm C (Vd dim),L≠⊥->sO S L->Fr C W≤Fr C L
lemma JB[NZ dim](S:Gu G):∃W,GB S W:=by
 let Q:=λ W:Sm C (Vd dim)=>W≠⊥∧sO S W
 obtain⟨W,h⟩:=El Q (λ W=>Fr C W)
  ⟨⊤,Tb,λ _ _ _ _=>St⟩
 exact⟨W,h.1.1,h.1.2,λ _ l s=>LG (h.not_lt ⟨l,s⟩)⟩
def OS(w:sO S W):S.H→*(W ≃ₗ[C] W) where
 toFun a:={
  toFun:=λ v=>⟨a.val v.val,w _ a.property _ v.property⟩
  map_add':=λ _ _=>Se (mA a.val _ _)
  map_smul':=λ c _=>Se (Ms a.val c _)
  invFun:=λ v=>⟨a.val⁻¹ v.val,w _ (a⁻¹).property _ v.property⟩
  left_inv:=λ v=>Se (a.val.symm_apply_apply v.val)
  right_inv:=λ v=>Se (a.val.apply_symm_apply v.val)}
 map_one':=rfl
 map_mul':=λ _ _=>rfl
lemma IH(w:GB S W):irFamily (OS w.2.1):=by
 intro L l
 by_cases e:L=⊥
 ·exact Oi e
 right
 have m:L.map W.subtype≠⊥:=by
  obtain⟨v,a,n⟩:=(sI _).mp e
  exact(sI _).mpr ⟨v.val,⟨v,a,rfl⟩,λ h=>n (Se h)⟩
 have s:sO S (L.map W.subtype):=by
  rintro g b _ ⟨v,a,rfl⟩
  exact⟨_,l ⟨g,b⟩ _ a,rfl⟩
 have d:=w.2.2 _ m s
 rw[CH] at d
 exact sL DJ (by rw[FT];exact d)
def Of(g:G)(a:S.H):S.H:=
 ⟨g.val*a.val*g.val⁻¹,S.norm g a.val a.property⟩
lemma OM(g h:G)(a:S.H):
  Of (g*h) a=Of g (Of h a):=by
 apply Se
 change g.val*h.val*a.val*(g.val*h.val)⁻¹=g.val*(h.val*a.val*h.val⁻¹)*g.val⁻¹
 group
lemma Rx(w:sO S W)(g:G):
  sO S (IU g.val W):=by
 rintro b c _ ⟨v,d,rfl⟩
 let a:S.H:=⟨b,c⟩
 refine⟨_,w _ (Of g⁻¹ a).property v d,?_⟩
 exact Ca (λ k:lD dim=>k v) (show g.val*(g.val⁻¹*b*(g.val⁻¹)⁻¹)=b*g.val by group)
def GC(w:sO S W)(g:G)(F:mE C W):Prop:=
 ∀a:S.H,∀v,F (OS w a v)=OS w (Of g a) (F v)
lemma Ry(w:sO S W):
  GC w 1 (1:W ≃ₗ[C] W).toLinearMap:=by
 intro a v
 have h:Of 1 a=a:=Se (by simp[Of])
 rw[h]
 rfl
lemma Rz{b:sO S W}{g h:G}{u v:W ≃ₗ[C] W}
  (c:GC b g u.toLinearMap)(d:GC b h v.toLinearMap):
  GC b (g*h) (u*v).toLinearMap:=by
 intro a w
 change u.toLinearMap (v.toLinearMap (OS b a w))=
  OS b (Of (g*h) a) (u.toLinearMap (v.toLinearMap w))
 rw[d,c,OM]
lemma K7{w:sO S W}{g:G}{u:W ≃ₗ[C] W}
  (b:GC w g u.toLinearMap):GC w g⁻¹ (u⁻¹).toLinearMap:=by
 intro a v
 apply u.injective
 have e:Of g (Of g⁻¹ a)=a:=by
  rw[<-OM,MC]
  exact Se (by simp[Of])
 change u (u.symm _)=u.toLinearMap (OS w (Of g⁻¹ a) (u.symm v))
 rw[u.apply_symm_apply,b,e]
 exact Ca (OS w a) (u.apply_symm_apply v).symm
def GN(w:sO S W):Sg (G×(W ≃ₗ[C] W)) where
 carrier:={x|Ld x.2=1∧GC w x.1 x.2.toLinearMap}
 one_mem':=⟨MO _,Ry w⟩
 mul_mem':=λ{_ _} h k=>⟨by rw[Prod.snd_mul,Mm,h.1,k.1,Om],Rz h.2 k.2⟩
 inv_mem':=λ{_} h=>⟨by rw[Prod.snd_inv,MI,h.1,B9],K7 h.2⟩
def Wh(w:sO S W):GN w→*G where
 toFun x:=x.val.1
 map_one':=rfl
 map_mul' _ _:=rfl
def GX(w:sO S W):GN w→*(W ≃ₗ[C] W) where
 toFun x:=x.val.2
 map_one':=rfl
 map_mul' _ _:=rfl
lemma K8[IC C](b:GB S W)(g:G)
  {u:W ≃ₗ[C] W}(h:GC b.2.1 g u.toLinearMap):
  g∈(Wh b.2.1).range:=by
 have:NO W:=Sb.mpr b.1
 have dpos:0<Fr C W:=MP
 obtain⟨c,d⟩:=IE (Ld u).val⁻¹ dpos
 have e:c≠0:=by
  intro f
  rw[f,Zp dpos.ne'] at d
  exact Iz (Ld u).ne_zero d.symm
 let w:W ≃ₗ[C] W:=DE C W (Um c e)*u
 have i (v:W):w v=c•u v:=rfl
 have r:GC b.2.1 g w.toLinearMap:=by
  intro a v
  change c•u.toLinearMap (OS b.2.1 a v)=
   OS b.2.1 (Of g a) (c•u.toLinearMap v)
  rw[h a v,Ms]
 have j:Ld w=1:=by
  apply Ue
  have k:w.toLinearMap=c•u.toLinearMap:=lE i
  rw[LD,k,AR,d,<-LD,
   ic (Ld u).ne_zero,Uo]
 exact⟨⟨(g,w),j,r⟩,rfl⟩
end
end Wq
namespace Wq
open Subgroup Module
variable{dim:ℕ}{G:Sg (lD dim)}{S:Gu G}{W:sD dim}
lemma K9{U V:sD dim}(d:sO S U)
  (e:sO S V):sO S (U⊔V):=by
 intro g c x f
 obtain⟨u,a,v,b,rfl⟩:=CN.mp f
 exact CN.mpr ⟨_,d g c _ a,_,e g c _ b,(mA g u v).symm⟩
lemma Lj(i:irFamily G.subtype)(b:GB S W):
  ∃p:Vd dim→ₗ[C] W,p≠0∧∀a:S.H,∀v,
   p (a.val v)=OS b.2.1 a (p v):=by
 let Q (U:sD dim):=sO S U∧Di W U
 obtain⟨U,u⟩:=El Q
  (λ U=>dim-Fr C U) ⟨⊥,by simp[Q,sO]⟩
 have s:=K9 b.2.1 u.1.1
 have t:W⊔U=⊤:=by
  apply Tu
  rw[<-Ju i b.1]
  apply Il
  intro g
  by_contra n
  let V:=IU g.val W
  have k:sO S V:=Rx b.2.1 g
  have m:Di (W⊔U) V:=by
   rw[disjoint_iff]
   by_contra o
   have f:sO S ((W⊔U)⊓V):=λ x c y d=>
    ⟨s _ c _ d.1,k _ c _ d.2⟩
   apply n
   refine(sL (show(W⊔U)⊓V≤V from Rt)
    ?_).ge.trans IL
   exact(Submodule.finrank_map_le _ _).trans (b.2.2 _ o f)
  have q:Q (U⊔V):=
   ⟨K9 u.1.1 k,u.1.2.disjoint_sup_right_of_disjoint_sup_left m⟩
  have h:=u.not_lt q
  have r:=(U⊔V).finrank_le
  rw[VD] at r
  have f:U⊔V=U:=(sL le_sup_left (by
   change ¬dim-Fr C (U⊔V:sD dim)<dim-Fr C U at h
   omega)).symm
  exact n ((sup_eq_left.mp f).trans le_sup_right)
 have e:IsCompl W U:=⟨u.1.2,codisjoint_iff.mpr t⟩
 let p:=W.projectionOnto U e
 have:NO W:=Sb.mpr b.1
 refine⟨p,?_,λ a v=>?_⟩
 ·obtain⟨w,j⟩:=EN (0:W)
  exact λ h=>j ((W.projectionOnto_apply_left e w).symm.trans
   (Lf h w.val))
 obtain⟨x,c,y,d,rfl⟩:=CN.mp (t.symm▸(St:
  v∈(⊤:sD dim)):v∈W⊔U)
 have l {z} (h:z∈U):p z=0:=(W.projectionOnto_apply_eq_zero_iff e).mpr h
 rw[mA,mA,mA,l d,l (u.1.1 _ a.property _ d),Az,Az]
 exact(W.projectionOnto_apply_of_mem_left e (b.2.1 _ a.property x c)).trans
  (Ca (OS b.2.1 a) (W.projectionOnto_apply_of_mem_left e c).symm)
lemma Lq[Ft G](w:GB S W):
  Ft (GN w.2.1):=by
 let f:=Wh w.2.1
 have:NO W:=Sb.mpr w.1
 have e (x:f.ker):∃c:C,∀v:W,x.val.val.2 v=c•v:=by
  apply GU (IH w)
  intro a v
  have b:Of x.val.val.1 a=a:=by
   rw[show x.val.val.1=1 from x.property]
   exact Se (by simp[Of])
  exact(x.val.property.2 a v).trans (by rw[b])
 choose c d using e
 have b (x):c x^Fr C W=1:=by
  have H:=Ca UV x.val.property.1
  rw[LD,show x.val.val.2.toLinearMap=c x•lI
   from lE (d x),AR,CX,mO] at H
  exact H
 have:NZ (Fr C W):=⟨MP.ne'⟩
 have:=(nr (Fr C W)).2
 let u (x):RS (Fr C W):=⟨c x,b x⟩
 have:Ft f.ker:=A6 u (by
  intro x y h
  have g:c x=c y:=Ca Sv h
  exact Se (Se (Pe
   ((show x.val.val.1=1 from x.property).trans (show y.val.val.1=1 from y.property).symm)
   (Et λ v=>by rw[d,d,g]))))
 apply Nz
 rw[<-f.ker.card_mul_index,Sk]
 exact Nat.mul_ne_zero NP.ne' NP.ne'
lemma Sj[Ft G][IC C](d:primLinear G)
  (b:GB S W):Fs (Wh b.2.1):=by
 obtain⟨p,c,i⟩:=Lj (to_ir d) b
 rw[<-MT]
 apply Pj d b.1 _ c
 intro g j w
 by_contra n
 let f:mE C W:=p.comp (g.val.toLinearMap.comp W.subtype)
 have r:GC b.2.1 g f:=by
  intro a v
  have k:g.val*a.val=(Of g a).val*g.val:=
   (iR (g.val*a.val) g.val).symm
  exact(Ca (λ s:lD dim=>p (s v.val)) k).trans (i (Of g a) _)
 have l:lK f=⊥:=by
  apply(IH b _ _).resolve_right
  ·intro ht
   exact n (Ca (λ z:mE C W=>z w) (A3.mp ht))
  intro a v m
  rw[LK,r,LK.mp m,Mz]
 have e:=LB.mp l
 let u:=Lb f ⟨e,Cw.mp e⟩
 exact j (K8 b g (u:=u) r)
end Wq
namespace Wq
section
open Subgroup Module
open scoped TensorProduct
section
variable{dim:ℕ}{G:Sg (lD dim)}{N:Gu G}{W:sD dim}
def MU(w:sO N W):Sm C (W→ₗ[C] Vd dim) where
 carrier:={f|∀a:N.H,∀v:W,f (OS w a v)=a.val (f v)}
 zero_mem':=by simp
 add_mem':=by
  intro f k b d a v
  rw[lA,lA,b a,d a,mA]
 smul_mem':=by
  intro c f b a v
  rw[La,La,b a,Ms]
def IJ(w:sO N W):MU w:=⟨W.subtype,λ _ _=>rfl⟩
lemma RG(a:GB N W):NO (MU a.2.1):=by
 obtain⟨w,b,n⟩:=(sI _).mp a.1
 exact⟨⟨IJ a.2.1,0,λ h=>n
  (Ca (λ z:MU a.2.1=>z.val ⟨w,b⟩) h)⟩⟩
def oC{w:sO N W}(x:GN w):
  mE C (MU w) where
 toFun t:=⟨(Wh w x).val.toLinearMap.comp
  (t.val.comp (GX w x).symm.toLinearMap),by
   intro a v
   have r:GC w x.val.1⁻¹ (GX w x).symm.toLinearMap:=
    K7 (u:=GX w x) x.property.2
   rw[Ay,Ay,r,t.property,
    Ay,Ay]
   exact Ca (λ g:lD dim=>g (t.val ((GX w x).symm v)))
    (show(Wh w x).val*(Of x.val.1⁻¹ a).val=a.val*(Wh w x).val by
     change x.val.1.val*(x.val.1.val⁻¹*a.val*(x.val.1.val⁻¹)⁻¹)=a.val*x.val.1.val
     group)⟩
 map_add':=by
  intro s t
  apply Se
  apply lE
  intro v
  exact mA (Wh w x).val _ _
 map_smul':=by
  intro c t
  apply Se
  apply lE
  intro v
  exact Ms (Wh w x).val c _
lemma HV{w:sO N W}(x:GN w)(t:MU w)(v:W):
  (oC x t).val v=(Wh w x).val (t.val ((GX w x).symm v)):=rfl
lemma JC{w:sO N W}(x y:GN w)(t:MU w):
  oC (x*y) t=oC x (oC y t):=by
 apply Se
 apply lE
 intro v
 rw[HV,HV,HV,Mm,Mm]
 rfl
lemma JD{w:sO N W}(t:MU w):
  oC 1 t=t:=by
 apply Se
 apply lE
 intro v
 rw[HV,MO,MO]
 rfl
def JE(w:sO N W):
  GN w→*(MU w ≃ₗ[C] MU w) where
 toFun x:={ oC x with
  invFun:=oC x⁻¹
  left_inv:=λ t=>by
   change oC x⁻¹ (oC x t)=t
   rw[<-JC,Ic,JD]
  right_inv:=λ t=>by
   change oC x (oC x⁻¹ t)=t
   rw[<-JC,MC,JD]}
 map_one':=Et JD
 map_mul':=λ x y=>Et (JC x y)
def Gw(w:sO N W):
  W⊗[C] MU w→ₗ[C] Vd dim:=
 TensorProduct.lift (MU w).subtype.flip
lemma JF{a:sO N W}(w:W)(t:MU a):
  Gw a (w⊗ₜ[C] t)=t.val w:=rfl
lemma JG{a:sO N W}(x:GN a)
  (w:W)(t:MU a):
  Gw a ((GX a x w)⊗ₜ[C] (JE a x t))=
   (Wh a x).val (Gw a (w⊗ₜ[C] t)):=by
 change(oC x t).val (GX a x w)=(Wh a x).val (t.val w)
 rw[HV,LinearEquiv.symm_apply_apply]
lemma eo{w:sO N W}(i:irFamily G.subtype)(n:W≠⊥)
  (s:Fs (Wh w)):Fs (Gw w):=by
 rw[<-Tp,Eg,<-Ju i n]
 apply Il
 intro g
 obtain⟨x,rfl⟩:=s g
 rintro _ ⟨v,a,rfl⟩
 exact⟨_,JG x ⟨v,a⟩ (IJ w)⟩
end
end
section
open Subgroup Module
open scoped TensorProduct
section
variable{dim:ℕ}{G:Sg (lD dim)}{N:Gu G}{W:sD dim}
lemma kC[IC C](b:GB N W)
  (z:W⊗[C] MU b.2.1)(d:Gw b.2.1 z=0)
  (f:mE C W):Gw b.2.1 (f.rTensor _ z)=0:=by
 have:NO W:=Sb.mpr b.1
 have e:f∈Al C (Sr λ a=>(OS b.2.1 a).toLinearMap):=by
  rw[Jp _ (IH b)]
  exact St
 induction e using SI with
 | mem _ h=>
  obtain⟨a,rfl⟩:=h
  have g:(Gw b.2.1).comp ((OS b.2.1 a).toLinearMap.rTensor _)=
    a.val.toLinearMap.comp (Gw b.2.1):=by
   apply TensorProduct.ext'
   intro w t
   exact t.property a w
  change((Gw b.2.1).comp ((OS b.2.1 a).toLinearMap.rTensor _)) z=0
  rw[g,Ay,d,Mz]
 | zero=>rw[LinearMap.rTensor_zero,Ai,Mz]
 | add _ _ _ _ h k=>rw[LinearMap.rTensor_add,lA,mA,h,k,Za]
 | smul c _ _ h=>rw[LinearMap.rTensor_smul,La,Ms,h,SZ]
lemma rc{a:sO N W}(f:W→ₗ[C] C)(w:W)
  (z:W⊗[C] MU a):
  (TensorProduct.lid C _ (f.rTensor _ z)).val w=
   Gw a ((f.smulRight w).rTensor _ z):=by
 induction z using To with
 | zero=>simp
 | tmul x t=>
  rw[Tl,TensorProduct.lid_tmul,Tl,
   Ae,JF,Ms]
  rfl
 | add x y b c=>
  rw[mA,mA,mA,mA,<-b,<-c]
  rfl
lemma JH[IC C](a:GB N W):
  Fi (Gw a.2.1):=by
 classical
 apply(IZ _).mpr
 intro z c
 let b:=C7 C W
 apply(TensorProduct.equivFinsuppOfBasisLeft (N:=MU a.2.1) b).injective
 rw[LZ]
 apply Finsupp.ext
 intro i
 rw[TensorProduct.equivFinsuppOfBasisLeft_apply]
 apply Se
 apply lE
 intro w
 exact(rc (b.coord i) w z).trans (kC a z c _)
end
end
section
open Module Subgroup
open scoped TensorProduct
lemma ll{dim:ℕ}
  {G:Sg (lD dim)}{N:Gu G}{W:sD dim}
  (n:¬∀g:N.H,PR g.val 1)(e:GB N W)
  (s:Fs (Gw e.2.1)):1<Fr C W:=by
 have:NO W:=Sb.mpr e.1
 have p:0<Fr C W:=MP
 by_contra! h
 have r:Fr C W=1:=by omega
 apply n
 intro g
 let R:=OS e.2.1
 obtain⟨v,i⟩:=EN (0:W)
 have l:=(fN v i).mp r
 obtain⟨c,j⟩:=l (R g v)
 have k (w:W):R g w=c•w:=by
  obtain⟨d,rfl⟩:=l w
  rw[Ms,<-j,smul_comm]
 suffices z:PR g.val 1 from z
 ·refine⟨c,λ y=>?_⟩
  change g.val y=c•y
  obtain⟨t,rfl⟩:=s y
  induction t using To with
  | zero=>simp
  | tmul w f=>
   rw[JF,<-f.property g w]
   change f.val (R g w)=_
   rw[k,Ms]
  | add a b m o=>rw[mA,mA,m,o,sa]
lemma tensor_split[IC C]{d:ℕ}[NZ d][NZ (2*d)]
  (f:d=2∨d=4){G:Sg (lD (2*d))}[Ft G](p:primLinear G)
  (N:Gu G)(m:¬∀g:N.H,PR g.val 1)
  (n:¬irFamily N.H.subtype):
  ∃(A:Sg (lD 2)) (B:Sg (lD d)),
   Ft A∧Ft B∧primLinear A∧primLinear B∧
   (SC A).index∣(SC G).index∧(SC B).index∣(SC G).index∧
   (SC G).index≤(SC A).index*(SC B).index:=by
 classical
 obtain⟨W,a⟩:=JB N
 have l:Fr C W<2*d:=by
  by_contra! h
  apply n
  intro L i
  by_cases c:L=⊥
  ·exact Oi c
  right
  have b:=a.2.2 L c (λ g j v k=>i ⟨g,j⟩ v k)
  apply sL DJ
  rw[FT,VD]
  exact h.trans b
 have s:=Sj p a
 have o:=eo (to_ir p) a.1 s
 let e:=Lb _ ⟨JH a,o⟩
 have ht:Ta (Wh a.2.1) (GX a.2.1) (JE a.2.1) e:=
  λ x w t=>JG x w t
 have r:=cr (U:=W) (V:=MU a.2.1) e
 have:Ft (GN a.2.1):=Lq a
 rcases Py f (ll m a o) l r with h|h
 ·exact tensor_images p s ht h.1 h.2
 ·exact tensor_images p s (Tf ht) h.1 h.2
end
end Wq

-- Apply the tensor reduction in ascending dimensions. A counterexample
-- must have irreducible restriction to each nonscalar normal family.
section
open Subgroup Module Wq
def unbroken{d:ℕ}(G:Sg (lD d)):Prop:=
 ∀F:Wq.Gu G,
  (¬∀g:F.H,PR g.val 1)->irFamily F.H.subtype
lemma unbroken_lift{d:ℕ}[NZ d]{G:Sg (lD d)}
  (i:irFamily G.subtype)(u:unbroken G){N:Sg (Proj G)}
  (m:minNormal N):irFamily (lifted N):=by
 let F:Wq.Gu G:={
  H:=(lifted N).range
  norm:=by
   rintro g _ ⟨a,rfl⟩
   have:=m.2.1
   exact⟨⟨g*a.val*g⁻¹,(Ii:(N.comap (qmap G)).Normal).conj_mem a.val a.property g⟩,rfl⟩}
 have b:¬∀g:F.H,PR g.val 1:=by
  intro h
  apply m.1
  apply Ei.mpr
  intro x c
  let a:N.comap (qmap G):=⟨Rl x,by rw[mem_comap,Ql];exact c⟩
  have e:=(peq i a.val 1).mpr (h ⟨lifted N a,a,rfl⟩)
  change qmap G (Rl x)=_ at e
  rw[Ql,MO] at e
  exact mem_bot.mpr e
 intro W w
 apply u F b W
 rintro⟨_,a,rfl⟩
 exact w a
lemma degree_small(G:Sg (lD 2))[Ft G](d:primLinear G)
  (r:smooth235 (SC G).index):(SC G).index≤60:=by
 by_contra! h
 have u:unbroken G:=by
  intro N m L l
  by_cases e:L=⊥
  ·exact .inl e
  obtain⟨W,w⟩:=JB N
  have s:=ll m w (eo (to_ir d) w.1 (Sj d w))
  right
  apply sL DJ
  rw[FT,VD]
  exact Nat.le_trans s (w.2.2 L e (λ g t v y=>l ⟨g,t⟩ v y))
 have:NO (Proj G):=Fn.mp
  (show 1<(SC G).index by omega)
 obtain⟨N,m⟩:=some_min (D:=Proj G)
 have n:=unbroken_lift (to_ir d) u m
 apply h.not_ge
 by_cases j:∀a b:N,a*b=b*a
 ·have:N.Normal:=m.2.1
  let ρ:Proj G→*Dn N:=Mn
  have z:Nc ρ.ker≤4:=by
   apply capacity (to_ir d) n
   intro g x
   have e:ρ g.val=1:=g.property
   exact(MM.mp (Ca (λ f:Dn N=>(f x).val) e)).symm
  let Z:=({1}:Set N)ᶜ
  let p (g:ρ.range):=Equiv.Perm.subtypePerm g.val.toEquiv
   (show ∀x,g.val x∈Z↔x∈Z from λ x=>map_ne_one_iff _ g.val.injective)
  have A:Fi p:=by
   intro g k e
   apply Se
   apply DK
   intro x
   by_cases o:x=1
   ·rw[o,MO,MO]
   exact Ca (λ f:Ep Z=>(f ⟨x,o⟩).val) e
  have l:=Ni p A
  rw[pC,NE,show Z=({1}:Set N)ᶜ from rfl,Set.ncard_compl,ab_card (to_ir d) n j,Ag] at l
  change Nc (Proj G)≤60
  rw[<-ρ.ker.card_mul_index,Sk]
  exact(Nm z l).trans (by decide)
 have:Fact (Np 3):=⟨by decide⟩
 have:Fact (Np 5):=⟨by decide⟩
 have i:=perfect_cent (to_ir d) n (perfect_min m j)
 exact sm_est (a:=2) (b:=1) (c:=1) NP.ne' (show smooth235 (Nc (Proj G)) from r)
  (NS (syl_bound m i 2 1 (by decide)))
  (NS (syl_bound m i 3 0 (by decide)))
  (NS (syl_bound m i 5 0 (by decide)))
lemma large_unbroken{d L M:ℕ}[NZ d][NZ (2*d)]
  (e:d=2∨d=4)(ht:60*M≤L)
  (l:∀(A:Sg (lD d)) [Ft A],primLinear A->
   smooth235 (SC A).index->(SC A).index≤M)
  {G:Sg (lD (2*d))}[Ft G](p:primLinear G)
  (o:smooth235 (SC G).index)(f:L<(SC G).index):unbroken G:=by
 intro F g
 by_contra h
 obtain⟨A,B,k,m,pa,pb,b,a,c⟩:=Wq.tensor_split e p F g h
 have i:=degree_small A pa (smooth_dvd o b)
 have j:=l B pb (smooth_dvd o a)
 exact f.not_ge (c.trans ((Nm i j).trans ht))
lemma degree_four(G:Sg (lD 4))[Ft G](p:primLinear G)
  (o:smooth235 (SC G).index):(SC G).index≤51840:=by
 by_contra! h
 have u:=large_unbroken (d:=2) (M:=60) (.inl rfl) (by decide:60*60≤51840)
  degree_small p o h
 have:NO (Proj G):=Fn.mp
  (show 1<(SC G).index by omega)
 obtain⟨N,m⟩:=some_min (D:=Proj G)
 have n:=unbroken_lift (to_ir p) u m
 apply h.not_ge
 by_cases c:∀a b:N,a*b=b*a
 ·exact ab_four p m n c
 exact simple4 (to_ir p) m (perfect_cent (to_ir p) n (perfect_min m c)) n o
end

-- Differentiate exterior powers. The Lie algebra wLie G n consists of
-- traceless operators preserving, under this derivative, every G-invariant
-- subspace of the nth exterior power. For n = 2, vanishing implies rigidity.
section
open Module exteriorPower Function
variable{U:Type}[AG U][Mo C U](n:ℕ)
 (X Y:End C U)
def wS:MultilinearMap C (λ _:Fin n=>U) (⋀[C]^n U):=
 ∑i:Fin n,(Ah C n).toMultilinearMap.compLinearMap
  (λ j=>if j=i then X else lI)
lemma wa(v:Fin n->U):
  wS n X v=∑i:Fin n,Ah C n (EO v i (X (v i))):=by
 rw[wS,sum_apply]
 apply Fc rfl
 intro i _
 rw[MultilinearMap.compLinearMap_apply]
 apply Ca (Ah C n)
 funext j
 by_cases h:j=i<;>simp[h]
def RJ:U [⋀^Fin n]→ₗ[C] (⋀[C]^n U) where
 toMultilinearMap:=wS n X
 map_eq_zero_of_eq' v i j e a:=by
  change wS n X v=0
  rw[wa,<-fE _ _ (fU i),
   <-fE _ _ (FE.mpr ⟨a.symm,fU j⟩)]
  have h:EO v j (X (v j))=EO v i (X (v i))∘Es i j:=by
   funext k
   by_cases b:k=i
   ·simp[b,a,a.symm,e]
   by_cases c:k=j
   ·simp[c,e]
   simp[En b c,b,c]
  rw[<-AA,h,AS _ _ a,Za]
  apply Fz
  intro k d
  obtain⟨b,c,_⟩:=show k≠j∧k≠i∧k∈Fu by
   simpa only[FE] using d
  apply AE _ _ _ a
  rwa[FN c.symm,FN b.symm]
def Wd:End C (⋀[C]^n U):=
 Ev (RJ n X)
lemma Wa(v:Fin n->U):
  Wd n X (Ah C n v)=∑i:Fin n,Ah C n (EO v i (X (v i))):=by
 rw[Wd,AI]
 exact wa n X v
lemma WE{A B:End C (⋀[C]^n U)}
  (h:∀v,A (Ah C n v)=B (Ah C n v)):A=B:=
 EE (aE h)
lemma RK:Wd n (X+Y)=Wd n X+Wd n Y:=by
 apply WE
 intro v
 simp only[lA,Wa,AlternatingMap.map_update_add,Fd]
lemma Lv(z:C):Wd n (z•X)=z•Wd n X:=by
 apply WE
 intro v
 simp only[La,Wa,C1,A8]
lemma wC:
  Wd n (X*Y-Y*X)=Wd n X*Wd n Y-Wd n Y*Wd n X:=by
 apply WE
 intro v
 simp only[Xt,Ma,Wa,mS]
 rw[Cm (f:=λ i j=>
  Ah C n (EO (EO v i (X (v i))) j (Y (EO v i (X (v i)) j)))),
  <-fD]
 refine Fc rfl λ i _=>?_
 rw[<-fD,AB i]
 ·simp only[update_self,update_idem,AlternatingMap.map_update_sub]
 ·intro j _ a
  rw[FN a,FN a.symm,update_comm a.symm,ss]
 ·simp
lemma RQ{Z:End C U}(h:X*Y=Y*Z):
  Wd n X*Em n Y=Em n Y*Wd n Z:=by
 apply WE
 intro v
 simp only[Ma,At,Wa,mS]
 apply Fc rfl
 intro i _
 apply Ca (Ah C n)
 funext j
 by_cases a:j=i
 ·subst j
  simpa using Lf h (v i)
 simp[a]
lemma we(v:Fin n->U)(u:Fin n->C)
  (h:∀i,X (v i)=u i•v i):
  Wd n X (Ah C n v)=(∑i,u i)•Ah C n v:=by
 simp only[Wa,h,C1,update_eq_self,Finset.sum_smul]
end
section
open Module Submodule
variable{U I J:Type}[AG U][Mo C U][Ft I]
lemma Lw(S:Su C (End C U))(v:I->U)(w:J->I->C)
  (A:J->End C U)(o:∀j,A j∈S)
  (p:∀j i,A j (v i)=w j i•v i)
  (u:I->C)(x:∀i k,(∀j,w j i=w j k)->u i=u k):
  ∃T∈S,∀i,T (v i)=u i•v i:=by
 classical
 let:=Ff I
 let t:=Finset.univ.image (λ i j=>w j i)
 let q (i:I) (j:J):=w j i
 have get (z:J->C) (b:z∈t):
   ∃P∈S,∀i,P (v i)=if q i=z then v i else 0:=by
  obtain⟨i,_,rfl⟩:=CY.mp b
  suffices h:∀s:fI I,∃P∈S,
    (∀k,(∀j,w j i=w j k)->P (v k)=v k)∧
    ∀k∈s,¬(∀j,w j i=w j k)->P (v k)=0 by
   obtain⟨P,c,d,f⟩:=h Fu
   refine⟨P,c,λ k=>?_⟩
   by_cases h:∀j,w j i=w j k
   ·rw[IP (show q k=q i from(funext h).symm),d k h]
   rw[f k (fU k) h]
   rw[IN (show q k≠q i from λ e=>h (Cf e.symm))]
  intro s
  induction s using FO with
  | empty=>exact⟨1,S.one_mem,λ _ _=>rfl,by simp⟩
  | @insert k s _ ih=>
   obtain⟨P,c,d,f⟩:=ih
   by_cases h:∀j,w j i=w j k
   ·exact⟨P,c,d,λ l a n=>
     f l ((AW.mp a).resolve_left (by rintro rfl;contradiction)) n⟩
   push Not at h
   obtain⟨j,y⟩:=h
   let B:=(w j i-w j k)⁻¹•(A j-w j k•(1:End C U))
   have g (l):B (v l)=(w j i-w j k)⁻¹•(w j l-w j k)•v l:=by
    simp[B,p,AJ]
   refine⟨P*B,S.mul_mem c (S.toSubmodule.smul_mem _ (S.sub_mem (o j) (S.toSubmodule.smul_mem _ S.one_mem))),?_,?_⟩
   ·intro l a
    rw[Ma,g,<-a,iS (sZ.mpr y),d l a]
   ·intro l a n
    rw[Ma,g,Ms,Ms]
    rcases AW.mp a with rfl|a
    ·simp
    rw[f l a n,SZ,SZ]
 choose! P D m using get
 have E (z) (b:z∈t):∃i,q i=z:=by
  obtain⟨i,_,F⟩:=CY.mp b
  exact⟨i,F⟩
 by_cases h:nO I
 case neg=>exact⟨0,S.zero_mem,λ i=>(h ⟨i⟩).elim⟩
 choose! r G using E
 refine⟨∑z∈t,u (r z)•P z,S.sum_mem (λ z b=>S.toSubmodule.smul_mem _ (D z b)),λ i=>?_⟩
 rw[Ad,AB (q i)]
 ·rw[La,m _ (FM q (fU i)),IP rfl,
   x _ i (Cf (G _ (FM q (fU i))))]
 ·intro z b n
  rw[La,m z b,IN (Ns n),SZ]
 ·exact λ h=>(h (FM q (fU i))).elim
end
section
scoped instance Vt:Lr (MD 8):=Bx
open Module Submodule exteriorPower
def pr{U:Type}[AG U][Mo C U](W:Sm C U):
  Su C (End C U) where
 carrier:={X|∀v∈W,X v∈W}
 algebraMap_mem' z:=λ _ a=>W.smul_mem z a
 mul_mem' h k:=λ v a=>h _ (k v a)
 add_mem' h k:=λ v a=>W.add_mem (h v a) (k v a)
 one_mem':=λ _ a=>a
 zero_mem':=λ _ _=>W.zero_mem
abbrev E8:=Vd 8
abbrev M8:=MD 8
abbrev tR:=lT C E8
variable(G:Sg Fh)(n:ℕ)
def RU:Sm C M8 where
 carrier:={X|tR X=0∧∀W:Sm C (⋀[C]^n E8),
  (∀g:G,Em n (GM G g)∈pr W)->Wd n X∈pr W}
 add_mem' x y:=⟨by rw[mA,x.1,y.1,Za],λ W h=>by
  rw[RK];exact(pr W).add_mem (x.2 W h) (y.2 W h)⟩
 zero_mem':=⟨Mz _,λ W h=>by
  have z:=Lv n (0:M8) 0
  rw[Zs,Zs] at z
  rw[z];exact(pr W).zero_mem⟩
 smul_mem' c _ x:=⟨by rw[Ms,x.1,SZ],λ W h=>by
  rw[Lv];exact(pr W).toSubmodule.smul_mem c (x.2 W h)⟩
lemma RV{U:Type}[AG U][Mo C U]
  (S:Su C (End C U)){x y:End C U}(a:x∈S)(b:y∈S):
  x*y-y*x∈S:=S.sub_mem (S.mul_mem a b) (S.mul_mem b a)
def wLie:LS C M8 where
 toSubmodule:=RU G n
 lie_mem' {x y} a b:=⟨by
  rw[Rd,MS,Lc,ss],λ W h=>by
  rw[Rd,wC]
  exact RV (pr W) (a.2 W h) (b.2 W h)⟩
lemma wLie_norm(g:G)(x:M8)(a:x∈wLie G n):
  GM G g*x*GM G g⁻¹∈wLie G n:=by
 refine⟨?_,λ W h=>?_⟩
 ·rw[Lc,<-MA,<-Mm,Ic,MO,Om]
  exact a.1
 have i:(GM G g*x*GM G g⁻¹)*GM G g=GM G g*x:=by
  rw[MA,<-Mm,Ic,MO,mO]
 have e:=RQ n _ _ i
 have u:Em n (GM G g)*Em n (GM G g⁻¹)=1:=by
  change Em n (GM G g)∘ₗ Em n (GM G g⁻¹)=_
  rw[<-EC,<-End.mul_eq_comp,<-Mm,MC,MO]
  exact ei
 rw[<-mO (Wd _ _),<-u,<-MA,e]
 exact(pr W).mul_mem ((pr W).mul_mem (h _) (a.2 W h)) (h _)
lemma Lx{I J:Type}(ι:J->G)(b:Mb I C E8)(w:J->I->C)
  (f:∀j i,GM G (ι j) (b i)=w j i•b i)
  (X:M8)(u:I->C)(g:∀i,X (b i)=u i•b i)(ht:tR X=0)
  (k:∀a c:Fin n ↪ I,(∀j,∏i,w j (a i)=∏i,w j (c i))->
   ∑i,u (a i)=∑i,u (c i)):
  X∈wLie G n:=by
 classical
 have:Ft I:=MB b
 refine⟨ht,λ W h=>?_⟩
 let v (a:Fin n ↪ I):=Ah C n (b∘a)
 have l (j:J) (a:Fin n ↪ I):
   Em n (GM G (ι j)) (v a)=(∏i,w j (a i))•v a:=by
  unfold v
  rw[At,show GM G (ι j)∘(b∘a)=λ i=>w j (a i)•b (a i) from
   funext λ i=>f j (a i)]
  exact aU _ (λ i=>w j (a i)) (b∘a)
 obtain⟨T,p,m⟩:=Lw (pr W) v (λ j a=>∏i,w j (a i))
  (λ j=>Em n (GM G (ι j))) (λ j=>h _) l (λ a=>∑i,u (a i)) k
 suffices T=Wd n X by rwa[<-this]
 rw[ST _ _ (ιMulti_span_of_span C n E8 b.span_eq)]
 rintro⟨_,x,d,rfl⟩
 change T (Ah C n x)=Wd n X (Ah C n x)
 choose a o using λ i=>d (sS i)
 rw[show x=b∘a from(funext o).symm]
 by_cases e:Fi a
 ·let z:Fin n ↪ I:=⟨a,e⟩
  exact(m z).trans (we n X (b∘a) (u∘a) (λ i=>g _)).symm
 ·rw[AlternatingMap.map_eq_zero_of_not_injective _ _ (λ h=>e (Function.Injective.of_comp h)),
   Mz,Mz]
end
section
open Module Submodule
variable{G:Sg Fh}
lemma tight_of_bot(h:wLie G 2=⊥):tightDiag G:=by
 intro J I ι b w f u g
 let X:=b.constr C (λ i=>u i•b i)
 let c:=tR X/8
 let Y:=X-c•(1:M8)
 have e (i):Y (b i)=(u i-c)•b i:=by
  unfold Y X
  rw[Xt,Dh,La,Aa,AJ]
 have ht:tR Y=0:=by
  unfold Y c
  rw[MS,Ms,Lo,VD]
  norm_num
 have y:Y∈wLie G 2:=by
  apply Lx G 2 ι b w f Y (λ i=>u i-c) e ht
  intro a d h
  simp only[Fin.prod_univ_two] at h
  rw[Bi,Bi]
  linear_combination g (a 0) (a 1) (d 0) (d 1) (a.injective.ne (by decide))
   (d.injective.ne (by decide)) h
 rw[h,lB] at y
 have z (i):u i=c:=Sz.mp
  ((sz.mp ((e i).symm.trans (by rw[y];rfl))).resolve_right (b.ne_zero i))
 exact λ i j=>(z i).trans (z j).symm
end
section
open Module Submodule
def JJ(S:Set M8)(W:sD 8):=∀x∈S,∀v∈W,x v∈W
def free8(S:Set M8):=
 ∀W:sD 8,JJ S W->W=⊥∨W=⊤
variable{G:Sg Fh}
def norm8(G:Sg Fh)(S:Set M8):=
 ∀g:G,∀x∈S,GM G g*x*GM G g⁻¹∈S
lemma Ly{W:sD 8}(g:Fh)(h:∀v∈W,g v∈W):
  ∀v∈W,g⁻¹ v∈W:=by
 have e:W.map g.toLinearMap=W:=by
  apply sL _ (Dl _ _).ge
  rintro _ ⟨v,a,rfl⟩
  exact h _ a
 intro v a
 obtain⟨w,b,rfl⟩:=(show v∈W.map g.toLinearMap by rwa[e])
 exact(g.symm_apply_apply w).symm▸b
lemma ni(b:unbroken G){S:Set M8}(n:norm8 G S)
  {X:M8}(x:X∈S)(j:X≠0)(ht:tR X=0):free8 S:=by
 let H:Sg Fh:={
  carrier:={g|∀W:sD 8,JJ S W->∀v∈W,g v∈W}
  one_mem':=λ _ _ _ a=>a
  mul_mem' k l:=λ W h v a=>k W h _ (l W h v a)
  inv_mem' {g} d:=λ W h=>Ly g (d W h)}
 have m:∀g:G,∀t∈H,g.val*t*g.val⁻¹∈H:=by
  intro g t ht W w v a
  let U:=W.comap g.val.toLinearMap
  have o:JJ S U:=by
   intro Y p u b
   have e:=w _ (n g Y p) (g.val u) b
   change g.val (Y (g.val.symm (g.val u)))∈W at e
   rwa[g.val.symm_apply_apply] at e
  have f:g.val.symm v∈U:=by
   change g.val (g.val.symm v)∈W
   rwa[g.val.apply_symm_apply]
  exact ht U o _ f
 let F:Wq.Gu G:=⟨H,m⟩
 have e:¬∀g:F.H,PR g.val 1:=by
  intro h
  obtain⟨z,r⟩:=(End.finite_spectrum X).exists_notMem
  let y:=(D6.mp r).unit
  let g:=BL y
  have d:g∈F.H:=by
   intro W w v a
   exact W.sub_mem (W.smul_mem z a) (w _ x v a)
  obtain⟨c,s⟩:=h ⟨g,d⟩
  have A:z•(1:M8)-X=c•(1:M8):=lE s
  have i:X=(z-c)•(1:M8):=by
   exact(show X=z•(1:M8)-c•(1:M8) by rw[<-A,sc]).trans
    (AJ z c (1:M8)).symm
  apply j
  rw[i,Ms,Lo,VD] at ht
  have B:z-c=0:=by simpa using ht
  rw[i,B,Zs]
 exact λ W w=>b F e W (λ g=>g.property W w)
lemma JK{L:LS C M8}(h:free8 L):
  Li C L E8:=by
 apply Dp
 intro W n
 rcases h W.toSubmodule (λ x a v b=>W.lie_mem (x:=⟨x,a⟩) b) with e|e
 ·exact(n (AK e)).elim
 exact AK e
lemma nK(u:unbroken G)(L:LS C M8)(l:L≠⊥)
  (ht:∀x∈L,tR x=0)(n:norm8 G L):
  free8 L∧LieAlgebra.IsKilling C L:=by
 obtain⟨x,a,b⟩:=Bk (BB.mpr l)
 have f:=ni u n (X:=x) a b (ht x a)
 have:=JK (L:=L) f
 have:=LieAlgebra.hasTrivialRadical_of_isIrreducible_of_isFaithful C L E8
  (λ x=>ht x.val x.property)
 exact⟨f,Ii⟩
end

-- For a large group, a nonzero normalized Lie subalgebra of traceless
-- operators acts irreducibly. Analyze its simple ideals as permuted
-- factors and use the lower-dimensional bounds to force simplicity.
section
open Module Submodule Subgroup
structure Parts(G:Sg Fh)(I:Type) where
 π:G→*Ep I
 S:I->Sg Fh
 act:∀g:G,∀i,∀x∈S i,g.val*x*g.val⁻¹∈S (π g i)
 trans:∀i j,∃g:G,π g i=j
 nz:∀i,¬∀x:S i,PR x.val 1
 comm:∀i j,i≠j->∀x∈S i,∀y∈S j,x*y=y*x
 ir:∀W:sD 8,(∀i,∀x∈S i,∀v∈W,x v∈W)->W=⊥∨W=⊤
variable{G:Sg Fh}{I:Type}(P:Parts G I)
lemma Parts.VA(i:I)(W:sD 8)(w:W≠⊥):
  ∃x∈P.S i,¬∃c:C,∀v∈W,x v=c•v:=by
 by_contra h
 have h:∀x∈P.S i,∃c:C,∀v∈W,x v=c•v:=λ x b=>
  Dv λ d=>h ⟨x,b,d⟩
 choose! c e using h
 let U:sD 8:=⨅x:P.S i,Me x.val.toLinearMap (c x.val)
 have u (v):v∈U↔∀x:P.S i,x.val v=c x.val•v:=by
  simp only[U,Cq,Mi,LC]
 have f:W≤U:=λ v a=>(u v).mpr (λ x=>e _ x.property v a)
 have ht:U=⊤:=by
  refine(P.ir U ?_).resolve_left (λ g=>w (Ei.mpr (f.trans g.le)))
  intro j x b v a
  by_cases h:j=i
  ·subst j
   rw[(u v).mp a ⟨x,b⟩]
   exact U.smul_mem _ a
  apply(u _).mpr
  intro y
  rw[show y.val (x v)=x (y.val v) from Ca (λ t:Fh=>t v)
   (P.comm _ _ (Ns h) _ y.property _ b),(u _).mp a y,Ms]
 exact P.nz i (λ x=>⟨c x.val,λ v=>(u v).mp (by rw[ht];trivial) x⟩)
include P in
lemma Parts.rank[Ft I]:Nc I≤3:=by
 classical
 let:=Ff I
 have aux (s:fI I):
   ∃W:sD 8,W≠⊥∧2^s.card*Fr C W≤8∧
    ∀i∉s,∀x∈P.S i,∀v∈W,x v∈W:=by
  induction s using FO with
  | empty=>
   refine⟨⊤,Tb,?_,λ _ _ _ _ _ _=>St⟩
   simp[FT]
  | @insert i s f ih=>
   obtain⟨W,w,d,b⟩:=ih
   obtain⟨a,g,c⟩:=P.VA i W w
   obtain⟨L,l,k,p⟩:=SH a W w (b i f a g) c
   refine⟨L,l,?_,?_⟩
   ·rw[fM f,pS,MA]
    exact(Nl _ k).trans d
   intro j e t ht
   rw[AW,not_or] at e
   exact p t (P.comm _ _ e.1 t ht a g) (b j e.2 t ht)
 obtain⟨W,w,d,-⟩:=aux Fu
 have:NO W:=Sb.mpr w
 have h:=(Nl _ (show 1≤Fr C W from MP)).trans d
 rw[mO,FU,<-NC] at h
 exact(Dz (by decide:1<2)).mp (show 2^Nc I≤2^3 from h)
end
namespace Wq
open Module Submodule Subgroup
open scoped TensorProduct
variable{G K:Sg Fh}{I:Type}{P:Parts G I}{i:I}
 {S:Gu K}{W:sD 8}(hw:GB S W)
def LJ(h:sO S W)(g:Fh)
  (c:∀a:S.H,g*a.val=a.val*g)(t:MU h):MU h:=
 ⟨g.toLinearMap.comp t.val,λ a v=>by
  rw[Ay,t.property,Ay]
  exact Ca (λ k:Fh=>k (t.val v)) (c a)⟩
include hw
lemma part_eval(b:S.H=P.S i):Fs (Gw hw.2.1):=by
 let e:=Gw hw.2.1
 have n:lR e≠⊥:=by
  obtain⟨v,d,f⟩:=(sI _).mp hw.1
  exact(sI _).mpr ⟨v,⟨⟨v,d⟩⊗ₜ[C] IJ hw.2.1,rfl⟩,f⟩
 apply Tp.mp
 apply(P.ir _ _).resolve_left n
 rintro j g c _ ⟨z,rfl⟩
 induction z using To with
 | zero=>rw[Mz,Mz];exact Submodule.zero_mem _
 | add x y k l=>rw[mA,mA];exact Submodule.add_mem _ k l
 | tmul w t=>
  by_cases h:j=i
  ·subst j
   let a:S.H:=⟨g,b.symm▸c⟩
   exact⟨(OS hw.2.1 a w)⊗ₜ[C] t,t.property a w⟩
  exact⟨w⊗ₜ[C] LJ hw.2.1 g (λ a=>P.comm j i h _ c _ (b▸a.property)) t,rfl⟩
lemma RX[NO I](d:S.H=P.S i):Fr C W=2:=by
 have l:=part_eval hw d
 have A:=ll (by rw[d];exact P.nz i) hw l
 let e:=Lb _ ⟨JH hw,l⟩
 have B:=cr (U:=W) (V:=MU hw.2.1) e
 obtain⟨j,m⟩:=EN i
 obtain⟨g,n⟩:=P.trans i j
 obtain⟨v,o,p⟩:=(sI _).mp hw.1
 let u:W:=⟨v,o⟩
 let f:MU hw.2.1→ₗ[C] E8:={
  toFun:=λ t=>g.val.symm (t.val u)
  map_add':=λ x y=>g.val.symm.map_add _ _
  map_smul':=λ c x=>g.val.symm.map_smul _ _}
 have r:lR f≠⊥:=by
  apply(sI _).mpr
  exact⟨_,⟨IJ hw.2.1,rfl⟩,(map_ne_zero_iff _ g.val.symm.injective).mpr p⟩
 have s:sO S (lR f):=by
  rintro a w _ ⟨t,rfl⟩
  let b:=g.val*a*g.val⁻¹
  have z:b∈P.S j:=n▸P.act g i a (d▸w)
  refine⟨LJ hw.2.1 b (λ x=>P.comm j i m b z _ (d▸x.property)) t,?_⟩
  exact Ca (λ k:Fh=>k (t.val u)) (show g.val⁻¹*b=a*g.val⁻¹ by unfold b;group)
 have:=(hw.2.2 _ r s).trans (LinearMap.finrank_range_le f)
 nlinarith
lemma pW(b:irFamily K.subtype)(j:S.H=P.S i):
  Fs (Wh hw.2.1):=by
 obtain⟨p,c,k⟩:=Lj b hw
 intro g
 have d:∃(t:MU hw.2.1) (w:W),p (g.val (t.val w))≠0:=by
  by_contra! h
  apply c
  apply lE
  intro v
  obtain⟨u,rfl⟩:=g.val.surjective v
  obtain⟨z,rfl⟩:=part_eval hw j u
  induction z using To with
  | zero=>simp
  | add x y l m=>rw[mA,mA,mA,l,m,mA]
  | tmul w t=>exact h t w
 obtain⟨t,w,n⟩:=d
 let f:mE C W:=p.comp (g.val.toLinearMap.comp t.val)
 have r:GC hw.2.1 g f:=by
  intro a v
  have d:g.val*a.val=(Of g a).val*g.val:=
   (iR (g.val*a.val) g.val).symm
  simp only[f,Ay,LC]
  rw[t.property a v]
  exact(Ca (λ s:Fh=>p (s (t.val v))) d).trans (k (Of g a) _)
 have o:lK f=⊥:=by
  apply(IH hw _ _).resolve_right
  ·intro ht
   exact n (Ca (λ z:mE C W=>z w) (A3.mp ht))
  intro a v A
  rw[LK,r,LK.mp A,Mz]
 have e:=LB.mp o
 exact K8 hw g (u:=Lb f
  ⟨e,Cw.mp e⟩) r
end Wq
section
open Subgroup Module
open scoped TensorProduct commutatorElement
def IQ(K:Sg Fh):=
 ∀W:sD 8,(∀x∈K,∀y∈K,∀v∈W,(x*y*x⁻¹*y⁻¹) v∈W)->W=⊥∨W=⊤
lemma LP{K:Sg Fh}(k:IQ K):irFamily K.subtype:=by
 intro W h
 exact k W λ x a y b=>h ⟨_,K.mul_mem (K.mul_mem (K.mul_mem a b) (K.inv_mem a)) (K.inv_mem b)⟩
variable{J W U:Type}[Gr J][AG W][Mo C W]
 [AG U][Mo C U]
lemma RY(f₀:J→*(W ≃ₗ[C] W))(L:Fin 2->Sm C W)
  (g:Fi L)
  (h:∀a:J,∀i,∃j,(L i).map (f₀ a).toLinearMap=L j):
  ∃π:J→*Ep (Fin 2),
   ∀a i,(L i).map (f₀ a).toLinearMap=L (π a i):=by
 classical
 choose f d using h
 have e (i:Fin 2):f 1 i=i:=by
  apply g
  rw[<-d,MO]
  exact EU _
 have m (a b:J) (i:Fin 2):f (a*b) i=f a (f b i):=by
  apply g
  rw[<-d,<-d a,<-d b,Mm]
  exact D9 _ _ _
 have c (a:J):Fi (f a):=by
  intro i j k
  calc
   _=f (a⁻¹*a) i:=by rw[Ic,e]
   _=f (a⁻¹*a) j:=by rw[m,m,k]
   _=_:=by rw[Ic,e]
 let π:J→*Ep (Fin 2):={
  toFun:=λ a=>Eb _ ⟨c a,Bg (c a)⟩
  map_one':=Ee e
  map_mul':=λ a b=>Ee (m a b)}
 exact⟨π,d⟩
lemma tP[NO U][FD C W]{K:Sg Fh}
  {p:J→*K}{a:J→*(W ≃ₗ[C] W)}{b:J→*(U ≃ₗ[C] U)}
  {e:W⊗[C] U ≃ₗ[C] E8}
  (D:IQ K)(E:Fr C W=2)(A:Fs p)
  (h:Ta p a b e):primLinear a.range:=by
 have s (L:Sm C W) (m:∀x y:J,(L.map (a ⁅x,y⁆).toLinearMap)≤L):
   L=⊥∨L=⊤:=by
  apply(D (Re e L) _).imp (Rb e) (rT e)
  intro x F y G v k
  obtain⟨u,H⟩:=A ⟨x,F⟩
  obtain⟨w,I⟩:=A ⟨y,G⟩
  let z:=⁅u,w⁆
  have B:=KC (g:=a z) (K:=L) (λ v k=>m u w ⟨v,k,rfl⟩)
  have c:=Jw (h z) L
  rw[B,show(p z).val=x*y*x⁻¹*y⁻¹ by rw[show z=⁅u,w⁆ from rfl,DV,H,I];rfl] at c
  exact c.le ⟨v,k,rfl⟩
 constructor
 ·exact λ L m=>s L λ x y=>m (a.rangeRestrict _)
 rintro r R ⟨L,n,M,N⟩
 have d:=M.submodule_iSupIndep
 have B:r=2:=by
  choose v k o using λ i=>(sI _).mp (n i)
  have c:=(d.linearIndependent L k o).fintype_card_le_finrank
  rw[FF,E] at c
  omega
 subst r
 have l:Fi L:=by
  intro i j h
  exact Dv λ O=>n i ((d.pairwiseDisjoint O).eq_bot_of_le h.le)
 obtain⟨π,t⟩:=RY a L l (λ x=>N (a.rangeRestrict x))
 have f (σ:Ep (Fin 2)):σ⁻¹=σ:=by
  have c:σ^Nc (Ep (Fin 2))=1:=Po
  rw[pC,nF,show Nat.factorial 2=2 from rfl,Pt] at c
  exact Br c
 have ht:L 0=⊤:=by
  apply(s (L 0) _).resolve_left (n 0)
  intro x y
  have P:π ⁅x,y⁆=1:=by
   rw[DV,Cc]
   have ht:=f (π y*π x)
   rw[Mr,f,f] at ht
   exact ht
  rw[t,P];exact lr
 exact n 1 ((d.pairwiseDisjoint (by decide:(1:Fin 2)≠0)).eq_bot_of_le
  (DJ.trans ht.ge))
end
namespace Wq
open Module Subgroup
open scoped TensorProduct
variable{G K:Sg Fh}{I:Type}{P:Parts G I}{i:I}
 {S:Gu K}{W:sD 8}
lemma RZ(c:GB S W)(d:S.H=P.S i){a b:S.H}
  (h:OS c.2.1 a=OS c.2.1 b):a=b:=by
 apply Se
 apply Et
 intro v
 obtain⟨t,rfl⟩:=part_eval c d v
 induction t using To with
 | zero=>simp
 | add x y e g=>rw[mA,mA,mA,e,g]
 | tmul w f=>rw[JF,<-f.property,<-f.property b,h]
lemma part_index[NO I][Ft K](l:IQ K)(s:smooth235 (Nc K))(j:S.H=P.S i):
  ((Sc (P.S i:Set Fh)).comap K.subtype).index≤60:=by
 obtain⟨W,b⟩:=JB S
 have r:=part_eval b j
 have y:=RX b j
 let a:=GX b.2.1
 let p:=Wh b.2.1
 let e:=Lb _ ⟨JH b,r⟩
 have:NO W:=Sb.mpr b.1
 have:=RG b
 have:Ft (GN b.2.1):=Lq b
 have m:Fs p:=pW b (LP l) j
 have z:Ta p a (JE b.2.1) e:=λ x w t=>JG x w t
 let u:=A9 W (Vd 2) (y.trans (VD 2).symm)
 let d:=Hk a u
 have ht:=leftCoord u z
 have o:=tP l (VD 2) m ht
 have:Ft d.range:=fS _ d.rangeRestrict_surjective
 have A:=degree_small d.range o (smooth_dvd s ((show(SC d.range).index∣
   (SC K).index by
  rw[<-Ao _ m,<-Ao _ d.rangeRestrict_surjective]
  exact Ax (tC (LP l) ht)).trans (SC K).index_dvd_card))
 have f:(SC d.range).comap d.rangeRestrict≤
   ((Sc (P.S i:Set Fh)).comap K.subtype).comap p:=by
  intro x B
  obtain⟨c,f⟩:=scalar_in_prim (prim_ir o) (g:=d.rangeRestrict x) B
  have f (v:W):a x v=c•v:=by
   apply u.injective
   have k:=f (u v)
   change u (a x (u.symm (u v)))=_ at k
   rwa[u.symm_apply_apply,<-Ms] at k
  have k (t:S.H):Of (p x) t=t:=by
   apply RZ b j
   apply Et
   intro u
   obtain⟨w,rfl⟩:=(a x).surjective u
   have D:a x (OS b.2.1 t w)=OS b.2.1 (Of (p x) t) (a x w):=
    x.property.2 t w
   rw[<-D,f,f,Ms]
  apply An.mpr
  intro t ht
  have n:(p x).val*t*(p x).val⁻¹=t:=Ca Sv
   (k ⟨t,j.symm▸ht⟩)
  exact(MM.mp n).symm
 rw[<-Ao _ m]
 exact(Nd (Zo sF) (Ax f)).trans ((Ao _ d.rangeRestrict_surjective).le.trans A)
end Wq
section
open Subgroup Module
open scoped commutatorElement
variable{G:Sg Fh}[Ft G]{N:Sg (Proj G)}
lemma R1(i:irFamily G.subtype)(m:minNormal N)
  (n:Sc (N:Set (Proj G))=⊥)(o:irFamily (lifted N))(p:⁅N,N⁆=N)
  (A:Sg G)[A.Normal](e:A.index<(SC G).index):
  IQ (A.map G.subtype):=by
 have r:A.map (qmap G)≠⊥:=by
  intro ht
  rw[DF] at ht
  rw[show(qmap G).ker=SC G from Qm _] at ht
  exact e.not_ge (Nd (Zo sF) (Ax ht))
 have k:=KL m n ((Ii:A.Normal).map (qmap G)
  (Qs _)) r
 have s:N≤(⁅A,A⁆).map (qmap G):=by
  rw[Subgroup.map_commutator]
  exact p.ge.trans (commutator_mono k k)
 intro W w
 let R:Sg G:={
  carrier:={g|∀v∈W,g.val v∈W}
  one_mem':=λ _ d=>d
  mul_mem' t y:=λ v d=>t _ (y v d)
  inv_mem' {g} j:=Ly g.val j}
 have u:⁅A,A⁆≤R:=by
  rw[commutator_le]
  intro a e b z
  exact w _ ⟨a,e,rfl⟩ _ ⟨b,z,rfl⟩
 have B:(qmap G).ker≤R:=by
  intro g j
  obtain⟨c,D⟩:=(HR i g).mp ((Qi _).mp j)
  intro v d
  rw[D];exact W.smul_mem c d
 have l:=comap_mono (f:=qmap G) s
 rw[comap_map_eq] at l
 exact o W (λ x=>(l.trans (sup_le u B)) x.property)
variable{I:Type}[Ft I][NO I](P:Parts G I)
include P in
lemma R2(d:smooth235 (Nc G))(c:irFamily G.subtype)(m:minNormal N)
  (n:Sc (N:Set (Proj G))=⊥)(o:irFamily (lifted N))(r:⁅N,N⁆=N):
  (SC G).index≤3317760:=by
 classical
 let:=Ff I
 have ht:=P.rank
 let A:=P.π.ker
 have u:A.index≤6:=by
  rw[show A=P.π.ker from rfl,Sk]
  exact(Nd NP (P.π.range.card_subgroup_dvd_card)).trans
   ((pC I).le.trans ((Nat.factorial_le ht).trans (by decide)))
 by_contra! h
 let K:=A.map G.subtype
 have w:=R1 c m n o r A (by omega)
 have e:K≤G:=map_le_iff_le_comap.mpr λ x _=>x.property
 have:Ft K:=A6 (Cx e) (Da _)
 let C' (i:I):=(Sc (P.S i:Set Fh)).comap K.subtype
 have y (i:I):(C' i).index≤60:=by
  let S:Wq.Gu K:={
   H:=P.S i
   norm:=by
    rintro⟨_,g,b,rfl⟩ t ht
    change g.val*t*g.val⁻¹∈P.S i
    simpa only[show P.π g=1 from b,Equiv.Perm.one_apply] using P.act g i t ht}
  exact Wq.part_index (S:=S) (P:=P) (i:=i) w (smooth_dvd d (card_dvd_of_le e)) rfl
 let p:=Cx e
 have z:p.range=A:=by
  ext g
  constructor
  ·rintro⟨⟨_,x,j,rfl⟩,rfl⟩
   exact j
  exact λ h=>⟨⟨g.val,⟨g,h,rfl⟩⟩,rfl⟩
 have B:(⨅i,C' i)≤((qmap G).comp p).ker:=by
  intro g b
  let f:(Σ i,P.S i)->Fh:=λ a=>a.2.val
  have D:irFamily f:=λ W E=>P.ir W (λ i x j=>E ⟨i,x,j⟩)
  have F:=GU D g.val.toLinearMap (λ a v=>
   Ca (λ t:Fh=>t v)
    (An.mp (show g.val∈Sc (P.S a.1:Set Fh) from
     mem_iInf.mp b a.1) _ a.2.property).symm)
  exact(Qi _).mpr ((HR c (p g)).mpr F)
 have k:=(Nd (Zo sF)
  (Ax B)).trans (index_iInf_le C')
 rw[Sk,Cp,z] at k
 have l:=k.trans (Finset.prod_le_prod' (s:=Fu) (λ i _=>y i))
 rw[CI,FU,<-NC] at l
 have b:=il (qmap G) A
 rw[MT.mpr (show Fs (qmap G)
  from Qs _),card_top,Cp,range_subtype] at b
 exact h.not_ge (b.trans ((Nm (l.trans
  (Nr (by decide:0<60) ht)) u).trans (by decide)))
end
section
open Subgroup Module LieAlgebra
variable{G:Sg Fh}{L:LS C M8}(hn:norm8 G L)
def FK(hn:norm8 G L)(g:G):L→ₗ⁅C⁆ L where
 toFun x:=⟨g.val.conj x.val,hn g x.val x.property⟩
 map_add' x y:=Se (mA g.val.conj x.val y.val)
 map_smul' c x:=Se (Ms g.val.conj c x.val)
 map_lie' {x y}:=Se (g.val.lieConj.map_lie x.val y.val)
lemma GD(g k:G)(x:L):
  FK hn (g*k) x=FK hn g (FK hn k x):=by
 apply Se
 apply lE
 intro v
 rfl
lemma aO(x:L):FK hn 1 x=x:=Se rfl
def LQ(hn:norm8 G L)(g:G):Bs C L ≃o Bs C L where
 toFun J:=J.comap (FK hn g⁻¹)
 invFun J:=J.comap (FK hn g)
 left_inv J:=by
  apply BJ
  intro x
  change FK hn g⁻¹ (FK hn g x)∈J↔_
  rw[<-GD,Ic,aO]
 right_inv J:=by
  apply BJ
  intro x
  change FK hn g (FK hn g⁻¹ x)∈J↔_
  rw[<-GD,MC,aO]
 map_rel_iff':=by
  intro J K
  constructor
  ·intro h x a
   have e:FK hn g⁻¹ (FK hn g x)=x:=by
    rw[<-GD,Ic,aO]
   exact e▸(show FK hn g⁻¹ (FK hn g x)∈K from
    h (x:=FK hn g x) (show FK hn g⁻¹ (FK hn g x)∈J by rwa[e]))
  exact λ h _ a=>h a
abbrev aT(L:LS C M8):={J:Bs C L//IsAtom J}
def Hw(hn:norm8 G L):G→*Ep (aT L) where
 toFun g:=(LQ hn g).toEquiv.subtypeEquiv (λ J=>((LQ hn g).isAtom_iff J).symm)
 map_one':=by
  apply Ee
  intro J
  apply Se
  apply BJ
  intro x
  change FK hn (1:G)⁻¹ x∈J.val↔x∈J.val
  rw[B9,aO]
 map_mul' g k:=by
  apply Ee
  intro J
  apply Se
  apply BJ
  intro x
  change FK hn (g*k)⁻¹ x∈J.val↔FK hn k⁻¹ (FK hn g⁻¹ x)∈J.val
  rw[Mr,GD]
lemma aA(g:G)(i:aT L){x:L}(a:x∈i.val):
  FK hn g x∈(Hw hn g i).val:=by
 change FK hn g⁻¹ (FK hn g x)∈i.val
 rwa[<-GD,Ic,aO]
lemma LU{i j:aT L}(h:i≠j){x y:L}(b:x∈i.val)(c:y∈j.val):
  x.val*y.val=y.val*x.val:=by
 have a:⁅x,y⁆∈i.val⊓j.val:=
  ⟨by rw[<-Sw];exact i.val.neg_mem (i.val.lie_mem b),j.val.lie_mem c⟩
 have d:i.val⊓j.val=⊥:=by
  by_contra hn
  have e:=(Ig.mp i.property).2 _ hn IL
  have f:=(Ig.mp j.property).2 _ hn Rt
  exact h (Se (la (e.trans Rt) (f.trans IL)))
 rw[d,LieSubmodule.mem_bot] at a
 exact Sz.mp (Ca Sv a)
end
section
open Module Submodule
variable{G:Sg Fh}{L:LS C M8}
lemma LV{x:M8}(ht:tR x=0)
  {z:C}(e:∀v,x v=z•v):x=0:=by
 have h:x=z•(1:M8):=lE e
 rw[h,Ms,Lo,VD] at ht
 have a:z=0:=by simpa using ht
 rw[h,a,Zs]
lemma R3{S:Set M8}(f:free8 S){x:M8}(ht:tR x=0)
  (d:∀y∈S,x*y=y*x):x=0:=by
 obtain⟨c,a⟩:=ME x
 have e:Me x c=⊤:=by
  apply(f _ _).resolve_left a
  intro y g v b
  rw[Mi] at b ⊢
  rw[<-Ma,d y g,Ma,b,Ms]
 exact LV ht (z:=c) (λ v=>Mi.mp (by rw[e];trivial))
lemma ap(i:aT L):∃x∈i.val,x.val≠0:=by
 obtain⟨x,a,b⟩:=Bk (BB.mpr i.property.1)
 exact⟨x,a,λ h=>b (show x=0 from Se h)⟩
variable(hu:unbroken G)(ht:∀x∈L,tR x=0)(hn:norm8 G L)
def LW(hn:norm8 G L)(i:aT L):Set M8:=
 {x|∃(g:G) (y:L),y∈(Hw hn g i).val∧y.val=x}
include hu ht
lemma OF(i:aT L):free8 (LW hn i):=by
 obtain⟨x,b,c⟩:=ap i
 have a:x.val∈LW hn i:=⟨1,x,by rw[MO];exact b,rfl⟩
 refine ni hu ?_ a c (ht _ x.property)
 rintro g _ ⟨k,y,d,rfl⟩
 refine⟨g*k,FK hn g y,?_,rfl⟩
 rw[Mm]
 exact aA hn _ _ d
lemma R4(i j:aT L):∃g,Hw hn g i=j:=by
 by_contra! h
 obtain⟨x,a,b⟩:=ap j
 apply b
 apply R3 (OF hu ht hn i) (ht _ x.property)
 rintro _ ⟨g,y,c,rfl⟩
 exact LU (Ns (h g)) a c
end
section
open Module Subgroup
variable{G:Sg Fh}{L:LS C M8}
def aG(i:aT L):Set Fh:=
 {g|∃x∈i.val,∃c:C,∀v,g v=c•v-x.val v}
lemma au{i:aT L}{x:L}(a:x∈i.val):
  ∃g∈closure (aG i),∃c:C,∀v,g v=c•v-x.val v:=by
 obtain⟨z,b⟩:=(End.finite_spectrum x.val).exists_notMem
 let g:=BL (D6.mp b).unit
 exact⟨g,Ba ⟨x,a,z,λ _=>rfl⟩,z,λ _=>rfl⟩
lemma R5(n:norm8 G L)(g:G)(i:aT L):
  ∀t∈closure (aG i),g.val*t*g.val⁻¹∈closure (aG (Hw n g i)):=by
 suffices h:closure (aG i)≤
   (closure (aG (Hw n g i))).comap (MulAut.conj g.val).toMonoidHom from λ _=>@h _
 rw[closure_le]
 rintro t ⟨x,a,c,b⟩
 apply Ba
 refine⟨FK n g x,aA n g i a,c,λ v=>?_⟩
 change g.val (t (g.val.symm v))=c•v-g.val (x.val (g.val.symm v))
 rw[b,MS,Ms,LinearEquiv.apply_symm_apply]
lemma ag(i j:aT L)(h:i≠j):
  ∀a∈closure (aG i),∀b∈closure (aG j),a*b=b*a:=by
 have g:closure (aG i)≤Sc (closure (aG j):Set Fh):=by
  rw[centralizer_closure,closure_le]
  rintro a ⟨x,k,c,e⟩
  apply An.mpr
  rintro b ⟨y,l,d,f⟩
  apply Et
  intro v
  rw[LA,LA,f,e,e,f,MS,MS,Ms,Ms]
  rw[<-Ma,<-Ma,LU h k l,BZ,BZ,smul_comm d c]
  abel
 exact λ a m b n=>(An.mp (g m) b n).symm
def atomParts(u:unbroken G)(ht:∀x∈L,tR x=0)
  (n:norm8 G L)[nO (aT L)]:Parts G (aT L) where
 π:=Hw n
 S i:=closure (aG i)
 act:=R5 n
 trans:=R4 u ht n
 nz i h:=by
  obtain⟨x,d,k⟩:=ap i
  obtain⟨g,e,c,f⟩:=au d
  obtain⟨a,l⟩:=h ⟨g,e⟩
  apply k
  apply LV (ht _ x.property) (z:=c-a)
  intro v
  rw[AJ,<-show g v=a•v from l v,f,sc]
 comm:=ag
 ir W w:=by
  apply OF u ht n (CA (aT L)) W
  rintro _ ⟨a,x,d,rfl⟩ v j
  obtain⟨g,e,c,f⟩:=au d
  have b:=w _ g e v j
  rw[f] at b
  simpa using W.sub_mem (W.smul_mem c j) b
end
section
open Subgroup LieAlgebra
open scoped commutatorElement
variable{G:Sg Fh}{L:LS C M8}
structure Large(G:Sg Fh):Prop where
 ir:irFamily G.subtype
 un:unbroken G
 size:3317760<(Subgroup.center G).index
 sm:smooth235 (Nc G)
 min:∃N:Sg (Proj G),minNormal N∧
  Sc (N:Set (Proj G))=⊥∧irFamily (lifted N)∧⁅N,N⁆=N
lemma R7[Lk C L](l:L≠⊥)(h:Subsingleton (aT L)):
  Bp C L:=by
 obtain⟨x,b,c⟩:=Bk (BB.mpr l)
 have:NO L:=⟨⟨⟨x,b⟩,0,λ h=>c (Ca Sv h)⟩⟩
 have n:¬IsLieAbelian L:=λ h=>not_subsingleton L
  (subsingleton_of_hasTrivialRadical_lie_abelian C L)
 apply(isSimple_iff_of_not_isLieAbelian C L n).mp
 have ht:sSup {i:Bs C L|IsAtom i}=⊤:=IsSemisimple.sSup_atoms_eq_top
 obtain⟨A,a⟩:∃J:Bs C L,IsAtom J:=by
  by_contra! h
  have d:(⊤:Bs C L)≤⊥:=ht.ge.trans (sSup_le λ J j=>(h J j).elim)
  exact Tb (Ei.mpr d)
 have e:(⊤:Bs C L)=A:=Tu (ht.ge.trans
  (sSup_le λ J f=>(Ca Sv (h.elim ⟨J,f⟩ ⟨A,a⟩)).le))|>.symm
 rw[isSimpleOrder_iff_isAtom_top,e]
 exact a
lemma large_lie[Ft G](h:Large G)(l:L≠⊥)
  (ht:∀x∈L,tR x=0)(n:norm8 G L):
  free8 L∧Lk C L∧Bp C L:=by
 obtain⟨f,k⟩:=nK h.un L l ht n
 refine⟨f,k,R7 l ?_⟩
 by_contra! t
 let P:=atomParts h.un ht n
 let i:=CA (aT L)
 have:Ft (aT L):=fS (λ g=>P.π g i) (P.trans i)
 obtain⟨N,m,c,a,p⟩:=h.min
 exact h.size.not_ge (R2 P h.sm h.ir m c a p)
end
section
open Module LieModule LieAlgebra LieAlgebra.IsKilling
variable{L V:Type}[Lr L][Ac C L][FD C L]
 [Lk C L]{H:LS C L}[H.IsCartanSubalgebra]
 [AG V][Mo C V][Lm L V][LM C L V]

-- Analyze the Cartan weights directly. Use root strings and reflections
-- to constrain the support and multiplicities in dimension eight.
section
def eV(H:LS C L)(a:Md C H)(v:V):=
 ∀t:H,⁅t.val,v⁆=a t•v
def supportC(H:LS C L)(V:Type)[AG V][Mo C V]
  [Lm L V]:Set (Md C H):=
 {a|∃v:V,v≠0∧eV H a v}
omit [FD C L] [Lk C L] [H.IsCartanSubalgebra] in
lemma Ga{a b:Md C H}{x:L}{v:V}(c:eV H a x)(d:eV H b v):
  eV H (a+b) ⁅x,v⁆:=by
 intro t
 rw[leibniz_lie,c,d,smul_lie,lie_smul,lA,aS]
omit [FD C L] [Lk C L] [H.IsCartanSubalgebra] in
lemma JL{a b:Md C H}{x:L}{v:V}(c:eV H a x)(d:eV H b v)
  (n:ℕ):eV H ((n:C)•a+b) ((toEnd C L V x^n) v):=by
 induction n with
 | zero=>simpa using d
 | succ n ih=>
  rw[PS,Ma,toEnd_apply_apply,Nat.cast_succ,aS,one_smul,
   AC (_•a),AA]
  exact Ga c ih
lemma cg(H:LS C L)[H.IsCartanSubalgebra](W:Sm C L)
  (c:∀t:H,t.val∈W)
  (d:∀(a:H.root) (e:L),eV H ((Ls H).root a) e->e∈W):
  ∀x,x∈W:=by
 suffices (⊤:Sm C L)≤W from λ _=>this St
 change(⊤:CO C H L).toSubmodule≤W
 rw[<-cartan_sup_iSup_rootSpace_eq_top H,LieSubmodule.sup_toSubmodule,C5]
 refine sup_le (λ x b=>c ⟨x,b⟩) (Il λ a=>?_)
 rw[C5]
 exact Il λ f x b=>d ⟨a,by simpa[Eu]⟩ x
  (CC (H:=H) b)
lemma cT(i:H.root):
  ∃e f:L,BC ((Ls H).coroot i).val e f∧
   eV H ((Ls H).root i) e∧eV H (-(Ls H).root i) f:=by
 have h:=Bd i
 obtain⟨t,e,f,ht,a,b⟩:=exists_isSl2Triple_of_weight_isNonZero h
 rw[ht.h_eq_coroot h a b] at ht
 exact⟨e,f,ht,CC a,CC b⟩
variable[FD C V]
omit [FD C L] [Lk C L] in
lemma cc(H:LS C L)(V:Type)[AG V][Mo C V]
  [Lm L V][LM C L V][FD C V]:
  (supportC H V).Finite∧(supportC H V).ncard≤Fr C V:=by
 classical
 let I:=supportC H V
 choose v n e using λ a:I=>(show ∃v:V,v≠0∧eV H a.val v from a.property)
 have i:LI C v:=by
  rw[BF]
  intro s
  exact wL (λ t:H=>toEnd C L V t.val) _ (λ a:s=>a.val.val)
   (λ a=>e a.val) (λ a=>n a.val)
   (λ a b h=>Se (Se (lE (Cf h))))
 have:Ft I:=i.finite
 let:=Ff I
 exact⟨Sf _,by rw[<-NE];change Nc I≤_;rw[NC];exact i.fintype_card_le_finrank⟩
end
section
variable[FD C V]
omit [FD C L] [Lk C L] [H.IsCartanSubalgebra] in
lemma R9{a b:Md C H}{x:L}(d:eV H a x)(c:a≠0)
  {v:V}(e:eV H b v)(h:v≠0):
  ∃n:ℕ,∃w:V,w≠0∧eV H ((n:C)•a+b) w∧⁅x,w⁆=0:=by
 let f (n:ℕ):=(n:C)•a+b
 have k:Fi f:=λ i j g=>
  NI (R:=C) (si C c (ac g))
 let s:={n:ℕ|(toEnd C L V x^n) v≠0}
 have l:s.Finite:=((cc H V).1.preimage k.injOn).subset
  (λ n c=>⟨_,c,JL d e n⟩)
 obtain⟨n,c,m⟩:=B2 s id l ⟨0,by simpa[s]⟩
 refine⟨n,_,c,JL d e n,?_⟩
 by_contra g
 exact(Nat.lt_succ_self n).not_ge (m (n+1) (by simpa[s,PS]))
lemma LX{a:Md C H}(j:a∈supportC H V)(i:H.root):
  ∃n:ℕ,∃m:ℕ,a ((Ls H).coroot i)=(m:C)-2*n∧
   ∀k:ℕ,k≤ m->((n:C)-k)•(Ls H).root i+a∈supportC H V:=by
 obtain⟨e,f,ht,l,o⟩:=cT i
 obtain⟨v,r,d⟩:=j
 obtain⟨n,w,s,g,t⟩:=R9 l ((Ls H).ne_zero i) d r
 have p:ht.HasPrimitiveVectorWith w
   (((n:C)•(Ls H).root i+a) ((Ls H).coroot i)):=
  ⟨s,g _,t⟩
 obtain⟨m,c⟩:=p.exists_nat
 refine⟨n,m,?_,λ k u=>⟨_,p.pow_toEnd_f_ne_zero_of_eq_nat c u,?_⟩⟩
 ·rw[lA,La,SM] at c
  have b:(Ls H).root i ((Ls H).coroot i)=2:=
   root_apply_coroot (Bd i)
  rw[b] at c
  linear_combination c
 ·rw[AJ,sub_eq_neg_add,<-SN,AA]
  exact JL o g k
end
end
section
open Module Submodule
variable{I M T:Type}[AG M][Mo C M][AG T][Mo C T]
 {P:Rp I C M T}{S:Set M}
def Gy(P:Rp I C M T)(S:Set M):=
 ∀a∈S,∀i,∃n:ℤ,P.coroot' i a=(n:C)∧
  ∀k:ℤ,(0≤k∧k≤n)∨(n≤k∧k≤0)->a-(k:C)•P.root i∈S
lemma Sx
  (d:∀a∈S,∀i,∃n:ℤ,P.coroot' i a=(n:C))
  (p:∀a∈S,∀i,∀n:ℕ,P.coroot' i a=(n:C)->
   ∀k:ℕ,k≤n->a-(k:C)•P.root i∈S):
  Gy P S:=by
 intro a c i
 obtain⟨n,b⟩:=d a c i
 refine⟨n,b,λ k h=>?_⟩
 rcases h with h|h
 ·lift n to ℕ using(show 0≤n by omega)
  lift k to ℕ using h.1
  push_cast at b ⊢
  exact p a c i n b _ (by omega)
 let j:=P.reflectionPerm i i
 have e:P.coroot' j a=- P.coroot' i a:=by
  unfold j Rc
  rw[P.coroot_reflectionPerm,P.coreflection_apply_self,MN,Am]
 obtain⟨m,f⟩:∃m:ℕ,n=-↑m:=⟨(-n).toNat,by omega⟩
 obtain⟨l,g⟩:∃l:ℕ,k=-↑l:=⟨(-k).toNat,by omega⟩
 have o:=p a c j m (by simp[e,b,f]) l (by omega)
 simpa[g,j,P.root_reflectionPerm,P.reflection_apply_self] using o
lemma Gy.ref{a:M}(s:Gy P S)(b:a∈S)(i:I):
  P.reflection i a∈S:=by
 obtain⟨n,c,d⟩:=s a b i
 rw[P.reflection_apply,c]
 exact d n (by omega)
end
section
open Module LieModule LieAlgebra LieAlgebra.IsKilling
variable{L V:Type}[Lr L][Ac C L][FD C L]
 [Lk C L]{H:LS C L}[H.IsCartanSubalgebra]
 [AG V][Mo C V][Lm L V][LM C L V]
variable[FD C V]
lemma LY(H:LS C L)[H.IsCartanSubalgebra](V:Type)
  [AG V][Mo C V][Lm L V][LM C L V][FD C V]:
  Gy (Ls H) (supportC H V):=by
 apply Sx
 ·intro a b i
  obtain⟨n,m,e,_⟩:=LX b i
  exact⟨(m:ℤ)-2*n,by push_cast;exact e⟩
 intro a b i p c k d
 obtain⟨n,m,e,s⟩:=LX b i
 have h:(p:C)=m-2*(n:C):=c.symm.trans e
 have f:(p:ℤ)=(m:ℤ)-2*n:=by exact_mod_cast h
 have v:=s (n+k) (by omega)
 rwa[Nat.cast_add,sub_add_cancel_left,ns,AC,<-sN] at v
end
section
open Module LieModule LieAlgebra LieAlgebra.IsKilling
variable{L V:Type}[Lr L][Ac C L][FD C L]
 [Lk C L]{H:LS C L}[H.IsCartanSubalgebra]
 [AG V][Mo C V][Lm L V][LM C L V]
section
open Submodule
omit [FD C L] [Lk C L] [H.IsCartanSubalgebra] in
lemma IV{a:Md C H}{v:V}(c:eV H a v)(n:v≠0)
  {S:Set V}(m:v∈Al C S)
  {p:Md C H->Prop}(s:∀u∈S,∃b,eV H b u∧p b):p a:=by
 classical
 obtain⟨t,ht,e⟩:=mem_span_finite_of_mem_span m
 choose b d f using λ u:t=>s u (ht u.property)
 obtain⟨i,_,g⟩:=SW (λ x:H=>toEnd C L V x.val) (λ i:t=>i.val)
  (λ i=>b i) d v n a c SU (by simpa using e)
 exact(lE g).symm▸f i
omit [Ac C L] [FD C L] [Lk C L] [LM C L V] in
lemma ci[Li C L V]
  (W:Sm C V)(h:∀x:L,∀v∈W,⁅x,v⁆∈W)
  {v:V}(a:v∈W)(n:v≠0):W=⊤:=by
 let N:CO C L V:=⟨W,λ{x y}=>h x y⟩
 have ht:N=⊤:=(IsSimpleOrder.eq_bot_or_eq_top N).resolve_left λ e=>
  n (show v∈(⊥:CO C L V) by rw[<-e];exact a)
 exact Ca AP ht
lemma JM(H:LS C L)[H.IsCartanSubalgebra]
  {W:Sm C V}{v:V}(h:∀t:H,⁅t.val,v⁆∈W)
  (a:∀(i:H.root) (x:L),eV H ((Ls H).root i) x->⁅x,v⁆∈W):
  ∀x:L,⁅x,v⁆∈W:=
 cg H (W.comap ({
  toFun:=λ x=>⁅x,v⁆
  map_add':=λ _ _=>add_lie ..
  map_smul':=λ _ _=>smul_lie ..}:L→ₗ[C] V)) h a
lemma SJ{S:Set V}
  (h:∀(i:H.root) (x:L),eV H ((Ls H).root i) x->
   ∀v∈S,⁅x,v⁆∈Al C S)
  (d:∀v∈S,∃a,eV H a v)
  (x:L)(v:V)(b:v∈Al C S):⁅x,v⁆∈Al C S:=by
 induction b using SI with
 | mem u e=>
  obtain⟨a,f⟩:=d u e
  exact JM H (λ t=>by rw[f];exact smul_mem _ _ (Ss e))
   (λ i y g=>h i y g u e) x
 | zero=>rw[Lz];exact zero_mem _
 | add u v _ _ d b=>rw[lie_add];exact add_mem d b
 | smul c v _ b=>rw[lie_smul];exact smul_mem _ c b
omit [FD C L] [Lk C L] in
lemma Ny(H:LS C L)[H.IsCartanSubalgebra]
  (V:Type)[AG V][Mo C V][Lm L V][LM C L V]
  [FD C V][NO V]:
  (supportC H V).Nonempty:=by
 obtain⟨a,c⟩:=exists_nontrivial_weightSpace_of_isNilpotent C H V
 obtain⟨v,b⟩:=EN (0:weightSpace V a)
 exact⟨a,v.val,λ h=>b (Se h),(Ew a v.val).mp v.property⟩
lemma cB(H:LS C L)[H.IsCartanSubalgebra]
  (V:Type)[AG V][Mo C V][Lm L V][LM C L V]
  [FD C V][NO V][Li C L V]:
  ∃b:Mb (Fin (Fr C V)) C V,∃w:Fin (Fr C V)->Md C H,
   (∀i,eV H (w i) (b i))∧Sr w=supportC H V:=by
 classical
 let S:={v:V|∃a,eV H a v}
 obtain⟨a,u,n,g⟩:=Ny H V
 have j:Al C S=⊤:=ci _
  (SJ (H:=H) (by
   rintro i x c v ⟨b,d⟩
   exact Ss ⟨_,Ga c d⟩) (λ _ h=>h)) (Ss ⟨a,g⟩) n
 obtain⟨v,d,s,l⟩:=EI C S
 rw[j] at s
 let b:Mb v C V:=Basis.mk l (by rw[<-s,A5,BA])
 have k:Ft v:=MB b
 let:=Ff v
 let e:Fin (Fr C V) ≃ v:=Fe (by
  rw[FF,<-mB b])
 choose w m using λ i=>(show ∃a,eV H a (e i).val from d (e i).property)
 let B:=b.reindex e.symm
 have f (i):eV H (w i) (B i):=by
  simp only[B,Basis.reindex_apply,Equiv.symm_symm,b,Basis.coe_mk]
  exact m i
 refine⟨B,w,f,sA ?_ ?_⟩
 ·rintro _ ⟨i,rfl⟩
  exact⟨B i,B.ne_zero i,f i⟩
 rintro a ⟨x,c,o⟩
 apply IV o c (show x∈Al C (Sr B) by rw[B.span_eq];trivial)
 rintro _ ⟨i,rfl⟩
 exact⟨w i,f i,i,rfl⟩
end
section
open Submodule
inductive Gz(H:LS C L)[H.IsCartanSubalgebra]
  (f:Md C H→+ℝ)(v:V):V->Prop
 | start:Gz H f v v
 | lower {w:V} (hw:Gz H f v w) (i:H.root)
   (hi:f ((Ls H).root i)<0) (x:L)
   (hx:eV H ((Ls H).root i) x):Gz H f v ⁅x,w⁆
variable{v:V}{a:Md C H}{f:Md C H→+ℝ}
def HC(H:LS C L)[H.IsCartanSubalgebra]
  (f:Md C H→+ℝ)(v:V):=
 ∀i:H.root,0≤f ((Ls H).root i)->
  ∀x:L,eV H ((Ls H).root i) x->⁅x,v⁆=0
abbrev dS(H:LS C L)[H.IsCartanSubalgebra]
  (f:Md C H→+ℝ)(v:V):=Al C {u|Gz H f v u}
lemma JN(k:eV H a v)(h:HC H f v):
  ∀x:L,∀u∈dS H f v,⁅x,u⁆∈dS H f v:=by
 let W:=dS H f v
 have j (i:H.root) (e:f ((Ls H).root i)<0) (x:L)
   (g:eV H ((Ls H).root i) x) (w) (b:w∈W):⁅x,w⁆∈W:=by
  induction b using SI with
  | mem u d=>exact Ss (Gz.lower d i e x g)
  | zero=>rw[Lz];exact W.zero_mem
  | add u w _ _ d b=>rw[lie_add];exact W.add_mem d b
  | smul c w _ b=>rw[lie_smul];exact W.smul_mem c b
 have l (w:V) (b:Gz H f v w):∀x:L,⁅x,w⁆∈W:=by
  induction b with
  | start=>
   apply JM H
   ·intro t
    rw[k]
    exact W.smul_mem _ (Ss Gz.start)
   intro i x g
   rcases lt_or_ge (f ((Ls H).root i)) 0 with e|e
   ·exact j i e x g v (Ss Gz.start)
   rw[h i e x g]
   exact W.zero_mem
  | @lower w b i e y m ih=>
   intro x
   rw[leibniz_lie]
   exact W.add_mem (ih _) (j i e y m _ (ih x))
 intro x u d
 induction d using SI with
 | mem u d=>exact l u d x
 | zero=>rw[Lz];exact W.zero_mem
 | add u w _ _ d b=>rw[lie_add];exact W.add_mem d b
 | smul c w _ b=>rw[lie_smul];exact W.smul_mem c b
lemma L0(d:eV H a v){w}(k:w∈dS H f v)
  (l:eV H a w):∃c:C,c•v=w:=by
 let S:Set V:={u|∃b,eV H b u∧f b<f a}
 let T:=C ∙ v
 let U:=Al C S
 have m:w∈T⊔U:=by
  refine(show dS H f v≤T⊔U from Aj.mpr ?_) k
  intro u g
  change Gz H f v u at g
  suffices u=v∨u∈S by
   rcases this with rfl|h
   ·exact mem_sup_left (Au _)
   ·exact mem_sup_right (Ss h)
  induction g with
  | start=>exact .inl rfl
  | @lower u _ i r x h ih=>
   right
   rcases ih with rfl|⟨b,n,s⟩
   ·exact⟨_,Ga h d,by rw[mA];linarith⟩
   ·exact⟨_,Ga h n,by rw[mA];linarith⟩
 obtain⟨t,ht,y,o,rfl⟩:=mem_sup.mp m
 obtain⟨c,rfl⟩:=BW.mp ht
 refine⟨c,?_⟩
 by_cases z:y=0
 ·rw[z,Az]
 have e:eV H a y:=by
  intro t
  have j:=l t
  rw[lie_add,lie_smul,d t,sa,smul_comm] at j
  exact BN j
 exact(lt_irrefl _ (IV e z o (p:=λ b=>f b<f a) (λ _ h=>h))).elim
end
end
section
open Module Submodule
variable{I M T:Type}[AG M][Mo C M][AG T][Mo C T]
 {P:Rp I C M T}{S:Set M}
variable[FI I]
def cD(P:Rp I C M T)(a:M):M→+ℝ:=
 Complex.reAddGroupHom.comp (P.RootForm a).toAddMonoidHom
lemma cD.sym(a b:M):cD P a b=cD P b a:=
 by
  change(P.RootForm a b).re=(P.RootForm b a).re
  rw[P.rootForm_apply_apply,P.rootForm_apply_apply]
  simp[mc]
lemma cD.inv(i:I)(a b:M):
  cD P (P.reflection i a) (P.reflection i b)=cD P a b:=
 Ca Complex.re (P.rootForm_reflection_reflection_apply i a b)
def Gj(P:Rp I C M T)(a:M):=
 ∀i,∃n:ℤ,P.coroot' i a=n
omit [FI I] in
lemma Gy.int{a}(s:Gy P S)(b:a∈S):Gj P a:=
 λ i=>by obtain⟨n,h,_⟩:=s a b i;exact⟨n,h⟩
omit [FI I] in
lemma Gj.root[P.IsCrystallographic](i:I):Gj P (P.root i):=
 λ j=>⟨P.pairingIn ℤ i j,(P.algebraMap_pairingIn ℤ i j).symm⟩
omit [FI I] in
lemma Gj.sub{a b}(c:Gj P a)(d:Gj P b):Gj P (a-b):=by
 intro i
 obtain⟨m,e⟩:=c i
 obtain⟨n,f⟩:=d i
 exact⟨m-n,by rw[MS,e,f,Int.cast_sub]⟩
lemma Gj.pos[P.IsRootSystem]{a}(b:Gj P a)(d:a≠0):
  0<cD P a a:=by
 change 0<(P.RootForm a a).re
 rw[P.rootForm_apply_apply,Complex.re_sum]
 have e:∃i,P.coroot' i a≠0:=not_forall.mp (P.eq_zero_iff_forall_coroot'_eq_zero.not.mp d)
 obtain⟨j,c⟩:=e
 apply Finset.sum_pos'
 ·intro i _
  obtain⟨n,f⟩:=b i
  simp[f,mul_self_nonneg]
 obtain⟨n,h⟩:=b j
 rw[h,Ne,Int.cast_eq_zero] at c
 refine⟨j,fU _,?_⟩
 simpa[h] using mul_self_pos.mpr (show(n:ℝ)≠0 by exact_mod_cast c)
lemma cD.VB(a:M)(i:I){n:ℤ}(e:P.coroot' i a=n):
  2*cD P a (P.root i)=n*cD P (P.root i) (P.root i):=by
 have h:=cD.inv (P:=P) i a (P.root i)
 rw[P.reflection_apply_self,P.reflection_apply,e,Int.cast_smul_eq_zsmul,MN,cD.sym,
  MS,map_zsmul,zsmul_eq_mul,cD.sym (P.root i) a] at h
 linarith
lemma cD.grow[P.IsRootSystem][P.IsCrystallographic]{a}(i:I)
  (b:0≤cD P a (P.root i)):
  cD P a a<cD P (P.root i+a) (P.root i+a):=by
 have h:=(Gj.root (P:=P) i).pos (P.ne_zero i)
 rw[mA,cD.sym (_+_) _,cD.sym (_+_) _,mA,mA,cD.sym (P.root i) a]
 linarith
end
section
open Module Submodule
variable{I M T:Type}[AG M][Mo C M][AG T][Mo C T]
 {P:Rp I C M T}{S:Set M}
def cM(P:Rp I C M T)[FI I](S:Set M)(a:M):=
 a∈S∧∀b∈S,cD P b b≤cD P a a
variable[FI I]{a:M}
lemma cM.ref(c:cM P S a)(h:Gy P S)(i:I):
  cM P S (P.reflection i a):=
 ⟨h.ref c.1 i,λ b d=>(c.2 b d).trans_eq (cD.inv i a a).symm⟩
lemma cM.step[P.IsRootSystem][P.IsCrystallographic](b:cM P S a)
  (i:I)(c:P.root i+a∈S):cD P a (P.root i)<0:=
 Lg λ h=>(cD.grow i h).not_ge (b.2 _ c)
lemma cM.nz[P.IsRootSystem](d:cM P S a)(h:Gy P S)
  {b:M}(c:b∈S)(n:b≠0):a≠0:=by
 intro e
 exact(h.int c).pos n|>.not_ge (by simpa[e] using d.2 b c)
end
section
open Module LieModule LieAlgebra LieAlgebra.IsKilling
variable{L V:Type}[Lr L][Ac C L][FD C L]
 [Lk C L]{H:LS C L}[H.IsCartanSubalgebra]
 [AG V][Mo C V][Lm L V][LM C L V]
section
lemma ch{a:Md C H}{v:V}(b:cM (Ls H) (supportC H V) a)
  (e:eV H a v):HC H (cD (Ls H) a) v:=by
 intro i c x d
 by_contra h
 exact(b.step i ⟨⁅x,v⁆,h,Ga d e⟩).not_ge c
variable[Li C L V]
lemma Hm{a:Md C H}(d:cM (Ls H) (supportC H V) a)
  {v w:V}(b:eV H a v)(n:v≠0)(e:eV H a w):
  ∃c:C,c•v=w:=
 L0 b (f:=cD (Ls H) a)
  (by rw[ci _ (JN b (ch d b)) (Ss Gz.start) n];trivial) e
lemma SQ{a:Md C H}(f:cM (Ls H) (supportC H V) a)
  (p:Md C H->Prop)(g:p a)
  (s:∀i:H.root,∀b∈supportC H V,p b->
   (Ls H).root i+b∈supportC H V->p ((Ls H).root i+b)):
  ∀b∈supportC H V,p b:=by
 obtain⟨v,n,d⟩:=f.1
 have ht:=ci _ (JN d (ch f d)) (Ss Gz.start) n
 rintro b ⟨u,m,e⟩
 apply IV e m (show u∈dS H (cD (Ls H) a) v by rw[ht];trivial)
 intro w j
 change Gz H _ v w at j
 induction j with
 | start=>exact⟨a,d,g⟩
 | @lower w _ i _ x o ih=>
  by_cases e:⁅x,w⁆=0
  ·exact⟨a,by simp[eV,e],g⟩
  obtain⟨c,k,r⟩:=ih
  have l:=Ga o k
  exact⟨_,l,s i c ⟨w,by rintro rfl;simp at e,k⟩ r ⟨_,e,l⟩⟩
end
section
variable{U:Type}[AG U][Mo C U][Lm L U][LM C L U]
open Submodule
variable[FD C V][FD C U][Li C L V]
omit [FD C L] [Lk C L] [Ac C L] [LM C L V] [LM C L U] in
lemma SX{v:V}{u:U}(n:v≠0)
  (k:Fr C U=Fr C V)(W:Sm C (V×U))
  (h:∀(x:L) (a:V) (b:U),(a,b)∈W->(⁅x,a⁆,⁅x,b⁆)∈W)
  (m:(v,u)∈W)(o:(v,0)∉W):
  ∃B:V ≃ₗ[C] U,B v=u∧∀(x:L) a,B ⁅x,a⁆=⁅x,B a⁆:=by
 let F:=(LinearMap.fst C V U).comp W.subtype
 let D:=(LinearMap.snd C V U).comp W.subtype
 have s:Fs F:=by
  apply Tp.mp
  apply ci (L:=L) _ _ (show v∈F.range from⟨⟨_,m⟩,rfl⟩) n
  rintro x _ ⟨⟨⟨a,b⟩,f⟩,rfl⟩
  exact⟨⟨_,h x _ _ f⟩,rfl⟩
 have j:Fi D:=by
  rw[<-LB,Ei]
  rintro⟨⟨a,b⟩,f⟩ i
  change b=0 at i
  subst b
  by_cases l:a=0
  ·exact Se (Pe l rfl)
  let K:=W.comap (LinearMap.inl C V U)
  have p:K=⊤:=ci (L:=L) K (λ x c t=>by
   have g:=h x c 0 t
   rwa[Lz] at g) (show a∈K from f) l
  exact(o (show v∈K by rw[p];trivial)).elim
 have r:Fr C W=Fr C V:=la
  ((BO j).trans_eq k)
  (BM s)
 let e:=Lb F ⟨(LF
  r).mpr s,s⟩
 let d:=Lb D ⟨j,(LF
  (r.trans k.symm)).mp j⟩
 let B:=e.symm.trans d
 have g (a:V) (b:U) (f:(a,b)∈W):B a=b:=by
  change d (e.symm (e ⟨(a,b),f⟩))=b
  rw[e.symm_apply_apply]
  rfl
 refine⟨B,g _ _ m,λ x a=>?_⟩
 obtain⟨⟨⟨c,b⟩,i⟩,rfl⟩:=s a
 exact(g _ _ (h x c b i)).trans (Ca (⁅x,·⁆) (g _ _ i).symm)
lemma L1{a:Md C H}{v:V}{u:U}{f:Md C H→+ℝ}(d:v≠0)
  (l:u≠0)(ev:eV H a v)(eu:eV H a u)(m:HC H f v)
  (n:HC H f u)(o:Fr C U=Fr C V):
  ∃B:V ≃ₗ[C] U,B v=u∧∀(x:L) w,B ⁅x,w⁆=⁅x,B w⁆:=by
 let:Lm L (V×U):={
  bracket:=λ x p=>(⁅x,p.1⁆,⁅x,p.2⁆)
  add_lie:=λ x y p=>Pe (add_lie ..) (add_lie ..)
  lie_add:=λ x p q=>Pe (lie_add ..) (lie_add ..)
  leibniz_lie:=λ x y p=>Pe (leibniz_lie ..) (leibniz_lie ..)}
 let:LM C L (V×U):={
  smul_lie:=λ t x p=>Pe (smul_lie ..) (smul_lie ..)
  lie_smul:=λ t x p=>Pe (lie_smul ..) (lie_smul ..)}
 have h:eV H a (v,u):=λ t=>Pe (ev t) (eu t)
 have r:HC H f (v,u):=λ i g x j=>Pe (m i g x j) (n i g x j)
 refine SX d o (dS H f (v,u)) (λ x _ _=>JN h r x _)
  (Ss Gz.start) (λ s=>?_)
 have z:eV H a (v,(0:U)):=λ t=>Pe (ev t) (by
  change⁅t.val,(0:U)⁆=_•(0:U)
  rw[Lz,SZ])
 obtain⟨c,k⟩:=L0 h s z
 have b:c•u=0:=Ca DY k
 have e:c=0:=(sz.mp b).resolve_right l
 have:c•v=v:=Ca pF k
 exact d (by simpa[e] using this.symm)
end
section
variable[FD C V][NO V][Li C L V]
lemma cb{a:Md C H}(g:cM (Ls H) (supportC H V) a)
  (J:-a∈supportC H V):
  ∃B:V ≃ₗ[C] Md C V,∀x:L,∀v w,B ⁅x,v⁆ w=-B v ⁅x,w⁆:=by
 obtain⟨b,z,y,A⟩:=cB H V
 obtain⟨i,k⟩:=(show -a∈Sr z by rwa[A])
 let f:=b.coord i
 have E:f (b i)=1:=by simp[f]
 have m:f≠0:=λ h=>Oz (E.symm.trans (by rw[h];rfl))
 have D:eV H a f:=by
  intro t
  apply b.ext
  intro j
  rw[CV,y j t,Ms,La]
  by_cases n:i=j
  ·subst j
   rw[k,Am,ns,Nn]
  simp[f,n]
 have ht:HC H (cD (Ls H) a) f:=by
  intro r F x G
  apply b.ext
  intro j
  rw[CV,Ai,B3]
  let t:=(Ls H).root r
  have o:=Ga G (y j)
  by_contra h
  have ht:t+z j=z i:=by
   apply lE
   intro u
   apply si C h
   have c:=Ca f (o u)
   have d:=Lf (D u) ⁅x,b j⁆
   rw[Ms] at c
   rw[CV,La] at d
   change(t+z j) u•f ⁅x,b j⁆=z i u•f ⁅x,b j⁆
   rw[k,Am,ns,<-c]
   exact nn.mp d
  have p:z j=-(t+a):=by rw[k] at ht;rw[Ez];rw[<-AA,AC (z j),ht,nc]
  have l:=g.2 _ (show z j∈supportC H V from A▸sS _)
  rw[p,MN,cD.sym,MN,Nn] at l
  exact(cD.grow r F).not_ge l
 obtain⟨v,s,e⟩:=g.1
 obtain⟨B,_,I⟩:=L1 s m e D (ch g e) ht (SE)
 exact⟨B,λ x v w=>by rw[I,CV]⟩
end
end
section
open Module Submodule
variable{I M T:Type}[AG M][Mo C M][AG T][Mo C T]
 {P:Rp I C M T}{S:Set M}
variable{O:Set M}{a b c:M}

-- Count the weights moved by a reflection. Small orbits will be treated
-- separately. In the remaining cases use the geometry of an orbit of
-- extremal weights and count the roots joining them.
section
structure COrb(P:Rp I C M T)(O:Set M):Prop where
 fin:O.Finite
 nz:0∉O
 ne:O.Nonempty
 step:∀i,sT (P.reflection i) O O
 trans:∀{a},a∈O->∀p:M->Prop,p a->
  (∀i,∀b∈O,p b->p (P.reflection i b))->∀b∈O,p b
lemma JO(k:S.Finite)(s:∀i,sT (P.reflection i) S S)(l:a∈S)(n:a≠0):
  ∃O⊆S,a∈O∧COrb P O:=by
 let r (x y:M):=∃i,P.reflection i x=y
 let O:={b|Rg r a b}
 have m:O⊆S:=by
  intro b e
  change Rg r a b at e
  induction e with
  | refl=>exact l
  | tail _ h ih=>
   obtain⟨i,rfl⟩:=h
   exact s i ih
 have j {b} (e:b∈O) {c} (g:r b c):c∈O:=Relation.ReflTransGen.tail e g
 have rev {b c} (h:Rg r b c):Rg r c b:=by
  induction h with
  | refl=>exact .refl
  | tail _ h ih=>
   obtain⟨i,rfl⟩:=h
   exact ih.head ⟨i,P.reflection_same ..⟩
 have f:a∈O:=Relation.ReflTransGen.refl
 refine⟨O,m,f,k.subset m,?_,⟨a,f⟩,λ i _ e=>j e ⟨i,rfl⟩,?_⟩
 ·intro h
  have o:=rev (show Rg r a 0 from h)
  suffices ∀b,Rg r 0 b->b=0 from n (this _ o)
  intro b e
  induction e with
  | refl=>rfl
  | tail _ h ih=>
   obtain⟨i,rfl⟩:=h
   rw[ih,Mz]
 ·intro b e p t u c g
  suffices ∀d,Rg r b d->d∈O∧p d from
   (this _ ((rev e).trans g)).2
  intro d v
  induction v with
  | refl=>exact⟨e,t⟩
  | tail _ h ih=>
   obtain⟨i,rfl⟩:=h
   exact⟨j ih.1 ⟨i,rfl⟩,u i _ ih.1 ih.2⟩
lemma oc(f:S.Finite)(s:Gy P S)(d:a∈S)(n:a≠0):
  ∃O⊆S,a∈O∧COrb P O:=
 JO f (λ i _ x=>s.ref x i) d n
lemma COrb.disj(h:COrb P O)(f:COrb P S):O=S∨Di O S:=by
 by_cases g:Di O S
 ·exact .inr g
 obtain⟨x,j,d⟩:=Set.not_disjoint_iff.mp g
 exact .inl (sA
  (λ _ e=>h.trans j (·∈S) d (λ i _ _ u=>f.step i u) _ e)
  (λ _ e=>f.trans d (·∈O) j (λ i _ _ u=>h.step i u) _ e))
lemma COrb.max[FI I](h:COrb P O)(d:a∈O)(m:cM P S a)
  (s:Gy P S):∀b∈O,cM P S b:=
 h.trans d (cM P S) m λ i _ _ e=>e.ref s i
lemma cF(i:I):P.reflection i a=a↔P.coroot' i a=0:=by
 rw[P.reflection_apply,sub_eq_self,sz,or_iff_left (P.ne_zero i)]
lemma cf[P.IsRootSystem](h:∀i,P.reflection i a=a):a=0:=
 P.eq_zero_iff_forall_coroot'_eq_zero.mpr λ i=>(cF i).mp (h i)
lemma COrb.total[P.IsIrreducible](h:COrb P O):Al C O=⊤:=by
 obtain⟨a,d⟩:=h.ne
 apply Rr (P:=P)
 ·intro i
  change Al C O≤(Al C O).comap (P.reflection i).toLinearMap
  exact Aj.mpr (λ _ e=>Ss (h.step i e))
 exact(sI _).mpr ⟨a,Ss d,λ f=>h.nz (f▸d)⟩
lemma COrb.ext[P.IsIrreducible](h:COrb P O){U:Type}[AG U][Mo C U]
  {f g:M→ₗ[C] U}(e:∀a∈O,f a=g a):f=g:=by
 rw[ST _ _ h.total]
 exact λ x=>e _ x.property
lemma COrb.moved[P.IsIrreducible](h:COrb P O)(i:I):
  ∃a∈O,P.reflection i a≠a:=by
 by_contra! e
 have d:=h.ext (f:=P.coroot' i) (g:=0) (λ a j=>(cF i).mp (e a j))
 have z:=P.coroot_root_two i
 change P.coroot' i (P.root i)=2 at z
 rw[d,Ai] at z
 norm_num at z
end
section
def cS(P:Rp I C M T)(O:Set M)(a b:M):=
 a≠b∧∃i,P.reflection i a=b∧∀c∈O,c≠a->c≠b->P.reflection i c=c
lemma cS.sym(h:cS P O a b):cS P O b a:=by
 obtain⟨h,i,e,f⟩:=h
 exact⟨h.symm,i,by rw[<-e,P.reflection_same],λ c d g j=>f c d j g⟩
lemma cS.ref(h:cS P O a b)(o:COrb P O)(j:I):
  cS P O (P.reflection j a) (P.reflection j b):=by
 obtain⟨h,i,e,f⟩:=h
 refine⟨(P.reflection j).injective.ne h,P.reflectionPerm j i,?_,?_⟩
 ·rw[P.reflection_reflectionPerm,LA,LA,P.reflection_same,e]
 intro u d g k
 have n (x:M) (h:u≠P.reflection j x):P.reflection j u≠x:=
  λ l=>h (by rw[<-l,P.reflection_same])
 rw[P.reflection_reflectionPerm,LA,LA,
  f _ (o.step j d) (n a g) (n b k),P.reflection_same]
lemma cS.trans(h:cS P O a b)(d:cS P O b c)
  (o:COrb P O)(e:c∈O)(n:a≠c):cS P O a c:=by
 obtain⟨_,i,f,g⟩:=h.sym
 simpa only[f,g _ e d.1.symm n.symm] using d.ref o i
lemma cS.sum(h:cS P O a b)(o:COrb P O)
  (r:a∈O)(t:b∈O)(j:I)(d:P.reflection j a≠a)(n:P.reflection j a≠b)
  (e:P.reflection j b≠b):
  P.coroot' j b=-P.coroot' j a:=by
 obtain⟨f,i,s,m⟩:=h
 have g:P.coroot' i a≠0:=(cF i).not.mp (s.trans_ne f.symm)
 have k:=(cF i).mp (m _ (o.step j r) d n)
 have p:=(cF i).mp (m _ (o.step j t)
  (λ h=>n (by rw[<-h,P.reflection_same]))
  e)
 rw[P.reflection_apply,MS,Ms,SM,Sz] at k p
 have l:P.coroot' i b=-P.coroot' i a:=by
  rw[<-s,P.reflection_apply,MS,Ms,SM,P.root_coroot'_eq_pairing,
   P.pairing_same]
  ring
 apply mC (Rm (k▸g:P.coroot' j a*P.coroot' i (P.root j)≠0))
 rw[neg_mul,<-k,<-p,l]
end
section
def simplexC(P:Rp I C M T)(O:Set M):=
 ∀a∈O,∀b∈O,a≠b->cS P O a b
def axesC(P:Rp I C M T)(O:Set M):=
 ∀a∈O,-a∈O∧cS P O a (-a)
lemma cS.all(o:COrb P O)(v:a∈O)(A:b∈O)(B:c∈O)
  (h:cS P O a b)(m:cS P O a c)(n:b≠c):
  simplexC P O:=by
 have D:∀x∈O,∃y∈O,∃z∈O,cS P O x y∧cS P O x z∧y≠z:=by
  refine o.trans v _ ⟨b,A,c,B,h,m,n⟩ ?_
  rintro i x _ ⟨y,f,z,j,d,e,p⟩
  exact⟨_,o.step i f,_,o.step i j,d.ref o i,e.ref o i,(P.reflection i).injective.ne p⟩
 have s (x:M) (g:x∈O) (i:I) (k:P.reflection i x≠x):
   cS P O x (P.reflection i x):=by
  obtain⟨y,f,z,j,d,e,p⟩:=D x g
  by_contra n
  have l (w) (_hw:w∈O) (s:cS P O x w):
    P.reflection i x≠w∧P.reflection i w≠w:=by
   refine⟨λ h=>n (h.symm▸s),λ h=>?_⟩
   have t:=s.ref o i
   rw[h] at t
   exact n (s.trans t.sym o (o.step i g) k.symm)
  obtain⟨E,r⟩:=l y f d
  obtain⟨F,u⟩:=l z j e
  have G:P.reflection i y≠z:=by
   intro m
   have t:=d.ref o i
   rw[m] at t
   exact n (e.trans t.sym o (o.step i g) k.symm)
  have H:=d.sum o g f i k E r
  have J:=e.sum o g j i k F u
  have K:=(d.sym.trans e o j p).sum o f j i r G u
  exact(cF i).not.mp k (by linear_combination (H+J-K)/2)
 intro x g y f n
 have ht:∀t∈O,x=t∨cS P O x t:=by
  refine o.trans g (λ t=>x=t∨cS P O x t) (.inl rfl) ?_
  intro i t ht h
  by_cases d:P.reflection i t=t
  ·rwa[d]
  by_cases e:x=P.reflection i t
  ·exact .inl e
  right
  rcases h with rfl|h
  ·exact s _ ht _ d
  exact h.trans (s _ ht _ d) o (o.step i ht) e
 exact(ht y f).resolve_left n
lemma cS.kind[P.IsRootSystem](h:cS P O a b)(o:COrb P O)
  (e:a∈O)(f:b∈O):simplexC P O∨axesC P O:=by
 by_cases n:simplexC P O
 ·exact .inl n
 have k:a+b=0:=by
  apply cf (P:=P)
  intro i
  by_cases d:P.reflection i a=a
  ·have y:=h.ref o i
   rw[d] at y
   have g:=not_not.mp (λ l=>n (cS.all o e f (o.step i f) h y l))
   rw[mA,d,<-g]
  by_cases y:P.reflection i a=b
  ·rw[mA,<-y,P.reflection_same,AC]
  have j:P.reflection i b≠b:=by
   intro g
   have t:=h.sym.ref o i
   rw[g] at t
   exact n (cS.all o f e (o.step i e) h.sym t (Ns d))
  exact(cF i).mpr (by rw[mA,h.sum o e f i d y j,aC])
 right
 have g:-a=b:=by rw[DO,k]
 unfold axesC
 refine o.trans e (λ t=>-t∈O∧cS P O t (-t)) (by rw[g];exact⟨f,h⟩) ?_
 intro i x _ d
 rw[<-MN]
 exact⟨o.step i d.1,d.2.ref o i⟩
end
section
variable[P.IsRootSystem][P.IsIrreducible]
omit [P.IsIrreducible] in
lemma COrb.zs(h:COrb P O):∑x∈h.fin.toFinset,x=0:=by
 apply cf (P:=P)
 intro i
 rw[mS]
 apply Finset.sum_bij' (λ x _=>P.reflection i x) (λ x _=>P.reflection i x)
 ·simpa using(show ∀x∈O,P.reflection i x∈O from λ _ u=>h.step i u)
 ·simpa using(show ∀x∈O,P.reflection i x∈O from λ _ u=>h.step i u)
 ·exact λ _ _=>P.reflection_same ..
 ·exact λ _ _=>P.reflection_same ..
 ·exact λ _ _=>rfl
omit [P.IsIrreducible] in
lemma COrb.VC(h:COrb P O)(n:O.ncard≤4)
  {d:M}(m:a∈O)(o:b∈O)(p:c∈O)(r:d∈O)
  (e:a≠b)(f:a≠c)(g:a≠d)(i:b≠c)(j:b≠d)(k:c≠d):
  O={a,b,c,d}∧a+b=-(c+d):=by
 classical
 have l:{a,b,c,d}=O:=by
  refine Sl ?_ ?_ h.fin
  ·exact AD m (AD o (AD p (Aw.mpr r)))
  rw[Aq (by simp[e,f,g]),
   Aq (by simp[i,j]),Sp k]
  exact n
 have s:=h.zs
 rw[show h.fin.toFinset={a,b,c,d} by ext x;simp[<-l]] at s
 simp[e,f,g,i,j,k] at s
 exact⟨l.symm,by rw[Ez,AA];exact s⟩
lemma COrb.VE(h:COrb P O)(v:O.ncard≤4):
  ∃a∈O,∃b∈O,cS P O a b:=by
 by_contra! w
 have n (i) (x) (k:x∈O):P.reflection i x≠x:=by
  obtain⟨u,o,m⟩:=h.moved i
  intro f
  refine w u o _ (h.step i o) ⟨m.symm,i,rfl,?_⟩
  intro y g r p
  by_contra s
  have D:=(h.VC v o (h.step i o) g (h.step i g)
   m.symm r.symm (λ e=>p (by rw[e,P.reflection_same]))
   p.symm ((P.reflection i).injective.ne r.symm) (Ns s)).1
  rw[D] at k
  rcases k with rfl|rfl|rfl|k
  ·exact m f
  ·rw[P.reflection_same] at f;exact m f.symm
  ·exact s f
  ·rw[If] at k
   rw[k,P.reflection_same] at f
   exact s f.symm
 have A (x) (d:x∈O) (i:I):P.reflection i x=-x:=by
  let y:=P.reflection i x
  have g:=h.step i d
  have l:y≠x:=n i x d
  let U:=C ∙ (x+y)
  rw[Ez,AC]
  by_contra t
  have ht:U=⊤:=by
   apply Rr (P:=P)
   ·intro j
    change U≤U.comap (P.reflection j).toLinearMap
    apply(Cn ..).mpr
    change P.reflection j (x+y)∈U
    rw[mA]
    by_cases f:P.reflection j x=y
    ·rw[f,show P.reflection j y=x by rw[<-f,P.reflection_same],AC]
     exact Au _
    have E:=(h.VC v d g (h.step j d) (h.step j g) l.symm
     (n j x d).symm (λ e=>f (by rw[e,P.reflection_same]))
     (Ns f) (n j y g).symm ((P.reflection j).injective.ne l.symm)).2
    rw[<-nn.mpr E]
    exact U.neg_mem (Au _)
   exact(sI _).mpr ⟨_,Au _,t⟩
  have m:x∈U:=by rw[ht];trivial
  obtain⟨c,B⟩:=BW.mp m
  exact l (show P.reflection i x=x by
   conv_lhs=>rw[<-B,Ms,mA,show P.reflection i y=x from P.reflection_same ..]
   rw[AC];exact B)
 obtain⟨x,d⟩:=h.ne
 obtain⟨i,F⟩:∃i,P.reflection i x≠x:=not_forall.mp λ k=>h.nz (cf k▸d)
 refine w x d _ (h.step i d) ⟨F.symm,i,rfl,?_⟩
 intro z t r p
 have e:=h.trans d (λ y=>y=x∨y=-x) (.inl rfl)
  (λ j y g h=>by rw[A y g j];grind) z t
 rw[A x d i] at p
 tauto
end
section
variable[FI I]
structure FW(P:Rp I C M T)[FI I](S O:Set M):Prop where
 fin:S.Finite
 sat:Gy P S
 card:S.ncard≤8
 orb:COrb P O
 top:∀a∈O,cM P S a
 reach:∀A:Set M,O⊆A->
  (∀i:I,∀b∈S,b∈A->P.root i+b∈S->P.root i+b∈A)->S⊆A
 size:S⊆O->O.ncard=8
lemma FW.sub(h:FW P S O):O⊆S:=λ _ d=>(h.top _ d).1
lemma FW.le(h:FW P S O):O.ncard≤8:=
 (Sn h.sub h.fin).trans h.card
lemma FW.ol(h:FW P S O):(S \ O).ncard≤8-O.ncard:=
 (BP h.sub h.orb.fin).le.trans (Nat.sub_le_sub_right h.card _)
lemma FW.more[P.IsRootSystem][P.IsCrystallographic]
  (h:FW P S O)(f:¬S⊆O):
  ∃a∈O,∃i,∃n:ℕ,2≤n∧P.coroot' i a=n∧a-P.root i∈S \ O:=by
 by_contra g
 apply f
 apply h.reach O sR
 intro i u k v w
 by_contra z
 let j:=P.reflectionPerm i i
 have e:P.root j=-P.root i:=(P.root_reflectionPerm ..).trans (P.reflection_apply_self _)
 have ht:=(h.top _ v).step i w
 obtain⟨m,d⟩:=h.sat.int k j
 have l:=(Gj.root (P:=P) j).pos (P.ne_zero j)
 have o:=cD.VB u j d
 have p:0< m:=by
  have:0<(m:ℝ)*cD P (P.root j) (P.root j):=by rw[<-o,e,MN];linarith
  exact_mod_cast pos_of_mul_pos_left this l.le
 lift m to ℕ using p.le
 push_cast at d
 have r:2≤ m:=by
  by_contra! s
  have x:=h.orb.step j v
  rw[P.reflection_apply,d,e,show m=1 by omega,DP,one_smul,SA,AC] at x
  exact z x
 exact g ⟨u,v,j,m,r,d,by rw[e,SA,AC];exact⟨w,z⟩⟩
end
section
open Module LieModule LieAlgebra LieAlgebra.IsKilling
variable{L V:Type}[Lr L][Ac C L][FD C L]
 [Lk C L]{H:LS C L}[H.IsCartanSubalgebra]
 [AG V][Mo C V][Lm L V][LM C L V]
variable[Li C L V][FD C V][NO V]
lemma JP(h:Fr C V=8)
  (s:∀a∈supportC H V,∀v w:V,eV H a v->v≠0->eV H a w->∃c:C,c•v=w):
  (supportC H V).ncard=8:=by
 obtain⟨b,w,e,f⟩:=cB H V
 have g:Fi w:=by
  intro i j d
  have u:=s (w i) (f▸sS i)
  obtain⟨c,k⟩:=u _ _ (e i) (b.ne_zero i) (d.symm▸e j)
  by_contra n
  have ht:=Ca (b.coord j) k
  simp[Ns n] at ht
 rw[<-f,Bm g,nF,h]
lemma S0(h:Fr C V=8)
  (f:∃a∈supportC H V,a≠0):
  ∃O,FW (Ls H) (supportC H V) O:=by
 obtain⟨u,k,n⟩:=f
 obtain⟨g,p⟩:=cc H V
 have s:=LY H V
 obtain⟨a,e,r⟩:=B2 _ (λ x=>cD (Ls H) x x) g ⟨u,k⟩
 have m:cM (Ls H) (supportC H V) a:=⟨e,r⟩
 obtain⟨O,_,l,o⟩:=oc g s e (m.nz s k n)
 have i:=o.max l m s
 exact⟨O,g,s,p.trans_eq h,o,i,
  λ A e f _ t=>SQ m (·∈A) (e l) f _ t,
  λ d=>by
   rw[show O=supportC H V from sA (λ _ j=>(i _ j).1) d]
   exact JP h (λ x j _ _=>Hm (i x (d j)))⟩
end
section
variable[FI I][P.IsRootSystem][P.IsCrystallographic]
omit [P.IsRootSystem] [P.IsCrystallographic] in
lemma FW.VF(h:FW P S O)(n:ℕ)(i)
  (u:M)(e:u∈(λ x=>n•x) '' (S \ O)):
  P.reflection i u∈(λ x=>n•x) '' (S \ O):=by
 obtain⟨v,d,rfl⟩:=e
 exact⟨_,⟨h.sat.ref d.1 i,λ f=>d.2 (by simpa[P.reflection_same] using h.orb.step i f)⟩,
  (mN (P.reflection i) n v).symm⟩
lemma FW.VG(h:FW P S O)(E:simplexC P O)
  (q:4≤O.ncard):S⊆O:=by
 by_contra N
 obtain⟨a,o,i,n,Q,v,R⟩:=h.more N
 let b:=P.reflection i a
 have w:b∈O:=h.orb.step i o
 have l:b≠a:=(cF _).not.mpr (by rw[v,E4];omega)
 let W:=(λ x=>n•x) '' (S \ O)
 let m:=n-1
 have J:m≠0:=by unfold m;omega
 have K:m•a+b∈W:=by
  refine⟨_,R,?_⟩
  dsimp only[b]
  rw[P.reflection_apply,v,nN,BZ]
  conv_lhs=>lhs;rw[show n=m+1 by unfold m;omega,aS,one_smul]
  abel
 let f (x:M):=m•a+x
 let g (x:M):=m•x+b
 let A:=O \ {a}
 let B:=O \ {a,b}
 have U:f '' A⊆W:=by
  rintro _ ⟨x,d,rfl⟩
  by_cases p:b=x
  ·rwa[<-p]
  obtain⟨_,j,r,s⟩:=E b w x d.1 p
  have k:=h.VF n j _ K
  rw[mA,mN,r,s _ o l.symm (Ns (show x≠a from d.2))] at k
  exact k
 have V:g '' B⊆W:=by
  rintro _ ⟨x,d,rfl⟩
  obtain⟨_,j,r,s⟩:=E a o x d.1 (by have:=d.2;simp at this;tauto)
  have k:=h.VF n j _ K
  rw[mA,mN,r,s _ w l (by have:=d.2;simp at this;tauto)] at k
  exact k
 have p (x) (d:x∈A):cD P a x=cD P a b:=by
  by_cases z:x=b
  ·rw[z]
  obtain⟨_,j,r,s⟩:=E x d.1 b w z
  simpa only[r,s _ o (Ns (show x≠a from d.2)) l.symm] using
   (cD.inv (P:=P) j a x).symm
 have X:Di (f '' A) (g '' B):=by
  rw[Ar]
  rintro _ ⟨x,d,rfl⟩ ⟨y,L,F⟩
  have ht:=Ca (cD P a) F
  simp only[f,g,mA,mN,NM,p _ d,p y
   ⟨L.1,λ Y=>L.2 (Oi Y)⟩,add_left_inj] at ht
  have t:=Av (show(m:ℝ)≠0 by exact_mod_cast J) ht
  have Z:=(Gj.root (P:=P) i).pos (P.ne_zero i)
  have z:=cD.VB a i (n:=n) (by push_cast;exact v)
  simp only[b,P.reflection_apply,v,nN,MS,mN,NM] at t
  push_cast at z
  have u:=mul_pos (show(0:ℝ)<n by exact_mod_cast (by omega:0<n)) Z
  have D:=MZ.mp (sub_eq_self.mp t)
  rcases D with D|D
  ·rw[D,zero_mul] at u;exact(lt_irrefl _ u)
  linarith
 have ht:=Sn (C2 U V)
  ((h.fin.sdiff).image (λ x=>n•x))
 have G:Fi f:=λ _ _ e=>BN e
 have H:Fi g:=by
  intro x y e
  apply Ie M (show(m:C)≠0 by exact_mod_cast J)
  simpa only[nN] using(show m•x=m•y from ac e)
 rw[sE X ((h.orb.fin.sdiff).image _) ((h.orb.fin.sdiff).image _),
  Si _ G,Si _ H,
  BP (show{a}⊆O by simp[o]),
  BP (show{a,b}⊆O from AD o (Aw.mpr w)),
  Ag,Sp l.symm] at ht
 have hw:=ht.trans ((Cv (h.fin.sdiff)).trans h.ol)
 omega
end
section
def wide(P:Rp I C M T):=∀U,COrb P U->4≤U.ncard
lemma COrb.link(h:COrb P O)(e:a∈O)(l:2<O.ncard):
  ∃i,P.reflection i a≠a∧P.reflection i a≠-a:=by
 by_contra! n
 have f:O⊆{a,-a}:=by
  intro x g
  refine h.trans e (·∈({a,-a}:Set M)) (Do ..) ?_ _ g
  intro i b _ d
  have j:P.reflection i a=a∨P.reflection i a=-a:=or_iff_not_imp_left.mpr (n i)
  simp only[AT,If] at d ⊢
  rcases d with rfl|rfl
  ·exact j
  rw[MN]
  grind
 exact l.not_ge ((Sn f).trans (by simpa using Ak a ({-a}:Set M)))
lemma IW{i:I}(e:Gj P a)(f:P.reflection i a≠a):
  ∃j,P.reflection j=P.reflection i∧∃n:ℕ,1≤n∧P.coroot' j a=n:=by
 obtain⟨m,d⟩:=e i
 have g:m≠0:=λ h=>f ((cF i).mpr (by rw[d,h,Int.cast_zero]))
 by_cases ht:0< m
 ·exact⟨i,rfl,m.toNat,by omega,by rw[d,<-Ct,iN ht.le]⟩
 refine⟨P.reflectionPerm i i,?_,(-m).toNat,by omega,?_⟩
 ·rw[P.reflection_reflectionPerm]
  apply Et
  intro x
  rw[LA,LA,P.reflection_same]
 rw[Rc,P.coroot_reflectionPerm,P.coreflection_apply_self,MN,Am,
  <-Ct,iN (by omega:0≤-m),CP,<-d]
variable[FI I]
lemma FW.oU(h:FW P S O)(w:wide P)(d:a∈S \ O)
  (n:a≠0):COrb P (S \ O):=by
 obtain⟨U,u,x,o⟩:=oc h.fin h.sat d.1 n
 have f:=(o.disj h.orb).resolve_left (λ e=>d.2 (e▸x))
 have s:U⊆S \ O:=Set.subset_sdiff.mpr ⟨u,f⟩
 have e:U=S \ O:=Sl s
  (h.ol.trans (by have:=w _ o;have:=w _ h.orb;omega)) h.fin.sdiff
 rwa[<-e]
lemma FW.inter[P.IsRootSystem][P.IsCrystallographic]
  (h:FW P S O)(d:a∈O){i:I}{n:ℕ}(g:P.coroot' i a=n)(l:2≤n):
  a-P.root i∈S \ O:=by
 obtain⟨m,e,k⟩:=h.sat _ (h.sub d) i
 have u:(n:ℤ)=m:=by exact_mod_cast g.symm.trans e
 have f:=k 1 (Oi (by omega))
 rw[DQ,one_smul] at f
 refine⟨f,λ x=>?_⟩
 have j:=(h.top _ x).2 _ (h.sub d)
 rw[MS,cD.sym (_-_) a,cD.sym (_-_) _,MS,MS,cD.sym (P.root i) a] at j
 have p:=(Gj.root (P:=P) i).pos (P.ne_zero i)
 have o:=cD.VB a i e
 have ht:(2:ℝ)≤ m:=by exact_mod_cast (by omega:2≤ m)
 nlinarith
end
section
variable[P.IsCrystallographic]
def GA(P:Rp I C M T)(O:Set M)(a:M)(j:I):=
 P.reflection j a=-a∧∀b∈O,b≠a->b≠-a->P.reflection j b=b
omit [P.IsCrystallographic] in
lemma axesC.get(h:axesC P O)(d:a∈O)(ht:Gj P a):
  ∃j,GA P O a j∧∃m:ℕ,1≤ m∧P.coroot' j a=m:=by
 obtain⟨_,n,i,e,f⟩:=h _ d
 obtain⟨j,g,p⟩:=IW ht (e.trans_ne n.symm)
 exact⟨j,by rw[GA,g];exact⟨e,f⟩,p⟩
lemma GA.off{i j:I}(h:GA P O a j)(o:COrb P O)
  {m n:ℕ}(d:P.coroot' j a=m)(f:P.coroot' i a=n)
  (g:a∈O)(k:P.reflection i a≠a)(l:P.reflection i a≠-a):
  n∣m:=by
 have e:=(cF j).mp (h.2 _ (o.step i g) k l)
 rw[P.reflection_apply,MS,Ms,SM,d,f,Sz] at e
 obtain⟨z,p⟩:=Gj.root (P:=P) i j
 rw[p] at e
 exact BH.mp ⟨z,by exact_mod_cast e⟩
lemma GA.dv{i j:I}(h:GA P O a j)
  {m n:ℕ}(f:P.coroot' j a=m)(d:P.coroot' i a=n):
  m∣2*n:=by
 obtain⟨z,g⟩:=Gj.root (P:=P) j i
 have e:=Ca (P.coroot' i) h.1
 rw[P.reflection_apply,MS,Ms,SM,f,d,g,MN,d] at e
 exact BH.mp ⟨z,by exact_mod_cast
  (show(2:C)*n=(m:C)*z by linear_combination e)⟩
lemma GA.diam{i j:I}(_h:GA P O a j)
  {m n:ℕ}(d:P.coroot' j a=m)(e:P.coroot' i a=n)
  (f:P.reflection i a=-a):n∣2*m:=by
 exact GA.dv (P:=P) (O:=(∅:Set M)) ⟨f,by simp⟩ e d
omit [P.IsCrystallographic] in
lemma GA.eig{j:I}(h:GA P O a j)(f:b∈O):
  P.reflection j b=b∨P.reflection j b=-b:=by
 by_cases d:b=a
 ·exact .inr (by rw[d,h.1])
 by_cases e:b=-a
 ·exact .inr (by rw[e,MN,h.1])
 exact .inl (h.2 _ f d e)
omit [P.IsCrystallographic] in
lemma L2{j:I}(e:P.reflection j a=-a)
  (m:P.coroot' j a=2):a=P.root j:=by
 rw[P.reflection_apply,m,Ts] at e
 exact Ie M (by norm_num:(2:C)≠0)
  (by change(2:C)•a=(2:C)•P.root j;rw[Ts,Ts];exact eq_sub_iff_add_eq.mp (by simpa[sN] using sub_eq_iff_eq_add'.mp e))
end
section
variable[FI I][P.IsCrystallographic][P.IsRootSystem]
omit [FI I] [P.IsCrystallographic] [P.IsRootSystem] in
lemma IY{i:I}{n:ℕ}(e:P.coroot' i a=n):
  (n:C)•(a-P.root i)=((n:C)-1)•a+P.reflection i a:=by
 rw[P.reflection_apply,e,AJ,one_smul,BZ]
 abel
lemma GA.oU{j:I}(k:GA P O a j)
  (h:FW P S O)(w:wide P)(l:a∈O){m:ℕ}
  (n:P.coroot' j a=m)(p:2≤ m)(z:0∉S):
  ∀u∈S \ O,P.reflection j u=u∨P.reflection j u=-u:=by
 have y:=h.inter l n p
 have r:=h.oU w y (λ e=>z (e▸y.1))
 have s:∀u∈S \ O,∃v∈O,(m:C)•u=((m:C)-2)•v:=by
  refine r.trans y _ ⟨a,l,?_⟩ ?_
  ·rw[IY n,k.1,AJ,AJ,one_smul,Ts]
   abel
  rintro i u _ ⟨v,d,e⟩
  exact⟨_,h.orb.step i d,by rw[<-Ms,e,Ms]⟩
 intro u t
 obtain⟨v,d,e⟩:=s u t
 have f:=Ca (P.reflection j) e
 rw[Ms,Ms] at f
 have o:(m:C)≠0:=by exact_mod_cast (by omega:m≠0)
 rcases k.eig d with g|g
 ·exact .inl (Ie M o (by change(m:C)•P.reflection j u=(m:C)•u;rw[f,g,e]))
 exact .inr (Ie M o (by change(m:C)•P.reflection j u=(m:C)•-u;rw[f,g,SN,SN,e]))
lemma FW.az(h:FW P S O)(x:wide P)(s:axesC P O)
  (t:¬S⊆O):(0:M)∈S:=by
 by_contra z
 obtain⟨a,e,k,r,E,p,F⟩:=h.more t
 obtain⟨j,g,m,G,d⟩:=s.get e (h.sat.int (h.sub e))
 have y:2≤ m:=by
  by_cases v:P.reflection k a=-a
  ·have ht:=Nd (show 0<2*m by omega) (g.diam d p v)
   by_contra! A
   have:a=P.root k:=L2 v (by rw[p,show r=2 by omega];norm_num)
   exact z (by simpa[this] using F.1)
  have t:P.reflection k a≠a:=(cF _).not.mpr (by rw[p,E4];omega)
  exact E.trans (Nd G (g.off h.orb d p e t v))
 have H:m≠2:=λ A=>z (by
  have ht:=L2 g.1 (by rw[d,A];norm_num)
  simpa[ht] using(h.inter e d y).1)
 obtain⟨l,w,B⟩:=h.orb.link e (by have:=x _ h.orb;omega)
 obtain⟨i,D,n,K,f⟩:=IW (h.sat.int (h.sub e)) w
 have q:2≤n:=by
  have:=Nd (show 0<2*n by omega) (g.dv d f)
  omega
 have J:=g.2 _ (h.orb.step i e) (by rwa[D]) (by rwa[D])
 have o:=Ca (P.reflection j) (IY f)
 rw[Ms,mA,Ms,g.1,J] at o
 rcases g.oU h x e d y z _ (h.inter e f q) with u|u
 ·rw[u,IY f,add_left_inj] at o
  exact(s _ e).2.1 (Ie M (sZ.mpr
   (show(n:C)≠1 by exact_mod_cast (by omega:n≠1))) o)
 rw[u,SN,IY f,Na,SN,add_right_inj] at o
 exact(s _ (h.orb.step i e)).2.1 o.symm
end
section
variable[FI I]
lemma FW.zsmall(h:FW P S O)(w:wide P)(z:0∈S):
  ∀x∈S,x≠0->x∈O:=by
 intro x d e
 by_contra n
 exact(h.oU w ⟨d,n⟩ e).nz ⟨z,h.orb.nz⟩
lemma FW.roots(h:FW P S O)(w:wide P)(z:0∈S):
  O⊆Sr P.root:=by
 suffices d:∃a∈O,a∈Sr P.root by
  obtain⟨a,e,f⟩:=d
  intro b g
  refine h.orb.trans e (·∈Sr P.root) f ?_ b g
  rintro i _ _ ⟨j,rfl⟩
  exact⟨_,P.root_reflectionPerm i j⟩
 by_contra d
 suffices S⊆O from h.orb.nz (this z)
 apply h.reach O sR
 intro i x _ k l
 apply h.zsmall w z _ l
 intro ht
 exact d ⟨x,k,P.reflectionPerm i i,by
  rw[P.root_reflectionPerm,P.reflection_apply_self];exact(eR ht).symm⟩
omit [FI I] in
lemma cn(h:COrb P O)(r:O⊆Sr P.root)(d:a∈O):-a∈O:=by
 obtain⟨i,rfl⟩:=r d
 rw[<-P.reflection_apply_self]
 exact h.step i d
end
end
section
open Module LieModule LieAlgebra LieAlgebra.IsKilling
variable{L V:Type}[Lr L][Ac C L][FD C L]
 [Lk C L]{H:LS C L}[H.IsCartanSubalgebra]
 [AG V][Mo C V][Lm L V][LM C L V]
lemma RL{i:H.root}{e x:L}(b:eV H ((Ls H).root i) e)(d:e≠0)
  (f:eV H ((Ls H).root i) x):∃c:C,c•e=x:=by
 have a (u:L) (h:eV H ((Ls H).root i) u):u∈rootSpace H i.val:=
  D7 L _ ((Ew _ _).mpr h)
 have n:(⟨e,a e b⟩:rootSpace H i.val)≠0:=λ h=>d (Ca Sv h)
 obtain⟨c,g⟩:=(fN _ n).mp
  (finrank_rootSpace_eq_one i.val (Bd i)) ⟨x,a x f⟩
 exact⟨c,Ca Sv g⟩
lemma JQ(i:H.root):
  ∃e:L,e≠0∧eV H ((Ls H).root i) e:=by
 obtain⟨e,_,ht,a,_⟩:=cT i
 exact⟨e,ht.e_ne_zero,a⟩
end
section
open Module LieModule LieAlgebra LieAlgebra.IsKilling
variable{L V:Type}[Lr L][Ac C L][FD C L]
 [Lk C L]{H:LS C L}[H.IsCartanSubalgebra]
 [AG V][Mo C V][Lm L V][LM C L V]
open Submodule
lemma Hx{V:Type}[AG V][Mo C V]{S:Set V}
  (s:S.Finite):Fr C (Al C S)≤S.ncard:=by
 let:=s.fintype
 rw[<-NE,NC,<-EG]
 exact D0 S
end
section
open Module Submodule
variable{I M T:Type}[AG M][Mo C M][AG T][Mo C T]
 {P:Rp I C M T}{S:Set M}
variable{O:Set M}{a b c:M}
section
lemma I0{X:Type}{U:Set X}(j:U.Finite)
  (f:X->X)(i:Cj f)(m:sT f U U)
  (n:∀x∈U,f x≠x):Even U.ncard:=by
 classical
 let:=E5 (WellOrderingRel (α:=X))
 let B:={x∈U|x<f x}
 have g:B.Finite:=j.subset λ _ h=>h.1
 have k:U=B∪f '' B:=by
  ext x
  refine⟨λ h=>?_,?_⟩
  ·rcases (n x h).lt_or_gt with lt|gt
   ·exact .inr ⟨_,⟨m h,by rw[i];exact lt⟩,i x⟩
   exact .inl ⟨h,gt⟩
  rintro(d|⟨y,e,rfl⟩)
  ·exact d.1
  exact m e.1
 have l:Di B (f '' B):=by
  rw[Ar]
  rintro _ ⟨_,d⟩ ⟨y,e,rfl⟩
  rw[i] at d
  exact e.2.not_ge d.le
 rw[k,sE l g (g.image f),Si _ i.injective]
 exact⟨_,rfl⟩
lemma cN(d:a≠0):-a≠a:=by
 intro h
 exact smul_ne_zero (by norm_num:(2:C)≠0) d
  (by rw[Ts];exact DO.mp h)
lemma FW.zero_le[FI I](h:FW P S O)(w:wide P)(z:0∈S):
  O.ncard≤6:=by
 have f:=I0 h.orb.fin Ng Nn (λ _ d=>cn h.orb (h.roots w z) d)
  (λ a d=>cN λ e=>h.orb.nz (e▸d))
 have l:=(Set.ncard_lt_ncard (Set.ssubset_iff_of_subset h.sub|>.mpr ⟨_,z,h.orb.nz⟩) h.fin).trans_le h.card
 obtain⟨k,g⟩:=f
 omega
lemma FW.ao[FI I][P.IsCrystallographic][P.IsRootSystem]
  (h:FW P S O)(d:∀b∈S,b≠0->b∈O){i:I}
  (e:a∈O)(f:a≠P.root i){n:ℕ}(g:P.coroot' i a=n):n≤1:=by
 by_contra! z
 have u:=h.inter e g z
 exact u.2 (d _ u.1 (sZ.mpr f))
lemma COrb.VH(o:COrb P O)[P.IsIrreducible]{i:I}(d:P.root i∉O):
  ∀a∈O,∃j,P.root j∉O∧P.reflection j a≠a:=by
 obtain⟨b,e,f⟩:=o.moved i
 refine o.trans e _ ⟨i,d,f⟩ ?_
 rintro k a l ⟨j,g,n⟩
 refine⟨P.reflectionPerm k j,λ ht=>g ?_,?_⟩
 ·rw[P.root_reflectionPerm] at ht
  simpa only[P.reflection_same] using o.step k ht
 rw[P.reflection_reflectionPerm,LA,LA,P.reflection_same]
 exact(P.reflection k).injective.ne n
end
section
lemma S1[P.IsReduced]{i j}
  (e:P.reflection i (P.root j)=-P.root j):
  P.root i=P.root j∨P.root i=-P.root j:=by
 apply Rn
 rw[Bu,not_forall]
 refine⟨-P.coroot' i (P.root j),?_⟩
 rw[not_forall]
 refine⟨2,?_⟩
 rw[P.reflection_apply] at e
 push Not
 refine⟨?_,λ _=>by norm_num⟩
 rw[ns,Ts,<-AA,AC (-_),<-sN,e,nc]
lemma S2[P.IsReduced](o:COrb P O)(r:O⊆Sr P.root)
  {i:I}(f:P.root i∉O){j:I}(e:P.reflection j=P.reflection i):
  P.root j∉O∧∀a∈O,P.reflection j a≠-a:=by
 have ht (l:I) (g:P.root l∈O):P.reflection i (P.root l)≠-P.root l:=by
  intro h
  apply f
  rcases S1 h with x|x
  ·rwa[x]
  rw[x];exact cn o r g
 refine⟨λ h=>ht j h (by rw[<-e,P.reflection_apply_self]),?_⟩
 intro a d
 obtain⟨l,rfl⟩:=r d
 rw[e]
 exact ht l d
end
end
section
open Module LieModule LieAlgebra LieAlgebra.IsKilling
variable{L V:Type}[Lr L][Ac C L][FD C L]
 [Lk C L]{H:LS C L}[H.IsCartanSubalgebra]
 [AG V][Mo C V][Lm L V][LM C L V]
def Kc(H:LS C L)(a:Md C H)(u:V):=
 ∀x:L,eV H a x->⁅x,u⁆=0
omit [FD C L] [Lk C L] in
lemma L3[FD C V]{h e f:L}(ht:BC h e f)
  {v:V}(b:v≠0)(c:⁅h,v⁆=v):⁅f,v⁆≠0:=by
 intro a
 have p:ht.symm.HasPrimitiveVectorWith v (-1:C):=
  ⟨b,by rw[NL,c,nS],a⟩
 obtain⟨n,a⟩:=p.exists_nat
 have:(-1:ℤ)=n:=by exact_mod_cast a
 omega
variable{a:Md C H}{u:V}
lemma Ko(b:a∈Sr (Ls H).root){x:L}
  (e:eV H a x)(n:x≠0)(d:⁅x,u⁆=0):Kc H a u:=by
 obtain⟨i,rfl⟩:=b
 intro y f
 obtain⟨c,rfl⟩:=RL e n f
 rw[smul_lie,d,SZ]
lemma kN[FD C V](b:eV H 0 u)(c:u≠0)
  (d:a∈Sr (Ls H).root)(k:Kc H a u):
  Kc H (-a) u:=by
 obtain⟨i,rfl⟩:=d
 obtain⟨e,f,ht,g,j⟩:=cT i
 have p:ht.HasPrimitiveVectorWith u (0:C):=⟨c,b _,k _ g⟩
 apply Ko ((Ls H).neg_root_mem i) j ht.f_ne_zero
 simpa using p.pow_toEnd_f_eq_zero_of_eq_nat (n:=0) (by simp)
lemma kS{b r:Md C H}{t e f:L}
  (c:a∈Sr (Ls H).root)(d:b∈Sr (Ls H).root)
  (ht:BC t e f)(g:eV H r f)(j:r+a=b)
  (h:∀x:L,eV H a x->⁅t,x⁆=x)(k:Kc H a u)
  (l:⁅f,u⁆=0):Kc H b u:=by
 obtain⟨i,rfl⟩:=c
 obtain⟨x,n,y⟩:=JQ i
 apply Ko d (j▸Ga g y) (L3 ht n (h x y))
 rw[lie_lie,l,k _ y,Lz,Lz,B4]
variable{O:Set (Md C H)}
lemma kP(F:eV H 0 u)
  (h:FW (Ls H) (supportC H V) O)
  (w:wide (Ls H))(z:0∈supportC H V)(d:a∈O)
  (i:H.root)(G:(Ls H).root i∉O)(s:(Ls H).reflection i a≠a):
  ∃b∈O,b≠a∧b≠-a∧(Kc H a u↔Kc H b u):=by
 let P:=Ls H
 obtain⟨j,B,n,K,o⟩:=IW (h.sat.int (h.sub d)) s
 obtain⟨g,t⟩:=S2 h.orb (h.roots w z) G B
 have M:=h.ao (h.zsmall w z) d (λ e=>g (e▸d)) o
 rw[show n=1 by omega,DP] at o
 let b:=P.reflection j a
 have v:b∈O:=h.orb.step j d
 have k:b=a-P.root j:=by rw[show b=_ from P.reflection_apply j a,o,one_smul]
 have y:P.coroot' j b=-1:=by
  rw[k,MS,o,P.root_coroot'_eq_pairing,P.pairing_same]
  norm_num
 refine⟨b,v,by dsimp[b,P];rwa[B],t _ d,?_⟩
 obtain⟨e,f,ht,p,D⟩:=cT j
 have E (c) (I:c∉O) (J:c≠0):Kc H c u:=by
  intro x l
  by_contra A
  apply I
  exact h.zsmall w z c ⟨_,A,by simpa using Ga l F⟩ J
 have r:=h.roots w z
 constructor
 ·intro m
  refine kS (r d) (r v) ht D (by rw[k,sub_eq_neg_add]) ?_ m
   (E _ (λ l=>g (by simpa only[Nn] using cn h.orb r l)) (nZ.mpr (P.ne_zero j)) _ D)
  intro x l
  rw[l,show a (P.coroot j)=1 from o,one_smul]
 intro m
 refine kS (r v) (r d) ht.symm p (by rw[k];abel) ?_ m
  (E _ g (P.ne_zero j) _ p)
 intro x l
 rw[NL,l,show b (P.coroot j)=-1 from y,nS,Nn]
end
section
open Module Submodule
variable{I M T:Type}[AG M][Mo C M][AG T][Mo C T]
 {P:Rp I C M T}{S:Set M}
variable{O:Set M}{a b c:M}
lemma te{A:Set M}(f:A.Finite)(i:0∉A)
  (s:∀x∈A,-x∈A)(d:a∈A)(j:b∈A)
  (k:b≠a)(l:b≠-a):4≤A.ncard:=by
 have g (x) (m:x∈A):-x≠x:=cN (λ e=>i (e▸m))
 obtain⟨n,o⟩:=I0 f Ng Nn (λ _ h=>s _ h) g
 have ht:=(E6 f).mpr ⟨a,d,-a,s _ d,b,j,
  (g a d).symm,k.symm,l.symm⟩
 omega
lemma S3(h:COrb P O)(G:O.ncard≤6)
  (r:O⊆Sr P.root)(p:M->Prop)(n:∀x∈O,p x->p (-x))
  (o:∀x∈O,∃y∈O,y≠x∧y≠-x∧(p x↔p y))
  (s:a∈O)(e:p a)(b:M)(t:b∈O):p b:=by
 by_contra g
 let A:={x∈O|p x}
 let B:={x∈O|¬p x}
 have i:A.Finite:=h.fin.subset λ _ h=>h.1
 have j:B.Finite:=h.fin.subset λ _ h=>h.1
 have u:Di A B:=Ar.mpr λ _ h f=>f.2 h.2
 have ht:=Sn (show A∪B⊆O from C2
  (λ _ h=>h.1) (λ _ h=>h.1)) h.fin
 rw[sE u i j] at ht
 obtain⟨x,v,w,z,k⟩:=o _ s
 obtain⟨y,D,E,F,l⟩:=o _ t
 have H:=te i (λ m=>h.nz m.1)
  (λ _ d=>⟨cn h r d.1,n _ d.1 d.2⟩) ⟨s,e⟩ ⟨v,k.mp e⟩ w z
 have J:=te j (λ m=>h.nz m.1)
  (λ _ d=>⟨cn h r d.1,λ ht=>d.2 (by
   simpa only[Nn] using n _ (cn h r d.1) ht)⟩)
  ⟨t,g⟩ ⟨D,l.not.mp g⟩ E F
 omega
end
section
open Module LieModule LieAlgebra LieAlgebra.IsKilling
variable{L V:Type}[Lr L][Ac C L][FD C L]
 [Lk C L]{H:LS C L}[H.IsCartanSubalgebra]
 [AG V][Mo C V][Lm L V][LM C L V]
open Submodule
variable[Li C L V][FD C V][NO V]
 {O:Set (Md C H)}[Bp C L]
lemma zE(h:FW (Ls H) (supportC H V) O)
  (f:wide (Ls H))(z:0∈supportC H V)(F:Fr C V=8):
  Sr (Ls H).root⊆O:=by
 have:(Ls H).IsIrreducible:=AY.mpr Ii
 rintro _ ⟨i,rfl⟩
 by_contra J
 obtain⟨a,o⟩:=h.orb.ne
 have r:=h.roots f z
 obtain⟨l,rfl⟩:=r o
 obtain⟨e,A,m⟩:=JQ l
 have inj {u:V} (p:eV H 0 u) (B:⁅e,u⁆=0):u=0:=by
  by_contra s
  have K:=Ko (r o) m A B
  have D:=S3 h.orb (h.zero_le f z) r (λ x=>Kc H x u)
   (λ _ d=>kN p s (r d))
   (λ x d=>by
    obtain⟨j,M,N⟩:=h.orb.VH J _ d
    exact kP p h f z d j M N) o K
  have d:∀y:L,⁅y,u⁆=0:=by
   apply JM (W:=⊥) H
   ·intro t
    change⁅t.val,u⁆=0
    rw[p,Ai,Zs]
   intro j y G
   change⁅y,u⁆=0
   by_contra I
   exact I (D _ (h.zsmall f z _ ⟨_,I,by simpa using Ga G p⟩
    ((Ls H).ne_zero j)) _ G)
  have ht:C ∙ u=⊤:=by
   refine ci (L:=L) _ ?_ (Au u) s
   intro x v k
   obtain⟨c,rfl⟩:=BW.mp k
   rw[lie_smul,d,SZ];exact zero_mem _
  have E:=Hx (B5 u)
  rw[ht,FT,F,Ag] at E
  omega
 have S:(supportC H V).ncard=8:=by
  apply JP F
  intro b E v w k n g
  by_cases s:b=0
  case neg=>exact Hm (h.top _ (h.zsmall f z _ E s)) k n g
  subst b
  obtain⟨c,P⟩:=Hm (h.top _ o) (show eV H ((Ls H).root l) ⁅e,v⁆ by
   simpa using Ga m k) (λ R=>n (inj k R))
   (show eV H ((Ls H).root l) ⁅e,w⁆ by simpa using Ga m g)
  refine⟨c,Sz.mp (inj ?_ (by rw[lie_sub,lie_smul,P,ss]))⟩
  intro t
  rw[lie_sub,lie_smul,k t,g t,Ai,Zs,Zs,SZ,ss,Zs]
 have ht:=h.zero_le f z
 have m:supportC H V⊆insert 0 O:=λ x d=>
  or_iff_not_imp_left.mpr λ A=>h.zsmall f z x d A
 have T:=(Sn m (h.orb.fin.insert _)).trans (Ak _ _)
 omega
end
section
open Module Submodule
variable{I M T:Type}[AG M][Mo C M][AG T][Mo C T]
 {P:Rp I C M T}{S:Set M}
variable{O:Set M}{a b c:M}
section
variable[FI I][P.IsRootSystem][P.IsCrystallographic]
omit [P.IsRootSystem] [P.IsCrystallographic] in
lemma cM.eq{a b:M}(d:cM P S a)(e:cM P S b):
  cD P a a=cD P b b:=la (e.2 _ d.1) (d.2 _ e.1)
omit [P.IsCrystallographic] in
lemma tp(h:FW P S O)(d:a∈O)(e:b∈O)(l:c∈O)
  (j:a+b=-c){i:I}(f:P.root i=a):
  P.reflection i a=-a∧P.reflection i b=-c∧P.reflection i c=-b:=by
 have t:=(h.top a d).eq (h.top b e)
 have u:=(h.top c l).eq (h.top b e)
 have n:cD P (a+b) (a+b)=cD P c c:=by
  rw[j,MN,cD.sym,MN,Nn]
 rw[mA,cD.sym (_+_) a,cD.sym (_+_) b,mA,mA,cD.sym a b] at n
 obtain⟨m,k⟩:=h.sat.int (h.sub e) i
 have o:=cD.VB b i k
 rw[f] at o
 have p:cD P a a≠0:=((h.sat.int (h.sub d)).pos
  (λ r=>h.orb.nz (r▸d))).ne'
 have g:(m:ℝ)=-1:=mC p (by linarith)
 have s:P.reflection i b=-c:=by
  rw[P.reflection_apply,k,f,show m=-1 by exact_mod_cast g,
   CP,DQ,nS,SA,AC,j]
 exact⟨by rw[<-f,P.reflection_apply_self],s,
  by simpa using Ca Ng (show P.reflection i (-c)=b by rw[<-s,P.reflection_same])⟩
omit [P.IsCrystallographic] in
lemma tA(h:FW P S O)(l:a∈O)(m:b∈O)(n:c∈O)
  (o:a+b=-c){i:I}(d:P.root i=a∨P.root i=-a):
  sT (P.reflection i) {a-b,b-c,c-a} {a-b,b-c,c-a}:=by
 obtain⟨j,p,e⟩:∃j,P.reflection i=P.reflection j∧P.root j=a:=by
  rcases d with d|d
  ·exact⟨i,rfl,d⟩
  refine⟨P.reflectionPerm i i,?_,by rw[P.root_reflectionPerm,P.reflection_apply_self,d,Nn]⟩
  rw[P.reflection_reflectionPerm]
  apply Et
  intro x
  rw[LA,LA,P.reflection_same]
 obtain⟨f,g,k⟩:=tp h l m n o e
 rw[p]
 rintro _ (rfl|rfl|rfl)
 ·rw[MS,f,g,D4];exact oI (oI rfl)
 ·rw[MS,g,k,D4];exact oI (Oi rfl)
 rw[MS,k,f,D4];exact Oi rfl
lemma S4(h:FW P S O)(w:wide P)
  (r:0∈S)(g:a∈O)(j:b∈O)(k:c∈O)
  (d:a+b=-c)(t:a≠b)(B:b≠c)(D:c≠a)
  (f:Sr P.root⊆O):False:=by
 have u:=h.roots w r
 have ht (x) (l:x∈O):-x≠x:=cN (λ e=>h.orb.nz (e▸l))
 have H:a≠-b:=by
  intro m
  rw[m,nc] at d
  exact h.orb.nz (by simpa[<-d] using cn h.orb u k)
 have J:b≠-c:=by
  intro m
  subst b
  exact h.orb.nz ((add_eq_right.mp d)▸g)
 have K:c≠-a:=by
  intro m
  rw[m,Nn] at d
  exact h.orb.nz ((al.mp d)▸j)
 let U:=({a,b,c}:Set M)
 have v:U.Finite:=by unfold U;exact Sf _
 have E:Di U (Ng '' U):=by
  rw[Ar]
  simp only[U,Set.mem_image,AT,If]
  have:=ht a g
  have:=ht b j
  have:=ht c k
  grind
 have s:U⊆O:=AD g (AD j (Aw.mpr k))
 have n:U∪Ng '' U=O:=by
  refine Sl (C2 s ?_) ?_ h.orb.fin
  ·rintro _ ⟨x,l,rfl⟩
   exact cn h.orb u (s l)
  rw[sE E v (v.image _),Si _ nI,
   Ex.mpr ⟨a,b,c,t,D.symm,B,rfl⟩]
  exact h.zero_le w r
 let X:=({a-b,b-c,c-a}:Set M)
 have l:X.Finite:=by unfold X;exact Sf _
 have F (i):sT (P.reflection i) X X:=by
  have A:=f (sS i)
  rw[<-n] at A
  have L:P.root i=a∨P.root i=-a∨P.root i=b∨P.root i=-b∨P.root i=c∨P.root i=-c:=by
   simp only[U,Set.mem_union,AT,If,Set.mem_image] at A
   grind
  have o (x y z:M):({x,y,z}:Set M)={y,z,x}:=by ext;simp;tauto
  rcases (show(P.root i=a∨P.root i=-a)∨(P.root i=b∨P.root i=-b)∨
   (P.root i=c∨P.root i=-c) by tauto) with f|f|f
  ·exact tA h g j k d f
  ·unfold X;rw[o]
   exact tA h j k g (by rw[Ez,AC,<-AA,d,nc]) f
  unfold X;rw[o,o]
  exact tA h k g j (by rw[Ez,AA,d,aC]) f
 obtain⟨T,ht,_,G⟩:=JO l F (a:=a-b) (Oi rfl) (sZ.mpr t)
 have p:X.ncard≤3:=(Ak _ _).trans
  (B6 ((Ak _ _).trans (by simp)) _)
 exact(by decide:¬4≤3) ((w T G).trans ((Sn ht l).trans p))
end
section
variable[FI I][P.IsRootSystem][P.IsCrystallographic]
lemma S5(h:FW P S O)(w:wide P)
  (z:0∈S)(m:Sr P.root⊆O):False:=by
 obtain⟨a,f⟩:=h.orb.ne
 obtain⟨i,r,s⟩:=h.orb.link f (by have:=w _ h.orb;omega)
 obtain⟨j,o,n,v,g⟩:=IW (h.sat.int (h.sub f)) r
 have k:a≠P.root j:=λ e=>s (by rw[<-o,e,P.reflection_apply_self])
 have x:=h.ao (h.zsmall w z) f k g
 rw[show n=1 by omega,DP] at g
 have t:=h.orb.step j f
 have u:=cn h.orb (h.roots w z) f
 have p:P.reflection j a=a-P.root j:=by rw[P.reflection_apply,g,one_smul]
 have l:P.coroot' j (P.root j)=2:=P.coroot_root_two j
 refine S4 h w z (m (sS j)) t u
  (by rw[p,Nn];abel) (λ d=>?_) (by rwa[o]) (λ d=>?_) m
 ·replace d:=Ca (P.coroot' j) d
  rw[l,p,MS,g,l] at d
  norm_num at d
 replace d:=Ca (P.coroot' j) d
 rw[MN,g,l] at d
 norm_num at d
end
section
structure Min8(P:Rp I C M T)(O:Set M):Prop where
 orb:COrb P O
 card:O.ncard=8
 lab:∀i,∀a∈O,P.coroot' i a=0∨P.coroot' i a=1∨P.coroot' i a=-1
lemma FW.full[FI I][P.IsRootSystem][P.IsCrystallographic][P.IsIrreducible]
  (h:FW P S O)(w:wide P)(z:0∉S):S⊆O:=by
 by_contra d
 obtain⟨a,_,i,_,_,_,f⟩:=h.more d
 have o:=h.oU w f (λ e=>z (e▸f.1))
 obtain⟨x,g,y,j,k⟩:=h.orb.VE
  (by have:=(w _ o).trans h.ol;omega)
 rcases k.kind h.orb g j with s|s
 ·exact d (h.VG s (w _ h.orb))
 exact z (h.az w s d)
lemma FW.min[FI I][P.IsRootSystem][P.IsCrystallographic]
  (h:FW P S O)(f:S⊆O):Min8 P S:=by
 obtain rfl:=sA h.sub f
 refine⟨h.orb,h.size sR,λ i a d=>?_⟩
 obtain⟨n,e,s⟩:=h.sat a d i
 have j:n≤1:=by
  by_contra! g
  have x:=h.inter d (n:=n.toNat) (i:=i)
   (by rw[e,<-Ct,iN (by omega)]) (by omega)
  exact x.2 x.1
 have k:-1≤n:=by
  by_contra! g
  have v:P.coroot' i (P.reflection i a)=-n:=by
   rw[P.reflection_apply,MS,Ms,e,SM,P.root_coroot'_eq_pairing,P.pairing_same]
   ring
  have x:=h.inter (h.orb.step i d) (n:=(-n).toNat) (i:=i)
   (by rw[v,<-Ct,iN (by omega),CP]) (by omega)
  exact x.2 x.1
 rw[e]
 interval_cases n<;>simp
end
end
section
open Module LieModule LieAlgebra LieAlgebra.IsKilling
variable{L V:Type}[Lr L][Ac C L][FD C L]
 [Lk C L]{H:LS C L}[H.IsCartanSubalgebra]
 [AG V][Mo C V][Lm L V][LM C L V]
variable[Bp C L][Li C L V][FD C V][NO V]
lemma min_support(a:wide (Ls H))(e:Fr C V=8):
  Min8 (Ls H) (supportC H V):=by
 have:(Ls H).IsIrreducible:=AY.mpr Ii
 obtain⟨O,h⟩:=S0 (H:=H) e (by
  by_contra! x
  have s:=JP (H:=H) e (by
   intro b d v w g n a
   have m:cM (Ls H) (supportC H V) b:=⟨d,λ c f=>by
    rw[x c f,x b d]⟩
   exact Hm m g n a)
  have u:=(Set.ncard_le_one (cc H V).1).mpr λ b d c f=>(x b d).trans (x c f).symm
  omega)
 exact h.min (h.full a (λ z=>S5 h a z (zE h a z e)))
end
section
open Module Submodule
variable{I M T:Type}[AG M][Mo C M][AG T][Mo C T]
 {P:Rp I C M T}{S:Set M}
variable{O:Set M}{a b c:M}
section
variable{i j k:I}
def FG(P:Rp I C M T)(O:Set M)(i:I):=
 {x∈O|P.coroot' i x≠0}
lemma cL(P:Rp I C M T)(i j)(a):
  P.coroot' j (P.reflection i a)=P.coroot' j a-P.pairing i j*P.coroot' i a:=by
 rw[P.reflection_apply,MS,Ms,SM,mc,P.root_coroot'_eq_pairing]
lemma cs(P:Rp I C M T)(i)(a):
  P.coroot' i (P.reflection i a)=- P.coroot' i a:=by
 rw[cL,P.pairing_same];ring
lemma cz(P:Rp I C M T)(i j)(a)(h:P.pairing i j=0):
  P.coroot' j (P.reflection i a)=P.coroot' j a:=by rw[cL,h,zero_mul,B4]
lemma COrb.VI(h:COrb P O)(d:a∈FG P O i):
  P.reflection i a∈FG P O i:=
 ⟨h.step _ d.1,by rw[cs,nZ];exact d.2⟩
lemma COrb.ffin(h:COrb P O)(i:I):(FG P O i).Finite:=
 h.fin.subset λ _ x=>x.1
lemma COrb.VJ(h:COrb P O)(i j):
  (FG P O (P.reflectionPerm i j)).ncard=(FG P O j).ncard:=by
 have e:FG P O (P.reflectionPerm i j)=P.reflection i '' FG P O j:=by
  ext x
  constructor
  ·rintro⟨d,f⟩
   exact⟨_,⟨h.step i d,by rwa[P.coroot'_reflection]⟩,P.reflection_same ..⟩
  rintro⟨x,⟨d,f⟩,rfl⟩
  exact⟨h.step i d,by rwa[<-P.coroot'_reflection,P.reflection_same]⟩
 rw[e,Si _ (P.reflection i).injective]
lemma Min8.signed(h:Min8 P O)(d:a∈FG P O i):
  P.coroot' i a=1∨P.coroot' i a=-1:=(h.lab i _ d.1).resolve_left d.2
lemma Min8.VK(h:Min8 P O)(e:a∈O)
  (f:P.reflection i a≠a):∃j,P.reflection j=P.reflection i∧P.coroot' j a=1:=by
 rcases h.signed (i:=i) ⟨e,(cF _).not.mp f⟩ with d|d
 ·exact⟨i,rfl,d⟩
 refine⟨P.reflectionPerm i i,?_,by rw[<-P.coroot'_reflection,cs,d,Nn]⟩
 rw[P.reflection_reflectionPerm]
 apply Et
 intro x
 rw[LA,LA,P.reflection_same]
lemma Min8.orient(h:Min8 P O)(d:a∈O)
  (e:P.reflection i a≠a):a-P.reflection i a∈Sr P.root:=by
 obtain⟨j,f,x⟩:=h.VK d e
 exact⟨j,by rw[<-f,P.reflection_apply,x,one_smul,sc]⟩
lemma Min8.hit(h:Min8 P O)(f:a∈O)(g:b∈O)(d:a-b=P.root i):
  P.coroot' i a=1∧P.coroot' i b=-1∧P.reflection i a=b:=by
 have l:=Ca (P.coroot' i) d
 rw[MS,P.root_coroot'_eq_pairing,P.pairing_same] at l
 have e:P.coroot' i a=1∧P.coroot' i b=-1:=by
  have:=h.lab i _ f
  have:=h.lab i _ g
  grind
 exact⟨e.1,e.2,by rw[P.reflection_apply,e.1,one_smul,<-d,sc]⟩
end
section
variable{i j k:I}
lemma Min8.cut(h:Min8 P O)(x:a∈O)(m:P.coroot' i a=0)
  (n:P.coroot' i (P.reflection j a)≠0):(FG P O i).ncard≤4:=by
 let X:=FG P O i∩FG P O j
 let Y:=O \ FG P O i
 have p:a∈FG P O j:=
  ⟨x,λ g=>n (by rw[(cF _).mpr g,m])⟩
 have r:P.pairing j i=1∨P.pairing j i=-1:=by
  have B:=h.signed p
  have s:=h.signed (O:=O) (i:=i) ⟨h.orb.step j x,n⟩
  rw[cL,m] at s
  grind
 have g:P.pairing i j≠0:=(P.pairing_eq_zero_iff (i:=i) (j:=j)).not.mpr
  (by rcases r with x|x<;>rw[x]<;>norm_num)
 have y:sT (P.reflection j) X Y:=by
  rintro u ⟨d,v⟩
  refine⟨h.orb.step _ d.1,λ t=>t.2 ?_⟩
  have e:=h.signed d
  have w:=h.signed v
  have ht:=h.lab i _ (h.orb.step j d.1)
  rw[cL] at ht ⊢
  grind
 have z:FG P O i⊆X∪P.reflection i '' X:=by
  intro u d
  by_cases e:P.coroot' j u=0
  ·right
   exact⟨_,⟨h.orb.VI d,h.orb.step i d.1,by
    rw[cL,e,ZS];exact nZ.mpr (mz g d.2)⟩,P.reflection_same ..⟩
  exact .inl ⟨d,d.1,e⟩
 have o:X.Finite:=(h.orb.ffin i).inter_of_left _
 have l:=Set.ncard_le_ncard_of_injOn _ y (P.reflection j).injective.injOn h.orb.fin.sdiff
 have f:=(Sn z (o.union (o.image _))).trans (Set.ncard_union_le _ _)
 rw[Si _ (P.reflection i).injective] at f
 unfold Y at l
 rw[BP (show FG P O i⊆O from λ _ d=>d.1) (h.orb.ffin i),h.card] at l
 obtain⟨k,A⟩:=I0 (h.orb.ffin i) (P.reflection i) (P.reflection_same i)
  (λ _=>h.orb.VI) (λ u d=>(cF i).not.mpr d.2)
 omega
lemma Min8.feet[P.IsIrreducible](h:Min8 P O)(i:I):
  (∃a∈O,∃b∈O,cS P O a b)∨(FG P O i).ncard=4∨FG P O i=O:=by
 obtain⟨a,l,f⟩:=h.orb.moved i
 have d:a∈FG P O i:=⟨l,(cF i).not.mp f⟩
 by_cases g:FG P O i=O
 ·exact .inr (.inr g)
 have p:(FG P O i).ncard≤4:=by
  by_contra n
  apply g
  apply sA (λ _ e=>e.1)
  obtain⟨b,o,m⟩:=Set.exists_of_ssubset (show FG P O i ⊂ O from
   Set.ssubset_iff_subset_ne.mpr ⟨λ _ e=>e.1,g⟩)
  have:=h.orb.trans o (λ x=>P.coroot' i x=0)
   (not_not.mp λ e=>m ⟨o,e⟩)
   (λ j x f g=>not_not.mp λ z=>n (h.cut f g z)) a l
  exact(d.2 this).elim
 by_cases r:(FG P O i).ncard=4
 ·exact .inr (.inl r)
 obtain⟨k,w⟩:=I0 (h.orb.ffin i) (P.reflection i) (P.reflection_same i)
  (λ _=>h.orb.VI) (λ u e=>(cF i).not.mpr e.2)
 left
 refine⟨a,l,_,h.orb.step i l,f.symm,i,rfl,λ c s t v=>?_⟩
 by_contra n
 have ht:=(E6 (h.orb.ffin i)).mpr ⟨a,d,_,h.orb.VI d,c,
  ⟨s,(cF i).not.mp n⟩,f.symm,t.symm,v.symm⟩
 omega
end
section
variable{i j k:I}
def F8(P:Rp I C M T)(O:Set M):=
 COrb P O∧∀a∈O,-a∈O∧∃f:Md C M,f a≠0∧
  ∀x∈O,x≠a->x≠-a->f x=0
def FJ(P:Rp I C M T)(a b:M):=∃i,P.reflection i a=b
lemma FJ.sym(h:FJ P a b):FJ P b a:=by
 obtain⟨i,rfl⟩:=h
 exact⟨i,P.reflection_same ..⟩
lemma FJ.neg(h:FJ P a b):FJ P (-a) (-b):=by
 obtain⟨i,rfl⟩:=h
 exact⟨i,MN ..⟩
lemma FJ.ref(h:FJ P a b)(i:I):
  FJ P (P.reflection i a) (P.reflection i b):=by
 obtain⟨j,rfl⟩:=h
 exact⟨P.reflectionPerm i j,by rw[P.reflection_reflectionPerm,LA,
  LA,P.reflection_same]⟩
lemma F8.fixed(h:F8 P O)(g:a∈O)(l:b∈O)
  (o:P.reflection i a≠a)(p:b≠a)(n:b≠-a)
  (r:P.reflection i b≠a)(s:P.reflection i b≠-a):P.reflection i b=b:=by
 obtain⟨_,f,m,z⟩:=h.2 _ g
 have d:f (P.root i)≠0:=by
  intro t
  have u:f (P.reflection i a)=f a:=by
   rw[P.reflection_apply,MS,Ms,t,SZ,B4]
  by_cases e:P.reflection i a=-a
  ·rw[e,MN] at u
   exact m (by linear_combination -u/2)
  exact m (u.symm.trans (z _ (h.1.step i g) o e))
 have u:=z _ (h.1.step i l) r s
 rw[P.reflection_apply,MS,Ms,z b l p n,ZS,B3,sz] at u
 exact(cF i).mpr (u.resolve_right d)
lemma F8.still(h:F8 P O)(d:a∈O)(f:b∈O)
  (g:P.reflection i a≠a)(l:b≠a)(n:b≠-a)
  (m:b≠P.reflection i a)(o:b≠-P.reflection i a):
  P.reflection i b=b:=by
 refine h.fixed d f g l n (λ e=>m ?_) (λ e=>o ?_)
 ·rw[<-e,P.reflection_same]
 exact(P.reflection i).injective (by rw[MN,P.reflection_same,e])
lemma F8.join(h:F8 P O)(g:a∈O)(l:b∈O)
  (e:FJ P a b)(f:FJ P b c)
  (m:b≠a)(n:b≠-a)(o:c≠a)(p:c≠-a):FJ P a c:=by
 obtain⟨i,rfl⟩:=f
 by_cases d:P.reflection i b=b
 ·rwa[d]
 have x:=h.still l g d m.symm (λ d=>n (nn.mp d.symm))
  o.symm (λ d=>p (nn.mp d.symm))
 simpa only[x] using e.ref i
lemma F8.common(h:F8 P O)(d:a∈O)(s:2<O.ncard):
  ∃b∈O,b≠a∧b≠-a∧FJ P a b∧FJ P a (-b):=by
 by_cases l:FJ P a (-a)
 ·obtain⟨i,m⟩:=l
  obtain⟨j,g,f⟩:=h.1.link d s
  let b:=P.reflection j a
  have p:b∈O:=h.1.step j d
  have n:=h.still d p (i:=i) (by rw[m];exact cN (λ l=>h.1.nz (l▸d)))
   g f (by rwa[m]) (by rwa[m,Nn])
  have e:=(show FJ P a b from⟨j,rfl⟩).ref i
  exact⟨b,p,g,f,⟨j,rfl⟩,by simpa only[m,n,Nn] using e.neg⟩
 by_contra t
 have u:=cN (show a≠0 from λ e=>h.1.nz (e▸d))
 have w:∀x∈O,x=a∨FJ P a x:=by
  refine h.1.trans d _ (.inl rfl) ?_
  intro i x r v
  rcases v with rfl|v
  ·exact .inr ⟨i,rfl⟩
  by_cases g:x=a
  ·exact .inr ⟨i,by rw[g]⟩
  have f:x≠-a:=λ f=>l (f▸v)
  by_cases n:P.reflection i x=a
  ·exact .inl n
  have o:P.reflection i x≠-a:=λ o=>t ⟨x,r,g,f,v,
   by simpa only[o,Nn] using(show FJ P x (P.reflection i x) from⟨i,rfl⟩).sym.neg⟩
  exact .inr (h.join d r v ⟨i,rfl⟩ g f n o)
 exact l ((w _ (h.2 a d).1).resolve_left u)
end
section
variable{i j k:I}
lemma F8.edge(h:F8 P O)(v:2<O.ncard)(d:a∈O)
  (w:b∈O)(y:b≠a)(z:b≠-a):FJ P a b:=by
 obtain⟨c,p,r,n,l,m⟩:=h.common d v
 have opp (x) (o:x∈O) (f:x≠a) (g:x≠-a)
   (e:FJ P (-a) x):FJ P a x:=by
  by_cases t:x=c
  ·rwa[t]
  by_cases u:x=-c
  ·rwa[u]
  have A:FJ P c (-a):=by simpa only[Nn] using m.neg.sym
  have B:=h.join p (h.2 a d).1 A e
   (Ns n) (λ D=>r (nI D).symm) t u
  exact h.join d p l B r n f g
 have ht:∀x∈O,x=a∨x=-a∨FJ P a x:=by
  refine h.1.trans d _ (.inl rfl) ?_
  intro i x o E
  by_cases f:P.reflection i x=a
  ·exact .inl f
  by_cases g:P.reflection i x=-a
  ·exact .inr (.inl g)
  refine .inr (.inr ?_)
  by_cases s:x=-a
  ·exact opp _ (h.1.step i o) f g ⟨i,by rw[s]⟩
  by_cases ht:x=a
  ·exact⟨i,by rw[ht]⟩
  exact h.join d o ((E.resolve_left ht).resolve_left s) ⟨i,rfl⟩ ht s f g
 exact((ht b w).resolve_left y).resolve_left z
lemma axesC.cross(s:axesC P O)(h:COrb P O):F8 P O:=by
 refine⟨h,λ a d=>?_⟩
 obtain⟨ht,n,i,e,f⟩:=s a d
 exact⟨ht,P.coroot' i,(cF i).not.mp (e.trans_ne n.symm),
  λ b g l m=>(cF i).mp (f b g l m)⟩
end
end
section
open Set
lemma TC{X Y:Type}{A:Set X}{B:Set Y}
  (a:A.Finite)(b:B.Finite)(r:X->Y->Prop)(m n:ℕ)
  (c:∀x∈A,{y∈B|r x y}.ncard=m)(d:∀y∈B,{x∈A|r x y}.ncard=n):
  A.ncard*m=B.ncard*n:=by
 classical
 rw[Dq A a,Dq B b]
 apply Finset.card_mul_eq_card_mul r
 ·intro x e
  rw[<-SF,Finset.coe_bipartiteAbove]
  simp only[b.mem_toFinset]
  exact c _ (a.mem_toFinset.mp e)
 intro y f
 rw[<-SF,Finset.coe_bipartiteBelow]
 simp only[a.mem_toFinset]
 exact d _ (b.mem_toFinset.mp f)
open Module Submodule
variable{I M T:Type}[AG M][Mo C M][AG T][Mo C T]
 {P:Rp I C M T}{S:Set M}
variable{O:Set M}{a b c:M}
variable{i j k:I}
lemma FJ.two[P.IsReduced](e:FJ P a b)(n:a≠b):
  {i|P.reflection i a=b}.ncard=2:=by
 obtain⟨i,rfl⟩:=e
 have ht:i≠P.reflectionPerm i i:=P.ne_neg i
 refine E7.mpr ⟨i,_,ht,?_⟩
 ext j
 rw[Set.mem_ofPred_eq,AT,If]
 constructor
 ·intro h
  have f:=(cF i).not.mp n.symm
  rw[P.reflection_apply,P.reflection_apply,DA] at h
  have g:¬LI C ![P.root j,P.root i]:=by
   intro l
   exact f ((Bu.mp l (P.coroot' j a) (-P.coroot' i a)
    (by rw[ns,h,aC])).2|>B3.mp)
  rcases Rn (P:=P) j i g with d|d
  ·exact .inl (P.root.injective d)
  exact .inr (P.root_eq_neg_iff.mp d)
 rintro(rfl|rfl)
 ·rfl
 rw[P.reflection_reflectionPerm,LA,LA,P.reflection_same]
lemma F8.supp(h:F8 P O)(f:a∈O)(g:P.reflection i a≠a):
  FG P O i={a,-a,P.reflection i a,-P.reflection i a}:=by
 let b:=P.reflection i a
 have e:a∈FG P O i:=⟨f,(cF i).not.mp g⟩
 have l:=h.1.VI e
 have m (u) (d:u∈FG P O i):-u∈FG P O i:=
  ⟨(h.2 _ d.1).1,by rw[MN,nZ];exact d.2⟩
 ext x
 refine⟨λ d=>?_,?_⟩
 ·by_contra n
  simp at n
  exact d.2 ((cF _).mp (h.still f d.1 g n.1 n.2.1 n.2.2.1 n.2.2.2))
 rintro(rfl|rfl|rfl|rfl)
 ·exact e
 ·exact m _ e
 ·exact l
 ·exact m _ l
lemma F8.VL(h:F8 P O)(d:a∈O)(f:P.reflection i a≠a)
  (l:P.reflection i a≠-a):(FG P O i).ncard=4:=by
 rw[h.supp d f]
 have n (x) (g:x∈O):-x≠x:=cN (λ e=>h.1.nz (e▸g))
 rw[Aq (by simp;have:=n a d;grind),
  Aq (by simp;grind),
  Sp (n _ (h.1.step i d)).symm]
lemma F8.VM(h:F8 P O)(d:a∈O)(f:P.reflection i a=-a):
  (FG P O i).ncard=2:=by
 have n:=cN (show a≠0 from λ e=>h.1.nz (e▸d))
 rw[h.supp d (f.trans_ne n),f,Nn]
 simpa[Set.insert_comm] using Sp n
end
section
open Module Submodule
variable{I M T:Type}[AG M][Mo C M][AG T][Mo C T]
 {P:Rp I C M T}{S:Set M}
variable{O:Set M}{a b c:M}
variable{i j k:I}
variable[Ft I][P.IsIrreducible][P.IsReduced]
open Set
lemma F8.rates(h:F8 P O)(u:2<O.ncard)
  {s:ℕ}(m:(s=0∧∀a∈O,¬FJ P a (-a))∨
   (s=1∧∀a∈O,FJ P a (-a))):
  Nc I*2=O.ncard*(O.ncard-2)+2*O.ncard*s:=by
 classical
 let F:={i|(FG P O i).ncard=2}
 have p (a) (d:a∈O) i (f:P.reflection i a≠a):
   i∈F↔P.reflection i a=-a:=
  ⟨λ v=>not_not.mp λ g=>by
   have:=h.VL d f g;change(FG P O i).ncard=2 at v;omega,
   h.VM d⟩
 have w:F.ncard*2=O.ncard*(2*s):=by
  apply TC (Sf F) h.1.fin (λ i x=>P.coroot' i x≠0)
  ·exact λ _ f=>f
  intro x l
  have o:=cN (show x≠0 from λ e=>h.1.nz (e▸l))
  rw[show{i∈F|P.coroot' i x≠0}={i|P.reflection i x=-x} by
   ext i
   change i∈F∧P.coroot' i x≠0↔_
   change i∈F∧¬P.coroot' i x=0↔P.reflection i x=-x
   rw[<-cF]
   exact⟨λ e=>(p x l i e.2).mp e.1,λ e=>
    ⟨(p x l i (e.trans_ne o)).mpr e,e.trans_ne o⟩⟩]
  rcases m with⟨rfl,m⟩|⟨rfl,m⟩
  ·rw[show{i|P.reflection i x=-x}=∅ from
    eq_empty_of_forall_notMem λ i f=>m x l ⟨i,f⟩,ncard_empty,mul_zero]
  exact(m x l).two o.symm
 have y:Fᶜ.ncard*4=O.ncard*((O.ncard-2)*2):=by
  apply TC (Sf Fᶜ) h.1.fin (λ i x=>P.coroot' i x≠0)
  ·intro i f
   obtain⟨a,d,r⟩:=h.1.moved i
   exact h.VL d r (λ g=>f ((p a d i r).mpr g))
  intro a d
  have o:=cN (show a≠0 from λ e=>h.1.nz (e▸d))
  let T:={i∈Fᶜ|P.coroot' i a≠0}
  have ht (i):i∈T↔P.reflection i a∈O \ {a,-a}:=by
   have f:=h.1.step i d
   simp only[T,A1,mem_compl_iff,<-(cF i).not,mem_sdiff,f,true_and,
    mem_insert_iff,If]
   have:=p a d i
   tauto
  have g:=TC (Sf T) (show(O \ {a,-a}).Finite from h.1.fin.sdiff)
   (λ i b=>P.reflection i a=b) 1 2 (λ i f=>by
    have l:=(ht i).mp f
    rw[show{b∈O \ {a,-a}|P.reflection i a=b}={P.reflection i a}
     by ext x;simp only[A1,If];grind,Ag])
   (λ b t=>by
    have n:b≠a∧b≠-a:=not_or.mp t.2
    rw[show{i∈T|P.reflection i a=b}={i|P.reflection i a=b} by
     ext i;simp only[A1,ht];grind]
    exact(h.edge u d t.1 n.1 n.2).two n.1.symm)
  rw[mO,ncard_sdiff (insert_subset d (singleton_subset_iff.mpr (h.2 _ d).1)),
   ncard_pair o.symm] at g
  exact g
 have z:=Set.ncard_add_ncard_compl F
 nlinarith
end
section
open Module LieModule LieAlgebra LieAlgebra.IsKilling
variable{L V:Type}[Lr L][Ac C L][FD C L]
 [Lk C L]{H:LS C L}[H.IsCartanSubalgebra]
 [AG V][Mo C V][Lm L V][LM C L V]
open Submodule
lemma RD(H:LS C L)[H.IsCartanSubalgebra]:
  Fr C L=Fr C H+Nc H.root:=by
 classical
 choose e f a using(JQ (H:=H))
 have g:LI C e:=wL (λ t:H=>toEnd C L L t.val) e
  (λ i=>(Ls H).root i) a f (λ _ _ h=>
  (Ls H).root.injective (lE (Cf h)))
 let U:=Al C (Sr e)
 have ht:H.toSubmodule⊔U=⊤:=by
  apply Tu
  intro x _
  refine cg H _ (λ t=>mem_sup_left t.property) ?_ x
  intro i y h
  obtain⟨c,rfl⟩:=RL (a i) (f i) h
  exact mem_sup_right (smul_mem _ _ (Ss (sS i)))
 have j:H.toSubmodule⊓U=⊥:=by
  apply Ei.mpr
  rintro x ⟨k,b⟩
  change x=0
  by_contra n
  have d:eV H 0 x:=by
   intro t
   rw[Ai,Zs]
   exact Ca Sv (trivial_lie_zero H H t (⟨x,k⟩:H))
  exact(IV d n b (p:=(·≠0)) (by
   rintro _ ⟨i,rfl⟩
   exact⟨_,a i,(Ls H).ne_zero i⟩)) rfl
 have h:=finrank_sup_add_finrank_inf_eq H.toSubmodule U
 rw[ht,j,FT,finrank_bot,Az,show Fr C U=_ from fc g,
  <-NC] at h
 exact h
end
section
open Module Submodule
variable{I M T:Type}[AG M][Mo C M][AG T][Mo C T]
 {P:Rp I C M T}{S:Set M}
variable{O:Set M}{a b c:M}
section
variable{i j k:I}
open Set
lemma F8.rank[P.IsIrreducible](h:F8 P O):O.ncard=2*Fr C M:=by
 classical
 let:=E5 (WellOrderingRel (α:=M))
 let B:={x∈O|x< -x}
 have n:B.Finite:=h.1.fin.subset λ _ h=>h.1
 have p (x) (d:x∈O):-x≠x:=cN (λ e=>h.1.nz (e▸d))
 have m:O=B∪Ng '' B:=by
  ext x
  refine⟨λ d=>?_,?_⟩
  ·rcases (p x d).lt_or_gt with lt|gt
   ·exact .inr ⟨_,⟨(h.2 _ d).1,by rw[Nn];exact lt⟩,Nn x⟩
   exact .inl ⟨d,gt⟩
  rintro(d|⟨y,l,rfl⟩)
  ·exact d.1
  exact(h.2 _ l.1).1
 have o:Di B (Ng '' B):=by
  rw[Ar]
  rintro _ ⟨_,d⟩ ⟨y,l,rfl⟩
  rw[Nn] at d
  exact l.2.not_ge d.le
 let f (x:B):=x.val
 have s:LI C f:=by
  rw[lS]
  intro i
  obtain⟨_,g,t,z⟩:=h.2 _ i.property.1
  suffices Al C (f '' (univ \ {i}))≤lK g from λ e=>t (this e)
  apply Aj.mpr
  rintro _ ⟨j,u,rfl⟩
  apply z _ j.property.1 (λ e=>u.2 (Se e))
  exact λ m=>Ar.mp o j.property ⟨_,i.property,m.symm⟩
 have ht:Al C (Sr f)=⊤:=by
  apply Tu
  rw[<-h.1.total,m]
  apply Aj.mpr
  rintro x (d|⟨y,l,rfl⟩)
  ·exact Ss ⟨⟨x,d⟩,rfl⟩
  exact BD _ (Ss ⟨⟨y,l⟩,rfl⟩)
 let:=n.fintype
 have r:=fc s
 rw[ht,FT,<-NC,NE] at r
 rw[m,sE o n (n.image _),Si _ nI,r,two_mul]
end
section
variable{i j k:I}
lemma S7(P:Rp I C M T):Fi P.coroot':=
 λ _ _ e=>P.coroot.injective (P.toLinearMap.flip.toPerfPair.injective e)
lemma Min8.VN[P.IsIrreducible](h:Min8 P O)
  (f:(FG P O j).ncard≤(FG P O i).ncard)(g:P.pairing i j=2):i=j:=by
 have m:∀a∈FG P O i,P.coroot' i a=P.coroot' j a:=by
  intro a d
  have o:=h.signed d
  have p:=h.lab j _ d.1
  have l:=h.lab j _ (h.orb.step i d.1)
  rw[cL,g] at l
  grind
 have ht:FG P O i=FG P O j:=
  Sl (λ a d=>⟨d.1,(m a d).symm.trans_ne d.2⟩)
   f (h.orb.ffin j)
 apply S7 P
 apply h.orb.ext
 intro a d
 by_cases e:a∈FG P O i
 ·exact m a e
 have n:P.coroot' i a=0:=not_not.mp (λ v=>e ⟨d,v⟩)
 rw[n]
 rw[ht] at e
 exact Eq.symm (not_not.mp λ v=>e ⟨d,v⟩)
lemma Min8.different[P.IsIrreducible](h:Min8 P O)
  (f:∀i,(FG P O i).ncard=4)
  (m:a∈O)(o:b∈O)(n:FJ P a b)
  (g:P.coroot' i a=1)(d:P.coroot' i b=-1):P.reflection i a=b:=by
 obtain⟨j,rfl⟩:=n
 obtain⟨k,l,ht⟩:=h.VK m (i:=j) (by intro e;rw[e,g] at d;norm_num at d)
 rw[<-l,cL,ht,g,mO] at d
 rw[h.VN (i:=k) (j:=i) (by rw[f,f]) (by linear_combination -d)|>.symm,l]
end
section
variable{i j k:I}
open Set
def cP(P:Rp I C M T)(O:Set M)(i:I):=
 {a∈O|P.coroot' i a=1}
lemma Min8.plus(h:Min8 P O)(l:(FG P O i).ncard=4):
  (cP P O i).ncard=2:=by
 let X:=cP P O i
 have g:X.Finite:=h.orb.fin.subset (λ _ d=>d.1)
 have m:Di X (P.reflection i '' X):=by
  rw[Ar]
  rintro _ ⟨_,d⟩ ⟨y,⟨_,f⟩,rfl⟩
  rw[cs,f] at d
  norm_num at d
 have n:FG P O i=X∪P.reflection i '' X:=by
  ext x
  refine⟨λ d=>?_,?_⟩
  ·rcases h.signed d with e|e
   ·exact .inl ⟨d.1,e⟩
   exact .inr ⟨_,⟨h.orb.step i d.1,by rw[cs,e,Nn]⟩,P.reflection_same ..⟩
  rintro(d|⟨y,f,rfl⟩)
  ·exact⟨d.1,d.2.trans_ne Oz⟩
  exact h.orb.VI ⟨f.1,f.2.trans_ne Oz⟩
 rw[n,sE m g (g.image _),Si _ (P.reflection i).injective] at l
 change X.ncard=_
 omega
lemma Min8.perp[Ft I](h:Min8 P O)(p:(FG P O i).ncard=4)
  (l:a∈cP P O i)(m:b∈cP P O i)(o:a≠b)
  (r:P.pairing i k=0):P.coroot' k a+P.coroot' k b=0:=by
 have s (x y:M) (d:x∈cP P O i) (t:y∈cP P O i) (n:x≠y)
   (u:P.coroot' k x≠0):P.coroot' k y=- P.coroot' k x:=by
  have z:P.reflection k x∈cP P O i:=
   ⟨h.orb.step _ d.1,by rw[cz P _ _ _ (P.pairing_eq_zero_iff.mpr r),d.2]⟩
  have v:y=P.reflection k x:=by
   by_contra e
   have:=(two_lt_ncard (h.orb.fin.subset (show cP P O i⊆O from λ _ d=>d.1))).mpr
    ⟨x,d,y,t,_,z,n,Ns ((cF _).not.mpr u),e⟩
   rw[h.plus p] at this
   contradiction
  rw[v,cs]
 by_cases f:P.coroot' k a=0
 ·by_cases g:P.coroot' k b=0
  ·rw[f,g,Az]
  rw[s b a m l o.symm g,nc]
 rw[s a b l m o f,aC]
end
section
variable{i j k:I}
variable[P.IsRootSystem][P.IsIrreducible]
def HW(P:Rp I C M T)(O:Set M):=
 ∀i,(FG P O i).ncard=4
lemma Min8.corner(h:Min8 P O)(o:HW P O):
  ∃a∈O,∃b∈O,∃c∈O,FJ P a b∧FJ P a c∧b≠c∧¬FJ P b c:=by
 obtain⟨v,t⟩:=h.orb.ne
 obtain⟨i,f⟩:∃i,P.reflection i v≠v:=
  not_forall.mp λ f=>h.orb.nz (cf f▸t)
 obtain⟨x,y,l,p⟩:=E7.mp (h.plus (o i))
 have d:x∈cP P O i:=by rw[p];simp
 have g:y∈cP P O i:=by rw[p];simp
 have r:=h.orb.step i g.1
 have z:P.coroot' i (P.reflection i y)=-1:=by rw[cs,g.2]
 by_contra! u
 have m:∀w∈O,w=x∨FJ P x w:=by
  refine h.orb.trans d.1 _ (.inl rfl) ?_
  intro j w s n
  rcases n with rfl|n
  ·exact .inr ⟨j,rfl⟩
  by_cases f:P.reflection j w=x
  ·exact .inl f
  exact .inr (u w s x d.1 _ (h.orb.step j s) n.sym ⟨j,rfl⟩ (Ns f))
 have e:=(m _ r).resolve_left λ e=>by rw[e,d.2] at z;norm_num at z
 exact l ((P.reflection i).injective (h.different o d.1 r e d.2 z))
omit [P.IsRootSystem] in
lemma Min8.VO(h:Min8 P O)(p:HW P O)
  (g:a∈O)(r:b∈O)(l:c∈O)
  (m:FJ P a c)(n:b≠c)(d:¬FJ P b c)
  (f:a-b=P.root i):P.coroot' i c=1:=by
 obtain⟨s,_,o⟩:=h.hit g r f
 rcases h.lab i c l with e|e|e
 ·exact(d (by simpa only[o,(cF i).mpr e] using m.ref i)).elim
 ·exact e
 exact(n (o.symm.trans (h.different p g l m s e))).elim
end
section
variable{i j k:I}
variable[Ft I][P.IsRootSystem][P.IsIrreducible]
omit [P.IsIrreducible] in
lemma Min8.square(h:Min8 P O)(u:HW P O)
  (g:a∈O)(o:b∈O)(n:c∈O)
  (d:a-b=P.root i)(e:a-c=P.root j)
  (l:P.coroot' i c=1)(p:P.coroot' j b=1):b+c=0:=by
 obtain⟨r,w,x⟩:=h.hit g o d
 obtain⟨s,y,z⟩:=h.hit g n e
 have A:a≠b:=sZ.mp (d.trans_ne (P.ne_zero i))
 have t:a≠c:=sZ.mp (e.trans_ne (P.ne_zero j))
 apply P.eq_zero_iff_forall_coroot'_eq_zero.mpr
 intro k
 rw[mA]
 by_cases v:P.coroot' k a=P.coroot' k b
 ·have f:P.pairing i k=0:=by rw[<-P.root_coroot'_eq_pairing,<-d,MS,v,ss]
  rw[<-v]
  exact h.perp (u i) ⟨g,r⟩ ⟨n,l⟩ t f
 by_cases m:P.coroot' k a=P.coroot' k c
 ·have f:P.pairing j k=0:=by rw[<-P.root_coroot'_eq_pairing,<-e,MS,m,ss]
  rw[AC,<-m]
  exact h.perp (u j) ⟨g,s⟩ ⟨o,p⟩ A f
 have D:=h.lab k _ g
 have E:=h.lab k _ o
 have F:=h.lab k _ n
 have B:=h.lab k _ (h.orb.step i n)
 rw[P.reflection_apply,l,one_smul,<-d,MS,MS] at B
 grind
omit [P.IsRootSystem] [Ft I] [P.IsIrreducible] in
lemma L4(h:COrb P O)(m:a∈O)(d:-a∈O)
  (f:Md C M)(n:f a≠0)(z:∀x∈O,x≠a->x≠-a->f x=0):
  F8 P O:=by
 refine⟨h,h.trans m _ ⟨d,f,n,z⟩ ?_⟩
 rintro i b t ⟨l,g,o,ht⟩
 refine⟨by rw[<-MN];exact h.step i l,g.comp (P.reflection i).toLinearMap,
  by simpa only[Ay,LC,P.reflection_same] using o,?_⟩
 intro x p r s
 change g (P.reflection i x)=0
 exact ht _ (h.step i p) (λ e=>r (by rw[<-e,P.reflection_same]))
  (λ e=>s (by rw[<-MN,<-e,P.reflection_same]))
end
section
variable{i j k:I}
lemma Min8.VP(h:Min8 P O)(n:(FG P O i).ncard=4)
  (m:a∈O)(o:b∈O)(f:a-b=P.root i)
  (g:-b∈O)(p:a≠-b)
  (l:c∈O)(r:c≠a)(s:c≠-a)(t:c≠b)(u:c≠-b):
  P.coroot' i c=0:=by
 obtain⟨x,y,z⟩:=h.hit m o f
 have ht:cP P O i={a,-b}:=by
  apply Eq.symm
  refine Sl (AD ⟨m,x⟩
   (Aw.mpr ⟨g,by rw[MN,y,Nn]⟩))
   (by rw[h.plus n,Sp p]) (h.orb.fin.subset λ _ x=>x.1)
 rcases h.lab i _ l with e|e|e
 ·exact e
 ·have d:c∈cP P O i:=⟨l,e⟩
  rw[ht] at d
  exact(d.elim r u).elim
 have d:P.reflection i c∈cP P O i:=
  ⟨h.orb.step _ l,by rw[cs,e,Nn]⟩
 rw[ht] at d
 rcases d with e|e
 ·exact(t (by rw[<-z,<-e,P.reflection_same])).elim
 exact(s ((P.reflection i).injective (by rw[MN,z];exact e))).elim
variable[Ft I][P.IsRootSystem][P.IsIrreducible]
lemma Min8.VQ(h:Min8 P O)(p:HW P O):F8 P O:=by
 obtain⟨a,g,b,r,c,l,v,m,s,n⟩:=h.corner p
 obtain⟨i,d⟩:∃i,a-b=P.root i:=by
  obtain⟨k,t⟩:=v
  have w:P.reflection k a≠a:=λ e=>n (by rw[<-t,e];exact m)
  obtain⟨i,y⟩:=h.orient g w
  exact⟨i,by rw[<-t,y]⟩
 obtain⟨j,f⟩:∃j,a-c=P.root j:=by
  obtain⟨k,t⟩:=m
  have w:P.reflection k a≠a:=λ e=>n (by rw[<-t,e];exact v.sym)
  obtain⟨j,y⟩:=h.orient g w
  exact⟨j,by rw[<-t,y]⟩
 have o:=h.VO p g r l m s n d
 have u:=h.VO p g l r v s.symm (λ e=>n e.sym) f
 have e:=h.square p g r l d f o u
 have e':b=-c:=el e
 have e'':c=-b:=eR e
 have z:-a∈O:=by
  have F:=h.orb.step i l
  rw[P.reflection_apply,o,one_smul,<-d,show c-(a-b)=-a by rw[e''];abel] at F
  exact F
 obtain⟨A,B,_⟩:=h.hit g r d
 obtain⟨D,E,_⟩:=h.hit g l f
 have R:a≠c:=sZ.mp (f.trans_ne (P.ne_zero _))
 have N:a≠b:=sZ.mp (d.trans_ne (P.ne_zero _))
 refine L4 h.orb g z (P.coroot' i+P.coroot' j)
  (by rw[lA,A,D];norm_num) ?_
 intro x G H J
 rw[lA]
 by_cases K:x=b
 ·rw[K,B,u,nc]
 by_cases L:x=c
 ·rw[L,o,E,aC]
 rw[h.VP (p i) g r d (e''▸l) (by rwa[<-e'']) G H J K (by rwa[<-e'']),
  h.VP (p j) g l f (e'▸r) (by rwa[<-e']) G H J L (by rwa[<-e']),Za]
end
section
variable{i j k:I}
variable[Ft I][P.IsIrreducible]
open Set
omit [Ft I] in
lemma Min8.VR(h:Min8 P O)(m:a∈O)
  (n:FG P O i=O)(g:FG P O j=O)
  (d:P.coroot' i a=1)(f:P.coroot' j a=1)(o:i≠j):
  P.pairing i j=0:=by
 have l:=h.signed (i:=j) (a:=P.reflection i a) (by rw[g];exact h.orb.step i m)
 rw[cL,d,f,mO] at l
 rcases l with e|e
 ·linear_combination -e
 exact(o (h.VN (by rw[n,g]) (by linear_combination -e))).elim
omit [P.IsIrreducible] in
lemma Min8.VS(h:Min8 P O)(r:a∈O)(l:FG P O i=O):
  ∃A:Set M,∃B:fI I,COrb P A∧A=(P.root '' (B:Set I))∪
   (Ng '' (P.root '' (B:Set I)))∧(∀j∈B,FG P O j=O∧P.coroot' j a=1):=by
 classical
 let S:={x|∃i,P.root i=x∧FG P O i=O}
 have s:S⊆range P.root:=λ _ ⟨i,e,_⟩=>⟨i,e⟩
 have m (k:I) (x:M) (f:x∈S):P.reflection k x∈S:=by
  obtain⟨j,rfl,d⟩:=f
  refine⟨P.reflectionPerm k j,P.root_reflectionPerm ..,?_⟩
  exact Sl (λ _ u=>u.1)
   (by rw[h.orb.VJ,d]) h.orb.fin
 obtain⟨A,u,_,o⟩:=JO ((finite_range P.root).subset s)
  (P:=P) (λ k x=>m k x) (show P.root i∈S from⟨_,rfl,l⟩) (P.ne_zero i)
 let B:={j|P.root j∈A∧P.coroot' j a=1}
 have g:B.Finite:=toFinite _
 have ht {j} (d:P.root j∈A):FG P O j=O:=by
  obtain⟨k,n,p⟩:=u d
  exact P.root.injective n▸p
 refine⟨A,g.toFinset,o,?_,λ j d=>⟨ht (g.mem_toFinset.mp d).1,(g.mem_toFinset.mp d).2⟩⟩
 rw[g.coe_toFinset]
 ext x
 refine⟨λ f=>?_,?_⟩
 ·obtain⟨j,rfl,d⟩:=u f
  rcases h.signed (i:=j) (a:=a) (by rwa[d]) with e|e
  ·exact .inl ⟨j,⟨f,e⟩,rfl⟩
  right
  refine⟨_,⟨P.reflectionPerm j j,⟨?_,?_⟩,rfl⟩,?_⟩
  ·rw[P.root_reflectionPerm];exact o.step _ f
  ·rw[<-P.coroot'_reflection,cs,e,Nn]
  rw[P.root_reflectionPerm,P.reflection_apply_self,Nn]
 rintro(⟨j,d,rfl⟩|⟨_,⟨j,d,rfl⟩,rfl⟩)
 ·exact d.1
 exact cn o (u.trans s) d.1
end
section
variable{i j k:I}
open Set
structure Gb(P:Rp I C M T)(O:Set M)(a:M)(A:Set M)(B:fI I):Prop where
 sub:Min8 P O
 vertex:a∈O
 orb:COrb P A
 union:A=(P.root '' (B:Set I))∪Ng '' (P.root '' (B:Set I))
 supp:∀j∈B,FG P O j=O∧P.coroot' j a=1
variable{A:Set M}{B:fI I}[P.IsIrreducible]
lemma Gb.orth(h:Gb P O a A B)(d:i∈B)(e:j∈B)(n:i≠j):
  P.pairing i j=0:=h.sub.VR h.vertex (h.supp _ d).1 (h.supp _ e).1
   (h.supp _ d).2 (h.supp _ e).2 n
lemma Gb.frame(h:Gb P O a A B)(x:M):
  ∑j∈B,P.coroot' j x•P.root j=(2:C)•x:=by
 classical
 let f:M→ₗ[C] M:=∑i∈B,(P.coroot' i).smulRight (P.root i)
 let g:M→ₗ[C] M:=(2:C)•lI
 have e (u:M):f u=∑i∈B,P.coroot' i u•P.root i:=by
  simp[f,Ad]
 have l (i) (d:i∈B):f (P.root i)=g (P.root i):=by
  rw[e,Dj i d (λ j m n=>by
   rw[P.root_coroot'_eq_pairing,h.orth d m n.symm,Zs]),
   P.root_coroot'_eq_pairing,P.pairing_same]
  rfl
 rw[<-e,show f=g from h.orb.ext (by
  rw[h.union]
  rintro _ (⟨i,d,rfl⟩|⟨_,⟨i,d,rfl⟩,rfl⟩)
  ·exact l i d
  rw[MN,MN,l i d])]
 rfl
lemma Gb.cross(h:Gb P O a A B):F8 P A:=by
 obtain⟨x,g⟩:=h.orb.ne
 obtain⟨i,d⟩:∃i,i∈B:=by
  rw[h.union] at g
  rcases g with⟨i,d,rfl⟩|⟨_,⟨i,d,rfl⟩,rfl⟩<;>exact⟨i,d⟩
 have l:P.root i∈A:=by rw[h.union];exact .inl ⟨i,d,rfl⟩
 refine L4 h.orb l (by simpa only[P.reflection_apply_self] using h.orb.step i l)
  (P.coroot' i) (by rw[P.root_coroot'_eq_pairing,P.pairing_same];norm_num) ?_
 rw[h.union]
 rintro _ (⟨j,f,rfl⟩|⟨_,⟨j,f,rfl⟩,rfl⟩) m n
 ·exact h.orth f d (λ e=>m (by rw[e]))
 rw[MN,B3]
 exact h.orth f d (λ e=>n (by rw[e]))
end
section
variable{i j k:I}
open Set
variable{A:Set M}{B:fI I}[P.IsIrreducible]
lemma Gb.VT[DecidableEq I](h:Gb P O a A B)
  (f:i∈B){t:fI I}(ht:t⊆B):
  P.coroot' i (∑j∈t,P.root j)=if i∈t then 2 else 0:=by
 rw[mS]
 simp only[P.root_coroot'_eq_pairing]
 split
 ·rename_i g
  rw[Dj i g (λ j d n=>h.orth (ht d) f n),P.pairing_same]
 rename_i n
 exact Fz (λ j d=>h.orth (ht d) f (λ e=>n (e▸d)))
lemma Gb.sum_mem(h:Gb P O a A B){t:fI I}(ht:t⊆B):
  a-∑j∈t,P.root j∈O:=by
 classical
 induction t using FO with
 | empty=>simpa using h.vertex
 | @insert i t d ih=>
  rw[Finset.insert_subset_iff] at ht
  have e:=h.sub.orb.step i (ih ht.2)
  rw[P.reflection_apply,MS,(h.supp i ht.1).2,h.VT ht.1 ht.2,
   IN d,B4,one_smul,sub_sub,AC (∑j∈t,P.root j)] at e
  rwa[EP d]
lemma Gb.size(h:Gb P O a A B):B.card=3:=by
 classical
 let r (x:M):=B.filter λ i=>P.coroot' i x=-1
 have l (x:M) (f:x∈O):a-x=∑j∈r x,P.root j:=by
  apply Ie M (by norm_num:(2:C)≠0)
  dsimp only
  rw[<-h.frame,A8,fF]
  refine Fc rfl (λ j m=>?_)
  rw[MS,(h.supp j m).2]
  rcases h.sub.signed (a:=x) (i:=j) (by rwa[(h.supp _ m).1]) with e|e<;>
   norm_num[e]
 have d:InjOn r O:=λ x f y n g=>DA.mp ((l x f).trans (g.symm▸(l y n).symm))
 have g:r '' O=(↑B.powerset:Set (fI I)):=by
  ext t
  rw[BX,Fp]
  refine⟨λ⟨x,_,f⟩=>f▸Finset.filter_subset _ _,λ ht=>⟨_,h.sum_mem ht,?_⟩⟩
  ext i
  unfold r
  rw[CQ]
  by_cases d:i∈B
  ·rw[MS,(h.supp _ d).2,h.VT d ht]
   split<;>norm_num[d]<;>assumption
  exact iff_of_false (λ o=>d o.1) (λ h=>d (ht h))
 have v:=d.ncard_image
 rw[g,SF,FP,h.sub.card] at v
 exact Nat.pow_right_injective (by decide:2≤2) v
end
section
variable{i j k:I}
open Set
variable{A:Set M}{B:fI I}[P.IsIrreducible]
lemma Gb.card(h:Gb P O a A B):A.ncard=6:=by
 let D:=P.root '' (B:Set I)
 have f:=B.finite_toSet.image P.root
 have g:Di D (Ng '' D):=by
  rw[Ar]
  rintro _ ⟨i,l,rfl⟩ ⟨_,⟨j,m,rfl⟩,n⟩
  have d:=Ca (P.coroot' i) n
  rw[MN,P.root_coroot'_eq_pairing,P.root_coroot'_eq_pairing,P.pairing_same] at d
  by_cases e:j=i
  ·rw[e,P.pairing_same] at d;norm_num at d
  rw[h.orth m l e] at d
  norm_num at d
 rw[h.union,sE g f (f.image _),Si _ nI]
 unfold D
 rw[Si _ P.root.injective,SF,h.size]
omit [P.IsIrreducible] in
lemma Gb.sign(h:Gb P O a A B)(x:M)(e:x∈A):
  FJ P x (-x)∧∃i,(x=P.root i∨x=-P.root i)∧i∈B:=by
 rw[h.union] at e
 rcases e with⟨i,d,rfl⟩|⟨_,⟨i,d,rfl⟩,rfl⟩
 ·exact⟨⟨i,P.reflection_apply_self i⟩,i,.inl rfl,d⟩
 exact⟨⟨i,by rw[MN,P.reflection_apply_self]⟩,i,.inr rfl,d⟩
lemma Gb.VU(h:Gb P O a A B):¬FJ P a (-a):=by
 rintro⟨k,g⟩
 have l:FG P A k=A:=by
  refine Subset.antisymm (λ _ d=>d.1) λ x d=>⟨d,?_⟩
  obtain⟨i,m,n⟩:=(h.sign x d).2
  have p:P.pairing i k≠0:=by
   intro f
   have v:=cz P _ _ a (P.pairing_eq_zero_iff.mpr f)
   rw[g,MN,(h.supp _ n).2] at v
   norm_num at v
  rcases m with rfl|rfl
  ·exact p
  rw[MN,nZ]
  exact p
 obtain⟨x,d,o⟩:=h.orb.moved k
 have ht:(FG P A k).ncard=2∨(FG P A k).ncard=4:=by
  by_cases e:P.reflection k x=-x
  ·exact .inl (h.cross.VM d e)
  exact .inr (h.cross.VL d o e)
 rw[l,h.card] at ht
 omega
end
section
variable{i j k:I}
open Set
variable{A:Set M}{B:fI I}[P.IsIrreducible]
lemma Gb.double(h:Gb P O a A B)
  (d:i∈B)(l:j∈B)(n:i≠j):P.root i+P.root j∈range P.root:=by
 have t:P.root i+P.root j≠0:=by
  intro m
  have f:=Ca (P.coroot' i) m
  rw[mA,Mz,P.root_coroot'_eq_pairing,P.root_coroot'_eq_pairing,
   P.pairing_same,h.orth l d n.symm] at f
  norm_num at f
 have f:-P.root j≠P.root i:=λ m=>t (by rw[<-m,nc])
 obtain⟨k,r⟩:=h.cross.edge (by rw[h.card];decide)
  (show P.root i∈A by rw[h.union];exact .inl ⟨i,d,rfl⟩)
  (show -P.root j∈A by rw[h.union];exact .inr ⟨_,⟨j,l,rfl⟩,rfl⟩)
  f (nI.ne (P.root.injective.ne n.symm))
 rw[P.reflection_apply,P.root_coroot'_eq_pairing] at r
 have o:P.root i+P.root j=P.pairing i k•P.root k:=by
  rw[<-Sz,show P.root i+P.root j-P.pairing i k•P.root k=
   P.root i-P.pairing i k•P.root k+P.root j by abel,r,nc]
 have g:=Ca (P.coroot' i) o
 rw[mA,Ms,SM,P.root_coroot'_eq_pairing,P.root_coroot'_eq_pairing,
  P.root_coroot'_eq_pairing,P.pairing_same,h.orth l d n.symm,Az] at g
 obtain⟨x,s,p⟩:=h.sub.orb.moved k
 have w:=h.sub.signed (i:=i) (a:=x) (by rwa[(h.supp _ d).1])
 have u:=h.sub.signed (i:=i) (a:=P.reflection k x)
  (by rw[(h.supp _ d).1];exact h.sub.orb.step k s)
 have y:=h.sub.signed (i:=k) (a:=x) ⟨s,(cF _).not.mp p⟩
 rw[cL] at u
 have v:P.pairing k i=2∨P.pairing k i=-2:=by grind
 rcases v with e|e<;>rw[e] at g
 ·exact⟨k,by rw[o,show P.pairing i k=1 by linear_combination -g/2,one_smul]⟩
 exact⟨P.reflectionPerm k k,by rw[o,show P.pairing i k=-1 by linear_combination g/2,
  ns,one_smul,P.root_reflectionPerm,P.reflection_apply_self]⟩
def orthoCase(P:Rp I C M T)(O:Set M)(a:M):=
 -a∈O∧¬FJ P a (-a)∧∃b∈O,a-b∈range P.root∧b-(-a)∈range P.root
lemma Gb.case(h:Gb P O a A B):orthoCase P O a:=by
 classical
 have e:∑j∈B,P.root j=a+a:=by
  rw[<-Ts C a,<-h.frame]
  exact Fc rfl (λ j f=>by rw[(h.supp j f).2,one_smul])
 have n:=h.sum_mem (Finset.Subset.refl B)
 rw[e,show a-(a+a)=-a by abel] at n
 obtain⟨i,j,k,l,m,g,d⟩:=Finset.card_eq_three.mp h.size
 have o:i∈B:=by simp[d]
 have f:j∈B:=by simp[d]
 have p:k∈B:=by simp[d]
 have u:=h.sub.orb.step i h.vertex
 rw[P.reflection_apply,(h.supp _ o).2,one_smul] at u
 refine⟨n,h.VU,_,u,⟨i,by rw[sc]⟩,?_⟩
 rw[d,EP (by simp[l,m]),Finset.sum_pair g] at e
 rw[show a-P.root i- -a=P.root j+P.root k by rw[show a-P.root i- -a=a+a-P.root i by abel,
  <-e,add_sub_cancel_left]]
 exact h.double f p g
end

-- The three alternatives are a simplex, paired axes with Lie dimension 36,
-- or an orthogonal case with Lie dimension divisible by seven.
section
variable{i j k:I}
variable[Ft I][P.IsRootSystem][P.IsReduced][P.IsIrreducible]
open Set
omit [Ft I] [P.IsRootSystem] [P.IsReduced] [P.IsIrreducible] in
lemma Min8.VV(h:Min8 P O)(d:a∈O)
  (n:b≠a)(e:FJ P a b):a-b∈range P.root:=by
 obtain⟨i,rfl⟩:=e
 exact h.orient d n
lemma Min8.kinds(h:Min8 P O)(g:a∈O):
  simplexC P O∨(axesC P O∧Fr C M+Nc I=36)∨
  (orthoCase P O a∧7∣Fr C M+Nc I):=by
 by_cases p:∃a∈O,∃b∈O,cS P O a b
 ·obtain⟨x,f,y,D,p⟩:=p
  rcases p.kind h.orb f D with o|o
  ·exact .inl o
  have d:=o.cross h.orb
  have r:=d.rank
  have l:=d.rates (by rw[h.card];decide) (s:=1) (.inr ⟨rfl,λ x f=>by
   obtain⟨_,_,i,m,_⟩:=o _ f
   exact⟨i,m⟩⟩)
  rw[h.card] at r l
  exact .inr (.inl ⟨o,by norm_num at l;omega⟩)
 right
 right
 by_cases w:∃i,FG P O i=O
 ·obtain⟨i,m⟩:=w
  obtain⟨A,B,E,F,t⟩:=h.VS g m
  have n:Gb P O a A B:=⟨h,g,E,F,t⟩
  have r:=n.cross.rank
  have l:=n.cross.rates (by rw[n.card];decide) (s:=1)
   (.inr ⟨rfl,λ x f=>(n.sign _ f).1⟩)
  rw[n.card] at r l
  exact⟨n.case,by norm_num at l;omega⟩
 have m:HW P O:=λ i=>((h.feet i).resolve_left p).resolve_right (λ e=>w ⟨i,e⟩)
 have d:=h.VQ m
 have z (x) (f:x∈O):¬FJ P x (-x):=by
  rintro⟨i,G⟩
  have:=d.VM f G
  rw[m] at this
  contradiction
 have ht:2<O.ncard:=by rw[h.card];decide
 have r:=d.rank
 have l:=d.rates ht (s:=0) (.inl ⟨rfl,z⟩)
 rw[h.card] at r l
 obtain⟨b,t,H,J,u,v⟩:=d.common g ht
 exact⟨⟨(d.2 _ g).1,z a g,b,t,h.VV g H u,
  h.VV t J.symm (by simpa only[Nn] using v.neg.sym)⟩,by norm_num at l;omega⟩
end
end
section
open Module LieModule LieAlgebra LieAlgebra.IsKilling
variable{L V:Type}[Lr L][Ac C L][FD C L]
 [Lk C L]{H:LS C L}[H.IsCartanSubalgebra]
 [AG V][Mo C V][Lm L V][LM C L V]
section
variable[FD C V]{a b:Md C H}
lemma L5{x:L}(d:x≠0)(f:eV H a x)(n:a≠0):
  a∈Sr (Ls H).root:=by
 let c:LieModule.Weight C H L:=⟨a,λ e=>d (show x∈(⊥:CO C H L) by
  rw[<-e]
  exact D7 L _ ((Ew _ _).mpr f))⟩
 have g:c.IsNonZero:=λ e=>n (lE (Cf e))
 exact⟨⟨c,by simpa[Eu] using g⟩,lE λ _=>rfl⟩
lemma I1(h:Min8 (Ls H) (supportC H V))
  {v:V}(f:v≠0)(c:eV H a v)(k:b∈supportC H V)
  (l:a-b∈Sr (Ls H).root):
  ∃x:L,eV H (b-a) x∧⁅x,v⁆≠0∧eV H b ⁅x,v⁆:=by
 obtain⟨i,g⟩:=l
 obtain⟨e,x,ht,_,d⟩:=cT i
 rw[g,EQ] at d
 have j:=(h.hit ⟨v,f,c⟩ k g.symm).1
 change a ((Ls H).coroot i)=1 at j
 exact⟨x,d,L3 ht f (by rw[c,j,one_smul]),by
  simpa only[sub_add_cancel] using Ga d c⟩
def GO(L:Type)[Lr L][Lm L V](B:V→ₗ[C] Md C V):=
 ∀x:L,∀v w,B ⁅x,v⁆ w=-B v ⁅x,w⁆
variable[Li C L V][NO V]
variable{B:V ≃ₗ[C] Md C V}
omit [FD C L] [Lk C L] in
lemma L6(h:GO L B.toLinearMap){D:V→ₗ[C] Md C V}
  (f:GO L D):∃c:C,∀v w,D v w=c*B v w:=by
 let T:=B.symm.toLinearMap.comp D
 have ht (v:V):B (T v)=D v:=B.apply_symm_apply _
 have g (x:L) (v:V):T ⁅x,v⁆=⁅x,T v⁆:=by
  apply B.injective
  ext w
  rw[ht,f,show B ⁅x,T v⁆ w=- B (T v) ⁅x,w⁆ from h x _ w,ht]
 obtain⟨c,i⟩:=ME T
 obtain⟨v,d⟩:=i.exists_hasEigenvector
 have s:Me T c=⊤:=by
  refine ci (L:=L) _ ?_ d.1 d.2
  intro x u e
  rw[Mi] at e ⊢
  rw[g,e,lie_smul]
 refine⟨c,λ v w=>?_⟩
 have j:=Mi.mp
  (show v∈Me T c by rw[s];trivial)
 rw[<-ht,j,Ms,La,SM]
end
section
variable[FD C V][NO V][Li C L V]
 {B:V ≃ₗ[C] Md C V}{a b:Md C H}
lemma L7(h:GO L B.toLinearMap)
  (m:cM (Ls H) (supportC H V) a)
  {u v:V}(g:u≠0)(j:v≠0)(k:eV H (-a) u)(l:eV H a v):
  B u v≠0:=by
 obtain⟨b,w,e,_⟩:=cB H V
 obtain⟨i,f⟩:∃i,B u (b i)≠0:=by
  by_contra! ht
  exact g (B.injective (by rw[Mz];exact b.ext ht))
 have d:w i=a:=by
  ext t
  have d:B ⁅t.val,u⁆ (b i)=-B u ⁅t.val,b i⁆:=h _ _ _
  rw[k,e,Ms,La,Am,Ms,SM,
   SM,neg_mul,neg_inj] at d
  exact mC f d.symm
 obtain⟨c,n⟩:=Hm m l j (show eV H a (b i) by rw[<-d];exact e i)
 exact λ z=>f (by rw[<-n,Ms,z,SZ])
omit [FD C L] [Lk C L] in
lemma L8(h:GO L B.toLinearMap){u v:V}{c:C}
  (n:B u v≠0)(e:B v u=c*B u v):
  ∀x y,B x y=c*B y x:=by
 have f:GO L B.toLinearMap.flip:=by
  intro x w z
  change B z ⁅x,w⁆=-B ⁅x,z⁆ w
  rw[show B ⁅x,z⁆ w=-B z ⁅x,w⁆ from h x z w,Nn]
 obtain⟨r,d⟩:=L6 h f
 have g:r=c:=mC n ((d u v).symm.trans e)
 exact λ x y=>g▸d y x
lemma S8(h:Min8 (Ls H) (supportC H V))
  (m:cM (Ls H) (supportC H V) a)
  (s:orthoCase (Ls H) (supportC H V) a)(d:GO L B.toLinearMap):
  ∀v w,B v w=B w v:=by
 obtain⟨o,t,b,z,A,D⟩:=s
 obtain⟨v,p,r⟩:=m.1
 obtain⟨x,E,f,g⟩:=I1 h p r z A
 obtain⟨y,F,j,k⟩:=I1 h f g o D
 have G:⁅x,y⁆=0:=by
  by_contra n
  have l:eV H (-a-a) ⁅x,y⁆:=by
   rw[show -a-a=(b-a)+(-a-b) by abel]
   exact Ga E F
  obtain⟨i,I⟩:=L5 n l (sZ.mpr (cN λ e=>h.orb.nz (e▸m.1)))
  exact t (show FJ _ _ _ from⟨i,(h.hit o m.1 I.symm).2.2⟩).sym
 have J:⁅x,⁅y,v⁆⁆=⁅y,⁅x,v⁆⁆:=by rw[leibniz_lie,G,zero_lie,Za]
 have c (x:L) (u w:V):B ⁅x,u⁆ w=-B u ⁅x,w⁆:=d x u w
 have ht:B v ⁅y,⁅x,v⁆⁆=1*B ⁅y,⁅x,v⁆⁆ v:=by
  conv_rhs=>rw[Om,c,c,J,Nn]
 simpa using L8 d (L7 d m j p k r) ht
lemma S9(h:Min8 (Ls H) (supportC H V))
  (m:cM (Ls H) (supportC H V) a)
  (o:axesC (Ls H) (supportC H V))(e:GO L B.toLinearMap):
  ∀v w,B v w=- B w v:=by
 obtain⟨j,n,i,k,_⟩:=o _ m.1
 obtain⟨v,f,g⟩:=m.1
 obtain⟨x,l,c,d⟩:=I1 h f g j (h.VV m.1 n.symm ⟨i,k⟩)
 have ht:B v ⁅x,v⁆=-1*B ⁅x,v⁆ v:=by
  rw[nM,show B ⁅x,v⁆ v=- B v ⁅x,v⁆ from e x v v,Nn]
 simpa using L8 e (L7 e m c f d g) ht
end
end
section
open Module Submodule
abbrev fO:=E8 ≃ₗ[C] Md C E8
def RE(G:Sg Fh)(B:fO):=
 ∀g:G,∃c:C,∀v w,B (g.val v) (g.val w)=c*B v w
def Gk(B:fO)(x:M8):=∀v w,B (x v) w=-B v (x w)
def F0(B:fO)(x:M8):=∀v w,B (x v) w=-B (x w) v
variable{L:LS C M8}{G:Sg Fh}{B:fO}
lemma L9(f:free8 L)(n:norm8 G L)(h:GO L B.toLinearMap):
  RE G B:=by
 intro g
 have:=JK (L:=L) f
 let D:=(g.val.toLinearMap.dualMap.comp B.toLinearMap).comp g.val.toLinearMap
 suffices GO L D from L6 h this
 intro x v w
 have e (v:E8):(FK n g x).val (g.val v)=g.val (x.val v):=by
  change g.val (x.val (g.val.symm (g.val v)))=_
  rw[g.val.symm_apply_apply]
 change B (g.val (x.val v)) (g.val w)=-B (g.val v) (g.val (x.val w))
 rw[<-e v,<-e w]
 exact h (FK n g x) _ _
def HX(n:norm8 G L):G→*(L ≃ₗ[C] L) where
 toFun g:={
  toLinearMap:=(FK n g).toLinearMap
  invFun:=FK n g⁻¹
  left_inv:=λ x=>(GD n g⁻¹ g x).symm.trans (by rw[Ic,aO])
  right_inv:=λ x=>(GD n g g⁻¹ x).symm.trans (by rw[MC,aO])}
 map_one':=Et (aO n)
 map_mul' g k:=Et (GD n g k)
end
section
open Module Submodule exteriorPower
def HY(B:fO)(x:M8):
  E8 [⋀^Fin 2]→ₗ[C] C where
 toFun v:=B (x (v 0)) (v 1)-B (x (v 1)) (v 0)
 map_update_add' v i a b:=by
  fin_cases i<;>simp[mA]<;>ring
 map_update_smul' v i c a:=by
  fin_cases i<;>simp[Ms]<;>ring
 map_eq_zero_of_eq' v i j e n:=by
  fin_cases i<;>fin_cases j<;>simp_all
def F7(B:fO):M8→ₗ[C] Md C (⋀[C]^2 E8) where
 toFun x:=Ev (HY B x)
 map_add' x y:=by
  rw[<-mA]
  apply Ca
  ext v
  simp[HY]
  ring
 map_smul' c x:=by
  rw[Ra,<-Ms]
  apply Ca
  ext v
  simp[HY]
  ring
variable{B:fO}{x y z:M8}
lemma ae(a:F0 B x)(v:Fin 2->E8):
  F7 B x (Ah C 2 v)=2*B (x (v 0)) (v 1):=by
 change Ev (HY B x) (Ah C 2 v)=_
 rw[AI]
 change B (x (v 0)) (v 1)-B (x (v 1)) (v 0)=_
 rw[a (v 1),SA,two_mul]
lemma ai(b:F0 B x)(c:F0 B y)(e:F7 B x=F7 B y):
  x=y:=by
 apply lE
 intro v
 apply B.injective
 apply lE
 intro w
 have a:=Lf e (Ah C 2 ![v,w])
 rw[ae b,ae c] at a
 exact Av (by norm_num:(2:C)≠0) a
end
section
open Module Submodule exteriorPower
variable{G:Sg Fh}{B:fO}{x y:M8}
lemma Mg(a:F0 B x)(g:Fh)(c:C)
  (b:∀v w,B (g v) (g w)=c*B v w)
  (d:F0 B y)(e:∀v,g (y v)=x (g v))(u:⋀[C]^2 E8):
  F7 B x (Em 2 g.toLinearMap u)=c*F7 B y u:=by
 suffices (F7 B x).comp (Em 2 g.toLinearMap)=c•F7 B y from
  Lf this u
 apply EE
 apply aE
 intro v
 change F7 B x (Em 2 g.toLinearMap (Ah C 2 v))=
  c*F7 B y (Ah C 2 v)
 rw[At,ae a,ae d]
 change 2*B (x (g (v 0))) (g (v 1))=_
 rw[<-e,b,mul_left_comm]
lemma Mh(a:F0 B x)(b:Gk B y):F0 B (x*y-y*x):=by
 intro v w
 unfold Gk at b
 simp only[Xt,Ma,MS,Xt,b]
 rw[a (y v),a (y w)]
 ring
lemma aw(a:F0 B x)(b:Gk B y)(u:⋀[C]^2 E8):
  F7 B (x*y-y*x) u=F7 B x (Wd 2 y u):=by
 suffices F7 B (x*y-y*x)=(F7 B x).comp (Wd 2 y) from
  Lf this u
 apply EE
 apply aE
 intro v
 change F7 B (x*y-y*x) (Ah C 2 v)=F7 B x (Wd 2 y (Ah C 2 v))
 rw[ae (Mh a b),Wa,Bi,mA,ae a,ae a]
 unfold Gk at b
 simp only[Function.update_self,FN (show(1:Fin 2)≠0 by decide),
  FN (show(0:Fin 2)≠1 by decide),Xt,
  Ma,MS,Xt,b]
 ring
end
section
open Module Submodule LieAlgebra
variable{G:Sg Fh}{B:fO}
lemma as(j:RE G B){W:Sm C M8}
  (n:norm8 G W)(a:∀x∈W,F0 B x)
  {y:M8}(k:y∈wLie G 2)(s:Gk B y)
  {x:M8}(e:x∈W):⁅y,x⁆∈W:=by
 let U:=W.map (F7 B)
 have u (g:G):Em 2 (GM G g)∈pr U.dualCoannihilator:=by
  obtain⟨c,l⟩:=j g
  intro v d
  rw[AQ] at d ⊢
  rintro _ ⟨z,b,rfl⟩
  have f:=n g⁻¹ z b
  rw[II] at f
  change F7 B z (Em 2 g.val.toLinearMap v)=0
  rw[Mg (a z b) _ _ l (a _ f) (λ t=>g.val.apply_symm_apply (z (g.val t))),
   d _ ⟨_,f,rfl⟩,mul_zero]
 have ht:F7 B (x*y-y*x)∈U:=by
  rw[<-Subspace.dualCoannihilator_dualAnnihilator_eq (W:=U),mem_dualAnnihilator]
  intro v d
  rw[aw (a x e) s]
  exact(AQ _).mp (k.2 _ u _ d) _ ⟨_,e,rfl⟩
 obtain⟨z,b,i⟩:=ht
 rw[Rd,<-EQ,<-ai (a _ b) (Mh (a x e) s) i]
 exact W.neg_mem b
lemma od[Ft G]{L:LS C M8}[Bp C L]
  (f:free8 L)(n:norm8 G L)(l:L≤wLie G 2)
  (e:GO L B.toLinearMap)(s:∀v w,B v w=B w v):
  Fr C L∣Nc G:=by
 have:NO L:=IsSimple.nontrivial C L
 apply dim_dvd_card (HX n)
 intro W c
 have d:∀x∈W.map L.toSubmodule.subtype,F0 B x:=by
  rintro _ ⟨x,a,rfl⟩ v w
  exact(e x v w).trans (Ca Ng (s v (x.val w)))
 have i:norm8 G (W.map L.toSubmodule.subtype):=by
  rintro g _ ⟨x,a,rfl⟩
  exact⟨HX n g x,c g x a,rfl⟩
 have j:∀(y x:L),x∈W->⁅y,x⁆∈W:=by
  intro y x a
  have ht:=as (L9 f n e) i d (l y.property) (e y)
   (x:=x.val) ⟨x,a,rfl⟩
  obtain⟨z,k,b⟩:=ht
  exact(show z=⁅y,x⁆ from Se b)▸k
 let J:Bs C L:=⟨W,λ{x y}=>j x y⟩
 exact(Ch J).imp (Ca AP)
  (Ca AP)
end
section
open Module Submodule
variable{J U:Type}[Gr J][Ft J][AG U][Mo C U]
def cG(R:J→*(U ≃ₗ[C] U))(W:Sm C U):=
 ∀g:J,∀v∈W,R g v∈W
def Gd(R:J→*(U ≃ₗ[C] U)):=
 ⨅W:Sm C U,⨅(_:cG R W),pr W
variable{R:J→*(U ≃ₗ[C] U)}{W:Sm C U}
omit [Ft J] in
lemma JS{X:End C U}(x:X∈Gd R)(w:cG R W):
  X∈pr W:=by
 unfold Gd at x
 exact(iInf_le_of_le W (iInf_le_of_le w lr):
  Gd R≤pr W) x
lemma Tg(w:cG R W):
  ∃p:End C U,(∀v,p v∈W)∧(∀v∈W,p v=v)∧
   ∀X∈Gd R,∀v,p (X v)=X (p v):=by
 classical
 let:=Ff J
 obtain⟨u,c⟩:=W.subtype.exists_leftInverse_of_injective W.ker_subtype
 let q:=W.subtype.comp u
 have j (v) (b:v∈W):q v=v:=
  Ca Sv (Lf c (⟨v,b⟩:W))
 let p:End C U:=(FC J:C)⁻¹•∑g:J,
  (R g⁻¹).toLinearMap.comp (q.comp (R g).toLinearMap)
 have e (v):p v=(FC J:C)⁻¹•∑g:J,R g⁻¹ (q (R g v)):=by
  simp only[p,La,Ad,Ay,LC]
 have d (v:U):p v∈W:=by
  rw[e]
  exact W.smul_mem _ (W.sum_mem (λ g _=>w _ _ (u _).property))
 have f (v:U) (b:v∈W):p v=v:=by
  rw[e]
  have k (g:J):R g⁻¹ (q (R g v))=v:=by
   rw[j _ (w _ v b),<-LA,<-Mm,Ic,MO];rfl
  simp only[k,fC,FU,<-nN C]
  exact iS (by exact_mod_cast FZ (α:=J)) v
 have l:cG R p.ker:=by
  intro g v b
  rw[LK] at b ⊢
  rw[<-(R g).map_zero,<-b,e,e,Ms,mS]
  congr 1
  apply EF (Equiv.mulRight g)
  intro a
  change R a⁻¹ (q (R a (R g v)))=R g (R (a*g)⁻¹ (q (R (a*g) v)))
  rw[<-LA (R g),<-Mm,Mr,Ml,
   Mm,LA]
 refine⟨p,d,f,λ X i v=>?_⟩
 have c:=JS i l (v-p v) (LK.mpr (by rw[MS,f _ (d _),ss]))
 rw[LK,MS,MS,f _ (JS i w _ (d v)),Sz] at c
 exact c
end
section
open Module Submodule
variable{J U:Type}[Gr J][Ft J][AG U][Mo C U]
 {R:J→*(U ≃ₗ[C] U)}{W Y:Sm C U}
def gG(R:J→*(U ≃ₗ[C] U))(w:U):=
 ∀W:Sm C U,w∈W->(∀X∈Gd R,X∈pr W)->W=⊤
structure dG(R:J→*(U ≃ₗ[C] U))(Y:Sm C U):Prop where
 gen:∃w:U,gG R w∧∀p:End C U,
  (∀X∈Gd R,∀v,p (X v)=X (p v))->p w∈Y
lemma dG.strict(h:dG R Y){Z:Sm C U}
  (d:cG R W)(z:cG R Z)(b:W<Z):
  W⊓Y<Z⊓Y:=by
 obtain⟨w,g,y⟩:=h.gen
 obtain⟨p,e,f,c⟩:=Tg z
 refine lt_iff_le_not_ge.mpr ⟨inf_le_inf b.le lr,λ ht=>b.not_ge ?_⟩
 have i:W.comap p=⊤:=by
  refine g _ (ht (show p w∈Z⊓Y from⟨e _,y p c⟩)).1 ?_
  intro X x v a
  rw[mem_comap,c X x]
  exact JS x d _ a
 intro v a
 rw[<-f v a]
 exact(show v∈W.comap p by rw[i];trivial)
lemma dG.ir[FD C U](h:dG R Y)(d:Fr C Y≤1):
  irFamily R:=by
 intro W w
 by_cases a:W=⊥
 ·exact .inl a
 right
 by_contra ht
 have e:=AF (h.strict
  (show cG R ⊥ from λ g v b=>by rw[show v=0 from b,Mz];exact zero_mem _)
  w (BB.mpr a))
 have c:=AF (h.strict w (λ _ _ _=>mem_top)
  (ES.mpr ht))
 rw[top_inf_eq] at c
 omega
end
section
open Module LieModule LieAlgebra LieAlgebra.IsKilling
variable{L V:Type}[Lr L][Ac C L][FD C L]
 [Lk C L]{H:LS C L}[H.IsCartanSubalgebra]
 [AG V][Mo C V][Lm L V][LM C L V]
variable[FD C V][NO V][Li C L V]
 {B:V ≃ₗ[C] Md C V}{a b:Md C H}
open Submodule
omit [NO V] [Li C L V] in
lemma min_basis(h:Min8 (Ls H) (supportC H V))
  (d:Fr C V=8):
  ∃v:Mb (supportC H V) C V,∀i,eV H i.val (v i):=by
 classical
 let S:=supportC H V
 have:Ft S:=(cc H V).1
 let:=Ff S
 choose v n c using λ i:S=>(show ∃v:V,v≠0∧eV H i.val v from i.property)
 have f:LI C v:=wL (λ t:H=>toEnd C L V t.val) v
  (λ i:S=>i.val) c n (λ _ _ e=>Se (lE (Cf e)))
 have g:FC S=Fr C V:=by
  rw[<-NC,NE,h.card,d]
 let b:=bF v f g
 exact⟨b,λ i=>by simpa[b] using c i⟩
omit [NO V] [Li C L V] [FD C V] [LM C L V] in
lemma Mx(h:Min8 (Ls H) (supportC H V))(c:a∈supportC H V):
  cM (Ls H) (supportC H V) a:=by
 refine⟨c,?_⟩
 exact h.orb.trans c (λ b=>cD (Ls H) b b≤cD (Ls H) a a)
  lr (λ i b _ d=>by rw[cD.inv];exact d)
omit [NO V] in
lemma Tj(h:Min8 (Ls H) (supportC H V))
  {v u:V}(j:v≠0)(ev:eV H a v)(s:u≠0)(eu:eV H b u)
  (t:cS (Ls H) (supportC H V) a b):
  ∃x:L,⁅x,v⁆=u∧∀c:Md C H,c≠a->∀w:V,eV H c w->⁅x,w⁆=0:=by
 have k:a∈supportC H V:=⟨v,j,ev⟩
 have l:b∈supportC H V:=⟨u,s,eu⟩
 obtain⟨m,i,d,y⟩:=t
 obtain⟨x,z,f,g⟩:=I1 h j ev l (h.VV k m.symm ⟨i,d⟩)
 obtain⟨r,A⟩:=Hm (Mx h l) g f eu
 refine⟨r•x,by rw[smul_lie,A],?_⟩
 intro c n w o
 rw[smul_lie]
 suffices ⁅x,w⁆=0 by rw[this,SZ]
 by_contra p
 let P:=Ls H
 have ht:=h.lab i _ (show b-a+c∈supportC H V from⟨_,p,Ga z o⟩)
 have E:=h.signed (a:=a) (i:=i) ⟨k,(cF i).not.mp (d.trans_ne m.symm)⟩
 have q:P.coroot' i b=- P.coroot' i a:=by rw[<-d,cs]
 have D:P.coroot' i c=0∨P.coroot' i c=- P.coroot' i a:=by
  by_cases e:c=b
  ·exact .inr (e▸q)
  exact .inl ((cF i).mp (y c ⟨w,λ h=>p (by rw[h,Lz]),o⟩ n e))
 unfold P at q D
 simp only[mA,MS] at ht
 grind
end
section
open Module Submodule exteriorPower
variable{G:Sg Fh}{n:ℕ}{I:Type}
abbrev WR(G:Sg Fh)(n:ℕ):=Ow n G.subtype
lemma WO{x:M8}(a:x∈wLie G n):Wd n x∈Gd (WR G n):=by
 simp only[Gd,Algebra.mem_iInf]
 exact λ W h=>a.2 W (λ g v b=>h g v b)
lemma Wt(b:Mb I C E8)(W:Sm C (⋀[C]^n E8))
  (h:∀a:Fin n->I,Ah C n (b∘a)∈W):W=⊤:=by
 apply Tu
 rw[<-ιMulti_span_of_span C n E8 b.span_eq,Aj]
 rintro _ ⟨x,c,rfl⟩
 choose a d using λ i=>c (sS i)
 rw[show x=b∘a from(funext d).symm]
 exact h a
abbrev w2(v u:E8):=Ah C 2 ![v,u]
lemma Wc(u v:E8):w2 u v=-w2 v u:=by
 rw[Ez]
 have e:![v,u]=![u,v]∘Es (0:Fin 2) 1:=by funext i;fin_cases i<;>simp
 unfold w2
 rw[e]
 exact AS _ _ (by decide)
lemma wD(x:M8)(u v:E8):
  Wd 2 x (w2 u v)=w2 (x u) v+w2 u (x v):=by
 unfold w2
 rw[Wa,Bi]
 congr 2<;>funext i<;>fin_cases i<;>simp
lemma W0(u:E8):w2 0 u=0∧w2 u 0=0∧w2 u u=0:=
 ⟨AZ _ 0 rfl,AZ _ 1 rfl,
  AE _ _ (show ![u,u] 0=![u,u] 1 from rfl)
   (by decide:(0:Fin 2)≠1)⟩
end
section
open Module Submodule exteriorPower
variable{G:Sg Fh}{I:Type}(b:Mb I C E8)
def allSteps(G:Sg Fh)(b:Mb I C E8):=
 ∀i j,i≠j->∃x∈wLie G 2,x (b i)=b j∧∀k,k≠i->x (b k)=0
lemma sg(h:allSteps G b)(i j:I)(n:i≠j):
  gG (WR G 2) (w2 (b i) (b j)):=by
 intro W w s
 have ht (x y:I) (f:x≠y) (e:w2 (b x) (b y)∈W) (z:I):
   w2 (b z) (b y)∈W:=by
  by_cases c:x=z
  ·rwa[<-c]
  obtain⟨T,g,k,l⟩:=h x z c
  have:=s _ (WO g) _ e
  rwa[wD,k,l y f.symm,(W0 _).2.1,Az] at this
 have u:=ht i j n w
 refine Wt b W λ a=>?_
 have e:b∘a=![b (a 0),b (a 1)]:=by funext i;fin_cases i<;>rfl
 rw[e]
 change w2 (b (a 0)) (b (a 1))∈W
 by_cases d:a 0=j
 ·rw[d,Wc]
  exact W.neg_mem (u _)
 rw[Wc]
 exact W.neg_mem (ht j _ (Ns d) (by rw[Wc];exact W.neg_mem (u _)) _)
lemma Tk(h:allSteps G b){i j k l:I}(r:i≠j)(s:i≠k)
  (v:j≠l)(w:k≠l)(m:k≠j):
  dG (WR G 2) (C ∙ w2 (b i) (b j)):=by
 obtain⟨x,z,d,c⟩:=h k i s.symm
 obtain⟨y,A,e,f⟩:=h l j v.symm
 let F:=Wd 2 x*Wd 2 y
 let W:=C ∙ w2 (b i) (b j)
 have ht:W.comap F=⊤:=by
  refine Wt b _ λ a=>?_
  rw[show b∘a=![b (a 0),b (a 1)] by funext i;fin_cases i<;>rfl]
  change Wd 2 x (Wd 2 y (w2 (b (a 0)) (b (a 1))))∈W
  have g:w2 (b i) (b j)∈W:=Au _
  have B:w2 (b j) (b i)∈W:=by rw[Wc];exact W.neg_mem g
  have q (t u):Wd 2 x (w2 (y (b t)) (b u))∈W:=by
   by_cases n:t=l
   ·rw[n,e,wD,c j m.symm,(W0 _).1,Za]
    by_cases o:u=k
    ·rwa[o,d]
    rw[c _ o,(W0 _).2.1]
    exact W.zero_mem
   rw[f _ n,(W0 _).1,Mz]
   exact W.zero_mem
  rw[wD,mA,Wc (b (a 0)),MN]
  exact W.add_mem (q _ _) (W.neg_mem (q _ _))
 have g:F (w2 (b k) (b l))=w2 (b i) (b j):=by
  unfold F
  rw[Ma,wD,f k w,e,(W0 _).1,Za,wD,d,
   c j m.symm,(W0 _).2.1,Az]
 refine⟨_,sg b h i j r,λ p D=>?_⟩
 change p (w2 (b i) (b j))∈W
 rw[<-g,D F ((Gd _).mul_mem (WO z) (WO A))]
 exact(show p (w2 (b k) (b l))∈W.comap F by rw[ht];trivial)
end

-- A simplex would make the exterior square irreducible. Exclude the
-- orthogonal case by divisibility and recover a symplectic form in the
-- remaining case. Its skew operators fill the Lie algebra by dimension.
section
open Module LieAlgebra LieAlgebra.IsKilling Submodule
variable{G:Sg Fh}[Ft G]{L:LS C M8}
 [Lk C L][Bp C L]
 {H:LS C L}[H.IsCartanSubalgebra]
omit [Bp C L] in
lemma no_simplex[Li C L E8](h:Large G)(g:L≤wLie G 2)
  (m:Min8 (Ls H) (supportC H E8))(s:simplexC (Ls H) (supportC H E8)):
  False:=by
 obtain⟨b,a⟩:=min_basis m (VD 8)
 have ht:allSteps G b:=by
  intro i j n
  obtain⟨x,c,d⟩:=Tj m (b.ne_zero i) (a i) (b.ne_zero j) (a j)
   (s _ i.property _ j.property (λ e=>n (Se e)))
  exact⟨x.val,g x.property,c,λ k o=>
   d _ (λ e=>o (Se e)) _ (a k)⟩
 have y:Ft (supportC H E8):=m.orb.fin
 obtain⟨i,j,k,l,_,_,_,_,c,d,_,p,r,t⟩:=DR
  (Set.finite_univ (α:=supportC H E8))|>.mp
  (by rw[sU,NE,m.card];decide)
 have f:=(Tk b ht c d r t p.symm).ir
  ((Hx (B5 _)).trans (by rw[Ag]))
 obtain⟨W,u,w,v⟩:=split_wedge G.subtype (VD 8) (smooth_seven h.sm) 2 (.inl rfl)
 exact(f W v).elim u w
def Fw(B:fO):=∀u v,B u v=-B v u
lemma wide_end(h:Large G)(f:free8 L)(n:norm8 G L)
  (l:L≤wLie G 2)(w:wide (Ls H)):
  Fr C L=36∧∃B:fO,RE G B∧Fw B∧∀x∈L,Gk B x:=by
 have:=JK (L:=L) f
 have:(Ls H).IsIrreducible:=AY.mpr Ii
 have m:=min_support (V:=E8) w (VD 8)
 obtain⟨a,b⟩:=m.orb.ne
 have ht:Fr C L=Fr C (Md C H)+Nc H.root:=by
  rw[SE,RD H]
 rcases m.kinds b with s|⟨s,d⟩|⟨s,d⟩
 ·exact(no_simplex h l m s).elim
 ·obtain⟨B,c⟩:=cb (Mx m b) (s a b).1
  exact⟨ht.trans d,B,L9 f n (B:=B) c,S9 m (Mx m b) s (B:=B) c,
   λ x e=>c ⟨x,e⟩⟩
 obtain⟨B,c⟩:=cb (Mx m b) s.1
 have g:=od f n l (B:=B) c (S8 m (Mx m b) s (B:=B) c)
 exact(smooth_seven h.sm (dT (by rwa[ht]) g)).elim
end
section
open Module Submodule exteriorPower
variable{B:fO}{L:LS C M8}{x:M8}
lemma WA(u v w:E8):w2 (u+v) w=w2 u w+w2 v w:=
 (Ah C 2).map_vecCons_add ![w] u v
lemma ws(c:C)(u v:E8):w2 (c•u) v=c•w2 u v:=
 (Ah C 2).map_vecCons_smul ![v] c u
def Wf(p:Md C (⋀[C]^2 E8)):E8→ₗ[C] Md C E8:=
 LinearMap.mk₂ C (λ u v=>p (w2 u v))
  (λ u v w=>by rw[WA,mA])
  (λ c v w=>by rw[ws,Ms])
  (λ u v w=>by rw[Wc u,WA,MN,mA,Wc u,Wc u,MN,MN,Na])
  (λ c v w=>by rw[Wc v,ws,MN,Ms,Wc v,MN,SN])
lemma Tx(B:fO):Fs (F7 B):=by
 intro f
 let x:=B.symm.toLinearMap.comp (Wf f)
 have e (u v:E8):B (x u) v=f (w2 u v):=by
  rw[show B (x u)=Wf f u from B.apply_symm_apply _];rfl
 have a:F0 B x:=by intro v w;rw[e,e,Wc v,MN]
 refine⟨(2:C)⁻¹•x,?_⟩
 rw[Ms]
 apply EE
 apply aE
 intro v
 change(2:C)⁻¹•F7 B x (Ah C 2 v)=f (Ah C 2 v)
 rw[ae a,e,SM,iL (by norm_num)]
 unfold w2
 rw[show ![v 0,v 1]=v by funext i;fin_cases i<;>rfl]
lemma dK(a:Fw B):x∈(F7 B).ker↔Gk B x:=by
 rw[LK]
 have e (v:Fin 2->E8):F7 B x (Ah C 2 v)=
   B (x (v 0)) (v 1)-B (x (v 1)) (v 0):=
  AI (HY B x) v
 constructor
 ·intro b u v
  have ht:=e ![u,v]
  rw[b,Ai] at ht
  exact(Sz.mp ht.symm).trans (a _ _)
 intro h
 apply EE
 apply aE
 intro v
 change F7 B x (Ah C 2 v)=0
 rw[e,h (v 0),a (x (v 1)),ss]
lemma Ty(a:Fw B)(ht:∀x∈L,Gk B x)(d:Fr C L=36):
  x∈L↔Gk B x:=by
 have r:=(F7 B).finrank_range_add_finrank_ker
 rw[Tp.mpr (Tx B),FT,SE,
  eE,VD,Module.finrank_linearMap,VD] at r
 have e:L.toSubmodule=(F7 B).ker:=
  sL (λ x b=>(dK a).mpr (ht x b)) (by
   change _≤Fr C L
   rw[show(8:ℕ).choose 2=28 by decide] at r
   omega)
 change x∈L.toSubmodule↔_
 rw[e,dK a]
end
section
open Module Submodule
variable{J U:Type}[Gr J][Ft J][AG U][Mo C U]
 {R:J→*(U ≃ₗ[C] U)}{W Y:Sm C U}
omit [Ft J] in
def cG.rep(h:cG R W):J→*(W ≃ₗ[C] W) where
 toFun g:=lM ((R g).toLinearMap.restrict (h g))
  ((R g⁻¹).toLinearMap.restrict (h g⁻¹)) (by
   ext x
   change R g (R g⁻¹ x.val)=_
   rw[<-LA,<-Mm,MC,MO];rfl) (by
   ext x
   change R g⁻¹ (R g x.val)=_
   rw[<-LA,<-Mm,Ic,MO];rfl)
 map_one':=Et λ x=>Se (show R 1 x.val=x.val by rw[MO];rfl)
 map_mul' g t:=Et λ x=>Se (show R (g*t) x.val=R g (R t x.val)
  by rw[Mm];rfl)
omit [Ft J] in
lemma cG.image(h:cG R W){Z:Sm C W}
  (z:cG h.rep Z):cG R (Z.map W.subtype):=by
 rintro g _ ⟨v,a,rfl⟩
 exact⟨h.rep g v,z g v a,rfl⟩
lemma cG.dvd[FD C U](h:cG R W)(n:W≠⊥)
  (e:∀Z<W,cG R Z->Z=⊥):Fr C W∣Nc J:=by
 have:=Sb.mpr n
 apply dim_dvd_card h.rep
 intro Z z
 rcases lt_or_eq_of_le (map_subtype_le W Z) with ht|ht
 ·left
  apply(E9 (injective_subtype W))
  rw[Submodule.map_bot]
  exact e _ ht (h.image z)
 right
 apply(E9 (injective_subtype W))
 rwa[EK,range_subtype]
end
section
open Module Submodule
abbrev PI(n:ℕ):=Fin n×Bool
abbrev IX:=PI 4
variable{n:ℕ}{B:fO}
def Fk(i:PI n):PI n:=(i.1,!i.2)
def PC(i:PI n):C:=if i.2 then -1 else 1
def pairedB(B:fO)(b:PI n->E8):=
 ∀i j,B (b i) (b j)=if j=Fk i then PC i else 0
lemma oT(i:PI n):Fk (Fk i)=i:=by simp[Fk]
lemma Od(i:PI n):Fk i≠i:=by rcases i with⟨i,s⟩;simp[Fk]
lemma Mj(i j:PI n):Fk i=Fk j↔i=j:=
 (show Cj (@Fk n) from oT).injective.eq_iff
lemma PN(i:PI n):PC i≠0:=by unfold PC;split<;>norm_num
lemma ar(a:Fw B)(x):B x x=0:=
 by linear_combination a x x/2
variable{b:PI n->E8}
lemma pairedB.indep(h:pairedB B b):LI C b:=by
 rw[lS]
 intro i
 let f:=B (b (Fk i))
 have ht:Al C (b '' (SU \ {i}))≤f.ker:=by
  apply Aj.mpr
  rintro _ ⟨j,a,rfl⟩
  change B (b (Fk i)) (b j)=0
  rw[h,oT,IN (show j≠i from a.2)]
 intro m
 have e:B (b (Fk i)) (b i)=0:=ht m
 rw[h,oT,IP rfl] at e
 exact PN _ e
def G9(B:fO)(b:PI n->E8)(x:E8):=
 x-∑i,(B x (b (Fk i))/PC i)•b i
lemma pairedB.cut(h:pairedB B b)(x:E8)(i:PI n):
  B (G9 B b x) (b i)=0:=by
 unfold G9
 rw[MS,mS,Xt,Ad,AB (Fk i)]
 ·rw[Ms,La,SM,h,oT,IP rfl,Dc _ (PN _),ss]
 ·intro j _ a
  rw[Ms,La,h,IN (λ e=>a (by rw[e,oT])),SZ]
 simp
end
section
open Module Submodule
variable{J:Type}[Gr J][Ft J]{n:ℕ}{B:fO}{b:PI n->E8}
 {G:Sg Fh}(ι:J→*G)
def dC(T:J→*M8)(x:E8):=∃w:We T,x∈WS T w.val
lemma Mv(r:RE G B)(h:pairedB B b)
  (a:∀i,dC ((GM G).comp ι) (b i))
  {x:E8}(o:dC ((GM G).comp ι) x):
  dC ((GM G).comp ι) (G9 B b x):=by
 let T:=(GM G).comp ι
 obtain⟨w,p⟩:=o
 refine⟨w,(Wm T).mpr λ g=>?_⟩
 obtain⟨c,s⟩:=r (ι g)
 have d:=(Wm T).mp p g
 unfold G9
 rw[MS,mS,d,BZ,A8]
 congr 1
 refine Fc rfl λ i _=>?_
 by_cases f:B x (b (Fk i))=0
 ·rw[f,zero_div,Zs,Mz,SZ]
 obtain⟨u,j⟩:=a i
 obtain⟨v,t⟩:=a (Fk i)
 have l (z:E8) (k:We T) (y:T g z=k.val g•z) (A:B z (b (Fk i))≠0):
   k.val g*v.val g=c:=by
  have m:B (T g z) (T g (b (Fk i)))=c*B z (b (Fk i)):=s _ _
  rw[y,(Wm T).mp t g,Ms B,La,Ms,SM,SM,
   <-MA] at m
  exact mC A m
 have e:=mC (Wn _ v g) ((l _ u ((Wm T).mp j g)
  (by rw[h,IP rfl];exact PN _)).trans (l _ w d f).symm)
 rw[Ms,(Wm T).mp j g,e,smul_comm]
end
section
open Module Submodule
variable{J:Type}[Gr J][Ft J]{n:ℕ}{B:fO}{b:PI n->E8}
 {G:Sg Fh}(ι:J→*G)
lemma Tz(r:RE G B)
  (f:∀a b:J,a*b=b*a)(h:pairedB B b)(t:n<4)
  (c:∀i,dC ((GM G).comp ι) (b i)):
  ∃x y,dC ((GM G).comp ι) x∧dC ((GM G).comp ι) y∧B x y=1∧
   ∀i,B x (b i)=0∧B y (b i)=0:=by
 let T:=(GM G).comp ι
 obtain⟨u,w,m⟩:=Ht T f
 have d (k):dC T (u k):=⟨w k,(Wm T).mpr (λ g=>m g k)⟩
 obtain⟨i,o⟩:∃i,G9 B b (u i)≠0:=by
  by_contra! e
  have ht:Al C (Sr b)=⊤:=by
   apply Tu
   rw[<-u.span_eq,Aj]
   rintro _ ⟨i,rfl⟩
   have v:=Sz.mp (e i)
   rw[v]
   exact sum_mem λ j _=>smul_mem _ _ (Ss (sS j))
  have v:=fc h.indep
  rw[ht,FT,VD] at v
  simp only[PI,fP,FF,Fb] at v
  omega
 let x:=G9 B b (u i)
 obtain⟨j,p⟩:∃j,B x (u j)≠0:=by
  by_contra! e
  exact o (B.injective (by rw[Mz];exact u.ext e))
 let y:=G9 B b (u j)
 have e:B x y=B x (u j):=by
  unfold y
  unfold G9
  rw[MS,mS,Fz (λ k _=>by rw[Ms,show B x (b k)=0 from h.cut _ _,SZ]),B4]
 obtain⟨k,s⟩:=Mv ι r h c (d j)
 refine⟨x,(B x (u j))⁻¹•y,Mv ι r h c (d i),
  ⟨k,smul_mem _ _ s⟩,?_,λ l=>⟨h.cut _ _,?_⟩⟩
 ·rw[Ms,e,SM,ic p]
 rw[Ms,La,show B y (b l)=0 from h.cut _ _,SZ]
lemma TD(k:RE G B)(d:Fw B)(l:∀a b:J,a*b=b*a)
  (m:n≤4):
  ∃b:PI n->E8,pairedB B b∧∀i,dC ((GM G).comp ι) (b i):=by
 induction n with
 | zero=>
  exact⟨0,λ i=>Fin.elim0 i.1,λ i=>Fin.elim0 i.1⟩
 | succ n ih=>
  obtain⟨b,e,g⟩:=ih (by omega)
  obtain⟨x,y,o,p,t,c⟩:=Tz ι k l e m g
  let f:Fin (n+1)->Bool->E8:=
   Cb (λ s=>if s then y else x) (λ j s=>b (j,s))
  refine⟨λ i=>f i.1 i.2,?_,?_⟩
  ·rintro⟨i,r⟩ ⟨j,s⟩
   cases i using Cb<;>cases j using Cb
   ·cases r<;>cases s<;>simp[f,PC,Fk,t,ar d,d y x]
   ·cases r<;>simp[f,Fk,(c _).1,(c _).2]
   ·rw[d]
    cases s<;>simp[f,Fk,(c _).1,(c _).2,Ns (Fin.succ_ne_zero _)]
   unfold pairedB at e
   simp[f,e,Fk,PC]
  rintro⟨i,s⟩
  cases i using Cb
  ·cases s<;>simp[f,o,p]
  exact g _
lemma pB(r:RE G B)(d:Fw B)(e:∀a b:J,a*b=b*a):
  ∃b:Mb IX C E8,pairedB B b∧∀i,dC ((GM G).comp ι) (b i):=by
 obtain⟨f,c,h⟩:=TD ι r d e (le_refl 4)
 exact⟨bF f c.indep (by rw[VD];simp[IX,PI]),
  by simpa only[CF] using c,
  by simpa only[CF] using h⟩
end
section
open Module exteriorPower
abbrev W4:=⋀[C]^4 E8
abbrev w4(v w x y:E8):=Ah C 4 ![v,w,x,y]
lemma wl(v w x y:E8):w4 v w x y=-w4 w v x y:=by
 rw[Ez]
 have e:![w,v,x,y]=![v,w,x,y]∘Es (0:Fin 4) 1:=by funext i;fin_cases i<;>simp[Ed]
 unfold w4
 rw[e]
 exact AS _ _ (by decide)
lemma WM(v w x y:E8):w4 v w x y=-w4 v x w y:=by
 rw[Ez]
 have e:![v,x,w,y]=![v,w,x,y]∘Es (1:Fin 4) 2:=by funext i;fin_cases i<;>simp[Ed]
 unfold w4
 rw[e]
 exact AS _ _ (by decide)
lemma wR(v w x y:E8):w4 v w x y=-w4 v w y x:=by
 rw[Ez]
 have e:![v,w,y,x]=![v,w,x,y]∘Es (2:Fin 4) 3:=by funext i;fin_cases i<;>simp[Ed]
 unfold w4
 rw[e]
 exact AS _ _ (by decide)
lemma WP(v w x y:E8):w4 v w x y=w4 x y v w:=by
 rw[WM v w,wl v x,wR x v,WM x v]
 abel
lemma TG(v w x y:E8)(c:C):w4 (c•v) w x y=c•w4 v w x y:=
 (Ah C 4).map_vecCons_smul ![w,x,y] c v
lemma TH(v w x y:E8)(c:C):w4 v (c•w) x y=c•w4 v w x y:=by
 rw[wl,TG,wl v w,SN]
lemma Wz(u v w:E8):
  w4 0 u v w=0∧w4 u 0 v w=0∧w4 u v 0 w=0∧w4 u v w 0=0:=
 ⟨AZ _ 0 rfl,AZ _ 1 rfl,
  AZ _ 2 rfl,AZ _ 3 rfl⟩
lemma WD(u v w:E8):
  w4 u u v w=0∧w4 u v v w=0∧w4 u v w w=0:=
 ⟨AE _ _ (show ![u,u,v,w] 0=![u,u,v,w] 1 from rfl)
  (by decide:(0:Fin 4)≠1),
  AE _ _ (show ![u,v,v,w] 1=![u,v,v,w] 2 from rfl)
  (by decide:(1:Fin 4)≠2),
  AE _ _ (show ![u,v,w,w] 2=![u,v,w,w] 3 from rfl)
  (by decide:(2:Fin 4)≠3)⟩
lemma wd(X:M8)(u v w z:E8):
  Wd 4 X (w4 u v w z)=w4 (X u) v w z+w4 u (X v) w z+
   w4 u v (X w) z+w4 u v w (X z):=by
 unfold w4
 rw[Wa,CS]
 repeat' first|apply congrArg₂ (·+·)|(apply Ca (Ah C 4);funext i;fin_cases i<;>simp)
end

-- Full symplectic action on the fourth exterior power would force an
-- irreducible constituent of dimension 42. Hence the two Lie algebras
-- for degrees two and four have zero intersection.
section
open Module Submodule
def HZ(B:fO)(u v:E8):M8:=
 (B u).smulRight v+(B v).smulRight u
lemma JU{B:fO}(a:Fw B)(u v:E8):Gk B (HZ B u v):=by
 intro x y
 simp only[HZ,lA,Ae,mA,Ms,
  La,SM]
 rw[a x v,a x u]
 ring
abbrev pe(b:IX->E8)(i:Fin 4):=b (i,false)
abbrev pf(b:IX->E8)(i:Fin 4):=b (i,true)
def GF(B:fO)(b:IX->E8)(i j:Fin 4):=
 - HZ B (pf b i) (pe b j)
variable{B:fO}{b:IX->E8}{G:Sg Fh}{n:ℕ}{i j k l:Fin 4}
def spMoves(G:Sg Fh)(n:ℕ)(B:fO):=
 ∀x,Gk B x->x∈wLie G n
lemma pairedB.act(h:pairedB B b)(i j k:IX):
  HZ B (b i) (b j) (b k)=
  (if k=Fk i then PC i else 0)•b j+(if k=Fk j then PC j else 0)•b i:=by
 simp only[HZ,lA,Ae,h i,h j]
lemma spMoves.op(h:spMoves G n B)(a:Fw B)(b:IX->E8)(i j):
  Wd n (GF B b i j)∈Gd (WR G n):=
 WO ((wLie G n).neg_mem (h _ (JU a _ _)))
lemma pairedB.e(h:pairedB B b)(i j k):
  GF B b i j (pe b k)=if k=i then pe b j else 0:=by
 simp[GF,pe,pf,h.act,Fk,PC];split<;>simp
lemma pairedB.f(h:pairedB B b)(i j k):
  GF B b i j (pf b k)=if k=j then -pf b i else 0:=by
 simp[GF,pe,pf,h.act,Fk,PC];split<;>simp
def F9(i:Fin 4)(k:IX):=if k.1=i then PC k else 0
lemma pairedB.chart(h:pairedB B b)(i k):
  GF B b i i (b k)=F9 i k•b k:=by
 rcases k with⟨j,s⟩
 cases s
 ·change GF B b i i (pe b j)=_
  rw[h.e]
  by_cases e:j=i<;>simp[F9,PC,e,pe]
 change GF B b i i (pf b j)=_
 rw[h.f]
 by_cases e:j=i<;>simp[F9,PC,e,pf]
end
section
open Module Submodule exteriorPower
variable{B:fO}{b:IX->E8}{G:Sg Fh}{i j k l:Fin 4}
abbrev Pq(b:IX->E8)(i j:Fin 4):=
 w4 (pe b i) (pf b i) (pe b j) (pf b j)
lemma GP(b:IX->E8)(i j):Pq b i j=Pq b j i:=WP ..
lemma Hy(b:IX->E8)(i):Pq b i i=0:=by
 unfold Pq
 rw[WM,(WD _ _ _).1,B1]
lemma wN(u v w z:E8):w4 u (-v) w z=-w4 u v w z:=by
 have h:=(Ah C 4).map_update_neg ![u,v,w,z] 1 v
 exact h
abbrev cU(B:fO)(b:IX->E8)(i j:Fin 4):=
 Wd 4 (GF B b i j)
def TU(B:fO)(b:IX->E8)(i j:Fin 4):End C W4:=
 1-cU B b j i*cU B b i j
lemma pairedB.side(h:pairedB B b)(n:i≠j)(a:k≠i)(c:k≠j):
  TU B b i j (Pq b i k)=Pq b j k∧TU B b i j (Pq b j k)=Pq b i k:=by
 constructor<;>simp[TU,cU,Pq,wd,h.e,h.f,a,c,n,n.symm,Wz,wN]
lemma pairedB.stay(h:pairedB B b)(n:i≠j):
  cU B b i j (Pq b i j)=0:=by
 simp[cU,Pq,wd,h.e,h.f,n,n.symm,Wz]
 rw[WM (pe b j),(WD _ _ _).1,B1,Za,
  WP (pe b i),wN,wR (pe b j)]
 simp[WD]
end
section
open Module Submodule exteriorPower
variable{B:fO}{b:IX->E8}{G:Sg Fh}{i j k l:Fin 4}
lemma pairedB.turn(h:pairedB B b)(n:i≠j)(k l:Fin 4):
  TU B b i j (Pq b k l)=Pq b (Es i j k) (Es i j l):=by
 have ht (t:Fin 4):TU B b i j (Pq b i t)=Pq b j (Es i j t):=by
  by_cases a:t=i
  ·rw[a,Hy,Mz,eL,Hy]
  by_cases c:t=j
  ·rw[c,Er,GP b j i]
   simp[TU,h.stay n]
  rw[En a c]
  exact(h.side n a c).1
 have u (t:Fin 4):TU B b i j (Pq b j t)=Pq b i (Es i j t):=by
  by_cases a:t=i
  ·rw[a,GP b j i,ht,Er,eL,GP b j i]
  by_cases c:t=j
  ·rw[c,Hy,Mz,Er,Hy]
  rw[En a c]
  exact(h.side n a c).2
 by_cases a:k=i
 ·rw[a,ht,eL]
 by_cases c:k=j
 ·rw[c,u,Er]
 by_cases d:l=i
 ·rw[d,GP b k i,ht,eL,GP b j]
 by_cases g:l=j
 ·rw[g,GP b k j,u,Er,GP b i]
 rw[En a c,En d g]
 have z:cU B b i j (Pq b k l)=0:=by
  simp[cU,Pq,wd,h.e,h.f,a,c,d,g,Wz]
 simp[TU,z]
lemma spMoves.turn(h:spMoves G 4 B)(a:Fw B)(b:IX->E8)(i j):
  TU B b i j∈Gd (WR G 4):=
 (Gd _).sub_mem (Gd _).one_mem
  ((Gd _).mul_mem (h.op a b j i) (h.op a b i j))
end
section
open Module Submodule exteriorPower
variable{B:fO}{b:IX->E8}{G:Sg Fh}{i j k l:Fin 4}
abbrev bW(b:IX->E8)(i j k l:IX):=w4 (b i) (b j) (b k) (b l)
lemma Ha(i j:IX)(h:i.1=j.1):i=j∨j=Fk i:=by
 rcases i with⟨i,r⟩
 rcases j with⟨j,s⟩
 change i=j at h
 subst j
 cases r<;>cases s<;>simp[Fk]
lemma Mw{W:Sm C W4}(p:∀i j,Pq b i j∈W)
  (i j:IX):bW b i (Fk i) j (Fk j)∈W:=by
 rcases i with⟨i,r⟩
 rcases j with⟨j,s⟩
 cases r<;>cases s
 ·exact p _ _
 ·rw[bW,wR]
  exact W.neg_mem (p _ _)
 ·rw[bW,wl]
  exact W.neg_mem (p _ _)
 rw[bW,wl,wR,Nn]
 exact p _ _
lemma PG{W:Sm C W4}(d:Fw B)(h:pairedB B b)
  (s:∀x,Gk B x->Wd 4 x∈pr W)
  {i j k l:IX}(c:j.1≠i.1)(f:k.1≠i.1)(g:k.1≠j.1)
  (m:l.1≠i.1)(n:l.1≠j.1)
  (w:bW b i (Fk i) k l∈W):bW b i j k l∈W:=by
 have a {u v:IX} (o:u.1≠v.1):u≠Fk v:=λ e=>o (by rw[e];rfl)
 have ht:=s _ (JU d (b i) (b j)) _ w
 rw[bW,wd] at ht
 simp only[h.act,IN (a c.symm),IN (a f),IN (a g),IN (a m),
  IN (a n),IN (Ns (Od i)),
  IN ((Mj i j).not.mpr (λ e=>c (by rw[e]))),Zs,Za,Az,Wz,
  TH] at ht
 exact(W.smul_mem_iff (PN i)).mp ht
end
section
open Module Submodule exteriorPower
variable{B:fO}{b:IX->E8}{G:Sg Fh}{i j k l:Fin 4}
lemma TJ{W:Sm C W4}(g:Fw B)(h:pairedB B b)
  (s:∀x,Gk B x->Wd 4 x∈pr W)(p:∀i j,Pq b i j∈W)
  (i j k l:IX):bW b i j k l∈W:=by
 have twice (i j k l:IX) (c:i.1=j.1) (a:k.1=l.1):bW b i j k l∈W:=by
  rcases Ha i j c with rfl|rfl
  ·rw[bW,(WD _ _ _).1];exact W.zero_mem
  rcases Ha k l a with rfl|rfl
  ·rw[bW,(WD _ _ _).2.2];exact W.zero_mem
  exact Mw p _ _
 have one (i j k l:IX) (d:k.1=l.1):bW b i j k l∈W:=by
  by_cases c:j.1=i.1
  ·exact twice _ _ _ _ c.symm d
  by_cases a:k.1=i.1
  ·rcases Ha k l d with rfl|rfl
   ·rw[bW,(WD _ _ _).2.2];exact W.zero_mem
   rcases Ha k i a with rfl|rfl
   ·rw[bW,WM,(WD _ _ _).1,B1];exact W.zero_mem
   rw[bW,wR,WM,(WD _ _ _).1,B1,B1];exact W.zero_mem
  by_cases f:k.1=j.1
  ·rcases Ha k l d with rfl|rfl
   ·rw[bW,(WD _ _ _).2.2];exact W.zero_mem
   rcases Ha k j f with rfl|rfl
   ·rw[bW,(WD _ _ _).2.1];exact W.zero_mem
   rw[bW,wR,(WD _ _ _).2.1,B1];exact W.zero_mem
  exact PG g h s c a f (d.symm.trans_ne a) (d.symm.trans_ne f)
   (twice i _ k _ rfl d)
 by_cases e:k.1=l.1
 ·exact one i j k l e
 by_cases c:j.1=i.1
 ·rw[bW,WP];exact one k l i j c.symm
 by_cases a:k.1=i.1
 ·rw[bW,WM,WP];exact W.neg_mem (one j l i k a.symm)
 by_cases f:k.1=j.1
 ·rw[bW,wl,WM,WP,Nn];exact one i l j k f.symm
 by_cases m:l.1=i.1
 ·rw[bW,wR,WM,WP,Nn];exact one j k i l m.symm
 by_cases n:l.1=j.1
 ·rw[bW,WM];exact W.neg_mem (one i k j l n.symm)
 exact PG g h s c a f m n (by rw[bW,WP];exact one k l i _ rfl)
lemma TK(d:Fw B){b:Mb IX C E8}(h:pairedB B b)
  (m:spMoves G 4 B):gG (WR G 4) (Pq b 0 1):=by
 intro W w s
 have move (i j k) (c:i≠j) (p:Pq b i j∈W):Pq b k j∈W:=by
  by_cases e:k=i
  ·rwa[e]
  by_cases e':k=j
  ·rw[e',Hy];exact W.zero_mem
  have ht:=s _ (m.turn d b i k) _ p
  rwa[h.turn (Ns e),eL,En c.symm (Ns e')] at ht
 have step (i):Pq b i 1∈W:=move 0 1 i (by decide) w
 have p (i j):Pq b i j∈W:=by
  by_cases e:j=1
  ·rw[e];exact step i
  exact move 1 j i (Ns e) (by rw[GP];exact step j)
 refine Wt b W λ a=>?_
 rw[show b∘a=![b (a 0),b (a 1),b (a 2),b (a 3)] by funext i;fin_cases i<;>rfl]
 exact TJ d h (λ x f=>s _ (WO (m x f))) p _ _ _ _
end
section
open Module Submodule exteriorPower
variable{B:fO}{b:IX->E8}{G:Sg Fh}{i j k l:Fin 4}
lemma TL{W:Sm C W4}(p:∀i j,Pq b i j∈W)
  (i j k l:IX)(h:∀t,F9 t i+F9 t j+F9 t k+F9 t l=0):
  bW b i j k l∈W:=by
 have together (u v w:IX) (g:u.1=i.1)
   (m:∀t,F9 t i+F9 t u+F9 t v+F9 t w=0):
   bW b i u v w∈W:=by
  rcases Ha i u g.symm with rfl|rfl
  ·rw[bW,(WD _ _ _).1];exact W.zero_mem
  have z:F9 v.1 i+F9 v.1 (Fk i)=0:=by
   rcases i with⟨x,s⟩
   cases s<;>by_cases e:x=v.1<;>simp[F9,Fk,PC,e]
  have n:w.1=v.1:=by
   by_contra o
   have a:=m v.1
   rw[z,Za] at a
   exact PN v (by simpa[F9,o] using a)
  rcases Ha v w n.symm with rfl|rfl
  ·rw[bW,(WD _ _ _).2.2];exact W.zero_mem
  exact Mw p _ _
 by_cases c:j.1=i.1
 ·exact together _ _ _ c h
 by_cases d:k.1=i.1
 ·rw[bW,WM]
  exact W.neg_mem (together k j l d λ t=>by linear_combination h t)
 by_cases f:l.1=i.1
 ·rw[bW,wR,WM,Nn]
  exact together l j k f λ t=>by linear_combination h t
 exact(PN i (by simpa[F9,c,d,f] using h i.1)).elim
lemma TN(m:Fw B){b:Mb IX C E8}(n:pairedB B b)
  (o:spMoves G 4 B)(p:End C W4)
  (s:∀X∈Gd (WR G 4),∀v,p (X v)=X (p v)):
  p (Pq b 0 1)∈Al C (Sr λ r:Fin 4×Fin 4=>Pq b r.1 r.2):=by
 classical
 let t (a:Fin 4->IX):=Ah C 4 (b∘a)
 let q (i:Fin 4) (a:Fin 4->IX):=∑k,F9 i (a k)
 let S:=Gd (WR G 4)
 let f (a:Fin 4->IX):=if ∀i,q i a=0 then (1:C) else 0
 obtain⟨F,u,e⟩:=Lw S t q (λ i=>cU B b i i) (λ i=>o.op m b i i)
  (λ i a=>we 4 _ (b∘a) (F9 i∘a) (λ k=>n.chart i (a k)))
  f (λ a d w=>by simp only[f,w])
 let W:=Al C (Sr λ r:Fin 4×Fin 4=>Pq b r.1 r.2)
 have ht:W.comap F=⊤:=by
  apply Wt b
  intro a
  change F (t a)∈W
  rw[e]
  by_cases c:∀i,q i a=0
  ·rw[show f a=1 from IP c,one_smul]
   unfold t
   rw[show b∘a=![b (a 0),b (a 1),b (a 2),b (a 3)] by funext i;fin_cases i<;>rfl]
   exact TL (W:=W) (b:=b) (λ i j=>Ss ⟨(i,j),rfl⟩)
    _ _ _ _ (λ i=>by simpa[q,CS] using c i)
  rw[show f a=0 from IN c,Zs]
  exact W.zero_mem
 let a:Fin 4->IX:=![(0,false),(0,true),(1,false),(1,true)]
 have c:∀i,q i a=0:=by
  intro i
  unfold q
  rw[CS]
  change F9 i (0,false)+F9 i (0,true)+F9 i (1,false)+F9 i (1,true)=0
  by_cases x:0=i<;>by_cases y:1=i<;>simp[F9,PC,x,y]
 have g:=s F u (t a)
 rw[e,show f a=1 from IP c,one_smul] at g
 change p (t a)∈W
 rw[g]
 exact(show p (t a)∈W.comap F by rw[ht];trivial)
end
section
open Module Submodule exteriorPower
variable{B:fO}{b:IX->E8}{G:Sg Fh}{i j k l:Fin 4}
def cH(B:fO)(b:IX->E8):End C W4:=
 (1+TU B b 2 3)*(1+TU B b 0 1)
lemma My(h:pairedB B b)(i j:Fin 4):
  cH B b (Pq b i j)=
  Pq b i j+Pq b (Es 0 1 i) (Es 0 1 j)+
   (Pq b (Es 2 3 i) (Es 2 3 j)+
    Pq b (Es 2 3 (Es 0 1 i)) (Es 2 3 (Es 0 1 j))):=by
 rw[cH,Ma,lA,Aa,lA,Aa,
  h.turn (by decide),mA,h.turn (by decide),h.turn (by decide)]
lemma JV(h:pairedB B b)(i j:Fin 4):
  cH B b (Pq b i j)=cH B b (Pq b (Es 0 1 i) (Es 0 1 j))∧
  cH B b (Pq b i j)=cH B b (Pq b (Es 2 3 i) (Es 2 3 j)):=by
 have c (x:Fin 4):Es 0 1 (Es 2 3 x)=
   Es 2 3 (Es 0 1 x):=by revert x;decide
 constructor<;>simp only[My h,c,Equiv.swap_apply_self]<;>abel
lemma TQ(h:pairedB B b):
  ∃Y:Sm C W4,Fr C Y≤3∧
   ∀i j,cH B b (Pq b i j)∈Y:=by
 let f (i j):=cH B b (Pq b i j)
 let S:=({f 0 1,f 2 3,f 0 2}:Set W4)
 let Y:=Al C S
 have d:f 0 1∈Y:=Ss (by simp[S])
 have e:f 2 3∈Y:=Ss (by simp[S])
 have a:f 0 2∈Y:=Ss (by simp[S])
 have c:f 1 2∈Y:=by
  have ee:=(JV h 0 2).1
  exact(show f 0 2=f 1 2 from ee)▸a
 have g:f 0 3∈Y:=by
  have ee:=(JV h 0 2).2
  exact(show f 0 2=f 0 3 from ee)▸a
 have m:f 1 3∈Y:=by
  have ee:=(JV h 1 2).2
  exact(show f 1 2=f 1 3 from ee)▸c
 refine⟨Y,(Hx (by unfold S;toFinite_tac)).trans ?_,?_⟩
 ·unfold S
  exact(Ak _ _).trans (B6
   ((Ak _ _).trans (by rw[Ag])) _)
 intro i j
 unfold f at d e a c g m
 fin_cases i<;>fin_cases j<;>
  first|(rw[Hy,Mz];exact Y.zero_mem)|assumption|(rw[GP];assumption)
lemma TV(a:Fw B)(e:RE G B)(m:spMoves G 4 B):
  ∃Y:Sm C W4,Fr C Y≤3∧dG (WR G 4) Y:=by
 obtain⟨b,c,_⟩:=pB (1:Unit→*G) e a (by simp)
 obtain⟨Y,y,f⟩:=TQ c
 refine⟨Y,y,_,TK a c m,λ p d=>?_⟩
 have z:cH B b (p (Pq b 0 1))∈Y:=by
  have s:Al C (Sr λ r:Fin 4×Fin 4=>Pq b r.1 r.2)≤
    Y.comap (cH B b):=by
   apply Aj.mpr
   rintro _ ⟨⟨i,j⟩,rfl⟩
   exact f i j
  exact s (TN a c m p d)
 have g:cH B b∈Gd (WR G 4):=
  (Gd _).mul_mem ((Gd _).add_mem (Gd _).one_mem (m.turn a b 2 3))
   ((Gd _).add_mem (Gd _).one_mem (m.turn a b 0 1))
 have ht:cH B b (Pq b 0 1)=(4:C)•Pq b 0 1:=by
  rw[My c]
  change Pq b 0 1+Pq b 1 0+(Pq b 0 1+Pq b 1 0)=_
  rw[GP b 1 0]
  module
 rw[<-d _ g,ht,Ms] at z
 exact(Y.smul_mem_iff (by norm_num:(4:C)≠0)).mp z
end
section
open Module Submodule exteriorPower
variable{B:fO}{b:IX->E8}{G:Sg Fh}{i j k l:Fin 4}
abbrev D2:=Md C (⋀[C]^2 E8)
def Jo(B:fO)(p:D2)(v:Fin 4->E8):C:=
 B (v 0) (v 1)*p (w2 (v 2) (v 3))+
 B (v 2) (v 3)*p (w2 (v 0) (v 1)) -
 B (v 0) (v 2)*p (w2 (v 1) (v 3)) -
 B (v 1) (v 3)*p (w2 (v 0) (v 2))+
 B (v 0) (v 3)*p (w2 (v 1) (v 2))+
 B (v 1) (v 2)*p (w2 (v 0) (v 3))
lemma TX(u v w:E8):w2 u (v+w)=w2 u v+w2 u w:=by
 rw[Wc,WA,Na,Wc u v,Wc u w]
lemma TY(c:C)(u v:E8):w2 u (c•v)=c•w2 u v:=by
 rw[Wc,ws,Wc u,SN]
lemma I2(i:Fin 4):i=0∨i=1∨i=2∨i=3:=by revert i;decide
lemma jZ(a:Fw B)(p:D2)(v:Fin 4->E8)(i j:Fin 4)
  (c:v i=v j)(n:i≠j):Jo B p v=0:=by
 have x (u v):p (w2 u v)=-p (w2 v u):=by rw[Wc,MN]
 suffices d:∀i j:Fin 4,v i=v j->i<j->Jo B p v=0 by
  rcases n.lt_or_gt with e|e
  ·exact d _ _ c e
  exact d _ _ c.symm e
 intro r s e lt
 unfold Jo
 rcases I2 r with rfl|rfl|rfl|rfl<;>rcases I2 s with rfl|rfl|rfl|rfl<;>
  first|(exfalso;revert lt;decide)|
  (simp only[e,ar a,W0,Mz,a (v 2) (v 1),a (v 3) (v 1),a (v 3) (v 2),
   x (v 2) (v 1),x (v 3) (v 1),x (v 3) (v 2)];ring)
def jO(a:Fw B)(p:D2):
  E8 [⋀^Fin 4]→ₗ[C] C where
 toMultilinearMap:=MultilinearMap.mk' (Jo B p)
  (by
   intro v i x y
   rcases I2 i with rfl|rfl|rfl|rfl<;>simp[Jo,WA,TX]<;>ring)
  (by
   intro v i c x
   rcases I2 i with rfl|rfl|rfl|rfl<;>simp[Jo,ws,TY]<;>ring)
 map_eq_zero_of_eq' v i j:=jZ a _ v i j
def Up(a:Fw B):D2→ₗ[C] Md C W4 where
 toFun p:=Ev (jO a p)
 map_add' p q:=by
  rw[<-mA]
  apply Ca
  ext v
  change Jo B (p+q) v=Jo B p v+Jo B q v
  simp[Jo]
  ring
 map_smul' c p:=by
  rw[Ra,<-Ms]
  apply Ca
  ext v
  change Jo B (c•p) v=c*Jo B p v
  simp[Jo]
  ring
lemma UE(a:Fw B)(p:D2)(v:Fin 4->E8):
  Up a p (Ah C 4 v)=Jo B p v:=
 AI (jO a p) v
end
section
open Module Submodule exteriorPower
variable{B:fO}{b:IX->E8}{G:Sg Fh}{i j k l:Fin 4}
lemma pairedB.off(h:pairedB B b)(i j:IX)(a:j.1≠i.1):
  B (b i) (b j)=0:=by rw[h,IN λ e=>a (by rw[e];rfl)]
lemma pairedB.p(h:pairedB B b)(i):B (pe b i) (pf b i)=1:=by
 unfold pe pf
 simp[h _ _,Fk,PC]
lemma pairedB.up(h:pairedB B b){p:D2}{a:Fw B}
  (e:Up a p=0)(i:Fin 4)(u v:IX)(c:u.1≠i)(d:v.1≠i):
  p (w2 (b u) (b v))+B (b u) (b v)*p (w2 (pe b i) (pf b i))=0:=by
 have ht:=UE a p ![pe b i,pf b i,b u,b v]
 rw[e,Ai] at ht
 change 0=B (pe b i) (pf b i)*p (w2 (b u) (b v))+
  B (b u) (b v)*p (w2 (pe b i) (pf b i)) -
  B (pe b i) (b u)*p (w2 (pf b i) (b v)) -
  B (pf b i) (b v)*p (w2 (pe b i) (b u))+
  B (pe b i) (b v)*p (w2 (pf b i) (b u))+
  B (pf b i) (b u)*p (w2 (pe b i) (b v)) at ht
 rw[h.p] at ht
 unfold pe pf at ht
 rw[h.off (i,false) u c,h.off (i,true) v d,h.off (i,false) v d,h.off (i,true) u c] at ht
 simpa using ht.symm
lemma Ui(e:Fw B){b:Mb IX C E8}(h:pairedB B b):
  Fi (Up e):=by
 rw[<-LB,Ei]
 intro p m
 have f:Up e p=0:=m
 let x (i):=p (w2 (pe b i) (pf b i))
 have c (i j:Fin 4) (n:i≠j):x i+x j=0:=by
  have d:=h.up f j (i,false) (i,true) n n
  change x i+B (pe b i) (pf b i)*x j=0 at d
  rwa[h.p,Om] at d
 have z (i):x i=0:=by
  have o:x 0=0:=by
   linear_combination (c 0 1 (by decide)+c 0 2 (by decide)-c 1 2 (by decide))/2
  by_cases g:i=0
  ·rwa[g]
  simpa[o] using c i 0 g
 change p=0
 apply A3.mp
 refine Wt b _ λ a=>?_
 let u:=a 0
 let v:=a 1
 obtain⟨i,r,d⟩:∃i:Fin 4,u.1≠i∧v.1≠i:=by
  have:∀j k:Fin 4,∃i,j≠i∧k≠i:=by decide
  exact this _ _
 rw[LK,show b∘a=![b u,b v] by funext i;fin_cases i<;>rfl]
 have ht:=h.up f i u v r d
 change p (w2 (b u) (b v))+B (b u) (b v)*x i=0 at ht
 rw[z,mul_zero,Az] at ht
 exact ht
end
section
open Module Submodule exteriorPower
variable{B:fO}{b:IX->E8}{G:Sg Fh}{i j k l:Fin 4}
lemma Ua(a:Fw B)(g:Fh)(p:D2)(c:C)
  (d:∀x y,B (g x) (g y)=c*B x y):
  (Up a p).comp (Em 4 g.toLinearMap)=
   Up a (c•(p.comp (Em 2 g.toLinearMap))):=by
 apply EE
 apply aE
 intro v
 change Up a p (Em 4 g.toLinearMap (Ah C 4 v))=
   Up a _ (Ah C 4 v)
 have e (u v):Em 2 g.toLinearMap (w2 u v)=w2 (g u) (g v):=by
  unfold w2
  rw[At]
  apply Ca
  funext i;fin_cases i<;>rfl
 rw[At,UE,UE]
 simp only[Jo,D5,LC,d,La,SM,
  Ay,e]
 ring
lemma TZ(a:Fw B)(s:RE G B):
  ∃W Z:Sm C W4,W<Z∧Z<⊤∧Fr C W=42∧
   cG (WR G 4) W∧cG (WR G 4) Z:=by
 obtain⟨b,t,_⟩:=pB (1:Unit→*G) s a (by simp)
 let p:=F7 B 1
 have u:F0 B 1:=a
 have y:p≠0:=by
  intro e
  have d:=ae u ![pe b 0,pf b 0]
  unfold p at e
  rw[e,Ai] at d
  change 0=2*B (pe b 0) (pf b 0) at d
  rw[t.p] at d
  norm_num at d
 let U:=(Up a).range
 let Y:=C ∙ Up a p
 have z:Fr C U=28:=by
  rw[show U=(Up a).range from rfl,LinearMap.finrank_range_of_inj (Ui a t),
   SE,eE,VD];decide
 have A:Fr C Y=1:=
  finrank_span_singleton ((Ui a t).ne y|>.trans_eq (Mz _))
 have x:=Bw U
 have n:=Bw Y
 have d:Fr C W4=70:=by rw[eE,VD];decide
 rw[z,d] at x
 rw[A,d] at n
 have D:Y≤U:=(Cn _ _).mpr ⟨_,rfl⟩
 have ht:U.dualCoannihilator≤Y.dualCoannihilator:=λ v m=>
  (AQ v).mpr (λ f w=>(AQ _).mp m f (D w))
 refine⟨U.dualCoannihilator,Y.dualCoannihilator,lt_of_le_of_ne ht (λ e=>by
  rw[e] at x;omega),ES.mpr (λ e=>by rw[e,FT,d] at n;omega),
  by omega,?_,?_⟩
 ·intro g v m
  obtain⟨c,o⟩:=s g
  rw[AQ] at m ⊢
  rintro _ ⟨f,rfl⟩
  change(Up a f).comp (Em 4 g.val.toLinearMap) v=0
  rw[Ua _ _ _ _ o]
  exact m _ ⟨_,rfl⟩
 intro g v m
 obtain⟨c,o⟩:=s g
 rw[AQ] at m ⊢
 intro f w
 obtain⟨r,rfl⟩:=BW.mp w
 have e:p.comp (Em 2 g.val.toLinearMap)=c•p:=
  lE (Mg u g.val c o u (λ _=>rfl))
 rw[La]
 change r•(Up a p).comp (Em 4 g.val.toLinearMap) v=0
 rw[Ua _ _ _ _ o,e,Ms,Ms,La,La,
  m _ (Au _),SZ,SZ,SZ]
end
section
open Module Submodule exteriorPower
variable{B:fO}{b:IX->E8}{G:Sg Fh}{i j k l:Fin 4}
lemma no_sp_four[Ft G](h:Large G)(c:Fw B)(r:RE G B)
  (n:spMoves G 4 B):False:=by
 obtain⟨Y,y,a⟩:=TV c r n
 obtain⟨W,Z,o,p,d,w,z⟩:=TZ c r
 have s:W≠⊥:=by intro e;rw[e,finrank_bot] at d;contradiction
 have x:Fr C W∣Nc G:=by
  apply w.dvd s
  intro U u f
  by_contra t
  have E:=AF (a.strict
   (show cG (WR G 4) ⊥ from λ g v A=>by rw[show v=0 from A,Mz];exact zero_mem _)
   f (BB.mpr t))
  have F:=AF (a.strict f w u)
  have H:=AF (a.strict w z o)
  have m:=AF (a.strict z (λ _ _ _=>mem_top) p)
  rw[top_inf_eq] at m
  have D:=m.trans_le y
  omega
 rw[d] at x
 exact smooth_seven h.sm (dT (by decide:7∣42) x)
end
section
open Module LieAlgebra LieAlgebra.IsKilling
variable{G:Sg Fh}[Ft G]
def allWide(G:Sg Fh):=
 ∀(L:LS C M8) [Lk C L] [Bp C L],
  free8 L->norm8 G L->∀(H:LS C L) [H.IsCartanSubalgebra],wide (Ls H)
lemma sp_of_lie(h:Large G)(w:allWide G)
  {L:LS C M8}(n:norm8 G L)(l:L≤wLie G 2)(a:L≠⊥):
  ∃B,RE G B∧Fw B∧∀x,Gk B x->x∈L:=by
 obtain⟨f,k,s⟩:=large_lie h a (λ _ b=>(l b).1) n
 obtain⟨x,b⟩:=exists_isCartanSubalgebra_engel C L
 obtain⟨d,B,r,c,ht⟩:=wide_end h f n l (w L f n (LieSubalgebra.engel C x))
 exact⟨B,r,c,λ _ e=>(Ty c ht d).mpr e⟩
lemma sp_tight(h:Large G)(w:allWide G):
  wLie G 2⊓wLie G 4=⊥:=by
 by_contra n
 obtain⟨B,r,b,ht⟩:=sp_of_lie h w (L:=wLie G 2⊓wLie G 4)
  (λ g x a=>⟨wLie_norm _ _ g x a.1,wLie_norm _ _ g x a.2⟩) IL n
 exact no_sp_four h b r (λ x a=>(ht x a).2)
end
section
open Module Submodule
variable{I M T:Type}[AG M][Mo C M][AG T][Mo C T]
 {P:Rp I C M T}{S:Set M}
variable{O:Set M}{a b c:M}

-- Treat the small weight orbits. In the six-root case construct a
-- three-dimensional realization and control the index of the subgroup
-- whose action lifts to it. Apply the Sylow estimates in small degree.
section
variable{i j k:I}
open Set
variable[P.IsRootSystem][P.IsIrreducible]
lemma COrb.VW(h:COrb P O):Fr C M<O.ncard:=by
 classical
 obtain⟨x,d⟩:=h.ne
 let A:=O \ {x}
 have ht:Al C A=⊤:=by
  apply Tu
  rw[<-h.total]
  apply Aj.mpr
  intro y l
  by_cases e:y=x
  ·subst y
   have f:=h.zs
   rw[<-fE _ _ (h.fin.mem_toFinset.mpr d)] at f
   rw[el f]
   refine BD _ (Submodule.sum_mem _ λ b g=>Ss ?_)
   exact⟨h.fin.mem_toFinset.mp (FE.mp g).2,(FE.mp g).1⟩
  exact Ss ⟨l,e⟩
 have e:=Hx (show A.Finite from h.fin.sdiff)
 rw[ht,FT,show A=O \ {x} from rfl,DB d] at e
 have:=SP h.fin|>.mpr h.ne
 omega
omit [P.IsRootSystem] in
lemma COrb.VX(h:COrb P O)(n:O.ncard≤3)(i:I):
  {x∈O|P.reflection i x≠x}.ncard=2:=by
 obtain⟨a,d,f⟩:=h.moved i
 refine ncard_eq_two.mpr ⟨a,_,f.symm,?_⟩
 ext x
 simp only[A1,mem_insert_iff,If]
 refine⟨λ g=>or_iff_not_imp_left.mpr λ l=>?_,?_⟩
 ·by_contra m
  exact n.not_gt ((three_lt_ncard_iff h.fin).mpr ⟨a,x,P.reflection i a,P.reflection i x,
   d,g.1,h.step i d,h.step i g.1,(Ns l),f.symm,
   λ e=>m (by rw[e,P.reflection_same]),m,g.2.symm,(P.reflection i).injective.ne (Ns l)⟩)
 rintro(rfl|rfl)
 ·exact⟨d,f⟩
 exact⟨h.step i d,by rw[P.reflection_same];exact f.symm⟩
omit [P.IsRootSystem] in
lemma COrb.VY[Ft I][P.IsReduced](h:COrb P O)
  (l:O.ncard≤3)(s:simplexC P O):Nc I=O.ncard*(O.ncard-1):=by
 have m:=TC (Set.finite_univ (α:=I)) h.fin
  (λ i x=>P.reflection i x≠x) 2 ((O.ncard-1)*2) (λ i _=>h.VX l i)
  (λ x d=>by
   let A:={i|P.reflection i x≠x}
   have f:=TC (Sf A) (show(O \ {x}).Finite from h.fin.sdiff)
    (λ i y=>P.reflection i x=y) 1 2 (λ i e=>by
     have o:P.reflection i x∈O \ {x}:=⟨h.step i d,e⟩
     rw[show{y∈O \ {x}|P.reflection i x=y}={P.reflection i x} by
      ext y;simp only[A1,If];grind,Ag])
    (λ y g=>by
     have n:x≠y:=Ns g.2
     obtain⟨_,i,e,_⟩:=s x d y g.1 n
     rw[show{i∈A|P.reflection i x=y}={i|P.reflection i x=y} by
      ext;simp only[A,A1];grind]
     exact(show FJ P x y from⟨i,e⟩).two n)
   rw[mO,DB d] at f
   simpa only[A,mem_univ,true_and] using f)
 rw[ncard_univ,<-MA] at m
 omega
end
section
variable{i j k:I}
open Set
lemma T1(h:COrb P O)(s:simplexC P O)
  (d:O.ncard=3):∃i j,P.pairing i j=-1∧P.pairing j i=-1:=by
 obtain⟨a,b,c,e,g,l,rfl⟩:=Ex.mp d
 have m:a∈({a,b,c}:Set M):=by simp
 have n:b∈({a,b,c}:Set M):=by simp
 have d:c∈({a,b,c}:Set M):=by simp
 obtain⟨_,i,f,p⟩:=s a m b n e
 obtain⟨_,k,r,t⟩:=s a m c d g
 let u:=P.reflectionPerm k i
 have v:P.coroot' i a≠0:=(cF i).not.mp (f.trans_ne e.symm)
 have ht:P.pairing u i=1:=by
  have w:P.coroot' i a•P.root i=a-b:=
   by rw[<-f,P.reflection_apply,sc]
  have o:=Ca (P.coroot' i) (Ca (P.reflection k) w)
  rw[Ms,<-P.root_reflectionPerm,Ms,SM,
   P.root_coroot'_eq_pairing,MS,r,t _ n e.symm l,MS,
   (cF i).mp (p _ d g.symm l.symm),<-f,cs,ZS,Nn] at o
  exact Av v (o.trans (mO _).symm)
 have x:P.pairing i u=1:=(P.pairing_reflectionPerm k i i).trans ht
 refine⟨i,P.reflectionPerm u u,?_,?_⟩
 ·rw[P.pairing_reflectionPerm_self_right,x]
 rw[P.pairing_reflectionPerm_self_left,ht]
variable[P.IsRootSystem][P.IsIrreducible][P.IsReduced][Ft I][FD C M]
omit [FD C M] in
lemma T2(h:COrb P O)(n:O.ncard<4):
  Fr C M+Nc I≤3∨
  (Fr C M≤2∧Nc I=6∧∃i j,P.pairing i j=-1∧P.pairing j i=-1):=by
 obtain⟨a,d,b,e,ht⟩:=h.VE n.le
 have l:2≤O.ncard:=(Set.one_lt_ncard h.fin).mpr ⟨a,d,b,e,ht.1⟩
 have s:simplexC P O:=by
  rcases ht.kind h d e with f|f
  ·exact f
  have w:=(f.cross h).rank
  have o:{a,b}=O:=Sl
   (AD d (Aw.mpr e)) (by rw[Sp ht.1];omega) h.fin
  rw[<-o] at ht ⊢
  rintro _ (rfl|rfl) _ (rfl|rfl) g
  ·exact(g rfl).elim
  ·exact ht
  ·exact ht.sym
  exact(g rfl).elim
 have m:=h.VY (by omega) s
 have r:=h.VW
 interval_cases t:O.ncard
 ·left;omega
 exact .inr ⟨by omega,m,T1 h s t⟩
end
section
variable{i j k:I}
open Set
def RR(a b:M):Set M:={a,-a,b,-b,a+b,-(a+b)}
lemma sr(h:Nc I=6)(e:P.pairing i j=-1)
  (d:P.pairing j i=-1):
  Sr P.root=RR (P.root i) (P.root j):=by
 have:Ft I:=Nz (by omega)
 have x:P.root (P.reflectionPerm i j)=P.root i+P.root j:=by
  rw[P.root_reflectionPerm,P.reflection_apply,P.root_coroot'_eq_pairing,d,nS,
   SA,AC]
 symm
 apply Sl _ _ (SR _)
 ·unfold RR
  rw[<-x]
  simp only[Set.insert_subset_iff,Aw]
  exact⟨sS _,P.neg_root_mem _,sS _,P.neg_root_mem _,
   sS _,P.neg_root_mem _⟩
 rw[Bm P.root.injective,h]
 let c:=λ a=>P.coroot' i a+3*P.coroot' j a
 refine Dk ?_ (Cv (f:=c) (s:=RR (P.root i) (P.root j)) (by
  unfold RR;exact Sf _))
 have g:c '' RR (P.root i) (P.root j)={(-1:C),1,5,-5,4,-4}:=by
  simp only[RR,c,Set.image_insert_eq,Set.image_singleton,mA,MN,
   P.root_coroot'_eq_pairing,P.pairing_same,e,d]
  norm_num
 rw[g]
 norm_num[Aq]
end
end
section
open Submodule
open Module LieModule LieAlgebra LieAlgebra.IsKilling
variable{L V:Type}[Lr L][Ac C L][FD C L]
 [Lk C L]{H:LS C L}[H.IsCartanSubalgebra]
 [AG V][Mo C V][Lm L V][LM C L V]
variable{i j:H.root}
lemma Rk(l:Fr C H≤2)(g:(Ls H).pairing i j=-1)
  (k:(Ls H).pairing j i=-1):
  Fr C H=2∧Al C ({(Ls H).coroot i,(Ls H).coroot j}:Set H)=⊤:=by
 let P:=Ls H
 have ht:LI C ![P.coroot i,P.coroot j]:=by
  apply Bu.mpr
  intro a b h
  have c:=Ca (P.root i) h
  have d:=Ca (P.root j) h
  simp only[mA,Ms,SM,Mz] at c d
  change a*P.pairing i i+b*P.pairing i j=0 at c
  change a*P.pairing j i+b*P.pairing j j=0 at d
  change P.pairing i j=-1 at g
  change P.pairing j i=-1 at k
  rw[P.pairing_same,g] at c
  rw[P.pairing_same,k] at d
  exact⟨by linear_combination (2*c+d)/3,by linear_combination (c+2*d)/3⟩
 have e:=fc ht
 rw[Matrix.range_cons_cons_empty,FF] at e
 have f:=Submodule.finrank_le (Al C ({P.coroot i,P.coroot j}:Set H))
 rw[e] at f
 exact⟨la l f,Submodule.eq_top_of_finrank_eq (e.trans (la f l))⟩
lemma nt
  (r:Sr (Ls H).root=RR ((Ls H).root i) ((Ls H).root j))
  (d:(Ls H).pairing j i=-1)
  {x:L}{a:Md C H}(f:eV H a x)
  (b:(Ls H).coroot' i a=3∨(Ls H).coroot' i a=-3):x=0:=by
 by_contra n
 have c:=L5 n f (λ e=>by rw[e,Mz] at b;norm_num at b)
 rw[r] at c
 rcases c with rfl|rfl|rfl|rfl|rfl|rfl<;>
  simp only[mA,MN,RP,Rs,d] at b<;>norm_num at b
end
section
open Module Submodule
variable{L:Type}[Lr L][Ac C L]{e f u v:L}
structure Gi(e f u v:L):Prop where
 own:⁅⁅e,f⁆,e⁆=e+e
 opp:⁅⁅e,f⁆,u⁆=-u
 cross:⁅e,v⁆=0
 last:⁅e,⁅e,u⁆⁆=0
def RT(e f u v:L):=Gi e f u v∧Gi f e v u∧Gi u v e f∧Gi v u f e
def TT(e f u v:L):Set L:=
 {e,f,u,v,⁅e,f⁆,⁅u,v⁆,⁅e,u⁆,⁅f,v⁆}
def Hb(W:Sm C L)(x:L):=∀y∈W,⁅x,y⁆∈W
lemma Gi.on(h:Gi e f u v)(g:Gi f e v u)(k:Gi u v e f)
  {W:Sm C L}(w:W≤Al C (TT e f u v))(s:TT e f u v⊆W):
  Hb W e:=by
 have b:e∈W:=s (by simp[TT])
 have d:v∈W:=s (by simp[TT])
 intro x a
 have z:=w a
 clear a
 induction z using SI with
 | zero=>rw[Lz];exact W.zero_mem
 | add _ _ _ _ a c=>rw[lie_add];exact W.add_mem a c
 | smul _ _ _ a=>rw[lie_smul];exact W.smul_mem _ a
 | mem y c=>
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  ·rw[lie_self];exact W.zero_mem
  ·exact s (by simp[TT])
  ·exact s (by simp[TT])
  ·rw[h.cross];exact W.zero_mem
  ·rw[<-Sw,h.own];exact W.neg_mem (W.add_mem b b)
  ·rw[<-Sw,k.opp,Nn];exact b
  ·rw[h.last];exact W.zero_mem
  rw[leibniz_lie,h.cross,Lz,Az,<-Sw e f,NL,g.opp,Nn]
  exact d
lemma Hb.br{W:Sm C L}(a:Hb W e)(b:Hb W f):Hb W ⁅e,f⁆:=by
 intro x c
 rw[lie_lie]
 exact W.sub_mem (a _ (b _ c)) (b _ (a _ c))
omit [Ac C L] in
lemma RT.swap(h:RT e f u v):RT u v e f:=
 ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩
omit [Ac C L] in
lemma RT.rev(h:RT e f u v):RT f e v u:=
 ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩
lemma RT.mem(h:RT e f u v){W:Sm C L}
  (a:e∈W)(b:f∈W)(c:u∈W)(d:v∈W)
  (g:⁅e,f⁆∈W)(i:⁅u,v⁆∈W)(j:⁅e,u⁆∈W)(k:⁅f,v⁆∈W):
  TT e f u v⊆W:=by
 rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)<;>assumption
lemma RT.VZ(h:RT e f u v):
  Al C (TT e f u v)≤Al C (TT f e v u):=by
 apply Aj.mpr
 apply h.mem<;>first|(apply Ss;solve|simp[TT])|(rw[<-Sw];apply BD;apply Ss;simp[TT])
lemma RT.V0(h:RT e f u v):
  Al C (TT e f u v)≤Al C (TT u v e f):=by
 apply Aj.mpr
 apply h.mem<;>first|(apply Ss;solve|simp[TT])|(rw[<-Sw];apply BD;apply Ss;simp[TT])
lemma RT.keep(h:RT e f u v)
  {W:Sm C L}(a:W=Al C (TT e f u v)):Hb W e:=
 h.1.on h.2.1 h.2.2.1 a.le (by rw[a];exact Ss)
lemma RT.cl(h:RT e f u v):
  ∀x∈Al C (TT e f u v),Hb (Al C (TT e f u v)) x:=by
 have c:=la h.V0 h.swap.V0
 have d:=h.keep rfl
 have g:=h.rev.keep (la h.VZ h.rev.VZ)
 have i:=h.swap.keep c
 have j:=h.swap.rev.keep (c.trans (la h.swap.VZ h.swap.rev.VZ))
 intro x b
 induction b using SI with
 | zero=>intro y a;rw[zero_lie];exact zero_mem _
 | add _ _ _ _ b a=>intro y z;rw[add_lie];exact add_mem (b _ z) (a _ z)
 | smul _ _ _ b=>intro y a;rw[smul_lie];exact smul_mem _ _ (b _ a)
 | mem y a=>
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>first|assumption|apply Hb.br<;>assumption
end
section
open Module LieModule LieAlgebra LieAlgebra.IsKilling
variable{L V:Type}[Lr L][Ac C L][FD C L]
 [Lk C L]{H:LS C L}[H.IsCartanSubalgebra]
 [AG V][Mo C V][Lm L V][LM C L V]
variable{i j:H.root}{e f u v:L}
lemma ta
  (n:Nc H.root=6)(b:(Ls H).pairing i j=-1)
  (a:(Ls H).pairing j i=-1)
  (ht:BC ((Ls H).coroot i).val e f)
  (c:eV H ((Ls H).root i) e)(d:eV H (-(Ls H).root i) f)
  (g:eV H ((Ls H).root j) u)(k:eV H (-(Ls H).root j) v):
  Gi e f u v∧Gi f e v u:=by
 let P:=Ls H
 have l:⁅⁅e,f⁆,u⁆=-u:=by
  rw[ht.lie_e_f,g,show P.root j (P.coroot i)=-1 from a,nS]
 have m:⁅⁅f,e⁆,v⁆=-v:=by
  rw[<-Sw f e,ht.lie_e_f,NL,k,Am,
   show P.root j (P.coroot i)=-1 from a,Nn,one_smul]
 refine⟨⟨by rw[ht.lie_e_f,ht.lie_h_e_nsmul,Ts],l,
   nt (sr n b a) a (Ga c k) ?_,nt (sr n b a) a (Ga c (Ga c g)) ?_⟩,
  ⟨by rw[<-Sw f e,ht.lie_e_f,NL,ht.lie_h_f_nsmul,Nn,Ts],m,
   nt (sr n b a) a (Ga d g) ?_,nt (sr n b a) a (Ga d (Ga d k)) ?_⟩⟩<;>
  simp only[mA,MN,RP,Rs,a]<;>norm_num
omit [Ac C L] [FD C L] [Lk C L] in
lemma Gi.V1(h:Gi e f u v)(g:Gi f e v u)(n:u≠0):
  ⁅e,u⁆≠0:=by
 intro z
 have a:=h.opp
 rw[lie_lie,g.cross,z,Lz,Lz,ss] at a
 exact n (B3.mp a.symm)
open Submodule
lemma T3
  (r:Sr (Ls H).root=RR ((Ls H).root i) ((Ls H).root j))
  (p:Al C ({(Ls H).coroot i,(Ls H).coroot j}:Set H)=⊤)
  (ht:BC ((Ls H).coroot i).val e f)
  (s:BC ((Ls H).coroot j).val u v)
  (d:eV H ((Ls H).root i) e)(m:eV H (-(Ls H).root i) f)
  (n:eV H ((Ls H).root j) u)(o:eV H (-(Ls H).root j) v)
  (h:RT e f u v):Al C (TT e f u v)=⊤:=by
 let W:=Al C (TT e f u v)
 apply Tu
 intro x _
 apply cg H W _ _ x
 ·intro t
  have g:(⊤:Sm C H)≤W.comap H.subtype:=by
   rw[<-p]
   apply Aj.mpr
   rintro _ (rfl|rfl)
   ·change((Ls H).coroot i).val∈W
    rw[<-ht.lie_e_f]
    exact Ss (by simp[TT])
   change((Ls H).coroot j).val∈W
   rw[<-s.lie_e_f]
   exact Ss (by simp[TT])
  exact g (show t∈(⊤:Sm C H) from mem_top)
 intro k y w
 have l (a:Md C H) (A:(Ls H).root k=a)
   (z:L) (B:z≠0) (d:eV H a z) (D:z∈W):y∈W:=by
  obtain⟨c,rfl⟩:=RL (A.symm▸d:eV H ((Ls H).root k) z) B w
  exact smul_mem _ _ D
 have g:(Ls H).root k∈RR ((Ls H).root i) ((Ls H).root j):=
  r▸sS k
 rcases g with b|b|b|b|b|b
 ·exact l _ b e ht.e_ne_zero d (Ss (by simp[TT]))
 ·exact l _ b f ht.f_ne_zero m (Ss (by simp[TT]))
 ·exact l _ b u s.e_ne_zero n (Ss (by simp[TT]))
 ·exact l _ b v s.f_ne_zero o (Ss (by simp[TT]))
 ·exact l _ b _ (h.1.V1 h.2.1 s.e_ne_zero) (Ga d n) (Ss (by simp[TT]))
 refine l _ (If.mp b) _ (h.2.1.V1 h.1 s.f_ne_zero)
  (by rw[Na];exact Ga m o) (Ss (by simp[TT]))
end
section
open Module Submodule
variable{L M:Type}[Lr L][Ac C L][Lr M][Ac C M]
 {e f u v:L}{E F U V:M}
omit [Ac C L] [Ac C M] in
lemma Gi.prod(h:Gi e f u v)(g:Gi E F U V):
  Gi (e,E) (f,F) (u,U) (v,V):=
 ⟨Pe h.own g.own,Pe h.opp g.opp,Pe h.cross g.cross,Pe h.last g.last⟩
lemma RT.graph[FD C L][FD C M]
  (h:RT e f u v)(g:RT E F U V)
  (ht:Al C (TT e f u v)=⊤)(l:Fr C L=8):
  ∃t:L→ₗ⁅C⁆ M,t e=E∧t f=F∧t u=U∧t v=V:=by
 have j:RT (e,E) (f,F) (u,U) (v,V):=
  ⟨h.1.prod g.1,h.2.1.prod g.2.1,h.2.2.1.prod g.2.2.1,h.2.2.2.prod g.2.2.2⟩
 let S:=TT (e,E) (f,F) (u,U) (v,V)
 let W:=Al C S
 let p:=(LinearMap.fst C L M).comp W.subtype
 have w:Fr C W≤Fr C L:=by
  apply(Hx (show S.Finite by unfold S TT;exact Sf _)).trans
  rw[l]
  unfold S TT
  repeat' refine(Ak _ _).trans (B6 ?_ 1)
  rw[Ag]
 have i:Fs p:=by
  rw[<-Tp]
  apply Tu
  rw[<-ht]
  apply Aj.mpr
  apply h.mem
  ·exact⟨⟨(e,E),Ss (by simp[S,TT])⟩,rfl⟩
  ·exact⟨⟨(f,F),Ss (by simp[S,TT])⟩,rfl⟩
  ·exact⟨⟨(u,U),Ss (by simp[S,TT])⟩,rfl⟩
  ·exact⟨⟨(v,V),Ss (by simp[S,TT])⟩,rfl⟩
  ·exact⟨⟨⁅(e,E),(f,F)⁆,Ss (by simp[S,TT])⟩,rfl⟩
  ·exact⟨⟨⁅(u,U),(v,V)⁆,Ss (by simp[S,TT])⟩,rfl⟩
  ·exact⟨⟨⁅(e,E),(u,U)⁆,Ss (by simp[S,TT])⟩,rfl⟩
  exact⟨⟨⁅(f,F),(v,V)⁆,Ss (by simp[S,TT])⟩,rfl⟩
 let d:=Lb p ⟨(LF
  (la w (BM i))).mpr i,i⟩
 let t:=((LinearMap.snd C L M).comp W.subtype).comp d.symm.toLinearMap
 have c (a:L) (b:M) (h:(a,b)∈W):t a=b:=by
  change(d.symm (d (⟨(a,b),h⟩:W))).val.2=b
  rw[d.symm_apply_apply]
 have m (a:L):(a,t a)∈W:=by
  have k:(d.symm a).val.1=a:=d.apply_symm_apply a
  exact(show(a,t a)=(d.symm a).val from Pe k.symm rfl).symm▸(d.symm a).property
 have n (x y:L):t ⁅x,y⁆=⁅t x,t y⁆:=c _ _ (j.cl _ (m x) _ (m y))
 exact⟨{toLinearMap:=t,map_lie':=n _ _},c _ _ (Ss (by simp[S,TT])),
  c _ _ (Ss (by simp[S,TT])),c _ _ (Ss (by simp[S,TT])),
  c _ _ (Ss (by simp[S,TT]))⟩
end
section
open Module Submodule
scoped instance Vu:Lr (MD 3):=Bx
abbrev eB:=Pf C (Fin 3)
def tm(i j:Fin 3):=(eB.coord j).smulRight (eB i)
lemma T4(i j k l:Fin 3):tm i j*tm k l=if j=k then tm i l else 0:=by
 apply lE
 intro x
 rw[Ma]
 by_cases h:j=k
 ·subst k
  simp[tm]
 simp[tm,h,Pn]
lemma tM(i j k:Fin 3)(a:i≠j)(b:i≠k)(c:j≠k):
  Gi (tm i j) (tm j i) (tm j k) (tm k j)∧Gi (tm j i) (tm i j) (tm k j) (tm j k):=by
 constructor<;>constructor<;>
  simp only[Rd,ms,sM]<;>
  simp only[T4,a,b,c,Ns a,Ns b,Ns c,iF,it,
   mul_zero,zero_mul]<;>abel
def G1{L:Type}[Lr L][Ac C L](r:L→ₗ⁅C⁆ MD 3):Prop:=
 ∀W:Sm C (Vd 3),(∀(x:L) y,y∈W->r x y∈W)->W=⊥∨W=⊤
lemma T5{L:Type}[Lr L][Ac C L]{r:L→ₗ⁅C⁆ MD 3}
  {e f u v:L}(g:r e=tm 0 1)(k:r f=tm 1 0)(l:r u=tm 1 2)
  (m:r v=tm 2 1):G1 r:=by
 intro W w
 by_cases h:W=⊥
 ·exact .inl h
 right
 obtain⟨x,b,c⟩:=(sI W).mp h
 have ht (i j:Fin 3) (a:L) (n:r a=tm i j) (y:Vd 3) (o:y∈W)
   (p:y j≠0):eB i∈W:=by
  have z:=w a y o
  rw[n,tm] at z
  change y j•eB i∈W at z
  exact(W.smul_mem_iff p).mp z
 have d:eB 1∈W:=by
  by_cases s:x 0=0
  case neg=>exact ht _ _ _ k x b s
  by_cases t:x 2=0
  case neg=>exact ht _ _ _ l x b t
  have A:x 1≠0:=by
   intro B
   apply c
   funext i
   fin_cases i<;>assumption
  exact ht _ _ _ k _ (ht _ _ _ g x b A) (by simp[eB])
 apply Tu
 rw[<-eB.span_eq]
 apply Aj.mpr
 rintro _ ⟨i,rfl⟩
 fin_cases i
 ·exact ht _ _ _ g _ d (by simp[eB])
 ·exact d
 exact ht _ _ _ m _ d (by simp[eB])
end
section
open Module LieModule LieAlgebra LieAlgebra.IsKilling
variable{L V:Type}[Lr L][Ac C L][FD C L]
 [Lk C L]{H:LS C L}[H.IsCartanSubalgebra]
 [AG V][Mo C V][Lm L V][LM C L V]
variable{i j:H.root}{e f u v:L}
variable[Bp C L]
lemma T6
  (y:Fr C H≤2)(n:Nc H.root=6)
  (a:(Ls H).pairing i j=-1)(b:(Ls H).pairing j i=-1):
  ∃r:L→ₗ⁅C⁆ MD 3,Fi r∧G1 r:=by
 obtain⟨z,A⟩:=Rk y a b
 obtain⟨e,f,ht,c,d⟩:=cT i
 obtain⟨u,v,t,k,l⟩:=cT j
 have p:=ta n a b ht c d k l
 have B:=ta n b a t k l c d
 have h:RT e f u v:=⟨p.1,p.2,B⟩
 have g1:=tM 0 1 2 (by decide) (by decide) (by decide)
 have g2:=tM 2 1 0 (by decide) (by decide) (by decide)
 have g:RT (tm 0 1) (tm 1 0) (tm 1 2) (tm 2 1):=⟨g1.1,g1.2,g2.2,g2.1⟩
 obtain⟨r,w,s,m,q⟩:=h.graph g
  (T3 (sr n a b) A ht t c d k l h) (by rw[RD H,n,z])
 refine⟨r,r.ker_eq_bot.mp ((Ch _).resolve_right ?_),T5 w s m q⟩
 intro o
 have x:r e=0:=(show e∈r.ker by rw[o];trivial)
 rw[w] at x
 have D:=Lf x (eB 1)
 simp[tm] at D
end
section
open Module Submodule
variable{I M T:Type}[AG M][Mo C M][AG T][Mo C T]
 {P:Rp I C M T}{S:Set M}
variable{O:Set M}{a b c:M}
variable{i j k:I}
variable[FI I][P.IsRootSystem][P.IsCrystallographic][P.IsIrreducible]
omit [P.IsIrreducible] in
lemma Ol(h:COrb P O)(s:Gy P O)
  (ht:∀x∈O,cM P O x)(i:I)(a)(f:a∈O):
  P.coroot' i a=0∨P.coroot' i a=1∨P.coroot' i a=-1:=by
 have l (x) (g:x∈O) (n:ℤ) (d:P.coroot' i x=n):n≤1:=by
  by_contra! r
  obtain⟨m,o,t⟩:=s _ g i
  have u:m=n:=by exact_mod_cast o.symm.trans d
  have e:=t 1 (Oi (by omega))
  rw[DQ,one_smul] at e
  have v:=(ht _ e).2 _ g
  rw[MS,cD.sym (_-_) x,cD.sym (_-_) _,MS,MS,cD.sym (P.root i) x] at v
  have y:=(Gj.root (P:=P) i).pos (P.ne_zero i)
  have z:=cD.VB x i o
  have A:(2:ℝ)≤ m:=by exact_mod_cast (by omega:2≤ m)
  nlinarith
 obtain⟨n,d⟩:=s.int f i
 have w:=l a f n d
 have u:=l _ (h.step i f) (-n) (by rw[cs,d,CP])
 have p:-1≤n:=by omega
 rw[d]
 interval_cases n<;>simp
lemma tL(y:Fr C M=2)
  (o:S.Finite)(s:Gy P S)(z:S.ncard≤3)
  (u:∃a∈S,a≠0)(r:P.pairing i j=-1):
  ∃a,cM P S a∧P.coroot' i a=1∧(P.coroot' j a=0∨P.coroot' j a=-1):=by
 obtain⟨t,ht,f⟩:=u
 obtain⟨O,v,_,h⟩:=oc o s ht f
 have A:=h.VW
 have B:=Sl v (by omega) o
 subst S
 obtain⟨a,p,m⟩:=B2 _ (λ x=>cD P x x) h.fin h.ne
 have d:=h.max p (show cM P O a from⟨p,m⟩) s
 obtain⟨b,g,l⟩:=h.moved i
 obtain⟨x,n,e⟩:∃x∈O,P.coroot' i x=1:=by
  rcases (Ol h s d i b g).resolve_left ((cF _).not.mp l) with e|e
  ·exact⟨b,g,e⟩
  exact⟨_,h.step i g,by rw[cs,e,Nn]⟩
 refine⟨_,d _ n,e,?_⟩
 have w:=Ol h s d j _ (h.step i n)
 rw[cL,e,r] at w
 have:=Ol h s d j x n
 grind
end
section
open Submodule
open Module LieModule LieAlgebra LieAlgebra.IsKilling
variable{L V:Type}[Lr L][Ac C L][FD C L]
 [Lk C L]{H:LS C L}[H.IsCartanSubalgebra]
 [AG V][Mo C V][Lm L V][LM C L V]
variable{i j:H.root}{e f u v:L}
variable{r s:L→ₗ⁅C⁆ MD 3}
def Hz(H:LS C L)[H.IsCartanSubalgebra]
  (r:L→ₗ⁅C⁆ MD 3)(a:Md C H):=
 letI:=Lh (Vd 3) r
 ∃v:Vd 3,v≠0∧eV H a v∧HC H (cD (Ls H) a) v
omit [FD C L] [Lk C L] in
lemma G1.lie(a:G1 r):
  letI:=Lh (Vd 3) r
  Li C L (Vd 3):=by
 let:=Lh (Vd 3) r
 apply Dp
 intro W w
 rcases a W.toSubmodule (λ x _ z=>W.lie_mem (x:=x) z) with h|h
 ·exact(w (AK h)).elim
 exact AK h
lemma G1.lead[Bp C L](l:G1 r)(p:Fr C H=2)
  (t:(Ls H).pairing i j=-1):
  ∃a,Hz H r a∧a ((Ls H).coroot i)=1∧
   (a ((Ls H).coroot j)=0∨a ((Ls H).coroot j)=-1):=by
 let:=Lh (Vd 3) r
 have:=LH (Vd 3) r
 have:Li C L (Vd 3):=l.lie
 have:(Ls H).IsIrreducible:=AY.mpr Ii
 obtain⟨y,z⟩:=cc H (Vd 3)
 have A:∃a∈supportC H (Vd 3),a≠0:=by
  by_contra! g
  have ht:supportC H (Vd 3)⊆{0}:=λ x h=>g x h
  obtain⟨v,c,d⟩:=(show(0:Md C H)∈supportC H (Vd 3) by
   obtain⟨a,v,c,h⟩:=Ny H (Vd 3)
   exact(g a ⟨v,c,h⟩)▸(show a∈supportC H (Vd 3) from⟨v,c,h⟩))
  have m:cM (Ls H) (supportC H (Vd 3)) 0:=
   ⟨⟨_,c,d⟩,λ x h=>by rw[g x h]⟩
  have n:C ∙ v=⊤:=by
   obtain⟨b,w,B,n⟩:=cB H (Vd 3)
   apply Tu
   rw[<-b.span_eq]
   apply Aj.mpr
   rintro _ ⟨k,rfl⟩
   have o:=B k
   rw[g (w k) (n▸sS k)] at o
   exact Submodule.mem_span_singleton.mpr (Hm m d c o)
  have D:=Hx (B5 v)
  rw[n,FT,VD,Ag] at D
  omega
 obtain⟨a,m,E,F⟩:=tL (by rw[SE,p]) y
  (LY H (Vd 3)) (z.trans_eq (VD 3)) A t
 obtain⟨v,c,d⟩:=m.1
 exact⟨a,⟨v,c,d,ch m d⟩,E,F⟩
lemma Hz.same{a:Md C H}(c:G1 r)(d:Hz H r a)
  (g:Hz H s a):
  ∃b:lD 3,∀x y,b (r x y)=s x (b y):=by
 obtain⟨v,k,l,m⟩:=d
 obtain⟨w,n,o,p⟩:=g
 obtain⟨b,_,t⟩:=@L1 L (Vd 3) _ _ _ _ H _ _ _ (Lh _ r)
  (LH _ r) (Vd 3) _ _ (Lh _ s)
  (LH _ s) _ _ c.lie a v w _ k n l o m p rfl
 exact⟨b,t⟩
end
section
open Module Subgroup
variable{G:Sg Fh}[Ft G]
 {J U:Type}[Gr J][Ft J][AG U][Mo C U][FD C U]
 [NO U]
lemma T7(h:Large G)(d:Fr C U≤3)
  (T:J→*End C U)(i:Fi T)
  (q:J→*Proj G)(b:q.ker≤SC J)
  (l:q.range.index≤2):False:=by
 obtain⟨N,c,f,_⟩:=h.min
 have:q.range.Normal:=by
  by_cases e:q.range.index=2
  ·exact normal_of_index_eq_two e
  have k:q.range.index≠0:=sF
  rw[index_eq_one.mp (by omega:q.range.index=1)]
  infer_instance
 have z:q.rangeRestrict.ker≤SC J:=λ x g=>
  b (show q x=1 from Ca Sv (Mk.mp g))
 have a (p:ℕ) [Fact p.Prime] (m:ℕ) (j:¬p^m∣(3:ℕ).factorial):
   (Nc q.range).factorization p≤ m+1:=by
  have n:coreFree (Proj G) p:=λ K _=>no_pcore c f K
  have e:=group_syl T i q.rangeRestrict q.rangeRestrict_surjective z
   (P2 n q.range)
  have o:(Fr C U).factorial.factorization p< m:=by
   by_contra! ht
   exact j (((Nf (Fo:p.Prime)
    (CK _).ne').mpr ht).trans (NF d))
  omega
 have:Fact (Np 3):=⟨by decide⟩
 have:Fact (Np 5):=⟨by decide⟩
 have s:=smooth_dvd (smooth_dvd h.sm (SC G).index_dvd_card) q.range.card_subgroup_dvd_card
 have u:=sm_est NP.ne' s (a 2 2 (by decide)) (a 3 2 (by decide)) (a 5 1 (by decide))
 apply h.size.not_ge
 change Nc (Proj G)≤_
 rw[<-q.range.card_mul_index]
 exact(Nm u l).trans (by decide)
end
section
open Module Subgroup
variable{G:Sg Fh}{L:LS C M8}{U:Type}[AG U]
 [Mo C U][FD C U][NO U]
 {hn:norm8 G L}{r:L->End C U}
def Gf(hn:norm8 G L)(r:L->End C U)(g:G)(b:U ≃ₗ[C] U):=
 ∀x y,b (r x y)=r (FK hn g x) (b y)
omit [FD C U] [NO U] in
lemma Gf.mul{g t:G}{b c:U ≃ₗ[C] U}
  (h:Gf hn r g b)(k:Gf hn r t c):Gf hn r (g*t) (b*c):=by
 intro x y
 rw[LA,k,h,GD,LA]
omit [FD C U] [NO U] in
lemma Gf.inv{g:G}{b:U ≃ₗ[C] U}
  (h:Gf hn r g b):Gf hn r g⁻¹ b⁻¹:=by
 intro x y
 apply b.injective
 rw[h,<-GD,MC,aO]
 simp
def TS(hn:norm8 G L)(r:L->End C U):
  Sg (U ≃ₗ[C] U) where
 carrier:={b|b.det=1∧∃g,Gf hn r g b}
 one_mem':=⟨MO _,1,λ x y=>by rw[aO];rfl⟩
 mul_mem':=by
  rintro b c ⟨a,g,d⟩ ⟨e,k,f⟩
  exact⟨by rw[Mm,a,e,mO],g*k,d.mul f⟩
 inv_mem':=by
  rintro b ⟨a,g,d⟩
  exact⟨by rw[MI,a,B9],g⁻¹,d.inv⟩
lemma Gf.det1{g:G}{b:U ≃ₗ[C] U}(h:Gf hn r g b):
  ∃c:TS hn r,Gf hn r g c.val:=by
 have f:0<Fr C U:=MP
 obtain⟨c,a⟩:=IE (Ld b).val⁻¹ f
 have d:c≠0:=by
  intro j
  rw[j,Zp f.ne'] at a
  exact Iz (Ld b).ne_zero a.symm
 let w:=DE C U (Um c d)*b
 have e (v:U):w v=c•b v:=rfl
 have i:Gf hn r g w:=λ x v=>by rw[e,h,e,Ms]
 have k:Ld w=1:=by
  apply Ue
  rw[LD,show w.toLinearMap=c•b.toLinearMap from lE e,
   AR,a,<-LD,ic (Ld b).ne_zero,Uo]
 exact⟨⟨w,k,g,i⟩,i⟩
omit [FD C U] [NO U] in
lemma Gf.unique(i:irFamily G.subtype)(f:free8 L)(ht:Fi r)
  {g t:G}{b:U ≃ₗ[C] U}(h:Gf hn r g b)(k:Gf hn r t b):
  qmap G g=qmap G t:=by
 have j (x:L):FK hn (g*t⁻¹) x=x:=by
  apply ht
  apply lE
  intro y
  have d:=(h.mul k.inv) x y
  rw[MC] at d
  exact d.symm
 let a:=g*t⁻¹
 obtain⟨z,l⟩:=ME (GM G a)
 have c:Me (GM G a) z=⊤:=by
  apply(f _ _).resolve_left l
  intro x n v e
  rw[Mi] at e ⊢
  have d:GM G a*x*GM G a⁻¹=x:=Ca Sv (j ⟨x,n⟩)
  have m:=Ca (·*GM G a) d
  rw[MA _ (GM G a⁻¹),<-Mm,Ic,MO,mO] at m
  rw[<-Ma,m,Ma,e,Ms]
 rw[<-mo,<-MI,<-Mm,<-MO (qmap G)]
 exact(peq i _ _).mpr ⟨z,λ v=>Mi.mp
  (show v∈Me (GM G a) z by rw[c];trivial)⟩
end
section
open Module Subgroup
variable{G:Sg Fh}{L:LS C M8}{U:Type}[AG U]
 [Mo C U][FD C U][NO U]
 {hn:norm8 G L}{r:L->End C U}
def TI(r:L->End C U):=
 ∀W:Sm C U,(∀(x:L) y,y∈W->r x y∈W)->W=⊥∨W=⊤
lemma Gf.scalar(i:irFamily G.subtype)(e:TI r)
  {g:G}{b:U ≃ₗ[C] U}(h:Gf hn r g b)(f:qmap G g=1):
  ∃c:C,∀y,b y=c•y:=by
 obtain⟨c,d⟩:=(HR i g).mp ((Qi _).mp f)
 have j (x:L):FK hn g x=x:=by
  apply Se
  apply lE
  intro y
  change g.val (x.val (g.val.symm y))=x.val y
  have ht:g.val (x.val (g.val.symm y))=x.val (g.val (g.val.symm y)):=by
   rw[d,d,Ms];rfl
  rwa[g.val.apply_symm_apply] at ht
 obtain⟨z,k⟩:=ME b.toLinearMap
 have ht:Me b.toLinearMap z=⊤:=by
  apply(e _ _).resolve_left k
  intro x y a
  rw[Mi] at a ⊢
  rw[LC] at a ⊢
  rw[h x y,j,a,Ms]
 exact⟨z,λ y=>Mi.mp
  (show y∈Me b.toLinearMap z by rw[ht];trivial)⟩
lemma T8(i:irFamily G.subtype)(f:free8 L)(ht:Fi r)
  (hn:norm8 G L):
  ∃q:TS hn r→*Proj G,∀b:TS hn r,∀g:G,Gf hn r g b.val->q b=qmap G g:=by
 choose a d using λ b:TS hn r=>b.property.2
 have s (b:TS hn r) (g:G) (e:Gf hn r g b.val):
   qmap G (a b)=qmap G g:=(d b).unique i f ht e
 refine⟨⟨⟨λ b=>qmap G (a b),?_⟩,?_⟩,s⟩
 ·exact(s 1 1 (λ x _=>by rw[aO];rfl)).trans (MO _)
 intro b c
 exact(s (b*c) _ ((d b).mul (d c))).trans (Mm _ _ _)
lemma T9[Ft G](j:irFamily G.subtype)(k:TI r)
  (q:TS hn r→*Proj G)
  (l:∀b:TS hn r,∀g:G,Gf hn r g b.val->q b=qmap G g):
  Ft (TS hn r)∧q.ker≤SC (TS hn r):=by
 have s (b:q.ker):∃c:C,∀y,b.val.val y=c•y:=by
  obtain⟨g,e⟩:=b.val.property.2
  exact e.scalar j k ((l _ _ e).symm.trans b.property)
 choose c d using s
 have m (b:q.ker):c b^Fr C U=1:=by
  have f:(b.val.val.det:C)=1:=Ca UV b.val.property.1
  rw[LD,show b.val.val.toLinearMap=c b•lI from lE (d b),
   AR,CX,mO] at f
  exact f
 have n:NZ (Fr C U):=⟨MP.ne'⟩
 have:=(nr (Fr C U)).2
 have:Ft q.ker:=A6 (λ b=>(⟨c b,m b⟩:RS (Fr C U)))
  λ a b h=>Se (Se (Et λ y=>by
   rw[d a,d b,show c a=c b from Ca Sv h]))
 constructor
 ·apply Nz
  rw[<-q.ker.card_mul_index,Sk]
  exact Nat.mul_ne_zero NP.ne' NP.ne'
 intro b i
 apply AH.mpr
 intro a
 apply Se
 apply Et
 intro y
 change a.val (b.val y)=b.val (a.val y)
 have z:∀y,b.val y=c ⟨b,i⟩•y:=d ⟨b,i⟩
 rw[z,z,Ms]
end
section
open Module Subgroup
variable{G:Sg Fh}{L:LS C M8}{U:Type}[AG U]
 [Mo C U][FD C U][NO U]
 {hn:norm8 G L}{r:L->End C U}
variable[Ft G]
lemma MH(h:Large G)(i:free8 L)(hn:norm8 G L)
  (ht:Fi r)(j:TI r)(l:Fr C U≤3)
  (c:G->Bool)(m:∀g k,c g=c k->∃b,Gf hn r (g*k⁻¹) b):False:=by
 obtain⟨q,d⟩:=T8 h.ir i ht hn
 obtain⟨F,z⟩:=T9 h.ir j q d
 let T:TS hn r→*End C U:={
  toFun x:=x.val.toLinearMap
  map_one':=rfl
  map_mul' _ _:=rfl}
 apply T7 h l T (λ _ _ e=>Se (Et (Lf e))) q z
 let D:=Proj G⧸q.range
 let a:=λ x:D=>Rl (Qo x)
 have n:Fi (λ x=>c (a x)⁻¹):=by
  intro x y e
  obtain⟨b,o⟩:=m (a x)⁻¹ (a y)⁻¹ e
  obtain⟨w,p⟩:=o.det1
  have f:=d w _ p
  rw[II,Mm,MI,show qmap G (a x)=_ from Ql (Qo x),
   show qmap G (a y)=_ from Ql (Qo y)] at f
  have s:(↑(Qo x):D)=↑(Qo y):=Qe.mpr ⟨w,f⟩
  simpa using s
 exact(Ni _ n).trans (by simp)
end
section
open Module Submodule LieAlgebra LieAlgebra.IsKilling
variable{G:Sg Fh}[Ft G]{L:LS C M8}
 [Bp C L][Lk C L]{H:LS C L}[H.IsCartanSubalgebra]
 {i j:H.root}
lemma ce{x y:C}[Decidable (x=0)][Decidable (y=0)]
  (a:x=0∨x=-1)(b:y=0∨y=-1)(e:decide (x=0)=decide (y=0)):x=y:=by
 have c:x=0↔y=0:=⟨λ h=>OT (e.symm.trans (decide_eq_true h)),
  λ h=>OT (e.trans (decide_eq_true h))⟩
 grind
omit [Ft G] in
lemma Ub(n:norm8 G L){r:L→ₗ⁅C⁆ MD 3}(p:G1 r)
  (t:Fr C H≤2)(f:(Ls H).pairing i j=-1)
  (v:(Ls H).pairing j i=-1):
  ∃c:G->Bool,∀g k,c g=c k->∃b,Gf n r (g*k⁻¹) b:=by
 classical
 obtain⟨w,A⟩:=Rk t f v
 let s:=λ g=>r.comp (FK n g)
 have u (g):G1 (s g):=by
  intro W B
  apply p W
  intro x y d
  obtain⟨z,D⟩:=(HX n g).surjective x
  exact D▸(show r (HX n g z) y∈W from B z y d)
 choose a l m d using λ g=>(u g).lead w f
 let c (g:G):=decide (a g ((Ls H).coroot j)=0)
 refine⟨c,λ g k E=>?_⟩
 have e:a g=a k:=by
  apply(ST _ _ A).mpr
  rintro⟨_,rfl|rfl⟩
  ·exact(m _).trans (m _).symm
  exact ce (d g) (d k) E
 obtain⟨b,F⟩:=Hz.same (u k) (l k) (e▸l g:Hz H (s g) (a k))
 refine⟨b,λ x y=>?_⟩
 have o:=F (FK n k⁻¹ x) y
 change b (r (FK n k (FK n k⁻¹ x)) y)=
  r (FK n g (FK n k⁻¹ x)) (b y) at o
 rwa[<-GD,<-GD,MC,aO] at o
lemma large_wide(h:Large G):allWide G:=by
 intro L s t f n H u O o
 by_contra! l
 have:(Ls H).IsIrreducible:=AY.mpr Ii
 rcases T2 o l with d|⟨d,m,i,j,b,e⟩
 ·rw[SE,<-RD H] at d
  have:NO L:=IsSimple.nontrivial C L
  let:Lr (End C L):=Bx
  have ht:Fi (ad C L):=(ad C L).ker_eq_bot.mp (by simp)
  have a:TI (ad C L):=by
   intro W w
   let J:Bs C L:=⟨W,λ{x y}=>w x y⟩
   exact(Ch J).imp (Ca AP)
    (Ca AP)
  exact MH h f n ht a d (λ _=>true)
   (λ g k _=>⟨HX n _,λ x y=>(FK n _).map_lie x y⟩)
 rw[SE] at d
 obtain⟨r,ht,a⟩:=T6 d m b e
 obtain⟨c,p⟩:=Ub n a d b e
 exact MH h f n ht a (VD 3).le c p
end

-- Pass to the symplectic double cover. Pair inverse weights in a symplectic
-- basis. The fourth exterior power now gives relations in four variables.
section
open Module Subgroup
variable{G H:Sg Fh}{B:fO}
def I3(B:fO)(g:Fh):=∀v w,B (g v) (g w)=B v w
def overSp(G:Sg Fh)(B:fO):Sg Fh where
 carrier:={g|I3 B g∧∃h:G,PR g h.val}
 one_mem':=⟨λ _ _=>rfl,1,Gp _⟩
 mul_mem':=by
  rintro x y ⟨c,g,d⟩ ⟨e,t,ht⟩
  exact⟨λ a b=>(c (y a) (y b)).trans (e a b),g*t,pm d ht⟩
 inv_mem':=by
  rintro x ⟨c,g,d⟩
  refine⟨λ a b=>?_,g⁻¹,?_⟩
  ·simpa using(c (x⁻¹ a) (x⁻¹ b)).symm
  apply Jk (k:=g.val)
  simpa using pm (Gp x⁻¹) (ps d)
lemma MJ(B:fO):∃v w,B v w≠0:=by
 obtain⟨v,a⟩:=EN (0:E8)
 by_contra! h
 exact a (B.injective (by rw[Mz];exact lE (h v)))
lemma OL(r:RE G B)(g:G):
  ∃x:overSp G B,PR x.val g.val:=by
 obtain⟨c,d⟩:=r g
 have f:c≠0:=by
  obtain⟨v,w,h⟩:=MJ B
  intro a
  have i:=d (g.val.symm v) (g.val.symm w)
  rw[g.val.apply_symm_apply,g.val.apply_symm_apply,a,zero_mul] at i
  exact h i
 obtain⟨t,ht⟩:=IE c⁻¹ (by decide:0<2)
 have b:t≠0:=by intro e;rw[e,Zp (by decide:2≠0)] at ht;exact Iz f ht.symm
 let x:=DE C E8 (Um t b)*g.val
 have a (v):x v=t•g.val v:=rfl
 have j:I3 B x:=by
  intro v w
  rw[a,a,Ms B,La,Ms,SM,SM,d,<-MA,
   <-sq,ht,iL f]
 exact⟨⟨x,j,g,t,a⟩,t,a⟩
lemma oM(i:irFamily G.subtype)(r:RE G B):
  ∃q:overSp G B→*Proj G,Fs q∧
   ∀x:overSp G B,∀g:G,PR x.val g.val->q x=qmap G g:=by
 choose a b using λ x:overSp G B=>x.property.2
 have s (x:overSp G B) (g:G) (h:PR x.val g.val):
   qmap G (a x)=qmap G g:=(peq i _ _).mpr (PT (ps (b x)) h)
 let q:overSp G B→*Proj G:={
  toFun x:=qmap G (a x)
  map_one':=(s 1 1 (Gp _)).trans (MO _)
  map_mul' x y:=(s _ (a x*a y) (pm (b x) (b y))).trans (Mm _ _ _)}
 refine⟨q,?_,s⟩
 intro d
 obtain⟨x,c⟩:=OL r (Rl d)
 exact⟨x,(s _ _ c).trans (Ql _)⟩
lemma oL(h:∀x:H,∃g:G,PR x.val g.val)(n:ℕ):
  wLie H n≤wLie G n:=by
 intro X a
 refine⟨a.1,λ W w=>a.2 _ λ x=>?_⟩
 obtain⟨g,c,b⟩:=h x
 have e:Em n (GM H x)=(c^n)•Em n (GM G g):=by
  apply WE
  intro v
  rw[La,At,At,
   show GM H x∘v=λ i=>c•(GM G g∘v) i from funext λ _=>b _,
   aU _ (λ _=>c) (GM G g∘v)]
  simp
 rw[e]
 exact(pr W).toSubmodule.smul_mem _ (w g)
end
section
open Module Subgroup
variable{G:Sg Fh}{B:fO}
structure SpData(G:Sg Fh)(B:fO):Prop where
 alt:Fw B
 iso:∀g:G,I3 B g.val
 ir:irFamily G.subtype
 move:spMoves G 2 B
 hard:∀X,Gk B X->X∈wLie G 4->X=0
 size:6635520<Nc G
 sm:smooth235 (Nc G)
 minus:LN C∈G
 eight:∀{J:Type} [Gr J] [Ft J] (ι:J→*G),(∀x y:J,x*y=y*x)->
  Ip 2 J->∀x,PR ((ι x)^8).val 1
lemma SpData.res(h:SpData G B):RE G B:=
 λ g=>⟨1,λ v w=>(h.iso g v w).trans (Om _).symm⟩
lemma MK{x:Fh}(b:I3 B x)(p:PR x 1):
  x=1∨x=LN C:=by
 obtain⟨v,w,h⟩:=MJ B
 obtain⟨c,d⟩:=p
 have e (y):x y=c•y:=d y
 have a:=b v w
 rw[e,e,Ms B,La,Ms,SM,SM,<-MA] at a
 have ht:c*c=1:=mC h (a.trans (Om _).symm)
 rcases AV.mp (show c^2=1 from(sq c).trans ht) with rfl|rfl
 ·exact .inl (Et λ y=>(e y).trans (one_smul _ _))
 exact .inr (Et λ y=>(e y).trans (nS C y))
lemma om(G:Sg Fh)(B:fO):
  LN C∈overSp G B:=
 ⟨λ v w=>by simp,1,-1,λ y=>(nS C y).symm⟩
lemma Uc[Ft G](i:irFamily G.subtype)(r:RE G B):
  Nc (overSp G B)=2*Nc (Proj G):=by
 obtain⟨q,s,b⟩:=oM i r
 let x:overSp G B:=⟨LN C,om G B⟩
 have f:q x=1:=(b _ 1 ⟨-1,λ y=>(nS C y).symm⟩).trans (MO _)
 have n:(1:overSp G B)≠x:=by
  intro e
  obtain⟨v,j⟩:=EN (0:E8)
  exact cN j (Ca (λ y:overSp G B=>y.val v) e.symm)
 have k:(q.ker:Set (overSp G B))={1,x}:=by
  ext a
  rw[AT,If,SetLike.mem_coe,Mk]
  refine⟨λ l=>?_,by rintro(rfl|rfl);exact MO _;exact f⟩
  obtain⟨g,c⟩:=a.property.2
  have d:=(b _ _ c).symm.trans l
  rw[<-MO (qmap G)] at d
  exact(MK a.property.1 (PT c ((peq i _ _).mp d))).imp
   (λ h=>Se h) (λ h=>Se h)
 rw[<-q.ker.card_mul_index,Sk,MT.mpr s,card_top]
 congr 1
 change Nc (q.ker:Set (overSp G B))=2
 rw[NE,k,Sp n]
lemma oE[Ft G](h:Large G)(r:RE G B)
  [Ft (overSp G B)]{J:Type}[Gr J][Ft J](ι:J→*(overSp G B))
  (c:∀x y:J,x*y=y*x)(p:Ip 2 J)(x:J):
  PR ((ι x)^8).val 1:=by
 obtain⟨q,s,d⟩:=oM h.ir r
 obtain⟨N,m,n,_⟩:=h.min
 have e:coreFree (Proj G) 2:=λ K _=>no_pcore m n K
 let T:=GM (overSp G B)
 have f:=dc T (GI _) q s e ι c p
 obtain⟨k,i⟩:=WL (T.comp ι)
 have j:q ((ι x)^8)=1:=(Mp q _ _).trans (f.2 x 3
  ((RB _).trans (i.trans_eq (VD 8))))
 obtain⟨g,b⟩:=((ι x)^8).property.2
 have a:=(d _ _ b).symm.trans j
 rw[<-MO (qmap G)] at a
 exact PT b ((peq h.ir _ _).mp a)
lemma sympl_large[Ft G](h:Large G)(l:wLie G 2≠⊥):
  ∃(H:Sg Fh) (_:Ft H) (B:fO),SpData H B:=by
 have f:=large_wide h
 obtain⟨B,r,j,ht⟩:=sp_of_lie h f (wLie_norm G 2) lr l
 let H:=overSp G B
 have i:Nc H=2*(SC G).index:=Uc h.ir r
 have s:6635520<Nc H:=by rw[i];have:=h.size;omega
 have:Ft H:=Nz (by omega)
 refine⟨H,this,B,j,λ g=>g.property.1,?_,?_,?_,s,?_,om _ _,@λ J _ _=>oE h r (J:=J)⟩
 ·intro W w
  apply h.ir W
  intro g y k
  obtain⟨x,d⟩:=OL r g
  obtain⟨c,e⟩:=ps d
  change g.val y∈W
  rw[e]
  exact W.smul_mem _ (w x _ k)
 ·intro X d
  exact oL (G:=H) (λ g=>(OL r g).imp λ _=>ps) 2 (ht _ d)
 ·intro X d m
  have n:X∈wLie G 2⊓wLie G 4:=
   ⟨ht _ d,oL (λ g:H=>g.property.2) 4 m⟩
  rwa[sp_tight h f,lB] at n
 obtain⟨a,b,c,e⟩:=smooth_dvd h.sm (SC G).index_dvd_card
 exact⟨a+1,b,c,by rw[i,PS,MA,MA];rw[MA] at e;exact ML _ e⟩
end
section
open Module
abbrev SV:=Fin 4->Cˣ
abbrev Zv:=Fin 4->ℤ
abbrev JW:=Fin 4 ↪ IX
def FY(z:SV)(v:Zv):=∏i,z i^v i
def zd(z:SV)(i:IX):=if i.2 then (z i.1)⁻¹ else z i.1
def zm:SV:=λ _=>-1
def I4(v:Zv):=∀i,-2≤v i∧v i≤2
def rE(A:Sg SV):Set Zv:=
 {v|I4 v∧FY zm v=1∧∀z∈A,FY z v=1}
def rig4(A:Sg SV):=
 ∀f:Md C (Fin 4->C),(∀v∈rE A,f (Zr v)=0)->f=0
def Hc(s:fI IX)(i:Fin 4):ℤ:=
 (if(i,false)∈s then 1 else 0)-(if(i,true)∈s then 1 else 0)
def Ro(a:JW):=Hc (Finset.univ.map a)
lemma rB(a c:JW):I4 (Ro a-Ro c):=by
 intro i
 simp only[CL,Ro,Hc]
 split_ifs<;>omega
lemma MQ(s:fI IX)(z:SV):
  FY z (Hc s)=∏i∈s,zd z i:=by
 have e:∏i∈s,zd z i=∏i:IX,if i∈s then zd z i else 1:=by
  rw[<-Cy,Bv,CT]
 rw[e,Fintype.prod_prod_type]
 apply Bz rfl
 intro i _
 rw[Fintype.prod_bool,Hc,_root_.zpow_sub]
 simp only[zd,Bt,it,iF]
 split_ifs<;>simp[mc]
lemma er(a c:JW)(z:SV)
  (h:∏i,zd z (a i)=∏i,zd z (c i)):FY z (Ro a-Ro c)=1:=by
 have e:FY z (Ro a-Ro c)=FY z (Ro a)*(FY z (Ro c))⁻¹:=by
  simp only[FY,CL,_root_.zpow_sub,Db,DH]
 rw[e,Ro,Ro,MQ,MQ,Finset.prod_map,Finset.prod_map,h,MC]
lemma MV(s:fI IX)(f:Md C (Fin 4->C)):
  f (Zr (Hc s))=∑i∈s,f (Ps i.1 1)*PC i:=by
 have e (i:Fin 4):
   (Hc s i:C)=∑j∈s,(Ps j.1 1:Fin 4->C) i*PC j:=by
  let g:=λ j:IX=>(Ps j.1 1:Fin 4->C) i*PC j
  have h:∑j∈s,g j=∑j:IX,if j∈s then g j else 0:=by
   rw[<-fF,Bv,CT]
  change _=∑j∈s,g j
  rw[h,fT,AB i]
  ·rw[FB]
   simp[g,Hc,PC]
   split_ifs<;>simp
  ·intro k _ a
   exact Fz λ j _=>by simp[g,Pn (Ns a)]
  simp
 have ht:Zr (K:=C) (Hc s)=∑i∈s,PC i•(Ps i.1 1:Fin 4->C):=by
  funext i
  rw[Finset.sum_apply]
  exact(e i).trans (Fc rfl λ j _=>mc _ _)
 rw[ht,mS]
 exact Fc rfl λ i _=>by rw[Ms,SM,mc]
end
section
open Module Submodule
variable{G:Sg Fh}{B:fO}{b:Mb IX C E8}
 {A:Sg SV}
def Hd(G:Sg Fh)(b:Mb IX C E8)(z:SV):=
 ∃g:G,∀i,GM G g (b i)=(zd z i:C)•b i
lemma Ug(h:SpData G B)(m:pairedB B b)(n:∀z∈A,Hd G b z):
  rig4 A:=by
 choose g o using λ z:A=>n z.val z.property
 intro f p
 let u:=λ i:Fin 4=>f (Ps i 1)
 let X:=∑i,u i•GF B b i i
 have k (j:IX):X (b j)=(u j.1*PC j)•b j:=by
  simp only[X,Ad,La,m.chart,F9]
  rw[AB j.1]
  ·rw[IP rfl,SS]
  ·intro i _ r
   rw[IN (Ns r),Zs,SZ]
  simp
 have l:Gk B X:=by
  intro v w
  simp only[X,Ad,mS,La,Ms,<-DT]
  refine Fc rfl λ i _=>?_
  have e:Gk B (GF B b i i):=by
   intro x y
   rw[GF,Am,MN,Am,JU h.alt,
    Am,MN]
  rw[e,SN]
 have e:X∈wLie G 4:=by
  apply Lx G 4 g b (λ z i=>(zd z.val i:C)) o X _ k (h.move _ l).1
  intro a c s
  have t:Ro a-Ro c∈rE A:=by
   refine⟨rB _ _,er _ _ _ ?_,λ z D=>er _ _ _ ?_⟩
   ·have d (i:IX):zd zm i=-1:=by simp[zd,zm]
    simp only[d]
   apply Ue
   simpa using s ⟨z,D⟩
  have d:=p _ t
  rw[show Zr (K:=C) (Ro a-Ro c)=Zr (Ro a)-Zr (Ro c) by
   ext;simp[Zr],MS,Sz,Ro,Ro,MV,MV,Finset.sum_map,
   Finset.sum_map] at d
  exact d
 have E:=h.hard _ l e
 apply(Pf C (Fin 4)).ext
 intro i
 have d:=k (i,false)
 rw[E,Ai,PC] at d
 have F:u i=0:=by simpa using(sz.mp d.symm).resolve_right (b.ne_zero _)
 simpa[u] using F
end
section
open Module Matrix
variable{A:Sg SV}
def Sq(v:Zv):ℝ:=∑i,(v i:ℝ)^2
lemma I5{X:Set SV}(x:X.Finite)
  (M:BY (Fin 4) (Fin 4) ℤ)(m:M.det≠0)
  (e:∀i,∀z∈X,FY z (M.row i)=1):
  (X.ncard:ℝ)≤((∑i,Sq (M.row i))/4)^2:=by
 have:Ft X:=x
 have l:=KY M m (λ z:X=>z.val) BS
  (λ z i=>e i _ z.property)
 rw[NE] at l
 have a:(X.ncard:ℝ)^2≤(M.det.natAbs:ℝ)^2:=by gcongr
 rw[Nat.cast_natAbs,Int.cast_abs,sq_abs,iD] at a
 have b:=a.trans (KW _)
 apply(sq_le_sq₀ (by positivity) (by positivity)).mp
 rw[<-Pm]
 norm_num only[Nat.cast_ofNat,Nat.reduceMul] at b ⊢
 exact b
def rO(X Y:Set SV)(c d:ℝ)(v:Zv):=
 Sq v≤c∧(∀z∈X,FY z v=1)∧(d<Sq v->∀z∈Y,FY z v=1)
lemma TB(h:rig4 A){X Y:Set SV}{c d:ℝ}
  (x:X.Finite)(y:Y.Finite)
  (r:∀v∈rE A,∃u,(v=u∨v=u+u)∧rO X Y c d u):
  (X.ncard:ℝ)≤((3*c+d)/4)^2∨(Y.ncard:ℝ)≤c^2:=by
 obtain⟨M,m,a⟩:=JA {u|rO X Y c d u} (by
  intro f b
  apply h f
  intro v l
  obtain⟨u,n,g⟩:=r v l
  rcases n with rfl|rfl
  ·exact b _ g
  rw[show Zr (K:=C) (u+u)=Zr u+Zr u by ext;simp[Zr],
   mA,b _ g,Za])
 change ∀i,rO X Y c d (M.row i) at a
 have k:0≤(∑i,Sq (M.row i))/4:=by unfold Sq;positivity
 by_cases e:∀i,d<Sq (M.row i)
 ·right
  apply(I5 y M m (λ i=>(a i).2.2 (e i))).trans
  apply Pl k
  have o:=Ap (s:=Fu) λ i _=>(a i).1
  norm_num at o
  linarith
 push Not at e
 obtain⟨j,t⟩:=e
 left
 apply(I5 x M m (λ i=>(a i).2.1)).trans
 apply Pl k
 have p:∑i,Sq (M.row i)≤∑i:Fin 4,(c+if i=j then d-c else 0):=by
  refine Ap λ i _=>?_
  split
  ·subst i;linarith
  simpa using(a i).1
 simp[Fd] at p
 linarith
lemma rig4.bound[Ft A](h:rig4 A):Nc A≤256:=by
 have a:=TB h (Sf (A:Set SV)) (Sf (A:Set SV))
  (c:=16) (d:=16) λ v b=>⟨v,.inl rfl,by
   unfold Sq
   have u:∀i,(v i:ℝ)^2≤4:=by
    intro i
    obtain⟨l,a⟩:=b.1 i
    have e:(-2:ℝ)≤v i:=by exact_mod_cast l
    have f:(v i:ℝ)≤2:=by exact_mod_cast a
    nlinarith
   exact(Ap (s:=Fu) (λ i _=>u i)).trans (by norm_num),b.2.2,λ _=>b.2.2⟩
 rw[<-NE] at a
 norm_num at a
 exact_mod_cast a
end
section
open scoped Classical
variable{v u:Zv}{A:Sg SV}
def Ob(a:ℤ):=a=1∨a=-1
def H0(v:Zv):=∀i,Ob (v i)
lemma MW(z w:SV)(v:Zv):
  FY (z*w) v=FY z v*FY w v:=by
 simp only[FY,DL,mul_zpow,Db]
lemma es(z:SV)(v:Zv):FY (z^2) v=FY z (v+v):=by
 rw[sq,MW]
 simp only[FY,PA,_root_.zpow_add,Db]
lemma Vv(v:Zv):FY 1 v=1:=by simp[FY]
lemma MX{a:ℤ}(b:Ob a):(a:ℝ)^2=1:=by
 rcases b with rfl|rfl<;>norm_num
lemma Uh{a:ℤ}(b:-2≤a∧a≤2):(a:ℝ)^2≤4:=by
 obtain⟨b,c⟩:=b
 interval_cases a<;>norm_num
lemma tS(h:∀i,-1≤u i∧u i≤1):
  Sq u≤4∧(3<Sq u->H0 u):=by
 have ht (i):(u i:ℝ)^2≤1:=by
  obtain⟨a,d⟩:=h i
  interval_cases u i<;>norm_num
 constructor
 ·simpa[Sq] using(Ap (s:=Fu) λ i _=>ht i)
 intro x i
 by_contra b
 have c:u i=0:=by have:=h i;unfold Ob at b;omega
 have a:Sq u≤∑j:Fin 4,((1:ℝ)+if i=j then -1 else 0):=by
  refine Ap λ j _=>?_
  split
  ·subst j;simp[c]
  simpa using ht j
 simp[Fd] at a
 linarith
lemma H0.tiny(h:H0 v):∀i,-1≤v i∧v i≤1:=by
 intro i
 rcases h i with a|a<;>omega
lemma JX(h:I4 v)(n:∀i,¬Ob (v i)):
  ∃u,v=u+u∧∀i,-1≤u i∧u i≤1:=by
 refine⟨λ i=>v i/2,funext λ i=>?_,λ i=>?_⟩
 ·have:=h i
  have a:=n i
  unfold Ob at a
  rw[PA];omega
 have:=h i
 dsimp only
 omega
lemma Zb{a:ℤ}(h:-2≤a∧a≤2):
  (-1:Cˣ)^a=if Ob a then -1 else 1:=by
 obtain⟨b,c⟩:=h
 interval_cases a<;>norm_num[Ob]
lemma MY(h:I4 v)(m:FY zm v=1){i:Fin 4}
  (d:Ob (v i)):Sq v≤10:=by
 obtain⟨j,e,a⟩:∃j,j≠i∧Ob (v j):=by
  by_contra! n
  unfold FY zm at m
  rw[BV i,Zb (h i),IP d] at m
  ·have g:=Ca UV m
   norm_num at g
  ·exact λ j _ b=>(Zb (h j)).trans (IN (n j b))
  simp
 have f:Sq v≤∑k:Fin 4,((4:ℝ)+(if k=i then -3 else 0)+if k=j then -3 else 0):=by
  refine Ap λ k _=>?_
  by_cases l:k=i
  ·subst k;norm_num[MX d,Ns e]
  by_cases c:k=j
  ·subst k;norm_num[MX a,e]
  simpa[l,c] using Uh (h k)
 norm_num[Fd] at f
 exact f
end
section
open Set
variable{A:Sg SV}[Ft A]
lemma Uj:zm≠1:=by
 intro h
 have a:=Ca (λ z:SV=>(z 0:C)) h
 change(-1:C)=1 at a
 norm_num at a
lemma JY:zm^2=1:=by funext i;simp[zm,sq]
lemma rig4.odd(h:rig4 A)(o:Odd (Nc A)):Nc A≤72:=by
 obtain⟨n,p⟩:=o
 have ht (z:SV) (a:z∈A):z^(2*n+1)=1:=by
  rw[<-p]
  exact Ca Sv (show(⟨z,a⟩:A)^Nc A=1 from Po)
 let Y:=(A:Set SV)∪(λ z=>zm*z) '' (A:Set SV)
 have g:=Sf (A:Set SV)
 have j:Y.ncard=Nc A*2:=by
  have r:Di (A:Set SV) ((λ z=>zm*z) '' (A:Set SV)):=by
   rw[Ar]
   rintro _ m ⟨y,j,rfl⟩
   have f:zm∈A:=by simpa using A.mul_mem m (A.inv_mem j)
   have e:=ht _ f
   rw[pS,Pm,JY,Op,Om] at e
   exact Uj e
  rw[sE r g (g.image _),Si _
   (λ _ _ e=>C8 e),<-NE,mul_two]
  rfl
 have f:=TB h g (show Y.Finite from g.union (g.image _)) (c:=10) (d:=4)
  (by
   intro v b
   by_cases e:∃i,Ob (v i)
   ·obtain⟨i,s⟩:=e
    refine⟨v,.inl rfl,MY b.1 b.2.1 s,b.2.2,λ _ z a=>?_⟩
    rcases a with a|⟨y,j,rfl⟩
    ·exact b.2.2 _ a
    rw[MW,b.2.1,b.2.2 _ j,mO]
   push Not at e
   obtain⟨u,rfl,t⟩:=JX b.1 e
   have k:=(tS t).1
   refine⟨u,.inr rfl,k.trans (by norm_num),?_,λ w=>(k.not_gt w).elim⟩
   intro z a
   have l:(z^(n+1))^2=z:=by
    rw[<-Pm,show(n+1)*2=2*n+1+1 by omega,pS,ht z a,Om]
   exact(Ca (λ x=>FY x u) l).symm.trans
    ((es (z^(n+1)) u).trans (b.2.2 _ (A.pow_mem a _))))
 rw[j,<-NE] at f
 norm_num at f
 by_contra! B
 have m:(73:ℝ)≤Nc A:=by exact_mod_cast B
 rcases f with f|f<;>linarith
end
section
open Subgroup
variable{A:Sg SV}[Ft A]
def sqGroup(A:Sg SV):=A.map (powMonoidHom 2)
lemma G2(A:Sg SV):sqGroup A≤A:=by
 rintro _ ⟨x,a,rfl⟩
 exact A.pow_mem a 2
lemma I6(A:Sg SV)[Ft A]:Ft (sqGroup A):=
 A6 (Cx (G2 A)) (Da _)
def Hn(z:SV):=z^2=1∧∏i,z i=1
def I7(v:Zv):=∀i j,Ob (v i)↔Ob (v j)
lemma sv{z:SV}(h:z^2=1)(i:Fin 4):z i=1∨z i=-1:=by
 have a:z i^2=1:=by simpa only[Pa,CJ] using Cf h i
 have b:(z i:C)^2=1:=by rw[<-Uv,a];rfl
 exact(AV.mp b).imp (λ e=>Ue e) (λ e=>Ue e)
lemma Uk{z:SV}(a:Hn z){v:Zv}(c:H0 v):
  FY z v=1:=by
 refine Eq.trans ?_ a.2
 apply Bz rfl
 intro i _
 rcases sv a.1 i with h|h<;>rcases c i with b|b<;>simp[h,b]
lemma rig4.V2(h:rig4 A)(s:∀v∈rE A,I7 v):
  Nc (sqGroup A)≤16∧
  (16≤Nc (sqGroup A)->∀z,Hn z->z∈sqGroup A):=by
 let X:=(sqGroup A:Set SV)
 have f:X.Finite:=I6 A
 have k (z) (c:Hn z):(X.ncard:ℝ)≤((3*4+3)/4)^2∨
   ((insert z X).ncard:ℝ)≤4^2:=by
  apply TB h f (f.insert _)
  intro v g
  obtain⟨u,d,l⟩:∃u,(v=u∨v=u+u)∧∀i,-1≤u i∧u i≤1:=by
   by_cases e:∃i,Ob (v i)
   ·obtain⟨i,m⟩:=e
    exact⟨v,.inl rfl,H0.tiny (λ j=>(s _ g i j).mp m)⟩
   push Not at e
   obtain⟨u,d,n⟩:=JX g.1 e
   exact⟨u,.inr d,n⟩
  have e:∀x∈X,FY x u=1:=by
   rintro _ ⟨x,b,rfl⟩
   change FY (x^2) u=1
   rcases d with rfl|rfl
   ·exact g.2.2 _ (A.pow_mem b _)
   rw[es,g.2.2 _ b]
  refine⟨u,d,(tS l).1,e,λ ht x b=>?_⟩
  rcases b with rfl|b
  ·exact Uk c ((tS l).2 ht)
  exact e _ b
 have ht (c:16≤X.ncard) (z) (s:Hn z):(insert z X).ncard≤16:=by
  have d:(16:ℝ)≤X.ncard:=by exact_mod_cast c
  have a:=(k z s).resolve_left (by norm_num;linarith)
  norm_num at a
  exact_mod_cast a
 rw[show Nc (sqGroup A)=X.ncard from NE X]
 change X.ncard≤16∧(16≤X.ncard->∀z,Hn z->z∈X)
 constructor
 ·by_contra! e
  exact e.not_ge ((Sn (Set.subset_insert 1 X) (f.insert _)).trans (ht e.le 1 (by simp[Hn])))
 intro b z c
 by_contra o
 have a:=ht b z c
 rw[Aq o f] at a
 omega
end

-- Analyze signs and permutations in a Sylow 2-subgroup. A large order
-- forces a plane reflection, together with either a factor 25 in the order
-- or a quarter-turn supported on the plane.
section
open Subgroup
abbrev Fl:=fI (Fin 4)
def cZ(s:Fl)(z:SV):SV:=λ i=>if i∈s then z i else 1
def ZZ(s:Fl):SV:=cZ s zm
lemma sV(s:Fl)(i:Fin 4):
  ZZ s i=if i∈s then -1 else 1:=rfl
lemma JZ:Fi ZZ:=by
 intro s t h
 ext i
 have e:=Ca UV (Cf h i)
 rw[sV,sV] at e
 split_ifs at e<;>norm_num at e<;>tauto
lemma M0(s:Fl):ZZ s^2=1:=by
 funext i
 simp[sq,sV]
lemma H1:ZZ ∅=1:=by ext i;simp[sV]
lemma su:ZZ Fu=zm:=by ext i;simp[sV,zm]
lemma J0(s:Fl):ZZ sᶜ=zm*ZZ s:=by
 funext i
 simp[sV,zm]
lemma I8(s t:Fl):cZ s (ZZ t)=ZZ (s∩t):=by
 funext i
 simp only[cZ,sV,Finset.mem_inter]
 split_ifs<;>tauto
lemma Uq{s:Fl}(h:Even s.card):Hn (ZZ s):=by
 refine⟨M0 s,?_⟩
 simp only[sV,<-Cy,Bv,CT,
  CI,h.neg_one_pow]
lemma I9{z:SV}(a:z^2=1):∃s:Fl,ZZ s=z:=by
 classical
 refine⟨Finset.univ.filter (λ i=>z i=-1),funext λ i=>?_⟩
 rw[sV]
 rcases sv a i with h|h<;>simp[h]
def fl(A:Sg SV):Set Fl:={s|ZZ s∈A}
def G3(A:Sg SV):=∀i,ZZ {i}∉A
lemma Go(A:Sg SV):
  (fl A).ncard*Nc (sqGroup A)=Nc A:=by
 let f:=(powMonoidHom (α:=SV) 2).comp A.subtype
 have e:f.range=sqGroup A:=by rw[Cp,range_subtype];rfl
 let b (s:fl A):f.ker:=⟨⟨ZZ s.val,s.property⟩,M0 s.val⟩
 have i:Fi b:=λ x y h=>Se
  (JZ (Ca (λ w:f.ker=>w.val.val) h))
 have a:Fs b:=by
  intro x
  obtain⟨s,e⟩:=I9 (z:=x.val.val) x.property
  exact⟨⟨s,show ZZ s∈A by rw[e];exact x.val.property⟩,Se (Se e)⟩
 rw[<-NE,nC (Eb b ⟨i,a⟩),
  <-e,<-Sk,card_mul_index]
lemma G4{A:Sg SV}{x:SV}(h:x∈A):x^2∈sqGroup A:=
 ⟨_,h,rfl⟩
lemma fm{A C':Sg SV}(l:A≤C'):fl A⊆fl C':=
 λ _ h=>l h
lemma HA{A:Sg SV}(m:zm∈A)(n:G3 A)
  {s:Fl}(a:s∈fl A):Even s.card:=by
 have h (t:Fl) (ht:ZZ t∈A):t.card≠1:=by
  intro e
  obtain⟨i,rfl⟩:=Finset.card_eq_one.mp e
  exact n i ht
 have c:=h s a
 have b:=h sᶜ (by rw[J0];exact A.mul_mem m a)
 rw[Finset.card_compl,FF] at b
 have l:s.card≤4:=Bn s
 rw[DU]
 omega
end
section
open Set
variable{F:Set Fl}{s t:Fl}
lemma M1:{s:Fl|Even s.card}.ncard=8:=by
 rw[<-NE,NC]
 decide
lemma Us(f:8≤F.ncard)(g:∀i,{i}∉F)
  {i j:Fin 4}(n:i≠j):∃t∈F,¬(i∈t↔j∈t):=by
 by_contra! ht
 let X:=(Fu:Fl).erase j
 let U:=X.powerset
 let E:=λ t:Fl=>t.erase j
 have m:sT E F (U:Set Fl):=by
  intro t a
  rw[BX,Fp]
  exact Finset.erase_subset_erase _ (Cz _)
 have l:Set.InjOn E F:=by
  intro t b u o a
  have e:∀k,k≠j->(k∈t↔k∈u):=by
   intro k p
   simpa[E,p] using(show k∈E t↔k∈E u by rw[a])
  ext k
  by_cases h:k=j
  ·rw[h,<-ht _ b,<-ht _ o,e i n]
  exact e _ h
 have a:E '' F=U:=by
  apply Sl (Set.image_subset_iff.mpr m) _ (Sf _)
  rw[l.ncard_image,SF,FP]
  simpa[X,Finset.card_erase_of_mem] using f
 obtain⟨k,d⟩:=(by decide:∀i j:Fin 4,∃k,k≠i∧k≠j) i j
 obtain⟨t,h,t'⟩:{k}∈E '' F:=by
  rw[a,BX,Fp]
  simp[X,d]
 have r:i∉t:=λ c=>d.1 (B0.mp (t'▸
  (show i∈E t from FE.mpr ⟨n,c⟩))).symm
 have v:j∉t:=λ c=>r ((ht _ h).mpr c)
 rw[show E t=t from Finset.erase_eq_of_notMem v] at t'
 exact g k (t'▸h)
lemma M2{i j:Fin 4}(_hn:i≠j)(h:Even (s∩{i,j}).card):
  i∈s↔j∈s:=by
 constructor
 ·intro a
  by_contra b
  rw[show s∩{i,j}={i} by ext;simp;grind] at h
  simp at h
 intro b
 by_contra a
 rw[show s∩{i,j}={j} by ext;simp;grind] at h
 simp at h
lemma Ut(h:∀t:Fl,Even t.card->Even (s∩t).card):
  s=∅∨s=Fu:=by
 by_cases a:s=∅
 ·exact .inl a
 obtain⟨i,b⟩:=Ey.mpr a
 refine .inr (Finset.eq_univ_iff_forall.mpr λ j=>?_)
 by_cases n:i=j
 ·rwa[<-n]
 exact(M2 n (h _ (by simp[n]))).mp b
lemma Tm{F:Set Fl}(h:∀t∈F,t=∅∨t=Fu):
  F.ncard≤2:=(Sn (show F⊆{∅,Fu} from λ t ht=>h t ht)).trans
   (Sp (by decide)).le
end
section
open Subgroup
variable{A:Sg SV}{F:Set Fl}
structure flipData(A:Sg SV)(F:Set Fl):Prop where
 rigid:rig4 A
 minus:zm∈A
 eight:∀z∈A,z^8=1∨z^8=zm
 cut:∀s∈F,∀z∈sqGroup A,cZ s z∈A
 live:∀i,{i}∈F->∃z∈A,(z i)^2≠1
lemma cp(s:Fl)(z:SV)(n:ℕ):
  cZ s z^n=cZ s (z^n):=by
 funext i
 simp only[cZ,Pa]
 split<;>simp
lemma flipData.V3(h:flipData A F){i}(b:{i}∈F):
  ZZ {i}∈A:=by
 obtain⟨z,c,f⟩:=h.live _ b
 have m:=h.cut _ b _ (G4 c)
 let y:=cZ {i} (z^2)
 have g:y^8=1:=by
  unfold y
  rw[cp,Pc]
  rcases h.eight _ c with e|e<;>rw[e]<;>funext j<;>simp[cZ,zm]
 have k:y≠1:=λ e=>f (by simpa[y,cZ] using Cf e i)
 obtain⟨x,r,l,o,d⟩:∃x∈A,x^2=1∧x≠1∧∀j,j≠i->x j=1:=by
  have v (n:ℕ) (j) (a:j≠i):(y^n) j=1:=by simp[y,cZ,a]
  by_cases h:y^2=1
  ·exact⟨y,m,h,k,by simpa using v 1⟩
  by_cases ht:y^4=1
  ·exact⟨_,A.pow_mem m 2,by rw[<-Pm];exact ht,h,v 2⟩
  exact⟨_,A.pow_mem m 4,by rw[<-Pm];exact g,ht,v 4⟩
 have p:x i≠1:=by
  intro e
  apply o
  funext j
  by_cases a:j=i
  ·rw[a,e];rfl
  exact d _ a
 have e:ZZ {i}=x:=by
  funext j
  by_cases a:j=i
  ·simp[a,sV,(sv l i).resolve_left p]
  simp[sV,a,d j a]
 rwa[e]
lemma flipData.separate(h:flipData A F)(n:G3 A)
  (g:8≤F.ncard):
  ∀s∈fl (sqGroup A),s=∅∨s=Fu:=by
 intro s a
 have ht:=HA h.minus n (fm (G2 A) a)
 by_cases b:s=∅
 ·exact .inl b
 by_cases c:s=Fu
 ·exact .inr c
 have l:s.card≤4:=Bn _
 have k:s.card≠4:=λ e=>c (fL (Cz s)
  (by rw[e];simp))
 have z:s.card≠0:=fZ.not.mpr b
 obtain⟨i,j,d,rfl⟩:=EB.mp (by rw[DU] at ht;omega:s.card=2)
 obtain⟨t,u,e⟩:=Us g (λ i ht=>n i (h.V3 ht)) d
 have f:=h.cut _ u _ a
 rw[I8] at f
 exact(e (M2 d (HA h.minus n f))).elim
lemma flipData.sqcut(h:flipData A F){s}(b:s∈F){t}
  (ht:t∈fl (sqGroup (sqGroup A))):s∩t∈fl (sqGroup A):=by
 obtain⟨y,c,e⟩:=ht
 change y^2=ZZ t at e
 have a:=G4 (h.cut s b y c)
 rw[cp,e,I8] at a
 exact a
end
section
open Module Subgroup
open scoped Classical
variable{i j:Fin 4}{v:Zv}{A:Sg SV}
lemma M3(n:i≠j)(z:SV)(v:Zv):
  FY (cZ {i,j} z) v=z i^v i*z j^v j:=by
 have e:FY (cZ {i,j} z) v=∏k∈({i,j}:Fl),z k^v k:=by
  rw[show({i,j}:Fl)=Finset.univ.filter (·∈({i,j}:Fl)) by ext;simp]
  rw[Cy]
  refine Bz rfl λ k _=>?_
  simp[cZ]
 rw[e,Finset.prod_insert (by simp[n]),Finset.prod_singleton]
lemma M4(a:v∈rE A)(c:ZZ {i,j}∈A):
  Ob (v i)↔Ob (v j):=by
 by_cases h:i=j
 ·rw[h]
 have e:=a.2.2 _ c
 rw[ZZ,M3 h,zm,zm,Zb (a.1 i),Zb (a.1 j)] at e
 have b:=Ca UV e
 split_ifs at b<;>norm_num at b<;>grind only
lemma RF(h:rig4 A)(n:i≠j)(c:C)
  (r:∀v∈rE A,(v i:C)+c*v j=0):False:=by
 let f:=(Lp i:Md C (Fin 4->C))+c•Lp j
 have a:f=0:=h f r
 have b:=Lf a (Ps i 1)
 simp[f,Pn n.symm] at b
lemma M5{z:Cˣ}(c:z^4=-1)
  (a:ℤ)(m:-4≤a∧a≤4)(e:z^a=1):a=0:=by
 have f:z^4≠1:=c.trans_ne (λ h=>by have b:=Ca UV h;norm_num at b)
 have g:OO z∣8:=Oo (by
  rw[show(8:ℕ)=4*2 by decide,Pm,c];simp)
 have d:¬OO z∣4:=mt oO.mp f
 have l:OO z=8:=by
  obtain⟨k,n,ht⟩:=(nP Nat.prime_two).mp (show OO z∣2^3 from g)
  interval_cases k<;>rw[ht] at d ⊢<;>simp at d ⊢
 have b:=orderOf_dvd_iff_zpow_eq_one.mpr e
 rw[l] at b
 norm_num at b
 omega
lemma M6(h:rig4 A)(n:i≠j)(z:SV)
  (k:cZ {i,j} z∈A)(b:z^4=zm)(l:v∈rE A):
  ¬Ob (v i):=by
 intro c
 have p:ZZ {i,j}∈A:=by
  have e:=A.pow_mem k 4
  rwa[cp,b] at e
 have f:=(M4 l p).mp c
 have g (w) (a:w∈rE A):z i^w i*z j^w j=1:=
  (M3 n z w).symm.trans (a.2.2 _ k)
 have m:z i^4=-1:=by rw[<-Pa,b];rfl
 have o:z i=z j∨z i=(z j)⁻¹:=by
  have e:=g _ l
  rcases c with c|c<;>rcases f with f|f<;>rw[c,f] at e<;>
   simp only[zpow_one,zpow_neg_one,mo,inv_mul_eq_one,
    <-Mr,inv_eq_one] at e<;>
   first|exact .inl e|exact .inr (Dw e)|
    exact .inr (eq_inv_of_mul_eq_one_right e)
 rcases o with e|e
 ·apply RF h n 1
  intro w a
  have d:=g _ a
  rw[<-e,<-_root_.zpow_add] at d
  have ht:=M5 m _ (by have:=a.1 i;have:=a.1 j;omega) d
  rw[Om]
  exact_mod_cast ht
 apply RF h n (-1)
 intro w a
 have d:=g _ a
 rw[show z j=(z i)⁻¹ by rw[e,II],inv_zpow,<-_root_.zpow_sub] at d
 have ht:=M5 m _ (by have:=a.1 i;have:=a.1 j;omega) d
 rw[nM,<-sN]
 exact_mod_cast ht
end
section
open Subgroup
variable{A:Sg SV}{F:Set Fl}
lemma PB{p d k:ℕ}[Fact p.Prime]{P:Type}[Gr P][Ft P]
  (b:Ip p P)(a:d∣Nc P)(l:d<p^(k+1)):d≤p^k:=by
 obtain⟨n,c⟩:=iC.mp b
 rw[c] at a
 obtain⟨m,_,rfl⟩:=(nP (Fo:p.Prime)).mp a
 exact Nr (Fo:p.Prime).pos
  (NS ((NR (Fo:p.Prime).one_lt).mp l))
lemma flipData.V4(h:flipData A F){z}(a:z∈A)(e:z^8=zm):
  F⊆fl A:=by
 intro s b
 have ht:=A.pow_mem (h.cut s b _ (G4 a)) 4
 rw[cp,<-Pm,show 2*4=8 by rfl,e] at ht
 exact ht
lemma Uu(s:Fl)(e:Even s.card)
  (h:s≠∅)(a:s≠Fu):
  ∃i j,i≠j∧s={i,j}:=by
 apply EB.mp
 have l:s.card≤4:=Bn _
 have b:s.card≠4:=λ v=>a (fL (Cz s)
  (by rw[v];simp))
 have z:s.card≠0:=fZ.not.mpr h
 rw[DU] at e
 omega
lemma flipData.V5(h:flipData A F)(n:G3 A)
  {z}(c:z∈A)(e:z^8=zm){s}(d:s∈F)
  (m:s≠∅)(ht:s≠Fu){v}(f:v∈rE A):
  ∀i∈s,¬Ob (v i):=by
 obtain⟨i,j,a,rfl⟩:=Uu s (HA h.minus n (h.V4 c e d)) m ht
 have g:=h.cut _ d _ (G4 c)
 have l:(z^2)^4=zm:=by rw[<-Pm];exact e
 intro k b
 rcases AW.mp b with rfl|b
 ·exact M6 h.rigid a (z^2) g l f
 rw[B0.mp b]
 exact M6 h.rigid a.symm (z^2) (by rw[Finset.pair_comm];exact g) l f
lemma flipData.V6(h:flipData A F)(n:G3 A)
  {z}(a:z∈A)(e:z^8=zm)
  (l:4≤F.ncard)(ht:(fl A).ncard≤4):
  ∀v∈rE A,I7 v:=by
 have b:=Sl (h.V4 a e) (ht.trans l) (Sf _)
 obtain⟨s,c,m,o⟩:∃s∈F,s≠∅∧s≠Fu:=by
  by_contra! p
  have r:=Tm (F:=F) (λ t u=>or_iff_not_imp_left.mpr (λ n=>p _ u (Ey.mpr n)))
  omega
 have d:sᶜ∈F:=by
  rw[b] at c ⊢
  change ZZ sᶜ∈A
  rw[J0]
  exact A.mul_mem h.minus c
 intro v f
 have g:∀i,¬Ob (v i):=by
  intro i
  by_cases k:i∈s
  ·exact h.V5 n a e c m o f _ k
  exact h.V5 n a e d (by simpa) (by simpa) f _ (Finset.mem_compl.mpr k)
 exact λ i j=>iff_of_false (g i) (g j)
lemma flipData.V7(h:flipData A F)(n:G3 A)
  (ht:8≤(fl A).ncard):∀v∈rE A,I7 v:=by
 have e:=Sl
  (show fl A⊆{s:Fl|Even s.card} from λ _ b=>HA h.minus n b)
  (M1.le.trans ht) (Sf _)
 intro v c i j
 by_cases a:i=j
 ·rw[a]
 exact M4 c (show{i,j}∈fl A by rw[e];simp[a])
end
section
open Subgroup
variable{A:Sg SV}{F:Set Fl}
lemma J1(h:flipData A F)(n:G3 A):
  (fl A).ncard≤8:=
 (Sn (show fl A⊆{s:Fl|Even s.card} from λ _ a=>
  HA h.minus n a) (Sf _)).trans_eq M1
lemma flipData.V8(h:flipData A F)(n:G3 A)
  (f:8≤F.ncard){x}(a:x∈sqGroup (sqGroup A))(e:x^2=1):x=1:=by
 obtain⟨s,rfl⟩:=I9 e
 rcases h.separate n f _ (fm (G2 _) a) with b|b
 ·exact b▸H1
 subst s
 have c:=Tm (F:=F) (λ t ht=>h.separate n f t (by
  simpa using h.sqcut ht (t:=Fu) a))
 omega
lemma M7(A:Sg SV)(x:SV)(a:x∈A):
  x^4∈sqGroup (sqGroup A):=by
 rw[show x^4=(x^2)^2 from Pm _ 2 2]
 exact G4 (G4 a)
lemma flipData.many(h:flipData A F)(n:G3 A)
  (f:8≤F.ncard):Nc A≤16:=by
 have ht:sqGroup (sqGroup A)=⊥:=by
  apply Ei.mpr
  rintro _ ⟨_,⟨x,a,rfl⟩,rfl⟩
  have c:=M7 A x a
  have e:(x^4)^2=1:=by
   rw[<-Pm]
   change x^8=1
   rcases h.eight x a with b|b
   ·exact b
   exact h.V8 n f (x:=x^8) (by rw[show(8:ℕ)=2*4 by decide,Pm];exact M7 A _ (A.pow_mem a _))
    (by rw[b,JY])
  exact mem_bot.mpr ((Pm x 2 2).symm.trans (h.V8 n f c e))
 rw[<-Go A,<-Go (sqGroup A),ht,card_bot,mO]
 exact Nm (J1 h n) (Tm (h.separate n f))
lemma M9(A:Sg SV)(ht:(fl A).ncard≤4)
  (b:∀z∈A,z^8=1):Nc A≤64:=by
 have e:sqGroup (sqGroup (sqGroup A))=⊥:=by
  apply Ei.mpr
  rintro _ ⟨_,⟨_,⟨x,c,rfl⟩,rfl⟩,rfl⟩
  change((x^2)^2)^2∈(⊥:Sg SV)
  exact mem_bot.mpr (by rw[<-Pm,<-Pm];exact b _ c)
 have a:=(Sn (fm (G2 A)) (Sf _)).trans ht
 have d:=(Sn (fm (G2 (sqGroup A))) (Sf _)).trans a
 rw[<-Go A,<-Go (sqGroup A),<-Go (sqGroup (sqGroup A)),e,card_bot,mO]
 exact Nm ht (Nm a d)
variable[Ft A]
lemma flipData.signs(h:flipData A F)(n:G3 A)(p:Ip 2 A)
  (r:128≤Nc A):Nc A≤128∧F.ncard<4:=by
 have w:Nc A≤128:=by
  by_cases ht:8≤(fl A).ncard
  ·rw[<-Go A]
   exact Nm (J1 h n) (h.rigid.V2 (h.V7 n ht)).1
  have b:(fl A).ncard≤4:=PB (k:=2) p ⟨_,Go A|>.symm⟩ (Lg ht)
  by_cases c:∀z∈A,z^8=1
  ·exact(M9 A b c).trans (by decide)
  push Not at c
  obtain⟨z,f,i⟩:=c
  have B:=(h.eight _ f).resolve_left i
  have j:(fl (sqGroup (sqGroup (sqGroup A)))).ncard≤2:=by
   apply Tm
   rintro t ⟨_,⟨_,⟨a,g,rfl⟩,rfl⟩,d⟩
   change((a^2)^2)^2=ZZ t at d
   rw[<-Pm,<-Pm] at d
   rcases h.eight _ g with h|h
   ·exact .inl (JZ (d.symm.trans (h.trans H1.symm)))
   exact .inr (JZ (d.symm.trans (h.trans su.symm)))
  have e:=(Sn (fm (G2 A)) (Sf _)).trans b
  have l:=(Sn (fm (G2 (sqGroup A))) (Sf _)).trans e
  have m:sqGroup (sqGroup (sqGroup (sqGroup A)))=⊥:=by
   apply Ei.mpr
   rintro _ ⟨_,⟨_,⟨_,⟨x,c,rfl⟩,rfl⟩,rfl⟩,rfl⟩
   change(((x^2)^2)^2)^2=1
   rw[<-Pm,<-Pm,<-Pm,show 2*2*2*2=8*2 by rfl,Pm]
   rcases h.eight x c with g|g<;>rw[g]<;>simp[JY]
  rw[<-Go A,<-Go (sqGroup A),<-Go (sqGroup (sqGroup A)),
   <-Go (sqGroup (sqGroup (sqGroup A))),m,card_bot,mO]
  exact Nm b (Nm e (Nm l j))
 have o:F.ncard<4:=by
  by_contra! D
  have u:∀v∈rE A,I7 v:=by
   by_cases ht:8≤(fl A).ncard
   ·exact h.V7 n ht
   have b:(fl A).ncard≤4:=PB (k:=2) p ⟨_,(Go A).symm⟩ (Lg ht)
   by_cases c:∀z∈A,z^8=1
   ·have:=M9 A b c;omega
   push Not at c
   obtain⟨z,f,i⟩:=c
   exact h.V6 n f ((h.eight _ f).resolve_left i) (by omega) b
  have ht:=h.rigid.V2 u
  have y:16≤Nc (sqGroup A):=by
   apply lL _ (by decide:0<8)
   rw[<-Go A] at r
   exact r.trans (nR _ (J1 h n))
  apply(show 2<F.ncard by omega).not_ge
  apply Tm
  intro s o
  apply Ut
  intro t ht
  have d:=h.cut s o _ ((h.rigid.V2 u).2 y _ (Uq ht))
  rw[I8] at d
  exact HA h.minus n d
 exact⟨w,o⟩
end
section
open Subgroup
variable{A:Sg SV}[Ft A]{F:Set Fl}
lemma mL(F:Set Fl):F.ncard≤16:=
 (Sn (Dd F)).trans (by rw[sU,NC];decide)
lemma flipData.sign(h:flipData A F)(p:Ip 2 A)
  (l:512≤Nc A*F.ncard):∃i,ZZ {i}∈A:=by
 by_contra! n
 by_cases f:8≤F.ncard
 ·exact l.not_gt ((Nm (h.many n f) (mL F)).trans_lt (by decide))
 by_cases ht:128≤Nc A
 ·obtain⟨a,b⟩:=h.signs n p ht
  exact l.not_gt ((Nm a (show F.ncard≤3 by omega)).trans_lt (by decide))
 have a:=PB (k:=6) p dvd_rfl (Lg ht)
 exact l.not_gt ((Nm a (show F.ncard≤7 by omega)).trans_lt (by decide))
omit [Ft A] in
lemma flipData.V9(h:flipData A F)(f:F=SU)
  {z}(a:z∈A)(e:z^4≠1):
  ∃i x,x∈A∧x^2=ZZ {i}∧cZ {i} x=x:=by
 obtain⟨i,c⟩:=Function.ne_iff.mp e
 have ht:∃y∈A,cZ {i} (y^4)=ZZ {i}:=by
  rcases h.eight _ a with b|b
  ·have d:(z^4)^2=1:=by rw[<-Pm];exact b
   have u:=(sv d i).resolve_left c
   exact⟨z,a,funext λ j=>by by_cases h:j=i<;>simp[h,cZ,sV,u]⟩
  exact⟨z^2,A.pow_mem a _,by rw[<-Pm,show z^(2*4)=zm from b];rfl⟩
 obtain⟨y,g,k⟩:=ht
 refine⟨i,_,h.cut {i} (by rw[f];trivial) _ (G4 g),?_,?_⟩
 ·rw[cp,<-Pm];exact k
 funext j;by_cases h:j=i<;>simp[cZ,h]
omit [Ft A] in
lemma fQ(d:256≤Nc A)
  (k:∀z∈A,z^4=1):
  ∃i x,x∈A∧x^2=ZZ {i}∧cZ {i} x=x:=by
 have l:sqGroup (sqGroup A)=⊥:=by
  apply Ei.mpr
  rintro _ ⟨_,⟨z,a,rfl⟩,rfl⟩
  exact mem_bot.mpr ((Pm z 2 2).symm.trans (k _ a))
 have b:=mL (fl A)
 have f:fl (sqGroup A)=SU:=by
  apply Sl (Dd _) _ (Sf _)
  rw[<-Go A,<-Go (sqGroup A),l,card_bot,mO] at d
  rw[sU,NC]
  exact lL (d.trans (nR _ b)) (by decide:0<16)
 obtain⟨z,a,ht⟩:ZZ {0}∈sqGroup A:=
  (show{0}∈fl (sqGroup A) by rw[f];trivial)
 change z^2=ZZ {0} at ht
 let y:=cZ {0} z
 have g:y^2=ZZ {0}:=by unfold y;rw[cp,ht,I8,Finset.inter_self]
 obtain⟨s,c⟩:=I9 (show(y*z⁻¹)^2=1 by rw[Pw,g,iP,ht,MC])
 have m:=A.mul_mem (G2 A (show ZZ s∈sqGroup A from
  (show s∈fl (sqGroup A) by rw[f];trivial))) a
 rw[c,iR] at m
 exact⟨0,y,m,g,funext λ j=>by by_cases e:j=0<;>simp[e,y,cZ]⟩
end
section
open Module Subgroup
variable{J:Type}[Gr J][Ft J]{G:Sg Fh}{B:fO}
 {b:Mb IX C E8}
omit [Ft J] in
lemma Ja{T:J→*M8}{z:J->SV}
  (d:∀a i,T a (b i)=(zd (z a) i:C)•b i){a:J}{y:SV}
  (c:∀i,T a (b (i,false))=(y i:C)•b (i,false)):z a=y:=
 funext λ i=>Ue (si C (b.ne_zero (i,false))
  (show(z a i:C)•b (i,false)=_ from(d a (i,false)).symm.trans (c _)))
lemma pair_diag(h:SpData G B)(ι:J→*G)(g:Fi ι)
  (j:∀x y:J,x*y=y*x):
  ∃(b:Mb IX C E8) (z:J→*SV),pairedB B b∧Fi z∧
   (∀a i,(GM G) (ι a) (b i)=(zd (z a) i:C)•b i)∧rig4 z.range:=by
 obtain⟨b,f,v⟩:=pB ι h.res h.alt j
 let T:=(GM G).comp ι
 choose w k using v
 have c (a:J) (i):T a (b i)=(w i).val a•b i:=(Wm T).mp (k i) a
 let z:J→*SV:={
  toFun a i:=Um ((w (i,false)).val a) (Wn T _ _)
  map_one':=funext λ i=>Ue (Wo T (w (i,false)))
  map_mul' a b:=funext λ i=>Ue (wM T (w (i,false)) a b)}
 have d (a:J) (i):T a (b i)=(zd (z a) i:C)•b i:=by
  obtain⟨i,s⟩:=i
  cases s
  ·exact c a _
  have u:B (T a (b (i,false))) (T a (b (i,true)))=
    B (b (i,false)) (b (i,true)):=h.iso _ _ _
  rw[c,c,Ms B,La,Ms,f] at u
  simp[Fk,PC] at u
  rw[c]
  congr 1
  exact(z a i).eq_inv_of_mul_eq_one_left u
 refine⟨b,z,f,λ x y e=>g (GI G (b.ext λ i=>?_)),d,
  Ug h f (by rintro _ ⟨a,rfl⟩;exact⟨_,d a⟩)⟩
 change T x (b i)=T y (b i)
 rw[d,d,e]
lemma fH{A:Sg SV}(f:∀x∈A,Hd G b x)
  (i:Fin 4)(s:ZZ {i}∈A):
  ∃g:G,∀j:IX,GM G g (b j)=(if j.1=i then (-1:C) else 1)•b j:=by
 obtain⟨g,a⟩:=f _ s
 refine⟨g,λ j=>?_⟩
 rw[a]
 by_cases h:j.1=i<;>simp[zd,sV,h]
end
section
open Module Subgroup
variable{P:Type}[Gr P]{A:Sg P}[A.Normal]
 {T:P→*M8}{b:Mb IX C E8}{z:A→*SV}
lemma Uw(d:∀(a:A) i,T a.val (b i)=(zd (z a) i:C)•b i)
  (x:P)(i:Fin 4):
  ∃k:IX,∀a:A,z (Mn x⁻¹ a) i=zd (z a) k:=by
 let v:=T x (b (i,false))
 have f:v≠0:=by
  intro e
  have c:T x⁻¹ (T x (b (i,false)))=0:=(Ca (T x⁻¹) e).trans (Mz _)
  rw[<-Ma,<-Mm,Ic,MO,Aa] at c
  exact b.ne_zero _ c
 obtain⟨k,g⟩:∃k,b.repr v k≠0:=by
  by_contra! c
  exact f (b.repr.injective (by ext;simp[c]))
 refine⟨k,λ a=>Ue (mC g ?_)⟩
 have h:T a.val v=(z (Mn x⁻¹ a) i:C)•v:=by
  unfold v
  rw[<-Ms]
  change _=T x ((zd (z (Mn x⁻¹ a)) (i,false):C)•_)
  rw[<-d]
  change _=T x (T (x⁻¹*a.val*(x⁻¹)⁻¹) (b (i,false)))
  rw[<-Ma,<-Ma,<-Mm,<-Mm,II,<-MA x,Ml]
 have e:T a.val v=∑j,b.repr v j•(zd (z a) j:C)•b j:=by
  conv_lhs=>rw[<-b.sum_repr v]
  simp_rw[mS,Ms,d]
 simpa[CM,A4,Fa,mc] using
  Ca (λ y=>b.repr y k) (h.symm.trans e)
def Gx(z:A→*SV)(i:Fin 4):Set (A->Cˣ):=
 {λ a=>z a i,λ a=>(z a i)⁻¹}
def HB(A:Sg P)[A.Normal](x:P)(w:Set (A->Cˣ)):=
 (λ u=>u∘(Mn x⁻¹:A->A)) '' w
lemma Ux(d:∀(a:A) i,T a.val (b i)=(zd (z a) i:C)•b i)
  (x:P)(w:Sr (Gx z)):HB A x w.val∈Sr (Gx z):=by
 obtain⟨w,i,rfl⟩:=w
 obtain⟨⟨j,r⟩,e⟩:=Uw d x i
 refine⟨j,?_⟩
 change Gx z j=HB A x (Gx z i)
 rw[HB,Gx,Gx,Set.image_pair]
 cases r
 ·simp only[Df,e,zd,Bt,iF]
 ·rw[Set.pair_comm]
  simp only[Df,e,zd,it,II]
lemma Uy(d:∀(a:A) i,T a.val (b i)=(zd (z a) i:C)•b i):
  ∃π:P→*Ep (Sr (Gx z)),
   ∀x∈π.ker,∀i:Fin 4,(∀a:A,z (Mn x⁻¹ a) i=z a i)∨
    (∀a:A,z (Mn x⁻¹ a) i=(z a i)⁻¹):=by
 let W:=Sr (Gx z)
 let f (x:P) (w:W):W:=⟨_,Ux d x w⟩
 have o (w:W):f 1 w=w:=by
  apply Se
  simp[f,HB]
 have m (x y:P) (w:W):f (x*y) w=f x (f y w):=by
  apply Se
  simp[f,HB,Set.image_image,Df]
 let π:P→*Ep W:={
  toFun x:=⟨f x,f x⁻¹,λ w=>by rw[<-m,Ic,o],
   λ w=>by rw[<-m,MC,o]⟩
  map_one':=Ee o
  map_mul' x y:=Ee (m x y)}
 refine⟨π,λ x c i=>?_⟩
 let w:W:=⟨Gx z i,sS i⟩
 have e:HB A x (Gx z i)=Gx z i:=
  Ca (λ p:Ep W=>(p w).val) (show π x=1 from c)
 have ht:(λ a:A=>z (Mn x⁻¹ a) i)∈Gx z i:=by
  rw[<-e]
  exact⟨λ a=>z a i,Oi rfl,rfl⟩
 rcases ht with e|e
 ·exact .inl (Cf e)
 exact .inr (Cf e)
end
section
open Module Subgroup
open scoped Classical
variable{P:Type}[Gr P]{A:Sg P}[A.Normal]{K:Sg P}
 {z:A→*SV}
def Gv(z:A→*SV)(K:Sg P):=
 ∀x∈K,∀i:Fin 4,(∀a:A,z (Mn x⁻¹ a) i=z a i)∨
  (∀a:A,z (Mn x⁻¹ a) i=(z a i)⁻¹)
lemma Nb(c:Sc (A:Set P)≤A){x:P}
  (b:∀a:A,Mn x a=a):x∈A:=by
 apply c
 rw[An]
 intro a d
 have e:x*a*x⁻¹=a:=Ca Sv (b ⟨a,d⟩)
 exact(MM.mp e).symm
lemma Gv.squared(h:Gv z K)(c:Fi z)
  (d:Sc (A:Set P)≤A)(x:P)(f:x∈K):x^2∈A:=by
 apply Nb d
 intro a
 apply c
 funext i
 rw[sq,Mm,MulAut.mul_apply]
 have b:=h x⁻¹ (K.inv_mem f) i
 rw[II] at b
 rcases b with e|e<;>rw[e,e];simp
lemma Gv.odd(h:Gv z K)(i:Fi z)
  (c:Sc (A:Set P)≤A)[Ft P](o:Odd (Nc P)):
  K≤A:=by
 obtain⟨n,d⟩:=o
 intro x a
 have b:=A.pow_mem (h.squared i c x a) (n+1)
 rwa[<-Pm,show 2*(n+1)=Nc P+1 by omega,pS,Po,Om] at b
def G5(z:A→*SV)(x:P):Fl:=
 Finset.univ.filter λ i=>¬∀a:A,z (Mn x⁻¹ a) i=z a i
lemma J2{x:P}{i}:
  i∈G5 z x↔¬∀a:A,z (Mn x⁻¹ a) i=z a i:=by
 rw[G5,CQ,and_iff_right (fU _)]
lemma Gv.mask(h:Gv z K){x:P}(c:x∈K)(i:Fin 4)(a:A):
  z (Mn x⁻¹ a) i=if i∈G5 z x then (z a i)⁻¹ else z a i:=by
 split
 ·rename_i b
  exact(h _ c i).resolve_left (J2.mp b) a
 rename_i b
 exact not_not.mp (mt J2.mpr b) a
lemma Gv.Wg(h:Gv z K)(c:Fi z)
  (d:Sc (A:Set P)≤A)
  (x y:K)(e:G5 z x.val=G5 z y.val):x.val⁻¹*y.val∈A:=by
 apply Nb d
 intro a
 have ht:Mn x.val⁻¹=(Mn y.val⁻¹:Dn A):=by
  apply DK
  intro b
  apply c
  funext i
  rw[h.mask x.property,h.mask y.property,e]
 rw[Mm,ht,<-Mm,Ic,MO]
 rfl
def H2(z:A→*SV)(K:Sg P):=Sr (λ x:K=>G5 z x.val)
lemma Gv.le[Ft P](h:Gv z K)(i:Fi z)
  (c:Sc (A:Set P)≤A):Nc K≤Nc z.range*(H2 z K).ncard:=by
 let U:=A.subgroupOf K
 let f (a:K⧸U):H2 z K:=⟨_,sS (Qo a)⟩
 have d:Fi f:=by
  intro a b e
  have g:(↑(Qo a):K⧸U)=↑(Qo b):=
   Qe.mpr (h.Wg i c _ _ (Ca Sv e))
  simpa using g
 have j:Nc U≤Nc A:=
  Ni (λ a:U=>(⟨a.val.val,a.property⟩:A))
   (λ _ _ e=>Se (Se (Ca (λ x:A=>x.val) e)))
 rw[<-U.card_mul_index,<-NE,nC (DW i).toEquiv.symm]
 exact Nm j (Ni _ d)
lemma Gv.cut(h:Gv z K):
  ∀s∈H2 z K,∀u∈sqGroup z.range,cZ s u∈z.range:=by
 rintro _ ⟨x,rfl⟩ _ ⟨_,⟨a,rfl⟩,rfl⟩
 refine⟨a*(Mn x.val⁻¹ a)⁻¹,funext λ i=>?_⟩
 change z _ i=cZ (G5 z x.val) (z a^2) i
 rw[Mm,MI,DL,Pi.inv_apply,h.mask x.property]
 unfold cZ
 split<;>simp[sq]
lemma Gv.live(h:Gv z K):
  ∀i,{i}∈H2 z K->∃u∈z.range,(u i)^2≠1:=by
 rintro i ⟨x,b⟩
 change G5 z x.val={i} at b
 have m:i∈G5 z x.val:=by rw[b];simp
 obtain⟨a,c⟩:=not_forall.mp (J2.mp m)
 refine⟨_,⟨a,rfl⟩,λ e=>c ?_⟩
 rw[h.mask x.property,IP m]
 exact(Dw ((sq _).symm.trans e)).symm
end
section
open Module Subgroup
variable{G:Sg Fh}{B:fO}{p:ℕ}[hp:Fact p.Prime]
 [Ft G]
lemma Nh(h:SpData G B)(P:Sylow p G):
  ∃(A:Sg P) (_:A.Normal) (b:Mb IX C E8) (z:A→*SV) (K:Sg P),
   pairedB B b∧Fi z∧
   (∀(a:A) i,pM P a.val (b i)=(zd (z a) i:C)•b i)∧rig4 z.range∧
   Ce A∧Sc (A:Set P)≤A∧Gv z K∧K.index∣24:=by
 obtain⟨A,n,u,e⟩:=KF P.isPGroup'
 let ι:=P.toSubgroup.subtype.comp A.subtype
 obtain⟨b,z,f,g,d,r⟩:=pair_diag h ι
  (P.toSubgroup.subtype_injective.comp A.subtype_injective)
  (λ a b=>Se (sC a.property b.property))
 obtain⟨π,c⟩:=Uy (T:=pM P) (A:=A) (b:=b) (z:=z) d
 refine⟨A,n,b,z,π.ker,f,g,d,r,u,e,c,?_⟩
 have:Ft (Sr (Gx z)):=SR _
 rw[Sk]
 apply π.range.card_subgroup_dvd_card.trans
 rw[pC]
 exact NF ((C0 (DM (Gx z)) CB).trans_eq (nF 4))
lemma syl_frame_odd(h:SpData G B){b k:ℕ}
  (o:Odd p)(g:72<p^(b+1))(j:¬p^(k+1)∣24):
  (Nc G).factorization p≤b+k:=by
 let P:Sylow p G:=CA _
 obtain⟨A,v,u,z,K,f,i,w,m,x,s,t,a⟩:=Nh h P
 have e:Nc z.range=Nc A:=nC (DW i).toEquiv.symm
 have H:Ft z.range:=Nz (e.trans_ne NP.ne')
 obtain⟨n,c⟩:=iC.mp P.isPGroup'
 obtain⟨r,d⟩:=iC.mp (P.isPGroup'.to_subgroup A)
 have l:Nc z.range≤72:=m.odd (by rw[e,d];exact o.pow)
 rw[e] at l
 have ht:=t.odd i s (by rw[c];exact o.pow)
 have f:=PB P.isPGroup' A.card_subgroup_dvd_card (l.trans_lt g)
 apply(Dz hp.out.one_lt).mp
 rw[<-P.card_eq_multiplicity,<-K.card_mul_index,B8]
 exact Nm ((card_le_of_le ht).trans f)
  (order_pow_bound (pow_index P.isPGroup' K) a j)
omit [Ft G] in
lemma Uz(h:SpData G B)(P:Sylow 2 G):
  (⟨LN C,h.minus⟩:G)∈P:=by
 let g:G:=⟨LN C,h.minus⟩
 have z:Eo g≤SC G:=by
  rw[zpowers_le,AH]
  intro x
  exact Se (Et λ y=>x.val.map_neg y)
 have f:(Eo g).Normal:=⟨λ a b x=>by
  rw[AH.mp (z b) x,MR]
  exact b⟩
 have c:OO g∣2:=Oo (by
  rw[sq]
  exact Se (Et (λ y=>Nn y)))
 obtain⟨n,_,e⟩:=(nP Nat.prime_two).mp (show OO g∣2^1 from c)
 have d:Ip 2 (Eo g):=E1 ((E2 g).trans e)
 exact d.le_sylow_of_normal P (mem_zpowers g)
end
section
open Module Subgroup
variable{G:Sg Fh}{B:fO}[Ft G]
lemma syl_frame_two(h:SpData G B):
  ∃(b:Mb IX C E8) (A:Sg SV) (_:Ft A) (F:Set Fl),
   pairedB B b∧(∀u∈A,Hd G b u)∧Ip 2 A∧flipData A F∧
   2^(Nc G).factorization 2≤Nc A*F.ncard*8:=by
 let P:Sylow 2 G:=CA _
 obtain⟨A,s,b,z,K,l,m,d,r,t,j,f,c⟩:=Nh h P
 let ι:=P.toSubgroup.subtype.comp A.subtype
 have p:=P.isPGroup'.to_subgroup A
 have n:Ft z.range:=fS _ z.rangeRestrict_surjective
 refine⟨b,z.range,n,H2 z K,l,?_,p.of_surjective z.rangeRestrict
  z.rangeRestrict_surjective,⟨r,?_,?_,f.cut,f.live⟩,?_⟩
 ·rintro _ ⟨a,rfl⟩
  exact⟨ι a,d a⟩
 ·let g:P:=⟨_,Uz h P⟩
  have o:g∈A:=j (An.mpr (λ a _=>
   Se (Se (Et λ y=>a.val.val.map_neg y))))
  exact⟨⟨g,o⟩,Ja (T:=(pM P).comp A.subtype) (b:=b) (z:=z)
   d (λ i=>(nS C _).symm)⟩
 ·rintro _ ⟨a,rfl⟩
  have k:=h.eight ι (λ a b=>Se (sC a.property b.property)) p a
  rw[<-Mp] at k
  rw[<-Mp]
  have ht (i):(pM P).comp A.subtype (a^8) (b (i,false))=(ι (a^8)).val (b (i,false)):=rfl
  rcases MK (h.iso _) k with e|e
  ·left
   apply Ja (T:=(pM P).comp A.subtype) (b:=b) (z:=z) d
   intro i
   rw[ht,e]
   exact(one_smul C _).symm
  right
  apply Ja (T:=(pM P).comp A.subtype) (b:=b) (z:=z) d
  intro i
  rw[ht,e]
  exact(nS C _).symm
 rw[<-P.card_eq_multiplicity,<-K.card_mul_index]
 exact Nm (f.le m j)
  (order_pow_bound (b:=3) (pow_index P.isPGroup' K) c (by decide))
lemma flipData.quarter{A:Sg SV}[Ft A]{F}
  (h:flipData A F)(l:4096≤Nc A*F.ncard):
  ∃i x,x∈A∧x^2=ZZ {i}∧cZ {i} x=x:=by
 have m:=mL F
 have b:=h.rigid.bound
 by_cases e:∀z∈A,z^4=1
 ·exact fQ (show 256≤Nc A by nlinarith) e
 push Not at e
 obtain⟨z,a,e⟩:=e
 have f:F=SU:=Sl (Dd _) (by
  rw[sU,NC]
  change 16≤F.ncard
  nlinarith) (Sf _)
 exact h.V9 f a e
end
section
open Module Subgroup
variable{G:Sg Fh}{B:fO}[Ft G]
lemma frame_cases(h:SpData G B):
  ∃(b:Mb IX C E8) (i:Fin 4),pairedB B b∧Hd G b (ZZ {i})∧
   (25∣Nc G∨∃x,Hd G b x∧x^2=ZZ {i}∧cZ {i} x=x):=by
 have:Fact (Np 5):=⟨by decide⟩
 have:Fact (Np 3):=⟨by decide⟩
 have g:=syl_frame_odd (p:=3) (b:=3) (k:=1) h (by decide) (by decide) (by decide)
 have r:=syl_frame_odd (p:=5) (b:=2) (k:=0) h (by decide) (by decide) (by decide)
 have s:12≤(Nc G).factorization 2:=by
  by_contra! ht
  have l:=sm_est NP.ne' h.sm (NS ht) g r
  exact h.size.not_ge (l.trans (by decide))
 obtain⟨b,A,v,F,j,d,t,m,ht⟩:=syl_frame_two h
 have e:=(Nr (by decide:0<2) s).trans ht
 by_cases n:25∣Nc G
 ·obtain⟨i,u⟩:=m.sign t (by norm_num at e;omega)
  exact⟨b,i,j,d _ u,.inl n⟩
 have f:(Nc G).factorization 5≤1:=by
  by_contra! l
  exact n ((Nf (by decide:Np 5)
   NP.ne').mpr (show 2≤_ from l))
 have a:15≤(Nc G).factorization 2:=by
  by_contra! l
  exact h.size.not_ge (sm_est NP.ne' h.sm (NS l) g f)
 have l:=(Nr (by decide:0<2) a).trans ht
 obtain⟨i,x,o,c,y⟩:=m.quarter (by norm_num at l;omega)
 exact⟨b,i,j,d _ (c▸A.pow_mem o 2),.inr ⟨x,d _ o,c,y⟩⟩
end

-- Represent reflecting planes by rank-two projections X. Products of
-- reflections constrain the overlap tr(XY)/2 to 0, 1/4, 1/2 or 1.
section
open Module Subgroup
variable{G:Sg Fh}{B:fO}{u v:E8}{X Y:M8}
def bp(B:fO)(u v:E8):M8:=
 (B u).smulRight v-(B v).smulRight u
def pl(B:fO)(X:M8):=∃u v,B u v=1∧X=bp B u v
def PP(X:M8):=1-(2:C)•X
def mi(G:Sg Fh)(B:fO):={X:M8|pl B X∧PP X∈Sr (GM G)}
def Ov(X Y:M8):=tR (X*Y)/2
lemma bA(B:fO)(u v x:E8):
  bp B u v x=B u x•v-B v x•u:=rfl
lemma Nj(_ha:Fw B)(u v):F0 B (bp B u v):=by
 intro x y
 simp only[bA,MS,Ms,Xt,La,SM]
 ring
lemma F0.self(a:F0 B Y)(b:Fw B)(x y:E8):
  B (Y x) y=B x (Y y):=by rw[a,b (Y y) x,Nn]
lemma F0.refl(y:F0 B Y)(x:E8):B (Y x) x=0:=
 by linear_combination y x x/2
lemma tb(a:Fw B)(u v):tR (bp B u v)=2*B u v:=by
 rw[bp,MS,LR,LR,a v u,SA,two_mul]
lemma pl.tr(x:pl B X)(a:Fw B):tR X=2:=by
 obtain⟨u,v,h,rfl⟩:=x
 rw[tb a,h,mO]
lemma pl.alt(x:pl B X)(a:Fw B):F0 B X:=by
 obtain⟨u,v,_,rfl⟩:=x
 exact Nj a u v
lemma bV(a:Fw B)(h:B u v=1):
  bp B u v u=u∧bp B u v v=v:=by
 simp[bA,ar a,h,a v u]
lemma pl.idem(a:pl B X)(b:Fw B):X*X=X:=by
 obtain⟨u,v,h,rfl⟩:=a
 obtain⟨c,d⟩:=bV b h
 exact lE λ x=>by rw[Ma,bA B u v x,MS,Ms,Ms,c,d]
lemma pl.inv(x:pl B X)(a:Fw B):PP X*PP X=1:=by
 simp only[PP,sM,ms,Om,mO,Sa,Mc,x.idem a]
 module
lemma os(X Y:M8):Ov X Y=Ov Y X:=by
 rw[Ov,Ov,Lc]
lemma pl.full(x:pl B X)(a:Fw B):Ov X X=1:=by
 rw[Ov,x.idem a,x.tr a,Ds (by norm_num:(2:C)≠0)]
lemma O2(a:Fw B)(y:F0 B Y)(u v):
  Ov (bp B u v) Y=B (Y u) v:=by
 rw[os,Ov,bp,ms]
 have e (s t:E8):Y*(B s).smulRight t=(B s).smulRight (Y t):=
  lE λ x=>Y.map_smul _ _
 rw[e,e,MS,LR,LR,
  <-y.self a,<-y.self a,y v u]
 ring
lemma pl.pack(b:pl B X)(a:Fw B)(y:F0 B Y):
  X*Y*X=Ov X Y•X:=by
 obtain⟨u,v,h,rfl⟩:=b
 apply lE
 intro x
 rw[O2 a y,Ma,Ma,bA B u v x]
 simp only[La,bA,MS,Ms,<-y.self a,y.refl,
  y v u]
 module
lemma pl.ne(x:pl B X)(a:Fw B):X≠0:=by
 intro e
 have:=x.tr a
 rw[e,Mz] at this
 norm_num at this
end
section
open Module Subgroup
variable{G:Sg Fh}{B:fO}{X Y:M8}
lemma UC:Fi PP:=by
 intro x y e
 exact Ie M8 (by norm_num:(2:C)≠0) (DA.mp e)
lemma mF[Ft G]:(mi G B).Finite:=
 (SR (GM G)).preimage (f:=PP) UC.injOn|>.subset λ _ h=>h.2
def mv(g:G)(X:M8):=GM G g*X*GM G g⁻¹
lemma H3(X:M8):mv (1:G) X=X:=by simp[mv]
lemma H4(g k:G)(X:M8):mv (g*k) X=mv g (mv k X):=by
 simp only[mv,Mm,Mr,MA]
lemma me(g:G)(X:M8):mv g X*GM G g=GM G g*X:=by
 rw[mv,MA,<-Mm,Ic,MO,mO]
lemma UD(h:SpData G B)(g:G)(u v):
  mv g (bp B u v)=bp B (g.val u) (g.val v):=by
 have c (a b):B (g.val a) b=B a (GM G g⁻¹ b):=by
  have ht:=h.iso g a (g.val.symm b)
  rw[g.val.apply_symm_apply] at ht
  exact ht
 apply lE
 intro y
 rw[mv,Ma,Ma,bA,bA,MS,Ms,Ms,c,c]
 rfl
lemma Jb(h:SpData G B)(g:G)(x:X∈mi G B):
  mv g X∈mi G B:=by
 obtain⟨⟨u,v,b,rfl⟩,k,a⟩:=x
 refine⟨⟨g.val u,g.val v,(h.iso _ _ _).trans b,UD h _ _ _⟩,g*k*g⁻¹,?_⟩
 rw[Mm,Mm,a,PP,PP,ms,mO,sM,<-Mm,MC,MO,
  Mc,Sa,mv]
lemma Nk(g:G)(X Y:M8):Ov (mv g X) (mv g Y)=Ov X Y:=by
 rw[Ov,Ov,show mv g Y=GM G g*Y*GM G g⁻¹ from rfl,<-MA,<-MA,me,Lc,
  <-MA,<-MA,<-Mm,Ic,MO,Om]
lemma bc{b:Mb IX C E8}(a:pairedB B b)(i:Fin 4)(j:IX):
  bp B (pe b i) (pf b i) (b j)=if j.1=i then b j else 0:=by
 obtain⟨j,r⟩:=j
 cases r<;>by_cases h:j=i<;>simp[bA,pe,pf,a _ _,Fk,PC,h]
lemma bM{b:Mb IX C E8}(a:pairedB B b)(i:Fin 4)
  (s:Hd G b (ZZ {i})):bp B (pe b i) (pf b i)∈mi G B:=by
 obtain⟨g,c⟩:=s
 refine⟨⟨_,_,a.p _,rfl⟩,g,b.ext λ j=>?_⟩
 rw[c,PP,Xt,La,Aa,bc a]
 by_cases e:j.1=i<;>simp[e,zd,sV];module
lemma UF(h:SpData G B)(x:X∈mi G B)
  (y:Y∈mi G B):PP X*Y*PP X∈mi G B:=by
 obtain⟨g,b⟩:=x.2
 have a:GM G g⁻¹=PP X:=by
  rw[<-mO (GM G g⁻¹),<-x.1.inv h.alt]
  rw[<-MA,<-b,<-Mm,Ic,MO,Om]
 have c:=Jb h g y
 rwa[mv,b,a] at c
end
section
open Module Subgroup
variable{G:Sg Fh}{B:fO}{X Y:M8}
def Gq(X Y:M8):=PP X*PP Y+PP Y*PP X
lemma dF(X Y:M8):Gq X Y=(2:C)•1-(4:C)•(X+Y-X*Y-Y*X):=by
 simp only[Gq,PP,sM,ms,mO,Om,Sa,Mc]
 module
lemma dV(a:Fw B)(x:pl B X)(y:pl B Y):
  Gq X Y*X=(4*Ov X Y-2)•X:=by
 rw[dF,sM,Sa,Om,Sa,sM,sM,AM,
  x.idem a,x.pack a (y.alt a),MA Y,x.idem a]
 module
lemma UG(a:Fw B)(x:pl B X)(y:pl B Y):
  Gq X Y*Gq X Y-(2:C)•Gq X Y=
   (4*Ov X Y-2)•(Gq X Y-(2:C)•1):=by
 have b:Gq X Y*Y=(4*Ov X Y-2)•Y:=by
  rw[show Gq X Y=Gq Y X from AC _ _,dV a y x,os]
 rw[show(2:C)•Gq X Y=Gq X Y*((2:C)•1) by rw[Mc,mO],<-ms]
 have e:Gq X Y-(2:C)•1=(-4:C)•(X+Y-X*Y-Y*X):=by rw[dF];module
 rw[e,Mc,ms,ms,ma,<-MA,<-MA,
  dV a x y,b,Sa,Sa]
 module
lemma UH[Ft G](x:X∈mi G B)(y:Y∈mi G B):
  Io (PP X*PP Y):=by
 obtain⟨g,a⟩:=x.2
 obtain⟨s,b⟩:=y.2
 rw[<-a,<-b,<-Mm]
 exact iO.mpr ⟨Nc G,NP,by rw[<-Mp,Po,MO]⟩
lemma Nq(a:Fw B)(x:pl B X)(y:pl B Y):
  PP X*PP Y*(PP Y*PP X)=1:=by
 rw[MA,<-MA (PP Y),y.inv a,Om,x.inv a]
lemma OD[Ft G](a:Fw B)(x:X∈mi G B)(y:Y∈mi G B)
  {c:C}(b:c=1∨c=-1)(ht:c*(4*Ov X Y-2)=2):
  Y*X=((1+c)/2)•X:=by
 let R:=PP X*PP Y
 let S:=PP Y*PP X
 have f:Io R:=UH x y
 have g:Io (c•R):=by
  obtain⟨n,j,e⟩:=f.exists_pow_eq_one
  exact iO.mpr ⟨2*n,by omega,by
   rw[smul_pow,Pm,show c^2=1 by rcases b with rfl|rfl<;>norm_num,Op,
    Nat.mul_comm,Pm,e,Op,one_smul]⟩
 have i:(c•R)*(c•S)=1:=by
  rw[Sa,Mc,SS,<-sq,
   show c^2=1 by rcases b with rfl|rfl<;>norm_num,one_smul]
  exact Nq a x.1 y.1
 have e:(c•R)*X=X:=by
  apply lE
  intro v
  rw[Ma]
  apply KN g i
  rw[<-sa,<-Ma,Sa,show R+S=Gq X Y from rfl,
   dV a x.1 y.1,SS,ht,La]
 have d:=Ca (λ Q=>PP X*Q) e
 dsimp only[R] at d
 rw[Sa,Mc,<-MA,<-MA,x.1.inv a,Om,PP,PP,sM,sM,
  Sa,Sa,x.1.idem a,Om] at d
 calc
  Y*X=((-c/2:C)•(c•((1-(2:C)•Y)*X)-((1-(2:C)•X)*X)))+((1+c)/2)•X:=by
   rw[sM,sM,Sa,Sa,x.1.idem a,Om]
   rcases b with rfl|rfl<;>module
  _=_:=by
   rw[sM,sM,Sa,Sa,x.1.idem a,Om,d,ss,
    SZ,Za]
end
section
open Module
open scoped Classical
variable{A:Sg SV}
lemma rig4.short(h:rig4 A){z:SV}(j:z∈A)(y:Cˣ)
  (c:y≠1)(d:∃i,z i=y)
  (k:∀i,z i=1∨z i=y∨z i=y⁻¹)
  (w:(Finset.univ.filter λ i=>z i≠1).card≤2):
  ∃n:ℕ,0<n∧n≤4∧y^n=1:=by
 let u (i):ℤ:=if z i=1 then 0 else if z i=y then 1 else -1
 let f:=∑i,(u i:C)•(Lp i:Md C (Fin 4->C))
 have l:f≠0:=by
  obtain⟨i,d⟩:=d
  intro e
  have b:=Lf e (Ps i 1)
  simp only[f,Ad,La,LinearMap.proj_apply,SM] at b
  simp[u,C9,d,c] at b
 obtain⟨v,g,m⟩:∃v∈rE A,f (Zr v)≠0:=by
  by_contra! b
  exact l (h f b)
 let a:=∑i,u i*v i
 have o:a≠0:=by
  intro e
  apply m
  simpa[f,a,Zr] using Ca (Int.cast:ℤ->C) e
 have p:y^a=1:=by
  have b (i):y^u i=z i:=by
   rcases k i with e|e|e
   ·simp[u,e]
   ·simp[u,e,c]
   ·by_cases h:z i=y
    ·simp[u,h,c]
    unfold u
    rw[IN (e.trans_ne (inv_ne_one.mpr c)),IN h,zpow_neg_one,e]
  rw[<-g.2.2 z j]
  unfold a FY
  have ht (i):y^(u i*v i)=z i^v i:=by rw[_root_.zpow_mul,b]
  simp[By,Fin.prod_univ_succ,_root_.zpow_add,ht]
 have r:|a|≤4:=by
  have s:|a|≤∑i:Fin 4,if z i≠1 then (2:ℤ) else 0:=by
   apply(Finset.abs_sum_le_sum_abs _ _).trans
   refine Ap λ i _=>?_
   have t:=g.1 i
   unfold u
   have d:=abs_le.mpr t
   split_ifs<;>simp_all only[zero_mul,Om,nM,abs_zero,abs_neg];omega
  rw[<-fF,fC,NM] at s
  omega
 exact⟨a.natAbs,Int.natAbs_pos.mpr o,by have:=abs_le.mp r;omega,by
  rcases le_total 0 a with h|h
  ·rw[<-zpow_natCast,Ia,abs_of_nonneg h,p]
  rw[<-zpow_natCast,Ia,abs_of_nonpos h,zpow_neg,p,B9]⟩
lemma zS{y:Cˣ}(b:y≠1){n:ℕ}
  (l:0<n)(d:n≤4)(e:y^n=1):
  zw y=-2∨zw y=-1∨zw y=0:=by
 have z:(y:C)≠1:=λ h=>b (Ue h)
 have a:(y:C)^n=1:=by simpa using Ca UV e
 have x:=y.ne_zero
 unfold zw
 interval_cases n
 ·simp[z] at a
 ·left
  rw[(AV.mp a).resolve_left z]
  norm_num
 ·right;left
  have ht:=Gm (y:C) 3
  rw[a,ss] at ht
  replace ht:=(MZ.mp ht).resolve_right (sZ.mpr z)
  norm_num[Bf] at ht
  field_simp
  linear_combination ht
 have c:((y:C)^2)^2=1:=(Pm _ 2 2).symm.trans a
 rcases AV.mp c with e|e
 ·left;rw[(AV.mp e).resolve_left z];norm_num
 right;right
 field_simp
 linear_combination e
end
section
open Module Subgroup
variable{G:Sg Fh}{B:fO}{X Y:M8}
 {b:Mb IX C E8}{z:SV}
lemma UI{I:Type}[FI I](b:Mb I C E8)(f:I->C)
  (h:∀i,X (b i)=f i•b i):tR X=∑i,f i:=by
 classical
 rw[Te C b,Mt]
 exact Fc rfl λ i _=>by rw[AX,AO,h,
  Ms,A4,Ej,Bc,SM,mO]
lemma ft(h:∀i,X (b i)=(zd z i:C)•b i):
  tR X=∑i,zw (z i):=by
 rw[UI b _ h,fT]
 exact Fc rfl λ i _=>by simp[zw,zd,AC]
lemma dt(a:Fw B)(x:pl B X)(y:pl B Y):
  tR (PP X*PP Y)=8*Ov X Y:=by
 simp only[PP,sM,ms,mO,Om,Sa,Mc]
 simp only[MS,Ms,SM,Lo,VD,x.tr a,y.tr a,Ov]
 ring
lemma Ze{x y:Cˣ}(h:zw x=zw y):x=y∨x=y⁻¹:=by
 have u:=Af x.ne_zero
 have v:=Af y.ne_zero
 have a:((x:C)-y)*((x:C)-((y⁻¹:Cˣ):C))=0:=by
  rw[Units.val_inv_eq_inv_val]
  unfold zw at h
  linear_combination (x:C)*h-u+v
 exact(MZ.mp a).imp (λ e=>Ue (Sz.mp e))
  (λ e=>Ue (Sz.mp e))
lemma de(a:Fw B)(d:pl B X)(f:pl B Y)
  (k:∀i,(PP X*PP Y) (b i)=(zd z i:C)•b i)(i:Fin 4):
  z i=1∨zw (z i)=4*Ov X Y-2:=by
 let v:=b (i,false)
 let c:C:=z i
 have g:(PP X*PP Y) v=c•v:=k (i,false)
 have l:(PP Y*PP X) v=c⁻¹•v:=by
  apply Ie E8 (show c≠0 from(z i).ne_zero)
  dsimp only
  rw[<-Ms,<-g,<-Ma,Nq a f d,Aa,
   BG (show c≠0 from(z i).ne_zero)]
 have m:Gq X Y v=zw c•v:=by
  rw[Gq,lA,g,l,<-aS];rfl
 have j:=Lf (UG a d f) v
 simp only[La,Xt,Ma,m,Aa,Ms] at j
 have s:(zw c*zw c-2*zw c)•v=((4*Ov X Y-2)*(zw c-2))•v:=by
  rw[AJ,mul_smul,mul_smul (2:C),mul_smul (4*Ov X Y-2),AJ (zw c)]
  exact j
 have ht:=si C (b.ne_zero (i,false)) s
 have q:(zw c-2)*(zw c-(4*Ov X Y-2))=0:=by linear_combination ht
 rcases MZ.mp q with e|e
 ·have:=Ze (x:=z i) (y:=1) ((Sz.mp e).trans (by norm_num[zw]))
  exact .inl (by simpa using this)
 exact .inr (Sz.mp e)
end
section
open Module Subgroup
open scoped Classical
variable{G:Sg Fh}[Ft G]{B:fO}{X Y:M8}
lemma oF(h:SpData G B)(g:G):
  ∃(b:Mb IX C E8) (z:SV) (A:Sg SV),
   pairedB B b∧z∈A∧rig4 A∧∀i,GM G g (b i)=(zd z i:C)•b i:=by
 let S:=Eo g
 obtain⟨b,z,c,_,d,r⟩:=pair_diag h S.subtype S.subtype_injective (λ x y=>
  Se (sC x.property y.property))
 let a:S:=⟨g,mem_zpowers g⟩
 exact⟨b,z a,z.range,c,⟨a,rfl⟩,r,d a⟩
lemma Oa(h:SpData G B)(x:X∈mi G B)(y:Y∈mi G B):
  Ov X Y=0∨Ov X Y=1/4∨Ov X Y=1/2∨Ov X Y=1:=by
 by_cases et:Ov X Y=1
 ·exact .inr (.inr (.inr et))
 obtain⟨g,m⟩:=x.2
 obtain⟨s,o⟩:=y.2
 obtain⟨b,z,A,E,p,r,d⟩:=oF h (g*s)
 rw[Mm,m,o] at d
 have e:=de h.alt x.1 y.1 d
 let F:=Finset.univ.filter λ i=>z i≠1
 have l:F.card=2:=by
  have ht:=ft d
  rw[dt h.alt x.1 y.1] at ht
  have q (i):zw (z i)=2+(if z i≠1 then 4*(Ov X Y-1) else 0):=by
   split
   ·rename_i c
    rw[(e i).resolve_left c];ring
   rename_i c
   norm_num[zw,not_not.mp c]
  simp_rw[q] at ht
  rw[Fd,<-fF,fC,fC,
   FU,FF,NM,NM] at ht
  have t:(F.card:C)=2:=by
   apply mC (sZ.mpr et)
   unfold F
   push_cast at ht
   linear_combination -ht/4
  exact_mod_cast t
 obtain⟨i,u⟩:=Finset.card_pos.mp (by rw[l];decide:0<F.card)
 have c:=(CQ.mp u).2
 have a:=(e i).resolve_left c
 obtain⟨n,f,k,w⟩:=r.short p (z i) c ⟨i,rfl⟩
  (λ j=>(e j).imp_right λ D=>Ze (D.trans a.symm)) l.le
 rcases zS c f k w with v|v|v
 ·left;linear_combination (v-a)/4
 ·right;left;linear_combination (v-a)/4
 right;right;left;linear_combination (v-a)/4
lemma OZ(a:Fw B)(x:X∈mi G B)(y:Y∈mi G B)
  (ht:Ov X Y=0):Y*X=0:=by
 simpa using OD a x y (.inr rfl) (by rw[ht];norm_num)
lemma Nu(a:Fw B)(x:X∈mi G B)(y:Y∈mi G B)
  (ht:Ov X Y=1):X=Y:=by
 have b:Y*X=X:=by
  simpa using OD a x y (.inl rfl) (by rw[ht];norm_num)
 have c:X*Y=Y:=by
  simpa using OD a y x (.inl rfl) (by rw[os,ht];norm_num)
 have d:X*Y=X:=by
  apply lE
  intro v
  apply B.injective
  apply lE
  intro w
  rw[Ma,(x.1.alt a).self a,(y.1.alt a).self a,
   <-Ma,b,(x.1.alt a).self a]
 exact d.symm.trans c
end
section
open Module Submodule
variable{G:Sg Fh}{B:fO}{X Y:M8}{u v:E8}
lemma J4(B:fO)(x y z):
  bp B x (y+z)=bp B x y+bp B x z:=by
 apply lE
 intro w
 simp only[lA,bA,mA,lA,aS,sa]
 abel
lemma bs(B:fO)(c:C)(x y):
  bp B x (c•y)=c•bp B x y:=by
 apply lE
 intro z
 simp only[bA,La,Ms,SM]
 module
lemma HD(B:fO)(x y):bp B x y=-bp B y x:=(EQ ..).symm
lemma bb(a:Fw B)(x:F0 B X)(u:E8):
  ⁅(B u).smulRight u,X⁆=- bp B u (X u):=by
 apply lE
 intro w
 rw[Rd,Xt,Ma,Ma,Ae,
  Ae,Ms,<-x.self a,Am,bA,EQ]
def ri(B:fO)(W:Sm C M8):=
 ∀X∈W,∀u,bp B u (X u)∈W
lemma rN(h:SpData G B){W:Sm C M8}(n:norm8 G W)
  (a:∀X∈W,F0 B X):ri B W:=by
 intro X x u
 have y:Gk B ((B u).smulRight u):=by
  intro v w
  simp only[Ae,Ms,La,SM,h.alt v u]
  ring
 have b:=as h.res n a (h.move _ y) y x
 rwa[bb h.alt (a X x),neg_mem_iff] at b
variable{W:Sm C M8}
lemma ri.enough(l:ri B W)(i:Fw B)
  (ht:∀X∈W,F0 B X)(x:X∈W)(n:∀c:C,X≠c•1)
  (m:u≠0):∃Z∈W,∃y,B u y=0∧B (Z u) y≠0:=by
 by_contra! o
 obtain⟨r,e⟩:∃r,B u r≠0:=by
  by_contra! b
  exact m (B.injective (by rw[Mz];exact lE b))
 have f (Z) (z:Z∈W):∃c:C,Z u=c•u:=by
  refine⟨B (Z u) r/B u r,B.injective (lE λ w=>?_)⟩
  have b:=o Z z (w-(B u w/B u r)•r) (by rw[MS,Ms,SM,
   Dc _ e,ss])
  rw[MS,Ms,SM,Sz] at b
  rw[Ms B,La,SM,b]
  ring
 obtain⟨c,p⟩:=f _ x
 have j (w) (g:B u w≠0):X w=c•w:=by
  obtain⟨d,k⟩:=f _ (l X x w)
  have s:d=0:=by
   have b:=Ca (λ a=>B a w) k
   simp only[bA,MS,Ms,Xt,La,SM,
    (ht _ x).refl,ar i,mul_zero,B4] at b
   exact(MZ.mp b.symm).resolve_right g
  rw[s,Zs,bA,(ht _ x).self i,p,Ms,SM,Sz,
   mc c,mul_smul] at k
  exact Ie E8 (show B w u≠0 by rw[i];exact nZ.mpr g) k
 apply n c
 apply lE
 intro w
 change X w=c•w
 by_cases g:B u w≠0
 ·exact j w g
 have b:=j (w+r) (by rw[mA,not_not.mp g,Za];exact e)
 rw[mA,j r e,sa] at b
 exact ac b
lemma ri.off(r:ri B W)(k:Fw B)
  (ht:∀X∈W,F0 B X)(x:X∈W)(n:∀c:C,X≠c•1)
  (a:B u v=0):bp B u v∈W:=by
 by_cases f:u=0
 ·simp[f,bp]
 obtain⟨Y,y,w,g,i⟩:=r.enough k ht x n f
 have d (s) (l:B u s=0) (e:B (Y u) s≠0):bp B u s∈W:=by
  have b:=r _ (r Y y u) s
  rw[bA B u (Y u),l,Zs,ZS,<-ns,bs,HD _ s,SN] at b
  exact(W.smul_mem_iff (nZ.mpr e)).mp (neg_mem_iff.mp b)
 by_cases j:B (Y u) v≠0
 ·exact d v a j
 have b:=d (v+w) (by rw[mA,a,g,Az]) (by rw[mA,not_not.mp j,Za];exact i)
 rw[J4] at b
 exact(W.add_mem_iff_left (d w g i)).mp b
end
section
open Module Subgroup
variable{G:Sg Fh}{B:fO}{X Y:M8}
def Ho(h:SpData G B)(g:G):Ep (mi G B) where
 toFun x:=⟨mv g x.val,Jb h g x.property⟩
 invFun x:=⟨mv g⁻¹ x.val,Jb h g⁻¹ x.property⟩
 left_inv x:=Se (show mv g⁻¹ (mv g x.val)=x.val by rw[<-H4,Ic,H3])
 right_inv x:=Se (show mv g (mv g⁻¹ x.val)=x.val by rw[<-H4,MC,H3])
lemma UJ(g:G)(X:M8):tR (mv g X)=tR X:=by
 rw[mv,Lc,<-MA,<-Mm,Ic,MO,Om]
lemma UK(h:SpData G B)(g:G)(a:F0 B X):F0 B (mv g X):=by
 intro v w
 obtain⟨v,rfl⟩:=g.val.surjective v
 obtain⟨w,rfl⟩:=g.val.surjective w
 have e (x):mv g X (g.val x)=g.val (X x):=Lf (me g X) x
 rw[e,e,h.iso,h.iso,a]
variable[FI (mi G B)]
lemma J5(h:SpData G B):(∑x:mi G B,x.val)=
  (FC (mi G B)/4:C)•(1:M8):=by
 let T:M8:=∑x:mi G B,x.val
 have a (g:G):T*GM G g=GM G g*T:=by
  have ht:T=∑x:mi G B,mv g x.val:=
   (eC (Ho h g) (λ x=>x.val)).symm
  conv_lhs=>rw[ht]
  rw[Fm]
  simp only[me]
  exact(FS _ _ _).symm
 obtain⟨c,a⟩:=GU h.ir T (λ g=>Lf (a g))
 have ht:T=c•1:=lE a
 have e:=Ca tR ht
 simp only[T,mS,λ x:mi G B=>x.property.1.tr h.alt,fC,
  FU,NM,Ms,Lo,VD,SM] at e
 change T=_
 suffices c=(FC (mi G B)/4:C) by rwa[this] at ht
 push_cast at e
 linear_combination -e/8
def GG(G:Sg Fh)(B:fO)
  [FI (mi G B)]:End C M8 where
 toFun X:=∑Y:mi G B,Ov X Y.val•Y.val
 map_add' X Y:=by simp only[Ov,AM,mA,add_div,aS,Fd]
 map_smul' c X:=by simp only[Ov,Sa,Ms,SM,mul_div_assoc,
  Ra,A8,mul_smul]
lemma fa(X:M8):
  GG G B X=∑Y:mi G B,Ov X Y.val•Y.val:=rfl
lemma UM(h:SpData G B):
  GG G B 1=(FC (mi G B)/4:C)•(1:M8):=by
 rw[fa]
 have e (Y:mi G B):Ov 1 Y.val=1:=by
  rw[Ov,Om,Y.property.1.tr h.alt];norm_num
 simp only[e,one_smul]
 exact J5 h
lemma UO(h:SpData G B)(g:G)(X:M8):
  GG G B (mv g X)=mv g (GG G B X):=by
 rw[fa,<-eC (Ho h g) (λ Y=>Ov (mv g X) Y.val•Y.val)]
 change(∑Y:mi G B,Ov (mv g X) (mv g Y.val)•mv g Y.val)=_
 simp only[Nk]
 simp only[fa,mv,FS,Fm,Mc,Sa]
lemma UP(h:SpData G B)(X:M8):
  tR (GG G B X)=(FC (mi G B)/4:C)*tR X:=by
 have e:=Ca (λ Y=>tR (X*Y)) (J5 h)
 simp only[FS,Mc,mO,mS,Ms,SM] at e
 rw[<-e,fa,mS]
 refine Fc rfl λ Y _=>?_
 rw[Ms,SM,Y.property.1.tr h.alt,Ov]
 ring
end
section
open Module Submodule
variable{G:Sg Fh}{B:fO}{X:M8}
def PW(B:fO):Sm C M8 where
 carrier:={x|tR x=0∧F0 B x}
 add_mem' {x y} a b:=⟨by rw[mA,a.1,b.1,Az],λ v w=>by
  simp only[lA,mA,a.2 v w,b.2 v w,Na]⟩
 zero_mem':=⟨Mz _,by intro v w;simp⟩
 smul_mem' c x a:=⟨by rw[Ms,a.1,SZ],λ v w=>by
  simp only[La,Ms,a.2 v w,SN]⟩
variable[FI (mi G B)]
lemma UQ(h:SpData G B)(X:M8)(x:X∈PW B):
  GG G B X∈PW B:=by
 refine⟨by rw[UP h,x.1,mul_zero],λ v w=>?_⟩
 simp only[fa,Ad,mS,La,Ms,<-DT]
 refine Fc rfl λ Y _=>?_
 rw[Y.property.1.alt h.alt v w,SN]
lemma UR(h:SpData G B){b:Mb IX C E8}(j:pairedB B b):
  ∃c:C,∀u v,B u v=0->GG G B (bp B u v)=c•bp B u v:=by
 have k:bp B (pe b 0) (pe b 1)∈PW B:=by
  refine⟨?_,Nj h.alt _ _⟩
  rw[tb h.alt]
  simp[pe,j _ _,Fk]
 have l:bp B (pe b 0) (pe b 1)≠0:=by
  intro f
  have m:=Lf f (pf b 0)
  simp[bA,pe,pf,j _ _,PC,Fk,b.ne_zero] at m
 have:NO (PW B):=⟨⟨⟨_,k⟩,0,λ e=>l (Ca Sv e)⟩⟩
 obtain⟨c,o⟩:=ME ((GG G B).restrict (UQ h))
 obtain⟨x,p,i⟩:=o.exists_hasEigenvector
 let W:=PW B⊓Me (GG G B) c
 have a:x.val∈W:=⟨x.property,
  Mi.mpr (Ca Sv (Mi.mp p))⟩
 have s:norm8 G W:=by
  intro g y d
  change mv g y∈W
  refine⟨⟨(UJ _ _).trans d.1.1,UK h g d.1.2⟩,Mi.mpr ?_⟩
  rw[UO h,Mi.mp d.2,mv,mv,Mc,Sa]
 have n (r:C):x.val≠r•1:=by
  intro f
  have z:=a.1.1
  rw[f,Ms,Lo,VD,SM] at z
  have:r=0:=(MZ.mp z).resolve_right (by norm_num)
  exact i (Se (by rw[f,this,Zs];rfl))
 have ht:∀Y∈W,F0 B Y:=λ _ d=>d.1.2
 exact⟨c,λ u v t=>Mi.mp
  (((rN h s ht).off h.alt ht a n t).2)⟩
end
section
open Module Submodule
variable{B:fO}{u v x y:E8}{L:End C M8}{b:Mb IX C E8}
lemma J6(B:fO)(x y z):
  bp B x (y-z)=bp B x y-bp B x z:=by
 rw[sN,J4,show bp B x (-z)=-bp B x z by
  simpa using bs B (-1) x z,sN]
lemma Nw(B:fO)(x y z):
  bp B (y-z) x=bp B y x-bp B z x:=by
 rw[HD,J6,HD B x y,HD B x z];abel
def zO(B:fO)(L:End C M8):=∀u v,B u v=0->L (bp B u v)=0
lemma zO.weave(o:zO B L)(a:Fw B)
  (f:B u v=1)(g:B x y=1)(e:B u y≠0):
  L (bp B u v)=L (bp B x y):=by
 let t:=(B u y)⁻¹
 have c:=o u (v-t•y) (by rw[MS,Ms,f,SM,ic e,ss])
 have d:=o y (x-t•u) (by
  rw[MS,Ms,a y x,a y u,g,SN,SM,ic e,ss])
 rw[J6,bs,MS,Sz] at c
 rw[J6,bs,HD B y x,HD B y u,SN,MS,MN,MN,
  Sz,neg_inj] at d
 exact c.trans d.symm
lemma zO.planes(o:zO B L)(e:Fw B)
  (a:B u v=1)(c:B x y=1):L (bp B u v)=L (bp B x y):=by
 by_cases h:B u y=0
 ·by_cases d:B x v=0
  ·have f:=o (u-x) (v+y) (by
    rw[MS,Xt,mA,mA,h,d,a,c];ring)
   rw[J4,Nw,Nw,mA,MS,MS,o _ _ h,o _ _ d,B4,
    ZS,<-sN,Sz] at f
   exact f
  exact(o.weave e c a d).symm
 exact o.weave e a c h
lemma bt(a:pairedB B b):∑i,bp B (pe b i) (pf b i)=1:=by
 apply b.ext
 intro j
 rw[Ad,Aa]
 simp[bc a]
lemma zO.form(o:zO B L)(c:Fw B)
  (a:pairedB B b)(u v):
  L (bp B u v)=(B u v/4)•L 1:=by
 by_cases h:B u v=0
 ·rw[o _ _ h,h,zero_div,Zs]
 have s (i):L (bp B (pe b i) (pf b i))=(B u v)⁻¹•L (bp B u v):=by
  convert o.planes c (a.p i)
   (show B u ((B u v)⁻¹•v)=1 by rw[Ms,SM,ic h]) using 1
  rw[bs,Ms]
 rw[<-bt a,mS]
 simp only[s,fC,FU,FF,<-nN C,
  SS]
 rw[show B u v/4*((↑(4:ℕ):C)*(B u v)⁻¹)=1 by push_cast;field_simp,one_smul]
end
section
open Module Submodule
variable{G:Sg Fh}{B:fO}{b:Mb IX C E8}
def PD(b:IX->E8)(j:IX):=PC j•b (Fk j)
lemma pairedB.dual(a:pairedB B b)(j)(x):
  B x (PD b j)=b.coord j x:=by
 have c:B.toLinearMap.flip (PD b j)=b.coord j:=by
  apply b.ext
  intro i
  change B (b i) (PD b j)=_
  rw[PD,Ms,a]
  simp only[Mj]
  by_cases h:i=j
  ·subst i;simp[PC];split<;>simp
  simp[Ns h]
 exact Lf c x
lemma pairedB.spot(a:pairedB B b)(c:Fw B)(i j):
  bp B (b i) (PD b j) (b j)=if j=Fk i then 0 else b i:=by
 rw[bA,c (PD b j),a.dual,a i j]
 simp only[Du,A4,Bc,ns,one_smul,
  SA]
 split
 ·subst j
  unfold PD
  rw[oT,SS,show PC i*PC (Fk i)=-1 by
   obtain⟨i,r⟩:=i;cases r<;>simp[Fk,PC],nS,nc]
 rw[Zs,Za]
abbrev aM(b:Mb IX C E8)(X:M8)(i j:IX):=
 b.coord i (X (b j))
lemma Nx(b:Mb IX C E8)(X Y:M8):
  tR (X*Y)=∑i,∑j,aM b X i j*aM b Y j i:=by
 rw[Te C b,Mt]
 refine Fc rfl λ i _=>?_
 rw[AX,AO]
 change b.coord i (X (Y (b i)))=_
 conv_lhs=>rw[<-b.sum_repr (Y (b i))]
 simp only[mS,Ms,SM,aM,Du,mc]
variable[FI (mi G B)]
def He(G:Sg Fh)(B:fO)[FI (mi G B)](c d:C):=
 ∀u v,GG G B (bp B u v)=c•bp B u v+(d*B u v)•1
lemma He.point(h:SpData G B)(a:pairedB B b){c d}(s:He G B c d)
  (i j:IX):
  (∑X:mi G B,aM b X.val j i*aM b X.val i j)=
   (if j=Fk i then 0 else c)+if i=j then d else 0:=by
 have e:=Ca (λ x:M8=>b.coord i (x (b j))) (s (b i) (PD b j))
 simp only[fa,Ad,mS,La,Ms,
  lA,mA,Aa,SM,a.spot h.alt,a.dual,
  λ x:mi G B=>O2 h.alt (x.property.1.alt h.alt)] at e
 unfold aM
 rw[e]
 by_cases f:i=j
 ·subst j;simp[(Od i).symm]
 simp[f,Ns f,apply_ite (b.coord i)]
end

-- Compute the first two moments of the projections. With b neighbors of
-- overlap 1/2 there are 36 + 6b planes and 32 + 4b neighbors of overlap 1/4.
-- Bound b by 90 and rule out a local quarter-turn.
section
open Module Submodule
variable{G:Sg Fh}{B:fO}{b:Mb IX C E8}[FI (mi G B)]
 {c d:C}
lemma He.sum(h:SpData G B)(f:pairedB B b)(s:He G B c d):
  (FC (mi G B):C)*2=56*c+8*d:=by
 have g (X:mi G B):∑i,∑j,aM b X.val j i*aM b X.val i j=2:=by
  rw[Cm,<-Nx,X.property.1.idem h.alt,X.property.1.tr h.alt]
 have ht:=Fc (s₁:=Fu) rfl (λ X _=>(g X).symm)
 rw[fC,FU,NM,Cm] at ht
 rw[ht]
 have e:FC IX=8:=by decide
 have k (i:IX):(∑j:IX,((if j=Fk i then 0 else c)+if i=j then d else 0))=7*c+d:=by
  have a (j:IX):(if j=Fk i then 0 else c)=c-if j=Fk i then c else 0:=by
   split<;>simp
  simp[a,Fd,fD,e]
  ring
 have a (i:IX):
   (∑X:mi G B,∑j,aM b X.val j i*aM b X.val i j)=7*c+d:=by
  rw[Cm]
  simp only[s.point h f,k]
 simp only[a,fC,FU,e,NM]
 ring
lemma design(h:SpData G B)(a:pairedB B b):
  He G B (FC (mi G B)/36) (FC (mi G B)/18):=by
 obtain⟨c,g⟩:=UR h a
 let m:C:=FC (mi G B)
 let L:=GG G B-c•(1:End C M8)
 have o:zO B L:=by
  intro u v h
  simp[L,g _ _ h]
 have s:He G B c ((m/4-c)/4):=by
  intro u v
  have e:=o.form h.alt a u v
  simp only[L,Xt,La,Aa,UM h] at e
  rw[eq_add_of_sub_eq e]
  unfold m
  module
 have ht:m*2=56*c+8*((m/4-c)/4):=s.sum h a
 have f:c=m/36:=by linear_combination -ht/54
 have i:(m/4-c)/4=m/18:=by rw[f];ring
 rwa[i,f] at s
lemma US(h:SpData G B)(a:pairedB B b)
  {X}(x:pl B X):
  GG G B X=(FC (mi G B)/36:C)•(X+(2:C)•1):=by
 obtain⟨u,v,e,rfl⟩:=x
 rw[design h a u v,e]
 module
lemma frame_avg(h:SpData G B){X}(x:pl B X):
  (∑Y:mi G B,Ov X Y.val)=FC (mi G B)/4:=by
 have e:=Ca (λ Z=>Ov X Z) (J5 h)
 simpa only[Ov,FS,mS,Finset.sum_div,Mc,mO,Ms,
  SM,x.tr h.alt,mul_div_cancel_right₀ _ (by norm_num:(2:C)≠0)] using e
lemma frame_corr(h:SpData G B)(f:pairedB B b)
  {X Y}(x:pl B X)(y:pl B Y):
  (∑Z:mi G B,Ov X Z.val*Ov Y Z.val)=
  FC (mi G B)/36*(Ov X Y+2):=by
 have a:=Ca (λ A=>Ov A Y) (US h f x)
 simp only[fa,Ov,Fm,mS,Sa,Ms,SM,
  AM,Om,mA,y.tr h.alt,Finset.sum_div] at a
 have e:(∑Z:mi G B,Ov X Z.val*Ov Y Z.val)=
   ∑Z:mi G B,tR (X*Z.val)/2*tR (Z.val*Y)/2:=by
  apply Fc rfl
  intro Z _
  rw[os Y,Ov,Ov]
  ring
 rw[e,a,Ov];ring
end
section
open Finset
variable{J:Type}[FI J]
lemma UT(D:J->J->ℝ){d:ℝ}
  (v:0<d)(s:∀i j,D i j=D j i)
  (e:∀i k,∑j,D i j*D j k=d*D i k)
  (ht:∑i,D i i=12*d)(S:fI J)
  (c:∀i∈S,D i i=1):
  (S.card:ℝ)^2≤12*∑i∈S,∑j∈S,D i j^2:=by
 let E (i j:J):=∑k∈S,D i k*D k j
 have a (i k:J):∑j,D k j*D i j=d*D k i:=by
  simp_rw[show ∀j,D i j=D j i from λ j=>s _ _]
  exact e k i
 have g (i):∑j,E i j*D i j=d*E i i:=by
  unfold E
  simp only[Fm]
  rw[Cm]
  simp only[MA,<-FS,a]
  simp only[FS]
  exact Fc rfl λ _ _=>by ring
 have m:∑i,E i i=d*S.card:=by
  unfold E
  rw[Cm]
  have n:(∑k∈S,∑i,D i k*D k i)=∑_k∈S,d:=by
   refine Fc rfl λ k o=>?_
   rw[<-mO d,<-c k o,<-e]
   exact Fc rfl λ i _=>mc _ _
  rw[n]
  simp[mc]
 have p:∑i,∑j,D i j^2=12*d^2:=by
  simp_rw[sq,a]
  rw[<-FS,ht]
  ring
 have r (k l):
   (∑i,∑j,(D i k*D k j)*(D i l*D l j))=d^2*D k l^2:=by
  calc
   _=∑i,D k i*D i l*(∑j,D k j*D l j):=by
    refine Fc rfl λ i _=>?_
    rw[FS,s i k]
    exact Fc rfl λ _ _=>by ring
   _=_:=by rw[a,<-Fm,e];ring
 have t:∑i,∑j,E i j^2=d^2*∑k∈S,∑l∈S,D k l^2:=by
  have b (i j):E i j^2=∑k∈S,∑l∈S,(D i k*D k j)*(D i l*D l j):=by
   unfold E
   rw[Pt,Fm]
   simp only[FS]
  simp only[b]
  have ex2 (f:J->J->J->ℝ):(∑i,∑k∈S,∑l∈S,f i k l)=
    ∑k∈S,∑l∈S,∑i,f i k l:=by
   rw[Cm]
   exact Fc rfl λ k _=>Cm
  simp_rw[ex2]
  simp only[r,FS]
 have u:0≤∑i,∑j,(12*E i j-S.card*D i j)^2:=
  EJ λ i _=>sum_nonneg λ j _=>sn _
 have b (i j):(12*E i j-S.card*D i j)^2=
   144*E i j^2-24*S.card*(E i j*D i j)+(S.card:ℝ)^2*D i j^2:=by ring
 simp only[b,Fd,fD,<-FS,g,m,p,t] at u
 apply lL _ (show 0<12*d^2 by positivity)
 linarith
end
section
open Module
variable{G:Sg Fh}{B:fO}{P X Y:M8}
lemma UU(X Y Z:M8):tR (X*Y*Z)=tR (Z*X*Y):=by
 rw[Lc,MA]
lemma TF(b:Fw B)(p:pl B P)(x:pl B X)
  {U V:M8}{a:C}(u:U*P=U)(v:P*V=V)
  (c:U*V=a•P)(s:U+V=-a•P):
  Ov X ((1+U)*X*(1+V))=1-a*Ov P X+a*Ov P X^2:=by
 have d:U*X*V=(Ov P X*a)•P:=by
  calc
   _=U*(P*X*P)*V:=by rw[<-MA,<-MA,u,MA _ P V,v]
   _=_:=by rw[p.pack b (x.alt b),Mc,Sa,u,c,mul_smul]
 have f:tR (X*U*X)+tR (X*V)=-a*tR (P*X):=by
  rw[UU,x.idem b,<-mA,<-ma,s,Mc,Ms,SM,
   Lc]
 have e:(1+U)*X*(1+V)=X+U*X+X*V+(Ov P X*a)•P:=by
  rw[AM,Om,ma,mO,AM,d,AA (X+U*X)]
 rw[e,Ov,ma,ma,ma,<-MA X U,<-MA X X,x.idem b,
  Mc,mA,mA,mA,Ms,SM,x.tr b,
  show tR (X*P)=tR (P*X) by rw[Lc]]
 unfold Ov
 linear_combination f/2
def flipAt(h:SpData G B)(x y:mi G B):mi G B:=
 ⟨_,UF h x.property y.property⟩
lemma flipAt.twice(h:SpData G B)(x y:mi G B):
  flipAt h x (flipAt h x y)=y:=by
 apply Se
 let r:=PP x.val
 change r*(r*y.val*r)*r=y.val
 have e:r*r=1:=x.property.1.inv h.alt
 rw[<-MA,<-MA,e,Om,MA,e,mO]
lemma flipAt.ov(h:SpData G B)(x y z:mi G B):
  Ov (flipAt h x y).val z.val=Ov y.val (flipAt h x z).val:=by
 let r:=PP x.val
 change Ov (r*y.val*r) z.val=Ov y.val (r*z.val*r)
 rw[Ov,Ov,MA r y.val,MA r,Lc]
 simp only[MA]
lemma flipAt.raw(h:SpData G B)(x y:mi G B):
  (flipAt h x y).val=y.val-(2:C)•(x.val*y.val+y.val*x.val)+
   (4*Ov x.val y.val)•x.val:=by
 change PP x.val*y.val*PP x.val=_
 simp only[PP,sM,ms,Om,mO,Sa,Mc,
  x.property.1.pack h.alt (y.property.1.alt h.alt)]
 module
lemma flipAt.dist(h:SpData G B)(x y:mi G B):
  Ov y.val (flipAt h x y).val=1-4*Ov x.val y.val+4*Ov x.val y.val^2:=by
 let P:=x.val
 let U:=(-2:C)•P
 have a:PP P=1+U:=by unfold U;rw[PP,sN,ns]
 have e:P*P=P:=x.property.1.idem h.alt
 change Ov y.val (PP P*y.val*PP P)=_
 rw[a]
 apply TF h.alt x.property.1 y.property.1
 ·rw[show U=(-2:C)•P from rfl,Sa,e]
 ·rw[show U=(-2:C)•P from rfl,Mc,e]
 ·change U*U=(4:C)•P
  unfold U
  rw[Sa,Mc,e]
  module
 change U+U=(-4:C)•P
 unfold U;module
end
section
open Module Finset
open scoped Classical
variable{G:Sg Fh}[Ft G]{B:fO}{b:Mb IX C E8}
def ND(x y:mi G B):ℕ:=
 if x=y then 4 else if Ov x.val y.val=1/2 then 2 else if Ov x.val y.val=1/4 then 1 else 0
omit [Ft G] in
lemma Nv(x y:mi G B):
  ND x y=0∨ND x y=1∨ND x y=2∨ND x y=4:=by
 unfold ND
 split_ifs<;>decide
lemma nE(h:SpData G B)(x y:mi G B):
  (ND x y:C)=4*Ov x.val y.val:=by
 unfold ND
 split
 ·subst y;rw[x.property.1.full h.alt];norm_num
 rename_i n
 rcases Oa h x.property y.property with e|e|e|e
 ·norm_num[e]
 ·norm_num[e]
 ·norm_num[e]
 exact(n (Se (Nu h.alt x.property y.property e))).elim
omit [Ft G] in
lemma Vw(x y:mi G B):ND x y=ND y x:=by
 rw[ND,ND,os]
 simp[ec]
omit [Ft G] in
lemma nf(x y:mi G B):ND x y=4↔x=y:=by
 unfold ND
 split_ifs<;>simp_all
lemma J8(h:SpData G B)(x y:mi G B):
  Ov x.val y.val=(ND x y:C)/4:=by rw[nE h];ring
lemma J9(h:SpData G B){x y:mi G B}:
  ND x y=1↔Ov x.val y.val=1/4:=by
 rw[J8 h,Ij (by norm_num:(4:C)≠0),Nat.cast_eq_one]
lemma nT(h:SpData G B){x y:mi G B}:
  ND x y=2↔Ov x.val y.val=1/2:=by
 have e:(1:C)/2=(↑(2:ℕ):C)/4:=by norm_num
 rw[J8 h,e,Ij (by norm_num:(4:C)≠0),Nat.cast_inj]
variable[FI (mi G B)]
def Gg(x:mi G B)(n:ℕ):=univ.filter λ y=>ND x y=n
omit [Ft G] in
lemma GQ{x y:mi G B}{n}:y∈Gg x n↔ND x y=n:=
 mem_filter.trans (and_iff_right (mem_univ _))
lemma UW(h:SpData G B)(x:mi G B):
  ∑y,ND x y=FC (mi G B):=by
 apply NI (R:=C)
 simp only[CU,nE h,<-mul_sum,frame_avg h x.property.1]
 ring
lemma NG(h:SpData G B)(a:pairedB B b)(x y:mi G B):
  9*(∑z,ND x z*ND y z)=FC (mi G B)*(ND x y+8):=by
 apply NI (R:=C)
 have e (z:mi G B):(ND x z:C)*ND y z=16*(Ov x.val z.val*Ov y.val z.val):=by
  rw[nE h,nE h];ring
 simp only[Nat.cast_mul,CU,Nat.cast_add,Nat.cast_ofNat,e,<-mul_sum,
  frame_corr h a x.property.1 y.property.1]
 rw[nE h]
 ring
lemma near_count(h:SpData G B)(d:pairedB B b)(x:mi G B):
  FC (mi G B)=36+6*(Gg x 2).card∧
   (Gg x 1).card=32+4*(Gg x 2).card:=by
 have f (y):ND x y=(if ND x y=1 then 1 else 0)+
   (if ND x y=2 then 2 else 0)+if x=y then 4 else 0:=by
  simp only[<-nf]
  rcases Nv x y with e|e|e|e<;>simp[e]
 have g (y):ND x y*ND x y=(if ND x y=1 then 1 else 0)+
   (if ND x y=2 then 4 else 0)+if x=y then 16 else 0:=by
  simp only[<-nf]
  rcases Nv x y with e|e|e|e<;>simp[e]
 have a:=UW h x
 have c:=NG h d x x
 rw[(nf x x).mpr rfl] at c
 rw[Fc rfl (λ y _=>f y)] at a
 rw[Fc rfl (λ y _=>g y)] at c
 simp only[Fd,sum_ite_eq,mem_univ,it,<-sum_filter,sum_const,SM] at a c
 unfold Gg
 omega
end
section
open Module Finset
variable{G:Sg Fh}[Ft G]{B:fO}{b:Mb IX C E8}
 (h:SpData G B)(p x y:mi G B)
omit [Ft G] in
lemma flipAt.self:flipAt h p p=p:=by
 apply Se
 rw[flipAt.raw,p.property.1.full h.alt,p.property.1.idem h.alt]
 module
omit [Ft G] in
lemma flipAt.same:Ov p.val (flipAt h p y).val=Ov p.val y.val:=
 by rw[<-flipAt.ov,flipAt.self]
omit [Ft G] in
lemma flipAt.half(a:Ov p.val x.val=1/2):
  Ov x.val (flipAt h p x).val=0:=by rw[flipAt.dist,a];norm_num
omit [Ft G] in
lemma flipAt.other(c:Ov p.val x.val=1/2):
  x≠flipAt h p x:=by
 intro e
 have a:=flipAt.half h p x c
 rw[<-e,x.property.1.full h.alt] at a
 exact Oz a
omit [Ft G] in
lemma flipAt.paired(a:Ov p.val x.val=1/2):
  p.val+(flipAt h x p).val=x.val+(flipAt h p x).val:=by
 rw[flipAt.raw,flipAt.raw,os x.val p.val,a]
 module
lemma flipAt.orth(d:Ov p.val x.val=1/2)(f:Ov p.val y.val=1/2)
  (e:Ov x.val y.val=0):
  flipAt h p x=y:=by
 have g:flipAt h x y=y:=by
  apply Se
  rw[flipAt.raw,e,OZ h.alt x.property y.property e,
   OZ h.alt y.property x.property (by rw[os,e])]
  simp
 apply Se
 apply Nu h.alt (flipAt h p x).property y.property
 have c:=Ca (λ Z=>Ov Z y.val) (flipAt.paired h p x d)
 have a (A C'):Ov (A+C') y.val=Ov A y.val+Ov C' y.val:=
  by rw[Ov,Ov,Ov,AM,mA,add_div]
 rw[a,a,flipAt.ov,g,f,e] at c
 linear_combination -c
def FQ:=((ND x y:ℝ)-ND (flipAt h p x) y)/4
lemma FQ.cast:
  (FQ h p x y:C)=Ov x.val y.val-Ov (flipAt h p x).val y.val:=by
 simp only[FQ,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_natCast,
  Complex.ofReal_ofNat,nE h]
 ring
lemma FQ.symm:FQ h p x y=FQ h p y x:=by
 apply Ci
 rw[FQ.cast,FQ.cast,flipAt.ov,os y.val,os x.val (flipAt h p y).val]
lemma FQ.main:
  (FQ h p x x:C)=4*Ov p.val x.val-4*(Ov p.val x.val*Ov p.val x.val):=by
 rw[FQ.cast,x.property.1.full h.alt,os,flipAt.dist]
 ring
lemma FQ.half(a:Ov p.val x.val=1/2):
  FQ h p x x=1:=by
 apply Ci
 rw[FQ.main,a]
 norm_num
variable[FI (mi G B)]
lemma FQ.measure(a:pairedB B b):
  ∑z,FQ h p x z*FQ h p z y=
   (FC (mi G B):ℝ)/18*FQ h p x y:=by
 apply Ci
 push_cast
 have e (z):(FQ h p z y:C)=
   Ov y.val z.val-Ov (flipAt h p y).val z.val:=by rw[FQ.symm,FQ.cast]
 simp only[e]
 simp only[FQ.cast,sM,ms,fD]
 have c (x y:mi G B):=frame_corr h a x.property.1 y.property.1
 rw[c x y,c x (flipAt h p y),c (flipAt h p x) y,c (flipAt h p x) (flipAt h p y),
  <-flipAt.ov,flipAt.ov h p x (flipAt h p y),flipAt.twice,
  os y.val x.val,os (flipAt h p y).val x.val,<-flipAt.ov]
 ring
lemma FQ.trace(a:pairedB B b):
  ∑x,FQ h p x x=12*((FC (mi G B):ℝ)/18):=by
 apply Ci
 push_cast
 simp only[FQ.main,fD,<-mul_sum,frame_corr h a p.property.1 p.property.1,
  frame_avg h p.property.1,p.property.1.full h.alt]
 ring
end
section
open Module Finset
open scoped Classical
variable{G:Sg Fh}[Ft G]{B:fO}{b:Mb IX C E8}
 (h:SpData G B)(p x y:mi G B)
lemma FQ.close(a:Ov p.val x.val=1/2)(c:Ov p.val y.val=1/2)
  (d:x≠y)(f:flipAt h p x≠y):ND x y=1∨ND x y=2:=by
 rcases Nv x y with e|e|e|e
 ·exact(f (flipAt.orth h p x y a c (by rw[J8 h,e];norm_num))).elim
 ·exact .inl e
 ·exact .inr e
 exact(d ((nf x y).mp e)).elim
lemma FQ.upper(a:Ov p.val x.val=1/2)(c:Ov p.val y.val=1/2):
  FQ h p x y^2≤1/16+(if x=y then 15/16 else 0)+
   if flipAt h p x=y then 15/16 else 0:=by
 by_cases e:x=y
 ·subst y
  rw[FQ.half h p x a,IP rfl]
  split<;>norm_num
 rw[IN e]
 by_cases f:flipAt h p x=y
 ·subst y
  rw[IP rfl]
  have u:ND x (flipAt h p x)=0:=by
   apply NI (R:=C)
   rw[nE h,flipAt.half h p x a];norm_num
  rw[FQ,u,(nf _ _).mpr rfl];norm_num
 rw[IN f]
 have i:=FQ.close h p (flipAt h p x) y (by rw[flipAt.same,a]) c f
  (by rw[flipAt.twice];exact e)
 rcases FQ.close h p x y a c e f with d|d<;>rcases i with g|g<;>
  norm_num[FQ,d,g]
variable[FI (mi G B)]
lemma NH{x:mi G B}(a:x∈Gg p 2):
  flipAt h p x∈Gg p 2:=by
 rw[GQ,nT h,flipAt.same,<-nT h,<-GQ]
 exact a
include h in
lemma near_limit(c:pairedB B b):(Gg p 2).card≤90:=by
 let S:=Gg p 2
 have m:0<(FC (mi G B):ℝ):=by
  have:nO (mi G B):=⟨p⟩
  exact_mod_cast Fintype.card_pos
 have s (z) (a:z∈S):Ov p.val z.val=1/2:=
  (nT h).mp (GQ.mp a)
 have d:=UT (FQ h p) (show 0<(FC (mi G B):ℝ)/18 by positivity)
  (FQ.symm h p) (λ x y=>FQ.measure h p x y c) (FQ.trace h p c) S
  (λ i e=>FQ.half h p i (s i e))
 have f (z) (a:z∈S):(∑y∈S,FQ h p z y^2)≤S.card/(16:ℝ)+30/16:=by
  apply(sum_le_sum λ y g=>FQ.upper h p z y (s z a) (s y g)).trans
  have j:flipAt h p z∈S:=NH h p a
  simp[Fd,a,j]
  linarith
 have ht:=d.trans (mul_le_mul_of_nonneg_left (sum_le_sum f) (by norm_num))
 rw[sum_const,NM] at ht
 change S.card≤90
 suffices (S.card:ℝ)≤90 by exact_mod_cast this
 nlinarith
end
section
open Module Finset
variable{G:Sg Fh}[Ft G]{B:fO}{b:Mb IX C E8}
 [FI (mi G B)](h:SpData G B)(p:mi G B)
include h in
lemma UX:2∣(Gg p 2).card:=by
 have e:∑_∈Gg p 2,(1:ZMod 2)=0:=by
  apply sum_involution (λ x _=>flipAt h p x)
  ·intros;decide
  ·intro x a _
   exact Ns (flipAt.other h p x ((nT h).mp (GQ.mp a)))
  ·exact λ x a=>NH h p a
  exact λ x _=>flipAt.twice h p x
 simpa[ZMod.natCast_eq_zero_iff] using e
include h p in
lemma near_residue(a:pairedB B b):
  ¬25∣FC (mi G B):=by
 have d:=(near_count h a p).1
 have f:=UX h p
 have g:=near_limit h p a
 by_cases z:0<(Gg p 2).card
 ·obtain⟨y,c⟩:=card_pos.mp z
  have e:=NG h a p y
  rw[GQ.mp c] at e
  omega
 omega
include h in
lemma qe(a:pairedB B b):
  ∃x:mi G B,Ov p.val x.val=1/4:=by
 have ht:=(near_count h a p).2
 obtain⟨x,c⟩:=card_pos.mp (by omega:0<(Gg p 1).card)
 exact⟨x,(J9 h).mp (GQ.mp c)⟩
end
section
open Module Subgroup
variable{G:Sg Fh}[Ft G]{B:fO}{b:Mb IX C E8}{i:Fin 4}
omit [Ft G] in
lemma qO(c:pairedB B b){z:SV}(l:z^2=ZZ {i})
  (m:cZ {i} z=z){g:G}(d:∀j,GM G g (b j)=(zd z j:C)•b j):
  let P:=bp B (pe b i) (pf b i)
  let U:=GM G g-1
  let V:=GM G g⁻¹-1
  U*P=U∧P*V=V∧U*V=(2:C)•P∧U+V=(-2:C)•P:=by
 intro P U V
 have e (j):GM G g⁻¹ (b j)=((zd z j:C))⁻¹•b j:=by
  apply Ie E8 (zd z j).ne_zero
  dsimp only
  rw[<-Ms,<-d,<-Ma,<-Mm,Ic,MO,Aa,
   BG (zd z j).ne_zero]
 have f (j:IX):j.1≠i->(zd z j:C)=1:=by
  intro a
  have u:z j.1=1:=(Cf m j.1).symm.trans (by simp[cZ,a])
  simp[zd,u]
 have o (j:IX) (p:j.1=i):((zd z j:C))⁻¹=-(zd z j:C):=by
  have r:z j.1^2=-1:=by rw[<-Pa,l,sV];simp[p]
  have k:(zd z j)^2=-1:=by unfold zd;split<;>simp[r,iP]
  apply Av (zd z j).ne_zero
  rw[Af (zd z j).ne_zero,mul_neg,<-sq,<-Uv,k]
  simp
 have u:U*P=U:=by
  apply b.ext
  intro j
  by_cases a:j.1=i<;>simp[U,P,Ma,bc c,d,a,f j]
 have v:P*V=V:=by
  apply b.ext
  intro j
  by_cases a:j.1=i<;>simp[V,P,Ma,bc c,e,a,f j]
 have s:U+V=(-2:C)•P:=by
  apply b.ext
  intro j
  by_cases a:j.1=i
  ·simp only[U,V,P,lA,Xt,Aa,d,e,
    o j a,La,bc c,IP a]
   module
  simp[U,V,P,d,e,bc c,a,f j a]
 refine⟨u,v,?_,s⟩
 have n:U*V+(U+V)=0:=by
  simp only[U,V,sM,ms,mO,Om,<-Mm,MC,MO]
  abel
 rw[s] at n
 rw[el n,ns,Nn]
lemma no_quarter(h:SpData G B)(c:pairedB B b)(d:Hd G b (ZZ {i}))
  (f:∃x,Hd G b x∧x^2=ZZ {i}∧cZ {i} x=x):False:=by
 let:FI (mi G B):=mF.fintype
 let p:mi G B:=⟨_,bM c i d⟩
 obtain⟨y,e⟩:=qe h p c
 obtain⟨z,⟨g,j⟩,k,l⟩:=f
 obtain⟨m,n,o,r⟩:=qO c k l j
 have ht:=TF h.alt p.property.1 y.property.1 m n o r
 rw[show ∀A:M8,1+(A-1)=A from λ A=>by abel,
  show ∀A:M8,1+(A-1)=A from λ A=>by abel,e] at ht
 change Ov y.val (mv g y.val)=_ at ht
 rcases Oa h y.property (Jb h g y.property) with a|a|a|a<;>
  rw[a] at ht<;>norm_num at ht
end

-- The moment identity gives rational character values. Use them to bound
-- the spaces on which an element of order five and its inverse have
-- prescribed sum, then count the fixed neighbors of a fixed plane.
section
open Module Finset
variable{G:Sg Fh}{B:fO}{b:Mb IX C E8}{g:G}{w:IX->C}
lemma UZ(d:∀i,GM G g (b i)=w i•b i)(n:∀i,w i≠0)
  (X:M8)(i j):
  aM b (mv g X) i j=(w i/w j)*aM b X i j:=by
 have a (x):b.coord i (GM G g x)=w i*b.coord i x:=by
  have e:(b.coord i).comp (GM G g)=w i•b.coord i:=by
   apply b.ext
   intro k
   simp[d,Fa]
   split<;>simp_all
  exact Lf e x
 have e:=Lf (me g X) (b j)
 rw[Ma,Ma,d,Ms] at e
 refine mC (n j) ?_
 unfold aM
 rw[mc _ (w j),<-SM,<-Ms,e,a,mul_right_comm _ _ (w j),
  Dc _ (n _)]
lemma NJ(w:IX->C):∑i,w (Fk i)=∑i,w i:=
 eC (⟨Fk,Fk,oT,oT⟩:Ep IX) w
lemma U0(n:∀i,w i≠0)(a:∀i,w (Fk i)=(w i)⁻¹)
  (c d:C):
  (∑i,∑j,w j/w i*((if j=Fk i then 0 else c)+if i=j then d else 0))=
   c*((∑i,w i)^2-∑i,w i^2)+8*d:=by
 have e (i):(∑j,w j/w i*((if j=Fk i then 0 else c)+if i=j then d else 0))=
   c*((∑j,w j)*w (Fk i)-w (Fk i)^2)+d:=by
  have f (j):w j/w i*((if j=Fk i then 0 else c)+if i=j then d else 0)=
    c*(w j*w (Fk i)-if j=Fk i then w (Fk i)^2 else 0)+if i=j then d else 0:=by
   by_cases h:j=Fk i
   ·subst j;simp[sq,Ns (Od i)]
   by_cases k:i=j
   ·subst j;simp[a,h,Ds (n i),Af (n i)]
   simp only[h,k,iF,a,di];ring
  simp only[f,Fd,<-mul_sum,fD,<-sum_mul,sum_ite_eq,
   sum_ite_eq',mem_univ,it]
 simp only[e,Fd,<-mul_sum,fD,NJ,
  show ∑i,w (Fk i)^2=∑i,w i^2 from NJ (λ i=>w i^2),
  sum_const,card_univ,show FC IX=8 from rfl,NM]
 ring
variable[FI (mi G B)]
lemma He.Wj(h:SpData G B)(a:pairedB B b){c d}(s:He G B c d)
  (e:∀i,GM G g (b i)=w i•b i)(n:∀i,w i≠0)
  (f:∀i,w (Fk i)=(w i)⁻¹):
  (∑X:mi G B,tR (X.val*mv g X.val))=
   c*((∑i,w i)^2-∑i,w i^2)+8*d:=by
 simp only[Nx b,UZ e n]
 rw[sum_comm,<-U0 n f]
 refine Fc rfl λ i _=>?_
 rw[sum_comm]
 refine Fc rfl λ j _=>?_
 rw[<-s.point h a,mul_sum]
 exact Fc rfl λ _ _=>by ring
def H5(z:SV):=
 (∑i,zw (z i))^2-∑i,((zw (z i))^2-2)
lemma U1(z:SV)(w:IX->C)(a:∀i,w i=zd z i):
  (∑i,w i)^2-∑i,w i^2=H5 z:=by
 rw[H5,fT,fT]
 congr 1
 ·congr 1
  exact Fc rfl λ i _=>by simp[a,zw,zd,AC]
 exact Fc rfl λ i _=>by
  simp[a,zw,zd]
  field_simp
  ring
lemma side_rational[Ft G][nO (mi G B)](h:SpData G B)
  (a:pairedB B b){z:SV}
  (d:∀i,GM G g (b i)=(zd z i:C)•b i):
  ∃q:ℚ,H5 z=q:=by
 have e:=(design h a).Wj h a d (λ i=>(zd z i).ne_zero) (by
  rintro⟨i,r⟩;cases r<;>simp[Fk,zd])
 rw[U1 z _ (λ _=>rfl)] at e
 have ht (x:mi G B):
   tR (x.val*mv g x.val)=(ND x (Ho h g x):C)/2:=by
  rw[nE h]
  change tR _=4*Ov x.val (mv g x.val)/2
  unfold Ov;ring
 simp only[ht,<-sum_div,<-CU] at e
 refine⟨18*(∑x:mi G B,ND x (Ho h g x):ℕ)/(FC (mi G B):ℚ)-16,?_⟩
 push_cast
 have n:(FC (mi G B):C)≠0:=by exact_mod_cast FZ
 field_simp
 rw[CU] at e
 linear_combination -36*e
end
section
open Module Finset
open scoped Classical
lemma U3{z:Cˣ}(e:zw z=2):z=1:=by
 have a:=Ze (x:=z) (y:=1) (by rw[e];norm_num[zw])
 simpa using a
lemma ZR{z:Cˣ}(a:z^5=1):
  zw z=2∨zw z^2+zw z=1:=by
 by_cases h:z=1
 ·left;simp[h,zw];norm_num
 exact .inr (Zq (by simpa using Ca UV a) (λ e=>h (Ue e)))
lemma U4{a b:C}
  (c:a=2∨a^2+a=1)(d:b=2∨b^2+b=1)
  (q:ℚ)(f:8+6*a^2+6*a*b=q):a=2∧b=2:=by
 rcases c with rfl|c
 ·rcases d with rfl|d
  ·exact⟨rfl,rfl⟩
  exact(Zc d ((q-32)/12) (by push_cast;linear_combination f/12)).elim
 exfalso
 rcases d with rfl|d
 ·exact Zc c ((q-14)/6) (by push_cast;linear_combination f/6-c)
 have g:(b-a)*(b+a+1)=0:=by linear_combination d-c
 rcases MZ.mp g with e|e
 ·rw[Sz.mp e] at f
  exact Zc c ((20-q)/12) (by push_cast;linear_combination c-f/12)
 exact Zc c ((8-q)/6) (by push_cast;linear_combination a*e-f/6)
lemma U5{z:SV}(f:z^5=1)(n:z≠1)(q:ℚ)(g:H5 z=q)
  (c:C):(univ.filter λ i=>zw (z i)=c).card≤2:=by
 let S:=univ.filter λ i=>zw (z i)=c
 by_contra! h
 obtain⟨j,a⟩:∃j,∀i,i≠j->zw (z i)=c:=by
  have d:Sᶜ.card≤1:=by
   rw[card_compl,FF]
   change 2<S.card at h
   omega
  obtain⟨j,a⟩:=Finset.card_le_one_iff_subset_singleton.mp d
  exact⟨j,λ i b=>by
   by_contra e
   exact b (mem_singleton.mp (a (mem_compl.mpr (λ s=>e (mem_filter.mp s).2))))⟩
 have d (i):zw (z i)=c+if i=j then zw (z j)-c else 0:=by
  by_cases e:i=j
  ·rw[e,IP rfl];ring
  rw[a _ e,IN e,Az]
 have s (i):zw (z i)^2-2=c^2-2+if i=j then zw (z j)^2-c^2 else 0:=by
  by_cases e:i=j
  ·rw[e,IP rfl];ring
  rw[a _ e,IN e,Az]
 have ht:8+6*c^2+6*c*zw (z j)=q:=by
  rw[<-g,H5,Fc rfl (λ i _=>s i),Fc rfl (λ i _=>d i)]
  simp[Fd];ring
 have e (i):=ZR (show z i^5=1 by rw[<-Pa,f];rfl)
 obtain⟨i,b⟩:=EN j
 obtain⟨k,l⟩:=U4 (a i b▸e i) (e j) _ ht
 apply n
 funext i
 apply U3
 by_cases b:i=j
 ·rwa[b]
 exact(a i b).trans k
end
section
open Module Finset
open scoped Classical
variable{G:Sg Fh}{B:fO}{b:Mb IX C E8}{g:G}{z:SV}
def sY(g:G):=GM G g+GM G g⁻¹
lemma U6(d:∀i,GM G g (b i)=(zd z i:C)•b i)(n:ℕ)
  (i:IX):GM G (g^n) (b i)=(zd z i:C)^n•b i:=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[pS,Mm,Ma,d,Ms,ih,SS,PS]
lemma U7(d:∀i,GM G g (b i)=(zd z i:C)•b i)(i:IX):
  sY g (b i)=zw (z i.1)•b i:=by
 have e:GM G g⁻¹ (b i)=(zd z i:C)⁻¹•b i:=by
  apply Ie E8 (zd z i).ne_zero
  dsimp only
  rw[<-Ms,<-d,<-Ma,<-Mm,Ic,MO,
   Aa,BG (zd z i).ne_zero]
 rw[sY,lA,d,e,<-aS]
 unfold zw zd
 split<;>simp[AC]
lemma U8(f:∀i,GM G g (b i)=(zd z i:C)•b i)(c:C)
  (k:(univ.filter λ i=>zw (z i)=c).card≤2):
  Fr C (Me (sY g) c)≤4:=by
 let F:=univ.filter λ i=>zw (z i)=c
 let U:=Me (sY g) c
 let r:U→ₗ[C] (F×Bool->C):=LinearMap.pi (λ j=>(b.coord (j.1.val,j.2)).comp U.subtype)
 have l (i):(b.coord i).comp (sY g)=zw (z i.1)•b.coord i:=by
  apply b.ext
  intro j
  simp[U7 f,Fa]
  split<;>simp_all
 have d:Fi r:=by
  apply(IZ _).mpr
  intro x m
  apply Se
  apply b.repr.injective
  ext i
  change b.coord i x.val=b.coord i 0
  rw[Mz]
  by_cases d:i.1∈F
  ·exact Cf m (⟨i.1,d⟩,i.2)
  have a:=Lf (l i) x.val
  rw[Ay,Mi.mp x.property,
   Ms,La,SM,SM] at a
  exact(MZ.mp (by
   rw[sM,a,ss]:(c-zw (z i.1))*b.coord i x.val=0)).resolve_left
   (sZ.mpr λ e=>d (mem_filter.mpr ⟨mem_univ _,e.symm⟩))
 have a:=BO d
 rw[Cd,fP,Fb,C3] at a
 exact a.trans (nR 2 k)
variable[Ft G][FI (mi G B)][nO (mi G B)]
lemma U9(h:SpData G B)(f:g^5=1)(n:g≠1)(c:C):
  Fr C (Me (sY g) c)≤4:=by
 obtain⟨b,z,A,j,_,_,d⟩:=oF h g
 obtain⟨q,k⟩:=side_rational h j d
 have l:z^5=1:=by
  funext i
  apply Ue
  have a:=U6 d 5 (i,false)
  rw[f,MO,Aa] at a
  rw[Pa,Uv]
  apply si C (b.ne_zero (i,false))
  exact a.symm.trans (one_smul C _).symm
 have m:z≠1:=by
  intro e
  apply n
  apply GI G
  exact b.ext λ i=>by simp[d,zd,e]
 exact U8 d c (U5 l m _ k c)
end
section
open Module
variable{G:Sg Fh}{B:fO}{g:G}{X Y:M8}
lemma Va(h:SpData G B)(g:G):F0 B (sY g):=by
 have e (g:G) (u v):B (GM G g u) v=B u (GM G g⁻¹ v):=by
  have a:=h.iso g u (g.val.symm v)
  rw[g.val.apply_symm_apply] at a
  exact a
 intro u v
 simp only[sY,lA,mA]
 rw[e g u v,e g⁻¹ u v,II,h.alt (GM G g v) u,h.alt (GM G g⁻¹ v) u]
 ring
lemma Vb(a:mv g X=X):mv g⁻¹ X=X:=by
 calc
  _=mv g⁻¹ (mv g X):=Ca (mv g⁻¹) a.symm
  _=_:=by rw[<-H4,Ic,H3]
lemma NK(a:mv g X=X):sY g*X=X*sY g:=by
 have b:=me g X
 have c:=me g⁻¹ X
 rw[a] at b
 rw[Vb a] at c
 rw[sY,AM,ma,b,c]
lemma Jd(h:SpData G B)(x:pl B X)(a:mv g X=X):
  sY g*X=Ov X (sY g)•X:=by
 rw[<-x.pack h.alt (Va h g),<-NK a,MA,x.idem h.alt]
lemma NQ(h:SpData G B)(b:pl B X)(a:pl B Y)
  (x:mv g X=X)(y:mv g Y=Y)(c:Ov X Y≠0):
  sY g*Y=Ov X (sY g)•Y:=by
 have n:X*Y≠0:=λ e=>c (by rw[Ov,e,Mz,zero_div])
 have d:Ov X (sY g)•(X*Y)=Ov Y (sY g)•(X*Y):=by
  rw[<-Sa,<-Jd h b x,NK x,MA,Jd h a y,Mc]
 rw[Jd h a y,si C n d]
lemma NU(g:G)(X Y):mv g (X*Y)=mv g X*mv g Y:=by
 rw[show mv g Y=GM G g*Y*GM G g⁻¹ from rfl,<-MA (mv g X),
  <-MA (mv g X),me,MA (GM G g) X Y,mv]
lemma flipAt.fixed(h:SpData G B){x y:mi G B}
  (a:mv g x.val=x.val)(b:mv g y.val=y.val):
  mv g (flipAt h x y).val=(flipAt h x y).val:=by
 change mv g (PP x.val*y.val*PP x.val)=_
 have e:mv g (PP x.val)=PP x.val:=by
  rw[PP,mv,ms,mO,sM,Mc,Sa,<-Mm,
   MC,MO,show GM G g*x.val*GM G g⁻¹=x.val from a]
 rw[NU,NU,e,b]
 rfl
end
section
open Module
variable{G:Sg Fh}{B:fO}{g:G}{X Y Z T:M8}
 {x y z:mi G B}
lemma mirror_span(a:Fw B)(b:pl B X)(c:pl B Y)
  (ht:Ov X Y=1/4):
  let E:=(4/3:C)•(X+Y-X*Y-Y*X)
  IsIdempotentElem E∧tR E=4:=by
 intro E
 have d:E*X=X:=by
  unfold E
  rw[Sa,sM,sM,AM,b.idem a,b.pack a (c.alt a),
   ht,MA Y,b.idem a]
  module
 have e:E*Y=Y:=by
  unfold E
  rw[Sa,sM,sM,AM,c.idem a,c.pack a (b.alt a),
   os Y X,ht,MA X,c.idem a]
  module
 constructor
 ·change E*((4/3:C)•(X+Y-X*Y-Y*X))=E
  rw[Mc,ms,ms,ma,<-MA,<-MA,d,e]
 unfold E
 rw[Ms,MS,MS,mA,b.tr a,c.tr a,show tR (Y*X)=tR (X*Y)
  by rw[Lc],SM]
 unfold Ov at ht
 linear_combination (-16/3)*ht
lemma mf(a:Fw B)(b:pl B X)(d:pl B Y)
  (ht:Ov X Y=1/4){c:C}(e:Fr C (Me T c)≤4)
  (f:T*X=c•X)(i:T*Y=c•Y)(j:T*Z=c•Z):
  ((4/3:C)•(X+Y-X*Y-Y*X))*Z=Z:=by
 let E:=(4/3:C)•(X+Y-X*Y-Y*X)
 obtain⟨k,l⟩:=mirror_span a b d ht
 have p:=(LinearMap.isProj_range_iff_isIdempotentElem E).mpr k
 have m:Fr C (lR E)=4:=by
  have n:(Fr C (lR E):C)=4:=p.trace.symm.trans l
  exact_mod_cast n
 have o:T*E=c•E:=by
  unfold E
  rw[Mc,ms,ms,ma,<-MA,<-MA,f,i,Sa,Sa]
  module
 have r:lR E≤Me T c:=by
  rintro _ ⟨v,rfl⟩
  exact Mi.mpr (Lf o v)
 have u:=sL r (e.trans m.ge)
 exact lE λ v=>p.map_id (Z v) (show Z v∈lR E by
  rw[u]
  exact Mi.mpr (Lf j v))
variable[Ft G][FI (mi G B)][nO (mi G B)]
lemma fixed_pair(h:SpData G B)(j:g^5=1)(n:g≠1)
  (b:mv g x.val=x.val)(k:mv g y.val=y.val)(l:mv g z.val=z.val)
  (c:Ov x.val y.val=1/4)(f:Ov x.val z.val=1/4):
  z=y∨z=flipAt h x y:=by
 have i:=mf h.alt x.property.1 y.property.1 c (U9 h j n _)
  (Jd h x.property.1 b)
  (NQ h x.property.1 y.property.1 b k (by rw[c];norm_num))
  (NQ h x.property.1 z.property.1 b l (by rw[f];norm_num))
 have m:(4/3:C)•(x.val+y.val-x.val*y.val-y.val*x.val)=
   (2/3:C)•(x.val+y.val+(flipAt h x y).val):=by
  rw[flipAt.raw,c];module
 rw[m] at i
 have s:Ov y.val z.val+Ov (flipAt h x y).val z.val=5/4:=by
  have a:=Ca tR i
  rw[Sa,AM,AM,Ms,mA,mA,z.property.1.tr h.alt,SM] at a
  unfold Ov at*
  linear_combination 3/4*a-f
 have a:=nE h y z
 have d:=nE h (flipAt h x y) z
 have q:ND y z+ND (flipAt h x y) z=5:=by
  have:(ND y z:C)+ND (flipAt h x y) z=5:=by linear_combination a+d+4*s
  exact_mod_cast this
 apply Or.imp (λ e=>((nf y z).mp e).symm) (λ e=>((nf (flipAt h x y) z).mp e).symm)
 have o:=Nv y z
 have v:=Nv (flipAt h x y) z
 omega
end
section
open Module MulAction Subgroup
variable{J:Type}[Gr J]{G:Sg Fh}{B:fO}
 {x:mi G B}
lemma Vg[Ft J]{p:ℕ}[Fact p.Prime](c:Ip p J)
  (T:Type)[B7 J T][Ft T]
  (d:¬Nc J∣Nc T):
  ∃(x:T) (g:J),g^p=1∧g≠1∧g•x=x:=by
 obtain⟨x,f⟩:∃x:T,p∣Nc (BQ J x):=by
  by_contra! b
  apply d
  classical
  let:=Ff (Quotient (orbitRel J T))
  rw[nC (selfEquivSigmaOrbits J T),Nat.card_sigma]
  apply Finset.dvd_sum
  intro w _
  let x:=Qo w
  obtain⟨n,h⟩:=iC.mp (c.to_subgroup (BQ J x))
  have z:n=0:=by
   by_contra i
   exact b x (h.symm▸DS p i)
  rw[z,PZ] at h
  have a:=nC (orbitProdStabilizerEquivGroup J x)
  rw[Pd,h,mO] at a
  exact a.symm.dvd
 obtain⟨g,j⟩:=Ec p f
 obtain⟨a,b⟩:=oi.mp j
 exact⟨x,g.val,Ca Sv a,λ e=>b (Se e),g.property⟩
abbrev Vh(h:SpData G B)(ι:J→*G):
  B7 J (mi G B) where
 smul a y:=Ho h (ι a) y
 one_smul y:=Se (show mv (ι 1) y.val=y.val by rw[MO,H3])
 mul_smul a b y:=Se (show mv (ι (a*b)) y.val=mv (ι a) (mv (ι b) y.val)
  by rw[Mm,H4])
variable[Ft G][FI (mi G B)]
omit [FI (mi G B)] in
lemma Vi(h:SpData G B)(g:G)(a:mv g x.val=x.val)
  (y:mi G B):ND x (Ho h g y)=ND x y:=by
 apply NI (R:=C)
 rw[nE h,nE h]
 exact Ca ((4:C)*·) (show Ov x.val (mv g y.val)=Ov x.val y.val by
  simpa only[a] using Nk g x.val y.val)
abbrev nA(h:SpData G B)(ι:J→*G)
  (c:∀a,mv (ι a) x.val=x.val)(n):B7 J (Gg x n) where
 smul a y:=⟨Ho h (ι a) y.val,GQ.mpr ((Vi h _ (c a) _).trans (GQ.mp y.property))⟩
 one_smul y:=Se (Se (show mv (ι 1) y.val.val=y.val.val by rw[MO,H3]))
 mul_smul a b y:=Se (Se (show mv (ι (a*b)) y.val.val=mv (ι a) (mv (ι b) y.val.val)
  by rw[Mm,H4]))
lemma near_fixed(h:SpData G B)(ι:J→*G)(p:Ip 5 J)
  (b:∀a,mv (ι a) x.val=x.val){n}(c:¬5∣(Gg x n).card):
  ∃y:mi G B,ND x y=n∧∀a,mv (ι a) y.val=y.val:=by
 have:Fact (Np 5):=⟨by decide⟩
 let:=nA h ι b n
 obtain⟨y,d⟩:=p.nonempty_fixed_point_of_prime_not_dvd_card (Gg x n)
  (by rw[NC,C3];exact c)
 exact⟨y.val,GQ.mp y.property,λ a=>Ca (λ y:Gg x n=>y.val.val) (d a)⟩
end

-- A Sylow subgroup of order 25 must fix two planes of intermediate overlap.
-- It commutes with the product of the two reflections.
section
open Module MulAction Subgroup
variable{G:Sg Fh}[Ft G]{B:fO}{b:Mb IX C E8}
 [FI (mi G B)][nO (mi G B)]{P:Sylow 5 G}
lemma Vk(h:SpData G B)(x:mi G B)
  {J:Type}[Gr J](ι:J→*G)(p:Ip 5 J)
  (c:∀a,mv (ι a) x.val=x.val){g:J}(j:ι g^5=1)(n:ι g≠1):
  (Gg x 1).card % 5≤2:=by
 classical
 have:Fact (Np 5):=⟨by decide⟩
 let:=nA h ι c 1
 let U:=fixedPoints J (Gg x 1)
 have d:=p.card_modEq_card_fixedPoints (Gg x 1)
 rw[NC,C3,Nat.ModEq] at d
 suffices Nc U≤2 by rw[d];exact(Nat.mod_le _ _).trans this
 rcases isEmpty_or_nonempty U with u|k
 ·simp
 obtain⟨y⟩:=k
 let f:U->mi G B:=λ z=>z.val.val
 have m (z):mv (ι g) (f z).val=(f z).val:=
  Ca (λ w:Gg x 1=>w.val.val) (z.property g)
 have i (z):Ov x.val (f z).val=1/4:=(J9 h).mp (GQ.mp z.val.property)
 have l:Fi f:=λ _ _ e=>Se (Se e)
 have s:Sr f⊆{f y,flipAt h x (f y)}:=by
  rintro _ ⟨z,rfl⟩
  exact fixed_pair h j n (c g) (m y) (m z) (i y) (i z)
 rw[<-Bm l]
 exact(Sn s).trans ((Ak _ _).trans (by simp))
lemma fix_planes(h:SpData G B)(d:pairedB B b)(j:Nc P=25):
  ∃x y:mi G B,(Ov x.val y.val=1/4∨Ov x.val y.val=1/2)∧
   ∀a:P,mv a.val x.val=x.val∧mv a.val y.val=y.val:=by
 have:Fact (Np 5):=⟨by decide⟩
 let:=Vh h P.toSubgroup.subtype
 have k:¬5∣Nc (mi G B):=by
  rw[NC]
  intro c
  obtain⟨x,g,l,m,f⟩:=Vg P.isPGroup' (mi G B) (by
   rw[j,NC]
   exact near_residue h (CA _) d)
  let K:=BQ P x
  let ι:=P.toSubgroup.subtype.comp K.subtype
  have o:=Vk h x ι (P.isPGroup'.to_subgroup K)
   (λ a=>Ca Sv a.property) (g:=⟨g,f⟩)
   (Ca Sv l) (λ e=>m (Se e))
  obtain⟨p,r⟩:=near_count h d x
  omega
 obtain⟨x,f⟩:=P.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card (mi G B) k
 have u (a:P):mv a.val x.val=x.val:=Ca Sv (f a)
 have v (n):=near_fixed h P.toSubgroup.subtype P.isPGroup' u (n:=n)
 by_cases e:5∣(Gg x 1).card
 ·obtain⟨y,i,c⟩:=v (n:=2) (by have:=(near_count h d x).2;omega)
  exact⟨x,y,.inr ((nT h).mp i),λ a=>⟨u a,c a⟩⟩
 obtain⟨y,i,c⟩:=v 1 e
 exact⟨x,y,.inl ((J9 h).mp i),λ a=>⟨u a,c a⟩⟩
end

-- Adjoin that product and the central involution to the Sylow subgroup.
-- Use determinant estimates simultaneously for this abelian group and
-- its squares, halving even relation rows. The two lower bounds conflict.
section
open Matrix Subgroup
variable{A:Sg SV}[Ft A]
omit [Ft A] in
lemma Vm{v:Zv}(a:v∈rE A):
  ∃(u:Zv) (k:ℤ),k≠0∧v=k•u∧Sq v+Sq u≤20∧
   ∀z∈sqGroup A,FY z u=1:=by
 by_cases h:∃i,Ob (v i)
 ·obtain⟨i,c⟩:=h
  refine⟨v,1,Oz,(one_smul _ _).symm,?_,λ z b=>a.2.2 z (G2 A b)⟩
  linarith[MY a.1 a.2.1 c]
 push Not at h
 obtain⟨u,rfl,d⟩:=JX a.1 h
 refine⟨u,2,by decide,by simp[Ts],?_,?_⟩
 ·have e:Sq (u+u)=4*Sq u:=by
   rw[Sq,Sq,FS]
   exact Fc rfl λ i _=>by simp;ring
  linarith[(tS d).1]
 rintro _ ⟨z,b,rfl⟩
 change FY (z^2) u=1
 rw[es,a.2.2 _ b]
lemma sq_stop(h:rig4 A)(o:150≤Nc A)(r:50≤Nc (sqGroup A))
  (ht:200≤Nc A∨75≤Nc (sqGroup A)):False:=by
 obtain⟨M,m,v⟩:=JA (rE A) h
 choose u k B f q t using λ i=>Vm (v i)
 let N:BY (Fin 4) (Fin 4) ℤ:=Matrix.of u
 have w:N.det≠0:=by
  have n:M=diagonal k*N:=by
   ext i j
   rw[diagonal_mul]
   exact Cf (f i) j
  rw[n,det_mul] at m
  exact Rm m
 have g:=I5 (Sf (A:Set SV)) M m (λ i=>(v i).2.2)
 have l:=I5 (show(sqGroup A:Set SV).Finite from I6 A) N w t
 rw[<-NE] at g l
 have D:∑i,Sq (M.row i)+∑i,Sq (N.row i)≤80:=by
  rw[<-Fd]
  exact(Ap (s:=Fu) λ i _=>q i).trans (by norm_num)
 have p (L:BY (Fin 4) (Fin 4) ℤ):0≤∑i,Sq (L.row i):=by unfold Sq;positivity
 have e (x c:ℝ) (a b:ℕ) (d:(a:ℝ)≤(x/4)^2) (n:0≤x)
   (f:(c:ℝ)^2<b) (y:b≤a):4*c<x:=by
  by_contra! h
  have z:(x/4)^2≤(c:ℝ)^2:=Pl (by positivity) (by linarith) _
  exact f.not_ge ((Nat.cast_le.mpr y).trans (d.trans z))
 rcases ht with d|d
 ·linarith[e _ 14 _ _ g (p M) (by norm_num:(14:ℝ)^2<(↑(200:ℕ):ℝ)) d,
   e _ 6 _ _ l (p N) (by norm_num:(6:ℝ)^2<(↑(50:ℕ):ℝ)) r]
 linarith[e _ 12 _ _ g (p M) (by norm_num:(12:ℝ)^2<(↑(150:ℕ):ℝ)) o,
   e _ 8 _ _ l (p N) (by norm_num:(8:ℝ)^2<(↑(75:ℕ):ℝ)) d]
end
section
open Module Subgroup
variable{A:Sg SV}[Ft A]{z:SV}{B:fO}
 {b:Mb IX C E8}{X Y:M8}
lemma Vn(d:Fw B)(x:pl B X)(y:pl B Y)
  (ht:Ov X Y=1/4∨Ov X Y=1/2)
  (f:∀i,(PP X*PP Y) (b i)=(zd z i:C)•b i):
  z^2≠1∧z^2≠zm∧((z^2)^3=1∨(z^2)^2=1):=by
 have e:=de d x y f
 have c:=ft f
 rw[dt d x y] at c
 have m (i):zw (z i)*(z i:C)=(z i:C)^2+1:=by unfold zw;field_simp
 refine⟨?_,?_,?_⟩
 ·intro h
  have u (i):zw (z i)=2:=by
   rcases sv h i with a|a
   ·norm_num[a,zw]
   have:=e i
   rcases ht with ht|ht<;>norm_num[a,zw,ht] at this
  rcases ht with ht|ht<;>norm_num[u,ht] at c
 ·intro h
  have u (i):zw (z i)=0:=by
   apply mC (z i).ne_zero
   rw[zero_mul,m,<-Uv,<-Pa,h]
   norm_num[zm]
  rcases ht with ht|ht<;>norm_num[u,ht] at c
 rcases ht with ht|ht
 ·left
  rw[<-Pm,show 2*3=3*2 from rfl,Pm]
  suffices z^3=1 by rw[this,Op]
  funext i
  rw[Pa,CJ]
  rcases e i with h|h
  ·rw[h,Op]
  apply Ue
  have a:=m i
  rw[h,ht] at a
  rw[Uv,Uo]
  linear_combination (1-(z i:C))*a
 right
 funext i
 rw[Pa,Pa,CJ]
 rcases e i with h|h
 ·simp[h]
 apply Ue
 have a:=m i
 rw[h,ht] at a
 simp only[Uv,Uo]
 linear_combination (1-(z i:C)^2)*a
lemma NW{p:ℕ}[Fact p.Prime](a:z∈A)
  (n:z^2≠1)(e:(z^2)^p=1):p∣Nc (sqGroup A):=by
 have:Ft (sqGroup A):=I6 A
 let x:sqGroup A:=⟨_,G4 a⟩
 have c:OO x=p:=oi.mpr
  ⟨Se e,λ h=>n (Ca Sv h)⟩
 exact c▸Oc x
end
section
open Module Subgroup
variable{A:Sg SV}[Ft A]{z:SV}
omit [Ft A] in
lemma Vo(m:zm∈A)(d:z∈A)
  (f:z^2≠1)(g:z^2≠zm)(i:(z^2)^2=1):
  4≤(fl A).ncard:=by
 obtain⟨s,a⟩:=I9 i
 have b:s≠∅:=λ e=>f (a.symm.trans (e▸H1))
 have c:s≠Fu:=λ e=>g (a.symm.trans (e▸su))
 have j:∀s:Fl,s≠∅->s≠Fu->
   (∅:Fl)≠Fu∧∅≠s∧∅≠sᶜ∧Fu≠s∧
    Fu≠sᶜ∧s≠sᶜ:=by decide
 apply(DR (Sf _)).mpr
 refine⟨∅,Fu,s,sᶜ,?_,?_,?_,?_,j s b c⟩
 ·exact show ZZ ∅∈A by rw[H1];exact A.one_mem
 ·exact show ZZ Fu∈A by rwa[su]
 ·exact show ZZ s∈A by rw[a];exact A.pow_mem d 2
 exact show ZZ sᶜ∈A by rw[J0,a];exact A.mul_mem m (A.pow_mem d 2)
lemma Vp(h:rig4 A)(m:zm∈A)(j:25∣Nc (sqGroup A))
  (b:z∈A)(c:z^2≠1)(f:z^2≠zm)(g:(z^2)^3=1∨(z^2)^2=1):
  False:=by
 have:Ft (sqGroup A):=I6 A
 have p:=NP (α:=sqGroup A)
 rcases g with e|e
 ·have i:=NW b c e
  have a:75≤Nc (sqGroup A):=by omega
  have l:2≤(fl A).ncard:=by
   rw[<-Sp (by decide:(∅:Fl)≠Fu)]
   refine Sn ?_ (Sf _)
   rintro s (rfl|d)
   ·exact show ZZ ∅∈A by rw[H1];exact A.one_mem
   rw[If] at d
   exact show ZZ s∈A by rwa[d,su]
  exact sq_stop h ((Nm l a).trans_eq (Go A)) (by omega) (.inr a)
 have i:=NW b c e
 have a:50≤Nc (sqGroup A):=by omega
 have l:=(Nm (Vo m b c f e) a).trans_eq (Go A)
 exact sq_stop h (by omega) a (.inl l)
lemma Vq{J P:Type}[Gr J][Gr P](p:Nc P=25)
  {ι:P→*J}(i:Fi ι){f:J→*SV}(a:Fi f):
  25∣Nc (sqGroup f.range):=by
 have s (x:P):(f.comp ι) x∈sqGroup f.range:=by
  have b:x^25=1:=by rw[<-p];exact Po
  have c:=G4 (A:=f.range) (x:=f (ι (x^13))) ⟨_,rfl⟩
  rwa[<-Mp,<-Mp,<-Pm,show 13*2=25+1 from rfl,pS,b,Om] at c
 rw[<-p]
 exact card_dvd_of_injective ((f.comp ι).codRestrict _ s)
  (λ _ _ e=>i (a (Ca Sv e)))
end
section
open Module Subgroup
variable{G:Sg Fh}[Ft G]{B:fO}
lemma sq_close(h:SpData G B){P:Sylow 5 G}(l:Nc P=25)
  (x y:mi G B)(ht:Ov x.val y.val=1/4∨Ov x.val y.val=1/2)
  (e:∀a:P,mv a.val x.val=x.val∧mv a.val y.val=y.val):False:=by
 have:Fact (Np 5):=⟨by decide⟩
 have L:Ce P.toSubgroup:=
  IsPGroup.isMulCommutative_of_card_eq_prime_sq (p:=5) l
 obtain⟨u,m⟩:=x.property.2
 obtain⟨v,n⟩:=y.property.2
 let k:G:=⟨LN C,h.minus⟩
 have g (a:G):a*k=k*a:=Se (Et λ w=>a.val.map_neg w)
 have o {a r:G} {X:M8} (j:GM G r=PP X) (c:mv a X=X):a*r=r*a:=by
  have e:=me a X
  rw[c] at e
  apply GI G
  rw[Mm,Mm,j,PP,ms,sM,mO,Om,Mc,Sa,e]
 have t (a:G) (c:a∈P):a*(u*v)=u*v*a:=by
  rw[<-MA,o m (e ⟨a,c⟩).1,MA,o n (e ⟨a,c⟩).2,MA]
 let J:=closure (insert k (insert (u*v) (P:Set G)))
 have M:Ce J:=by
  apply isMulCommutative_closure
  rintro a (rfl|rfl|c) d (rfl|rfl|f)
  ·rfl
  ·exact(g _).symm
  ·exact(g _).symm
  ·exact g _
  ·rfl
  ·exact(t _ f).symm
  ·exact g _
  ·exact t _ c
  exact sC (s:=P.toSubgroup) c f
 obtain⟨b,z,N,A,f,j⟩:=pair_diag h J.subtype J.subtype_injective (λ a d=>
  Se (sC a.property d.property))
 have:Ft z.range:=fS _ z.rangeRestrict_surjective
 have D:P.toSubgroup≤J:=λ _ c=>subset_closure (.inr (.inr c))
 have E:=Vq l (inclusion_injective D) A
 let r:J:=⟨k,subset_closure (.inl rfl)⟩
 have F:zm∈z.range:=⟨r,Ja (T:=(GM G).comp J.subtype) (b:=b) (z:=z)
  f (λ i=>(nS C _).symm)⟩
 let a:J:=⟨u*v,subset_closure (.inr (.inl rfl))⟩
 have q:∀i,(PP x.val*PP y.val) (b i)=(zd (z a) i:C)•b i:=by
  rw[<-m,<-n,<-Mm];exact f a
 obtain⟨H,I,K⟩:=Vn h.alt x.property.1 y.property.1 ht q
 exact Vp j F E ⟨a,rfl⟩ H I K
lemma sp_stop(h:SpData G B):False:=by
 have:Fact (Np 5):=⟨by decide⟩
 obtain⟨b,i,a,s,c|c⟩:=frame_cases h
 ·let P:Sylow 5 G:=CA _
  have e:Nc P=25:=by
   rw[P.card_eq_multiplicity]
   have d:=syl_frame_odd (p:=5) (b:=2) (k:=0) h (by decide) (by decide) (by decide)
   have g:=(Nf (by decide:Np 5)
    NP.ne').mp (show 5^2∣Nc G from c)
   rw[show(Nc G).factorization 5=2 by omega];decide
  let:FI (mi G B):=mF.fintype
  have:nO (mi G B):=⟨⟨_,bM a i s⟩⟩
  obtain⟨x,y,ht,f⟩:=fix_planes h a e
  exact sq_close h e x y ht f
 exact no_quarter h a s c
end
end OMA.MO469940
end

open OMA.MO469940 OMA.S_mo_469940 Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_469940.main := by
  refine ⟨attained, ?_⟩
  rintro _ ⟨G,hg,hpr,⟨a,b,c,he⟩,rfl⟩
  have ho : smooth235 (Nat.card G) := ⟨a,b,c,he.dvd⟩
  have hd := smooth_dvd ho (center G).index_dvd_card
  by_contra! h
  have hu := large_unbroken (d:=4) (M:=51840) (.inr rfl) (by decide : 60*51840 ≤ 3317760)
    degree_four hpr hd h
  have : Nontrivial (Proj G) := Finite.one_lt_card_iff_nontrivial.mp
    (show 1 < (center G).index by omega)
  obtain ⟨N,hm⟩ := some_min (D := Proj G)
  have hn := unbroken_lift (to_ir hpr) hu hm
  by_cases ha : ∀ a b : N, a*b=b*a
  · exact h.not_ge (ab_upper hpr (smooth_seven ho) hm hn ha)
  have hc := perfect_cent (to_ir hpr) hn (perfect_min hm ha)
  have hl : wLie G 2 ≠ ⊥ :=
    fun e => h.not_ge (tight_eight (to_ir hpr) hm hc (tight_of_bot e) hd)
  have hs : Large G := ⟨to_ir hpr,hu,h,ho,N,hm,hc,hn,perfect_min hm ha⟩
  obtain ⟨H,hH,B,hB⟩ := sympl_large hs hl
  exact sp_stop hB
