import FormalConjectures.OptimizationConstants.«7b»
import Mathlib
open _root_ renaming AbsoluteValue->As,AddCommGroup->AC,AddMemClass.add_mem->Ad,AddMonoidHom.mulLeft->AM,AddSubgroup->Au,AddSubgroup.map_map->Ao,AddSubgroup.mem_sup->Ar,AddSubgroup.relIndex_map_map_of_injective->Ap,AlgHom.toRingHom_eq_coe->AH,Algebra->Ag,Algebra.FormallyEtale.of_isLocalization->AF,Algebra.algebraMap->Al,Algebra.smul_def->Ae,AnalyticAt->Aa,AnalyticOnNhd->An,And.intro->Ai,Bool->Bo,Bool.and_eq_true_iff->Ba,Bool.false->Bl,Bool.false_eq_true->Bf,Bool.true->Bt,CharZero->Ch,CommRing->Cm,Constant7b.C7b->Cs,ContDiff->CD,ContDiffAt->Cn,Continuous->Ct,ContinuousAt->Co,ContinuousAt.div->Cu,ContinuousOn->Ci,Decidable.decide->Dc,DecidableEq->Dd,Derivation.leibniz->Dv,Derivation.map_one_eq_zero->Da,DiffContOnCl->Df,Differentiable->Di,DifferentiableAt->De,DifferentiableOn->Dn,Differential->Dr,Differential.implicitDeriv->Dl,DifferentialAlgebra->Dt,Dvd.dvd.mul_right->Dm,Equiv.Perm.sign->Ev,Equiv.neg->Ei,EuclideanSpace->Eu,EuclideanSpace.basisFun->Ec,EuclideanSpace.norm_eq->El,Field->Fe,Filter.Eventually.of_forall->FE,Fin->Fi,Fin.addCases->Fd,Fin.addCases_left->FC,Fin.addCases_right->Fg,Fin.cast->Fc,Fin.ext->Fx,Fin.ofNat->Fo,Fin.prod_univ_succ->Fr,Fin.snoc->fo,Fin.sum_univ_add->Fm,Fin.sum_univ_eq_sum_range->Fu,Fin.sum_univ_two->Fw,Fin.tail->Fa,Fin.tail_def->ft,Fin.val_inj->Fv,Finite->Ft,Finite.le_ciSup_of_le->Fl,FiniteDimensional->FD,Finset->Fn,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk->Fs,Fintype.card->Fy,Fintype.card_coe->fy,Fintype.card_fin->Fp,Fintype.ofFinite->Ff,Fintype.prod_equiv->Fq,Fintype.sum_equiv->fq,HasDerivAt->Ha,HasProd->HP,HasProdLocallyUniformlyOn->Hr,HasSumLocallyUniformly->HS,Height.logHeight->He,Ideal.absNorm_eq_index->Il,Ideal.mem_span_pair->I3,Ideal.mem_span_singleton'->I4,Ideal.span->Ia,Infinite->I2,Inner.inner->Ii,InnerProductSpace->IP,InnerProductSpace.gramSchmidtOrthonormalBasis->Ie,InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular->Ip,IntermediateField->It,IntervalIntegrable->Iv,Irreducible->Ir,IsAlgClosed.splits->IA,IsFractionRing.injective->IF,IsNonarchimedean->Ih,KaehlerDifferential.D->Ke,KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale->Ka,LinearIndependent->Ln,LinearIndependent.pair_iff->Li,LinearMap.ker->La,Matrix->Mt,Matrix.det_apply->My,Matrix.of->Mx,Matrix.of_apply->Mp,Matrix.vandermonde->Mr,Max.max->Ma,MeasureTheory.MeasureSpace.volume->Me,Min.min->Mi,Module.Basis->Md,Module.Finite->MF,Module.Free->M0,Module.finrank->Mo,Module.finrank_fintype_fun_eq_card->Mk,Module.finrank_pos->Mf,Monotone->Mn,MulZeroClass.mul_zero->Mu,MulZeroClass.zero_mul->Ml,Multiset.map_map->Ms,Multiset.toFinset_card_le->Mc,NeZero->NZ,NegMemClass.neg_mem->Ng,NonnegHomClass.apply_nonneg->No,NormedAddCommGroup->Nd,NumberField->Nb,NumberField.FinitePlace->Nu,NumberField.FinitePlace.add_le->Ni,NumberField.FinitePlace.coe_apply->Nt,NumberField.FinitePlace.hasFiniteMulSupport->Nl,NumberField.InfinitePlace->Nm,NumberField.InfinitePlace.mk->Nf,NumberField.InfinitePlace.mult->NI,NumberField.InfinitePlace.norm_embedding_eq->Nr,NumberField.InfinitePlace.sum_mult_eq->Nn,NumberField.absNorm_mul_finprod_finitePlace_eq_one->Na,NumberField.mulHeight_eq->NH,NumberField.prod_abs_eq_one->Np,OfNat.ofNat_ne_zero->Of,Option.elim'->Ot,Or.inl->Oi,Or.inr->On,OrderDual.toDual->Od,OrthonormalBasis->Oh,OrthonormalBasis.det_to_matrix_orthonormalBasis->Oo,PeriodPair->Pe,PeriodPair.hasSumLocallyUniformly_aux->pP,PeriodPair.mem_lattice->PP,PeriodPair.weierstrassP_neg->bg,Polynomial->Po,Polynomial.Bivariate.swap->Pm,Polynomial.C->Pl,Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast->dK,Polynomial.IsRoot->pI,Polynomial.X->Py,Polynomial.X_ne_zero->bX,Polynomial.aeval->Pa,Polynomial.coeff_eq_zero_of_natDegree_lt->Pz,Polynomial.coeff_monomial->P3,Polynomial.coeff_mul_X_pow'->bZ,Polynomial.coeff_natDegree->P8,Polynomial.coeff_zero->P4,Polynomial.degree_add_le->b1,Polynomial.degree_eq_natDegree->PO,Polynomial.degree_le_of_natDegree_le->P9,Polynomial.eq_C_of_natDegree_eq_zero->PV,Polynomial.eval_map->PA,Polynomial.eval_mul->PE,Polynomial.eval₂RingHom->Pn,Polynomial.eval₂_C->PF,Polynomial.eval₂_monomial->PG,Polynomial.eval₂_mul->PW,Polynomial.eval₂_pow->PY,Polynomial.ext->PL,Polynomial.finsetSum_coeff->PN,Polynomial.induction_on'->PM,Polynomial.leadingCoeff_map_of_injective->PU,Polynomial.leadingCoeff_ne_zero->Pg,Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots->b6,Polynomial.mahlerMeasure_mul->pM,Polynomial.map_map->Pp,Polynomial.map_mul->PZ,Polynomial.mem_roots->aY,Polynomial.monomial->py,Polynomial.natDegree_le_iff_coeff_eq_zero->Pq,Polynomial.natDegree_le_of_dvd->b2,Polynomial.natDegree_map_eq_of_injective->Pj,Polynomial.natDegree_map_le->pD,Polynomial.natDegree_mul->Pk,Polynomial.natDegree_mul_X_pow->b3,Polynomial.natDegree_mul_le->PQ,Polynomial.natDegree_sum_le_of_forall_le->bY,Polynomial.one_le_mahlerMeasure_of_ne_zero->Ph,Polynomial.resultant->PH,Polynomial.resultant_map_map->PI,Polynomial.sylvester->PJ,PowerBasis->PK,PowerSeries->pS,PowerSeries.C->Pw,PowerSeries.HasSubst.of_constantCoeff_zero'->pH,PowerSeries.X->PS,PowerSeries.X_pow_dvd_iff->PX,PowerSeries.algebraMap_apply->dL,PowerSeries.coe_substAlgHom->Pb,PowerSeries.coeff->Pr,PowerSeries.coeff_C_mul->pC,PowerSeries.coeff_derivative->Pv,PowerSeries.coeff_map->Pf,PowerSeries.coeff_mul->P2,PowerSeries.coeff_succ_X_mul->pX,PowerSeries.coeff_zero_eq_constantCoeff->PC,PowerSeries.coeff_zero_eq_constantCoeff_apply->Pc,PowerSeries.constantCoeff->Ps,PowerSeries.derivative->Pd,PowerSeries.isUnit_iff_constantCoeff->pU,PowerSeries.map->P1,PowerSeries.mk->bz,PowerSeries.order_eq_top->bA,PowerSeries.order_mul->P5,PowerSeries.order_zero_of_unit->bB,PowerSeries.subst->Pu,PowerSeries.substAlgHom->Pt,Prod.ext->Px,Prod.fst->P6,Prod.snd->P7,RingHom.ext->Ri,RingHom.map_det->Rn,Set->Se,Squarefree->Sr,Submodule.smul_mem->Sl,Submodule.span->Su,Submodule.span_le->So,Submodule.subset_span->Sm,Submodule.sum_mem->Sd,Subsingleton.elim->Ss,Subtype.ext->Sb,Subtype.val_injective->St,Summable->Sa,Tuple.monotone_sort->Tu,Tuple.sort->Tp,Unit->Un,WeierstrassCurve.Affine->Wa,WeierstrassCurve.Affine.CoordinateRing.degree_norm_smul_basis->Wr,WeierstrassCurve.Affine.CoordinateRing.exists_smul_basis_eq->Wt,WeierstrassCurve.Affine.CoordinateRing.mk->Ws,WeierstrassCurve.Affine.polynomial->WC,WithLp.toLp->Wi,ZLattice.summable_norm_rpow->ZL,abs_le->a0,abs_mul->a5,abs_nonneg->ag,abs_of_nonneg->a4,abs_of_pos->ao,abs_sub_round->aD,absurd->a3,add_assoc->aP,add_comm->a9,add_le_add->a1,add_le_add_right->aW,add_mul->a6,add_neg_cancel->aQ,add_neg_cancel_right->bK,add_nonneg->aC,add_sub_cancel_right->bL,add_zero->a2,algebraMap.coe_deriv->dJ,analyticAt_const->ay,analyticOnNhd_const->aO,ciSup_le->cS,closure_ball->cy,congrArg->cA,congrArg₂->cj,congrFun->cF,contDiff_const->cw,contDiff_id->cD,continuousAt_const->c2,continuousAt_dslope_same->cL,continuousAt_id->cd,continuousOn_const->cO,continuous_const->cG,continuous_sub_right->dM,decide_eq_true_eq->d6,deriv->di,differentiableAt_id->db,differentiableWithinAt_const->dW,differentiable_const->dt,differentiable_id->da,dist_zero_right->dh,div_eq_iff->d3,div_eq_mul_inv->dq,div_le_div_iff₀->dA,div_le_div_of_nonneg_right->dd,div_le_iff₀->df,div_le_one->d1,div_lt_iff₀->d0,div_lt_one->dj,div_mul_cancel₀->d4,div_mul_eq_div_div->d9,div_mul_eq_mul_div->dm,div_neg->d8,div_nonneg->dg,div_pos->ds,div_pow->dw,div_self->d5,dslope->d2,dvd_mul_right->d7,eq_div_iff->e8,eq_neg_of_add_eq_zero_left->ej,eq_or_lt_of_le->ef,eventually_nhdsWithin_iff->eh,eventually_nhdsWithin_of_forall->eW,exists_eq_ciSup_of_finite->ec,finProdFinEquiv->fi,finprod_le_finprod->fe,finprod_mul_distrib->fm,finprod_nonneg->fp,finprod_pow->fw,funext->fu,half_pos->h9,hasDerivAt_const->h8,hasDerivAt_id->h5,hasDerivAt_id'->h7,if_neg->ig,if_pos->i2,inner_smul_right->iS,integral_pow->iF,intervalIntegrable_const->ib,inv_anti₀->iB,inv_le_of_inv_le₀->iQ,inv_mul_cancel₀->iP,inv_neg->i4,inv_nonneg->iv,isOpen_univ->ip,isUnit_iff_ne_zero->iz,isUnit_one->iU,ite_false->ia,ite_true->i1,iteratedDeriv->ie,iteratedDeriv_const_mul_field->iD,iteratedDeriv_fun_mul->i5,iteratedDeriv_fun_pow_zero->iw,iteratedDeriv_fun_sub->iE,iteratedDeriv_fun_sum->i9,iteratedDeriv_succ->iC,iteratedDeriv_succ'->iR,le_abs_self->lN,le_antisymm->lS,le_div_iff₀->ld,le_max_left->la,le_max_right->lh,le_mul_of_one_le_left->l9,le_mul_of_one_le_right->lk,le_of_mul_le_mul_right->lP,le_of_not_ge->lR,le_of_pow_le_pow_left₀->lO,le_rfl->lr,le_sup_left->lF,le_trans->l8,logDeriv->lD,lt_div_iff₀->lq,lt_irrefl->lJ,lt_of_le_of_lt->lE,lt_of_le_of_ne->lU,lt_of_lt_of_le->l6,lt_of_mul_lt_mul_left->lH,map_add->m7,map_div₀->aj,map_intCast->mO,map_mul->ma,map_natCast->aw,map_ne_zero->aT,map_neg->mj,map_ofNat->mN,map_one->m6,map_pow->m3,map_sub->mb,map_sum->mM,map_zero->m8,max_def->aH,max_eq_left->mW,max_eq_right->mH,max_le->mL,max_le_iff->bx,max_le_max->aI,measurableSet_Icc->bw,measurableSet_Ioo->mS,min_le_left->mF,min_le_right->mv,mul_add->mA,mul_assoc->m1,mul_comm->mc,mul_div_assoc->my,mul_div_cancel_left₀->bO,mul_div_cancel_right₀->bP,mul_div_mul_left->aS,mul_eq_zero->mq,mul_inv_cancel₀->aR,mul_le_mul->m0,mul_le_mul_of_nonneg_left->me,mul_le_mul_of_nonneg_right->mg,mul_le_mul_of_nonpos_left->bW,mul_left_cancel₀->aB,mul_left_comm->mZ,mul_lt_mul_of_pos_left->mJ,mul_max_of_nonneg->aX,mul_mul_mul_comm->bJ,mul_ne_zero->mz,mul_neg->aE,mul_neg_of_pos_of_neg->bU,mul_nonneg->mo,mul_one->m5,mul_pos->m4,mul_pow->mw,mul_right_cancel₀->mQ,mul_sub->mR,neg_le_abs->ny,neg_le_neg->nx,neg_mul->n5,neg_one_mul->n9,nhdsWithin_le_nhds->nh,norm_add_le->n3,norm_div->ni,norm_inner_le_norm->nk,norm_mul->n0,norm_neg->ng,norm_nonneg->nm,norm_pos_iff->nw,norm_pow->np,norm_prod->n2,norm_sub_le->n4,norm_sub_norm_le->nH,norm_sub_rev->nv,norm_sum_le->n6,norm_zero->n7,not_false_eq_true->n8,nsmulAddMonoidHom->nA,nsmul_eq_mul->nq,of_decide_eq_true->od,one_div->oi,one_div_le_one_div_of_le->ov,one_le_mul_of_one_le_of_one_le->om,one_le_pow₀->oo,one_mul->oe,one_ne_zero->o0,one_pow->ow,pow_add->pa,pow_le_one₀->pF,pow_le_pow_left₀->po,pow_le_pow_right₀->pl,pow_lt_one₀->px,pow_lt_pow_left₀->pO,pow_mul->p9,pow_ne_zero->pe,pow_nonneg->pw,pow_pos->p5,pow_succ->pc,pow_two->p6,reduceIte->rd,rfl->rf,round->r0,self_mem_nhdsWithin->sW,smul_eq_mul->s7,sq_le_sq->sH,sq_nonneg->se,sq_pos_of_ne_zero->bV,sq_pos_of_pos->sj,starRingEnd->sR,sub_add_cancel->sN,sub_eq_add_neg->sE,sub_eq_zero->s5,sub_le_iff_le_add->bT,sub_le_sub_right->aV,sub_mem->sF,sub_mul->sX,sub_ne_zero->sD,sub_nonneg->sg,sub_pos->sG,sub_self->s8,sub_zero->s4,tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within->td,tendsto_nhds_unique->ti,tsum_neg->tg,two_mul->tw,two_ne_zero->te,zero_add->ze,zero_le_one->zo,zero_lt_one->zl,zero_pow->zw,zero_sub->zu,zsmul_eq_mul->zs,Continuous.intervalIntegrable->iL,ContinuousOn.intervalIntegrable->iW,DifferentiableAt.div->dS,ENNReal.ofReal->o1,MeasureTheory.Measure.prod_prod->pR
open Complex renaming I_im->Im,I_ne_zero->Iz,I_re->I0,I_sq->Iq,abs_re_le_norm->bc,add_im->a7,add_re->a8,betaIntegral->b7,conj_I->cI,conj_eq_iff_re->dB,conj_ofReal->cB,conj_tsum->b5,differentiableOn_update_limUnder_of_bddAbove->dO,exp->e6,exp_add->ed,exp_ne_zero->e7,exp_zero->ew,ext->et,im->i6,intCast_im->iG,intCast_re->iH,inv_I->iJ,log->l3,logTaylor->lT,mem_reProdIm->aq,mem_slitPlane_iff->aF,mul_im->mB,mul_re->mE,normSq_apply->nS,normSq_eq_norm_sq->nG,norm_conj->nj,norm_exp->nB,norm_intCast->nt,norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le->nF,norm_le_of_forall_mem_frontier_norm_le->nE,norm_natCast->nC,norm_real->na,ofReal->o4,ofRealHom->oH,ofReal_cpow->oc,ofReal_im->oa,ofReal_ne_zero->oz,ofReal_re->oR,ofReal_sub->o5,rank_real_complex->rk,re->r2,re_sum->r7,real_smul->rl,sq_norm->sx,sub_im->sS,sub_re->sT,zero_im->zi,zero_re->z0
open Filter renaming Tendsto->Te,eventually_atTop->eT,eventually_of_mem->eD,univ_mem->um
open Finset renaming Icc->Ic,card_erase_of_mem->cP,card_image_of_injOn->dC,card_image_of_injective->dD,card_le_card->cC,card_le_univ->dE,card_pos->c5,card_univ->c4,erase_subset->eC,induction_on->i7,lcm_eq_zero_iff->lY,mem_Icc->mI,mem_erase->mC,mem_filter->mi,mem_image->mT,mem_insert_of_mem->mG,mem_insert_self->mU,mem_product->m9,mem_range->mr,mem_univ->mK,mul_sum->m2,one_le_prod->o3,prod_comm->pL,prod_congr->pj,prod_const->p7,prod_div_distrib->pE,prod_dvd_prod_of_dvd->pJ,prod_erase_mul->pK,prod_le_prod->p3,prod_mul_distrib->pd,prod_ne_zero_iff->pN,prod_nonneg->p4,prod_pos->pv,prod_pow->p8,prod_pow_eq_pow_sum->pq,range->ra,range_zero->r5,single_le_sum->bR,smul_sum->bH,subset_univ->bo,sum_add_distrib->sw,sum_congr->s9,sum_const->sh,sum_div->sy,sum_empty->sU,sum_eq_single->sK,sum_eq_zero->sL,sum_insert->bG,sum_le_sum->sm,sum_le_sum_of_subset_of_nonneg->aU,sum_mul->sV,sum_neg_distrib->sC,sum_nonneg->sv,sum_range_succ->sB,sum_range_succ'->sP,sum_sub_distrib->sM,univ->ui
open Function renaming HasFiniteMulSupport->Hs,Injective->Ij,comp_apply->cH,comp_def->cq,mem_mulSupport->bQ,update_of_ne->ud
open Int renaming castRingHom->cR,cast_add->cQ,cast_eq_zero->cY,cast_injective->cE,cast_mul->cK,cast_natCast->cT,cast_ofNat->dF,cast_one->cU,cast_pow->b4,cast_sub->cV,cast_zero->cW,coe_castRingHom->cZ,natAbs_pos->nD,one_le_abs->ob,toNat_of_nonneg->tN,units_eq_one_or->ue
open MeasureTheory renaming IntegrableOn->Ig,integral_Icc_eq_integral_Ioc->iV,integral_Ioc_eq_integral_Ioo->iI,integral_indicator->iK
open Metric renaming ball->b0,ball_subset_ball->dN,closedBall_subset_ball->dP,isBounded_ball->iZ,isOpen_ball->iO,mem_ball->aJ,mem_ball_self->bC,mem_closedBall->aK,mem_nhds_iff->dQ,mem_sphere->bD,sphere->dR
open Nat renaming add_sub_of_le->bE,cast_add->c8,cast_le->c6,cast_lt->bq,cast_mul->c7,cast_natAbs->cJ,cast_ne_zero->cz,cast_nonneg->c0,cast_ofNat->cN,cast_one->c9,cast_pos->c3,cast_prod->bI,cast_sub->cX,cast_zero->cb,ceil_lt_add_one->bS,factorial_ne_zero->fa,floor_le->fl,le_ceil->lL,le_induction->dG,le_mul_self->lW,le_of_lt_succ->lf,le_of_not_gt->lK,lt_floor_add_one->lM,lt_succ_iff->lG,lt_succ_of_le->lX,lt_succ_self->lz,mod_eq_of_lt->mP,mul_add->mX,mul_assoc->aL,mul_comm->aM,mul_le_mul_left->mD,mul_le_mul_right->aN,mul_one->mY,one_le_iff_ne_zero->o2,pos_of_ne_zero->pz,reduceAdd->rA,strong_induction_on->dH,sub_add_cancel->sY,sub_le->sA,succ_le_of_lt->bF,succ_pos->sZ,zero_le->z3
open Real renaming Gamma->Ga,Gamma_add_one->Gm,Gamma_one->Gn,Gamma_one_half_eq->Go,Gamma_pos_of_pos->Gp,add_one_le_exp->aZ,arcsin->ah,arcsin_le_pi_div_two->b9,convexOn_Gamma->cM,cos_two_mul->cx,exp->ep,exp_add->ea,exp_le_exp->el,exp_le_one_iff->e9,exp_log->eg,exp_lt_exp->ee,exp_nat_mul->eu,exp_ne_zero->ez,exp_neg->eb,exp_one_lt_three->eB,exp_pos->eo,exp_sum->eA,hasDerivAt_sin->hY,le_log_iff_exp_le->lZ,le_sqrt_of_sq_le->lI,log->l0,log_div->lj,log_exp->l7,log_le_iff_le_exp->lA,log_le_log->l5,log_le_sub_one_of_pos->ly,log_mul->ll,log_nonneg->l1,log_pow->l2,log_prod->lC,log_rpow->b8,log_sqrt->lB,log_two_lt_d9->lQ,norm_eq_abs->n1,pi->p0,pi_gt_three->pg,pi_lt_d4->ph,pi_lt_four->pk,pi_ne_zero->pG,pi_pos->ps,rpow_def_of_pos->r6,rpow_mul->rm,rpow_natCast->rC,rpow_neg->r4,rpow_one->r8,sin->si,sin_sq_add_cos_sq->bf,sq_sqrt->ss,sqrt->s0,sqrt_eq_rpow->bm,sqrt_le_iff->sI,sqrt_le_sqrt->sQ,sqrt_mul->sO,sqrt_nonneg->s6,sqrt_pos->s3,sqrt_sq->sJ,volume_Icc->vo,volume_Ioo->vl
open Set renaming Icc->ic,InjOn->I1,Ioo->Io,Ioo_subset_Icc_self->Iu,image_insert_eq->iT,indicator_of_mem->iA,indicator_of_notMem->iM,left_mem_uIcc->lV,mem_compl_iff->br,mem_iUnion->aA,mem_range_self->dI,mem_singleton_iff->mV,mem_univ->aG,prod_mono->pQ,range->rg,uIcc->uc,uIcc_of_le->uI,univ->u2
open intervalIntegral renaming continuousOn_primitive_interval'->dU,integral_add->i0,integral_add_adjacent_intervals->iN,integral_comp_mul_deriv->eI,integral_comp_neg->dV,integral_congr->ik,integral_const->i8,integral_const_mul->dX,integral_eq_sub_of_hasDerivAt->iq,integral_hasDerivAt_right->eH,integral_mono_interval->dY,integral_mono_on->iX,integral_mul_const->dZ,integral_neg->eE,integral_nonneg->iY,integral_ofReal->eF,integral_of_le->i3,integral_undef->eG,mul_integral_comp_mul_left->dT

-- Credit: @GusEllerm

/-!
# Constant7b.c7b_upper_bound_improved (`C7b < 10 ^ 143`)

Proves `Cs < 10 ^ 143` (strict improvement over Bruiltet's bound `10 ^ 143`)
by deducing `Cs ≤ 10 ^ 30 < 10 ^ 143` from the rational approximation exponent
`2665019655000000000000001 < 10 ^ 25` established in the merged proof of `Constant7b.c7b_upper_bound`.

## Attribution & Licensing (MIT / Apache-2.0)
Adapted from `proofs/Constant7b.c7b_upper_bound.lean` in `lefttosolve2/open-math-agents`
(PR #391877, commit `12e0c4560d34a43920113626d7661de635c7e20d`, assembled by `@poyih` from
`@kent234535`'s `R2` and `R2.H1`–`R2.H4`, Apache-2.0 License), itself adapted from:
- Prajay Basu, `github.com/prajaybasu/gamma-measure`, commit `8ffad043` (MIT License)
- Shawn Krisman and contributors, `github.com/telaviv/waldschmidt-subgroup-theorem`,
  commit `e116a28c34810a802868965d00d2ae986fa627e7` (Apache-2.0 License)

Changes: deduplicated shared `LSG.Weierstrass`, `LSG.LemniscateIndep`, `GammaMeasure.CM`, and
`AffineHeight` sections across the assembled leaves, strengthened the final `C7B_R2.main` bound
from `≤ 10 ^ 143` to `≤ 10 ^ 30 < 10 ^ 143`, and compacted identifiers to fit the 512 KiB limit.
-/

namespace C2
/-
利用 Prajay Basu 的同步逼近方法。先估计两个复乘格上的 W0 函数，
用周期性排除原函数，再通过插值行列式和代数数高度得到有理逼近的下界。
本分解选取较大的阶数和次数上限，以便只使用初等 Chebyshev 估计。
-/
open Filter Complex
open scoped Real NNReal ENNReal
/-- 格点平移公式、扭点取值和 x4 函数的增长估计。 -/
def H1:Prop :=
 ∀ (b:Bo) (hb:b=Bl) (L:Pe),
     let w:ℝ:=if b then Ga (1/3)^3/(2*π) else Ga (1/4)^2/(2*√(2*π))
     let v:ℂ:=√(3:ℝ)
     L.ω₁=w→ L.ω₂=(if b then (-1+I*v)/2 else I)*w →
     let u:=if b then (2*L.ω₁+L.ω₂)/3 else L.ω₁/2
     let θ:=if b then 2*π/(v*w)/(w:ℂ) else (π:ℂ)/(w:ℂ)^2
     let S:=fun z:ℂ => z*∏' l:L.lattice,
       (1-z/l)*e6 (z/l+(z/l)^2/2)
     let Z:=fun z:ℂ => ∑' l:L.lattice,(1/(z-l)+1/(l:ℂ)+z/(l:ℂ)^2)
     (L.g₂=(if b then 0 else 4)∧L.g₃=(if b then 1 else 0)) ∧
     (L.weierstrassP u=(if b then 0 else 1) ∧
       (if b then L.derivWeierstrassP u=I∨L.derivWeierstrassP u=-I
        else L.derivWeierstrassP u=0)) ∧
     (∀ m n:ℤ,let z:=u+(m*L.ω₁+n*L.ω₂);
                 (Z z-θ*z)/I=-2*(if b then (n:ℂ)+1/3 else n)*((π:ℂ)/w)∧1<‖S z‖) ∧
     ∀ z:ℂ,‖S z‖≤w*ep (π/(2*(if b then √3/2 else 1)*w^2)*‖z‖^2)
/-- 周期亚纯函数的导数不可能在开圆盘上等于移位后的负 W0 函数。 -/
def H2:Prop :=
 ∀ (L:Pe) (α:ℂ) (A B:ℂ→ℂ),
     An ℂ A (L.lattice:Se ℂ)ᶜ→ An ℂ B (L.lattice:Se ℂ)ᶜ →
     (∀ ω∈L.lattice,∀ z∉L.lattice,A (z+ω)=A z) →
     (∀ ω∈L.lattice,∀ z∉L.lattice,B (z+ω)=B z) →
     ∀ z₀:ℂ,∀ R:ℝ,0<R →
     (∀ z∈b0 z₀ R,z∉L.lattice∧B z≠0) →
     ¬ ∀ z∈b0 z₀ R,Ha (fun w↦A w/B w) (-L.weierstrassP z - α) z
/-- 由解析性质和原函数障碍推出有限次数内的同步逼近下界。 -/
def H3:Prop :=
 (∀ (b:Bo) (hb:b=Bl) (L:Pe),
     let w:ℝ:=if b then Ga (1/3)^3/(2*π) else Ga (1/4)^2/(2*√(2*π))
     let v:ℂ:=√(3:ℝ)
     L.ω₁=w→ L.ω₂=(if b then (-1+I*v)/2 else I)*w →
     let u:=if b then (2*L.ω₁+L.ω₂)/3 else L.ω₁/2
     let θ:=if b then 2*π/(v*w)/(w:ℂ) else (π:ℂ)/(w:ℂ)^2
     let S:=fun z:ℂ => z*∏' l:L.lattice,
       (1-z/l)*e6 (z/l+(z/l)^2/2)
     let Z:=fun z:ℂ => ∑' l:L.lattice,(1/(z-l)+1/(l:ℂ)+z/(l:ℂ)^2)
     (L.g₂=(if b then 0 else 4)∧L.g₃=(if b then 1 else 0)) ∧
     (L.weierstrassP u=(if b then 0 else 1) ∧
       (if b then L.derivWeierstrassP u=I∨L.derivWeierstrassP u=-I
        else L.derivWeierstrassP u=0)) ∧
     (∀ m n:ℤ,let z:=u+(m*L.ω₁+n*L.ω₂);
                 (Z z-θ*z)/I=-2*(if b then (n:ℂ)+1/3 else n)*((π:ℂ)/w)∧1<‖S z‖) ∧
     ∀ z:ℂ,‖S z‖≤w*ep (π/(2*(if b then √3/2 else 1)*w^2)*‖z‖^2)) →
   (∀ (L:Pe) (α:ℂ) (A B:ℂ→ℂ),
     An ℂ A (L.lattice:Se ℂ)ᶜ→ An ℂ B (L.lattice:Se ℂ)ᶜ →
     (∀ ω∈L.lattice,∀ z∉L.lattice,A (z+ω)=A z) →
     (∀ ω∈L.lattice,∀ z∉L.lattice,B (z+ω)=B z) →
     ∀ z₀:ℂ,∀ R:ℝ,0<R →
     (∀ z∈b0 z₀ R,z∉L.lattice∧B z≠0) →
     ¬ ∀ z∈b0 z₀ R,Ha (fun w↦A w/B w) (-L.weierstrassP z - α) z) →
   (let y:=Ga (1/4)
   let x:ℂ:=↑(s0 (2*p0)/y)
   ∀ (F:It ℚ ℂ) [Nb F] (a:Fi 2→F) (d:ℕ) (H:ℝ),
     Mo ℚ F≤d→d≤1000000000000→1000000≤H →
     He (Ot (1:F) a)/(Mo ℚ F:ℝ)≤H →
     ep (-(65000455000*d*H))≤Ma ‖(a 0:ℂ) - x^3*y‖ ‖(a 1:ℂ) - 2*x^4‖)
/-- 由同步逼近分离估计推出以有理数对数高度表示的逼近下界。 -/
def H4:Prop :=
 (let y:=Ga (1/4)
   let x:ℂ:=↑(s0 (2*p0)/y)
   ∀ (F:It ℚ ℂ) [Nb F] (a:Fi 2→F) (d:ℕ) (H:ℝ),
     Mo ℚ F≤d→d≤1000000000000→1000000≤H →
     He (Ot (1:F) a)/(Mo ℚ F:ℝ)≤H →
     ep (-(65000455000*d*H))≤Ma ‖(a 0:ℂ) - x^3*y‖ ‖(a 1:ℂ) - 2*x^4‖) →
   (∀ (p:ℤ) (q:ℕ),0<q →
     let h:=l0 (Ma |(p:ℝ)| (q:ℝ))
     1000000≤h→ep (-(2665019655000000000000001:ℝ)*h)< |(p:ℝ)/q - Ga (1/4)|)
lemma main:H1→H2→H3→H4→ Constant7b.C7b<10^143:=by
 intro ell obs simultaneous convertApprox
 have estimate:=convertApprox (simultaneous ell obs)
 have hle:Cs≤(10:ℝ≥0∞)^30:=by
   unfold Cs Constant7a.irrationalityExponent
   apply sSup_le
   rintro _ ⟨p,hp,rfl⟩
   let x:=Ga (1/4)
   change LiouvilleWith (p:ℝ) x at hp
   by_contra! hlt
   have hgt:(10:ℝ)^30<(p:ℝ):=by exact_mod_cast hlt
   have freq:=hp.frequently_lt_rpow_neg hgt
   obtain ⟨N,hN⟩:=exists_nat_gt (Ma (ep 1000000) (|x|+1))
   obtain ⟨q,hq,a,_,small⟩:=((eventually_ge_atTop N).and_frequently freq).exists
   have large:=hN.trans_le (c6.mpr hq)
   have qx:=(lh _ _).trans_lt large
   have qone:(1:ℝ)<q:=by linarith [ag x]
   have qpos:(0:ℝ)<q:=zl.trans qone
   have hl:1000000<l0 (q:ℝ):=by
     rw [← ee,eg qpos]
     exact (la _ _).trans_lt large
   rw [r6 qpos] at small
   have close:|x-(a:ℝ)/q|<1:=small.trans (Real.exp_lt_one_iff.mpr
     (bU (Real.log_pos qone) (by norm_num)))
   have frac:|(a:ℝ)/q|≤q:=by
     have t:=abs_sub_le ((a:ℝ)/q) x 0
     rw [s4,s4,abs_sub_comm] at t
     linarith
   rw [abs_div,ao qpos] at frac
   have hu:=l5 (qpos.trans_le (lh |(a:ℝ)| _))
     (mL ((df qpos).mp frac) (lk qpos.le qone.le))
   rw [ll qpos.ne' qpos.ne'] at hu
   have low:=estimate a q (c3.mp qpos)
     (hl.le.trans (l5 qpos (lh _ _)))
   rw [abs_sub_comm] at low
   have bad:=ee.mp (low.trans small)
   linarith only [hu,hl,bad]
 exact lE hle (by norm_num)
end C2
namespace C1
noncomputable section
section
noncomputable section
open MeasureTheory Set Real
namespace LSG.L0
noncomputable def varpi:ℝ:=Ga (1/4)^2/(2*s0 (2*π))
def xb3 (t:ℝ):ℝ:=1/s0 (1 - t^4)
def xlw (u:ℝ):ℝ:=u^(-(3/4:ℝ))*(1 - u)^(-(1/2:ℝ))
lemma xip:(fun t:ℝ => t^4) '' Io 0 1=Io 0 1:=by
 ext u
 constructor
 · rintro ⟨t,ht,rfl⟩
   exact ⟨p5 ht.1 4,px ht.1.le ht.2 (by norm_num)⟩
 · intro hu
   refine ⟨u^(1/4:ℝ),⟨Real.rpow_pos_of_pos hu.1 _,
     Real.rpow_lt_one hu.1.le hu.2 (by norm_num)⟩,?_⟩
   dsimp only
   rw [← rC,← rm hu.1.le]
   norm_num
lemma xhd :
   ∫ u in Io (0:ℝ) 1,xlw u=4*∫ t in Io (0:ℝ) 1,xb3 t:=by
 have hinj:I1 (fun t:ℝ => t^4) (Io 0 1):=fun a ha b hb h =>
   (pow_left_inj₀ ha.1.le hb.1.le (by norm_num)).mp h
 have h:=integral_image_eq_integral_abs_deriv_smul mS
   (fun t _ => (hasDerivAt_pow 4 t).hasDerivWithinAt) hinj xlw
 rw [xip] at h
 rw [h,← integral_const_mul]
 refine setIntegral_congr_fun mS (fun t ht => ?_)
 have ht0:0<t:=ht.1
 have h1:0<1 - t^4:=sG.2 (px ht.1.le ht.2 (by norm_num))
 have hpow:(t^4)^(-(3/4:ℝ))=(t^3)⁻¹:=by
   rw [← rC t 4,← rm ht0.le,
     show ((4:ℕ):ℝ)*(-(3/4:ℝ))=-((3:ℕ):ℝ) by norm_num,
     r4 ht0.le,rC]
 have hsq:(1 - t^4)^(-(1/2:ℝ))=(s0 (1 - t^4))⁻¹:=by
   rw [r4 h1.le,bm]
 simp only [xlw,s7,hpow,hsq,xb3]
 rw [ao (by positivity)]
 have:(t^3)≠0:=by positivity
 field_simp
 ring
lemma betaIntegral_quarter_half' :
   b7 (1/4) (1/2)=((∫ u in Io (0:ℝ) 1,xlw u:ℝ):ℂ):=by
 rw [← iI,← i3 zo,
   ← eF,b7]
 refine ik (fun x hx => ?_)
 rw [uI zo] at hx
 simp only [xlw,Complex.ofReal_mul]
 rw [oc hx.1,oc (sg.2 hx.2)]
 push_cast
 norm_num
lemma xda:varpi=2*∫ t in (0:ℝ)..1,xb3 t:=by
 have hBG:=Complex.Gamma_mul_Gamma_eq_betaIntegral
   (s:=1/4) (t:=1/2) (by norm_num) (by norm_num)
 rw [betaIntegral_quarter_half',xhd] at hBG
 have hc:∀ x:ℝ,Complex.Gamma (x:ℂ)=(Ga x:ℂ):=Complex.Gamma_ofReal
 have hBG':Ga (1/4)*Ga (1/2) =
     Ga (3/4)*(4*∫ t in Io (0:ℝ) 1,xb3 t):=by
   have e1:(1/4:ℂ)=((1/4:ℝ):ℂ):=by push_cast; ring
   have e2:(1/2:ℂ)=((1/2:ℝ):ℂ):=by push_cast; ring
   have e3:(1/4+1/2:ℂ)=((3/4:ℝ):ℂ):=by push_cast; ring
   rw [e3,e1,e2,hc,hc,hc] at hBG
   exact_mod_cast hBG
 have hrefl:=Real.Gamma_mul_Gamma_one_sub (1/4)
 rw [show (1:ℝ) - 1/4=3/4 by norm_num,show π*(1/4)=π/4 by ring,
   Real.sin_pi_div_four] at hrefl
 rw [Go] at hBG'
 have hI:∫ t in (0:ℝ)..1,xb3 t=∫ t in Io (0:ℝ) 1,xb3 t:=by
   rw [i3 zo,iI]
 set J:=∫ t in Io (0:ℝ) 1,xb3 t
 set g1:=Ga (1/4)
 set g3:=Ga (3/4)
 have hs:0<√π:=s3.2 ps
 have hq:0<√2:=by positivity
 have hq2:√2^2=2:=ss (by norm_num)
 have hs2:√π^2=π:=ss ps.le
 have h2π:√(2*π)=√2*√π:=sO (by norm_num) π
 have hg3:0<g3:=Gp (by norm_num)
 unfold varpi
 rw [hI,h2π]
 have hrefl':g1*g3*√2=2*π:=by
   rw [hrefl]; field_simp
 rw [← hs2] at hrefl'
 have key:2*J*(2*√2*√π)*g3=g1^2*g3:=by
   have h4:4*g3*J=g1*√π:=by linarith [hBG']
   have hL:2*J*(2*√2*√π)*g3*√2=2*g1*√π^2:=by
     calc _=(4*g3*J)*√π*√2^2:=by ring
       _=_:=by rw [h4,hq2]; ring
   have hR:g1^2*g3*√2=2*g1*√π^2:=by
     calc _=g1*(g1*g3*√2):=by ring
       _=_:=by rw [hrefl']; ring
   exact mQ hq.ne' (hL.trans hR.symm)
 have hJ:2*J*(2*√2*√π)=g1^2:=mQ hg3.ne' key
 field_simp
 linarith [hJ]
lemma varpi_pos:0<varpi:=by
 unfold varpi
 have:=Gp (show (0:ℝ)<1/4 by norm_num)
 positivity
lemma jh:Iv xb3 Me 0 1:=by
 by_contra h
 have h0:=eG h
 have:=xda
 rw [h0] at this
 linarith [varpi_pos]
def lemF (x:ℝ):ℝ:=∫ t in (0:ℝ)..x,xb3 t
lemma xpg:lemF 0=0:=by simp [lemF]
lemma xpv:lemF 1=varpi/2:=by
 rw [lemF,xda]; ring
lemma xjq:Ci lemF (ic 0 1):=by
 have:=dU jh
   (lV (a:=(0:ℝ)) (b:=1))
 rwa [uI zo] at this
lemma xb8:Ci xb3 (Io 0 1):=by
 refine cO.div (by fun_prop) (fun t ht => ?_)
 have:t^4<1:=px ht.1.le ht.2 (by norm_num)
 exact (s3.2 (by linarith)).ne'
lemma xli {x:ℝ} (hx:x∈Io (0:ℝ) 1):Ha lemF (xb3 x) x:=by
 have hint:Iv xb3 Me 0 x :=
   jh.mono_set (by
     rw [uI hx.1.le,uI zo]
     exact Icc_subset_Icc lr hx.2.le)
 exact eH hint
   (xb8.stronglyMeasurableAtFilter isOpen_Ioo x hx)
   (xb8.continuousAt (isOpen_Ioo.mem_nhds hx))
end LSG.L0
end
end
section
open Module Filter
open scoped Topology
noncomputable section
namespace LSG.W0
open PeriodPair
variable (L:Pe)
def ye (l z:ℂ):ℂ:=1/(z - l)+1/l+z/l^2
lemma xgy (l z:ℂ) (hl:l≠0) (hz:z≠l) :
   ye l z=z^2/(l^2*(z - l)):=by
 have:z - l≠0:=sD.mpr hz
 unfold ye
 field_simp
 ring
lemma xc9 (r:ℝ) (hr:0<r) (z:ℂ) (hz:‖z‖<r) (l:ℂ)
   (h:2*r≤‖l‖):‖ye l z‖≤2*r^2*‖l‖^(-3:ℝ):=by
 have hl0:0<‖l‖:=by linarith
 have hl:l≠0:=nw.mp hl0
 have hzl:z≠l:=by rintro rfl; linarith
 have hzl':‖l‖/2≤‖z - l‖:=by
   rw [nv]
   have:=nH l z
   linarith
 rw [xgy l z hl hzl,r4 hl0.le,ni,n0,np,np]
 have h3:‖l‖^(3:ℝ)=‖l‖^3:=by norm_cast
 rw [h3,df (m4 (by positivity) (by linarith))]
 have hz2:‖z‖^2≤r^2:=by gcongr
 calc ‖z‖^2≤r^2:=hz2
   _=2*r^2*(‖l‖^3)⁻¹*(‖l‖^2*(‖l‖/2)):=by field_simp
   _≤2*r^2*(‖l‖^3)⁻¹*(‖l‖^2*‖z - l‖):=by gcongr
def zeta (z:ℂ):ℂ:=∑' l:L.lattice,ye l z
lemma vh :
   HS (fun (l:L.lattice) (z:ℂ)↦ye l z) (zeta L):=by
 refine pP L (u:=fun r l↦2*r^2*‖(l:ℂ)‖^(-3:ℝ)) _
   (fun _ _↦(ZL _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
   eT.mpr ⟨2*r,?_⟩
 rintro _ h s hs l rfl
 exact xc9 r hr s hs l h
lemma xlh (z:ℂ):HasSum (fun l:L.lattice↦ye l z) (zeta L z) :=
 (vh L).hasSum
lemma xbl (z:ℂ):Sa (fun l:L.lattice↦ye l z) :=
 (xlh L z).summable
lemma isOpen_compl_coe_lattice:IsOpen (L.latticeᶜ:Se ℂ) :=
 L.isClosed_lattice.isOpen_compl
lemma vr (l x:ℂ) (hxl:x - l≠0) :
   Ha (ye l) (-(1/(x - l)^2 - 1/l^2)) x:=by
 have h1:Ha (fun y:ℂ↦y - l) 1 x:=(h5 x).sub_const _
 have h2:Ha (fun y:ℂ↦1/(y - l)) (-(1:ℂ)/(x - l)^2) x:=by
   have:=h1.inv hxl
   simp only [oi]
   exact this
 have h3:Ha (fun y:ℂ↦y/l^2) (1/l^2) x :=
   (h5 x).div_const _
 have h4:Ha (fun y↦1/(y - l)+1/l+y/l^2)
     (-(1:ℂ)/(x - l)^2+0+1/l^2) x :=
   (h2.add (h8 x (1/l))).add h3
 have:ye l=fun y↦1/(y - l)+1/l+y/l^2:=rf
 rw [this]
 convert h4 using 1
 ring
lemma xfi {x:ℂ} (hx:x∉L.lattice) (l:L.lattice):x - l≠0 :=
 fun e↦hx (by rw [s5.mp e]; exact l.property)
lemma q4 (l:L.lattice) :
   Dn ℂ (ye l) L.latticeᶜ:=fun x hx ↦
 (vr l x (xfi L hx l)).differentiableAt.differentiableWithinAt
lemma xjm (l:L.lattice) (x:ℂ) (hx:x∉L.lattice) :
   di (ye l) x=-(1/(x - l)^2 - 1/(l:ℂ)^2) :=
 (vr l x (xfi L hx l)).deriv
lemma v6:Dn ℂ (zeta L) L.latticeᶜ:=by
 refine (vh L).hasSumLocallyUniformlyOn.differentiableOn
   (.of_forall fun s↦.fun_sum fun i _↦q4 L i)
   (isOpen_compl_coe_lattice L)
lemma kt :
   HS (fun (l:L.lattice) (z:ℂ)↦-(1/(z - l)^2 - 1/(l:ℂ)^2))
     (fun z↦-℘[L] z):=by
 have:=pP L
   (fun (l:L.lattice) (z:ℂ)↦-(1/(z - l)^2 - 1/(l:ℂ)^2))
   (u:=fun r l↦10*r*‖(l:ℂ)‖^(-3:ℝ))
   (fun _ _↦(ZL _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
   eT.mpr ⟨2*r,by
     rintro _ h s hs l rfl
     rw [ng]
     exact PeriodPair.weierstrassP_bound r hr s hs l h⟩
 convert this using 2 with z
 rw [tg,PeriodPair.weierstrassP]
lemma xlm:Set.EqOn (di (zeta L)) (fun z↦-℘[L] z) L.latticeᶜ:=by
 refine ((vh L).tendstoLocallyUniformlyOn.deriv
   (.of_forall fun s↦?_) (isOpen_compl_coe_lattice L)).unique ?_
 · exact .fun_sum fun i _↦q4 L i
 · have:=(kt L).tendstoLocallyUniformlyOn
     (s:=L.latticeᶜ)
   refine this.congr ?_
   intro s x hx
   simp only [cH]
   rw [deriv_fun_sum (fun i _↦(q4 L i x hx).differentiableAt
     ((isOpen_compl_coe_lattice L).mem_nhds hx))]
   exact s9 rf fun i _↦(xjm L i x hx).symm
lemma hasDerivAt_zeta {z:ℂ} (hz:z∉L.lattice):Ha (zeta L) (-℘[L] z) z:=by
 have hd:De ℂ (zeta L) z :=
   (v6 L z hz).differentiableAt ((isOpen_compl_coe_lattice L).mem_nhds hz)
 have:=hd.hasDerivAt
 rwa [xlm L hz] at this
lemma xks (l z:ℂ):ye (-l) (-z)=-ye l z:=by
 unfold ye
 have h1:-z - -l=-(z - l):=by ring
 rw [h1]
 simp only [oi,i4,neg_sq,neg_div]
 ring
lemma xog (z:ℂ):zeta L (-z)=-zeta L z:=by
 calc zeta L (-z)=∑' l:L.lattice,ye ((Ei L.lattice l:L.lattice):ℂ) (-z) :=
       ((Ei L.lattice).tsum_eq (fun l:L.lattice↦ye (l:ℂ) (-z))).symm
   _=∑' l:L.lattice,-ye (l:ℂ) z:=by
       congr 1 with l
       simp only [Equiv.neg_apply,NegMemClass.coe_neg,xks]
   _=-zeta L z:=tg
end LSG.W0
end
end
section
open Module Filter Complex
open scoped Topology
noncomputable section
namespace LSG.W0
open PeriodPair
def xk (u:ℂ):ℂ:=(1 - u)*e6 (u+u^2/2)
@[simp] lemma weierstrassFactor_zero:xk 0=1:=by
 simp [xk]
@[simp] lemma weierstrassFactor_one:xk 1=0:=by
 simp [xk]
lemma xbe {u:ℂ}:xk u=0↔u=1:=by
 rw [xk,mq,s5,or_iff_left (e7 _),eq_comm]
lemma qf:Di ℂ xk:=by
 unfold xk; fun_prop
lemma xbt (u:ℂ) :
   Ha xk (-u^2*e6 (u+u^2/2)) u:=by
 have h1:Ha (fun v:ℂ↦v+v^2/2) (1+u) u :=
   ((h7 u).add ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by norm_num)
 have h2:Ha (fun v:ℂ↦(1 - v)*e6 (v+v^2/2))
     ((0 - 1)*e6 (u+u^2/2)+(1 - u)*(e6 (u+u^2/2)*(1+u))) u :=
   ((h8 u (1:ℂ)).sub (h7 u)).mul h1.cexp
 exact h2.congr_deriv (by ring)
lemma xlc (z:ℂ):lT 3 z=z - z^2/2:=by
 simp [lT,sB]
 ring
lemma j4 {u:ℂ} (hu:‖u‖≤1/2) :
   ‖xk u - 1‖≤2*‖u‖^3:=by
 have hu1:‖-u‖<1:=by rw [ng]; linarith
 have hne:(1:ℂ) - u≠0:=by
   intro h
   have:u=1:=by linear_combination -h
   rw [this] at hu; norm_num at hu
 set w:=l3 (1+-u) - lT (2+1) (-u) with hw
 have hwb:=norm_log_sub_logTaylor_le 2 hu1
 rw [← hw,ng] at hwb
 have hw':w=l3 (1 - u)+(u+u^2/2):=by
   rw [hw,show (2+1:ℕ)=3 from rf,xlc,← sE]; ring
 have hinv:(1 - ‖u‖)⁻¹≤2:=by
   rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
 have hwle:‖w‖≤‖u‖^3:=by
   calc ‖w‖≤‖u‖^(2+1)*(1 - ‖u‖)⁻¹/(2+1):=by exact_mod_cast hwb
     _≤‖u‖^3*2/3:=by
         norm_num
         gcongr
     _≤‖u‖^3:=by nlinarith [pw (nm u) 3]
 have hu3:‖u‖^3≤1:=by
   calc ‖u‖^3≤(1/2)^3:=by gcongr
     _≤1:=by norm_num
 have hexp:xk u=e6 w:=by
   rw [hw',ed,exp_log hne,xk]
 rw [hexp]
 calc ‖e6 w - 1‖≤2*‖w‖:=norm_exp_sub_one_le (hwle.trans hu3)
   _≤2*‖u‖^3:=by gcongr
variable (L:Pe)
lemma j8 (R:ℝ):∀ᶠ l:L.lattice in cofinite,R≤‖(l:ℂ)‖:=by
 rw [Filter.eventually_cofinite]
 refine (isCompact_iff_finite.mp (isCompact_closedBall (0:L.lattice) R)).subset ?_
 intro l hl
 simp only [Set.mem_ofPred_eq,not_le] at hl
 simp only [aK,dh]
 exact hl.le
lemma kg :
   Sa (fun l:L.lattice↦‖(l:ℂ)‖^(-3:ℝ)) :=
 ZL _ _ (by simp; norm_num)
lemma qy {r:ℝ} (hr:0<r) {z l:ℂ} (hz:‖z‖≤r)
   (hl:2*r≤‖l‖):‖xk (z/l) - 1‖≤2*r^3*‖l‖^(-3:ℝ):=by
 have hl0:0<‖l‖:=by linarith
 have hzl:‖z/l‖≤r/‖l‖:=by rw [ni]; gcongr
 have hrl:r/‖l‖≤1/2:=by rw [df hl0]; linarith
 refine (j4 (hzl.trans hrl)).trans ?_
 rw [r4 hl0.le,show ‖l‖^(3:ℝ)=‖l‖^3 by norm_cast]
 calc 2*‖z/l‖^3≤2*(r/‖l‖)^3:=by gcongr
   _=2*r^3*(‖l‖^3)⁻¹:=by field_simp
lemma wx (z:ℂ) :
   Sa (fun l:L.lattice↦‖xk (z/l) - 1‖):=by
 set r:=‖z‖+1
 have hr:0<r:=by positivity
 refine ((kg L).mul_left (2*r^3)).of_norm_bounded_eventually ?_
 filter_upwards [j8 L (2*r)] with l hl
 rw [norm_norm]
 exact qy hr (by simp [r]) hl
def yv (z:ℂ):ℂ:=∏' l:L.lattice,xk (z/l)
def x4 (z:ℂ):ℂ:=z*yv L z
lemma yx :
   Hr (fun (l:L.lattice) (z:ℂ)↦xk (z/l))
     (yv L) u2:=by
 have key:Hr
     (fun (l:L.lattice) (z:ℂ)↦1+(xk (z/l) - 1))
     (fun z↦∏' l:L.lattice,(1+(xk (z/l) - 1))) u2:=by
   refine hasProdLocallyUniformlyOn_of_forall_compact ip fun K _ hK↦?_
   obtain ⟨r₀,hr₀⟩:=hK.isBounded.subset_closedBall 0
   set r:=Ma r₀ 1
   have hr:0<r:=l6 one_pos (lh _ _)
   refine Summable.hasProdUniformlyOn_one_add hK
     ((kg L).mul_left (2*r^3)) ?_ fun l↦?_
   · filter_upwards [j8 L (2*r)] with l hl x hx
     refine qy hr ?_ hl
     have:=hr₀ hx
     rw [aK,dh] at this
     exact this.trans (la _ _)
   · exact ((qf.comp (da.div_const _)).sub_const
       _).continuous.continuousOn
 rw [show yv L=fun z↦∏' l:L.lattice,xk (z/l) from rf]
 simpa only [add_sub_cancel] using key
lemma z8:Di ℂ (yv L):=by
 have:=(yx L).differentiableOn
   (.of_forall fun s↦?_) ip
 · exact fun x↦(this x (aG x)).differentiableAt (ip.mem_nhds trivial)
 · simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun i _ ↦
     (qf.comp (da.div_const _)).differentiableOn)
lemma yg:Di ℂ (x4 L) :=
 da.mul (z8 L)
lemma w4 {z:ℂ} (hz:z∉L.lattice) (l:L.lattice) :
   xk (z/l)≠0:=by
 rw [Ne,xbe]
 intro h
 have hl:(l:ℂ)≠0:=by rintro h'; rw [h',div_zero] at h; exact zero_ne_one h
 rw [div_eq_one_iff_eq hl] at h
 exact hz (h ▸ l.property)
lemma xas {z:ℂ} (hz:z∉L.lattice):yv L z≠0:=by
 have:=tprod_one_add_ne_zero_of_summable
   (f:=fun l:L.lattice↦xk (z/l) - 1)
   (fun l↦by simpa using w4 L hz l)
   (wx L z)
 simpa only [add_sub_cancel,yv] using this
lemma xmr (l:L.lattice) (hl:(l:ℂ)≠0):yv L l=0 :=
 tprod_of_exists_eq_zero ⟨l,by simp [d5 hl]⟩
@[simp] lemma sigmaProd_zero:yv L 0=1:=by
 simp [yv]
lemma qh {z:ℂ}:x4 L z=0↔z∈L.lattice:=by
 constructor
 · intro h
   by_contra hz
   have hz0:z≠0:=fun h0↦hz (h0 ▸ L.lattice.zero_mem)
   exact mz hz0 (xas L hz) h
 · intro hz
   by_cases hz0:z=0
   · simp [x4,hz0]
   · simp [x4,xmr L ⟨z,hz⟩ hz0]
lemma zf {z:ℂ} (hz:z∉L.lattice):x4 L z≠0 :=
 fun h↦hz ((qh L).mp h)
@[simp] lemma sigma_zero:x4 L 0=0:=by simp [x4]
lemma xnh (l:L.lattice):x4 L l=0:=(qh L).mpr l.property
lemma xmq (z:ℂ):yv L (-z)=yv L z:=by
 unfold yv
 rw [← (Ei L.lattice).tprod_eq (fun l:L.lattice↦xk (z/(l:ℂ)))]
 apply tprod_congr
 intro l
 simp only [Equiv.neg_apply,Submodule.coe_neg,d8,neg_div]
lemma xfn (z:ℂ):x4 L (-z)=-x4 L z:=by
 simp [x4,xmq]
lemma xa6:Ha (x4 L) 1 0:=by
 have:=(h7 (0:ℂ)).mul (z8 L 0).hasDerivAt
 simp only [oe,Ml,a2,sigmaProd_zero] at this
 exact this
lemma xez:di (x4 L) 0=1:=(xa6 L).deriv
lemma xaj (l x:ℂ) :
   Ha (fun z↦xk (z/l))
     (-(x/l)^2*e6 (x/l+(x/l)^2/2)*(1/l)) x:=by
 have h:=(xbt (x/l)).comp x ((h7 x).div_const l)
 exact h
lemma ww (l x:ℂ) (hx:x≠l) :
   lD (fun z↦xk (z/l)) x=if l=0 then 0 else ye l x:=by
 rw [logDeriv_apply,(xaj l x).deriv]
 split_ifs with hl
 · simp [hl]
 · rw [xgy l x hl hx,xk]
   have h1:(1:ℂ) - x/l≠0:=by
     rw [sD,ne_eq,e8 hl,oe]; exact fun h↦hx h.symm
   have h2:x - l≠0:=sD.mpr hx
   have h3:(1:ℂ) - x/l=-(x - l)/l:=by field_simp; ring
   rw [h3]
   field_simp
lemma km {x:ℂ} (hx:x∉L.lattice) :
   Sa fun l:L.lattice↦lD (fun z↦xk (z/l)) x:=by
 have hxl:∀ l:L.lattice,x≠l:=fun l h↦hx (h ▸ l.property)
 simp_rw [ww _ _ (hxl _)]
 refine (xbl L x).congr_cofinite ?_
 filter_upwards [j8 L 1] with l hl
 have:(l:ℂ)≠0:=by rintro h; rw [h,n7] at hl; norm_num at hl
 simp [this]
lemma jl {x:ℂ} (hx:x∉L.lattice) :
   ∑' l:L.lattice,lD (fun z↦xk (z/l)) x=zeta L x - 1/x:=by
 have hxl:∀ l:L.lattice,x≠l:=fun l h↦hx (h ▸ l.property)
 simp_rw [ww _ _ (hxl _)]
 have hs:=xbl L x
 have e:∀ l:L.lattice,(if (l:ℂ)=0 then 0 else ye l x) =
     ye l x - if l=0 then 1/x else 0:=by
   intro l
   by_cases hl:l=0
   · simp [hl,ye]
   · have:(l:ℂ)≠0:=fun h↦hl (Sb h)
     simp [hl,this]
 simp_rw [e]
 rw [hs.tsum_sub (summable_of_hasFiniteSupport ((Set.finite_singleton 0).subset (by
   intro l hl; by_contra h; simp_all))),tsum_ite_eq]
 rfl
lemma xil {x:ℂ} (hx:x∉L.lattice) :
   lD (yv L) x=zeta L x - 1/x:=by
 have h:=logDeriv_tprod_eq_tsum (isOpen_compl_coe_lattice L) hx
   (f:=fun (l:L.lattice) (z:ℂ)↦xk (z/l))
   (w4 L hx)
   (fun l ↦
     (qf.comp (da.div_const _)).differentiableOn)
   (km L hx)
   ((yx L).multipliableLocallyUniformlyOn.mono
     (Set.subset_univ _))
   (xas L hx)
 rw [← jl L hx,← h]
 rfl
lemma xl1 {x:ℂ} (hx:x∉L.lattice):lD (x4 L) x=zeta L x:=by
 have hx0:x≠0:=fun h↦hx (h ▸ L.lattice.zero_mem)
 have:=logDeriv_mul (f:=id) (g:=yv L) x hx0 (xas L hx)
   db (z8 L x)
 rw [show x4 L=(fun z => id z*yv L z) from rf,this,logDeriv_id,xil L hx]
 ring
lemma xen {x:ℂ} (hx:x∉L.lattice):di (x4 L) x=zeta L x*x4 L x:=by
 have:=xl1 L hx
 rw [logDeriv_apply,d3 (zf L hx)] at this
 exact this
end LSG.W0
end
end
section
open Module Filter Complex
open scoped Topology
noncomputable section
namespace LSG.W0
open PeriodPair
variable (L:Pe)
lemma xjn:(L.lattice:Se ℂ).Countable:=by
 have:Countable L.lattice:=L.latticeEquivProd.injective.countable
 exact Set.countable_coe_iff.mp this
lemma v9:IsConnected (L.lattice:Se ℂ)ᶜ :=
 Set.Countable.isConnected_compl_of_one_lt_rank (by rw [rk]; norm_num)
   (xjn L)
lemma qo {z ω:ℂ} (hz:z∉L.lattice) (hω:ω∈L.lattice) :
   z+ω∉L.lattice:=fun h↦hz ((Submodule.add_mem_iff_left _ hω).mp h)
lemma xa7 {g:ℂ→ℂ} (hg:∀ z∉L.lattice,Ha g 0 z) {z w:ℂ}
   (hz:z∉L.lattice) (hw:w∉L.lattice):g z=g w :=
 (isOpen_compl_coe_lattice L).is_const_of_deriv_eq_zero
   (v9 L).isPreconnected
   (fun x hx↦(hg x hx).differentiableAt.differentiableWithinAt) (fun x hx↦(hg x hx).deriv)
   hz hw
def eta (ω:ℂ):ℂ:=zeta L (L.ω₁/2+ω) - zeta L (L.ω₁/2)
lemma xeg {ω:ℂ} (hω:ω∈L.lattice) {z:ℂ} (hz:z∉L.lattice) :
   Ha (fun z↦zeta L (z+ω) - zeta L z) 0 z:=by
 have h1:=(hasDerivAt_zeta L (qo L hz hω)).comp_add_const z ω
 have h2:Ha (fun z↦zeta L (z+ω) - zeta L z) (-℘[L] (z+ω) - -℘[L] z) z :=
   h1.sub (hasDerivAt_zeta L hz)
 have hp:℘[L] (z+ω)=℘[L] z:=L.weierstrassP_add_coe z ⟨ω,hω⟩
 rwa [hp,s8] at h2
lemma wv {ω:ℂ} (hω:ω∈L.lattice) {z:ℂ} (hz:z∉L.lattice) :
   zeta L (z+ω)=zeta L z+eta L ω:=by
 have:zeta L (z+ω) - zeta L z=zeta L (L.ω₁/2+ω) - zeta L (L.ω₁/2) :=
   xa7 L (g:=fun z↦zeta L (z+ω) - zeta L z)
     (fun x hx↦xeg L hω hx) hz L.ω₁_div_two_notMem_lattice
 rw [eta]
 linear_combination this
@[simp] lemma eta_zero:eta L 0=0:=by simp [eta]
lemma xll {ω ω':ℂ} (hω:ω∈L.lattice) (hω':ω'∈L.lattice) :
   eta L (ω+ω')=eta L ω+eta L ω':=by
 have h0:=L.ω₁_div_two_notMem_lattice
 have h1:=wv L (Ad hω hω') h0
 have h2:=wv L hω' (qo L h0 hω)
 have h3:=wv L hω h0
 rw [← aP,h2,h3] at h1
 linear_combination -h1
lemma xqc {ω:ℂ} (hω:ω∈L.lattice):eta L (-ω)=-eta L ω:=by
 have:=xll L hω (Ng hω)
 rw [aQ,eta_zero] at this
 linear_combination -this
lemma xqb {ω ω':ℂ} (hω:ω∈L.lattice) (hω':ω'∈L.lattice) :
   eta L (ω - ω')=eta L ω - eta L ω':=by
 rw [sE,xll L hω (Ng hω'),xqc L hω',sE]
lemma xlk {ω:ℂ} (hω:ω∈L.lattice) (n:ℤ):eta L (n*ω)=n*eta L ω:=by
 induction n using Int.induction_on with
 | zero => simp
 | succ n ih =>
   have hn:(n:ℂ)*ω∈L.lattice:=by
     simpa [zs] using L.lattice.smul_mem (n:ℤ) hω
   push_cast at ih ⊢
   rw [a6,oe,xll L hn hω,ih]; ring
 | pred n ih =>
   have hn:(-(n:ℂ))*ω∈L.lattice:=by
     simpa [zs] using L.lattice.smul_mem (-(n:ℤ)) hω
   push_cast at ih ⊢
   rw [sX,oe,xqb L hn hω,ih]; ring
lemma xds {ω:ℂ} (hω:ω∈L.lattice) (hω2:ω/2∉L.lattice) :
   eta L ω=2*zeta L (ω/2):=by
 have hm:-(ω/2)∉L.lattice:=fun h↦hω2 (by simpa using Ng h)
 have:=wv L hω hm
 rw [show -(ω/2)+ω=ω/2 by ring,xog] at this
 linear_combination -this
lemma xey (z:ℂ):Ha (x4 L) (di (x4 L) z) z :=
 (yg L z).hasDerivAt
lemma xkm {ω:ℂ} (hω:ω∈L.lattice) :
   ∃ c:ℂ,∀ z,x4 L (z+ω)=c*e6 (eta L ω*z)*x4 L z:=by
 let G:ℂ→ℂ:=fun z↦x4 L (z+ω)*e6 (-(eta L ω*z))/x4 L z
 have hG:∀ z∉L.lattice,Ha G 0 z:=by
   intro z hz
   have hz':=qo L hz hω
   have h1:=(xey L (z+ω)).comp_add_const z ω
   have h2:Ha (fun z↦e6 (-(eta L ω*z))) (e6 (-(eta L ω*z))*-(eta L ω*1))
       z:=((h7 z).const_mul (eta L ω)).neg.cexp
   have h3:=(h1.mul h2).div (xey L z) (zf L hz)
   refine h3.congr_deriv ?_
   rw [xen L hz',xen L hz,wv L hω hz]
   simp only [Pi.mul_apply]
   ring
 refine ⟨G (L.ω₁/2),fun z↦?_⟩
 by_cases hz:z∈L.lattice
 · rw [xnh L ⟨z,hz⟩,xnh L ⟨z+ω,Ad hz hω⟩,Mu]
 · have:=xa7 L hG hz L.ω₁_div_two_notMem_lattice
   have h1:=zf L hz
   have h2:e6 (-(eta L ω*z))*e6 (eta L ω*z)=1:=by rw [← ed]; simp
   have h3:x4 L (z+ω)*e6 (-(eta L ω*z))=G (L.ω₁/2)*x4 L z:=by
     rw [← this]; simp only [G]; rw [d4 _ h1]
   calc x4 L (z+ω)=x4 L (z+ω)*(e6 (-(eta L ω*z))*e6 (eta L ω*z)):=by
         rw [h2,m5]
     _=(x4 L (z+ω)*e6 (-(eta L ω*z)))*e6 (eta L ω*z):=by ring
     _=_:=by rw [h3]; ring
lemma xdd {ω:ℂ} (hω:ω∈L.lattice) (hω2:ω/2∉L.lattice) (z:ℂ) :
   x4 L (z+ω)=-e6 (eta L ω*(z+ω/2))*x4 L z:=by
 obtain ⟨c,hc⟩:=xkm L hω
 set e:=eta L ω
 have hs:=zf L hω2
 have h:=hc (-(ω/2))
 rw [show -(ω/2)+ω=ω/2 by ring,xfn] at h
 have he:e6 (e*-(ω/2))*e6 (e*(ω/2))=1:=by rw [← ed]; ring_nf; simp
 have hce:c*e6 (e*-(ω/2))=-1:=by
   have:x4 L (ω/2)*(c*e6 (e*-(ω/2))+1)=0:=by linear_combination h
   rcases mq.mp this with h' | h'
   · exact a3 h' hs
   · linear_combination h'
 have hc':c=-e6 (e*(ω/2)):=by linear_combination e6 (e*(ω/2))*hce - c*he
 rw [hc z,hc',mA,ed]
 ring
end LSG.W0
end
end
section
open Module Filter Complex
open scoped Topology
noncomputable section
namespace LSG.W0
open PeriodPair
variable (L:Pe)
def qm (l₀:L.lattice) (z:ℂ):ℂ :=
 ∑' l:L.lattice,if l=l₀ then 0 else ye l z
lemma qc (l₀:L.lattice) :
   HS (fun (l:L.lattice) (z:ℂ)↦if l=l₀ then 0 else ye l z)
     (qm L l₀):=by
 refine pP L (u:=fun r l↦2*r^2*‖(l:ℂ)‖^(-3:ℝ))
   _ (fun _ _↦(ZL _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
   eT.mpr ⟨2*r,?_⟩
 rintro _ h s hs l rfl
 split_ifs
 · rw [n7]; positivity
 · exact xc9 r hr s hs l h
lemma kc (l₀:L.lattice) (z:ℂ) :
   zeta L z=qm L l₀ z+ye l₀ z:=by
 have h:=((qc L l₀).hasSum (x:=z)).add
   (hasSum_ite_eq l₀ (ye l₀ z))
 refine (xlh L z).unique ?_
 convert h using 1
 funext l
 by_cases hl:l=l₀
 · simp [hl]
 · simp [hl]
lemma xab (l₀:L.lattice):Co (qm L l₀) l₀:=by
 have hU:IsOpen (L.lattice \ {(l₀:ℂ)}:Se ℂ)ᶜ:=L.isOpen_compl_lattice_sdiff
 have hd:Dn ℂ (qm L l₀) (L.lattice \ {(l₀:ℂ)}:Se ℂ)ᶜ:=by
   refine (qc L l₀).tendstoLocallyUniformlyOn.differentiableOn
     (.of_forall fun s↦.fun_sum fun l _↦?_) hU
   intro x hx
   split_ifs with hl
   · exact dW _
   · have hxl:x - l≠0:=by
       intro e
       have hxe:x=l:=s5.mp e
       apply hx
       refine ⟨hxe ▸ l.property,?_⟩
       rw [mV,hxe]
       exact fun h'↦hl (Sb h')
     exact (vr l x hxl).differentiableAt.differentiableWithinAt
 exact ((hd _ (by simp)).differentiableAt (hU.mem_nhds (by simp))).continuousAt
lemma xh2 {ω:ℂ} (hω:ω∈L.lattice) (z:ℂ) :
   zeta L (z+ω)=zeta L z+eta L ω:=by
 by_cases hz:z∉L.lattice
 · exact wv L hω hz
 replace hz:=not_not.mp hz
 set l₀:L.lattice:=⟨z,hz⟩
 set l₁:L.lattice:=⟨z+ω,Ad hz hω⟩
 let G:ℂ→ℂ:=fun w↦qm L l₁ (w+ω) - qm L l₀ w +
   (1/(z+ω)+(w+ω)/(z+ω)^2 - 1/z - w/z^2) - eta L ω
 have hG:∀ w,zeta L (w+ω) - zeta L w - eta L ω=G w:=by
   intro w
   rw [kc L l₁ (w+ω),kc L l₀ w]
   simp only [G,ye,l₀,l₁]
   rw [show w+ω - (z+ω)=w - z by ring]
   ring
 have hc:Co G z:=by
   have h1:Co (fun w↦qm L l₁ (w+ω)) z :=
     (xab L l₁).comp (f:=fun w↦w+ω) (cd.add_const ω)
   have h2:Co (qm L l₀) z:=xab L l₀
   exact ((h1.sub h2).add (by fun_prop)).sub c2
 have hev:G =ᶠ[𝓝[≠] z] fun _↦0:=by
   have:=L.compl_lattice_sdiff_singleton_mem_nhds z
   filter_upwards [nh this,sW] with w hw hwz
   have hw':w∉L.lattice:=fun h↦hw ⟨h,hwz⟩
   rw [← hG,wv L hω hw']
   ring
 have hlim:Te G (𝓝[≠] z) (𝓝 (G z)):=hc.tendsto.mono_left nh
 have h0:G z=0:=ti hlim (tendsto_const_nhds.congr' hev.symm)
 have:=hG z
 rw [h0] at this
 linear_combination this
end LSG.W0
end
end
section
open Complex MeasureTheory intervalIntegral Set
open scoped Real ComplexConjugate Interval
noncomputable section
namespace LSG.W0
def qe (F:ℂ→ℂ) (z w:ℂ):ℂ :=
 (∫ x:ℝ in z.re..w.re,F (x+z.im*I)) - (∫ x:ℝ in z.re..w.re,F (x+w.im*I)) +
   I • (∫ y:ℝ in z.im..w.im,F (w.re+y*I)) - I • (∫ y:ℝ in z.im..w.im,F (z.re+y*I))
lemma xgi {F:ℂ→ℂ} {z w:ℂ}
   (H:Dn ℂ F ([[z.re,w.re]] ×ℂ [[z.im,w.im]])):qe F z w=0 :=
 Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w H
lemma j7 {F:ℂ→ℂ} {s t:ℝ} {g:ℝ→ℂ} (hg:Ct g)
   (hF:∀ x∈[[s,t]],Co F (g x)) :
   Iv (fun x => F (g x)) Me s t :=
 iW fun x hx => ((hF x hx).comp hg.continuousAt).continuousWithinAt
lemma xj6 {F₁ F₂:ℂ→ℂ} {z w:ℂ}
   (h₁:∀ p∈[[z.re,w.re]] ×ℂ [[z.im,w.im]],
     (p.re=z.re∨p.re=w.re∨p.im=z.im∨p.im=w.im)→ Co F₁ p)
   (h₂:∀ p∈[[z.re,w.re]] ×ℂ [[z.im,w.im]],
     (p.re=z.re∨p.re=w.re∨p.im=z.im∨p.im=w.im)→ Co F₂ p) :
   qe (fun p => F₁ p+F₂ p) z w=qe F₁ z w+qe F₂ z w:=by
 have hz:z.im∈[[z.im,w.im]]:=lV
 have hw:w.im∈[[z.im,w.im]]:=right_mem_uIcc
 have hz':z.re∈[[z.re,w.re]]:=lV
 have hw':w.re∈[[z.re,w.re]]:=right_mem_uIcc
 have hor:∀ (F:ℂ→ℂ),(∀ p∈[[z.re,w.re]] ×ℂ [[z.im,w.im]],
     (p.re=z.re∨p.re=w.re∨p.im=z.im∨p.im=w.im)→ Co F p) →
     ∀ c∈({z.im,w.im}:Se ℝ),
     Iv (fun x:ℝ => F (x+c*I)) Me z.re w.re:=by
   intro F hF c hc
   refine j7 (g:=fun x:ℝ => (x:ℂ)+c*I) (by fun_prop) ?_
   intro x hx
   rcases hc with rfl | rfl
   · exact hF _ (by simp [aq,hx,hz]) (by simp)
   · exact hF _ (by simp [aq,hx,hw]) (by simp)
 have ver:∀ (F:ℂ→ℂ),(∀ p∈[[z.re,w.re]] ×ℂ [[z.im,w.im]],
     (p.re=z.re∨p.re=w.re∨p.im=z.im∨p.im=w.im)→ Co F p) →
     ∀ c∈({z.re,w.re}:Se ℝ),
     Iv (fun y:ℝ => F (c+y*I)) Me z.im w.im:=by
   intro F hF c hc
   refine j7 (g:=fun y:ℝ => (c:ℂ)+y*I) (by fun_prop) ?_
   intro y hy
   rcases hc with rfl | rfl
   · exact hF _ (by simp [aq,hy,hz']) (by simp)
   · exact hF _ (by simp [aq,hy,hw']) (by simp)
 unfold qe
 rw [i0 (hor F₁ h₁ _ (by simp)) (hor F₂ h₂ _ (by simp)),
   i0 (hor F₁ h₁ _ (by simp)) (hor F₂ h₂ _ (by simp)),
   i0 (ver F₁ h₁ _ (by simp)) (ver F₂ h₂ _ (by simp)),
   i0 (ver F₁ h₁ _ (by simp)) (ver F₂ h₂ _ (by simp))]
 simp only [smul_add]
 ring
lemma xhr {c d:ℂ} {x:ℝ} (h:c+x*d∈slitPlane) :
   Ha (fun t:ℝ => l3 (c+t*d)) ((c+x*d)⁻¹*d) x:=by
 have h1:Ha (fun w:ℂ => l3 (c+w*d)) ((c+x*d)⁻¹*d) (x:ℂ):=by
   have:=(hasDerivAt_log h).comp (x:ℂ) (((h5 (x:ℂ)).mul_const d).const_add c)
   simpa [cq] using this
 exact h1.comp_ofReal
lemma k1 {c d:ℂ} {s t:ℝ} (hd:d≠0)
   (h:∀ x∈[[s,t]],c+x*d∈slitPlane) :
   ∫ x:ℝ in s..t,(c+x*d)⁻¹=d⁻¹*(l3 (c+t*d) - l3 (c+s*d)):=by
 have hcont:∀ x∈[[s,t]],c+x*d≠0:=fun x hx => slitPlane_ne_zero (h x hx)
 have:=iq (fun x hx => xhr (h x hx))
   (iW (u:=fun x:ℝ => (c+x*d)⁻¹*d) (by
     refine ContinuousOn.mul ?_ cO
     exact ContinuousOn.inv₀ (by fun_prop) hcont))
 rw [dZ] at this
 rw [← this,mc _ d,← m1,iP hd,oe]
lemma xj5 {a b:ℝ} (ha:0<a) (hb:0<b) :
   qe (fun z => z⁻¹) ⟨-a,-b⟩ ⟨a,b⟩=2*π*I:=by
 unfold qe
 simp only
 have hB:∫ x:ℝ in (-a)..a,((x:ℂ)+((-b:ℝ):ℂ)*I)⁻¹ =
     l3 (((-b:ℝ):ℂ)*I+a) - l3 (((-b:ℝ):ℂ)*I+(-a:ℝ)):=by
   have:=k1 (c:=((-b:ℝ):ℂ)*I) (d:=1) (s:=-a) (t:=a) o0
     (fun x _ => by rw [aF]; right; simp; linarith)
   simpa [a9] using this
 have hT:∫ x:ℝ in (-a)..a,((x:ℂ)+(b:ℂ)*I)⁻¹ =
     l3 ((b:ℂ)*I+a) - l3 ((b:ℂ)*I+(-a:ℝ)):=by
   have:=k1 (c:=(b:ℂ)*I) (d:=1) (s:=-a) (t:=a) o0
     (fun x _ => by rw [aF]; right; simp; linarith)
   simpa [a9] using this
 have hR:∫ y:ℝ in (-b)..b,((a:ℂ)+y*I)⁻¹ =
     I⁻¹*(l3 ((a:ℂ)+b*I) - l3 ((a:ℂ)+(-b:ℝ)*I)) :=
   k1 Iz (fun x _ => by rw [aF]; left; simpa using ha)
 have hL:∫ y:ℝ in (-b)..b,(((-a:ℝ):ℂ)+y*I)⁻¹ =
     I⁻¹*(l3 ((a:ℂ)+(-b:ℝ)*I) - l3 ((a:ℂ)+b*I)):=by
   have:=k1 (c:=(a:ℂ)) (d:=-I) (s:=-b) (t :=
     b) (neg_ne_zero.mpr Iz)
     (fun x _ => by rw [aF]; left; simpa using ha)
   have e:∀ y:ℝ,(((-a:ℝ):ℂ)+y*I)⁻¹=-((a:ℂ)+y*-I)⁻¹:=by
     intro y; rw [← i4]; congr 1; push_cast; ring
   simp_rw [e,eE,this]
   push_cast
   rw [i4]
   ring_nf
 rw [hB,hT,hR,hL]
 set p:ℂ:=(a:ℂ)+b*I with hp
 have hpre:p.re=a:=by simp [hp]
 have hpim:p.im=b:=by simp [hp]
 have e1:((-b:ℝ):ℂ)*I+a=conj p:=by
   apply et <;> simp [hp]
 have e2:((-b:ℝ):ℂ)*I+(-a:ℝ)=-p:=by
   apply et <;> simp [hp]
 have e3:(b:ℂ)*I+a=p:=by rw [hp]; ring
 have e4:(b:ℂ)*I+(-a:ℝ)=-conj p:=by
   apply et <;> simp [hp]
 have e5:(a:ℂ)+(-b:ℝ)*I=conj p:=by
   apply et <;> simp [hp]
 rw [e1,e2,e3,e4,e5]
 have hargp:arg p≠π:=by
   intro h
   have:=Complex.arg_eq_pi_iff.mp h
   linarith [this.2,hpim]
 have harg1:arg (conj p)=-arg p:=by rw [arg_conj,ite_eq_right_iff.mpr (fun h =>
   a3 h hargp)]
 have harg2:arg (-p)=arg p - π:=arg_neg_eq_arg_sub_pi_of_im_pos (by rw [hpim]; exact hb)
 have harg3:arg (-conj p)=-arg p+π:=by
   rw [arg_neg_eq_arg_add_pi_of_im_neg (by simp [hpim,hb]),harg1]
 have hn1:‖conj p‖=‖p‖:=nj p
 have hn2:‖-p‖=‖p‖:=ng p
 have hn3:‖-conj p‖=‖p‖:=by rw [ng,hn1]
 have key:l3 (-conj p) - l3 (-p)+l3 p - l3 (conj p)=2*π*I:=by
   apply et
   · simp only [sT,a8,log_re,hn1,hn2,hn3]
     simp
   · simp only [sS,a7,log_im,harg1,harg2,harg3]
     simp
     ring
 simp only [s7,← m1,aR Iz,oe]
 linear_combination key
end LSG.W0
end
end
section
open Complex Filter Topology PeriodPair Real
namespace LSG.W0
variable (L:Pe)
lemma xb4 {ω:ℂ} (hω:ω∈L.lattice) (k:ℤ):(k:ℂ)*ω∈L.lattice:=by
 simpa [zs] using L.lattice.smul_mem k hω
lemma xla {ω:ℂ} (hω:ω∈L.lattice) (k:ℕ):(k:ℂ)*ω∈L.lattice:=by
 simpa using (xb4 L) hω k
lemma xme:L.ω₁≠0:=by simpa using L.indep.ne_zero 0
lemma xot:L.ω₂≠0:=by simpa using L.indep.ne_zero 1
lemma xjh:(L.lattice:Se ℂ).Countable:=by
 have:(L.lattice:Se ℂ)⊆rg (fun p:ℤ × ℤ => (p.1:ℂ)*L.ω₁+p.2*L.ω₂):=by
   intro x hx
   obtain ⟨m,n,h⟩:=PP.mp hx
   exact ⟨(m,n),h⟩
 exact (Set.countable_range _).mono this
lemma kj:IsPreconnected (L.lattice:Se ℂ)ᶜ :=
 ((xjh L).isConnected_compl_of_one_lt_rank
   (by rw [rk]; norm_num)).isPreconnected
lemma x3:IsOpen (L.lattice:Se ℂ)ᶜ:=L.isClosed_lattice.isOpen_compl
lemma vi (M:ℝ):∃ z,z∉L.lattice∧M<‖℘[L] z‖:=by
 have hc:Co (L.weierstrassPExcept 0) 0 :=
   (L.analyticAt_weierstrassPExcept 0).continuousAt
 obtain ⟨δ₁,hδ₁,hb⟩:=Metric.continuousAt_iff.mp hc 1 one_pos
 obtain ⟨δ₂,hδ₂,hball⟩:=dQ.mp (L.compl_lattice_sdiff_singleton_mem_nhds 0)
 set B:=‖(L.weierstrassPExcept 0) 0‖+1
 have hB:0≤B:=by positivity
 set A:=|M|+B+2
 have hA:2≤A:=by have:=ag M; linarith
 set t:ℝ:=Mi (Mi δ₁ δ₂/2) (1/A)
 have hδ:0<Mi δ₁ δ₂:=lt_min hδ₁ hδ₂
 have ht0:0<t:=lt_min (by positivity) (by positivity)
 have htδ:t<Mi δ₁ δ₂:=lE (mF _ _) (by linarith)
 have htA:t≤1/A:=mv _ _
 have htn:‖(t:ℂ)‖=t:=by simp [ao ht0]
 have ht1:‖(t:ℂ)‖<δ₁:=by rw [htn]; exact l6 htδ (mF _ _)
 have ht2:‖(t:ℂ)‖<δ₂:=by rw [htn]; exact l6 htδ (mv _ _)
 have hnot:(t:ℂ)∉L.lattice:=by
   have:=hball (show (t:ℂ)∈b0 0 δ₂ by
     rw [aJ,dh]; exact ht2)
   simp only [br,Set.mem_sdiff,mV,not_and,not_not] at this
   intro hm
   have:=this hm
   exact (ne_of_gt ht0) (by exact_mod_cast this)
 refine ⟨t,hnot,?_⟩
 have hbd:‖(L.weierstrassPExcept 0) t‖≤B:=by
   have:=hb (x:=(t:ℂ)) (by rw [dh]; exact ht1)
   rw [dist_eq_norm] at this
   have:=norm_le_norm_add_norm_sub' (L.weierstrassPExcept 0 t) (L.weierstrassPExcept 0 0)
   simp only [B]
   linarith
 have hdecomp:℘[L] t=(L.weierstrassPExcept 0) t+1/(t:ℂ)^2:=by
   rw [← L.weierstrassPExcept_add ⟨0,L.lattice.zero_mem⟩]; simp
 have hinv:A≤1/t^2:=by
   have h1:A*t≤1:=by rw [ld (by linarith)] at htA; linarith
   have ht1':t≤1:=by
     have:1/A≤1:=by rw [d1 (by linarith)]; linarith
     linarith
   rw [ld (by positivity)]
   nlinarith
 have hnorm:‖1/(t:ℂ)^2‖=1/t^2:=by
   simp [np,ao ht0]
 rw [hdecomp]
 have:=nH (1/(t:ℂ)^2) (-(L.weierstrassPExcept 0) t)
 rw [sub_neg_eq_add,ng,hnorm,a9] at this
 have hM:=lN M
 linarith
lemma xb5:(℘[L] '' (L.lattice:Se ℂ)ᶜ).Infinite:=by
 intro hfin
 obtain ⟨R,hR⟩:=isBounded_iff_forall_norm_le.mp hfin.isBounded
 obtain ⟨z,hz,hM⟩:=(vi L) R
 exact a3 (hR _ ⟨z,hz,rf⟩) (not_le.mpr hM)
lemma za {z:ℂ} (hz:z∉L.lattice) :
   Ha ℘[L] (℘'[L] z) z:=by
 have:=(L.differentiableOn_weierstrassP.differentiableAt
   ((x3 L).mem_nhds hz)).hasDerivAt
 rwa [L.deriv_weierstrassP] at this
lemma vw {z:ℂ} (hz:z∉L.lattice) :
   De ℂ ℘'[L] z :=
 L.differentiableOn_derivWeierstrassP.differentiableAt ((x3 L).mem_nhds hz)
lemma jc {z₀:ℂ} (hz₀:z₀∉L.lattice) :
   ¬ (℘'[L] =ᶠ[𝓝 z₀] 0):=by
 intro h
 have hEq:=L.analyticOnNhd_derivWeierstrassP.eqOn_zero_of_preconnected_of_eventuallyEq_zero
   (kj L) hz₀ h
 have hconst:∀ x∈(L.lattice:Se ℂ)ᶜ,℘[L] x=℘[L] z₀:=fun x hx =>
   (x3 L).is_const_of_deriv_eq_zero (kj L)
     L.differentiableOn_weierstrassP (by intro y hy; simp [hEq hy]) hx hz₀
 obtain ⟨z,hz,hM⟩:=(vi L) ‖℘[L] z₀‖
 rw [hconst z hz] at hM
 exact lJ _ hM
lemma z9 {z:ℂ} (hz:z∉L.lattice) :
   Ha ℘'[L] (6*℘[L] z^2 - L.g₂/2) z:=by
 have key:∀ w,w∉L.lattice →
     ℘'[L] w*(di ℘'[L] w - (6*℘[L] w^2 - L.g₂/2))=0:=by
   intro w hw
   have h1:Ha (fun x => ℘'[L] x^2) (↑2*℘'[L] w^(2 - 1)*di ℘'[L] w) w :=
     ((vw L) hw).hasDerivAt.pow 2
   have hP:=(za L) hw
   have h2:Ha (fun x => 4*℘[L] x^3 - L.g₂*℘[L] x - L.g₃)
       (4*(↑3*℘[L] w^(3 - 1)*℘'[L] w) - L.g₂*℘'[L] w) w :=
     (((hP.pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃
   have hev:(fun x => ℘'[L] x^2) =ᶠ[𝓝 w] (fun x => 4*℘[L] x^3 - L.g₂*℘[L] x - L.g₃):=by
     filter_upwards [(x3 L).mem_nhds hw] with x hx
     exact L.derivWeierstrassP_sq x hx
   have:=h1.unique (h2.congr_of_eventuallyEq hev)
   norm_num at this
   linear_combination this/2
 set F:ℂ→ℂ:=fun w => di ℘'[L] w - (6*℘[L] w^2 - L.g₂/2) with hF
 have hFa:Aa ℂ F z:=by
   have h1:=(L.analyticOnNhd_derivWeierstrassP z hz).deriv
   have h2:=L.analyticOnNhd_weierstrassP z hz
   exact h1.sub ((ay.mul (h2.pow 2)).sub ay)
 have hne:∀ᶠ w in 𝓝[≠] z,℘'[L] w≠0 :=
   (L.analyticOnNhd_derivWeierstrassP z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left
     ((jc L) hz)
 have hU:∀ᶠ w in 𝓝[≠] z,w∉L.lattice :=
   nh ((x3 L).mem_nhds hz)
 have hfreq:∃ᶠ w in 𝓝[≠] z,F w=0:=by
   refine (hne.and hU).mono ?_ |>.frequently
   rintro w ⟨h1,h2⟩
   exact (mq.mp (key w h2)).resolve_left h1
 have hFz:F z=0:=(hFa.frequently_zero_iff_eventually_zero.mp hfreq).self_of_nhds
 have hd:=((vw L) hz).hasDerivAt
 rwa [s5.mp hFz] at hd
lemma xan {ω:ℂ} (hω:ω∈L.lattice):℘'[L] (ω/2)=0:=by
 have h1:℘'[L] (ω/2)=℘'[L] (-(ω/2)):=by
   rw [← L.derivWeierstrassP_sub_coe (ω/2) ⟨ω,hω⟩]
   congr 1; ring
 rw [L.derivWeierstrassP_neg] at h1
 linear_combination h1/2
lemma xd5 {ω:ℂ} (hω:ω∈L.lattice) (h2:ω/2∉L.lattice) :
   4*℘[L] (ω/2)^3 - L.g₂*℘[L] (ω/2) - L.g₃=0:=by
 have:=L.derivWeierstrassP_sq (ω/2) h2
 rw [(xan L) hω] at this
 linear_combination -this
end LSG.W0
end
section
open Module Filter Complex MeasureTheory intervalIntegral Set
open scoped Topology Real Interval
noncomputable section
namespace LSG.W0
open PeriodPair
variable (L:Pe)
lemma xb7 (l₀:L.lattice) :
   Dn ℂ (qm L l₀) (L.lattice \ {(l₀:ℂ)}:Se ℂ)ᶜ:=by
 refine (qc L l₀).tendstoLocallyUniformlyOn.differentiableOn
   (.of_forall fun s↦.fun_sum fun l _↦?_) L.isOpen_compl_lattice_sdiff
 intro x hx
 split_ifs with hl
 · exact dW _
 · have hxl:x - l≠0:=by
     intro e
     have hxe:x=l:=s5.mp e
     apply hx
     refine ⟨hxe ▸ l.property,?_⟩
     rw [mV,hxe]
     exact fun h'↦hl (Sb h')
   exact (vr l x hxl).differentiableAt.differentiableWithinAt
lemma wg {w:ℂ} (hw:w∉L.lattice∨w=0) :
   De ℂ (qm L 0) w:=by
 refine (xb7 L 0 w ?_).differentiableAt
   (L.isOpen_compl_lattice_sdiff.mem_nhds ?_) <;>
 · rintro ⟨h1,h2⟩
   rcases hw with hw | hw
   · exact hw h1
   · exact h2 (by simp [hw])
lemma kk (w:ℂ):zeta L w=qm L 0 w+w⁻¹:=by
 rw [kc L 0 w]
 simp [ye]
lemma xdn {α β:ℂ} (hα:α∈L.lattice) (hβ:β∈L.lattice)
   (hspan:∀ l∈L.lattice,∃ m n:ℤ,l=m*α+n*β) (him:0<(β/α).im) :
   eta L α*β - eta L β*α=2*π*I:=by
 have hα0:α≠0:=by rintro rfl; simp at him
 set τ:=β/α with hτ
 set b:=τ.im/2 with hb_def
 have hb:0<b:=by positivity
 have hατ:α*τ=β:=by rw [hτ]; field_simp
 set c:=α*eta L β - eta L α*β with hc
 set f:ℂ→ℂ:=fun z => α*zeta L (α*z) - α*eta L α*z with hf
 set G:ℂ→ℂ:=fun z => α*qm L 0 (α*z) - α*eta L α*z with hG
 have hfG:f=fun z => G z+z⁻¹:=by
   funext z
   simp only [hf,hG]
   rw [kk,mul_inv,mA,mul_inv_cancel_left₀ hα0]
   ring
 have hf1:∀ z,f (z+1)=f z:=by
   intro z
   simp only [hf]
   rw [mA,m5,xh2 L hα]
   ring
 have hfτ:∀ z,f (z+τ)=f z+c:=by
   intro z
   simp only [hf,hc]
   rw [mA,hατ,xh2 L hβ,mA (α*eta L α),← hατ]
   ring
 have hmem:∀ z:ℂ,α*z∈L.lattice→∃ m n:ℤ,z=m+n*τ:=by
   intro z hz
   obtain ⟨m,n,hmn⟩:=hspan _ hz
   refine ⟨m,n,?_⟩
   rw [hτ]
   field_simp
   linear_combination hmn
 have hpole:∀ z:ℂ,z.re∈ic (-1/2:ℝ) (1/2)→z.im∈ic (-b) b →
     α*z∈L.lattice→z=0:=by
   intro z hre him' hz
   obtain ⟨m,n,rfl⟩:=hmem z hz
   have hi:((m:ℂ)+n*τ).im=n*(2*b):=by
     simp only [a7,iG,mB,iH,Ml,a2,ze]
     rw [hb_def]; ring
   rw [hi] at him'
   have hn:n=0:=by
     have h1:(n:ℝ)*(2*b)≤b:=him'.2
     have h2:-b≤(n:ℝ)*(2*b):=him'.1
     have h3:(n:ℝ)<1:=by nlinarith
     have h4:(-1:ℝ)<n:=by nlinarith
     have:n<1:=by exact_mod_cast h3
     have:-1<n:=by exact_mod_cast h4
     omega
   subst hn
   have hr:((m:ℂ)+((0:ℤ):ℂ)*τ).re=m:=by simp
   rw [hr] at hre
   have hm:m=0:=by
     have h3:(m:ℝ)<1:=by linarith [hre.2]
     have h4:(-1:ℝ)< m:=by linarith [hre.1]
     have:m<1:=by exact_mod_cast h3
     have:-1< m:=by exact_mod_cast h4
     omega
   subst hm
   simp
 have hline:∀ z:ℂ,(z.im=-b∨z.im=b)→α*z∉L.lattice:=by
   intro z hz hzm
   obtain ⟨m,n,rfl⟩:=hmem z hzm
   have hi:((m:ℂ)+n*τ).im=n*(2*b):=by
     simp only [a7,iG,mB,iH,Ml,a2,ze]
     rw [hb_def]; ring
   rw [hi] at hz
   rcases hz with hz | hz
   · have:(n:ℝ)*2=-1:=by nlinarith
     have:n*2=-1:=by exact_mod_cast this
     omega
   · have:(n:ℝ)*2=1:=by nlinarith
     have:n*2=1:=by exact_mod_cast this
     omega
 have hfcont:∀ z:ℂ,α*z∉L.lattice→ Co f z:=by
   intro z hz
   have h1:De ℂ (zeta L) (α*z) :=
     (v6 L _ hz).differentiableAt ((isOpen_compl_coe_lattice L).mem_nhds hz)
   have:De ℂ f z:=by
     simp only [hf]
     fun_prop
   exact this.continuousAt
 set z₀:ℂ:=⟨-1/2,-b⟩
 set w₀:ℂ:=⟨1/2,b⟩
 have hrect:∀ p∈[[z₀.re,w₀.re]] ×ℂ [[z₀.im,w₀.im]],
     p.re∈ic (-1/2:ℝ) (1/2)∧p.im∈ic (-b) b:=by
   intro p hp
   rw [aq] at hp
   simp only [z₀,w₀] at hp
   rw [uI (by norm_num),uI (by linarith)] at hp
   exact hp
 have hGd:∀ p∈[[z₀.re,w₀.re]] ×ℂ [[z₀.im,w₀.im]],De ℂ G p:=by
   intro p hp
   obtain ⟨h1,h2⟩:=hrect p hp
   have hz:α*p∉L.lattice∨α*p=0:=by
     by_cases h:α*p∈L.lattice
     · right; rw [hpole p h1 h2 h,Mu]
     · left; exact h
   have:=wg L hz
   simp only [hG]
   fun_prop
 have hGzero:qe G z₀ w₀=0 :=
   xgi fun p hp => (hGd p hp).differentiableWithinAt
 have hinv:qe (fun z => z⁻¹) z₀ w₀=2*π*I:=by
   have:=xj5 (a:=1/2) (b:=b) (by norm_num) hb
   convert this using 2
   simp [z₀]
   norm_num
 have hbd_ne:∀ p∈[[z₀.re,w₀.re]] ×ℂ [[z₀.im,w₀.im]],
     (p.re=z₀.re∨p.re=w₀.re∨p.im=z₀.im∨p.im=w₀.im)→p≠0:=by
   rintro p - h rfl
   simp only [z0,zi,z₀,w₀] at h
   rcases h with h | h | h | h <;> linarith
 have hsplit:qe f z₀ w₀=2*π*I:=by
   rw [hfG,xj6 (fun p hp _ => (hGd p hp).continuousAt)
     (fun p hp hb' => continuousAt_inv₀ (hbd_ne p hp hb')),hGzero,hinv,ze]
 have hver:(∫ y:ℝ in z₀.im..w₀.im,f (w₀.re+y*I)) =
     ∫ y:ℝ in z₀.im..w₀.im,f (z₀.re+y*I):=by
   refine ik fun y _ => ?_
   rw [← hf1 ((z₀.re:ℂ)+y*I)]
   congr 1
   simp only [z₀,w₀]
   push_cast
   ring
 set g:ℝ→ℂ:=fun x => f (x+z₀.im*I) with hg
 have hgper:Function.Periodic g 1:=by
   intro x
   simp only [hg]
   rw [← hf1 ((x:ℂ)+z₀.im*I)]
   congr 1
   push_cast
   ring
 have hgcont:Ct g:=by
   refine continuous_iff_continuousAt.mpr fun x => ?_
   have:Co f ((x:ℂ)+z₀.im*I) :=
     hfcont _ (hline _ (Oi (by simp [z₀])))
   exact this.comp (g:=f) (f:=fun x:ℝ => (x:ℂ)+z₀.im*I) (by fun_prop)
 have htop:(∫ x:ℝ in z₀.re..w₀.re,f (x+w₀.im*I)) =
     (∫ x:ℝ in z₀.re..w₀.re,f (x+z₀.im*I))+c:=by
   have e:∀ x:ℝ,f (x+w₀.im*I)=g (x - τ.re)+c:=by
     intro x
     simp only [hg]
     rw [← hfτ]
     congr 1
     apply et
     · simp [z₀,w₀,hb_def]
     · simp [z₀,w₀,hb_def]
       ring
   simp_rw [e]
   have hint:Iv (fun x => g (x - τ.re)) Me z₀.re w₀.re :=
     (hgcont.comp (dM τ.re)).intervalIntegrable _ _
   rw [i0 hint _root_.intervalIntegrable_const,integral_comp_sub_right,
       i8]
   have hw:w₀.re - τ.re=(z₀.re - τ.re)+1:=by simp [z₀,w₀]; ring
   have hw':w₀.re=z₀.re+1:=by simp [z₀,w₀]; norm_num
   rw [hw,hgper.intervalIntegral_add_eq (z₀.re - τ.re) z₀.re,← hw']
   have h1:w₀.re - z₀.re=1:=by simp [z₀,w₀]; norm_num
   rw [h1,one_smul]
 have hper:qe f z₀ w₀=-c:=by
   unfold qe
   rw [hver,htop]
   ring
 rw [hper] at hsplit
 rw [hc] at hsplit
 linear_combination hsplit
lemma xl2:(L.ω₂/L.ω₁).im≠0:=by
 intro h
 have h1:=xme L
 set t:=(L.ω₂/L.ω₁).re
 have ht:L.ω₂/L.ω₁=(t:ℂ):=et (by simp [t]) (by simp [h])
 have hω:L.ω₂=t*L.ω₁:=by rw [← ht]; field_simp
 have:=Li.mp L.indep t (-1) (by
   simp only [rl,hω]; push_cast; ring)
 norm_num at this
lemma xcq (h:0<(L.ω₂/L.ω₁).im) :
   eta L L.ω₁*L.ω₂ - eta L L.ω₂*L.ω₁=2*π*I :=
 xdn L L.ω₁_mem_lattice L.ω₂_mem_lattice
   (fun l hl => by obtain ⟨m,n,h⟩:=PP.mp hl; exact ⟨m,n,h.symm⟩) h
lemma xim (h:(L.ω₂/L.ω₁).im<0) :
   eta L L.ω₁*L.ω₂ - eta L L.ω₂*L.ω₁=-(2*π*I):=by
 have h':0<(L.ω₁/L.ω₂).im:=by
   have:L.ω₁/L.ω₂=(L.ω₂/L.ω₁)⁻¹:=by rw [inv_div]
   rw [this,inv_im,neg_div]
   apply neg_pos.mpr
   apply div_neg_of_neg_of_pos h
   rw [normSq_pos]
   intro h0
   rw [h0] at h
   simp at h
 have:=xdn L L.ω₂_mem_lattice L.ω₁_mem_lattice
   (fun l hl => by
     obtain ⟨m,n,h⟩:=PP.mp hl
     exact ⟨n,m,by rw [← h]; ring⟩) h'
 linear_combination -this
lemma xoo :
   eta L L.ω₁*L.ω₂ - eta L L.ω₂*L.ω₁ =
     2*π*I*(if 0<(L.ω₂/L.ω₁).im then 1 else -1):=by
 split_ifs with h
 · rw [m5]; exact xcq L h
 · rw [xim L (lU (not_lt.mp h) (xl2 L))]
   ring
lemma xkg:eta L L.ω₁*L.ω₂ - eta L L.ω₂*L.ω₁≠0:=by
 rw [xoo]
 have hπ:(π:ℂ)≠0:=oz.mpr pG
 split_ifs <;> simp [hπ,Iz]
end LSG.W0
end
end
section
open Module Filter Complex Set
open scoped Topology
noncomputable section
namespace LSG.W0
open PeriodPair
def LocBdd (f:ℂ→ℂ) (s:ℂ):Prop:=∃ M:ℝ,∀ᶠ u in 𝓝[≠] s,‖f u‖≤M
def Discr (S:Se ℂ):Prop:=∀ x,∀ᶠ y in 𝓝[≠] x,y∉S
section LocBdd
variable {f g:ℂ→ℂ} {s:ℂ}
lemma LocBdd.of_continuousAt (h:Co f s):LocBdd f s:=by
 refine ⟨‖f s‖+1,nh ?_⟩
 exact (h.norm.eventually (Iio_mem_nhds (lt_add_one _))).mono fun u hu => le_of_lt hu
lemma LocBdd.congr (h:LocBdd f s) (hfg:∀ᶠ u in 𝓝[≠] s,f u=g u):LocBdd g s:=by
 obtain ⟨M,hM⟩:=h
 exact ⟨M,(hM.and hfg).mono fun u hu => hu.2 ▸ hu.1⟩
lemma LocBdd.sub (hf:LocBdd f s) (hg:LocBdd g s):LocBdd (fun u => f u - g u) s:=by
 obtain ⟨M,hM⟩:=hf
 obtain ⟨N,hN⟩:=hg
 exact ⟨M+N,(hM.and hN).mono fun u hu => (n4 _ _).trans (a1 hu.1 hu.2)⟩
lemma LocBdd.mul (hf:LocBdd f s) (hg:LocBdd g s):LocBdd (fun u => f u*g u) s:=by
 obtain ⟨M,hM⟩:=hf
 obtain ⟨N,hN⟩:=hg
 refine ⟨Ma M 0*Ma N 0,(hM.and hN).mono fun u hu => ?_⟩
 rw [n0]
 exact m0 (hu.1.trans (la _ _)) (hu.2.trans (la _ _)) (nm _)
   (lh _ _)
lemma xco (s ω:ℂ):Te (fun u => u - ω) (𝓝[≠] (s+ω)) (𝓝[≠] s):=by
 refine td _ ?_ ?_
 · have:=(dM ω).tendsto (s+ω)
   simp only [bL] at this
   exact this.mono_left nh
 · refine eW fun u hu => ?_
   simp only [br,mV] at hu ⊢
   intro h
   exact hu (by rw [← h]; ring)
lemma xh6 (s:ℂ):Te (fun u => -u) (𝓝[≠] (-s)) (𝓝[≠] s):=by
 refine td _ ?_ ?_
 · have:=continuous_neg.tendsto (-s)
   simp only [neg_neg] at this
   exact this.mono_left nh
 · refine eW fun u hu => ?_
   simp only [br,mV] at hu ⊢
   intro h
   exact hu (by rw [← h]; ring)
lemma LocBdd.of_periodic {ω:ℂ} (hper:∀ u,f (u+ω)=f u) (h:LocBdd f s) :
   LocBdd f (s+ω):=by
 obtain ⟨M,hM⟩:=h
 refine ⟨M,((xco s ω).eventually hM).mono fun u hu => ?_⟩
 have:=hper (u - ω)
 rw [sN] at this
 rw [this]; exact hu
lemma LocBdd.of_even (heven:∀ u,f (-u)=f u) (h:LocBdd f s):LocBdd f (-s):=by
 obtain ⟨M,hM⟩:=h
 refine ⟨M,((xh6 s).eventually hM).mono fun u hu => ?_⟩
 have:=heven u
 rwa [this] at hu
end LocBdd
lemma wc {F₁ F₂:ℂ→ℂ} {u:ℂ} (h₁:Co F₁ u)
   (h₂:Co F₂ u) (h:∀ᶠ v in 𝓝[≠] u,F₁ v=F₂ v):F₁ u=F₂ u :=
 ti ((h₁.tendsto.mono_left nh).congr' h)
   (h₂.tendsto.mono_left nh)
section Discr
variable (L:Pe)
lemma Discr.union {S T:Se ℂ} (hS:Discr S) (hT:Discr T):Discr (S ∪ T):=fun x =>
 ((hS x).and (hT x)).mono fun _ hy h => h.elim hy.1 hy.2
lemma Discr.eventually_nhds {S:Se ℂ} (hS:Discr S) {x:ℂ} (hx:x∉S) :
   ∀ᶠ y in 𝓝 x,y∉S:=by
 have:=hS x
 rw [eh] at this
 filter_upwards [this] with y hy
 by_cases h:y=x
 · rw [h]; exact hx
 · exact hy h
lemma Discr.exists_notMem {S:Se ℂ} (hS:Discr S):∃ u,u∉S:=(hS 0).exists
lemma xj0 {c:ℂ} (hc:c≠0) (d:ℂ):Discr {u | c*u+d∈L.lattice}:=by
 intro x
 have h1:=L.compl_lattice_sdiff_singleton_mem_nhds (c*x+d)
 have h2:Te (fun u => c*u+d) (𝓝 x) (𝓝 (c*x+d)) :=
   ((cG.mul continuous_id).add cG).tendsto x
 filter_upwards [nh (h2.eventually h1),sW] with u hu hux
 intro hmem
 apply hu
 refine ⟨hmem,fun h => hux ?_⟩
 simp only [mV,add_left_inj] at h ⊢
 exact aB hc h
lemma xnz (a:ℂ):Discr {u | u - a∈L.lattice}:=by
 have:=xj0 L o0 (-a)
 simpa [sE] using this
lemma xlo (a:ℂ):Discr {u | u+a∈L.lattice}:=by
 have:=xj0 L o0 a
 simpa using this
end Discr
lemma xax {f:ℂ→ℂ} {S:Se ℂ} (hS:Discr S)
   (hd:∀ x∉S,De ℂ f x) (hb:∀ s∈S,LocBdd f s) :
   ∃ F:ℂ→ℂ,Di ℂ F∧∀ x∉S,F x=f x:=by
 classical
 set F:ℂ→ℂ:=fun x => if x∈S then limUnder (𝓝[≠] x) f else f x with hF
 refine ⟨F,fun x => ?_,fun x hx => by simp [hF,hx]⟩
 by_cases hx:x∈S
 · obtain ⟨M,hM⟩:=hb x hx
   have h:=(hS x).and hM
   rw [eh] at h
   set U:={y | y≠x→y∉S∧‖f y‖≤M}
   have hU:U∈𝓝 x:=h
   have hdU:Dn ℂ f (U \ {x}):=fun y hy =>
     (hd y (hy.1 hy.2).1).differentiableWithinAt
   have hbU:BddAbove (norm ∘ f '' (U \ {x})) :=
     ⟨M,by rintro _ ⟨y,hy,rfl⟩; exact (hy.1 hy.2).2⟩
   have hD:=(dO hU hdU hbU).differentiableAt hU
   refine hD.congr_of_eventuallyEq ?_
   filter_upwards [hU] with y hy
   by_cases hyx:y=x
   · subst hyx; simp [hF,hx]
   · simp [hF,(hy hyx).1,ud hyx]
 · refine (hd x hx).congr_of_eventuallyEq ?_
   filter_upwards [hS.eventually_nhds hx] with y hy
   simp [hF,hy]
variable (L:Pe)
lemma xck {F:ℂ→ℂ} (hF:Di ℂ F)
   (h:∀ ω∈L.lattice,∃ c,∀ u,F (u+ω)=F u+c) :
   ∃ α β:ℂ,∀ u,F u=α*u+β:=by
 have hd:Di ℂ (di F):=hF.deriv
 have hper:∀ u ω,ω∈L.lattice→di F (u+ω)=di F u:=by
   intro u ω hω
   obtain ⟨c,hc⟩:=h ω hω
   have e:(fun v => F (v+ω))=fun v => F v+c:=fu hc
   have h1:di (fun v => F (v+ω)) u=di F (u+ω):=deriv_comp_add_const F ω u
   rw [← h1,e,deriv_add_const]
 have hc:=IsZLattice.isCompact_range_of_periodic L.lattice _ hd.continuous
   (fun z w hw => hper z w hw)
 set α:=di F 0
 have hconst:∀ u,di F u=α:=fun u => hd.apply_eq_apply_of_bounded hc.isBounded u 0
 refine ⟨α,F 0,fun u => ?_⟩
 have hG:Di ℂ (fun v => F v - α*v):=hF.sub (da.const_mul α)
 have hG':∀ v,di (fun v => F v - α*v) v=0:=by
   intro v
   have:Ha (fun v => F v - α*v) (di F v - α*1) v :=
     (hF v).hasDerivAt.sub ((h7 v).const_mul α)
   rw [this.deriv,hconst v]
   ring
 have:=is_const_of_deriv_eq_zero hG hG' u 0
 simp only [Mu,s4] at this
 linear_combination this
lemma xei {f:ℂ→ℂ} {S:Se ℂ} (a:ℂ) (hS:Discr S)
   (hSinv:∀ u∈S,∀ ω∈L.lattice,u+ω∈S)
   (hper:∀ u∉S,∀ ω∈L.lattice,f (u+ω)=f u)
   (hd:∀ x∉S,De ℂ f x)
   (hb:∀ s∈S,s - a∉L.lattice→ LocBdd f s)
   (ha:LocBdd (fun u => (u - a)*f u) a) :
   ∃ C,∀ u∉S,f u=C:=by
 set A:Se ℂ:={u | u - a∈L.lattice} with hA_def
 set S':=S ∪ A with hS'_def
 have hS':Discr S':=hS.union (xnz L a)
 have hS'inv:∀ u∉S',∀ ω∈L.lattice,u+ω∉S':=by
   intro u hu ω hω h
   apply hu
   rcases h with h | h
   · left
     have:=hSinv _ h (-ω) (Ng hω)
     rwa [bK] at this
   · right
     change u+ω - a∈L.lattice at h
     change u - a∈L.lattice
     have:=sF h hω
     rwa [show u+ω - a - ω=u - a by ring] at this
 set h:ℂ→ℂ:=fun u => (u - a)*f u with hh_def
 obtain ⟨M,hM⟩:=ha
 have hh:=(hS a).and hM
 rw [eh] at hh
 set U:={y | y≠a→y∉S∧‖h y‖≤M}
 have hU:U∈𝓝 a:=hh
 have hdU:Dn ℂ h (U \ {a}):=fun y hy =>
   ((db.sub_const a).mul (hd y (hy.1 hy.2).1)).differentiableWithinAt
 have hbU:BddAbove (norm ∘ h '' (U \ {a})) :=
   ⟨M,by rintro _ ⟨y,hy,rfl⟩; exact (hy.1 hy.2).2⟩
 set r:=limUnder (𝓝[≠] a) h
 set H:=Function.update h a r with hH_def
 have hH:De ℂ H a :=
   (dO hU hdU hbU).differentiableAt hU
 have hdsl:Co (d2 H a) a:=cL.mpr hH
 have hloc:∀ u,u≠a→f u - r*(u - a)⁻¹=d2 H a u:=by
   intro u hu
   have hu':u - a≠0:=sD.mpr hu
   rw [dslope_of_ne _ hu,slope_def_field]
   simp only [hH_def,ud hu,Function.update_self,hh_def]
   field_simp
 set g:ℂ→ℂ:=fun u => f u - r*zeta L (u - a) with hg_def
 have hzc:∀ x,x - a∉L.lattice→De ℂ (fun u => zeta L (u - a)) x:=by
   intro x hx
   have:=(v6 L _ hx).differentiableAt
     ((isOpen_compl_coe_lattice L).mem_nhds hx)
   exact this.comp x (db.sub_const a)
 have hgd:∀ x∉S',De ℂ g x:=by
   intro x hx
   have h1:x∉S:=fun h => hx (Oi h)
   have h2:x - a∉L.lattice:=fun h => hx (On h)
   exact (hd x h1).sub ((hzc x h2).const_mul r)
 have hgper:∀ u∉S',∀ ω∈L.lattice,g (u+ω)=g u+-(r*eta L ω):=by
   intro u hu ω hω
   have h1:u∉S:=fun h => hu (Oi h)
   simp only [hg_def]
   rw [hper u h1 ω hω,show u+ω - a=(u - a)+ω by ring,xh2 L hω]
   ring
 have hga:LocBdd g a:=by
   have hc:Co (fun u => d2 H a u - r*qm L 0 (u - a)) a:=by
     have h1:Co (fun u => qm L 0 (u - a)) a:=by
       have:=(wg L (w:=a - a) (On (s8 a))).continuousAt
       exact this.comp (f:=fun u => u - a) (cd.sub c2)
     exact hdsl.sub (c2.mul h1)
   refine (LocBdd.of_continuousAt hc).congr ?_
   filter_upwards [sW] with u hu
   rw [← hloc u hu]
   simp only [hg_def]
   rw [kk]
   ring
 have hgb:∀ s∈S',LocBdd g s:=by
   intro s hs
   by_cases hsa:s - a∈L.lattice
   · obtain ⟨M',hM'⟩:=hga
     refine ⟨M'+‖r*eta L (s - a)‖,?_⟩
     have h1:=(xco a (s - a)).eventually (hM'.and (hS' a))
     rw [show a+(s - a)=s by ring] at h1
     filter_upwards [h1] with u hu
     have:=hgper (u - (s - a)) hu.2 (s - a) hsa
     rw [sN] at this
     rw [this]
     exact (n3 _ _).trans (by rw [ng]; linarith [hu.1])
   · have hsS:s∈S:=hs.resolve_right hsa
     exact (hb s hsS hsa).sub
       (LocBdd.of_continuousAt (c2.mul (hzc s hsa).continuousAt))
 obtain ⟨G,hGd,hGg⟩:=xax hS' hgd hgb
 have hGper:∀ ω∈L.lattice,∃ c,∀ u,G (u+ω)=G u+c:=by
   intro ω hω
   refine ⟨-(r*eta L ω),fun u => ?_⟩
   refine wc (F₁:=fun u => G (u+ω)) (F₂:=fun u =>
     G u+-(r*eta L ω))
     ((hGd _).continuousAt.comp (cd.add c2))
     ((hGd u).continuousAt.add c2) ?_
   filter_upwards [hS' u] with v hv
   rw [hGg _ (hS'inv v hv ω hω),hGg v hv,hgper v hv ω hω]
 obtain ⟨α,β,hαβ⟩:=xck L hGd hGper
 obtain ⟨u₀,hu₀⟩:=hS'.exists_notMem
 have hαω:∀ ω∈L.lattice,α*ω=-(r*eta L ω):=by
   intro ω hω
   have h1:=hgper u₀ hu₀ ω hω
   rw [← hGg _ (hS'inv u₀ hu₀ ω hω),← hGg u₀ hu₀,hαβ,hαβ] at h1
   linear_combination h1
 have hr:r=0:=by
   have h1:=hαω _ L.ω₁_mem_lattice
   have h2:=hαω _ L.ω₂_mem_lattice
   have hl:=xkg L
   have:r*(eta L L.ω₁*L.ω₂ - eta L L.ω₂*L.ω₁)=0:=by
     linear_combination L.ω₂*h1 - L.ω₁*h2
   exact (mq.mp this).resolve_right hl
 have hα:α=0:=by
   have h1:=hαω _ L.ω₁_mem_lattice
   rw [hr,Ml,neg_zero] at h1
   exact (mq.mp h1).resolve_right (xme L)
 have hfG:∀ v∉S',f v=β:=by
   intro v hv
   have:=hGg v hv
   rw [hαβ,hα,Ml,ze] at this
   simp only [hg_def,hr,Ml,s4] at this
   exact this.symm
 refine ⟨β,fun u hu => ?_⟩
 by_cases hua:u - a∈L.lattice
 · refine wc (F₂:=fun _ => β) (hd u hu).continuousAt c2 ?_
   filter_upwards [hS' u] with v hv
   exact hfG v hv
 · exact hfG u (fun h => h.elim hu hua)
end LSG.W0
end
end
section
open Module Filter Complex
open scoped Topology
noncomputable section
namespace LSG.W0
open PeriodPair
variable (L:Pe)
open scoped Classical in
def zg (ω:ℂ):ℂ:=if ω/2∈L.lattice then 1 else -1
lemma xni (ω:ℂ):zg L ω^2=1:=by
 unfold zg; split_ifs <;> norm_num
lemma xar (ω:ℂ):zg L ω≠0:=by
 unfold zg; split_ifs <;> norm_num
lemma js {ω:ℂ} (h:ω/2∉L.lattice):zg L ω=-1:=by
 simp [zg,h]
lemma xfo {ω:ℂ} (h:ω/2∈L.lattice):zg L ω=1:=by
 simp [zg,h]
lemma xja {ω':ℂ} (hω':ω'∈L.lattice)
   (ih:∀ z,x4 L (z+ω')=zg L ω'*e6 (eta L ω'*(z+ω'/2))*x4 L z)
   (z:ℂ) :
   x4 L (z+2*ω')=zg L (2*ω')*e6 (eta L (2*ω')*(z+2*ω'/2)) *
     x4 L z:=by
 have h2:(2*ω')/2∈L.lattice:=by simpa using hω'
 rw [xfo L h2,tw ω',xll L hω' hω',
   show z+(ω'+ω')=(z+ω')+ω' by ring,ih,ih]
 have hs:=xni L ω'
 have e:e6 (eta L ω'*(z+ω'+ω'/2))*e6 (eta L ω'*(z+ω'/2)) =
     e6 ((eta L ω'+eta L ω')*(z+(ω'+ω')/2)):=by
   rw [← ed]; ring_nf
 linear_combination (e6 (eta L ω'*(z+ω'+ω'/2))*e6 (eta L ω'*(z+ω'/2)) *
   x4 L z)*hs+x4 L z*e
lemma j0 {ω:ℂ} (hω:ω∈L.lattice) (z:ℂ) :
   x4 L (z+ω)=zg L ω*e6 (eta L ω*(z+ω/2))*x4 L z:=by
 obtain ⟨m,n,rfl⟩:=PP.mp hω
 revert z
 induction h:m.natAbs+n.natAbs using dH generalizing m n with
 | _ N ih =>
 intro z
 by_cases h2:((m:ℂ)*L.ω₁+n*L.ω₂)/2∈L.lattice
 · obtain ⟨m',n',hmn⟩:=PP.mp h2
   have hind:=Li.mp L.indep ((2*m' - m:ℤ):ℝ)
     ((2*n' - n:ℤ):ℝ) (by
       simp only [rl]
       push_cast
       linear_combination 2*hmn)
   have hm:2*m'=m:=by have:=cY.mp hind.1; omega
   have hn:2*n'=n:=by have:=cY.mp hind.2; omega
   by_cases h0:N=0
   · have hm0:m=0:=by omega
     have hn0:n=0:=by omega
     subst hm0 hn0
     simp [zg]
   · have hlt:m'.natAbs+n'.natAbs<N:=by omega
     have ih':=ih _ hlt m' n' (by rw [hmn]; exact h2) rf
     have e:(m:ℂ)*L.ω₁+n*L.ω₂=2*((m':ℂ)*L.ω₁+n'*L.ω₂):=by
       rw [← hm,← hn]; push_cast; ring
     rw [e]
     exact xja L (by rw [hmn]; exact h2) ih' z
 · rw [js L h2,xdd L hω h2 z]
   ring
lemma xiw {ω:ℂ} (hω:ω∈L.lattice) :
   di (x4 L) ω=zg L ω*e6 (eta L ω*(ω/2)):=by
 have h1:Ha (fun z↦x4 L (z+ω)) (di (x4 L) (0+ω)) 0 :=
   (yg L (0+ω)).hasDerivAt.comp_add_const 0 ω
 have hE:Ha (fun z↦e6 (eta L ω*(z+ω/2)))
     (e6 (eta L ω*(0+ω/2))*(eta L ω*1)) 0 :=
   (((h7 (0:ℂ)).add_const (ω/2)).const_mul (eta L ω)).cexp
 have h2:=((h8 (0:ℂ) (zg L ω)).mul hE).mul (xa6 L)
 have h3:Ha (fun z↦x4 L (z+ω)) (((0*e6 (eta L ω*(0+ω/2)) +
     zg L ω*(e6 (eta L ω*(0+ω/2))*(eta L ω*1)))*x4 L 0 +
     zg L ω*e6 (eta L ω*(0+ω/2))*1)) 0:=by
   refine h2.congr_of_eventuallyEq (FE fun z↦?_)
   exact j0 L hω z
 have:=h1.unique h3
 rw [ze] at this
 rw [this,sigma_zero,ze]
 ring
end LSG.W0
end
end
section
open Module Filter Complex Set
open scoped Topology
noncomputable section
namespace LSG.W0
open PeriodPair
variable (L:Pe)
lemma vq (u:ℂ):x4 L u=u*yv L u:=rf
lemma v0:Ct (x4 L):=(yg L).continuous
lemma jd:Ct (yv L):=(z8 L).continuous
lemma qu {z:ℂ} (hz:z∉L.lattice) :
   De ℂ ℘[L] z :=
 L.differentiableOn_weierstrassP.differentiableAt ((x3 L).mem_nhds hz)
lemma qv (u:ℂ) {ω:ℂ} (hω:ω∈L.lattice):℘[L] (u+ω)=℘[L] u :=
 L.weierstrassP_add_coe u ⟨ω,hω⟩
lemma va (u:ℂ):℘[L] u=L.weierstrassPExcept 0 u+1/u^2:=by
 have:=L.weierstrassPExcept_add ⟨0,L.lattice.zero_mem⟩ u
 simp only [s4,div_zero,ne_eq,Of,n8,zw,
   s4] at this
 rw [← this]
lemma q8:Co (L.weierstrassPExcept 0) 0 :=
 (L.analyticAt_weierstrassPExcept 0).continuousAt
lemma j0' {ω:ℂ} (hω:ω∈L.lattice) (u:ℂ) :
   x4 L (u+ω)=(zg L ω*e6 (eta L ω*(u+ω/2)))*x4 L u :=
 j0 L hω u
lemma je (ω v:ℂ):zg L ω*e6 v≠0 :=
 mz (xar L ω) (e7 v)
lemma xl5 {e a b c:ℂ} (h:a+b=2*c) :
   e6 (e*a)*e6 (e*b)=e6 (e*c)*e6 (e*c):=by
 rw [← ed,← ed]
 congr 1
 linear_combination e*h
lemma xiu {f:ℂ→ℂ} {a u:ℂ} (hu:u≠a) :
   d2 f a u=(f u - f a)/(u - a):=by
 rw [dslope_of_ne _ hu,slope_def_field]
def degF (z u:ℂ):ℂ :=
 (℘[L] u - ℘[L] z)*x4 L u^2/(x4 L (u - z)*x4 L (u+z))
lemma xm8 (z:ℂ) {ω:ℂ} (hω:ω∈L.lattice) (u:ℂ) :
   degF L z (u+ω)=degF L z u:=by
 unfold degF
 rw [qv L u hω,j0' L hω u,show u+ω - z=(u - z)+ω by ring,
   j0' L hω (u - z),show u+ω+z=(u+z)+ω by ring,j0' L hω (u+z)]
 set s:=zg L ω
 set e:=eta L ω
 have hE:=xl5 (e:=e) (a:=u - z+ω/2) (b:=u+z+ω/2) (c:=u+ω/2)
   (by ring)
 have hK:s*s*(e6 (e*(u+ω/2))*e6 (e*(u+ω/2)))≠0 :=
   mz (mz (xar L ω) (xar L ω))
     (mz (e7 _) (e7 _))
 rw [show s*e6 (e*(u - z+ω/2))*x4 L (u - z) *
     (s*e6 (e*(u+z+ω/2))*x4 L (u+z)) =
     x4 L (u - z)*x4 L (u+z) *
       (s*s*(e6 (e*(u - z+ω/2))*e6 (e*(u+z+ω/2)))) by ring,hE,
   show (℘[L] u - ℘[L] z)*(s*e6 (e*(u+ω/2))*x4 L u)^2 =
     (℘[L] u - ℘[L] z)*x4 L u^2 *
       (s*s*(e6 (e*(u+ω/2))*e6 (e*(u+ω/2)))) by ring,
   mul_div_mul_right _ _ hK]
lemma xpz (z u:ℂ):degF L z (-u)=degF L z u:=by
 unfold degF
 rw [bg,xfn,show -u - z=-(u+z) by ring,xfn,
   show -u+z=-(u - z) by ring,xfn]
 ring
def degS (z:ℂ):Se ℂ:={u | u∈L.lattice∨u - z∈L.lattice∨u+z∈L.lattice}
lemma xo6 (z:ℂ):Discr (degS L z):=by
 have h:=((xlo L 0).union (xnz L z)).union (xlo L z)
 convert h using 1
 ext u
 simp [degS,or_assoc]
lemma xpy {z u ω:ℂ} (hu:u∈degS L z) (hω:ω∈L.lattice):u+ω∈degS L z:=by
 rcases hu with h | h | h
 · exact Oi (Ad h hω)
 · right; left
   rw [show u+ω - z=(u - z)+ω by ring]; exact Ad h hω
 · right; right
   rw [show u+ω+z=(u+z)+ω by ring]; exact Ad h hω
lemma xf1 {z x:ℂ} (hx:x∉degS L z):De ℂ (degF L z) x:=by
 have h0:x∉L.lattice:=fun h => hx (Oi h)
 have h1:x - z∉L.lattice:=fun h => hx (On (Oi h))
 have h2:x+z∉L.lattice:=fun h => hx (On (On h))
 have hP:=qu L h0
 have hs:=yg L
 unfold degF
 refine dS ?_ ?_ (mz (zf L h1) (zf L h2))
 · exact (hP.sub_const _).mul ((hs x).pow 2)
 · exact ((hs _).comp x (db.sub_const z)).mul
     ((hs _).comp x (db.add_const z))
lemma xkd {z:ℂ} (hz:z∉L.lattice):LocBdd (degF L z) 0:=by
 have hz':-z∉L.lattice:=fun h => hz (by simpa using Ng h)
 set g:ℂ→ℂ:=fun u => (1+u^2*L.weierstrassPExcept 0 u - u^2*℘[L] z)*yv
     L u^2 /
   (x4 L (u - z)*x4 L (u+z))
 have hc:Co g 0:=by
   refine Cu ?_ ?_ ?_
   · exact ((c2.add ((cd.pow 2).mul
       (q8 L))).sub ((cd.pow 2).mul
       c2)).mul ((jd L).continuousAt.pow 2)
   · exact ((v0 L).continuousAt.comp (cd.sub c2)).mul
       ((v0 L).continuousAt.comp (cd.add c2))
   · simp only [zu,ze]
     exact mz (zf L hz') (zf L hz)
 refine (LocBdd.of_continuousAt hc).congr ?_
 filter_upwards [sW] with u hu
 have hu':u≠0:=hu
 simp only [g,degF,vq L u,va L u]
 congr 1
 field_simp
 ring
lemma xex {z:ℂ} (hz:z∉L.lattice) (h2:2*z∉L.lattice) :
   LocBdd (degF L z) z:=by
 set g:ℂ→ℂ:=fun u => d2 ℘[L] z u*x4 L u^2 /
   (yv L (u - z)*x4 L (u+z))
 have hc:Co g z:=by
   refine Cu ?_ ?_ ?_
   · exact (cL.mpr (qu L hz)).mul
       ((v0 L).continuousAt.pow 2)
   · exact ((jd L).continuousAt.comp (cd.sub
       c2)).mul
       ((v0 L).continuousAt.comp (cd.add c2))
   · simp only [s8,sigmaProd_zero,oe]
     exact zf L (by rwa [← tw])
 refine (LocBdd.of_continuousAt hc).congr ?_
 filter_upwards [sW] with u hu
 have hu':u - z≠0:=sD.mpr hu
 simp only [g,degF,xiu hu,vq L (u - z)]
 field_simp
lemma jn {z:ℂ} (hz:z∉L.lattice) (h2:2*z∈L.lattice) :
   LocBdd (fun u => (u - z)*degF L z u) z:=by
 set s:=zg L (2*z)
 set e:=eta L (2*z)
 set g:ℂ→ℂ:=fun u => d2 ℘[L] z u*x4 L u^2 /
   (yv L (u - z)^2*(s*e6 (e*u)))
 have hc:Co g z:=by
   refine Cu ?_ ?_ ?_
   · exact (cL.mpr (qu L hz)).mul
       ((v0 L).continuousAt.pow 2)
   · exact (((jd L).continuousAt.comp
       (cd.sub c2)).pow 2).mul (by fun_prop)
   · simp only [s8,sigmaProd_zero,ow,oe]
     exact je L _ _
 refine (LocBdd.of_continuousAt hc).congr ?_
 filter_upwards [sW] with u hu
 have hu':u - z≠0:=sD.mpr hu
 have hσ:x4 L (u+z)=s*e6 (e*u)*x4 L (u - z):=by
   have:=j0 L h2 (u - z)
   rw [show u - z+2*z=u+z by ring,show u - z+2*z/2=u by ring] at this
   exact this
 have hne:=je L (2*z) (e*u)
 simp only [g,degF,xiu hu,hσ,vq L (u - z)]
 field_simp
lemma xcy {z:ℂ} (hz:z∉L.lattice) :
   ∃ C:ℂ,C≠0∧∀ u∉L.lattice,
     (℘[L] u - ℘[L] z)*x4 L u^2=C*(x4 L (u - z)*x4 L (u+z)):=by
 have hb:∀ s∈degS L z,s - z∉L.lattice→ LocBdd (degF L z) s:=by
   intro s hs hsz
   rcases hs with h | h | h
   · have:=(xkd L hz).of_periodic (ω:=s) (fun u => xm8 L z h u)
     rwa [ze] at this
   · exact a3 h hsz
   · have h2:2*z∉L.lattice:=by
       intro h2
       apply hsz
       have:=sF h h2
       rwa [show s+z - 2*z=s - z by ring] at this
     have h1:=((xex L hz h2).of_even (xpz L z)).of_periodic (ω:=s+z)
       (fun u => xm8 L z h u)
     rwa [show -z+(s+z)=s by ring] at h1
 have ha:LocBdd (fun u => (u - z)*degF L z u) z:=by
   by_cases h2:2*z∈L.lattice
   · exact jn L hz h2
   · exact (LocBdd.of_continuousAt (f:=fun u => u - z) (by fun_prop)).mul
       (xex L hz h2)
 obtain ⟨C,hC⟩:=xei L z (xo6 L z)
   (fun u hu ω hω => xpy L hu hω) (fun u _ ω hω => xm8 L z hω u)
   (fun x hx => xf1 L hx) hb ha
 have key:∀ u∉L.lattice,
     (℘[L] u - ℘[L] z)*x4 L u^2=C*(x4 L (u - z)*x4 L (u+z)):=by
   intro u hu
   by_cases hS:u∈degS L z
   · rcases hS with h | h | h
     · exact a3 h hu
     · have hP:℘[L] u=℘[L] z:=by
         have:=qv L z h
         rwa [show z+(u - z)=u by ring] at this
       rw [hP,(qh L).mpr h]
       ring
     · have hP:℘[L] u=℘[L] z:=by
         have:=qv L (-z) h
         rwa [show -z+(u+z)=u by ring,bg] at this
       rw [hP,(qh L).mpr h]
       ring
   · have h1:u - z∉L.lattice:=fun h => hS (On (Oi h))
     have h2:u+z∉L.lattice:=fun h => hS (On (On h))
     have:=hC u hS
     unfold degF at this
     rw [d3 (mz (zf L h1) (zf L h2))] at this
     exact this
 refine ⟨C,fun hC0 => ?_,key⟩
 obtain ⟨u,hu,hM⟩:=vi L ‖℘[L] z‖
 have:=key u hu
 rw [hC0,Ml,mq] at this
 rcases this with h | h
 · rw [s5.mp h] at hM
   exact lJ _ hM
 · exact zf L hu (pow_eq_zero_iff (by norm_num) |>.mp h)
lemma xg7 {z w:ℂ} (hz:z∉L.lattice) (hw:w∉L.lattice) :
   ℘[L] w=℘[L] z↔w - z∈L.lattice∨w+z∈L.lattice:=by
 constructor
 · intro h
   obtain ⟨C,hC,key⟩:=xcy L hz
   have:=key w hw
   rw [h,s8,Ml,eq_comm,mq,mq] at this
   rcases this with h0 | h0 | h0
   · exact a3 h0 hC
   · exact Oi ((qh L).mp h0)
   · exact On ((qh L).mp h0)
 · rintro (h | h)
   · have:=qv L z h
     rwa [show z+(w - z)=w by ring] at this
   · have:=qv L (-z) h
     rwa [show -z+(w+z)=w by ring,bg] at this
lemma w7 {z:ℂ} (hz:z∉L.lattice) :
   ℘'[L] z=0↔2*z∈L.lattice:=by
 constructor
 · intro h
   obtain ⟨C,hC,key⟩:=xcy L hz
   have hs:=yg L
   have hL:Ha (fun u => (℘[L] u - ℘[L] z)*x4 L u^2)
       (℘'[L] z*x4 L z^2+(℘[L] z - ℘[L] z)*(2*x4 L z^1*di (x4 L) z))
       z:=by
     have:=((za L hz).sub_const (℘[L] z)).mul ((hs z).hasDerivAt.pow 2)
     exact this
   have hR:Ha (fun u => C*(x4 L (u - z)*x4 L (u+z)))
       (C*(di (x4 L) (z - z)*1*x4 L (z+z) +
         x4 L (z - z)*(di (x4 L) (z+z)*1))) z:=by
     have h1:Ha (fun u => x4 L (u - z)) (di (x4 L) (z - z)*1) z :=
       (hs (z - z)).hasDerivAt.comp (h:=fun u => u - z) z ((h7 z).sub_const z)
     have h2:Ha (fun u => x4 L (u+z)) (di (x4 L) (z+z)*1) z :=
       (hs (z+z)).hasDerivAt.comp (h:=fun u => u+z) z ((h7 z).add_const z)
     exact (h1.mul h2).const_mul C
   have heq:(fun u => (℘[L] u - ℘[L] z)*x4 L u^2) =ᶠ[𝓝 z]
       fun u => C*(x4 L (u - z)*x4 L (u+z)):=by
     filter_upwards [(x3 L).mem_nhds hz] with u hu
     exact key u hu
   have:=hL.unique (hR.congr_of_eventuallyEq heq)
   rw [h,s8,s8,xez,sigma_zero] at this
   simp only [Ml,a2,m5,oe] at this
   have h0:x4 L (z+z)=0:=by
     rcases mq.mp this.symm with h' | h'
     · exact a3 h' hC
     · exact h'
   rw [← tw] at h0
   exact (qh L).mp h0
 · intro h
   have:=xan L h
   rwa [bO _ te] at this
end LSG.W0
end
end
section
open Module Filter Complex Set
open scoped Topology
noncomputable section
namespace LSG.W0
open PeriodPair
variable (L:Pe)
lemma xdk {z:ℂ} (h2:2*z∉L.lattice):z∉L.lattice :=
 fun h => h2 (by simpa [tw] using Ad h h)
lemma xc7 {z:ℂ} (h2:2*z∉L.lattice):℘'[L] z≠0:=by
 rw [Ne,w7 L (xdk L h2)]
 exact h2
end LSG.W0
end
end
section
noncomputable section
open Complex PeriodPair
namespace LSG.L0
variable {L:Pe} {a:ℝ}
lemma jg (h₁:L.ω₁=a) (h₂:L.ω₂=I*a) {z:ℂ} :
   z∈L.lattice↔∃ m n:ℤ,(m:ℂ)*a+n*(I*a)=z:=by
 rw [PP,h₁,h₂]
lemma xi3 (h₁:L.ω₁=a) (h₂:L.ω₂=I*a) {z:ℂ} (hz:z∈L.lattice) :
   I*z∈L.lattice:=by
 obtain ⟨m,n,rfl⟩:=(jg h₁ h₂).1 hz
 refine (jg h₁ h₂).2 ⟨-n,m,?_⟩
 push_cast
 linear_combination (-(n:ℂ)*a)*Iq
lemma xop (h₁:L.ω₁=a) (h₂:L.ω₂=I*a) {z:ℂ} (hz:z∈L.lattice) :
   (sR ℂ) z∈L.lattice:=by
 obtain ⟨m,n,rfl⟩:=(jg h₁ h₂).1 hz
 refine (jg h₁ h₂).2 ⟨m,-n,?_⟩
 simp only [m7,ma,mO,cB,cI]
 push_cast
 ring
def xpe (h₁:L.ω₁=a) (h₂:L.ω₂=I*a):L.lattice ≃ L.lattice where
 toFun l:=⟨I*l,xi3 h₁ h₂ l.property⟩
 invFun l:=⟨I*(I*(I*l)),xi3 h₁ h₂ (xi3 h₁ h₂ (xi3 h₁ h₂ l.property))⟩
 left_inv l:=by
   ext; simp only
   linear_combination (I^2 - 1)*(l:ℂ)*Iq
 right_inv l:=by
   ext; simp only
   linear_combination (I^2 - 1)*(l:ℂ)*Iq
def xpn (h₁:L.ω₁=a) (h₂:L.ω₂=I*a):L.lattice ≃ L.lattice where
 toFun l:=⟨(sR ℂ) l,xop h₁ h₂ l.property⟩
 invFun l:=⟨(sR ℂ) l,xop h₁ h₂ l.property⟩
 left_inv l:=by ext; simp
 right_inv l:=by ext; simp
lemma xnd (h₁:L.ω₁=a) (h₂:L.ω₂=I*a) (f:ℂ→ℂ) :
   ∑' l:L.lattice,f (I*l)=∑' l:L.lattice,f l :=
 (xpe h₁ h₂).tsum_eq (fun l => f l)
lemma xne (h₁:L.ω₁=a) (h₂:L.ω₂=I*a) (f:ℂ→ℂ) :
   ∑' l:L.lattice,f ((sR ℂ) l)=∑' l:L.lattice,f l :=
 (xpn h₁ h₂).tsum_eq (fun l => f l)
lemma xna (h₁:L.ω₁=a) (h₂:L.ω₂=I*a):L.G 6=0:=by
 have h:=xnd h₁ h₂ (fun z => (z^6)⁻¹)
 have hI6:I^6=-1:=by
   rw [show (6:ℕ)=2*3 by rfl,p9,Iq]; norm_num
 simp only [mw,hI6,n9,i4,tg] at h
 have:L.G 6=-L.G 6:=by rw [PeriodPair.G]; exact h.symm
 linear_combination this/2
lemma k9 (h₁:L.ω₁=a) (h₂:L.ω₂=I*a):L.g₃=0:=by
 rw [PeriodPair.g₃,xna h₁ h₂,Mu]
lemma xh4 (h₁:L.ω₁=a) (h₂:L.ω₂=I*a) (z:ℂ) :
   ℘[L] (I*z)=-℘[L] z:=by
 have h:=xnd h₁ h₂ (fun w => 1/(I*z - w)^2 - 1/w^2)
 have hpt:∀ w:ℂ,1/(I*z - I*w)^2 - 1/(I*w)^2 =
     -(1/(z - w)^2 - 1/w^2):=by
   intro w
   rw [← mR,mw,mw,Iq]
   simp only [n9,oi,i4]
   ring
 simp only [hpt,tg] at h
 change ℘[L] (I*z)=-(∑' l:L.lattice,(1/(z - l)^2 - 1/(l:ℂ)^2))
 rw [h]
 rfl
lemma xi4 (h₁:L.ω₁=a) (h₂:L.ω₂=I*a) (z:ℂ) :
   ℘[L] ((sR ℂ) z)=(sR ℂ) (℘[L] z):=by
 have h:=xne h₁ h₂ (fun w => 1/((sR ℂ) z - w)^2 - 1/w^2)
 change _=(sR ℂ) (∑' l:L.lattice,(1/(z - l)^2 - 1/(l:ℂ)^2))
 rw [b5]
 simp only [mb,aj,m6,m3] at h ⊢
 rw [h]
 rfl
lemma xfe (h₁:L.ω₁=a) (h₂:L.ω₂=I*a) (z:ℂ) :
   ℘'[L] ((sR ℂ) z)=(sR ℂ) (℘'[L] z):=by
 have h:=xne h₁ h₂ (fun w => 2/((sR ℂ) z - w)^3)
 change _=(sR ℂ) (-∑' l:L.lattice,2/(z - l)^3)
 rw [mj,b5]
 simp only [mb,aj,mN,m3] at h ⊢
 rw [h]
 rfl
lemma xg6 (h₁:L.ω₁=a) (h₂:L.ω₂=I*a) (t:ℝ) :
   ℘[L] (t:ℂ)=((℘[L] (t:ℂ)).re:ℂ):=by
 have h:=xi4 h₁ h₂ (t:ℂ)
 rw [cB] at h
 exact (dB.1 h.symm).symm
lemma xdw (h₁:L.ω₁=a) (h₂:L.ω₂=I*a) (t:ℝ) :
   ℘'[L] (t:ℂ)=((℘'[L] (t:ℂ)).re:ℂ):=by
 have h:=xfe h₁ h₂ (t:ℂ)
 rw [cB] at h
 exact (dB.1 h.symm).symm
lemma xmw (ha:0<a) (h₁:L.ω₁=a) (h₂:L.ω₂=I*a) {t:ℝ} (ht0:0<t)
   (hta:t<a):(t:ℂ)∉L.lattice:=by
 intro hm
 obtain ⟨m,n,h⟩:=(jg h₁ h₂).1 hm
 have hre:=cA r2 h
 have him:=cA i6 h
 simp only [a8,mE,iH,oR,iG,oa,Mu,s4,
   I0,Ml,Im,s8,mB,oe,ze,a2,a7,mq,
   cY] at hre him
 rcases him with hn | hn
 · subst hn
   have h1:(0:ℝ)< m:=by
     by_contra hc; rw [not_lt] at hc; nlinarith
   have h2:(m:ℝ)<1:=by
     by_contra hc; rw [not_lt] at hc; nlinarith
   have h1':(0:ℤ)< m:=by exact_mod_cast h1
   have h2':m<(1:ℤ):=by exact_mod_cast h2
   omega
 · exact a3 hn ha.ne'
end LSG.L0
end
end
section
noncomputable section
open Complex PeriodPair Filter Topology Set LSG.W0
namespace LSG.L0
structure Sq (L:Pe) (a:ℝ):Prop where
 pos:0<a
 h₁:L.ω₁=a
 h₂:L.ω₂=I*a
def rP (L:Pe) (t:ℝ):ℝ:=(℘[L] (t:ℂ)).re
def rQ (L:Pe) (t:ℝ):ℝ:=(℘'[L] (t:ℂ)).re
def rPhi (L:Pe) (t:ℝ):ℝ:=t^2*(L.weierstrassPExcept 0 (t:ℂ)).re+1
def tau (L:Pe) (a t:ℝ):ℝ:=s0 (rP L (a/2))*t/s0 (rPhi L t)
variable {L:Pe} {a:ℝ}
namespace Sq
variable (S:Sq L a)
include S
lemma xon {t:ℝ} (ht0:0<t) (hta:t<a):(t:ℂ)∉L.lattice :=
 xmw S.pos S.h₁ S.h₂ ht0 hta
lemma xkr (t:ℝ):℘[L] (t:ℂ)=(rP L t:ℂ):=xg6 S.h₁ S.h₂ t
lemma xos (t:ℝ):℘'[L] (t:ℂ)=(rQ L t:ℂ):=xdw S.h₁ S.h₂ t
lemma xeh {t:ℝ} (ht0:0<t) (hta:t<a):Ha (rP L) (rQ L t) t :=
 (za L (S.xon ht0 hta)).real_of_complex
lemma xod:L.ω₁/2=((a/2:ℝ):ℂ):=by rw [S.h₁]; push_cast; ring
lemma xft:rP L (a/2)≠0:=by
 intro he
 have hP:℘[L] (L.ω₁/2)=0:=by rw [S.xod,S.xkr,he,ofReal_zero]
 have hI:℘[L] (L.ω₂/2)=0:=by
   rw [show L.ω₂/2=I*(L.ω₁/2) by rw [S.h₁,S.h₂]; ring,xh4 S.h₁ S.h₂,
     hP,neg_zero]
 rcases (xg7 L L.ω₁_div_two_notMem_lattice L.ω₂_div_two_notMem_lattice).1
   (hI.trans hP.symm) with h | h
 · have:=(L.mul_ω₁_add_mul_ω₂_mem_lattice (α:=-1/2) (β:=1/2)).1
     (by convert h using 1; push_cast; ring)
   exact a3 this.1 (by norm_num)
 · have:=(L.mul_ω₁_add_mul_ω₂_mem_lattice (α:=1/2) (β:=1/2)).1
     (by convert h using 1; push_cast; ring)
   exact a3 this.1 (by norm_num)
lemma xqi:L.g₂=4*(rP L (a/2):ℂ)^2:=by
 have hc:=xd5 L L.ω₁_mem_lattice L.ω₁_div_two_notMem_lattice
 rw [k9 S.h₁ S.h₂,S.xod,S.xkr] at hc
 have h0:(rP L (a/2):ℂ)≠0:=oz.2 S.xft
 have:(rP L (a/2):ℂ)*(4*(rP L (a/2):ℂ)^2 - L.g₂)=0:=by
   linear_combination hc
 exact (s5.1 ((mq.1 this).resolve_left h0)).symm
lemma xok {t:ℝ} (ht0:0<t) (hta:t<a) :
   rQ L t^2=4*rP L t^3 - 4*rP L (a/2)^2*rP L t:=by
 have h:=L.derivWeierstrassP_sq (t:ℂ) (S.xon ht0 hta)
 rw [S.xkr,S.xos,S.xqi,k9 S.h₁ S.h₂,s4] at h
 exact_mod_cast h
lemma xow {t:ℝ} (ht0:0<t) (hta:t<a/2):rQ L t≠0:=by
 have h:=xc7 L (z:=(t:ℂ)) (by
   rw [show (2:ℂ)*t=((2*t:ℝ):ℂ) by push_cast; ring]
   exact S.xon (by linarith) (by linarith))
 rw [S.xos] at h
 exact_mod_cast h
end Sq
lemma xn7 {t:ℝ} (ht:t≠0):rPhi L t=t^2*rP L t:=by
 have h:=cA r2 (va L (t:ℂ))
 rw [show (1:ℂ)/(t:ℂ)^2=((1/t^2:ℝ):ℂ) by push_cast; ring,a8,
   oR] at h
 rw [rPhi,rP,h]
 field_simp
lemma xdy {t:ℝ} (h:(t:ℂ)∉(L.lattice:Se ℂ) \ {0}) :
   Co (rPhi L) t:=by
 have hw:Co (fun s:ℝ => L.weierstrassPExcept 0 (s:ℂ)) t :=
   (L.analyticOnNhd_weierstrassPExcept 0 _ h).continuousAt.comp continuous_ofReal.continuousAt
 exact ((cd.pow 2).mul (continuous_re.continuousAt.comp hw)).add c2
namespace Sq
variable (S:Sq L a)
include S
lemma xnt:∃ t₀∈Io 0 (a/2),|rP L (a/2)|<rP L t₀:=by
 have h0:rPhi L 0=1:=by simp [rPhi]
 have hφ:Te (rPhi L) (𝓝[>] 0) (𝓝 1):=by
   have:=(xdy (L:=L) (t:=0) (by simp)).tendsto
   rw [h0] at this
   exact this.mono_left nh
 have hinv:Te (fun t:ℝ => (t⁻¹)^2) (𝓝[>] 0) atTop :=
   (tendsto_pow_atTop te).comp tendsto_inv_nhdsGT_zero
 have hprod:=hφ.pos_mul_atTop one_pos hinv
 have hev1:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Io 0 (a/2):=Ioo_mem_nhdsGT (h9 S.pos)
 obtain ⟨t,ht,hgt⟩:=(hev1.and (hprod.eventually_gt_atTop |rP L (a/2)|)).exists
 refine ⟨t,ht,?_⟩
 rw [xn7 ht.1.ne'] at hgt
 have:t^2*rP L t*(t⁻¹)^2=rP L t:=by
   have:=ht.1.ne'; field_simp
 linarith
lemma xn2 {t:ℝ} (ht:t∈Io 0 (a/2)):|rP L (a/2)|<rP L t:=by
 obtain ⟨t₀,ht₀,hgt⟩:=S.xnt
 by_contra hle
 rw [not_lt] at hle
 have hsub:uc t t₀⊆Io 0 (a/2):=ordConnected_Ioo.uIcc_subset ht ht₀
 have hcont:Ci (rP L) (uc t t₀):=fun x hx =>
   (S.xeh (hsub hx).1 (by linarith [(hsub hx).2,S.pos])).continuousAt.continuousWithinAt
 obtain ⟨c,hc,hPc⟩:=intermediate_value_uIcc hcont (mem_uIcc.2 (Oi ⟨hle,hgt.le⟩))
 have hrel:=S.xok (hsub hc).1 (by linarith [(hsub hc).2,S.pos])
 rw [hPc] at hrel
 have h3:|rP L (a/2)|^3=|rP L (a/2)|^2*|rP L (a/2)|:=pc _ 2
 have:rQ L c^2=0:=by rw [hrel,h3,sq_abs]; ring
 exact S.xow (hsub hc).1 (hsub hc).2 (pow_eq_zero_iff te |>.1 this)
lemma ve:0<rP L (a/2):=by
 have hcont:Co (rP L) (a/2) :=
   (S.xeh (h9 S.pos) (half_lt_self S.pos)).continuousAt
 have hle:|rP L (a/2)|≤rP L (a/2):=by
   refine ge_of_tendsto (hcont.tendsto.mono_left (nh (s:=Iio (a/2)))) ?_
   filter_upwards [Ioo_mem_nhdsLT (h9 S.pos)] with t ht using (S.xn2 ht).le
 exact lU ((ag _).trans hle) (Ne.symm S.xft)
lemma xpf {t:ℝ} (ht:t∈Io 0 (a/2)):rP L (a/2)<rP L t :=
 (lN _).trans_lt (S.xn2 ht)
lemma xpw {t:ℝ} (ht:t∈Ioc 0 (a/2)):rP L (a/2)≤rP L t:=by
 rcases ef ht.2 with h | h
 · rw [h]
 · exact (S.xpf ⟨ht.1,h⟩).le
lemma xpq {t:ℝ} (ht:t∈ic 0 (a/2)):0<rPhi L t:=by
 rcases ef ht.1 with h | h
 · subst h; simp [rPhi]
 · rw [xn7 h.ne']
   exact m4 (p5 h 2) (S.ve.trans_le (S.xpw ⟨h,ht.2⟩))
lemma xng {t:ℝ} (ht:t∈Ioc 0 (a/2)) :
   tau L a t=s0 (rP L (a/2))/s0 (rP L t):=by
 have hP:0<rP L t:=S.ve.trans_le (S.xpw ht)
 rw [tau,xn7 ht.1.ne',sO (se t),sJ ht.1.le]
 have:=s3.2 hP
 have:=ht.1.ne'
 field_simp
omit S in
lemma xoh:tau L a 0=0:=by simp [tau]
lemma xpp:tau L a (a/2)=1:=by
 rw [S.xng ⟨h9 S.pos,lr⟩]
 exact d5 (s3.2 S.ve).ne'
lemma xn4 {t:ℝ} (ht:t∈ic 0 (a/2)):tau L a t∈ic 0 1:=by
 rcases ef ht.1 with h | h
 · subst h; rw [xoh]; exact ⟨lr,zo⟩
 · rw [S.xng ⟨h,ht.2⟩]
   have hP:0<rP L t:=S.ve.trans_le (S.xpw ⟨h,ht.2⟩)
   refine ⟨by positivity,?_⟩
   rw [d1 (s3.2 hP)]
   exact sQ (S.xpw ⟨h,ht.2⟩)
lemma xkx {t:ℝ} (ht:t∈Io 0 (a/2)):tau L a t∈Io 0 1:=by
 rw [S.xng ⟨ht.1,ht.2.le⟩]
 have hP:0<rP L t:=S.ve.trans (S.xpf ht)
 refine ⟨ds (s3.2 S.ve) (s3.2 hP),?_⟩
 rw [dj (s3.2 hP)]
 exact Real.sqrt_lt_sqrt S.ve.le (S.xpf ht)
lemma xkn:Ci (tau L a) (ic 0 (a/2)):=by
 have hφ:Ci (rPhi L) (ic 0 (a/2)):=by
   intro t ht
   refine (xdy ?_).continuousWithinAt
   rintro ⟨hm,hne⟩
   rcases ef ht.1 with h | h
   · subst h; exact hne (by simp)
   · exact S.xon h (by linarith [ht.2,S.pos]) hm
 exact (cO.mul continuousOn_id).div hφ.sqrt
   (fun t ht => (s3.2 (S.xpq ht)).ne')
def dtau (L:Pe) (a t:ℝ):ℝ :=
 (0*s0 (rP L t) - s0 (rP L (a/2))*(rQ L t/(2*s0 (rP L t)))) /
   s0 (rP L t)^2
lemma xl3 {t:ℝ} (ht:t∈Io 0 (a/2)):Ha (tau L a) (dtau L a t) t:=by
 have hP:0<rP L t:=S.ve.trans (S.xpf ht)
 have hs:=(S.xeh ht.1 (by linarith [ht.2,S.pos])).sqrt hP.ne'
 have hd:=(h8 t (s0 (rP L (a/2)))).div hs (s3.2 hP).ne'
 refine hd.congr_of_eventuallyEq ?_
 filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using S.xng ⟨hs.1,hs.2.le⟩
lemma xpx {t:ℝ} (ht:t∈Io 0 (a/2)) :
   (xb3 (tau L a t)*dtau L a t)^2=rP L (a/2):=by
 have hP:0<rP L t:=S.ve.trans (S.xpf ht)
 have hτ:=S.xkx ht
 have hrel:=S.xok ht.1 (by linarith [ht.2,S.pos])
 rw [S.xng ⟨ht.1,ht.2.le⟩] at hτ ⊢
 set r:=s0 (rP L (a/2)) with hr
 set s:=s0 (rP L t) with hs
 have hr0:0<r:=s3.2 S.ve
 have hs0:0<s:=s3.2 hP
 have hr2:r^2=rP L (a/2):=ss S.ve.le
 have hs2:s^2=rP L t:=ss hP.le
 have h4:(r/s)^4<1:=px hτ.1.le hτ.2 (by norm_num)
 set u:=s0 (1 - (r/s)^4) with hu
 have hu0:0<u:=s3.2 (by linarith)
 have hu2:u^2=1 - (r/s)^4:=ss (by linarith)
 have hQ:rQ L t^2=4*s^6 - 4*r^4*s^2:=by
   rw [hrel,← hs2,← hr2]; ring
 have hX:(dtau L a t)^2=r^2*u^2:=by
   rw [dtau,← hr,← hs,hu2,dw]
   field_simp
   linear_combination r^2*hQ
 rw [xb3,← hu,mw,hX,← hr2]
 field_simp
lemma xmh:rP L (a/2)=(varpi/a)^2:=by
 have ha:=S.pos
 have hGc:Ci (fun t => lemF (tau L a t)) (ic 0 (a/2)) :=
   xjq.comp S.xkn (fun t ht => S.xn4 ht)
 have hGd:∀ x∈Io 0 (a/2),
     Ha (fun t => lemF (tau L a t)) (xb3 (tau L a x)*dtau L a x) x :=
   fun x hx => (xli (S.xkx hx)).comp x (S.xl3 hx)
 obtain ⟨c,hc,hcd⟩:=exists_hasDerivAt_eq_slope _ _ (h9 ha) hGc hGd
 rw [S.xpp,xoh,xpv,xpg] at hcd
 have hsl:(varpi/2 - 0)/(a/2 - 0)=varpi/a:=by
   rw [s4,s4]; field_simp
 rw [← S.xpx hc,hcd,hsl]
lemma g₂_eq_of_square:L.g₂=4*((varpi/a:ℝ):ℂ)^4:=by
 rw [S.xqi,S.xmh]; push_cast; ring
end Sq
end LSG.L0
end
end
section
noncomputable section
open Complex
namespace LSG.L0
lemma xm2 (L:Pe) (h₁:L.ω₁=(varpi:ℂ))
   (h₂:L.ω₂=Complex.I*varpi):L.g₂=4:=by
 rw [Sq.g₂_eq_of_square ⟨varpi_pos,h₁,h₂⟩,d5 varpi_pos.ne']
 norm_num
lemma xm1 (L:Pe) (h₁:L.ω₁=(varpi:ℂ))
   (h₂:L.ω₂=Complex.I*varpi):L.g₃=0 :=
 k9 h₁ h₂
end LSG.L0
end
end
section
open Complex PeriodPair LSG.W0
namespace LSG.CM
variable (L:Pe) {α:ℂ}
structure IsLatUnit (L:Pe) (α:ℂ):Prop where
 ne:α≠0
 mul_mem:∀ x∈L.lattice,α*x∈L.lattice
 inv_mul_mem:∀ x∈L.lattice,α⁻¹*x∈L.lattice
noncomputable def xmz (h:IsLatUnit L α):L.lattice ≃ L.lattice where
 toFun l:=⟨α*l,h.mul_mem _ l.property⟩
 invFun l:=⟨α⁻¹*l,h.inv_mul_mem _ l.property⟩
 left_inv l:=by ext; simp [← m1,iP h.ne]
 right_inv l:=by ext; simp [← m1,aR h.ne]
lemma xkt (hα:α≠0) (l z:ℂ) :
   ye (α*l) (α*z)=α⁻¹*ye l z:=by
 unfold ye
 rw [← mR,mw]
 simp only [mul_inv,dq]
 have:(α^2)⁻¹=α⁻¹*α⁻¹:=by rw [sq,mul_inv]
 rw [this]
 field_simp
lemma xpo (h:IsLatUnit L α) (z:ℂ):zeta L (α*z)=α⁻¹*zeta L z:=by
 calc zeta L (α*z)=∑' l:L.lattice,ye ((xmz L h l:L.lattice):ℂ) (α*z) :=
       ((xmz L h).tsum_eq (fun l:L.lattice => ye (l:ℂ) (α*z))).symm
   _=∑' l:L.lattice,α⁻¹*ye (l:ℂ) z:=by
       congr 1 with l
       exact xkt h.ne _ _
   _=α⁻¹*zeta L z:=tsum_mul_left
lemma xpl (h:IsLatUnit L α) {ω:ℂ} (hω:ω∈L.lattice) :
   eta L (α*ω)=α⁻¹*eta L ω:=by
 have ht (u:ℂ) (hu:u∈L.lattice):zeta L u=eta L u:=by
   have hz:=xh2 L hu 0
   have h0:=xog L 0
   rw [neg_zero] at h0
   rw [ze] at hz
   linear_combination hz+h0/2
 rw [← ht _ (h.mul_mem _ hω),← ht ω hω,xpo L h]
structure CMData (L:Pe) (α:ℂ):Prop where
 unit:IsLatUnit L α
 hω:L.ω₂=α*L.ω₁
 conj_eq:sR ℂ α=α⁻¹
 im_pos:0<α.im
 alg:IsAlgebraic ℚ α
namespace CMData
variable {L} (hd:CMData L α)
include hd
lemma ω₁_ne:L.ω₁≠0:=by
 intro h
 exact xot L (by rw [hd.hω,h,Mu])
lemma mem_lattice_iff {x:ℂ}:x∈L.lattice↔∃ m n:ℤ,x=(m+n*α)*L.ω₁:=by
 rw [PP,hd.hω]
 constructor
 · rintro ⟨m,n,rfl⟩; exact ⟨m,n,by ring⟩
 · rintro ⟨m,n,rfl⟩; exact ⟨m,n,by ring⟩
lemma eta_eq_conj {x:ℂ} (hx:x∈L.lattice) :
   eta L x=sR ℂ (x/L.ω₁)*eta L L.ω₁:=by
 obtain ⟨m,n,hmn⟩:=hd.mem_lattice_iff.mp hx
 have h1:x/L.ω₁=m+n*α:=by rw [hmn]; field_simp [hd.ω₁_ne]
 have hx':x=(m:ℂ)*L.ω₁+(n:ℂ)*(α*L.ω₁):=by rw [hmn]; ring
 have hm:(m:ℂ)*L.ω₁∈L.lattice:=xb4 L L.ω₁_mem_lattice m
 have hαω:α*L.ω₁∈L.lattice:=hd.unit.mul_mem _ L.ω₁_mem_lattice
 have hn:(n:ℂ)*(α*L.ω₁)∈L.lattice:=xb4 L hαω n
 rw [h1,hx',xll L hm hn,xlk L L.ω₁_mem_lattice,xlk L hαω,
   xpl L hd.unit L.ω₁_mem_lattice,m7,ma,mO,mO,
   hd.conj_eq]
 ring
lemma eta_one_mul:eta L L.ω₁*L.ω₁*(α - α⁻¹)=2*p0*I:=by
 have hpos:0<(L.ω₂/L.ω₁).im:=by
   rw [hd.hω,bP _ hd.ω₁_ne]; exact hd.im_pos
 have h:=xcq L hpos
 rw [hd.hω,xpl L hd.unit L.ω₁_mem_lattice] at h
 linear_combination h
end CMData
end LSG.CM
open Complex Module Real PeriodPair LSG.W0 LSG.CM
namespace G0.CM
abbrev varpi:=LSG.L0.varpi
lemma varpi_pos:0<varpi:=LSG.L0.varpi_pos
noncomputable def yo:ℝ:=Ga (1/3)^3/(2*π)
lemma zq:varpi≠0:=varpi_pos.ne'
noncomputable def xnv (m n:ℤ):ℂ:=((m:ℂ) - n*I)*(p0/varpi)
lemma wz:Ln ℝ ![(varpi:ℂ),I*varpi]:=by
 rw [Li]
 intro s t h
 have hre:=cA r2 h
 have him:=cA i6 h
 simp only [rl,a8,mE,oR,oa,Mu,s4,I0,
       Ml,Im,s8,mB,oe,ze,a2,z0,
       mq] at hre
 simp only [rl,a7,mB,oR,oa,Mu,Ml,
       a2,I0,Im,oe,ze,mE,s8,zi,mq]
       at him
 exact ⟨by simpa [zq] using hre,by simpa [zq] using him⟩
noncomputable def xg:Pe where
 ω₁:=varpi
 ω₂:=I*varpi
 indep:=wz
lemma xa1:0<yo:=by
 unfold yo
 have h1:0<Ga (1/3):=Gp (by norm_num)
 have h2:(0:ℝ)<2^((4:ℝ)/3):=by positivity
 have h3:=ps
 positivity
noncomputable def r3:ℂ:=(s0 3:ℂ)
noncomputable def rho:ℂ:=(-1+I*r3)/2
noncomputable def xib:ℂ:=(-1 - I*r3)/2
lemma kq:Ln ℝ ![(yo:ℂ),rho*yo]:=by
 rw [Li]
 intro s t h
 have hO:=xa1
 have h3:0<s0 3:=s3.mpr (by norm_num)
 have him:=cA i6 h
 have hre:=cA r2 h
 have e1:(s • (yo:ℂ)+t • (rho*yo)).im=t*(s0 3/2*yo):=by
   simp [rho,r3]
 have e2:(s • (yo:ℂ)+t • (rho*yo)).re=s*yo - t*(yo/2):=by
   simp [rho,r3]; ring
 rw [e1] at him; rw [e2] at hre
 simp only [zi,z0] at him hre
 have ht:t=0:=by
   rcases mq.mp him with h1 | h1
   · exact h1
   · exfalso; have:0<s0 3/2*yo:=by positivity
     linarith
 subst ht
 refine ⟨?_,rf⟩
 rcases mq.mp (by linarith:s*yo=0) with h1 | h1
 · exact h1
 · linarith
noncomputable def x5:Pe where
 ω₁:=yo
 ω₂:=rho*yo
 indep:=kq
noncomputable def xml:ℂ:=2*p0/(r3*yo)
lemma zq':(varpi:ℂ)≠0:=by exact_mod_cast zq
lemma xi2 {x:ℂ} (hx:x∈xg.lattice):I*x∈xg.lattice:=by
 obtain ⟨m,n,rfl⟩:=PP.mp hx
 refine PP.mpr ⟨-n,m,?_⟩
 simp only [xg]; push_cast; ring_nf; rw [Iq]; ring
lemma xm0:IsAlgebraic ℚ I :=
 ⟨Py^2+Pl 1,(Polynomial.monic_X_pow_add_C 1 te).ne_zero,
   by simp⟩
lemma xp1:CMData xg I where
 unit:=⟨Iz,fun x hx => xi2 hx,fun x hx => by
   rw [iJ,n5]; exact Ng (xi2 hx)⟩
 hω:=rf
 conj_eq:=by rw [cI,iJ]
 im_pos:=by simp
 alg:=xm0
lemma xis:eta xg xg.ω₁=(p0/varpi:ℝ):=by
 have h:=xp1.eta_one_mul
 rw [iJ] at h
 have hv:=zq'
 change eta xg (varpi:ℂ)*(varpi:ℂ)*(I - -I)=_ at h
 change eta xg (varpi:ℂ)=_
 push_cast
 rw [e8 hv]
 linear_combination (-I/2)*h+(eta xg (varpi:ℂ)*varpi - p0)*Iq
lemma xpm (m n:ℤ) :
   eta xg (m*xg.ω₁+n*xg.ω₂)=xnv m n:=by
 have hx:(m:ℂ)*xg.ω₁+n*xg.ω₂∈xg.lattice :=
   PP.mpr ⟨m,n,rf⟩
 rw [xp1.eta_eq_conj hx,xis]
 have hv:=zq'
 have:((m:ℂ)*xg.ω₁+n*xg.ω₂)/xg.ω₁=m+n*I:=by
   change ((m:ℂ)*varpi+n*(I*varpi))/varpi=_
   field_simp
 rw [this,xnv,m7,ma,mO,mO,cI]
 push_cast
 ring
lemma omegaRho_ne_zero':(yo:ℂ)≠0:=by exact_mod_cast xa1.ne'
lemma xp9:r3^2=3:=by
 simp [r3,← Complex.ofReal_pow,ss (show (0:ℝ)≤3 by norm_num)]
lemma xox:r3≠0:=by
 intro h; have:=xp9; rw [h] at this; norm_num at this
lemma xoj:rho^2=-1 - rho:=by simp only [rho]; ring_nf; rw [Iq,xp9]; ring
lemma xk3 {x:ℂ} (hx:x∈x5.lattice):rho*x∈x5.lattice:=by
 obtain ⟨m,n,rfl⟩:=PP.mp hx
 refine PP.mpr ⟨-n,m - n,?_⟩
 simp only [x5]; push_cast
 linear_combination (-(n:ℂ)*yo)*xoj
lemma xk2:rho≠0:=by
 intro h; have:=xoj; rw [h] at this; norm_num at this
lemma xqe:sR ℂ r3=r3:=by simp [r3,cB]
lemma xp0:sR ℂ rho=xib:=by
 simp only [rho,xib,aj,m7,mj,m6,ma,cI,
   Complex.conj_ofNat,xqe]
 ring
lemma xn5:rho⁻¹=xib:=by
 apply inv_eq_of_mul_eq_one_right
 simp only [rho,xib]
 linear_combination (-(r3^2)/4)*Iq+(1/4:ℂ)*xp9
lemma xpc:xib=-1 - rho:=by simp only [rho,xib]; ring
lemma xoe:CMData x5 rho where
 unit:=⟨xk2,fun x hx => xk3 hx,fun x hx => by
   rw [xn5,xpc,sX,n5,oe]
   exact sF (Ng hx) (xk3 hx)⟩
 hω:=rf
 conj_eq:=by rw [xp0,xn5]
 im_pos:=by
   simp [rho,r3]
 alg:=by
   refine ⟨Py^2+Py+Pl 1,?_,?_⟩
   · intro h
     have:=cA (Polynomial.eval 0) h
     simp at this
   · simp only [m7,m3,Polynomial.aeval_X,m6]
     linear_combination xoj
lemma xnu:eta x5 x5.ω₁=xml:=by
 have h:=xoe.eta_one_mul
 rw [xn5] at h
 have hO:=omegaRho_ne_zero'
 have hr:=xox
 change eta x5 (yo:ℂ)*(yo:ℂ)*(rho - xib)=_ at h
 change eta x5 (yo:ℂ)=_
 have hd:rho - xib=I*r3:=by simp only [rho,xib]; ring
 rw [hd] at h
 rw [xml,e8 (mz hr hO)]
 linear_combination (-I)*h +
   (eta x5 (yo:ℂ)*(r3*yo) - 2*p0)*Iq
end G0.CM
end
section
open Complex PeriodPair LSG.W0 LSG.L0
open scoped Real
namespace G0.CM
lemma zb:xg.g₂=4∧xg.g₃=0 :=
 ⟨xm2 _ rf rf,xm1 _ rf rf⟩
lemma z4 :
   xg.weierstrassP (xg.ω₁/2)=1 ∧
   xg.derivWeierstrassP (xg.ω₁/2)=0:=by
 let S:Sq xg varpi:=⟨varpi_pos,rf,rf⟩
 constructor
 · rw [S.xod,S.xkr,S.xmh,d5 zq]
   norm_num
 · exact (w7 _ xg.ω₁_div_two_notMem_lattice).2
     (by rw [show 2*(xg.ω₁/2)=xg.ω₁ by
       ring]; exact xg.ω₁_mem_lattice)
end G0.CM
end
section
open Filter Complex PeriodPair LSG.W0
open scoped Topology
namespace G0
namespace CM
open LSG.L0
lemma xbf (m n:ℤ) :
   let L:=xg
   let z:=L.ω₁/2+(m*L.ω₁+n*L.ω₂)
   (zeta L z - (p0:ℂ)/(varpi:ℂ)^2*z)/I =
     -2*(n:ℂ)*((p0:ℂ)/varpi):=by
 dsimp only
 have hΛ:(m:ℂ)*xg.ω₁+n*xg.ω₂∈xg.lattice :=
   PP.mpr ⟨m,n,rf⟩
 have h:=xds xg xg.ω₁_mem_lattice
   xg.ω₁_div_two_notMem_lattice
 rw [xis] at h
 rw [xh2 xg hΛ,xpm,xnv]
 rw [show zeta xg (xg.ω₁/2)=((p0/varpi:ℝ):ℂ)/2 by
   linear_combination -h/2]
 simp only [xg,ofReal_div]
 field_simp [zq',Iz]
 ; ring
end CM
end G0
end
section
namespace G0
open Finset
lemma xix (j:ℤ):0≤j*(j+1):=by
 rcases le_or_gt 0 j with hj | hj
 · exact mo hj (by omega)
 · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
lemma square_shift (j n:ℤ):0≤j^2+j+n^2:=by
 nlinarith [xix j,se n]
end G0
end
section
open Filter Complex PeriodPair LSG.W0
open scoped Topology Real
namespace G0
variable (L:Pe)
lemma sigma_double {z:ℂ} (hz:z∉L.lattice) :
   x4 L (2*z)=-(℘'[L] z)*x4 L z^4:=by
 obtain ⟨C,_,key⟩:=xcy L hz
 have atZero:=wc (u:=0)
   (F₁:=fun u↦((L.weierstrassPExcept 0 u - ℘[L] z)*u^2+1)*yv L u^2)
   (F₂:=fun u↦C*(x4 L (u-z)*x4 L (u+z)))
   (((((q8 L).sub c2).mul
       (cd.pow 2)).add c2).mul
       ((z8 L).continuous.continuousAt.pow 2))
   (by have hs:=v0 L; fun_prop) (by
     filter_upwards [xlo L 0 0,sW] with u hu hne
     have hu':u∉L.lattice:=by simpa using hu
     have hn:u≠0:=hne
     rw [← key u hu',va L u,vq L u]
     field_simp
     ; ring)
 simp only [zw,ne_eq,Of,n8,
   Mu,ze,sigmaProd_zero,ow,m5,zu,xfn] at atZero
 have hs:=yg L
 have hL:Ha (fun u => (℘[L] u - ℘[L] z)*x4 L u^2)
     (℘'[L] z*x4 L z^2+(℘[L] z - ℘[L] z)*(2*x4 L z^1*di (x4 L) z))
     z:=by
   have:=((za L hz).sub_const (℘[L] z)).mul ((hs z).hasDerivAt.pow 2)
   exact this
 have hR:Ha (fun u => C*(x4 L (u - z)*x4 L (u+z)))
     (C*(di (x4 L) (z - z)*1*x4 L (z+z) +
       x4 L (z - z)*(di (x4 L) (z+z)*1))) z:=by
   have h1:Ha (fun u => x4 L (u - z)) (di (x4 L) (z - z)*1) z :=
     (hs (z - z)).hasDerivAt.comp (h:=fun u => u - z) z ((h7 z).sub_const z)
   have h2:Ha (fun u => x4 L (u+z)) (di (x4 L) (z+z)*1) z :=
     (hs (z+z)).hasDerivAt.comp (h:=fun u => u+z) z ((h7 z).add_const z)
   exact (h1.mul h2).const_mul C
 have heq:(fun u => (℘[L] u - ℘[L] z)*x4 L u^2) =ᶠ[𝓝 z]
     fun u => C*(x4 L (u - z)*x4 L (u+z)):=by
   filter_upwards [(x3 L).mem_nhds hz] with u hu
   exact key u hu
 have:=hL.unique (hR.congr_of_eventuallyEq heq)
 simp only [s8,Ml,a2,xez,sigma_zero,
   oe,m5] at this
 rw [tw]
 linear_combination (x4 L (z+z))*atZero+(x4 L z)^2*this
end G0
namespace G0.CM
open LSG.L0
lemma xhb :
   x4 xg (xg.ω₁/2)^4=e6 (p0/2)/2:=by
 let L:=xg
 let z:=L.ω₁/2
 have hz:z∉L.lattice:=L.ω₁_div_two_notMem_lattice
 have hL:=((yg L (2*z)).hasDerivAt).comp z
   (h:=fun w:ℂ => 2*w) ((h7 z).const_mul 2)
 have hR:=(z9 L hz).neg.mul
   (((yg L z).hasDerivAt).pow 4)
 have eqn:(fun u:ℂ => x4 L (2*u)) =ᶠ[𝓝 z] fun u =>
     -℘'[L] u*x4 L u^4:=by
   filter_upwards [(x3 L).mem_nhds hz] with u hu
   exact G0.sigma_double L hu
 have h:=hL.unique (hR.congr_of_eventuallyEq eqn)
 have hd:2*z=L.ω₁:=by dsimp [z]; ring
 simp only [Pi.neg_apply,Pi.pow_apply] at h
 rw [hd,xiw L L.ω₁_mem_lattice,
   js L L.ω₁_div_two_notMem_lattice,
   z4.1,z4.2,zb.1,xis] at h
 have he:(((p0/varpi:ℝ):ℂ)*(L.ω₁/2))=(p0:ℂ)/2:=by
   change _*((varpi:ℂ)/2)=_
   push_cast
   field_simp [zq'] ; exact d5 (oz.mpr varpi_pos.ne')
 rw [he] at h
 change x4 L z^4=_
 linear_combination h/4
lemma xha:1<‖x4 xg (xg.ω₁/2)‖:=by
 have h:=cA norm xhb
 rw [np,ni,nB] at h
 norm_num at h
 have he:=aZ (p0/2)
 have hp:=pg
 by_contra! hn
 have hpw:=po (nm _) hn 4
 norm_num at hpw
 linarith
end G0.CM
end
section
open Complex PeriodPair LSG.W0
open scoped Real
namespace G0.CM
lemma xlz (L:Pe) (z:ℂ) {s:ℂ} (hΛ:s∈L.lattice)
   (he:0≤(eta L s*(z+s/2)).re):‖x4 L z‖≤‖x4 L (z+s)‖:=by
 rw [j0 L hΛ,n0,n0,nB,
   show ‖zg L s‖=1 by unfold zg; split <;> simp,oe]
 exact l9 (nm _) (Real.one_le_exp he)
lemma xaq (m n:ℤ) :
   1<‖x4 xg (xg.ω₁/2+(m*xg.ω₁+n*xg.ω₂))‖:=by
 apply xha.trans_le (xlz _ _ (PP.mpr ⟨m,n,rf⟩) ?_)
 rw [xpm]
 have hK:0≤(m:ℝ)^2+m+(n:ℝ)^2:=by exact_mod_cast G0.square_shift m n
 have hId:(xnv m n*(xg.ω₁/2+(m*xg.ω₁+n*xg.ω₂)/2)).re =
     p0/2*((m:ℝ)^2+m+(n:ℝ)^2):=by
   simp [xnv,xg,mE,mB,a8,a7,
     sT,sS]
   field_simp [varpi_pos.ne'] ; ring
 rw [hId]
 positivity
end G0.CM
end
section
namespace G0
open Real
def ya (hex:Bo):Pe:=if hex then CM.x5 else CM.xg
def x1 (hex:Bo):ℝ:=if hex then CM.yo else CM.varpi
def xe (hex:Bo):ℝ:=if hex then s0 3/2 else 1
private lemma kv (x y a b:ℝ) (hx:0<x) (hy:0<y)
   (ha:0≤a) (hb:0≤b) (hs:a+b=1) :
   Ga (a*x+b*y)≤a*Ga x+b*Ga y :=
 cM.2 (x:=x) (y:=y) hx hy ha hb hs
private lemma ws {x:ℝ} (hx:0<x) (hu:x<1) :
   1≤(1+x*(1 - x))*x*Ga x:=by
 have h:=kv (x+1) (x+1+1) x (1 - x)
   (by linarith) (by linarith) hx.le (by linarith) (by ring)
 rw [show x*(x+1)+(1 - x)*(x+1+1)=2 by ring,
   show Ga 2=1 by simp,
   Gm (by linarith:x+1≠0),Gm hx.ne'] at h
 linarith only [h]
private lemma wr {x:ℝ} (hx:0<x) (hu:x≤1/2) :
   x*Ga x≤1 - 2*x+x*s0 π:=by
 have h:=kv 1 (1/2+1) (1 - 2*x) (2*x)
   (by norm_num) (by norm_num) (by linarith) (by linarith) (by ring)
 rw [show (1 - 2*x)*1+2*x*(1/2+1)=x+1 by ring,
   Gm hx.ne',Gn,Gm (by norm_num:(1/2:ℝ)≠0),
   Go] at h
 linarith only [h]
lemma yz (hex:Bo) :
   2≤x1 hex∧6*x1 hex/π<8:=by
 have sp:=ss ps.le
 have s2:=ss (show 0≤2*π by positivity)
 have upper:s0 π<9/5:=by nlinarith [ph,s6 π]
 cases hex
 · change 2≤Ga (1/4)^2/(2*s0 (2*π))∧_
   change _∧6*(Ga (1/4)^2/(2*s0 (2*π)))/π<8
   have lo:=ws (x:=1/4) (by norm_num) (by norm_num)
   have hi:=wr (x:=1/4) (by norm_num) (by norm_num)
   have g1:(33/10:ℝ)≤Ga (1/4):=by linarith
   have g2:Ga (1/4)≤4:=by linarith
   have z1:2<s0 (2*π):=by nlinarith [s6 (2*π),pg]
   have z2:s0 (2*π)<13/5:=by nlinarith [ph]
   constructor
   · apply (ld (by positivity)).2
     nlinarith [po (by norm_num) g1 2]
   · rw [d0 ps,← my,d0 (by positivity)]
     nlinarith [po (Gp (by norm_num)).le g2 2,
       mJ z1 ps,pg]
 · change 2≤Ga (1/3)^3/(2*π)∧_
   change _∧6*(Ga (1/3)^3/(2*π))/π<8
   have lo:=ws (x:=1/3) (by norm_num) (by norm_num)
   have hi:=wr (x:=1/3) (by norm_num) (by norm_num)
   have g1:(12/5:ℝ)≤Ga (1/3):=by linarith
   have g2:Ga (1/3)≤14/5:=by linarith
   constructor
   · apply (ld (by positivity)).2
     nlinarith [po (by norm_num) g1 3,ph]
   · rw [d0 ps,← my,d0 (by positivity)]
     nlinarith [po (Gp (by norm_num)).le g2 3,
       po (by norm_num:(0:ℝ)≤3) pg.le 2]
end G0
end
section
open Complex LSG.W0 Filter
open scoped Topology
namespace GammaSigmaOrbit
lemma pair (u:ℂ) :
   xk u*xk (-u)=(1-u^2)*e6 (u^2):=by
 unfold xk
 rw [bJ,← ed]
 congr 1
 · ring
 · congr 1
   ring
lemma square_orbit (u:ℂ) :
   (xk u*xk (-u)) *
     (xk (I*u)*xk (-(I*u)))=1-u^4:=by
 rw [pair,pair,mw,Iq,n9,bJ,← ed,
   aQ,ew,m5]
 ring
lemma hex_orbit (r u:ℂ) (hr:r^2+r+1=0) :
   (xk u*xk (-u)) *
     (xk (r*u)*xk (-(r*u))) *
     (xk (r^2*u)*xk (-(r^2*u)))=1-u^6:=by
 have cube:r^3=1:=by linear_combination (r-1)*hr
 have four:r^4=r:=by linear_combination r*cube
 have six:r^6=1:=by linear_combination (r^3+1)*cube
 rw [pair,pair,pair]
 have rearr (a b c d e f:ℂ):a*b*(c*d)*(e*f)=a*c*e*(b*d*f):=by ring
 rw [rearr,← ed,← ed]
 have hz:u^2+(r*u)^2+(r^2*u)^2=0:=by
   linear_combination u^2*(hr+four)
 rw [hz,ew,m5]
 linear_combination (-u^2+u^4)*hr+(-u^2+u^4)*four+(u^4-u^6)*six
lemma xkb {ι:Type*} (S:Fn ι) (u:ι→ℂ) (d:ℕ) :
   ‖∏ i∈S,(1-u i^d)‖≤ep (∑ i∈S,‖u i‖^d):=by
 rw [n2,eA]
 apply p3 (fun _ _↦nm _)
 intro i _
 calc
   ‖1-u i^d‖≤‖(1:ℂ)‖+‖u i^d‖:=n4 ..
   _=1+‖u i‖^d:=by simp
   _≤ep _:=by linarith [aZ (‖u i‖^d)]
lemma xmo (r:ℝ) (hr:r^2≤1/2):3*r^4≤p0/2*r^2:=by
 nlinarith [mo (se r) (sg.mpr hr),
   mo (se r) (sg.mpr pg.le)]
lemma xo2 (r:ℝ) (hr:r^2≤3/4) :
   (64/27)*(5/4)*r^6≤p0/s0 3*r^2:=by
 have h₄:r^4≤(3/4:ℝ)^2:=by
   nlinarith [mo (sg.mpr hr) (show 0≤3/4+r^2 by positivity)]
 have hs:s0 3≤9/5:=by
   rw [sI]
   norm_num
 have hπ:(5/3:ℝ)≤p0/s0 3:=by
   apply (ld (by positivity)).mpr
   linarith [pg]
 nlinarith [mo (se r) (sg.mpr h₄),
   mo (se r) (sg.mpr hπ)]
lemma xbm (N:ℕ) :
   (∑ i∈ra (N+1),1/((i:ℝ)+1)^3)+1/(2*((N:ℝ)+1)^2)≤3/2 ∧
   (∑ i∈ra (N+1),1/((i:ℝ)+1)^5)+1/(4*((N:ℝ)+1)^4)≤5/4:=by
 induction N with
 | zero => norm_num
 | succ n ih =>
   rcases ih with ⟨ih3,ih5⟩
   have step3:1/((n:ℝ)+2)^3+1/(2*((n:ℝ)+2)^2)≤1/(2*((n:ℝ)+1)^2):=by
     field_simp
     ring_nf
     nlinarith [se (n:ℝ),pw (c0 (α:=ℝ) n) 3,
       pw (c0 (α:=ℝ) n) 4,pw (c0 (α:=ℝ) n) 5,
       pw (c0 (α:=ℝ) n) 6,pw (c0 (α:=ℝ) n) 7]
   have step5:1/((n:ℝ)+2)^5+1/(4*((n:ℝ)+2)^4)≤1/(4*((n:ℝ)+1)^4):=by
     field_simp
     ring_nf
     nlinarith [se (n:ℝ),pw (c0 (α:=ℝ) n) 3,
       pw (c0 (α:=ℝ) n) 4,pw (c0 (α:=ℝ) n) 5,
       pw (c0 (α:=ℝ) n) 6,pw (c0 (α:=ℝ) n) 7]
   rw [sB _ (n+1),sB _ (n+1)]
   push_cast
   simp only [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
   constructor <;> linarith
lemma hex_squared_length (m n:ℝ) :
   3*m^2≤4*(m^2-m*n+n^2)∧3*n^2≤4*(m^2-m*n+n^2) ∧
     3*(m-n)^2≤4*(m^2-m*n+n^2):=by
 refine ⟨?_,?_,?_⟩ <;> nlinarith [se (m-2*n),se (2*m-n),se (m+n)]
def squareFace (N u:ℤ):Fi 8→ℤ × ℤ
 | 0 => (N,u)
 | 1 => (N-u,N)
 | 2 => (-u,N)
 | 3 => (-N,N-u)
 | 4 => (-N,-u)
 | 5 => (u-N,-N)
 | 6 => (u,-N)
 | 7 => (N,u-N)
lemma square_shell_cover (N m n:ℤ) (hN:0<N)
   (hm:-N≤ m∧m≤N) (hn:-N≤n∧n≤N)
   (boundary:m=N∨n=N∨m=-N∨n=-N) :
   ∃ i:Fi 8,∃ u:ℤ,0≤u∧u<N∧squareFace N u i=(m,n):=by
 have faces:(m=N∧0≤n∧n<N) ∨
     (n=N∧0< m∧m≤N) ∨
     (n=N∧-N< m∧m≤0) ∨
     (m=-N∧0<n∧n≤N) ∨
     (m=-N∧-N<n∧n≤0) ∨
     (n=-N∧-N≤ m∧m<0) ∨
     (n=-N∧0≤ m∧m<N) ∨
     (m=N∧-N≤n∧n<0):=by omega
 rcases faces with h | h | h | h | h | h | h | h
 · refine ⟨0,n,by omega,by omega,?_⟩
   change (N,n)=(m,n)
   congr 1
   omega
 · refine ⟨1,N-m,by omega,by omega,?_⟩
   change (N-(N-m),N)=(m,n)
   congr 1 <;> omega
 · refine ⟨2,-m,by omega,by omega,?_⟩
   change (-(-m),N)=(m,n)
   congr 1 <;> omega
 · refine ⟨3,N-n,by omega,by omega,?_⟩
   change (-N,N-(N-n))=(m,n)
   congr 1 <;> omega
 · refine ⟨4,-n,by omega,by omega,?_⟩
   change (-N,-(-n))=(m,n)
   congr 1 <;> omega
 · refine ⟨5,m+N,by omega,by omega,?_⟩
   change (m+N-N,-N)=(m,n)
   congr 1 <;> omega
 · refine ⟨6,m,by omega,by omega,?_⟩
   change (m,-N)=(m,n)
   congr 1
   omega
 · refine ⟨7,n+N,by omega,by omega,?_⟩
   change (N,n+N-N)=(m,n)
   congr 1 <;> omega
def hexFace (N u:ℤ):Fi 6→ℤ × ℤ
 | 0 => (N,u)
 | 1 => (N-u,N)
 | 2 => (-u,N-u)
 | 3 => (-N,-u)
 | 4 => (u-N,-N)
 | 5 => (u,u-N)
lemma hex_shell_cover (N m n:ℤ) (hN:0<N)
   (hm:-N≤ m∧m≤N) (hn:-N≤n∧n≤N)
   (hmn:-N≤ m - n∧m - n≤N)
   (boundary:m=N∨n=N∨m=-N∨n=-N∨m - n=N∨m - n=-N) :
   ∃ i:Fi 6,∃ u:ℤ,0≤u∧u<N∧hexFace N u i=(m,n):=by
 have faces:(m=N∧0≤n∧n<N) ∨
     (n=N∧0< m∧m≤N) ∨
     (m-n=-N∧-N< m∧m≤0) ∨
     (m=-N∧-N<n∧n≤0) ∨
     (n=-N∧-N≤ m∧m<0) ∨
     (m-n=N∧0≤ m∧m<N):=by omega
 rcases faces with h | h | h | h | h | h
 · refine ⟨0,n,by omega,by omega,?_⟩
   change (N,n)=(m,n)
   congr 1
   omega
 · refine ⟨1,N-m,by omega,by omega,?_⟩
   change (N-(N-m),N)=(m,n)
   congr 1 <;> omega
 · refine ⟨2,-m,by omega,by omega,?_⟩
   change (-(-m),N-(-m))=(m,n)
   congr 1 <;> omega
 · refine ⟨3,-n,by omega,by omega,?_⟩
   change (-N,-(-n))=(m,n)
   congr 1 <;> omega
 · refine ⟨4,m+N,by omega,by omega,?_⟩
   change (m+N-N,-N)=(m,n)
   congr 1 <;> omega
 · refine ⟨5,m,by omega,by omega,?_⟩
   change (m,m-N)=(m,n)
   congr 1
   omega
end GammaSigmaOrbit
namespace G0
open CM
lemma xfb (L:Pe) (z:ℂ) :
   ∃ a b:ℝ,∃ s∈L.lattice,|a|≤1/2∧|b|≤1/2 ∧
     z=(a*L.ω₁+b*L.ω₂)+s:=by
 let x:=L.basis.repr z 0
 let y:=L.basis.repr z 1
 refine ⟨x - r0 x,y - r0 y,(r0 x:ℂ)*L.ω₁+(r0 y:ℂ)*L.ω₂,
   PP.mpr ⟨_,_,rf⟩,aD x,aD y,?_⟩
 have h:=L.basis.sum_repr z
 rw [Fw,PeriodPair.basis_zero,PeriodPair.basis_one] at h
 change (x:ℂ)*L.ω₁+(y:ℂ)*L.ω₂=z at h
 push_cast
 linear_combination -h
def y0 (hex:Bo):ℝ :=
 p0/(2*xe hex*x1 hex^2)
lemma xl9 (hex:Bo) {s:ℂ} (hs:s∈(ya hex).lattice) :
   eta (ya hex) s=(2*y0 hex:ℝ)*(sR ℂ) s:=by
 cases hex
 · change eta xg s=_
   rw [xp1.eta_eq_conj hs,xis,aj]
   simp [y0,xe,x1,xg]
   field_simp [zq']
 · change eta x5 s=_
   rw [xoe.eta_eq_conj hs,xnu,aj]
   simp [y0,xe,x1,x5,xml,r3]
   field_simp [omegaRho_ne_zero',Real.sqrt_ne_zero'.mpr (by norm_num:(0:ℝ)<3)]
lemma xf6 (hex:Bo) (z:ℂ) {s:ℂ}
   (hs:s∈(ya hex).lattice) :
   ‖x4 (ya hex) (z+s)‖*ep (-y0 hex*‖z+s‖^2) =
   ‖x4 (ya hex) z‖*ep (-y0 hex*‖z‖^2):=by
 rw [j0 _ hs,n0,n0,nB,
   show ‖zg (ya hex) s‖=1 by unfold zg; split <;> simp,oe,
   mc (ep _),m1,← ea,xl9 hex hs]
 congr 2
 simp [sx,nS,mE,mB]
 ring
private lemma xc0 (L:Pe) {c:ℂ} (hc:LSG.CM.IsLatUnit L c) (z:ℂ) :
   HP (fun l:L.lattice↦xk (c*(z/l))) (yv L z):=by
 have h:=(yx L).hasProd (aG z)
 have g:=(LSG.CM.xmz L hc).symm.hasProd_iff.mpr h
 convert g using 1
 funext l
 change xk _=xk (z/(c⁻¹*(l:ℂ)))
 congr 1
 simp [dq,mc,mZ]
private lemma xjf {L:Pe} {c:ℂ} {P:ℂ} {z:ℂ}
   (h:HP (fun l:L.lattice↦xk (c*(z/l))) P) :
   HP (fun l:L.lattice↦xk (-(c*(z/l)))) P:=by
 simpa [cq,d8] using (Ei L.lattice).hasProd_iff.mpr h
lemma xe1 (z:ℂ) :
   HP (fun l:xg.lattice↦1 - (z/(l:ℂ))^4)
     (yv xg z^4):=by
 have h:=(yx xg).hasProd (aG z)
 have hn:=(Ei xg.lattice).hasProd_iff.mpr h
 have hi:=xc0 _ xp1.unit z
 have hn':HP (fun l:xg.lattice↦xk (-(z/l)))
     (yv xg z):=by simpa [cq,d8] using hn
 rw [show yv xg z^4=(yv xg z^2)^2 by ring]
 simpa only [GammaSigmaOrbit.square_orbit,← p6] using
   (h.mul hn').mul (hi.mul (xjf hi))
lemma xhq (z:ℂ) :
   HP (fun l:x5.lattice↦1 - (z/(l:ℂ))^6)
     (yv x5 z^6):=by
 have h:=(yx x5).hasProd (aG z)
 have hn':HP (fun l:x5.lattice↦xk (-(z/l)))
     (yv x5 z):=by
   simpa [cq,d8] using (Ei x5.lattice).hasProd_iff.mpr h
 have hr:=xc0 _ xoe.unit z
 have hr₂:LSG.CM.IsLatUnit x5 (rho^2):=by
   refine ⟨pe _ xk2,?_,?_⟩
   · intro x hx
     simpa [sq,m1] using xoe.unit.mul_mem _ (xoe.unit.mul_mem _ hx)
   · intro x hx
     simpa [sq,m1] using xoe.unit.inv_mul_mem _ (xoe.unit.inv_mul_mem _ hx)
 have h₂:=xc0 _ hr₂ z
 have v:=((h.mul hn').mul (hr.mul (xjf hr))).mul (h₂.mul (xjf h₂))
 have cyc:rho^2+rho+1=0:=by rw [xoj]; ring
 convert v using 1
 · funext l
   exact (GammaSigmaOrbit.hex_orbit _ _ cyc).symm
 · ring
end G0
namespace G0
open CM Finset
open scoped BigOperators
private def xa4 (L:Pe) (mn:ℤ × ℤ):L.lattice :=
 ⟨mn.1*L.ω₁+mn.2*L.ω₂,PP.mpr ⟨_,_,rf⟩⟩
private def ju {L:Pe} (l:L.lattice):ℤ × ℤ :=
 (L.latticeBasis.repr l 0,L.latticeBasis.repr l 1)
private lemma xht {L:Pe} (l:L.lattice):xa4 L (ju l)=l:=by
 apply Sb
 have h:=L.latticeBasis.sum_repr l
 rw [Fw] at h
 simpa [xa4,ju,zs] using cA (fun v:L.lattice↦(v:ℂ)) h
private def radius (hex:Bo) (mn:ℤ × ℤ):ℕ :=
 Ma (Ma mn.1.natAbs mn.2.natAbs) (if hex then (mn.1-mn.2).natAbs else 0)
private lemma xn6 {hex:Bo} {L:Pe} {l:L.lattice}
   (h:radius hex (ju l)=0):(l:ℂ)=0:=by
 obtain ⟨hm,hn⟩:(ju l).1=0∧(ju l).2=0:=by
   have z:Ma (ju l).1.natAbs (ju l).2.natAbs≤0 :=
     (la _ _).trans (Nat.le_of_eq h)
   simpa using z
 rw [← xht l]
 simp [xa4,hm,hn]
private lemma xo4 (hex:Bo) (m n:ℤ) {N:ℕ}
   (eqN:radius hex (m,n)=N) (hN:0<N) :
   ∃ i:Fi (if hex then 6 else 8),∃ u:ℕ,u<N ∧
     (if h:hex then GammaSigmaOrbit.hexFace N u (Fc (by simp [h]) i)
       else GammaSigmaOrbit.squareFace N u (Fc (by simp [h]) i))=(m,n):=by
 have h:=cA (fun j:ℕ↦(j:ℤ)) eqN
 cases hex
 · have eqMax:Ma |m| |n|=(N:ℤ):=by simpa [radius] using h
   obtain ⟨i,u,hu,hu',he⟩:=GammaSigmaOrbit.square_shell_cover N m n (by omega)
     (by rw [← eqMax]; grind [a0]) (by rw [← eqMax]; grind [a0])
     (by simp [abs,aH] at eqMax; split_ifs at eqMax <;> omega)
   exact ⟨i,u.toNat,by omega,by simpa [tN hu] using he⟩
 · have eqMax:Ma |m| (Ma |n| |m-n|)=(N:ℤ):=by simpa [radius] using h
   obtain ⟨i,u,hu,hu',he⟩:=GammaSigmaOrbit.hex_shell_cover N m n (by omega)
     (by rw [← eqMax]; grind [a0]) (by rw [← eqMax]; grind [a0])
     (by rw [← eqMax]; grind [a0])
     (by simp [abs,aH] at eqMax; split_ifs at eqMax <;> omega)
   exact ⟨i,u.toNat,by omega,by simpa [tN hu] using he⟩
private lemma xov (hex:Bo) (L:Pe) (S:Fn L.lattice)
   {N:ℕ} (hN:0<N) :
   (S.filter (fun l↦radius hex (ju l)=N)).card≤(if hex then 6 else 8)*N:=by
 classical
 let face (v:Fi (if hex then 6 else 8) × Fi N):L.lattice:=xa4 L
   (if h:hex then GammaSigmaOrbit.hexFace N v.2 (Fc (by simp [h]) v.1)
     else GammaSigmaOrbit.squareFace N v.2 (Fc (by simp [h]) v.1))
 have covers:Set.SurjOn face (ui:Fn (Fi (if hex then 6 else 8) × Fi N))
     (↑(S.filter (fun l↦radius hex (ju l)=N))):=by
   intro l hl
   have eqN:=(mi.mp hl).2
   obtain ⟨i,u,hu,he⟩:=xo4 hex (ju l).1 (ju l).2 eqN hN
   refine ⟨(i,⟨u,hu⟩),mK _,?_⟩
   exact (cA (xa4 L) he).trans (xht l)
 simpa using Finset.card_le_card_of_surjOn face covers
private lemma xmg {L:Pe} (hex:Bo) (S:Fn L.lattice)
   (f:L.lattice→ℝ) (w:ℕ→ℝ) (hw:∀ n,0≤w n)
   (hzero:∀ l:L.lattice,(l:ℂ)=0→f l=0)
   (hbound:∀ l i,radius hex (ju l)=i+1→f l≤w i) :
   ∑ l∈S,f l≤∑ i∈ra (S.sup fun l↦radius hex (ju l)),
     ((if hex then 6 else 8:ℕ)*(i+1):ℕ)*w i:=by
 classical
 let rad (l:L.lattice):=radius hex (ju l)
 let K:=S.sup rad
 have h:=sum_fiberwise_of_maps_to (t:=ra (K+1)) (g:=rad)
   (fun l hl↦mr.mpr (lX (le_sup hl))) f
 rw [← h,sP,show (∑ l∈S with rad l=0,f l)=0 from
   sL fun l hl↦hzero l (xn6 (mi.mp hl).2),a2]
 apply sm
 intro i _
 calc
   _≤∑ _l∈S.filter (fun l↦rad l=i+1),w i :=
     sm fun l hl↦hbound l i (mi.mp hl).2
   _=((S.filter (fun l↦rad l=i+1)).card:ℝ)*w i:=by simp
   _≤_:=mg (by exact_mod_cast xov hex L S (sZ i))
     (hw i)
end G0
namespace G0
open CM Finset
private lemma xg0 (hex:Bo) (a b:ℝ) :
   ‖(a:ℂ)*(ya hex).ω₁+(b:ℂ)*(ya hex).ω₂‖^2 =
     (x1 hex)^2*(if hex then a^2-a*b+b^2 else a^2+b^2):=by
 cases hex <;> simp [sx,nS,ya,x1,
   xg,x5,rho,r3,mE,mB] <;> ring_nf
 rw [ss (by norm_num:(0:ℝ)≤3)]
 ring
private lemma xnl (hex:Bo) (l:(ya hex).lattice) (i:ℕ)
   (hi:radius hex (ju l)=i+1) :
   (x1 hex)^2*((i:ℝ)+1)^2≤(if hex then 4/3 else 1:ℝ)*‖(l:ℂ)‖^2:=by
 let m:=(ju l).1
 let n:=(ju l).2
 have v:(l:ℂ)=(m:ℂ)*(ya hex).ω₁+(n:ℂ)*(ya hex).ω₂ :=
   (cA (fun t:(ya hex).lattice↦(t:ℂ)) (xht l)).symm
 have v':=xg0 hex (m:ℝ) (n:ℝ)
 push_cast at v'
 rw [v,v',mZ]
 apply me _ (se _)
 have e:=cA (fun j:ℕ↦(j:ℝ)) hi
 change ((Ma (Ma m.natAbs n.natAbs) (if hex then (m-n).natAbs else 0):ℕ):ℝ)=_ at e
 cases hex
 · have eqMax:Ma |(m:ℝ)| |(n:ℝ)|=i+1:=by simpa [cJ] using e
   rw [← eqMax]
   simp only [Bf,↓rd,oe]
   rw [aH]; split <;> rw [sq_abs] <;> nlinarith [se (m:ℝ),se (n:ℝ)]
 · have eqMax:Ma |(m:ℝ)| (Ma |(n:ℝ)| |(m:ℝ)-n|)=i+1:=by
     simpa [cJ] using e
   rw [← eqMax]
   simp only [↓rd]
   have h:=GammaSigmaOrbit.hex_squared_length (m:ℝ) (n:ℝ)
   simp only [aH]
   split_ifs <;> rw [sq_abs] <;> linarith [h.1,h.2.1,h.2.2]
private lemma xol (hex:Bo) (z:ℂ) (l:(ya hex).lattice) (i:ℕ)
   (hi:radius hex (ju l)=i+1) :
   ‖z/l‖^2≤(if hex then 4/3 else 1:ℝ)*(‖z‖/x1 hex)^2/((i:ℝ)+1)^2:=by
 have low:=xnl hex l i hi
 have hw:0<x1 hex:=by linarith [(yz hex).1]
 have hK:0<(if hex then 4/3 else 1:ℝ):=by split <;> norm_num
 have pos:0<‖(l:ℂ)‖^2:=pos_of_mul_pos_right
   (l6 (by positivity) low) hK.le
 rw [ni,dw,dw,dA pos (by positivity),
   mul_div_assoc',dm,ld (by positivity)]
 calc
   _=‖z‖^2*((x1 hex)^2*((i:ℝ)+1)^2):=by ring
   _≤‖z‖^2*((if hex then 4/3 else 1:ℝ)*‖(l:ℂ)‖^2) :=
     me low (se _)
   _=_:=by ring
end G0
namespace G0
open CM Finset GammaSigmaOrbit
private lemma xm4 (S:Fn xg.lattice) (z:ℂ) :
   ∑ l∈S,‖z/(l:ℂ)‖^4≤12*(‖z‖/x1 Bl)^4:=by
 let r:=‖z‖/x1 Bl
 let K:=S.sup fun l↦radius Bl (ju l)
 let w (i:ℕ):=r^4/((i:ℝ)+1)^4
 have h:=xmg Bl S (fun l↦‖z/(l:ℂ)‖^4) w (fun _↦by dsimp [w]; positivity)
   (by intro l hl; simp [hl]) (by
     intro l i hi
     have low:=xol Bl z l i hi
     simp only [Bf,↓rd,oe] at low
     have up:=po (se _) low 2
     simpa [w,r,dw,← p9] using up)
 apply h.trans
 change (∑ i∈ra K,((8*(i+1):ℕ):ℝ)*w i)≤12*r^4
 have cost (i:ℕ):((8*(i+1):ℕ):ℝ)*w i=(8*r^4)*(1/((i:ℝ)+1)^3):=by
   dsimp [w]; push_cast; field_simp
 simp_rw [cost]
 rw [← m2]
 have h₃:=(xbm K).1
 rw [sB] at h₃
 have hpos:0≤1/((K:ℝ)+1)^3:=by positivity
 have hpos':0≤1/(2*((K:ℝ)+1)^2):=by positivity
 nlinarith only [mo (show 0≤8*r^4 by positivity)
   (show 0≤3/2 - ∑ i∈ra K,1/((i:ℝ)+1)^3 by linarith)]
private lemma xo3 (S:Fn x5.lattice) (z:ℂ) :
   ∑ l∈S,‖z/(l:ℂ)‖^6≤6*(64/27*(5/4)*(‖z‖/x1 Bt)^6):=by
 let r:=‖z‖/x1 Bt
 let K:=S.sup fun l↦radius Bt (ju l)
 let w (i:ℕ):=(64/27)*r^6/((i:ℝ)+1)^6
 have h:=xmg Bt S (fun l↦‖z/(l:ℂ)‖^6) w (fun _↦by dsimp [w]; positivity)
   (by intro l hl; simp [hl]) (by
     intro l i hi
     have low:=xol Bt z l i hi
     have up:=po (se _) low 3
     change _≤((4/3:ℝ)*r^2/((i:ℝ)+1)^2)^3 at up
     norm_num [w,dw,mw,← p9] at up ⊢
     exact up)
 apply h.trans
 change (∑ i∈ra K,((6*(i+1):ℕ):ℝ)*w i)≤6*(64/27*(5/4)*r^6)
 have cost (i:ℕ):((6*(i+1):ℕ):ℝ)*w i=(6*(64/27)*r^6)*(1/((i:ℝ)+1)^5):=by
   dsimp [w]; push_cast; field_simp
 simp_rw [cost]
 rw [← m2]
 have h₅:=(xbm K).2
 rw [sB] at h₅
 have hpos:0≤1/((K:ℝ)+1)^5:=by positivity
 have hpos':0≤1/(4*((K:ℝ)+1)^4):=by positivity
 nlinarith only [mo (show 0≤6*(64/27:ℝ)*r^6 by positivity)
   (show 0≤5/4 - ∑ i∈ra K,1/((i:ℝ)+1)^5 by linarith)]
private lemma xmi {L:Pe} {z:ℂ} {d:ℕ} {B:ℝ} (hd:0<d)
   (hp:HP (fun l:L.lattice↦1 - (z/(l:ℂ))^d) (yv L z^d))
   (bound:∀ S:Fn L.lattice,∑ l∈S,‖z/(l:ℂ)‖^d≤d*B) :
   ‖yv L z‖≤ep B:=by
 have top:‖yv L z^d‖≤ep ((d:ℝ)*B) :=
   le_of_tendsto' hp.norm fun S↦by
     simpa only [n2] using (xkb S _ d).trans (el.mpr (bound S))
 rw [np,eu] at top
 exact le_of_not_gt fun bad↦(pO bad (eo _).le hd.ne').not_ge top
private lemma xgu (hex:Bo) (a b:ℝ) (ha:|a|≤1/2) (hb:|b|≤1/2) :
   let z:=(a:ℂ)*(ya hex).ω₁+(b:ℂ)*(ya hex).ω₂
   ‖x4 (ya hex) z‖*ep (-y0 hex*‖z‖^2)≤x1 hex:=by
 intro z
 let r:=‖z‖/x1 hex
 have hw:0<x1 hex:=by linarith [(yz hex).1]
 have form:r^2=(if hex then a^2-a*b+b^2 else a^2+b^2):=by
   dsimp only [r,z]; rw [dw,xg0,bO _ (pe _ hw.ne')]
 have aa:=sq_le_sq' (a0.mp ha).1 (a0.mp ha).2
 have bb:=sq_le_sq' (a0.mp hb).1 (a0.mp hb).2
 have ab:-(a*b)≤1/4:=by
   have:=m0 ha hb (ag b) (by norm_num)
   rw [← a5] at this
   linarith [ny (a*b)]
 have localR:r^2≤(if hex then 3/4 else 1/2:ℝ):=by
   rw [form]; split <;> nlinarith
 have zr:‖z‖≤x1 hex:=by
   have h1:r≤1:=by
     apply lO (n:=2) (by decide) zo
     split at localR <;> linarith
   exact (d1 hw).mp h1
 have bound:‖yv (ya hex) z‖≤ep (y0 hex*‖z‖^2):=by
   cases hex
   · apply (xmi (by decide:0<4) (xe1 z)
       (B:=3*r^4) (fun S↦by
         change _≤4*(3*(‖z‖/x1 Bl)^4)
         linarith only [xm4 S z])).trans
     apply el.mpr
     convert xmo r localR using 1
     dsimp [r,y0,xe]; ring
   · apply (xmi (by decide:0<6) (xhq z)
       (B:=64/27*(5/4)*r^6) (xo3 · z)).trans
     apply el.mpr
     convert xo2 r localR using 1
     dsimp [r,y0,xe]; ring
 rw [x4,n0,m1]
 apply l8 _ zr
 apply mul_le_of_le_one_right (nm _)
 calc
   _≤ep (y0 hex*‖z‖^2)*ep (-y0 hex*‖z‖^2) :=
     mg bound (eo _).le
   _=1:=by rw [← ea,← a6,aQ,Ml,Real.exp_zero]
lemma xad (hex:Bo) (z:ℂ) :
   ‖x4 (ya hex) z‖≤x1 hex*ep (y0 hex*‖z‖^2):=by
 obtain ⟨a,b,s,hs,ha,hb,hz⟩:=xfb (ya hex) z
 have h:=xgu hex a b ha hb
 rw [hz,← df (eo _),dq,← eb,← n5,
   xf6 hex _ hs]
 exact h
end G0
end
open scoped Real
open Complex G0
lemma xmd:∀ (b:Bo) (hb:b=Bl) (L:Pe),
   let w:ℝ:=if b then Ga (1/3)^3/(2*π) else Ga (1/4)^2/(2*√(2*π))
   let v:ℂ:=√(3:ℝ)
   L.ω₁=w→ L.ω₂=(if b then (-1+I*v)/2 else I)*w →
   let u:=if b then (2*L.ω₁+L.ω₂)/3 else L.ω₁/2
   let θ:=if b then 2*π/(v*w)/(w:ℂ) else (π:ℂ)/(w:ℂ)^2
   let S:=fun z:ℂ => z*∏' l:L.lattice,
     (1-z/l)*e6 (z/l+(z/l)^2/2)
   let Z:=fun z:ℂ => ∑' l:L.lattice,(1/(z-l)+1/(l:ℂ)+z/(l:ℂ)^2)
   (L.g₂=(if b then 0 else 4)∧L.g₃=(if b then 1 else 0)) ∧
   (L.weierstrassP u=(if b then 0 else 1) ∧
     (if b then L.derivWeierstrassP u=I∨L.derivWeierstrassP u=-I
      else L.derivWeierstrassP u=0)) ∧
   (∀ m n:ℤ,let z:=u+(m*L.ω₁+n*L.ω₂);
               (Z z-θ*z)/I=-2*(if b then (n:ℂ)+1/3 else n)*((π:ℂ)/w)∧1<‖S z‖) ∧
   ∀ z:ℂ,‖S z‖≤w*ep (π/(2*(if b then √3/2 else 1)*w^2)*‖z‖^2):=by
 intro b hb L w v h1 h2
 subst hb
 have e:L=ya Bl:=by
   cases L; simp only [ya,Bf,ia] at h1 h2 ⊢
   congr
 subst L
 exact ⟨CM.zb,CM.z4,
   fun m n => ⟨CM.xbf m n,CM.xaq m n⟩,xad Bl⟩
lemma solution:C2.H1:=xmd
end
namespace H2
noncomputable section
section
namespace G0
open PowerSeries Finset
lemma kh {K:Type*} [Fe K] [Ch K]
   (c Δ:K) (hΔ:Δ≠0) (P:Po K)
   (zeros:∀ m:ℕ,P.eval (c+m*Δ)=0):P=0:=by
 classical
 by_contra hP
 have inj:Ij (fun m:ℕ↦c+(m:K)*Δ):=by
   intro x y h
   exact_mod_cast mQ hΔ (add_left_cancel h)
 have hf:=P.roots.toFinset.finite_toSet
 apply (Set.infinite_range_of_injective inj)
 apply hf.subset
 rintro _ ⟨m,rfl⟩
 simpa [aY hP] using zeros m
end G0
end
section
namespace G0
lemma xgd (L:Pe) (α c z:ℂ) (hz:z∉L.lattice) :
   Ha (fun w↦LSG.W0.zeta L w - α*w+c)
     (-L.weierstrassP z - α) z:=by
 simpa using (((LSG.W0.hasDerivAt_zeta L hz).sub
   ((h5 z).const_mul α)).add_const c)
lemma xhk {K:Type*} [Fe K] (η₁ η₂ ω₁ ω₂ α:K)
   (h:η₁*ω₂ - η₂*ω₁≠0) :
   η₁ - α*ω₁≠0∨η₂ - α*ω₂≠0:=by
 by_contra! hzero
 apply h
 rw [s5.mp hzero.1,s5.mp hzero.2]
 ring
lemma xea {K:Type*} [Fe K] [Ch K]
   (η₁ η₂ ω₁ ω₂ α c:K) (P:Po K)
   (h:η₁*ω₂ - η₂*ω₁≠0)
   (h₁:∀ m:ℕ,P.eval (c+m*(η₁ - α*ω₁))=0)
   (h₂:∀ m:ℕ,P.eval (c+m*(η₂ - α*ω₂))=0):P=0:=by
 rcases xhk η₁ η₂ ω₁ ω₂ α h with h | h
 · exact kh c _ h P h₁
 · exact kh c _ h P h₂
end G0
end
section
open LSG.W0
namespace G0
lemma xeb (L:Pe) :
   eta L L.ω₁*L.ω₂ - eta L L.ω₂*L.ω₁≠0:=by
 rw [xoo]
 split_ifs <;> simp [pG,Iz]
lemma xgc (L:Pe) (α c:ℂ) (Q:ℂ→Po ℂ)
   (period:∀ ω∈L.lattice,∀ z∉L.lattice,Q (z+ω)=Q z)
   (vanish:∀ z∉L.lattice,(Q z).eval (zeta L z - α*z+c)=0)
   (z:ℂ) (hz:z∉L.lattice):Q z=0:=by
 have orbit (ω:ℂ) (hω:ω∈L.lattice) (n:ℕ) :
     (Q z).eval (zeta L z - α*z+c+n*(eta L ω - α*ω))=0:=by
   have hn:(n:ℂ)*ω∈L.lattice:=xla L hω n
   have hη:eta L ((n:ℂ)*ω)=n*eta L ω:=by
     simpa using xlk L hω (n:ℤ)
   have h:=vanish _ (qo L hz hn)
   rw [period _ hn z hz,wv L hn hz,hη] at h
   convert h using 2
   ring
 exact xea _ _ _ _ α _ _ (xeb L)
   (orbit _ L.ω₁_mem_lattice) (orbit _ L.ω₂_mem_lattice)
end G0
end
section
namespace G0
open LSG.W0 Set Filter
open scoped Topology
lemma no_periodic_quotient_primitive (L:Pe) (α:ℂ) (A B:ℂ→ℂ)
   (hA:An ℂ A (L.lattice:Se ℂ)ᶜ)
   (hB:An ℂ B (L.lattice:Se ℂ)ᶜ)
   (pA:∀ ω∈L.lattice,∀ z∉L.lattice,A (z+ω)=A z)
   (pB:∀ ω∈L.lattice,∀ z∉L.lattice,B (z+ω)=B z)
   (z₀:ℂ) (R:ℝ) (pos:0<R)
   (reg:∀ z∈b0 z₀ R,z∉L.lattice∧B z≠0) :
   ¬ ∀ z∈b0 z₀ R,Ha (fun w↦A w/B w) (-L.weierstrassP z - α) z:=by
 intro primitive
 let F:=fun z↦zeta L z - α*z+0
 have leaf (z) (hz:z∉L.lattice):Ha F (-L.weierstrassP z - α) z :=
   xgd L α 0 z hz
 obtain ⟨c,eq⟩:=iO.exists_eq_add_of_deriv_eq
   (𝕜:=ℂ) (convex_ball z₀ R).isPreconnected
   (fun z hz↦(primitive z hz).differentiableAt.differentiableWithinAt)
   (fun z hz↦(leaf z (reg z hz).1).differentiableAt.differentiableWithinAt)
   (fun z hz↦(primitive z hz).deriv.trans (leaf z (reg z hz).1).deriv.symm)
 have hz₀:=reg z₀ (bC pos)
 have diffF:Dn ℂ F (L.lattice:Se ℂ)ᶜ :=
   fun z hz↦(leaf z hz).differentiableAt.differentiableWithinAt
 have analyticF:=diffF.analyticOnNhd (isOpen_compl_coe_lattice L)
 have eqAll:EqOn A (fun z↦(F z+c)*B z) (L.lattice:Se ℂ)ᶜ:=by
   apply hA.eqOn_of_preconnected_of_eventuallyEq ((analyticF.add aO).mul hB)
     (v9 L).isPreconnected hz₀.1
   filter_upwards [Metric.ball_mem_nhds z₀ pos] with z hz
   exact (d3 (reg z hz).2).mp (eq hz)
 let Q:=fun z↦Pl (B z)*Py - Pl (A z)
 have vanish:=xgc L α c Q
   (fun ω hω z hz↦by simp only [Q,pA ω hω z hz,pB ω hω z hz])
   (fun z hz↦by
     simp only [Q,Polynomial.eval_sub,PE,Polynomial.eval_C,Polynomial.eval_X]
     rw [s5,eqAll hz]
     simp [F,mc]) z₀ hz₀.1
 have cf:=cA (fun p:Po ℂ↦p.coeff 1) vanish
 exact hz₀.2 (by simpa [Q] using cf)
end G0
end
lemma primitive_input:∀ (L:Pe) (α:ℂ) (A B:ℂ→ℂ),
   An ℂ A (L.lattice:Se ℂ)ᶜ→ An ℂ B (L.lattice:Se ℂ)ᶜ →
   (∀ ω∈L.lattice,∀ z∉L.lattice,A (z+ω)=A z) →
   (∀ ω∈L.lattice,∀ z∉L.lattice,B (z+ω)=B z) →
   ∀ z₀:ℂ,∀ R:ℝ,0<R →
   (∀ z∈b0 z₀ R,z∉L.lattice∧B z≠0) →
   ¬ ∀ z∈b0 z₀ R,Ha (fun w↦A w/B w) (-L.weierstrassP z - α) z :=
 G0.no_periodic_quotient_primitive
lemma solution:C2.H2:=primitive_input
end
end H2
namespace H3
noncomputable section
section
open Complex Module Real PeriodPair LSG.W0
namespace G0.CM
abbrev varpi:=LSG.L0.varpi
lemma varpi_pos:0<varpi:=LSG.L0.varpi_pos
noncomputable def yo:ℝ:=Ga (1/3)^3/(2*π)
lemma zq:varpi≠0:=varpi_pos.ne'
lemma wz:Ln ℝ ![(varpi:ℂ),I*varpi]:=by
 rw [Li]
 intro s t h
 have hre:=cA r2 h
 have him:=cA i6 h
 simp only [rl,a8,mE,oR,oa,Mu,s4,I0,
       Ml,Im,s8,mB,oe,ze,a2,z0,
       mq] at hre
 simp only [rl,a7,mB,oR,oa,Mu,Ml,
       a2,I0,Im,oe,ze,mE,s8,zi,mq]
       at him
 exact ⟨by simpa [zq] using hre,by simpa [zq] using him⟩
noncomputable def xg:Pe where
 ω₁:=varpi
 ω₂:=I*varpi
 indep:=wz
lemma xa1:0<yo:=by
 unfold yo
 have h1:0<Ga (1/3):=Gp (by norm_num)
 have h2:(0:ℝ)<2^((4:ℝ)/3):=by positivity
 have h3:=ps
 positivity
noncomputable def r3:ℂ:=(s0 3:ℂ)
noncomputable def rho:ℂ:=(-1+I*r3)/2
lemma kq:Ln ℝ ![(yo:ℂ),rho*yo]:=by
 rw [Li]
 intro s t h
 have hO:=xa1
 have h3:0<s0 3:=s3.mpr (by norm_num)
 have him:=cA i6 h
 have hre:=cA r2 h
 have e1:(s • (yo:ℂ)+t • (rho*yo)).im=t*(s0 3/2*yo):=by
   simp [rho,r3]
 have e2:(s • (yo:ℂ)+t • (rho*yo)).re=s*yo - t*(yo/2):=by
   simp [rho,r3]; ring
 rw [e1] at him; rw [e2] at hre
 simp only [zi,z0] at him hre
 have ht:t=0:=by
   rcases mq.mp him with h1 | h1
   · exact h1
   · exfalso; have:0<s0 3/2*yo:=by positivity
     linarith
 subst ht
 refine ⟨?_,rf⟩
 rcases mq.mp (by linarith:s*yo=0) with h1 | h1
 · exact h1
 · linarith
noncomputable def x5:Pe where
 ω₁:=yo
 ω₂:=rho*yo
 indep:=kq
noncomputable def xml:ℂ:=2*p0/(r3*yo)
def xoc:ℂ:=(2*x5.ω₁+x5.ω₂)/3
end G0.CM
end
open scoped Real in
open Complex in
class AD0:Prop where
 elliptic:∀ (b:Bo) (hb:b=Bl) (L:Pe),
     let w:ℝ:=if b then Ga (1/3)^3/(2*π) else Ga (1/4)^2/(2*√(2*π))
     let v:ℂ:=√(3:ℝ)
     L.ω₁=w→ L.ω₂=(if b then (-1+I*v)/2 else I)*w →
     let u:=if b then (2*L.ω₁+L.ω₂)/3 else L.ω₁/2
     let θ:=if b then 2*π/(v*w)/(w:ℂ) else (π:ℂ)/(w:ℂ)^2
     let S:=fun z:ℂ => z*∏' l:L.lattice,
       (1-z/l)*e6 (z/l+(z/l)^2/2)
     let Z:=fun z:ℂ => ∑' l:L.lattice,(1/(z-l)+1/(l:ℂ)+z/(l:ℂ)^2)
     (L.g₂=(if b then 0 else 4)∧L.g₃=(if b then 1 else 0)) ∧
     (L.weierstrassP u=(if b then 0 else 1) ∧
       (if b then L.derivWeierstrassP u=I∨L.derivWeierstrassP u=-I
        else L.derivWeierstrassP u=0)) ∧
     (∀ m n:ℤ,let z:=u+(m*L.ω₁+n*L.ω₂);
                 (Z z-θ*z)/I=-2*(if b then (n:ℂ)+1/3 else n)*((π:ℂ)/w)∧1<‖S z‖) ∧
     ∀ z:ℂ,‖S z‖≤w*ep (π/(2*(if b then √3/2 else 1)*w^2)*‖z‖^2)
 obstacle:∀ (L:Pe) (α:ℂ) (A B:ℂ→ℂ),
     An ℂ A (L.lattice:Se ℂ)ᶜ→ An ℂ B (L.lattice:Se ℂ)ᶜ →
     (∀ ω∈L.lattice,∀ z∉L.lattice,A (z+ω)=A z) →
     (∀ ω∈L.lattice,∀ z∉L.lattice,B (z+ω)=B z) →
     ∀ z₀:ℂ,∀ R:ℝ,0<R →
     (∀ z∈b0 z₀ R,z∉L.lattice∧B z≠0) →
     ¬ ∀ z∈b0 z₀ R,Ha (fun w↦A w/B w) (-L.weierstrassP z - α) z
section
variable [hc7:AD0]
namespace G0
open Complex LSG.W0
lemma no_periodic_quotient_primitive:∀ (L:Pe) (α:ℂ) (A B:ℂ→ℂ),
   An ℂ A (L.lattice:Se ℂ)ᶜ→ An ℂ B (L.lattice:Se ℂ)ᶜ →
   (∀ ω∈L.lattice,∀ z∉L.lattice,A (z+ω)=A z) →
   (∀ ω∈L.lattice,∀ z∉L.lattice,B (z+ω)=B z) →
   ∀ z₀:ℂ,∀ R:ℝ,0<R →
   (∀ z∈b0 z₀ R,z∉L.lattice∧B z≠0) →
   ¬ ∀ z∈b0 z₀ R,Ha (fun w↦A w/B w) (-L.weierstrassP z - α) z:=hc7.obstacle
namespace CM
lemma zb:xg.g₂=4∧xg.g₃=0 :=
 (hc7.elliptic Bl rf xg rf rf).1
lemma z4 :
   xg.weierstrassP (xg.ω₁/2)=1 ∧
   xg.derivWeierstrassP (xg.ω₁/2)=0 :=
 (hc7.elliptic Bl rf xg rf rf).2.1
lemma xaq (m n:ℤ) :
   1<‖x4 xg (xg.ω₁/2+(m*xg.ω₁+n*xg.ω₂))‖ :=
 ((hc7.elliptic Bl rf xg rf rf).2.2.1 m n).2
lemma xbf (m n:ℤ) :
   let L:=xg
   let z:=L.ω₁/2+(m*L.ω₁+n*L.ω₂)
   (zeta L z - (p0:ℂ)/(varpi:ℂ)^2*z)/I =
     -2*(n:ℂ)*((p0:ℂ)/varpi) :=
 ((hc7.elliptic Bl rf xg rf rf).2.2.1 m n).1
end CM
end G0
end
section
namespace G0.Scalar
open Real
structure Value where
 val:ℝ
 lo:ℚ
 hi:ℚ
 ok:Bo
 sound:ok=Bt→(lo:ℝ)≤val∧val≤hi
def rat (q:ℚ):Value:=⟨q,q,q,Bt,fun _ => ⟨lr,lr⟩⟩
def plus (a b:Value):Value :=
 ⟨a.val+b.val,a.lo+b.lo,a.hi+b.hi,a.ok && b.ok,by
   intro h
   obtain ⟨ha,hb⟩:=Ba.mp h
   push_cast
   exact ⟨a1 (a.sound ha).1 (b.sound hb).1,a1 (a.sound ha).2 (b.sound hb).2⟩⟩
def xqg (a b:Value):Value :=
 ⟨a.val-b.val,a.lo-b.hi,a.hi-b.lo,a.ok && b.ok,by
   intro h
   obtain ⟨ha,hb⟩:=Ba.mp h
   push_cast
   exact ⟨sub_le_sub (a.sound ha).1 (b.sound hb).2,sub_le_sub (a.sound ha).2 (b.sound hb).1⟩⟩
def xou (a b:Value):Value :=
 ⟨a.val*b.val,
   Mi (a.lo*b.lo) (a.lo*b.hi)+(a.hi-a.lo)*Mi 0 b.lo,
   Ma (a.lo*b.lo) (a.lo*b.hi)+(a.hi-a.lo)*Ma 0 b.hi,a.ok && b.ok,by
   intro h
   obtain ⟨ha,hb⟩:=Ba.mp h
   obtain ⟨al,au⟩:=a.sound ha
   obtain ⟨bl,bu⟩:=b.sound hb
   push_cast
   have pre:Mi ((a.lo:ℝ)*b.lo) (a.lo*b.hi)≤a.lo*b.val ∧
       (a.lo:ℝ)*b.val≤Ma ((a.lo:ℝ)*b.lo) ((a.lo:ℝ)*b.hi):=by
     by_cases s:0≤(a.lo:ℝ)
     · exact ⟨(mF ..).trans (me bl s),
         (me bu s).trans (lh ..)⟩
     · exact ⟨(mv ..).trans (bW bu (lR s)),
         (bW bl (lR s)).trans (la ..)⟩
   have low:=me ((mv 0 (b.lo:ℝ)).trans bl) (sg.mpr al)
   have high:=me (bu.trans (lh 0 (b.hi:ℝ))) (sg.mpr al)
   constructor
   · nlinarith only [pre.1,low,mul_le_mul_of_nonpos_right (aV au (a.lo:ℝ))
       (mF 0 (b.lo:ℝ))]
   · nlinarith only [pre.2,high,mg (aV au (a.lo:ℝ))
       (la 0 (b.hi:ℝ))]⟩
def inv (a:Value):Value :=
 ⟨a.val⁻¹,a.hi⁻¹,a.lo⁻¹,a.ok && Dc (0<a.lo),by
   intro h
   obtain ⟨ok,pos⟩:=Ba.mp h
   have p:(0:ℝ)<a.lo:=by exact_mod_cast od pos
   have ⟨l,u⟩:=a.sound ok
   push_cast
   exact ⟨iB (p.trans_le l) u,iB p l⟩⟩
def xp5 (a b:Value):=xou a (inv b)
def xn8 (a b:Value):Value :=
 ⟨Ma a.val b.val,Ma a.lo b.lo,Ma a.hi b.hi,a.ok && b.ok,by
   intro h
   obtain ⟨ha,hb⟩:=Ba.mp h
   push_cast
   exact ⟨aI (a.sound ha).1 (b.sound hb).1,aI (a.sound ha).2 (b.sound hb).2⟩⟩
def xqd (a:Value) (lo hi:ℚ):Value :=
 ⟨a.val,lo,hi,a.ok && Dc (lo≤a.lo∧a.hi≤hi),by
   intro h
   obtain ⟨ok,cmp⟩:=Ba.mp h
   have ⟨l,u⟩:=od cmp
   exact ⟨(by exact_mod_cast l:(lo:ℝ)≤a.lo).trans (a.sound ok).1,
     (a.sound ok).2.trans (by exact_mod_cast u)⟩⟩
def xb0:ℕ:=10^12
def xhf (a:Value):Value :=
 xqd a (⌊a.lo*xb0⌋/(xb0:ℚ)) (⌈a.hi*xb0⌉/(xb0:ℚ))
def root (a:Value):Value :=
 let floorRoot (q:ℚ):=(⌊q*xb0^2⌋₊.sqrt:ℚ)/xb0
 let l:=floorRoot a.lo
 let u:=floorRoot a.hi+1/xb0
 ⟨s0 a.val,l,u,a.ok && Dc (0≤l∧0≤u∧l^2≤a.lo∧a.hi≤u^2),by
   intro h
   obtain ⟨ok,cmp⟩:=Ba.mp h
   obtain ⟨_,up,low,high⟩:=od cmp
   have ⟨al,au⟩:=a.sound ok
   have ls:(l:ℝ)^2≤a.lo:=by exact_mod_cast low
   refine ⟨lI (ls.trans al),(sI).2 ⟨by exact_mod_cast up,?_⟩⟩
   exact au.trans (by exact_mod_cast high)⟩
def xqa:Value:=⟨π,3.141592653589793,3.141592653589794,Bt,by
 intro _
 norm_num
 constructor <;> linarith [pi_gt_d20,pi_lt_d20]⟩
def xqh:Value:=⟨l0 2,0.6931471803,0.6931471808,Bt,by
 intro _
 norm_num
 constructor <;> linarith [log_two_gt_d9,lQ]⟩
instance:Add Value:=⟨plus⟩
instance:Sub Value:=⟨xqg⟩
instance:Mul Value:=⟨xou⟩
instance:Div Value:=⟨xp5⟩
instance (n:ℕ):OfNat Value n:=⟨rat n⟩
def powN (a:Value):ℕ→Value
 | 0 => rat 1
 | n+1 => powN a n*a
instance:HPow Value ℕ Value:=⟨powN⟩
@[simp] theorem rat_val (q:ℚ):(rat q).val=q:=rf
@[simp] theorem val_num (n:ℕ):(ofNat(n):Value).val=n:=by
 change ((n:ℚ):ℝ)=n
 norm_cast
@[simp] theorem val_add (a b:Value):(a+b).val=a.val+b.val:=rf
@[simp] theorem val_sub (a b:Value):(a-b).val=a.val-b.val:=rf
@[simp] theorem val_mul (a b:Value):(a*b).val=a.val*b.val:=rf
@[simp] theorem val_div (a b:Value):(a/b).val=a.val/b.val:=by
 change a.val*b.val⁻¹=_
 rw [dq]
@[simp] theorem val_pow (a:Value) (n:ℕ):(a^n).val=a.val^n:=by
 induction n with
 | zero => change ((1:ℚ):ℝ)=_; simp
 | succ n ih => exact (cA (·*a.val) ih).trans (pc _ _).symm
@[simp] theorem val_rounded (a:Value):(xhf a).val=a.val:=rf
def xnp (z:ℚ):=∑ i∈ra 12,z^(2*i+1)/(2*(i:ℚ)+1)
def xoa (y:ℚ):Value :=
 let z:=(y-1)/(y+1)
 let s:=xnp z
 ⟨l0 y,2*s,2*(s+z^25/(1-z^2)),Dc (0≤z∧z<1∧(1+z)/(1-z)=y),by
   intro h
   obtain ⟨p,u,eq⟩:=od h
   have p':(0:ℝ)≤z:=by exact_mod_cast p
   have u':(z:ℝ)<1:=by exact_mod_cast u
   have eq':(1+(z:ℝ))/(1-z)=y:=by exact_mod_cast eq
   have l:=sum_range_le_log_div p' u' 12
   have r:=log_div_le_sum_range_add p' u' 12
   rw [eq'] at l r
   dsimp only [s,xnp]
   push_cast
   norm_num1 at r
   constructor <;> linarith⟩
def xp4 (q:ℚ):Value :=
 let k₀:ℤ:=(q.num.natAbs.log2:ℤ) - q.den.log2
 let k:=if q<(2:ℚ)^k₀ then k₀-1 else k₀
 let y:=q/(2:ℚ)^k
 let v:=plus (xou (rat k) xqh) (xoa y)
 ⟨l0 q,v.lo,v.hi,v.ok && Dc (0<q),by
   intro h
   obtain ⟨ok,pos⟩:=Ba.mp h
   have qp:(0:ℝ)<q:=by exact_mod_cast od pos
   have hval:v.val=l0 q:=by
     change ((k:ℚ):ℝ)*l0 2+l0 (y:ℝ)=_
     dsimp only [y]
     push_cast
     rw [lj qp.ne' (by positivity),Real.log_zpow]
     ring
   exact hval ▸ v.sound ok⟩
def logarithm (a:Value):Value :=
 let l:=xp4 a.lo
 let u:=xp4 a.hi
 xhf ⟨l0 a.val,l.lo,u.hi,(a.ok && l.ok && u.ok) && Dc (0<a.lo),by
   intro h
   simp only [Ba,d6] at h
   obtain ⟨⟨⟨av,lv⟩,uv⟩,p⟩:=h
   have p':(0:ℝ)<a.lo:=by exact_mod_cast p
   have ⟨al,au⟩:=a.sound av
   exact ⟨(l.sound lv).1.trans (l5 p' al),
     (l5 (p'.trans_le al) au).trans (u.sound uv).2⟩⟩
def xoi (x:Value):Value :=
 let p:=x - (x^(3:ℕ))/6
 let m:=Ma |x.lo| |x.hi|
 let e:=m^5/100
 ⟨si x.val,p.lo-e,p.hi+e,(x.ok && p.ok) && Dc (m≤1),by
   intro h
   simp only [Ba,d6] at h
   obtain ⟨⟨hx,hp⟩,hm⟩:=h
   have mm:|x.val|≤(m:ℝ):=by
     dsimp only [m]
     push_cast
     apply a0.mpr
     constructor
     · exact (nx (la ..)).trans ((neg_abs_le _).trans (x.sound hx).1)
     · exact (x.sound hx).2.trans ((lN _).trans (lh ..))
   have ht:=a0.mp (sin_bound (mm.trans (by exact_mod_cast hm)))
   have bd:=po (ag _) mm 5
   have ⟨l,u⟩:=p.sound hp
   simp only [p,val_sub,val_div,val_pow,val_num] at l u
   dsimp only [e]
   push_cast
   constructor <;> linarith⟩
def xkw (a:Value):=xhf (3*a - 4*(a^(3:ℕ)))
def sine (x:Value):Value :=
 let y:=x/243
 let s:=xkw (xkw (xkw (xkw (xkw (xhf (xoi y))))))
 ⟨si x.val,s.lo,s.hi,s.ok,by
   intro ok
   have tri (a:Value):(xkw a).val=3*a.val-4*a.val^3:=by
     norm_num [xkw,val_rounded,val_sub,val_mul,val_num,val_pow]
   have hs:s.val=si x.val:=by
     dsimp only [s]
     repeat rw [tri]
     rw [show (xhf (xoi y)).val=si (x.val/243) by change si (x/243).val=_; simp]
     repeat rw [← sin_three_mul]
     congr 1
     ring
   exact hs ▸ s.sound ok⟩
def xm9 (x:Value) (l u:ℚ):Value :=
 let sl:=sine (rat l)
 let su:=sine (rat u)
 ⟨ah x.val,l,u,(x.ok && sl.ok && su.ok) && Dc
   (0≤l∧l≤3/2∧0≤u∧u≤3/2∧-1≤x.lo∧x.hi≤1 ∧
      sl.hi≤x.lo∧x.hi≤ su.lo),by
   intro h
   simp only [Ba,d6] at h
   obtain ⟨⟨⟨hx,hl⟩,hu⟩,lp,lu,up,uu,xl,xu,slx,xsu⟩:=h
   have ang (q:ℚ) (p:0≤q) (b:q≤3/2) :
       (q:ℝ)∈ic (-(π/2)) (π/2):=by
     have p':(0:ℝ)≤q:=by exact_mod_cast p
     have b':(q:ℝ)≤3/2:=by simpa using (Rat.cast_le (K:=ℝ)).mpr b
     constructor <;> linarith [pg]
   have ⟨lo,hi⟩:=x.sound hx
   have ran:x.val∈ic (-1:ℝ) 1 :=
     ⟨(by exact_mod_cast xl:(-1:ℝ)≤x.lo).trans lo,hi.trans (by exact_mod_cast xu)⟩
   exact ⟨(le_arcsin_iff_sin_le (ang _ lp lu) ran).2
       ((sl.sound hl).2.trans ((by exact_mod_cast slx:(sl.hi:ℝ)≤x.lo).trans lo)),
     (arcsin_le_iff_le_sin ran (ang _ up uu)).2
       (hi.trans ((by exact_mod_cast xsu:(x.hi:ℝ)≤ su.lo).trans (su.sound hu).1))⟩⟩
end G0.Scalar
end
section
namespace G0
open Finset Real Set
open scoped Interval
lemma xd9 :
   (∫ x:ℝ in 0..1,s0 (1-x^2))=π/4:=by
 let f:=fun x:ℝ => s0 (1-x^2)
 have h:Ct f:=by unfold f; fun_prop
 have reflection:(∫ x:ℝ in -1..0,f x)=∫ x:ℝ in 0..1,f x:=by
   have sub:=dV (a:=(-1:ℝ)) (b:=0) f
   simpa [f] using sub
 have sum:=iN
   (h.intervalIntegrable (μ:=MeasureTheory.volume) (-1) 0) (h.intervalIntegrable 0 1)
 rw [reflection] at sum
 change _+_=∫ x:ℝ in -1..1,s0 (1-x^2) at sum
 rw [integral_sqrt_one_sub_sq] at sum
 change (∫ x:ℝ in 0..1,f x)=π/4
 linarith
lemma xji {R v:ℝ} (hr:0<R) (hv:0<v) {n:ℕ} (hn:v*n≤R) :
   ∑ k∈ra n,s0 (R^2-(v*(k+1:ℝ))^2)≤π*R^2/(4*v):=by
 let c:=v/R
 let f:=fun x:ℝ => s0 (1-x^2)
 have hc:0<c:=ds hv hr
 have h:Ct f:=by unfold f; fun_prop
 have hcn:c*n≤1:=by dsimp [c]; rw [dm,d1 hr]; exact hn
 have anti:AntitoneOn (fun x:ℝ => f (c*x)) (ic 0 (0+n)):=by
   intro x hx y _ hxy
   apply sQ
   exact sub_le_sub_left (po (mo hc.le hx.1) (me
       hxy hc.le) 2) 1
 have sum:=anti.sum_le_integral
 simp only [ze,c8,c9] at sum
 have comp:=dT (a:=0) (b:=(n:ℝ)) (f:=f) c
 rw [Mu] at comp
 have mono:(∫ x in (0:ℝ)..c*n,f x)≤∫ x in (0:ℝ)..1,f x:=by
   apply dY lr (by positivity) hcn
   · exact FE (fun _ => s6 _)
   · exact h.intervalIntegrable 0 1
 have expr (q:ℝ):s0 (R^2-(v*q)^2)=R*f (c*q):=by
   rw [show R^2-(v*q)^2=R^2*(1-(c*q)^2) by dsimp [c]; field_simp]
   rw [sO (se R),sJ hr.le]
 simp_rw [expr,← m2]
 have hi:c*(∑ k∈ra n,f (c*((k:ℝ)+1)))≤π/4:=by
   calc _≤c*(∫ x in (0:ℝ)..n,f (c*x)):=me sum hc.le
        _=_:=comp
        _≤_:=mono
        _=_:=xd9
 apply (ld (by positivity:0<4*v)).mpr
 have cv:c*R=v:=d4 _ hr.ne'
 nlinarith only [mg hi (se (2*R)),
   cA (fun x:ℝ => (4*R)*(∑ k∈ra n,f (c*((k:ℝ)+1)))*x) cv]
lemma xj3 (I:Fn ℤ) (x w:ℝ) (hw:0≤w)
   (positions:∀ j∈I,|(j:ℝ) - x|≤w):(I.card:ℝ)≤2*w+1:=by
 by_cases h:I.Nonempty
 · let a:=I.min' h
   let b:=I.max' h
   have sub:I⊆Ic a b:=fun i hi =>
     mI.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
   have ab:a≤b:=le_max' _ _ (min'_mem _ h)
   have count:(I.card:ℤ)≤b+1-a:=by
     rw [← Int.card_Icc_of_le a b (by omega)]
     exact_mod_cast cC sub
   have count':(I.card:ℝ)≤(b:ℝ)+1-a:=by exact_mod_cast count
   have lo:=(a0.mp (positions a (min'_mem _ h))).1
   have hi:=(a0.mp (positions b (max'_mem _ h))).2
   linarith
 · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp; linarith
lemma xin (I:Fn (ℤ × ℤ)) (offset:ℤ→ℝ)
   {R v:ℝ} (hr:0<R) (hv:0<v) (hv':v≤1)
   (inside:∀ i∈I,((i.1:ℝ) - offset i.2)^2+(v*i.2)^2≤R^2) :
   (I.card:ℝ)≤π/v*(R+9/10)^2:=by
 let n:=⌊R/v⌋₊
 have dn:v*n≤R:=by
   have bound:=fl (dg hr.le hv.le)
   exact (by simpa [mc,n] using (ld hv).mp bound)
 let w:=fun j:ℤ => s0 (R^2-(v*j)^2)
 let f:=fun j:ℤ => 2*w j+1
 have symm:f.Even:=by intro j; simp [f,w]
 have Maps:(I:Se (ℤ × ℤ)).MapsTo P7 (Ic (-(n:ℤ)) n):=by
   intro i hi
   have hit:=inside i hi
   have half:v*(i.2.natAbs:ℝ)≤R:=by
     rw [cJ,Int.cast_abs,← ao hv,← a5]
     exact (sH.mp (by nlinarith [se ((i.1:ℝ)-offset i.2)] :
         (v*(i.2:ℝ))^2≤R^2)).trans_eq (ao hr)
   have bound:i.2.natAbs≤n:=Nat.le_floor ((ld hv).mpr (by linarith))
   apply mI.mpr
   omega
 have row (j:ℤ):((I.filter (fun i => i.2=j)).card:ℝ)≤f j:=by
   let S:=I.filter (fun i => i.2=j)
   have inject:I1 P6 (S:Se (ℤ × ℤ)):=by
     intro i hi k hk h
     exact Px h ((mi.mp hi).2.trans (mi.mp hk).2.symm)
   rw [← dC inject]
   apply xj3 _ (offset j) (w j) (s6 _)
   intro k hk
   obtain ⟨i,hi,rfl⟩:=mT.mp hk
   obtain ⟨hit,rfl⟩:=mi.mp hi
   apply Real.abs_le_sqrt
   linarith [inside i hit]
 have all:(I.card:ℝ)≤∑ j∈Ic (-(n:ℤ)) n,f j:=by
   exact (by simpa only [← Nat.cast_sum, ← card_eq_sum_card_fiberwise Maps] using sum_le_sum (fun j (_ : j ∈ Ic (-(n:ℤ)) n) => row j))
 rw [sum_Icc_of_even_eq_range symm,sP] at all
 simp only [c8,c9,cQ,cT,cU,
     sw,← m2,sh,card_range,nq,m5,
     CharP.cast_eq_zero,cW,Mu,ne_eq,Of,
     n8,zw,s4,sJ hr.le,smul_add,cN,f,
     w] at all
 have chords:=xji hr hv dn
 have upper:v*(I.card:ℝ)≤π*R^2+(2*v+2)*R+v:=by
   nlinarith [me all hv.le,(ld (by positivity:0<4*v)).mp chords]
 rw [dm,ld hv]
 have linear:(2*v+2)*R≤((18/10:ℝ)*π)*R:=by
   gcongr; linarith [pg]
 nlinarith [pg]
end G0
end
section
namespace G0.U0
open Real Set
open scoped Interval
def xbb (R y:ℝ):=s0 (R^2 - y^2)
def jq (R y:ℝ):=2*(xbb R y)^3/3+2*y^2*xbb R y
private lemma xmf (g:ℝ→ℝ) (hg:Ct g) (R u:ℝ) :
   (∫ y in -(R*si u)..(R*si u),g y) =
   ∫ a in -u..u,g (R*si a)*(R*cos a):=by
 have changeVar:=eI (a:=-u) (b:=u)
   (fun a _ => (hY a).const_mul R) (by fun_prop) hg
 simpa [cq] using changeVar.symm
private lemma xoq {R u a:ℝ} (r:0≤R) (u0:0≤u) (u1:u≤π/2)
   (ha:a∈uc (-u) u):xbb R (R*si a)=R*cos a:=by
 rw [uI (by linarith)] at ha
 have ca:=Real.cos_nonneg_of_mem_Icc (show a∈ic (-(π/2)) (π/2) from
   ⟨by linarith [ha.1],by linarith [ha.2]⟩)
 have ident:R^2 - (R*si a)^2=(R*cos a)^2:=by
   nlinarith [me (bf a).le (se R),
     me (bf a).ge (se R)]
 rw [xbb,ident,sJ (mo r ca)]
private lemma cos4 (u:ℝ):cos (4*u)=2*(2*(cos u)^2-1)^2-1:=by
 rw [show 4*u=2*(2*u) by ring,cx,cx]
lemma xca {R h:ℝ} (rp:0<R) (hp:0≤h) (cap:h≤R) :
   let u:=ah (h/R)
   (∫ y in -h..h,2*xbb R y)=R^2*(2*u+si (2*u)) ∧
   (∫ y in -h..h,jq R y)=R^4*(u+si (2*u)/3 - si (4*u)/12):=by
 intro u
 have ratio:=dg hp rp.le
 have endpt:R*si u=h:=by
   dsimp [u]
   rw [sin_arcsin (by linarith) ((d1 rp).2 cap)]
   field_simp
 have u0:=Real.arcsin_nonneg.mpr ratio
 have u1:=b9 (h/R)
 have two (z:ℝ):=(hY (2*z)).comp z ((h5 z).const_mul 2)
 have four (z:ℝ):=(hY (4*z)).comp z ((h5 z).const_mul 4)
 constructor
 · rw [← endpt,xmf (fun y => 2*xbb R y) (by unfold xbb; fun_prop)]
   have der (a:ℝ) (ha:a∈uc (-u) u):Ha
       (fun z => R^2*(z+si (2*z)/2)) (2*xbb R (R*si a)*(R*cos a)) a:=by
     rw [xoq rp.le u0 u1 ha]
     convert! (((h5 a).add ((two a).div_const 2)).const_mul (R^2)) using 1
     rw [cx]
     ring
   rw [iq der (by
     apply iL; unfold xbb; fun_prop)]
   simp only [aE,sin_neg]; ring
 · rw [← endpt,xmf (jq R) (by unfold jq xbb; fun_prop)]
   have der (a:ℝ) (ha:a∈uc (-u) u):Ha
       (fun z => R^4*(z/2+si (2*z)/6 - si (4*z)/24))
       (jq R (R*si a)*(R*cos a)) a:=by
     rw [jq,xoq rp.le u0 u1 ha]
     convert! (((((h5 a).div_const 2).add ((two a).div_const 6)).sub
       ((four a).div_const 24)).const_mul (R^4)) using 1
     rw [cos4,cx]
     have eqn:si a^2=1-cos a^2:=by linarith [bf a]
     ring_nf
     rw [eqn]
     ring
   rw [iq der (by
     apply iL; unfold jq xbb; fun_prop)]
   simp only [aE,sin_neg]; ring
end G0.U0
end
section
open Filter Complex PeriodPair LSG.W0
open scoped Topology
namespace G0
lemma xly (L:Pe) {z:ℂ} (hz:z∉L.lattice) :
   x4 L z^2*℘[L] z =
     di (x4 L) z^2 - x4 L z*di (di (x4 L)) z:=by
 have hs:=zf L hz
 have h0:=(yg L z).hasDerivAt
 have h1:=((yg L).deriv z).hasDerivAt
 have heq:zeta L =ᶠ[𝓝 z] fun w => di (x4 L) w/x4 L w:=by
   filter_upwards [(x3 L).mem_nhds hz] with w hw
   rw [xen L hw,bP _ (zf L hw)]
 have h:=(hasDerivAt_zeta L hz).unique ((h1.div h0 hs).congr_of_eventuallyEq heq)
 field_simp at h
 linear_combination -h
def zp (L:Pe) (θ:ℂ) (a b i j:ℕ) (z:ℂ):ℂ :=
 x4 L z^(2*a+b-2*i-j)*(di (x4 L) z^2 - x4 L z*di (di (x4 L)) z)^i *
   ((di (x4 L) z-θ*z*x4 L z)/I)^j
lemma xbj (L:Pe) (θ:ℂ) (a b i j:ℕ) :
   Di ℂ (zp L θ a b i j):=by
 unfold zp
 have h:=yg L
 have h':=h.deriv
 have h'':=h'.deriv
 fun_prop
lemma xjl (L:Pe) (θ:ℂ) {a b i j:ℕ} (hi:i≤a)
   (hj:j≤b) {z:ℂ} (hz:z∉L.lattice) :
   zp L θ a b i j z =
   x4 L z^(2*a+b)*(℘[L] z)^i*((zeta L z-θ*z)/I)^j:=by
 unfold zp
 rw [← xly L hz,xen L hz,← sX,
   show (zeta L z - θ*z)*x4 L z/I=x4 L z*((zeta L z-θ*z)/I) by ring]
 rw [mw,mw,← p9]
 have hn:2*a+b=(2*a+b-2*i-j)+2*i+j:=by omega
 conv_rhs => rw [hn,pa,pa]
 ring
end G0
end
section
namespace G0
open Finset
lemma xee {b t:ℕ} (n:Fi b→ℕ) (h:∑ i,n i≤t) :
   (∏ i,Ma 1 (n i))∣∏ j:Fi b,(Ic 1 (t/(j.val+1))).lcm id:=by
 let σ:=Tp (fun j => Od (n j))
 have hs:∑ i,n (σ i)≤t:=by rwa [Equiv.sum_comp σ n]
 rw [← Equiv.prod_comp σ (fun i↦Ma 1 (n i))]
 apply pJ
 intro i _
 have hsum:(i.val+1)*n (σ i)≤t:=calc
   _=∑ _j∈Iic i,n (σ i):=by simp [Fin.card_Iic]
   _≤∑ j∈Iic i,n (σ j) :=
     sm (fun j hj↦Tu (fun j => Od (n j)) (mem_Iic.mp hj))
   _≤∑ j,n (σ j):=sum_le_univ_sum_of_nonneg (fun _↦z3 _)
   _≤t:=hs
 by_cases hn:n (σ i)=0
 · simp [hn]
 have hpos:1≤n (σ i):=pz hn
 rw [mH hpos]
 apply dvd_lcm (f:=id) (b:=n (σ i))
 exact mI.mpr ⟨hpos,(Nat.le_div_iff_mul_le (by omega)).mpr
   (by rwa [aM])⟩
lemma xct (w:ℂ) (hw:‖w‖<1) :
   -w.re - ‖w‖^2/(2*(1-‖w‖))≤l0 ‖1-w‖:=by
 have h:=Complex.norm_log_one_add_sub_self_le (z:=-w) (by simpa)
 let z:=l3 (1+-w) - -w
 have hr:=(ny z.re).trans (bc z)
 dsimp [z] at hr
 simp only [Complex.log_re,← sE] at hr
 rw [ng,← sE] at h
 have he:‖w‖^2*(1-‖w‖)⁻¹/2=‖w‖^2/(2*(1-‖w‖)):=by
   simp [dq,mc,m1]
 rw [he] at h
 linarith
lemma xjz {ι:Type*} (I:Fn ι) (hI:I.Nonempty) (z:ℂ)
   (nodes:ι→ℂ) (V:ℝ)
   (h:∑ i∈I,‖z - nodes i‖^2≤I.card*V) :
   ∏ i∈I,‖z-nodes i‖≤V^((I.card:ℝ)/2):=by
 have hc:(0:ℝ)<I.card:=by exact_mod_cast c5.mpr hI
 have hg:=Real.geom_mean_le_arith_mean I (fun _↦(1:ℝ))
   (fun i↦‖z-nodes i‖^2) (by simp) (by simpa) (fun _ _↦se _)
 simp only [r8,sh,nq,m5,oe] at hg
 have hg':=hg.trans ((df hc).mpr (show ∑ i∈I,‖z - nodes i‖^2≤V*I.card by
   linarith))
 rw [p8] at hg'
 have hp:0≤∏ i∈I,‖z-nodes i‖:=p4 (fun _ _↦nm _)
 have hh:=Real.rpow_le_rpow (Real.rpow_nonneg (se _) _) hg' (by positivity:0 ≤
     (I.card:ℝ)/2)
 rwa [← rC,← rm hp,← rm hp,
   show (↑(2:ℕ):ℝ)*(I.card:ℝ)⁻¹*((I.card:ℝ)/2)=1 by push_cast; field_simp,
   r8] at hh
lemma xfd (L r d Φ₀ Φ ρ C Δ B q:ℝ)
   (hL:r<L) (hd:0≤d) (hΦ₀:0≤Φ₀)
   (hρ:0≤ρ) (hC:0≤C) (hB:0<B) (hq:r≤q*(L - r))
   (lower:-d*(r*Φ₀+(L - r)*Φ) - d/2*L*C≤Δ)
   (upper:Δ≤L/2*C+r*ρ+(L - r)*l0 B) :
   ep (-(d*(Φ+q*Φ₀)+q*ρ+(1+q)*(d+1)/2*C))≤B:=by
 rw [← eg hB]
 apply el.mpr
 apply lP ?_ (sG.mpr hL)
 nlinarith [lower.trans upper,mo (sg.mpr hq)
   (show 0≤d*Φ₀+ρ+(d+1)/2*C by positivity)]
open scoped ComplexConjugate in
lemma xiv {ι:Type*} (I:Fn ι) (nodes:ι→ℂ) (z:ℂ) :
   ∑ i∈I,‖z-nodes i‖^2≤I.card*‖z‖^2+(∑ i∈I,‖nodes i‖^2) +
     2*‖z‖*‖∑ i∈I,nodes i‖:=by
 simp_rw [← nG,Complex.normSq_sub,sM,
   sw,sh,nq,← m2,← r7,
   ← m2,← mM]
 have h:=(ny (z*conj (∑ i∈I,nodes i)).re).trans
   (bc _)
 rw [n0,nj] at h
 linarith
open PowerSeries in
lemma xiq {K:Type*} [Fe K] (x:K⟦X⟧) (u:K) (ν:ℕ)
   (hx:Ps x=u) (hν:(x - Pw u).order=ν)
   (p:Po K) (hp:p≠0) :
   (p.eval₂ Pw x).order=(p.rootMultiplicity u*ν:ℕ):=by
 obtain ⟨q,he,hq⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp u
 have hq':q.eval u≠0:=fun h↦hq (Polynomial.dvd_iff_isRoot.mpr h)
 have hconst:Ps (q.eval₂ Pw x)=q.eval u:=by
   clear he hq hq'
   induction q using PM with
   | add a b ha hb => simp [ha,hb]
   | monomial n a => simp [PG,hx]
 have hu:IsUnit (q.eval₂ Pw x):=pU.mpr (hconst ▸
     iz.mpr hq')
 conv_lhs => rw [he]
 simp [PW,PY,Polynomial.eval₂_sub,
   P5,order_pow,bB hu,hν,nq]
lemma xiy {b t:ℕ} (n d:Fi b→ℕ) (hn:∑ i,n i≤t)
   (hd:∀ i,d i∣3*Ma 1 (n i)) :
   (∏ i,d i)∣3^b*∏ j:Fi b,(Ic 1 (t/(j.val+1))).lcm id:=by
 apply (pJ d (fun i↦3*Ma 1 (n i)) (fun i _↦hd i)).trans
 simp only [pd,p7,c4,Fp]
 exact Nat.mul_dvd_mul_left _ (xee n hn)
open InnerProductSpace in
lemma v1 {E:Type*} [Nd E] [IP ℂ E]
   [FD ℂ E] {n:ℕ} (b:Oh (Fi n) ℂ E)
   (f:Fi n→E) (hd:Mo ℂ E=Fy (Fi n))
   (budget:Fi n→ℝ)
   (proj:∀ i,‖Ii ℂ ((Ie hd f) i) (f i)‖≤budget i) :
   ‖b.toBasis.det f‖≤∏ i,budget i:=by
 let g:=Ie hd f
 have changeBasis:b.toBasis.det f=b.toBasis.det g*g.toBasis.det f:=by
   conv_lhs => rw [b.toBasis.det.eq_smul_basis_det g.toBasis]
   rfl
 rw [changeBasis,n0,Oo,oe]
 change ‖(Ie hd f).toBasis.det f‖≤_
 rw [gramSchmidtOrthonormalBasis_det,n2]
 exact p3 (fun _ _↦nm _) (fun i _↦proj i)
open scoped Classical in
open NumberField in
lemma xc6 {K:Type*} [Fe K] [Nb K]
   (w:Nm K) (x:K) (hx:x≠0) (H:ℝ) (hH:0≤H)
   (other:(∏ v∈(ui.erase w),v x^NI v) *
     (∏ᶠ v:Nu K,v x)≤ep H):-H≤l0 (w x):=by
 classical
 have prod:=Np hx
 have hsplit:=pK (ui:Fn (Nm K))
   (fun v↦v x^NI v) (mK w)
 rw [← hsplit] at prod
 have combined:(w x^NI w)*((∏ v∈ui.erase w,v x^NI v)*
     (∏ᶠ v:Nu K,v x))=1:=by convert prod using 1; ring
 have wp:0<w x:=by
   rw [← Nr]; exact nw.mpr ((aT _).mpr hx)
 have hle:=me other (pw wp.le (NI w))
 rw [combined] at hle
 have hlog:=l5 zl hle
 rw [Real.log_one,ll (pe _ wp.ne') (ez _),
   l2,l7] at hlog
 by_cases pos:0≤l0 (w x)
 · linarith
 · have mult:(1:ℝ)≤NI w:=InfinitePlace.one_le_mult
   nlinarith [mul_nonpos_of_nonneg_of_nonpos (sg.mpr mult) (lR pos)]
end G0
end
section
namespace G0
open Finset
open scoped ComplexConjugate Topology
section DiskDefinitions
variable {ι:Type*}
noncomputable def wt (I:Fn ι) (nodes:ι→ℂ):ℝ :=
 ‖∑ s∈I,nodes s‖/(I.card:ℝ)
noncomputable def we (I:Fn ι) (nodes:ι→ℂ):ℝ :=
 (∑ s∈I,‖nodes s‖^2)/(I.card:ℝ)
noncomputable def xem (I:Fn ι) (nodes:ι→ℂ) (R:ℝ):ℝ :=
 R^2+we I nodes+2*R*wt I nodes
noncomputable def y1 (I:Fn ι) (nodes:ι→ℂ) (rstar R₀ R₁:ℝ):ℝ :=
 let vstar:=R₀/R₁^2
 (I.card:ℝ) *
   (l0 (R₁/s0 (xem I nodes R₀)) -
     vstar*wt I nodes -
     vstar^2*we I nodes/(2*(1 - vstar*rstar)))
noncomputable def x7 (I:Fn ι) (nodes:ι→ℂ) (rstar Lstar R:ℝ):ℝ :=
 ((I.card:ℝ) - 1)/2 *
     l0 ((I.card:ℝ)*xem I nodes R/((I.card:ℝ) - 1)) +
   l0 (R+rstar) - Lstar
noncomputable def xa9 (I:Fn ι) (nodes:ι→ℂ)
   (rstar R₀ R₁ Lstar S₁ S₂:ℝ) (t₀:ℕ):ℝ :=
 (2*(I.card:ℝ)*(t₀:ℝ)^2) *
   ep ((t₀:ℝ) *
     (Ma (x7 I nodes rstar Lstar R₀)
         (x7 I nodes rstar Lstar R₁ - y1 I nodes rstar R₀ R₁) +
       S₁/2+S₂/4))
lemma xoy (I:Fn ι) (nodes:ι→ℂ) (rstar R₀ R₁ Lstar S₁ S₂:ℝ) (t₀:ℕ)
   (hI:I.Nonempty) (ht₀:0<t₀) :
   l0 (xa9 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀) =
     (t₀:ℝ) *
       (Ma (x7 I nodes rstar Lstar R₀)
           (x7 I nodes rstar Lstar R₁ - y1 I nodes rstar R₀ R₁) +
         S₁/2+S₂/4) +
     l0 (2*(I.card:ℝ)*(t₀:ℝ)^2):=by
 have hN:(0:ℝ)<I.card:=c3.mpr (c5.mpr hI)
 have ht:(0:ℝ)<t₀:=c3.mpr ht₀
 unfold xa9
 rw [ll (by positivity) (ez _),l7,a9]
lemma xl7 (I:Fn ι) (nodes:ι→ℂ):0≤wt I nodes:=by
 unfold wt; positivity
lemma xl6 (I:Fn ι) (nodes:ι→ℂ):0≤we I nodes:=by
 unfold we
 exact dg (sv fun _ _↦se _) (c0 _)
lemma xny (I:Fn ι) (nodes:ι→ℂ) {R:ℝ} (hR:0<R) :
   0<xem I nodes R:=by
 unfold xem
 have h1:0≤wt I nodes:=xl7 I nodes
 have h2:0≤we I nodes:=xl6 I nodes
 nlinarith [sj hR]
lemma ji (I:Fn ι) (hI:I.Nonempty) (nodes:ι→ℂ)
   {z:ℂ} {R:ℝ} (hz:‖z‖=R) :
   ∑ s∈I,‖z - nodes s‖^2≤(I.card:ℝ)*xem I nodes R:=by
 have hN:(I.card:ℝ)≠0:=cz.mpr (c5.mpr hI).ne'
 have hsm:=xiv I nodes z
 rw [hz] at hsm
 refine hsm.trans_eq ?_
 unfold xem wt we
 field_simp [hN]
end DiskDefinitions
section ElementaryAnalyticBounds
lemma xii {u:ℝ} (hu₀:0≤u) (hu:u≤1/2) :
   -l0 (1 - u)≤u+u^2:=by
 have hbl:=xct (u:ℂ) (by
   rw [na,n1,a4 hu₀]; linarith)
 have hnorm:‖(u:ℂ)‖=u:=by
   rw [na,n1,a4 hu₀]
 have h1u:‖(1:ℂ) - (u:ℂ)‖=1 - u:=by
   rw [← Complex.ofReal_one,← o5,na,
     n1,a4 (by linarith)]
 rw [oR,hnorm,h1u] at hbl
 have hden:(1:ℝ)≤2*(1 - u):=by linarith
 have hquad:u^2/(2*(1 - u))≤u^2 :=
   div_le_self (se u) hden
 linarith
end ElementaryAnalyticBounds
section BlaschkeProduct
variable {ι:Type*}
noncomputable def kb (R₁:ℝ) (a z:ℂ):ℂ :=
 (R₁:ℂ)*(z - a)/((R₁:ℂ)^2 - conj a*z)
noncomputable def ql (I:Fn ι) (nodes:ι→ℂ) (R₁:ℝ) (z:ℂ):ℂ :=
 ∏ s∈I,kb R₁ (nodes s) z
lemma xbc {R₁:ℝ} {a z:ℂ} (hR₁:0<R₁)
   (ha:‖a‖<R₁) (hz:‖z‖≤R₁) :
   (R₁:ℂ)^2 - conj a*z≠0:=by
 intro h
 have heq:(R₁:ℂ)^2=conj a*z:=s5.mp h
 have hn:=cA norm heq
 simp only [np,na,n1,ao hR₁,
   n0,nj] at hn
 have hlt:‖a‖*‖z‖<R₁^2:=by
   nlinarith [nm a,nm z]
 linarith
lemma xcg {R₁:ℝ} {a z:ℂ} (hR₁:0<R₁)
   (ha:‖a‖<R₁) (hz:‖z‖=R₁) :
   ‖kb R₁ a z‖=1:=by
 unfold kb
 have hden_ne:(R₁:ℂ)^2 - conj a*z≠0 :=
   xbc hR₁ ha hz.le
 have hsq:(R₁:ℂ)^2=z*conj z:=by
   rw [Complex.mul_conj,nG,hz]
   push_cast
   rfl
 have hfac:(R₁:ℂ)^2 - conj a*z=z*conj (z - a):=by
   rw [hsq,mb]
   ring
 rw [ni,hfac,n0,n0,nj,
   na,n1,ao hR₁,hz]
 have hpos:R₁*‖z - a‖≠0:=by
   have hza:z - a≠0:=by
     intro h0
     have:z=a:=s5.mp h0
     rw [this] at hz
     linarith
   exact mz hR₁.ne' (norm_ne_zero_iff.mpr hza)
 exact d5 hpos
lemma xdl (I:Fn ι) (nodes:ι→ℂ) {R₁:ℝ} {z:ℂ}
   (hR₁:0<R₁) (hin:∀ s∈I,‖nodes s‖<R₁) (hz:‖z‖=R₁) :
   ‖ql I nodes R₁ z‖=1:=by
 unfold ql
 rw [n2]
 exact prod_eq_one fun s hs↦xcg hR₁ (hin s hs) hz
lemma j5 (I:Fn ι) (nodes:ι→ℂ)
   {rstar R₀ R₁:ℝ} (hI:I.Nonempty) (hr:0≤rstar) (hR₀:rstar<R₀) (hR₁:R₀<R₁)
   (hin:∀ s∈I,‖nodes s‖≤rstar) {z:ℂ} (hz:‖z‖=R₀) :
   ‖ql I nodes R₁ z‖≤ep (-y1 I nodes rstar R₀ R₁):=by
 have hR₀pos:0<R₀:=hr.trans_lt hR₀
 have hR₁pos:0<R₁:=hR₀pos.trans hR₁
 have hNpos:(0:ℝ)<I.card:=c3.mpr (c5.mpr hI)
 have hVpos:0<xem I nodes R₀:=xny I nodes hR₀pos
 let vstar:=R₀/R₁^2
 have hvstar_pos:0<vstar:=by dsimp [vstar]; positivity
 have hvr_lt:vstar*rstar<1:=by
   dsimp [vstar]
   rw [dm,dj (p5 hR₁pos 2)]
   nlinarith
 have h1vr_pos:0<1 - vstar*rstar:=sG.mpr hvr_lt
 let w:ι→ℂ:=fun s↦conj (nodes s)*z/(R₁:ℂ)^2
 have hw_norm (s:ι):‖w s‖=vstar*‖nodes s‖:=by
   dsimp [w,vstar]
   rw [ni,n0,nj,hz,np,
     na,n1,ao hR₁pos]
   ring
 have hw_lt (s:ι) (hs:s∈I):‖w s‖<1:=by
   rw [hw_norm s]
   exact (me (hin s hs) hvstar_pos.le).trans_lt hvr_lt
 have hfactor (s:ι) :
     kb R₁ (nodes s) z=((z - nodes s)/(R₁:ℂ))/(1 - w s):=by
   unfold kb
   dsimp [w]
   have hR₁c:(R₁:ℂ)≠0:=oz.mpr hR₁pos.ne'
   field_simp [hR₁c]
 have hprod_eq :
     ‖ql I nodes R₁ z‖ =
       (∏ s∈I,‖z - nodes s‖)/(R₁^I.card*∏ s∈I,‖1 - w s‖):=by
   unfold ql
   simp_rw [hfactor]
   rw [n2]
   simp_rw [ni,na,n1,ao hR₁pos]
   rw [pE,pE,p7,div_div]
 have hnum_le:∏ s∈I,‖z - nodes s‖≤xem I nodes R₀^((I.card:ℝ)/2) :=
   xjz I hI z nodes (xem I nodes R₀) (ji I hI nodes hz)
 have h1w_pos (s:ι) (hs:s∈I):0<‖1 - w s‖:=by
   have hlt:=hw_lt s hs
   have hne:(1:ℂ) - w s≠0:=by
     intro h0
     have:w s=1:=(s5.mp h0).symm
     rw [this,norm_one] at hlt
     exact lJ 1 hlt
   exact nw.mpr hne
 have hden_pos:0<∏ s∈I,‖1 - w s‖:=pv fun s hs↦h1w_pos s hs
 have hden_log_lower :
     -(I.card:ℝ)*(vstar*wt I nodes +
         vstar^2*we I nodes/(2*(1 - vstar*rstar))) ≤
       l0 (∏ s∈I,‖1 - w s‖):=by
   rw [lC fun s hs↦(h1w_pos s hs).ne']
   have hterm (s:ι) (hs:s∈I) :
       -(w s).re - vstar^2*‖nodes s‖^2/(2*(1 - vstar*rstar)) ≤
         l0 ‖1 - w s‖:=by
     have hbl:=xct (w s) (hw_lt s hs)
     have hsub:1 - vstar*rstar≤1 - ‖w s‖:=by
       rw [hw_norm s]
       nlinarith [hin s hs]
     have hfrac:‖w s‖^2/(2*(1 - ‖w s‖)) ≤
         vstar^2*‖nodes s‖^2/(2*(1 - vstar*rstar)):=by
       rw [hw_norm s] at hsub
       rw [hw_norm s,mw]
       exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
     linarith
   have hsum:=sm hterm
   rw [sM,sC] at hsum
   have hre:∑ s∈I,(w s).re≤(I.card:ℝ)*(vstar*wt I nodes):=by
     have hsum_w:∑ s∈I,w s=conj (∑ s∈I,nodes s)*(z/(R₁:ℂ)^2):=by
       dsimp [w]
       rw [mM,sV]
       refine s9 rf fun s _↦?_
       ring
     rw [← r7,hsum_w]
     calc
       (conj (∑ s∈I,nodes s)*(z/(R₁:ℂ)^2)).re
           ≤ ‖conj (∑ s∈I,nodes s)*(z/(R₁:ℂ)^2)‖:=Complex.re_le_norm _
       _=‖∑ s∈I,nodes s‖*vstar:=by
           rw [n0,nj,ni,hz,np,
             na,n1,ao hR₁pos]
       _=(I.card:ℝ)*(vstar*wt I nodes):=by
           unfold wt
           field_simp [hNpos.ne']
   have hsq_sum :
       ∑ s∈I,vstar^2*‖nodes s‖^2/(2*(1 - vstar*rstar)) =
         (I.card:ℝ)*(vstar^2*we I nodes/(2*(1 - vstar*rstar))):=by
     unfold we
     rw [← sy,← m2]
     field_simp [hNpos.ne']
   linarith
 have hden_exp :
     ep (-(I.card:ℝ)*(vstar*wt I nodes +
         vstar^2*we I nodes/(2*(1 - vstar*rstar)))) ≤
       ∏ s∈I,‖1 - w s‖:=by
   rw [← eg hden_pos]
   exact el.mpr hden_log_lower
 rw [hprod_eq]
 have hstep :
     (∏ s∈I,‖z - nodes s‖)/(R₁^I.card*∏ s∈I,‖1 - w s‖) ≤
       xem I nodes R₀^((I.card:ℝ)/2) /
         (R₁^I.card *
           ep (-(I.card:ℝ)*(vstar*wt I nodes +
             vstar^2*we I nodes/(2*(1 - vstar*rstar))))):=by
   exact div_le_div₀ (by positivity) hnum_le
     (by positivity)
     (me hden_exp (pw hR₁pos.le _))
 refine hstep.trans_eq ?_
 have hrhs_pos:0<xem I nodes R₀^((I.card:ℝ)/2) /
     (R₁^I.card *
       ep (-(I.card:ℝ)*(vstar*wt I nodes +
         vstar^2*we I nodes/(2*(1 - vstar*rstar))))):=by positivity
 rw [← eg hrhs_pos]
 congr 1
 rw [lj (by positivity) (by positivity),b8 hVpos,
   ll (pe _ hR₁pos.ne') (ez _),
   l2,l7]
 unfold y1
 dsimp only [vstar]
 rw [lj hR₁pos.ne' (s3.mpr hVpos).ne',lB hVpos.le]
 ring
end BlaschkeProduct
section CardinalPolynomials
variable {ι:Type*} [Dd ι]
noncomputable def y8 (I:Fn ι) (nodes:ι→ℂ) (w₀:ι) (z:ℂ):ℂ :=
 ∏ s∈I.erase w₀,(z - nodes s)/(nodes w₀ - nodes s)
noncomputable def q6 (I:Fn ι) (nodes:ι→ℂ) (w₀:ι) (t₀:ℕ) (ζ:ℂ):ℂ :=
 (y8 I nodes w₀ (nodes w₀+ζ))⁻¹^t₀
noncomputable def z6 (I:Fn ι) (nodes:ι→ℂ) (w₀:ι) (t₀ l:ℕ):ℂ :=
 ie l (q6 I nodes w₀ t₀) 0/(l.factorial:ℂ)
noncomputable def ym (I:Fn ι) (nodes:ι→ℂ) (w₀:ι) (t₀ t:ℕ)
   (z:ℂ):ℂ :=
 y8 I nodes w₀ z^t₀*(z - nodes w₀)^t *
   ∑ l∈ra (t₀ - t),z6 I nodes w₀ t₀ l*(z - nodes w₀)^l
noncomputable def zh (I:Fn ι) (nodes:ι→ℂ) (t₀:ℕ)
   (G:ℂ→ℂ) (z:ℂ):ℂ :=
 ∑ w₀∈I,∑ t∈ra t₀,
   (ie t G (nodes w₀)/(t.factorial:ℂ)) *
     ym I nodes w₀ t₀ t z
private lemma vx {α:Type*} (s:Fn α)
   (f:α→ℂ→ℂ) (hf:∀ a∈s,Di ℂ (f a)) :
   Di ℂ (fun z↦∏ a∈s,f a z):=by
 classical
 induction s using i7 with
 | empty => simp
 | insert a s ha ih =>
   simp_rw [prod_insert ha]
   exact (hf a (mU a s)).mul
     (ih fun b hb↦hf b (mG hb))
private lemma zc {α:Type*} (s:Fn α)
   (f:α→ℂ→ℂ) (hf:∀ a∈s,Di ℂ (f a)) :
   Di ℂ (fun z↦∑ a∈s,f a z):=by
 classical
 induction s using i7 with
 | empty => simp
 | insert a s ha ih =>
   simp_rw [bG ha]
   exact (hf a (mU a s)).add
     (ih fun b hb↦hf b (mG hb))
lemma vf (I:Fn ι) (nodes:ι→ℂ) (w₀:ι) :
   Di ℂ (y8 I nodes w₀):=by
 unfold y8
 exact vx _ _ fun s _ ↦
   (da.sub (dt _)).div_const _
lemma zx (I:Fn ι) (nodes:ι→ℂ) (w₀:ι) (t₀ t:ℕ) :
   Di ℂ (ym I nodes w₀ t₀ t):=by
 unfold ym
 refine (((vf I nodes w₀).pow t₀).mul
   ((da.sub (dt _)).pow t)).mul ?_
 exact zc _ _ fun l _ ↦
   (dt _).mul ((da.sub (dt _)).pow l)
lemma v4 (I:Fn ι) (nodes:ι→ℂ) (t₀:ℕ) (G:ℂ→ℂ) :
   Di ℂ (zh I nodes t₀ G):=by
 unfold zh
 exact zc _ _ fun w₀ _ ↦
   zc _ _ fun t _ ↦
     (dt _).mul (zx I nodes w₀ t₀ t)
lemma xgm (I:Fn ι) (nodes:ι→ℂ) {w₀:ι}
   {rstar Lstar R:ℝ} (hN:2≤I.card) (hw₀:w₀∈I) (hr:0≤rstar) (hR:0<R)
   (hsep:∀ s∈I.erase w₀,2≤‖nodes w₀ - nodes s‖)
   (hL:Lstar≤∑ s∈I.erase w₀,l0 ‖nodes w₀ - nodes s‖)
   {z:ℂ} (hz:‖z‖=R) :
   ‖y8 I nodes w₀ z‖≤ep (x7 I nodes rstar Lstar R)/(R+rstar):=by
 have hI:I.Nonempty:=⟨w₀,hw₀⟩
 have hcard_erase:(I.erase w₀).card=I.card - 1:=cP hw₀
 have hcard_pos:0<(I.erase w₀).card:=by omega
 have hI':(I.erase w₀).Nonempty:=c5.mp hcard_pos
 have hN1_pos:(0:ℝ)<(I.card:ℝ) - 1:=by
   have:(2:ℝ)≤I.card:=by exact_mod_cast hN
   linarith
 have hcard_cast:((I.erase w₀).card:ℝ)=(I.card:ℝ) - 1:=by
   rw [hcard_erase,cX (by omega:1≤I.card),c9]
 have hVpos:0<xem I nodes R:=xny I nodes hR
 have hNpos:(0:ℝ)<I.card:=by
   have:(2:ℝ)≤I.card:=by exact_mod_cast hN
   linarith
 have hsum_erase :
     ∑ s∈I.erase w₀,‖z - nodes s‖^2 ≤
       ((I.erase w₀).card:ℝ)*((I.card:ℝ)*xem I nodes R/((I.card:ℝ) - 1)):=by
   rw [hcard_cast,mul_div_cancel₀ _ hN1_pos.ne']
   exact (aU (eC w₀ I) fun _ _ _↦se _).trans
     (ji I hI nodes hz)
 have hnum_le :
     ∏ s∈I.erase w₀,‖z - nodes s‖ ≤
       ((I.card:ℝ)*xem I nodes R/((I.card:ℝ) - 1))^(((I.card:ℝ) - 1)/2):=by
   have hdp:=xjz (I.erase w₀) hI' z nodes
     ((I.card:ℝ)*xem I nodes R/((I.card:ℝ) - 1)) hsum_erase
   rwa [hcard_cast] at hdp
 have hdiff_pos (s:ι) (hs:s∈I.erase w₀):0<‖nodes w₀ - nodes s‖ :=
   l6 (by norm_num) (hsep s hs)
 have hden_pos:0<∏ s∈I.erase w₀,‖nodes w₀ - nodes s‖ :=
   pv fun s hs↦hdiff_pos s hs
 have hden_lower:ep Lstar≤∏ s∈I.erase w₀,‖nodes w₀ - nodes s‖:=by
   rw [← eg hden_pos,lC fun s hs↦(hdiff_pos s hs).ne']
   exact el.mpr hL
 unfold y8
 rw [n2]
 simp_rw [ni]
 rw [pE]
 have hquot :
     (∏ s∈I.erase w₀,‖z - nodes s‖)/(∏ s∈I.erase w₀,‖nodes w₀ - nodes s‖) ≤
       ((I.card:ℝ)*xem I nodes R/((I.card:ℝ) - 1))^(((I.card:ℝ) - 1)/2) /
         ep Lstar :=
   div_le_div₀ (by positivity) hnum_le (eo _) hden_lower
 refine hquot.trans_eq ?_
 have hRr_pos:0<R+rstar:=by linarith
 have hbase_pos:0<(I.card:ℝ)*xem I nodes R/((I.card:ℝ) - 1):=by positivity
 unfold x7
 rw [Real.exp_sub,ea,eg hRr_pos,
   r6 hbase_pos,mc (l0 _)]
 field_simp [hRr_pos.ne']
lemma k5 (I:Fn ι) (nodes:ι→ℂ) {w₀:ι}
   (hsep:∀ s∈I.erase w₀,2≤‖nodes w₀ - nodes s‖) {ζ:ℂ} (hζ:‖ζ‖<2) :
   y8 I nodes w₀ (nodes w₀+ζ)≠0:=by
 unfold y8
 rw [pN]
 intro s hs
 have h2:2≤‖nodes w₀ - nodes s‖:=hsep s hs
 have hden:nodes w₀ - nodes s≠0:=by
   intro h0; rw [h0,n7] at h2; linarith
 have hnum:nodes w₀+ζ - nodes s≠0:=by
   intro h0
   have heq:nodes w₀ - nodes s=-ζ:=by
     have:(nodes w₀ - nodes s)+ζ=0:=by
       simpa only [add_sub_right_comm] using h0
     exact ej this
   rw [heq,ng] at h2
   linarith
 exact div_ne_zero hnum hden
lemma wq (I:Fn ι) (nodes:ι→ℂ) (w₀:ι) (t₀:ℕ)
   (hsep:∀ s∈I.erase w₀,2≤‖nodes w₀ - nodes s‖) :
   Dn ℂ (q6 I nodes w₀ t₀) (b0 0 2):=by
 intro ζ hζ
 have hnorm:‖ζ‖<2:=by simpa [aJ,dh] using hζ
 have hne:y8 I nodes w₀ (nodes w₀+ζ)≠0 :=
   k5 I nodes hsep hnorm
 have hd:De ℂ (fun ξ↦y8 I nodes w₀ (nodes w₀+ξ)) ζ :=
   ((vf I nodes w₀).comp
     ((dt _).add da)).differentiableAt
 exact ((hd.inv hne).pow t₀).differentiableWithinAt
lemma xe7 (I:Fn ι) (nodes:ι→ℂ) {w₀:ι}
   {S₁ S₂:ℝ} (t₀:ℕ)
   (hsep:∀ s∈I.erase w₀,2≤‖nodes w₀ - nodes s‖)
   (hS₁:∑ s∈I.erase w₀,‖nodes w₀ - nodes s‖⁻¹≤S₁/2)
   (hS₂:∑ s∈I.erase w₀,(‖nodes w₀ - nodes s‖⁻¹)^2≤S₂/4)
   {ζ:ℂ} (hζ:‖ζ‖≤1) :
   ‖q6 I nodes w₀ t₀ ζ‖≤ep ((t₀:ℝ)*(S₁/2+S₂/4)):=by
 unfold q6 y8
 rw [np,norm_inv,n2]
 have hfactor (s:ι) (hs:s∈I.erase w₀) :
     1 - ‖nodes w₀ - nodes s‖⁻¹≤‖(nodes w₀+ζ - nodes s)/(nodes w₀ - nodes s)‖:=by
   have h2:2≤‖nodes w₀ - nodes s‖:=hsep s hs
   have hne:nodes w₀ - nodes s≠0:=by
     intro h0; rw [h0,n7] at h2; linarith
   have heq:(nodes w₀+ζ - nodes s)/(nodes w₀ - nodes s) =
       1+ζ/(nodes w₀ - nodes s):=by
     field_simp [hne]; ring
   rw [heq]
   have htri:1 - ‖ζ/(nodes w₀ - nodes s)‖≤‖(1:ℂ)+ζ/(nodes w₀ - nodes s)‖:=by
     have h1:=n3 ((1:ℂ)+ζ/(nodes w₀ - nodes s)) (-(ζ/(nodes w₀ - nodes s)))
     rw [bK,norm_one,ng] at h1
     linarith
   have hdiv:‖ζ/(nodes w₀ - nodes s)‖≤‖nodes w₀ - nodes s‖⁻¹:=by
     rw [ni,dq]
     exact mul_le_of_le_one_left (iv.mpr (nm _)) hζ
   linarith
 have hu_pos (s:ι) (hs:s∈I.erase w₀):0<1 - ‖nodes w₀ - nodes s‖⁻¹:=by
   have h2:2≤‖nodes w₀ - nodes s‖:=hsep s hs
   have hhalf:‖nodes w₀ - nodes s‖⁻¹≤1/2 :=
     iQ (by norm_num) (by norm_num; exact h2)
   linarith
 have hprod_ge :
     ∏ s∈I.erase w₀,(1 - ‖nodes w₀ - nodes s‖⁻¹) ≤
       ∏ s∈I.erase w₀,‖(nodes w₀+ζ - nodes s)/(nodes w₀ - nodes s)‖ :=
   p3 (fun s hs↦(hu_pos s hs).le) hfactor
 have hprod_pos:0<∏ s∈I.erase w₀,(1 - ‖nodes w₀ - nodes s‖⁻¹) :=
   pv hu_pos
 have hlog_bound :
     -l0 (∏ s∈I.erase w₀,(1 - ‖nodes w₀ - nodes s‖⁻¹))≤S₁/2+S₂/4:=by
   rw [lC fun s hs↦(hu_pos s hs).ne',← sC]
   have hterm (s:ι) (hs:s∈I.erase w₀) :
       -l0 (1 - ‖nodes w₀ - nodes s‖⁻¹) ≤
         ‖nodes w₀ - nodes s‖⁻¹+(‖nodes w₀ - nodes s‖⁻¹)^2:=by
     have h2:2≤‖nodes w₀ - nodes s‖:=hsep s hs
     have hhalf:‖nodes w₀ - nodes s‖⁻¹≤1/2 :=
       iQ (by norm_num) (by norm_num; exact h2)
     exact xii (iv.mpr (nm _)) hhalf
   calc
     ∑ s∈I.erase w₀,-l0 (1 - ‖nodes w₀ - nodes s‖⁻¹)
         ≤ ∑ s∈I.erase w₀,(‖nodes w₀ - nodes s‖⁻¹+(‖nodes w₀ - nodes s‖⁻¹)^2) :=
           sm hterm
     _=(∑ s∈I.erase w₀,‖nodes w₀ - nodes s‖⁻¹) +
           ∑ s∈I.erase w₀,(‖nodes w₀ - nodes s‖⁻¹)^2:=sw
     _≤S₁/2+S₂/4:=a1 hS₁ hS₂
 have hinv_le :
     (∏ s∈I.erase w₀,‖(nodes w₀+ζ - nodes s)/(nodes w₀ - nodes s)‖)⁻¹ ≤
       ep (S₁/2+S₂/4):=by
   calc
     (∏ s∈I.erase w₀,‖(nodes w₀+ζ - nodes s)/(nodes w₀ - nodes s)‖)⁻¹
         ≤ (∏ s∈I.erase w₀,(1 - ‖nodes w₀ - nodes s‖⁻¹))⁻¹ :=
           iB hprod_pos hprod_ge
     _=ep (-l0 (∏ s∈I.erase w₀,(1 - ‖nodes w₀ - nodes s‖⁻¹))):=by
           rw [eb,eg hprod_pos]
     _≤ep (S₁/2+S₂/4):=el.mpr hlog_bound
 calc
   ((∏ s∈I.erase w₀,‖(nodes w₀+ζ - nodes s)/(nodes w₀ - nodes s)‖)⁻¹)^t₀
       ≤ (ep (S₁/2+S₂/4))^t₀ :=
         po (iv.mpr (p4 fun _ _↦nm _)) hinv_le t₀
   _=ep ((t₀:ℝ)*(S₁/2+S₂/4)):=by rw [← eu]
lemma xfv (I:Fn ι) (nodes:ι→ℂ) {w₀:ι}
   {S₁ S₂:ℝ} (t₀ l:ℕ)
   (hsep:∀ s∈I.erase w₀,2≤‖nodes w₀ - nodes s‖)
   (hS₁:∑ s∈I.erase w₀,‖nodes w₀ - nodes s‖⁻¹≤S₁/2)
   (hS₂:∑ s∈I.erase w₀,(‖nodes w₀ - nodes s‖⁻¹)^2≤S₂/4) :
   ‖z6 I nodes w₀ t₀ l‖≤ep ((t₀:ℝ)*(S₁/2+S₂/4)):=by
 unfold z6
 have hdiff:Df ℂ (q6 I nodes w₀ t₀) (b0 0 1):=by
   have hd2:=wq I nodes w₀ t₀ hsep
   refine ⟨hd2.mono (dN (by norm_num)),?_⟩
   rw [cy (0:ℂ) (by norm_num:(1:ℝ)≠0)]
   exact hd2.continuousOn.mono (dP (by norm_num))
 have hsphere (ζ:ℂ) (hζ:ζ∈dR (0:ℂ) 1) :
     ‖q6 I nodes w₀ t₀ ζ‖≤ep ((t₀:ℝ)*(S₁/2+S₂/4)):=by
   have h1:‖ζ‖=1:=by simpa [bD,dh] using hζ
   exact xe7 I nodes t₀ hsep hS₁ hS₂ h1.le
 have hbound:=nF l
   (by norm_num:(0:ℝ)<1) hdiff hsphere
 rw [ni,nC,df (by positivity)]
 simpa [mc] using hbound
lemma k4 (I:Fn ι) (nodes:ι→ℂ)
   {rstar Lstar S₁ S₂ R J₀:ℝ} {t₀:ℕ}
   (hN:2≤I.card) (hr:0≤rstar) (hR:0<R) (hRr1:1≤R+rstar) (hJ₀:0≤J₀)
   (hin:∀ s∈I,‖nodes s‖≤rstar)
   (hsep:∀ w₀∈I,∀ s∈I.erase w₀,2≤‖nodes w₀ - nodes s‖)
   (hL:∀ w₀∈I,Lstar≤∑ s∈I.erase w₀,l0 ‖nodes w₀ - nodes s‖)
   (hS₁:∀ w₀∈I,∑ s∈I.erase w₀,‖nodes w₀ - nodes s‖⁻¹≤S₁/2)
   (hS₂:∀ w₀∈I,∑ s∈I.erase w₀,(‖nodes w₀ - nodes s‖⁻¹)^2≤S₂/4)
   (G:ℂ→ℂ)
   (hJets:∀ s∈I,∀ l<t₀,‖ie l G (nodes s)/(l.factorial:ℂ)‖≤J₀)
   {z:ℂ} (hz:‖z‖=R) :
   ‖zh I nodes t₀ G z‖ ≤
     (I.card:ℝ)*(t₀:ℝ)^2 *
       ep ((t₀:ℝ)*(x7 I nodes rstar Lstar R+S₁/2+S₂/4))*J₀:=by
 have hRr_pos:0<R+rstar:=by linarith
 have hcard_bound (w₀:ι) (hw₀:w₀∈I) (t:ℕ) (ht:t<t₀) :
     ‖ym I nodes w₀ t₀ t z‖ ≤
       (t₀:ℝ)*ep ((t₀:ℝ)*(x7 I nodes rstar Lstar R+S₁/2+S₂/4)):=by
   unfold ym
   have hA:=xgm I nodes hN hw₀ hr hR (hsep w₀ hw₀) (hL w₀ hw₀) hz
   have hzw:‖z - nodes w₀‖≤R+rstar:=by
     calc
       ‖z - nodes w₀‖≤‖z‖+‖nodes w₀‖:=n4 _ _
       _≤R+rstar:=by rw [hz]; linarith [hin w₀ hw₀]
   have hsum_inner :
       ‖(z - nodes w₀)^t *
           ∑ l∈ra (t₀ - t),z6 I nodes w₀ t₀ l*(z - nodes w₀)^l‖ ≤
         (t₀:ℝ)*((R+rstar)^t₀*ep ((t₀:ℝ)*(S₁/2+S₂/4))):=by
     rw [m2]
     refine (n6 _ _).trans ?_
     have hterm (l:ℕ) (hl:l∈ra (t₀ - t)) :
         ‖(z - nodes w₀)^t*(z6 I nodes w₀ t₀ l*(z - nodes w₀)^l)‖ ≤
           (R+rstar)^t₀*ep ((t₀:ℝ)*(S₁/2+S₂/4)):=by
       have hlt:t+l<t₀:=by
         have:=mr.mp hl
         omega
       rw [show (z - nodes w₀)^t*(z6 I nodes w₀ t₀ l*(z - nodes w₀)^l) =
           (z - nodes w₀)^(t+l)*z6 I nodes w₀ t₀ l by rw [pa]; ring,
         n0,np]
       have hpow:‖z - nodes w₀‖^(t+l)≤(R+rstar)^t₀ :=
         (po (nm _) hzw (t+l)).trans
           (pl hRr1 hlt.le)
       exact m0 hpow
         (xfv I nodes t₀ l (hsep w₀ hw₀) (hS₁ w₀ hw₀) (hS₂ w₀ hw₀))
         (nm _) (pw hRr_pos.le _)
     calc
       ∑ l∈ra (t₀ - t),
           ‖(z - nodes w₀)^t*(z6 I nodes w₀ t₀ l*(z - nodes w₀)^l)‖
           ≤ ∑ _l∈ra (t₀ - t),
               (R+rstar)^t₀*ep ((t₀:ℝ)*(S₁/2+S₂/4)):=sm hterm
       _=((t₀ - t:ℕ):ℝ)*((R+rstar)^t₀*ep ((t₀:ℝ)*(S₁/2+S₂/4))):=by
             simp
       _≤(t₀:ℝ)*((R+rstar)^t₀*ep ((t₀:ℝ)*(S₁/2+S₂/4))):=by
             gcongr
             exact sA t₀ t
   rw [m1,n0,np]
   have hApow:‖y8 I nodes w₀ z‖^t₀ ≤
       ep ((t₀:ℝ)*x7 I nodes rstar Lstar R)/(R+rstar)^t₀:=by
     calc
       ‖y8 I nodes w₀ z‖^t₀
           ≤ (ep (x7 I nodes rstar Lstar R)/(R+rstar))^t₀ :=
             po (nm _) hA t₀
       _=ep ((t₀:ℝ)*x7 I nodes rstar Lstar R)/(R+rstar)^t₀:=by
             rw [dw,← eu]
   calc
     ‖y8 I nodes w₀ z‖^t₀ *
         ‖(z - nodes w₀)^t *
           ∑ l∈ra (t₀ - t),z6 I nodes w₀ t₀ l*(z - nodes w₀)^l‖
         ≤ (ep ((t₀:ℝ)*x7 I nodes rstar Lstar R)/(R+rstar)^t₀) *
             ((t₀:ℝ)*((R+rstar)^t₀*ep ((t₀:ℝ)*(S₁/2+S₂/4)))) :=
           m0 hApow hsum_inner (nm _) (by positivity)
     _=(t₀:ℝ)*ep ((t₀:ℝ)*(x7 I nodes rstar Lstar R+S₁/2+S₂/4)):=by
           have hne:(R+rstar)^t₀≠0:=pe t₀ hRr_pos.ne'
           rw [show (t₀:ℝ)*(x7 I nodes rstar Lstar R+S₁/2+S₂/4) =
               (t₀:ℝ)*x7 I nodes rstar Lstar R+(t₀:ℝ)*(S₁/2+S₂/4) by ring,
             ea]
           field_simp [hne]
 unfold zh
 refine (n6 _ _).trans ?_
 calc
   ∑ w₀∈I,‖∑ t∈ra t₀,
       (ie t G (nodes w₀)/(t.factorial:ℂ))*ym I nodes w₀ t₀ t z‖
       ≤ ∑ w₀∈I,∑ t∈ra t₀,
           J₀*((t₀:ℝ) *
             ep ((t₀:ℝ)*(x7 I nodes rstar Lstar R+S₁/2+S₂/4))):=by
         refine sm fun w₀ hw₀↦(n6 _ _).trans (sm fun t ht↦?_)
         rw [n0]
         exact m0 (hJets w₀ hw₀ t (mr.mp ht))
           (hcard_bound w₀ hw₀ t (mr.mp ht)) (nm _) hJ₀
   _=(I.card:ℝ)*(t₀:ℝ)^2 *
         ep ((t₀:ℝ)*(x7 I nodes rstar Lstar R+S₁/2+S₂/4))*J₀:=by
         simp only [sh,card_range,nq]
         ring
end CardinalPolynomials
section JetMatching
variable {ι:Type*} [Dd ι]
lemma qt (k m:ℕ) (a:ℂ) :
   ie k (fun z:ℂ↦(z - a)^m) a=if k=m then (m.factorial:ℂ) else 0:=by
 have h:=cF (iteratedDeriv_comp_sub_const k (fun z:ℂ↦z^m) a) a
 rw [s8,iw] at h
 rw [h]
 split_ifs <;> simp
lemma j6 {k m:ℕ} {a:ℂ} {q:ℂ→ℂ}
   (hq:Cn ℂ k q a) (hkm:k< m) :
   ie k (fun z:ℂ↦(z - a)^m*q z) a=0:=by
 have hp:Cn ℂ k (fun z:ℂ↦(z - a)^m) a :=
   ((cD.sub cw).pow m).contDiffAt
 rw [i5 hp hq]
 refine sL fun i hi↦?_
 have hik:i≤k:=lG.mp (mr.mp hi)
 have hne:i≠m:=ne_of_lt (hik.trans_lt hkm)
 rw [qt,ig hne,Mu,Ml]
lemma xa5 {n:ℕ} {a:ℂ} {g:ℂ→ℂ}
   (hg:Cn ℂ n g a) :
   ie n (fun z:ℂ↦(z - a)^n*g z) a=(n.factorial:ℂ)*g a:=by
 have hp:Cn ℂ n (fun z:ℂ↦(z - a)^n) a :=
   ((cD.sub cw).pow n).contDiffAt
 rw [i5 hp hg]
 rw [sK n]
 · simp [qt]
 · intro i hi hne
   rw [qt,ig hne,Mu,Ml]
 · intro hn
   exact a3 (mr.mpr (lz n)) hn
lemma xai (I:Fn ι) (nodes:ι→ℂ) {w₀ s:ι}
   {t₀ t k:ℕ} (hs:s∈I) (hne:s≠w₀) (hk:k<t₀) :
   ie k (ym I nodes w₀ t₀ t) (nodes s)=0:=by
 have hsmem:s∈I.erase w₀:=mC.mpr ⟨hne,hs⟩
 let Q:ℂ→ℂ:=fun z ↦
   ((nodes w₀ - nodes s)⁻¹ *
       ∏ u∈(I.erase w₀).erase s,(z - nodes u)/(nodes w₀ - nodes u))^t₀ *
     (z - nodes w₀)^t *
     ∑ l∈ra (t₀ - t),z6 I nodes w₀ t₀ l*(z - nodes w₀)^l
 have hQdiff:Di ℂ Q:=by
   dsimp [Q]
   refine (((((dt _).mul
     (vx _ _ fun u _ ↦
       (da.sub (dt _)).div_const _)).pow t₀).mul
     ((da.sub (dt _)).pow t)).mul
     (zc _ _ fun l _ ↦
       (dt _).mul ((da.sub (dt _)).pow l)))
 have hQcont:Cn ℂ k Q (nodes s) :=
   (hQdiff.differentiableOn.contDiffOn ip).contDiffAt um
 have heq:ym I nodes w₀ t₀ t=fun z↦(z - nodes s)^t₀*Q z:=by
   funext z
   unfold ym y8
   rw [← mul_prod_erase (I.erase w₀) _ hsmem]
   dsimp [Q]
   have hfac :
       ((z - nodes s)/(nodes w₀ - nodes s) *
           ∏ u∈(I.erase w₀).erase s,(z - nodes u)/(nodes w₀ - nodes u))^t₀ =
         (z - nodes s)^t₀ *
           ((nodes w₀ - nodes s)⁻¹ *
             ∏ u∈(I.erase w₀).erase s,(z - nodes u)/(nodes w₀ - nodes u))^t₀:=by
     rw [← mw]
     congr 1
     ring
   rw [hfac]
   ring
 rw [heq]
 exact j6 hQcont hk
lemma vv (I:Fn ι) (nodes:ι→ℂ) {w₀:ι}
   {t₀ t k:ℕ} (ht:t<t₀) (hk:k<t₀)
   (hsep:∀ s∈I.erase w₀,2≤‖nodes w₀ - nodes s‖) :
   ie k (ym I nodes w₀ t₀ t) (nodes w₀) =
     if k=t then (t.factorial:ℂ) else 0:=by
 have hshift:=cF
   (iteratedDeriv_comp_const_add k (ym I nodes w₀ t₀ t) (nodes w₀)) 0
 rw [a2] at hshift
 rw [← hshift]
 let f:ℂ→ℂ:=fun ζ↦y8 I nodes w₀ (nodes w₀+ζ)^t₀
 let ψ:ℂ→ℂ:=q6 I nodes w₀ t₀
 let T:ℂ→ℂ:=fun ζ↦∑ l∈ra (t₀ - t),z6 I nodes w₀ t₀ l*ζ^l
 have hf_diff:Di ℂ f :=
   ((vf I nodes w₀).comp
     ((dt _).add da)).pow t₀
 have hf_cont:Cn ℂ k f 0 :=
   (hf_diff.differentiableOn.contDiffOn ip).contDiffAt um
 have hψ_diffOn:Dn ℂ ψ (b0 0 2) :=
   wq I nodes w₀ t₀ hsep
 have hψ_cont (n:ℕ):Cn ℂ n ψ 0 :=
   (hψ_diffOn.contDiffOn iO).contDiffAt
     (iO.mem_nhds (bC (by norm_num)))
 have hT_diff:Di ℂ T :=
   zc _ _ fun l _↦(dt _).mul (da.pow l)
 have hT_cont (n:ℕ):Cn ℂ n T 0 :=
   (hT_diff.differentiableOn.contDiffOn ip).contDiffAt um
 have hT_deriv (m:ℕ) (hm:m<t₀ - t) :
     ie m (fun ζ↦T ζ - ψ ζ) 0=0:=by
   have hsub:ie m (fun ζ↦T ζ - ψ ζ) 0 =
       ie m T 0 - ie m ψ 0 :=
     iE (hT_cont m) (hψ_cont m)
   rw [hsub]
   have hTm:ie m T 0=ie m ψ 0:=by
     dsimp [T]
     rw [i9 fun l _ ↦
       (cw.mul (cD.pow l)).contDiffAt]
     rw [sK m]
     · rw [iD,iw,i2 rf]
       unfold z6
       have hfac:(m.factorial:ℂ)≠0:=cz.mpr (fa m)
       exact d4 _ hfac
     · intro l _ hne
       rw [iD,iw,ig hne.symm,
         cb,Mu]
     · intro hm'
       exact a3 (mr.mpr hm) hm'
   rw [hTm,s8]
 have hev:(fun ζ↦ym I nodes w₀ t₀ t (nodes w₀+ζ) - ζ^t) =ᶠ[𝓝 (0:ℂ)]
     (fun ζ↦f ζ*(ζ^t*(T ζ - ψ ζ))):=by
   filter_upwards [iO.mem_nhds (bC (by norm_num:(0:ℝ)<2))]
     with ζ hζ
   have hnorm:‖ζ‖<2:=by simpa [aJ,dh] using hζ
   have hne:y8 I nodes w₀ (nodes w₀+ζ)≠0 :=
     k5 I nodes hsep hnorm
   have hfψ:f ζ*ψ ζ=1:=by
     dsimp [f,ψ,q6]
     rw [← mw,aR hne,ow]
   unfold ym
   simp only [add_sub_cancel_left]
   calc
     f ζ*ζ^t*T ζ - ζ^t
         = f ζ*ζ^t*T ζ - (f ζ*ψ ζ)*ζ^t:=by rw [hfψ,oe]
     _=f ζ*(ζ^t*(T ζ - ψ ζ)):=by ring
 have hpow_cont (n:ℕ):Cn ℂ n (fun ζ:ℂ↦ζ^t) 0 :=
   (cD.pow t).contDiffAt
 have hdiff_zero :
     ie k (fun ζ↦ym I nodes w₀ t₀ t (nodes w₀+ζ) - ζ^t) 0=0:=by
   rw [hev.iteratedDeriv_eq k]
   have hprod_cont:Cn ℂ k (fun ζ↦ζ^t*(T ζ - ψ ζ)) 0 :=
     (hpow_cont k).mul ((hT_cont k).sub (hψ_cont k))
   rw [i5 hf_cont hprod_cont]
   refine sL fun i hi↦?_
   have hik:i≤k:=lG.mp (mr.mp hi)
   have hmid:ie (k - i) (fun ζ↦ζ^t*(T ζ - ψ ζ)) 0=0:=by
     rw [i5 (hpow_cont (k - i)) ((hT_cont (k - i)).sub (hψ_cont (k - i)))]
     refine sL fun j hj↦?_
     have hjk:j≤k - i:=lG.mp (mr.mp hj)
     by_cases hjt:j=t
     · subst hjt
       have hm:k - i - j<t₀ - j:=by omega
       rw [hT_deriv (k - i - j) hm,Mu]
     · rw [iw,ig hjt,cb,Mu,Ml]
   rw [hmid,Mu]
 have hH_cont:Cn ℂ k (fun ζ↦ym I nodes w₀ t₀ t (nodes w₀+ζ)) 0 :=
   (((zx I nodes w₀ t₀ t).comp
     ((dt _).add da)).differentiableOn.contDiffOn
     ip).contDiffAt um
 have hsub:=iE hH_cont (hpow_cont k)
 rw [hdiff_zero] at hsub
 have heq:ie k (fun ζ↦ym I nodes w₀ t₀ t (nodes w₀+ζ)) 0 =
     ie k (fun ζ:ℂ↦ζ^t) 0:=s5.mp hsub.symm
 rw [heq,iw]
 split_ifs <;> simp
lemma wu (I:Fn ι) (nodes:ι→ℂ)
   {R₁:ℝ} {t₀:ℕ}
   (hsep:∀ w₀∈I,∀ s∈I.erase w₀,2≤‖nodes w₀ - nodes s‖)
   (G:ℂ→ℂ) (hG:Df ℂ G (b0 0 R₁))
   {s:ι} (hs:s∈I) (hs_in:nodes s∈b0 0 R₁) {k:ℕ} (hk:k<t₀) :
   ie k (fun z↦G z - zh I nodes t₀ G z) (nodes s)=0:=by
 have hG_cont:Cn ℂ k G (nodes s) :=
   (hG.differentiableOn.contDiffOn iO).contDiffAt
     (iO.mem_nhds hs_in)
 have hH_cont:Cn ℂ k (zh I nodes t₀ G) (nodes s) :=
   ((v4 I nodes t₀ G).differentiableOn.contDiffOn
     ip).contDiffAt um
 rw [iE hG_cont hH_cont]
 have hterm_cont (w₀:ι) (t:ℕ) :
     Cn ℂ k
       (fun z↦(ie t G (nodes w₀)/(t.factorial:ℂ)) *
         ym I nodes w₀ t₀ t z) (nodes s) :=
   (((dt _).mul (zx I nodes w₀ t₀
       t)).differentiableOn.contDiffOn
     ip).contDiffAt um
 have hinner_cont (w₀:ι) :
     Cn ℂ k
       (fun z↦∑ t∈ra t₀,
         (ie t G (nodes w₀)/(t.factorial:ℂ)) *
           ym I nodes w₀ t₀ t z) (nodes s) :=
   ((zc (ra t₀) _ fun t _ ↦
     (dt _).mul (zx I nodes w₀ t₀
         t)).differentiableOn.contDiffOn
     ip).contDiffAt um
 have hH_val:ie k (zh I nodes t₀ G) (nodes s) =
     ie k G (nodes s):=by
   unfold zh
   rw [i9 fun w₀ _↦hinner_cont w₀]
   rw [sK s]
   · rw [i9 fun t _↦hterm_cont s t]
     rw [sK k]
     · rw [iD,
         vv I nodes hk hk (hsep s hs),i2 rf]
       have hfac:(k.factorial:ℂ)≠0:=cz.mpr (fa k)
       exact d4 _ hfac
     · intro t ht hne
       simp [iD,
         vv I nodes (mr.mp ht) hk (hsep s hs),
         ig hne.symm]
     · intro hk'
       exact a3 (mr.mpr hk) hk'
   · intro w₀ _ hne
     rw [i9 fun t _↦hterm_cont w₀ t]
     refine sL fun t _↦?_
     rw [iD,
       xai I nodes hs hne.symm hk,Mu]
   · intro hs'
     exact a3 hs hs'
 rw [hH_val,s8]
end JetMatching
section DivisionAndMaxModulus
lemma xdv {f:ℂ→ℂ} {R₁:ℝ} {a:ℂ}
   (hf:Df ℂ f (b0 0 R₁)) (ha:a∈b0 0 R₁) :
   Df ℂ (d2 f a) (b0 0 R₁):=by
 have hnhds:b0 (0:ℂ) R₁∈𝓝 a:=iO.mem_nhds ha
 have hcl_nhds:closure (b0 (0:ℂ) R₁)∈𝓝 a :=
   Filter.mem_of_superset hnhds subset_closure
 refine ⟨(Complex.differentiableOn_dslope hnhds).mpr hf.differentiableOn,?_⟩
 exact (continuousOn_dslope hcl_nhds).mpr
   ⟨hf.continuousOn,hf.differentiableOn.differentiableAt hnhds⟩
lemma xfa {f:ℂ→ℂ} {R₁:ℝ} {a:ℂ} (t₀:ℕ)
   (hf:Df ℂ f (b0 0 R₁)) (ha:a∈b0 0 R₁)
   (hzero:∀ k<t₀,ie k f a=0) :
   ∃ q:ℂ→ℂ,Df ℂ q (b0 0 R₁)∧∀ z,f z=(z - a)^t₀*q z:=by
 induction t₀ with
 | zero =>
   exact ⟨f,hf,fun z↦by simp⟩
 | succ n ih =>
   obtain ⟨q,hq,hfq⟩:=ih (fun k hk↦hzero k (Nat.lt_succ_of_lt hk))
   have hq_cont:Cn ℂ n q a :=
     (hq.differentiableOn.contDiffOn iO).contDiffAt
       (iO.mem_nhds ha)
   have hqa:q a=0:=by
     have hn:ie n f a=0:=hzero n (lz n)
     have heq:f=fun z↦(z - a)^n*q z:=fu hfq
     rw [heq,xa5 hq_cont] at hn
     exact (mq.mp hn).resolve_left (cz.mpr (fa n))
   refine ⟨d2 q a,xdv hq ha,fun z↦?_⟩
   have hd:(z - a)*d2 q a z=q z:=by
     simpa [s7,hqa] using sub_smul_dslope q a z
   rw [hfq z,pc,m1,hd]
lemma jo {m:ℕ} {a b:ℂ} {g:ℂ→ℂ}
   (hne:b≠a) {n:ℕ}
   (hg:∀ k<n,Cn ℂ k g b)
   (hzero:∀ k<n,ie k (fun z:ℂ↦(z - a)^m*g z) b=0) :
   ∀ k<n,ie k g b=0:=by
 intro k
 induction k using dH with
 | h k ih =>
   intro hk
   have hp:Cn ℂ k (fun z:ℂ↦(z - a)^m) b :=
     ((cD.sub cw).pow m).contDiffAt
   have h0:=hzero k hk
   rw [i5 hp (hg k hk)] at h0
   rw [sK 0] at h0
   · simp only [Nat.choose_zero_right,c9,oe,iteratedDeriv_zero,
       Nat.sub_zero] at h0
     exact (mq.mp h0).resolve_left (pe m (sD.mpr hne))
   · intro i hi hi0
     have hik:i≤k:=lG.mp (mr.mp hi)
     have hlt:k - i<k:=Nat.sub_lt_self (pz hi0) hik
     rw [ih (k - i) hlt (hlt.trans hk),Mu]
   · intro h0'
     exact a3 (mr.mpr (sZ k)) h0'
lemma xkl {ι:Type*} (S:Fn ι) (nodes:ι→ℂ)
   {R₁:ℝ} (t₀:ℕ) {f:ℂ→ℂ}
   (hf:Df ℂ f (b0 0 R₁))
   (hin:∀ s∈S,nodes s∈b0 0 R₁)
   (hinj:∀ a∈S,∀ b∈S,nodes a=nodes b→a=b)
   (hzero:∀ s∈S,∀ k<t₀,ie k f (nodes s)=0) :
   ∃ Q:ℂ→ℂ,Df ℂ Q (b0 0 R₁) ∧
     ∀ z,f z=(∏ s∈S,(z - nodes s)^t₀)*Q z:=by
 classical
 induction S using i7 generalizing f with
 | empty =>
   exact ⟨f,hf,fun z↦by simp⟩
 | insert a S ha ih =>
   obtain ⟨q,hq,hfq⟩:=xfa t₀ hf (hin a (mU a S))
     (hzero a (mU a S))
   have hq_zero (s:ι) (hs:s∈S):∀ k<t₀,ie k q (nodes s)=0:=by
     have hne:nodes s≠nodes a:=by
       intro heq
       exact ha (hinj s (mG hs) a (mU a S) heq ▸ hs)
     have hqs_in:nodes s∈b0 0 R₁:=hin s (mG hs)
     refine jo (m:=t₀) hne
       (fun k _↦(hq.differentiableOn.contDiffOn iO).contDiffAt
         (iO.mem_nhds hqs_in))
       (fun k hk↦?_)
     have heq:(fun z↦(z - nodes a)^t₀*q z)=f:=(fu hfq).symm
     rw [heq]
     exact hzero s (mG hs) k hk
   obtain ⟨Q,hQ,hqQ⟩:=ih hq
     (fun s hs↦hin s (mG hs))
     (fun x hx y hy↦hinj x (mG hx) y (mG hy))
     hq_zero
   refine ⟨Q,hQ,fun z↦?_⟩
   rw [prod_insert ha,m1,← hqQ z,hfq z]
lemma xdu {ι:Type*} [Dd ι]
   (I:Fn ι) (nodes:ι→ℂ) (rstar R₀ R₁ Lstar S₁ S₂ M₁ J₀:ℝ) (t₀:ℕ)
   (hN:2≤I.card) (hr:0≤rstar)
   (hR₀:rstar+1≤R₀) (hR₁:R₀<R₁) (hJ₀:0≤J₀)
   (hinDisk:∀ s∈I,‖nodes s‖≤rstar)
   (hsep:∀ w₀∈I,∀ s∈I.erase w₀,2≤‖nodes w₀ - nodes s‖)
   (hL:∀ w₀∈I,Lstar≤∑ s∈I.erase w₀,l0 ‖nodes w₀ - nodes s‖)
   (hS₁:∀ w₀∈I,∑ s∈I.erase w₀,‖nodes w₀ - nodes s‖⁻¹≤S₁/2)
   (hS₂:∀ w₀∈I,∑ s∈I.erase w₀,(‖nodes w₀ - nodes s‖⁻¹)^2≤S₂/4)
   (G:ℂ→ℂ) (hG:Df ℂ G (b0 0 R₁))
   (hOuter:∀ z:ℂ,‖z‖=R₁→‖G z‖≤M₁)
   (hJets:∀ s∈I,∀ l<t₀,‖ie l G (nodes s)/(l.factorial:ℂ)‖≤J₀) :
   ∀ z:ℂ,‖z‖≤R₀ →
     ‖G z‖≤ep (-y1 I nodes rstar R₀ R₁*t₀)*M₁ +
       xa9 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀*J₀:=by
 have hI:I.Nonempty:=c5.mp (by omega)
 have hR₀pos:0<R₀:=by linarith
 have hR₁pos:0<R₁:=hR₀pos.trans hR₁
 have hRr₀:1≤R₀+rstar:=by linarith
 have hRr₁:1≤R₁+rstar:=by linarith
 have hin_ball (s:ι) (hs:s∈I):nodes s∈b0 (0:ℂ) R₁:=by
   rw [aJ,dh]
   linarith [hinDisk s hs]
 have hinj (a:ι) (ha:a∈I) (b:ι) (hb:b∈I) (heq:nodes a=nodes b):a=b:=by
   by_contra hne
   have h2:=hsep a ha b (mC.mpr ⟨Ne.symm hne,hb⟩)
   rw [heq,s8,n7] at h2
   linarith
 let H:ℂ→ℂ:=zh I nodes t₀ G
 have hH_diff:Di ℂ H:=v4 I nodes t₀ G
 have hsub_diff:Df ℂ (fun z↦G z - H z) (b0 0 R₁) :=
   hG.sub hH_diff.diffContOnCl
 have hsub_zero (s:ι) (hs:s∈I) (k:ℕ) (hk:k<t₀) :
     ie k (fun z↦G z - H z) (nodes s)=0 :=
   wu I nodes hsep G hG hs (hin_ball s hs) hk
 obtain ⟨Q,hQ,hGQ⟩:=xkl I nodes t₀ hsub_diff hin_ball hinj hsub_zero
 let D:ℂ→ℂ:=fun z↦∏ s∈I,(((R₁:ℂ)^2 - conj (nodes s)*z)/(R₁:ℂ))^t₀
 have hD_diff:Di ℂ D :=
   vx I _ fun s _ ↦
     (((dt _).sub ((dt _).mul da)).div_const
         _).pow t₀
 let Φ:ℂ→ℂ:=fun z↦Q z*D z
 have hΦ_diff:Df ℂ Φ (b0 0 R₁) :=
   ⟨hQ.differentiableOn.mul hD_diff.differentiableOn,
     hQ.continuousOn.mul hD_diff.continuous.continuousOn⟩
 have hBΦ (z:ℂ) (hz:‖z‖≤R₁) :
     G z - H z=ql I nodes R₁ z^t₀*Φ z:=by
   rw [hGQ z]
   dsimp [Φ,D]
   unfold ql kb
   rw [← p8,mc (Q z),← m1,← pd]
   congr 1
   refine pj rf fun s hs↦?_
   have hden_ne:(R₁:ℂ)^2 - conj (nodes s)*z≠0 :=
     xbc hR₁pos (by linarith [hinDisk s hs]) hz
   have hden_ne':(R₁:ℂ)^2 - z*conj (nodes s)≠0:=by
     simpa only [mc] using hden_ne
   have hR₁c:(R₁:ℂ)≠0:=oz.mpr hR₁pos.ne'
   rw [← mw]
   congr 1
   field_simp [hden_ne,hden_ne',hR₁c]
 let MH0:=(I.card:ℝ)*(t₀:ℝ)^2 *
   ep ((t₀:ℝ)*(x7 I nodes rstar Lstar R₀+S₁/2+S₂/4))*J₀
 let MH1:=(I.card:ℝ)*(t₀:ℝ)^2 *
   ep ((t₀:ℝ)*(x7 I nodes rstar Lstar R₁+S₁/2+S₂/4))*J₀
 have hΦ_frontier (z:ℂ) (hz:z∈frontier (b0 (0:ℂ) R₁)) :
     ‖Φ z‖≤M₁+MH1:=by
   rw [frontier_ball (0:ℂ) hR₁pos.ne',bD,dh] at hz
   have hB1:‖ql I nodes R₁ z‖=1 :=
     xdl I nodes hR₁pos (fun s hs↦by linarith [hinDisk s hs]) hz
   have hEq:=hBΦ z hz.le
   have hnorm:‖G z - H z‖=‖Φ z‖:=by
     rw [hEq,n0,np,hB1,ow,oe]
   rw [← hnorm]
   exact (n4 _ _).trans
     (a1 (hOuter z hz)
       (k4 I nodes hN hr hR₁pos hRr₁ hJ₀ hinDisk hsep hL hS₁ hS₂ G
           hJets hz))
 have hΦ_ball (z:ℂ) (hz:‖z‖≤R₁):‖Φ z‖≤M₁+MH1:=by
   have hcl:z∈closure (b0 (0:ℂ) R₁):=by
     rw [cy (0:ℂ) hR₁pos.ne',aK,dh]
     exact hz
   exact nE iZ hΦ_diff
       hΦ_frontier hcl
 have hG_sphere0 (z:ℂ) (hz:z∈frontier (b0 (0:ℂ) R₀)) :
     ‖G z‖≤ep (-y1 I nodes rstar R₀ R₁*t₀)*M₁ +
       xa9 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀*J₀:=by
   rw [frontier_ball (0:ℂ) hR₀pos.ne',bD,dh] at hz
   have hB0:‖ql I nodes R₁ z‖≤ep (-y1 I nodes rstar R₀ R₁) :=
     j5 I nodes hI hr (by linarith) hR₁ hinDisk hz
   have hB0pow:‖ql I nodes R₁ z‖^t₀ ≤
       ep (-y1 I nodes rstar R₀ R₁*t₀):=by
     calc
       ‖ql I nodes R₁ z‖^t₀
           ≤ ep (-y1 I nodes rstar R₀ R₁)^t₀ :=
             po (nm _) hB0 t₀
       _=ep (-y1 I nodes rstar R₀ R₁*t₀):=by
             rw [← eu,mc]
   have hH0:‖H z‖≤MH0 :=
     k4 I nodes hN hr hR₀pos hRr₀ hJ₀ hinDisk hsep hL hS₁ hS₂ G hJets hz
   have hΦ0:‖Φ z‖≤M₁+MH1:=hΦ_ball z (hz.le.trans hR₁.le)
   have hG_split:‖G z‖≤‖G z - H z‖+‖H z‖:=by
     simpa using n3 (G z - H z) (H z)
   have hdiff_le:‖G z - H z‖≤ep (-y1 I nodes rstar R₀ R₁*t₀)*(M₁+MH1):=by
     rw [hBΦ z (hz.le.trans hR₁.le),n0,np]
     exact m0 hB0pow hΦ0 (nm _) (eo _).le
   have hM0_half :
       MH0≤(xa9 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀/2)*J₀:=by
     dsimp [MH0,xa9]
     have hmax:x7 I nodes rstar Lstar R₀ ≤
         Ma (x7 I nodes rstar Lstar R₀)
           (x7 I nodes rstar Lstar R₁ - y1 I nodes rstar R₀ R₁) :=
       la _ _
     have hexp :
         ep ((t₀:ℝ)*(x7 I nodes rstar Lstar R₀+S₁/2+S₂/4)) ≤
           ep ((t₀:ℝ) *
             (Ma (x7 I nodes rstar Lstar R₀)
                 (x7 I nodes rstar Lstar R₁ - y1 I nodes rstar R₀ R₁) +
               S₁/2+S₂/4)):=by
       apply el.mpr
       gcongr
     calc
       (I.card:ℝ)*(t₀:ℝ)^2 *
           ep ((t₀:ℝ)*(x7 I nodes rstar Lstar R₀+S₁/2+S₂/4))*J₀
           ≤ (I.card:ℝ)*(t₀:ℝ)^2 *
               ep ((t₀:ℝ) *
                 (Ma (x7 I nodes rstar Lstar R₀)
                     (x7 I nodes rstar Lstar R₁ - y1 I nodes rstar R₀ R₁) +
                   S₁/2+S₂/4))*J₀:=by gcongr
       _=(2*(I.card:ℝ)*(t₀:ℝ)^2 *
             ep ((t₀:ℝ) *
               (Ma (x7 I nodes rstar Lstar R₀)
                   (x7 I nodes rstar Lstar R₁ - y1 I nodes rstar R₀ R₁) +
                 S₁/2+S₂/4))/2)*J₀:=by ring
   have hM1_half :
       ep (-y1 I nodes rstar R₀ R₁*t₀)*MH1 ≤
         (xa9 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀/2)*J₀:=by
     dsimp [MH1,xa9]
     have hcombine :
         ep (-y1 I nodes rstar R₀ R₁*t₀) *
             ep ((t₀:ℝ)*(x7 I nodes rstar Lstar R₁+S₁/2+S₂/4)) =
           ep ((t₀:ℝ) *
             ((x7 I nodes rstar Lstar R₁ - y1 I nodes rstar R₀ R₁) +
               S₁/2+S₂/4)):=by
       rw [← ea]
       congr 1
       ring
     have hmax:x7 I nodes rstar Lstar R₁ - y1 I nodes rstar R₀ R₁ ≤
         Ma (x7 I nodes rstar Lstar R₀)
           (x7 I nodes rstar Lstar R₁ - y1 I nodes rstar R₀ R₁) :=
       lh _ _
     have hexp :
         ep ((t₀:ℝ) *
             ((x7 I nodes rstar Lstar R₁ - y1 I nodes rstar R₀ R₁) +
               S₁/2+S₂/4)) ≤
           ep ((t₀:ℝ) *
             (Ma (x7 I nodes rstar Lstar R₀)
                 (x7 I nodes rstar Lstar R₁ - y1 I nodes rstar R₀ R₁) +
               S₁/2+S₂/4)):=by
       apply el.mpr
       gcongr
     calc
       ep (-y1 I nodes rstar R₀ R₁*t₀) *
           ((I.card:ℝ)*(t₀:ℝ)^2 *
             ep ((t₀:ℝ)*(x7 I nodes rstar Lstar R₁+S₁/2+S₂/4))*J₀)
           = (I.card:ℝ)*(t₀:ℝ)^2 *
               (ep (-y1 I nodes rstar R₀ R₁*t₀) *
                 ep ((t₀:ℝ)*(x7 I nodes rstar Lstar R₁+S₁/2+S₂/4))) *
                     J₀:=by
             ring
       _=(I.card:ℝ)*(t₀:ℝ)^2 *
             ep ((t₀:ℝ) *
               ((x7 I nodes rstar Lstar R₁ - y1 I nodes rstar R₀ R₁) +
                 S₁/2+S₂/4))*J₀:=by rw [hcombine]
       _≤(I.card:ℝ)*(t₀:ℝ)^2 *
             ep ((t₀:ℝ) *
               (Ma (x7 I nodes rstar Lstar R₀)
                   (x7 I nodes rstar Lstar R₁ - y1 I nodes rstar R₀ R₁) +
                 S₁/2+S₂/4))*J₀:=by gcongr
       _=(2*(I.card:ℝ)*(t₀:ℝ)^2 *
             ep ((t₀:ℝ) *
               (Ma (x7 I nodes rstar Lstar R₀)
                   (x7 I nodes rstar Lstar R₁ - y1 I nodes rstar R₀ R₁) +
                 S₁/2+S₂/4))/2)*J₀:=by ring
   linarith [mA (ep (-y1 I nodes rstar R₀ R₁*t₀)) M₁ MH1]
 have hG_ball0:Df ℂ G (b0 0 R₀):=by
   refine ⟨hG.differentiableOn.mono (dN hR₁.le),?_⟩
   rw [cy (0:ℂ) hR₀pos.ne']
   exact hG.continuousOn.mono
     ((dP hR₁).trans subset_closure)
 intro z hz
 have hcl:z∈closure (b0 (0:ℂ) R₀):=by
   rw [cy (0:ℂ) hR₀pos.ne',aK,dh]
   exact hz
 exact nE
   iZ hG_ball0 hG_sphere0 hcl
end DivisionAndMaxModulus
end G0
end
section
namespace G0
open Complex Finset
def yp (hex:Bo) (n:ℤ):ℤ:=if hex then 3*n+1 else 6*n
def zt (hex:Bo) (s n:ℤ):ℤ :=
 9*s^2+(if hex then 3 else 1)*yp hex n^2
def jf (hex:Bo):ℝ:=if hex then s0 3 else 1
def xr (hex:Bo) (ω:ℝ) (i:ℤ × ℤ):ℂ :=
 ⟨ω*(3*i.1)/6,ω*(jf hex)*(yp hex i.2)/6⟩
def xq (hex:Bo) (M W:ℕ):Fn (ℤ × ℤ) :=
 ((Ic (-(W:ℤ)) W) ×ˢ (Ic (-(↑(M/2):ℤ)) (M/2:ℕ))).filter
   (fun i => (i.1+(if hex then i.2 else 0)) % 2=1∧zt hex i.1 i.2≤9*(W:ℤ)^2)
lemma jp (hex:Bo) (ω:ℝ) (i:ℤ × ℤ) :
   ‖xr hex ω i‖^2=ω^2*(zt hex i.1 i.2:ℝ)/36:=by
 rw [sx,nS]
 cases hex <;> simp [xr,zt,jf,yp] <;>
   nlinarith only [ss (by norm_num:(0:ℝ)≤3)]
lemma xb9 (hex:Bo) {ω:ℝ} (hω:0≤ω) {i:ℤ × ℤ} {M W:ℕ}
   (hi:i∈xq hex M W):‖xr hex ω i‖≤ω*W/2:=by
 have bound:(zt hex i.1 i.2:ℝ)≤9*(W:ℝ)^2:=by
   exact_mod_cast (mi.mp hi).2.2
 have sq:=jp hex ω i
 nlinarith [me bound (se ω),
   show 0≤ω*(W:ℝ)/2 by positivity]
lemma jw (m n:ℤ) :
   xr Bl CM.varpi (2*m+1,n) =
     CM.xg.ω₁/2+(m*CM.xg.ω₁+n*CM.xg.ω₂):=by
 apply et <;>
   simp [xr,yp,jf,CM.xg,a8,a7,
     mE,mB] <;> ring
lemma qd (hex:Bo) {M W:ℕ} {i:ℤ × ℤ}
   (hi:i∈xq hex M W) :
   ∃ m:ℤ,i.1=2*m-(if hex then i.2 else 0)+1:=by
 have parity:=(mi.mp hi).2.1
 refine ⟨(i.1+(if hex then i.2 else 0))/2,?_⟩
 omega
lemma xcr (hex:Bo) (j n:ℤ) (hne:j≠0∨n≠0) :
   1≤j^2+n^2 - (if hex then j*n else 0):=by
 have pos:0<j^2+n^2:=by
   rcases hne with hj|hn
   · nlinarith [bV hj,se n]
   · nlinarith [bV hn,se j]
 cases hex
 · simp only [Bf,ia,s4]; omega
 · change 0<j^2+n^2-j*n
   nlinarith [se (j-n)]
lemma xdz (hex:Bo) {M W:ℕ} {i j:ℤ × ℤ} {ω:ℝ}
   (hi:i∈xq hex M W) (hj:j∈xq hex M W) (hne:i≠j) :
   ω≤‖xr hex ω i-xr hex ω j‖:=by
 obtain ⟨m,hm⟩:=qd hex hi
 obtain ⟨n,hn⟩:=qd hex hj
 have different:m-n≠0∨i.2-j.2≠0:=by
   by_contra! eqn
   apply hne
   apply Px
   · rw [hm,hn,s5.mp eqn.1,s5.mp eqn.2]
   · exact s5.mp eqn.2
 have bound:=xcr hex (m-n) (i.2-j.2) different
 let normForm:=(m-n)^2+(i.2-j.2)^2-(if hex then (m-n)*(i.2-j.2) else 0)
 have eqsq:‖xr hex ω i-xr hex ω j‖^2=ω^2*(normForm:ℝ):=by
   rw [sx,nS,sT,sS]
   cases hex <;> simp_all only [Bf,ia,i1,normForm,xr,
     yp,jf,cQ,cV,cK,b4,cU,
     cW,dF]
   · ring
   · ring_nf
     rw [ss (by norm_num:(0:ℝ)≤3)]
     ring
 have h:(1:ℝ)≤normForm:=by exact_mod_cast bound
 nlinarith [me h (se ω),nm (xr hex ω
     i-xr hex ω j)]
lemma xnx (hex:Bo) {M W:ℕ} (odd:M % 2=1) (size:3≤M)
   (width:M≤W) (n:ℤ) (lo:-(↑(M/2):ℤ)≤n) (hi:n≤(M/2:ℕ)) :
   ∃ s:ℤ,(s,n)∈xq hex M W:=by
 let k:ℤ:=(M/2:ℕ)
 have splitM:(M:ℤ)=2*k+1:=by unfold k; omega
 have wk:2*k+1≤(W:ℤ):=by omega
 have wk2:(2*k+1)^2≤(W:ℤ)^2:=by
   apply (sq_le_sq₀ (by omega) (by omega)).mpr wk
 have bounds:-k≤n∧n≤k:=⟨lo,hi⟩
 have s:n^2≤k^2:=by
   nlinarith [mo (by omega:0≤k-n) (by omega:0≤k+n)]
 cases hex
 · refine ⟨1,?_⟩
   simp only [xq,mi,m9,mI,zt,yp,ia,
     Bf]
   refine ⟨⟨⟨by omega,by omega⟩,lo,hi⟩,by norm_num,?_⟩
   nlinarith
 · let u:ℤ:=(1-n)%2
   have hu:u=0∨u=1:=by dsimp [u]; omega
   refine ⟨u,?_⟩
   simp only [xq,mi,m9,mI,zt,yp,i1]
   refine ⟨⟨⟨by omega,by omega⟩,lo,hi⟩,by dsimp [u]; omega,?_⟩
   rcases hu with h|h <;> rw [h] <;> nlinarith
lemma xn9 (M:ℕ):Ij (fun r:Fi M => (r.val:ℤ)-(M/2:ℕ)):=by
 intro r s h
 apply Fx
 change (r.val:ℤ) - (M/2:ℕ)=(s.val:ℤ) - (M/2:ℕ) at h
 omega
private lemma xd0 (hex:Bo) {i:ℤ × ℤ} {M W:ℕ}
   (hi:i∈xq hex M W):(-i.1,i.2)∈xq hex M W:=by
 simp only [xq,mi,m9,mI] at hi ⊢
 obtain ⟨⟨⟨lo,up⟩,rows⟩,par,energy⟩:=hi
 refine ⟨⟨⟨by omega,by omega⟩,rows⟩,by omega,?_⟩
 simpa only [zt,neg_sq] using energy
lemma xf4 (hex:Bo) (M W:ℕ) :
   ∑ i∈xq hex M W,i.1=0:=by
 let I:=xq hex M W
 let f (i:ℤ × ℤ):ℤ × ℤ:=(-i.1,i.2)
 have refl (i:ℤ × ℤ):f (f i)=i:=by simp [f]
 have eqn:∑ i∈I,i.1=∑ i∈I,-i.1:=by
   apply Finset.sum_nbij' f f
   · exact fun _ => xd0 hex
   · exact fun _ => xd0 hex
   · exact fun i _ => refl i
   · exact fun i _ => refl i
   · intro i _; simp [f]
 rw [sC] at eqn
 change ∑ i∈I,i.1=0
 omega
lemma xhv (hex:Bo) {ω:ℝ} (hω:0≤ω) (M W:ℕ) :
   let I:=xq hex M W
   wt I (xr hex ω)=ω*jf hex*
     |((∑ i∈I,yp hex i.2:ℤ):ℝ)|/(6*I.card):=by
 intro I
 have horiz:∑ i∈I,(i.1:ℝ)=0:=by exact_mod_cast xf4 hex M W
 let v:=∑ i∈I,yp hex i.2
 have z:∑ i∈I,xr hex ω i=(ω*jf hex*v/6:ℝ)*Complex.I:=by
   apply et
   · rw [r7]
     simp only [xr,mE,oR,I0,
       oa,Im,Mu,Ml,s4]
     rw [← sy,← m2,← m2,horiz]
     ring
   · rw [Complex.im_sum]
     simp only [xr,mB,oR,Im,
       oa,I0,m5,Mu,a2]
     simp [v,sy,m2]
 have hscale:0≤jf hex:=by cases hex <;> simp [jf]
 unfold wt
 rw [z,n0,norm_I,m5,na,n1,abs_div,a5,
   a4 (mo hω hscale),a4 (by norm_num:(0:ℝ)≤6)]
 ring
lemma xgt (hex:Bo) (ω:ℝ) (I:Fn (ℤ × ℤ)) :
   we I (xr hex ω) =
     ω^2*((∑ i∈I,zt hex i.1 i.2:ℤ):ℝ)/(36*I.card):=by
 unfold we
 simp_rw [jp]
 push_cast
 rw [← sy,← m2]
 ring
end G0
end
section
namespace G0
open Finset Real
private lemma xnk (k:ℕ) :
   (Ic (-(k:ℤ)) k).card=2*k+1:=by rw [Int.card_Icc]; omega
lemma xew (hex:Bo) (k j W:ℕ)
   (fits:(2*j+1)^2+(2*k+1)^2≤W^2) :
   (2*k+1)*(2*j+1)≤(xq hex (2*k+1) W).card:=by
 let J:=(Ic (-(j:ℤ)) j) ×ˢ (Ic (-(k:ℤ)) k)
 let shift (n:ℤ):=(1 - (if hex then n else 0)) % 2
 let f (i:ℤ × ℤ):=(2*i.1+shift i.2,i.2)
 have fits':(2*(j:ℤ)+1)^2+(2*(k:ℤ)+1)^2≤(W:ℤ)^2:=by exact_mod_cast fits
 have maps:Set.MapsTo f J (xq hex (2*k+1) W):=by
   rintro ⟨s,n⟩ hi
   obtain ⟨hs,hn⟩:=m9.mp hi
   rw [mI] at hs hn
   have y9:|2*s+shift n|≤2*(j:ℤ)+1:=by
     rw [a0]; dsimp [shift]; omega
   have hw:2*(j:ℤ)+1≤W:=by nlinarith [se (2*(k:ℤ)+1)]
   have hsq:=sH.mpr (y9.trans_eq (a4 (by positivity)).symm)
   apply mi.mpr
   constructor
   · apply m9.mpr
     exact ⟨mI.mpr (a0.mp (y9.trans hw)),
       by simpa [show (2*k+1)/2=k by omega] using mI.mpr hn⟩
   · constructor
     · dsimp [f,shift]; omega
     · have hrow:|n|≤k:=a0.mpr hn
       have hsquare:n^2≤(k:ℤ)^2:=sH.mpr (by simpa using hrow)
       rcases hex with _ | _
       · change 9*(2*s+shift n)^2+1*(6*n)^2≤9*(W:ℤ)^2
         nlinarith
       · change 9*(2*s+shift n)^2+3*(3*n+1)^2≤9*(W:ℤ)^2
         nlinarith [hn.2]
 have inj:I1 f J:=by
   rintro ⟨s,n⟩ _ ⟨s',n'⟩ _ h
   obtain rfl:n=n':=cA P7 h
   have a:2*s+shift n=2*s'+shift n:=cA P6 h
   congr 1; omega
 have count:=Finset.card_le_card_of_injOn f maps inj
 simpa only [J,card_product,xnk,aM (2*j+1)] using count
private lemma k7 {α:Type*} (I:Fn α)
   (f:α→ℤ) (r:α→α) (inj:Ij r)
   (flip:∀ a,f (r a)=-f a) (stay:∀ a∈I,0<f a→ r a∈I) :
   ∑ a∈I,f a≤0:=by
 classical
 let P:=I.filter (fun a => 0<f a)
 let N:=I.filter (fun a => ¬ 0<f a)
 have image:P.image r⊆N:=by
   intro a ha
   obtain ⟨b,hb,rfl⟩:=mT.mp ha
   obtain ⟨mem,pos⟩:=mi.mp hb
   exact mi.mpr ⟨stay b mem pos,by rw [flip]; omega⟩
 have cmp:∑ i∈P,f i≤∑ i∈N,-f i:=by
   calc
     _=∑ i∈P.image r,-f i:=by rw [sum_image inj.injOn]; simp [flip]
     _≤_:=aU image (fun a ha _ => by have:=(mi.mp ha).2; omega)
 rw [sC] at cmp
 have split:=I.sum_filter_add_sum_filter_not (fun a => 0<f a) f
 change (∑ a∈P,f a)+(∑ a∈N,f a)=_ at split
 omega
private lemma xd8 (c:ℤ):Ij
   (fun i:ℤ × ℤ => (i.1,c-i.2)):=by
 rintro ⟨x,y⟩ ⟨x',y'⟩ eqn
 have hx:x=x':=cA P6 eqn
 have hy:c-y=c-y':=cA P7 eqn
 exact Px hx (by omega)
lemma xgr (hex:Bo) (M W:ℕ) :
   let I:=xq hex M W
   if hex then -(2*I.card:ℤ)≤∑ i∈I,yp hex i.2 ∧
     ∑ i∈I,yp hex i.2≤(I.card:ℤ)
   else ∑ i∈I,yp hex i.2=0:=by
 let I:=xq hex M W
 have top:(∑ i∈I,i.2)≤0:=by
   apply k7 _ _ _ (xd8 0) (fun _ => by simp)
   intro i hi pos
   obtain ⟨⟨hx,hl,hu⟩,par,en⟩ :
       _∧_∧_:=by simpa only [I,xq,mi,m9,mI] using hi
   simp only [I,xq,mi,m9,mI,zu]
   refine ⟨⟨hx,by omega,by omega⟩,?_,?_⟩
   · cases hex <;> simp_all; omega
   · cases hex <;> simp only [zt,yp,Bf,↓rd] at en ⊢ <;>
       nlinarith
 cases hex
 · change (∑ i∈I,yp Bl i.2)=0
   have bot:(∑ i∈I,-i.2)≤0:=by
     apply k7 _ _ _ (xd8 0) (fun _ => by simp)
     intro i hi _
     simp only [I,xq,mi,m9,mI,zu] at hi ⊢
     obtain ⟨⟨hx,lo,hi⟩,par,en⟩:=hi
     exact ⟨⟨hx,by omega,by omega⟩,par,by simpa [zt,yp] using en⟩
   rw [sC] at bot
   have eqn:(∑ i∈I,i.2)=0:=by omega
   simp [yp,← m2,eqn]
 · change -(2*I.card:ℤ)≤_∧_≤(I.card:ℤ)
   have bot:(∑ i∈I,(-i.2 - 1))≤0:=by
     apply k7 _ _ _ (xd8 (-2)) (fun _ => by dsimp; omega)
     intro i hi pos
     simp only [I,xq,mi,m9,mI] at hi ⊢
     obtain ⟨⟨hx,lo,hi⟩,par,en⟩:=hi
     refine ⟨⟨hx,by omega,by omega⟩,by simp_all; omega,?_⟩
     simp only [zt,yp,↓rd] at en ⊢
     nlinarith
   simp only [sM,sC,sh,nq,m5] at bot
   simp only [yp,↓rd,sw,← m2,sh,nq,m5]
   dsimp only [I] at bot top ⊢
   omega
lemma xf0 (hex:Bo) {ω:ℝ} (hp:0≤ω) (M W:ℕ) :
   wt (xq hex M W) (xr hex ω) ≤
     if hex then ω*s0 3/3 else 0:=by
 rw [xhv hex hp]
 have h:=xgr hex M W
 cases hex
 · simp only [Bf,↓rd] at h ⊢
   simp [h]
 · simp only [↓rd] at h ⊢
   let I:=xq Bt M W
   have ha:|(∑ i∈I,yp Bt i.2:ℤ)|≤2*(I.card:ℤ):=by
     rw [a0]
     exact ⟨h.1,by linarith [h.2]⟩
   have hr:|((∑ i∈I,yp Bt i.2:ℤ):ℝ)|≤2*(I.card:ℝ):=by exact_mod_cast ha
   by_cases empty:I.card=0
   · change _/(6*(I.card:ℝ))≤_
     simp only [empty,cb,Mu,div_zero]
     positivity
   · have:(0:ℝ)<I.card:=c3.mpr (pz empty)
     change ω*s0 3*_/(6*(I.card:ℝ))≤_
     rw [df (by positivity)]
     nlinarith only [me hr (mo hp (s6 3))]
end G0
end
section
namespace G0
open Finset NumberField Height
section A0
def xt {R:Type*} [One R] {α:Type*} (c:α→R):Option α→R :=
 Ot 1 c
lemma xcu {K:Type*} [Fe K] {ι:Type*} (c:ι→K) :
   xt c≠0:=by
 intro h
 have h0:xt c none=0:=cF h none
 simp [xt] at h0
section BasicBounds
variable {K:Type*} [Fe K] {ι:Type*} [Ft ι]
lemma yd (v:As K ℝ) (c:ι→K) :
   1≤⨆ i,v (xt c i):=by
 simpa [xt] using Fl (f:=fun i↦v (xt c i)) none lr
lemma yq (v:As K ℝ) (c:ι→K) (i:ι) :
   v (c i)≤⨆ k,v (xt c k):=by
 simpa [xt] using Fl (f:=fun k↦v (xt c k)) (some i) lr
lemma x8 (v:As K ℝ) (c:ι→K) :
   0≤⨆ i,v (xt c i) :=
 zo.trans (yd v c)
end BasicBounds
variable {K:Type*} [Fe K] [Nb K] {ι:Type*}
noncomputable def zv (c:ι→K):ℝ :=
 Height.mulHeight (xt c)
noncomputable def z5 (c:ι→K):ℝ :=
 He (xt c)
noncomputable def xm (c:ι→K):ℝ :=
 z5 c/(Mo ℚ K:ℝ)
lemma vd (c:ι→K) :
   z5 c=l0 (zv c) :=
 rf
lemma vt (c:ι→K) :
   z5 c=(Mo ℚ K:ℝ)*xm c:=by
 have hd:(Mo ℚ K:ℝ)≠0 :=
   cz.mpr Mf.ne'
 dsimp [xm]
 field_simp [hd]
lemma wn (c:ι→K) :
   zv c =
     (∏ v:Nm K,(⨆ i,v (xt c i))^v.mult) *
       ∏ᶠ v:Nu K,⨆ i,v (xt c i) :=
 NH (xcu c)
lemma xb1 [Ft ι] (c:ι→K):1≤zv c:=by
 rw [wn]
 have hinf:(1:ℝ)≤∏ v:Nm K,(⨆ i,v (xt c i))^v.mult :=
   Finset.prod_induction _ (fun x:ℝ↦(1:ℝ)≤x)
     (fun _ _ ha hb↦om ha hb) lr
     (fun v _↦oo (yd v.val c))
 exact om hinf
   (one_le_finprod fun v↦yd v.val c)
lemma vy [Ft ι] (c:ι→K):0<zv c :=
 zl.trans_le (xb1 c)
lemma jv [Ft ι] (c:ι→K):0≤z5 c :=
 l1 (xb1 c)
lemma xd4 [Ft ι] (c:ι→K):0≤xm c :=
 dg (jv c) (c0 _)
lemma yy [Ft ι] (c:ι→K) :
   Hs (fun v:Nu K↦⨆ i,v (xt c i)):=by
 classical
 have hsub :
     Function.mulSupport (fun v:Nu K↦⨆ i,v (xt c i)) ⊆
       ⋃ i:ι,{v:Nu K | c i≠0∧v (c i)≠1}:=by
   intro v hv
   simp only [bQ] at hv
   have hgt:1<⨆ k,v (xt c k) :=
     lU (yd v.val c) (Ne.symm hv)
   obtain ⟨k,hk⟩:=ec (f:=fun k↦v (xt c k))
   rw [← hk] at hgt
   cases k with
   | none =>
     simp [xt] at hgt
   | some i =>
     simp only [xt,Option.elim'_some] at hgt
     refine aA.mpr ⟨i,?_,ne_of_gt hgt⟩
     intro hci
     rw [hci,m8] at hgt
     linarith
 refine Set.Finite.subset (Set.finite_iUnion fun i↦?_) hsub
 by_cases hci:c i=0
 · simp [hci]
 · refine (Nl hci).subset fun v hv↦?_
   exact hv.2
end A0
section ArchimedeanHadamard
open InnerProductSpace in
lemma k8 {L:ℕ} (M:Mt (Fi L) (Fi L) ℂ) (C:Fi L→ℝ)
   (hC:∀ j,0≤C j) (hM:∀ i j,‖M i j‖≤C j) :
   ‖M.det‖≤(s0 L)^L*∏ j,C j:=by
 let b:=Ec (Fi L) ℂ
 let f:Fi L→Eu ℂ (Fi L):=fun j↦Wi 2 (fun i↦M i j)
 have hmat:b.toBasis.toMatrix f=M:=by
   ext i j
   rw [b.toBasis.toMatrix_apply]
   rfl
 have hdet:b.toBasis.det f=M.det:=by
   rw [b.toBasis.det_apply,hmat]
 have hd:Mo ℂ (Eu ℂ (Fi L))=Fy (Fi L):=by
   simp
 have hproj (j:Fi L) :
     ‖Ii ℂ ((Ie hd f) j) (f j)‖≤ s0 L*C j:=by
   have hcs:=nk (𝕜:=ℂ) ((Ie hd f) j) (f j)
   have hunit:‖(Ie hd f) j‖=1 :=
     (Ie hd f).orthonormal.norm_eq_one j
   rw [hunit,oe] at hcs
   refine hcs.trans ?_
   rw [El]
   have hsq:∑ i:Fi L,‖(f j).ofLp i‖^2≤(L:ℝ)*(C j)^2:=by
     calc
       ∑ i:Fi L,‖(f j).ofLp i‖^2
           ≤ ∑ _i:Fi L,(C j)^2:=by
             refine sm fun i _↦?_
             have hij:‖M i j‖≤C j:=hM i j
             simpa [f] using po (nm _) hij 2
       _=(L:ℝ)*(C j)^2:=by simp
   calc
     s0 (∑ i:Fi L,‖(f j).ofLp i‖^2)
         ≤ s0 ((L:ℝ)*(C j)^2):=sQ hsq
     _=s0 L*s0 ((C j)^2):=sO (c0 L) _
     _=s0 L*C j:=by rw [sJ (hC j)]
 have hpd:=v1 b f hd (fun j↦s0 L*C j) hproj
 rw [hdet,pd,p7,c4,Fp] at hpd
 exact hpd
lemma xgo {K:Type*} [Fe K] [Nb K] {L:ℕ}
   (v:Nm K) (A:Mt (Fi L) (Fi L) K) :
   v A.det≤(s0 L)^L*∏ j,⨆ i,v (xt (fun r↦A r j) i):=by
 rw [← Nr,Rn]
 refine k8 (v.embedding.mapMatrix A)
   (fun j↦⨆ i,v (xt (fun r↦A r j) i))
   (fun j↦x8 v.val _) (fun i j↦?_)
 change ‖v.embedding (A i j)‖≤_
 rw [Nr]
 exact yq v.val (fun r↦A r j) i
end ArchimedeanHadamard
section FinitePlaces
variable {K:Type*} [Fe K] [Nb K]
lemma wb {α:Type*} (v:Nu K) (s:Fn α)
   (g:α→K) (B:ℝ) (hB:0≤B) (hg:∀ a∈s,v (g a)≤B) :
   v (∑ a∈s,g a)≤B:=by
 classical
 induction s using i7 with
 | empty => simpa using hB
 | insert a s ha ih =>
   rw [bG ha]
   exact (Ni v _ _).trans
     (mL (hg a (mU a s))
       (ih fun b hb↦hg b (mG hb)))
lemma xir {L:ℕ} (v:Nu K) (A:Mt (Fi L) (Fi L) K) :
   v A.det≤∏ j,⨆ i,v (xt (fun r↦A r j) i):=by
 rw [My]
 have hprod_nonneg:0≤∏ j:Fi L,⨆ i,v (xt (fun r↦A r j) i) :=
   p4 fun j _↦x8 v.val _
 refine wb v ui _ _ hprod_nonneg fun σ _↦?_
 have hsign:v (Ev σ • ∏ j:Fi L,A (σ j) j)=v (∏ j:Fi L,A (σ j) j):=by
   rcases ue (Ev σ) with h | h <;> simp [h]
 rw [hsign,map_prod]
 exact p3 (fun j _↦No v.val _)
   (fun j _↦yq v.val (fun r↦A r j) (σ j))
lemma xci {L:ℕ} (A:Mt (Fi L) (Fi L) K) (hA:A.det≠0) :
   (∏ᶠ v:Nu K,v A.det) ≤
     ∏ j,∏ᶠ v:Nu K,⨆ i,v (xt (fun r↦A r j) i):=by
 have hsupp:∀ j:Fi L,
     Hs (fun v:Nu K↦⨆ i,v (xt (fun r ↦
       A r j) i)) :=
   fun j↦yy (fun r↦A r j)
 have hprod_supp :
     Hs
       (fun v:Nu K↦∏ j:Fi L,⨆ i,v (xt (fun r↦A r j) i)) :=
   Function.HasFiniteMulSupport.prod hsupp ui
 calc
   (∏ᶠ v:Nu K,v A.det)
       ≤ ∏ᶠ v:Nu K,∏ j:Fi L,⨆ i,v (xt (fun r↦A r j) i) :=
         fe (Nl hA)
           (fun v↦No v.val _) hprod_supp (fun v↦xir v A)
   _=∏ j:Fi L,∏ᶠ v:Nu K,⨆ i,v (xt (fun r↦A r j) i) :=
         finprod_prod_comm ui _ (fun j _↦hsupp j)
end FinitePlaces
section ProductFormulaLower
variable {K:Type*} [Fe K] [Nb K]
private lemma xhc (L m:ℕ) :
   ((s0 L)^L)^m=ep ((m:ℝ)/2*(L:ℝ)*l0 L):=by
 by_cases hL:L=0
 · simp [hL]
 · have hLpos:(0:ℝ)<L:=c3.mpr (pz hL)
   rw [bm,← rC,← rC,
     ← rm hLpos.le,← rm hLpos.le,r6 hLpos]
   congr 1
   ring
open scoped Classical in
lemma xhl {L:ℕ} (w:Nm K) (A:Mt (Fi L) (Fi L) K)
   (hA:A.det≠0) :
   (∏ v∈ui.erase w,v A.det^v.mult)*(∏ᶠ v:Nu K,v A.det) ≤
     ep (((Mo ℚ K - w.mult:ℕ):ℝ)/2*L*l0 L +
       ∑ j,z5 (fun i↦A i j)):=by
 classical
 have hsum_mult:∑ v∈ui.erase w,v.mult=Mo ℚ K - w.mult:=by
   have h:=Finset.sum_erase_add (ui:Fn (Nm K)) (fun v↦v.mult) (mK w)
   rw [Nn] at h
   omega
 have harch :
     ∏ v∈ui.erase w,v A.det^v.mult ≤
       ((s0 L)^L)^(Mo ℚ K - w.mult) *
         ∏ j:Fi L,∏ v:Nm K,(⨆ i,v (xt (fun r↦A r j) i))^v.mult:=by
   calc
     ∏ v∈ui.erase w,v A.det^v.mult
         ≤ ∏ v∈ui.erase w,
             ((s0 L)^L*∏ j:Fi L,⨆ i,v (xt (fun r↦A r j) i))^v.mult :=
           p3 (fun v _↦pw (No v.val _) _)
             (fun v _↦po (No v.val _) (xgo v A) _)
     _=(∏ v∈ui.erase w,((s0 L)^L)^v.mult) *
           ∏ v∈ui.erase w,(∏ j:Fi L,⨆ i,v (xt (fun r↦A r j) i))^v.mult:=by
           simp_rw [mw,pd]
     _=((s0 L)^L)^(Mo ℚ K - w.mult) *
           ∏ j:Fi L,∏ v∈ui.erase w,
             (⨆ i,v (xt (fun r↦A r j) i))^v.mult:=by
           rw [pq,hsum_mult]
           congr 1
           simp_rw [← p8]
           exact pL
     _≤((s0 L)^L)^(Mo ℚ K - w.mult) *
           ∏ j:Fi L,∏ v:Nm K,
             (⨆ i,v (xt (fun r↦A r j) i))^v.mult:=by
           refine me ?_ (by positivity)
           refine p3 (fun j _↦p4 fun v _ ↦
             pw (x8 v.val _) _) fun j _↦?_
           have hsplit:=pK (ui:Fn (Nm K))
             (fun v↦(⨆ i,v (xt (fun r↦A r j) i))^v.mult) (mK w)
           rw [← hsplit]
           exact lk
             (p4 fun v _↦pw (x8 v.val _) _)
             (oo (yd w.val _))
 have hfin:=xci A hA
 have hfin_nonneg:0≤∏ᶠ v:Nu K,v A.det :=
   fp fun v↦No v.val _
 have hcomb:=m0 harch hfin hfin_nonneg (by
   refine mo (by positivity) (p4 fun j _ ↦
     p4 fun v _↦pw (x8 v.val _) _))
 refine hcomb.trans_eq ?_
 rw [m1,← pd]
 simp_rw [← wn]
 rw [xhc,ea,eA]
 congr 1
 refine pj rf fun j _↦?_
 rw [vd,eg (vy _)]
lemma xaa {L:ℕ} (w:Nm K)
   (A:Mt (Fi L) (Fi L) K) (hA:A.det≠0) :
   -(∑ j,z5 (fun i↦A i j)) -
       ((Mo ℚ K - w.mult:ℕ):ℝ)/2*L*l0 L ≤
     l0 (w A.det):=by
 let H:=((Mo ℚ K - w.mult:ℕ):ℝ)/2*L*l0 L +
   ∑ j,z5 (fun i↦A i j)
 have hLlog:0≤(L:ℝ)*l0 L:=by
   by_cases hL:L=0
   · simp [hL]
   · exact mo (c0 _)
       (l1 (by exact_mod_cast o2.mpr hL))
 have hH:0≤H:=by
   dsimp [H]
   refine aC ?_ (sv fun j _↦jv _)
   rw [m1]
   exact mo (by positivity) hLlog
 have hlow:=xc6 w A.det hA H hH (xhl w A hA)
 dsimp [H] at hlow
 linarith
lemma xbk {L:ℕ} (w:Nm K)
   (A:Mt (Fi L) (Fi L) K) (hA:A.det≠0) (d:ℝ)
   (hd:(Mo ℚ K:ℝ)≤d) :
   -d*(∑ j,xm (fun i↦A i j)) - d/2*L*l0 L ≤
     l0 (w A.det):=by
 have hrel:=xaa w A hA
 have hsum_eq :
     ∑ j:Fi L,z5 (fun i↦A i j) =
       (Mo ℚ K:ℝ)*∑ j:Fi L,xm (fun i↦A i j):=by
   simp_rw [vt,← m2]
 have hsum_nonneg:0≤∑ j:Fi L,xm (fun i↦A i j) :=
   sv fun j _↦xd4 _
 have hLlog:0≤(L:ℝ)*l0 L:=by
   by_cases hL:L=0
   · simp [hL]
   · exact mo (c0 _)
       (l1 (by exact_mod_cast o2.mpr hL))
 have hdeg:((Mo ℚ K - w.mult:ℕ):ℝ)≤d :=
   (c6.mpr (sA _ _)).trans hd
 have hterm1 :
     (Mo ℚ K:ℝ)*(∑ j:Fi L,xm (fun i↦A i j)) ≤
       d*(∑ j:Fi L,xm (fun i↦A i j)) :=
   mg hd hsum_nonneg
 have hterm2 :
     ((Mo ℚ K - w.mult:ℕ):ℝ)/2*L*l0 L ≤
       d/2*L*l0 L:=by
   rw [m1,m1]
   exact mg (dd hdeg (by norm_num)) hLlog
 rw [hsum_eq] at hrel
 linarith
lemma xkf {L:ℕ} (w:Nm K) (A:Mt (Fi L) (Fi L) K)
   (hA:A.det≠0) (d Φ₀ Φ:ℝ) (hd:(Mo ℚ K:ℝ)≤d)
   (I₀:Fn (Fi L))
   (h₀:∀ j∈I₀,xm (fun i↦A i j)≤Φ₀)
   (h₁:∀ j,j∉I₀→xm (fun i↦A i j)≤Φ) :
   -d*((I₀.card:ℝ)*Φ₀+((L:ℝ) - I₀.card)*Φ) - d/2*L*l0 L ≤
     l0 (w A.det):=by
 classical
 have hd0:0≤d:=(c0 _).trans hd
 have hsplit :
     ∑ j:Fi L,xm (fun i↦A i j) =
       (∑ j∈I₀,xm (fun i↦A i j)) +
         (∑ j∈ui \ I₀,xm (fun i↦A i j)):=by
   rw [← Finset.sum_union disjoint_sdiff_self_right,Finset.union_sdiff_of_subset (bo I₀)]
 have hs0:∑ j∈I₀,xm (fun i↦A i j)≤(I₀.card:ℝ)*Φ₀:=by
   calc
     ∑ j∈I₀,xm (fun i↦A i j)
         ≤ ∑ _j∈I₀,Φ₀:=sm h₀
     _=(I₀.card:ℝ)*Φ₀:=by simp
 have hcard:((ui \ I₀).card:ℝ)=(L:ℝ) - I₀.card:=by
   have hle:I₀.card≤L:=by
     simpa using dE I₀
   rw [Finset.card_sdiff_of_subset (bo I₀),c4,Fp,
     cX hle]
 have hs1:∑ j∈ui \ I₀,xm (fun i↦A i j)≤((L:ℝ) - I₀.card)*Φ:=by
   calc
     ∑ j∈ui \ I₀,xm (fun i↦A i j)
         ≤ ∑ _j∈ui \ I₀,Φ :=
           sm fun j hj↦h₁ j (Finset.mem_sdiff.mp hj).2
     _=((ui \ I₀).card:ℝ)*Φ:=by simp
     _=((L:ℝ) - I₀.card)*Φ:=by rw [hcard]
 have hsum :
     ∑ j:Fi L,xm (fun i↦A i j) ≤
       (I₀.card:ℝ)*Φ₀+((L:ℝ) - I₀.card)*Φ:=by
   rw [hsplit]
   exact a1 hs0 hs1
 have hbase:=xbk w A hA d hd
 nlinarith [me hsum hd0]
end ProductFormulaLower
end G0
end
section
namespace G0
open Finset NumberField InnerProductSpace
open scoped ContDiff
lemma xhg {E:Type*} [Nd E] [IP ℂ E]
   [FD ℂ E] {L:ℕ} (f:Fi L→E)
   (hd:Mo ℂ E=Fy (Fi L)) (j:Fi L)
   (c:Fi L→ℂ) (diagonal:ℂ) (jet err:E) (hdiag:1≤‖diagonal‖)
   (identity:jet=(∑ i∈Iio j,c i • f i)+diagonal • f j+err) :
   let u:=Ie hd f j
   ‖Ii ℂ u (f j)‖≤‖Ii ℂ u jet‖+‖err‖:=by
 intro u
 have early:Ii ℂ u (∑ i∈Iio j,c i • f i)=0:=by
   rw [inner_sum]
   apply sL
   intro i hi
   rw [iS,Ip hd f (mem_Iio.mp hi),
     Mu]
 have rel:diagonal*Ii ℂ u (f j)=Ii ℂ u jet - Ii ℂ u err:=by
   rw [identity,inner_add_right,inner_add_right,early,ze,iS]
   abel
 have unit:‖u‖=1:=(Ie hd f).orthonormal.norm_eq_one j
 have rest:=nk (𝕜:=ℂ) u err
 rw [unit,oe] at rest
 calc
   ‖Ii ℂ u (f j)‖≤‖diagonal‖*‖Ii ℂ u (f j)‖ :=
     l9 (nm _) hdiag
   _=‖Ii ℂ u jet - Ii ℂ u err‖:=by rw [← n0,rel]
   _≤‖Ii ℂ u jet‖+‖Ii ℂ u err‖:=n4 _ _
   _≤‖Ii ℂ u jet‖+‖err‖:=a1 lr rest
lemma kf {F:ℂ→ℂ} {z:ℂ} {R B:ℝ} (t:ℕ)
   (analytic:Df ℂ F (b0 z 1)) (node:‖z‖+1≤R)
   (onDisk:∀ w:ℂ,‖w‖≤R→‖F w‖≤B) :
   ‖ie t F z/(t.factorial:ℂ)‖≤B:=by
 have circle (w:ℂ) (hw:w∈dR z 1):‖F w‖≤B:=by
   have dist:‖w - z‖=1:=mem_sphere_iff_norm.mp hw
   apply onDisk
   calc
     ‖w‖=‖w - z+z‖:=by rw [sN]
     _≤‖w - z‖+‖z‖:=n3 _ _
     _≤R:=by linarith
 have bound:=nF t
   (by norm_num:(0:ℝ)<1) analytic circle
 rw [ni,nC,df (by positivity)]
 simpa [mc] using bound
lemma xcf {E:Type*} [Nd E] [IP ℂ E]
   [FD ℂ E] {L:ℕ} (f:Fi L→E)
   (hd:Mo ℂ E=Fy (Fi L)) (j:Fi L) (c:Fi L→ℂ)
   (diagonal:ℂ) (jet err:E) (hdiag:1≤‖diagonal‖)
   (identity:jet=(∑ i∈Iio j,c i • f i)+diagonal • f j+err)
   (F:ℂ→ℂ) (z:ℂ) (t:ℕ) (R decay outer δ gain initial last:ℝ)
   (analytic:Df ℂ F (b0 z 1)) (node:‖z‖+1≤R)
   (interp:∀ w:ℂ,‖w‖≤R →
     ‖F w‖≤ s0 L*(decay*outer+δ*gain*initial))
   (residual:‖err‖≤ s0 L*δ*last)
   (scalarJet:Ii ℂ (Ie hd f j) jet =
     ie t F z/(t.factorial:ℂ)) :
   ‖Ii ℂ (Ie hd f j) (f j)‖ ≤
     s0 L*(decay*outer+δ*(gain*initial+last)):=by
 have projected:=xhg f hd j c diagonal jet err hdiag identity
 dsimp only at projected
 rw [scalarJet] at projected
 have bound:=a1 (kf t analytic node interp) residual
 apply (projected.trans bound).trans_eq
 ring
lemma xcj {K:Type*} [Fe K] [Nb K]
   {L cap:ℕ} (φ:K →+* ℂ) (A:Mt (Fi L) (Fi L) K) (hA:A.det≠0)
   (I:Fn (Fi L)) (hr:I.card≤cap) (hcap:cap<L) (d Φ₀ Φ ρ B:ℝ)
   (hd:(Mo ℚ K:ℝ)≤d) (hΦ₀:0≤Φ₀) (hρ:0≤ρ) (hB:0<B)
   (h₀:∀ j∈I,xm (fun i↦A i j)≤Φ₀)
   (h₁:∀ j,j∉I→xm (fun i↦A i j)≤Φ) :
   let f (j:Fi L):Eu ℂ (Fi L) :=
     Wi 2 (fun i↦φ (A i j))
   let g:=Ie (show Mo ℂ (Eu ℂ (Fi L)) =
     Fy (Fi L) by simp) f
   let q:=(cap:ℝ)/((L:ℝ) - cap)
   (∀ j,‖Ii ℂ (g j) (f j)‖≤ s0 L*(if j∈I then ep ρ else B)) →
     ep (-(d*(Φ+q*Φ₀)+q*ρ+(1+q)*(d+1)/2*l0 L))≤B:=by
 classical
 intro f g q projected
 let w:=Nf φ
 let b:=Ec (Fi L) ℂ
 have mat:b.toBasis.toMatrix f=φ.mapMatrix A:=by
   ext i j
   rw [b.toBasis.toMatrix_apply]
   rfl
 have det:‖b.toBasis.det f‖=w A.det:=by
   rw [b.toBasis.det_apply,mat,← Rn,InfinitePlace.apply]
 have bound:=v1 b f (by simp) _ projected
 rw [det] at bound
 have hl:(0:ℝ)<L:=by exact_mod_cast (z3 cap).trans_lt hcap
 have pos:0<w A.det:=by
   rw [← Nr]
   exact nw.mpr ((aT _).mpr hA)
 have budget (j:Fi L):0<s0 L*(if j∈I then ep ρ else B):=by
   apply m4 (s3.mpr hl)
   split <;> positivity
 have upper:=l5 pos bound
 rw [lC (fun j _↦(budget j).ne')] at upper
 have logs (j:Fi L) :
     l0 (s0 L*(if j∈I then ep ρ else B)) =
     l0 L/2+(if j∈I then ρ else l0 B):=by
   by_cases hj:j∈I
   · rw [i2 hj,i2 hj,
       ll (s3.mpr hl).ne' (ez _),
       l7,lB hl.le]
   · rw [ig hj,ig hj,ll (s3.mpr hl).ne' hB.ne',
       lB hl.le]
 simp_rw [logs] at upper
 rw [sw,Finset.sum_ite] at upper
 have filt:ui.filter (fun j:Fi L↦j∈I)=I:=by ext; simp
 have comp:ui.filter (fun j:Fi L↦j∉I)=Iᶜ:=by ext; simp
 have hcard:I.card≤L:=hr.trans hcap.le
 simp only [filt,comp,sh,c4,Fp,nq,
   card_compl,cX hcard] at upper
 have hrc:(I.card:ℝ)≤cap:=by exact_mod_cast hr
 have hcl:(cap:ℝ)<L:=by exact_mod_cast hcap
 have qq:(I.card:ℝ)≤q*((L:ℝ) - I.card):=by
   dsimp [q]
   rw [dm,ld (sG.mpr hcl)]
   nlinarith [mg hrc hl.le]
 apply xfd L I.card d Φ₀ Φ ρ (l0 L) (l0 (w A.det)) B q
   (hrc.trans_lt hcl) ((c0 _).trans hd) hΦ₀ hρ
   (l1 (by exact_mod_cast (z3 cap).trans_lt hcap)) hB qq
   (xkf w A hA d Φ₀ Φ hd I h₀ h₁)
 linarith
lemma j2 {E:Type*} [Nd E] [NormedSpace ℂ E]
   (u:E →L[ℂ] ℂ) (F:ℂ→E) (smooth:CD ℂ ∞ F) (t:ℕ) (z:ℂ) :
   ie t (u ∘ F) z/(t.factorial:ℂ) =
     u ((t.factorial:ℂ)⁻¹ • ie t F z):=by
 have commute (n:ℕ):ie n (u ∘ F)=u ∘ ie n F:=by
   induction n with
   | zero => simp
   | succ n ih =>
     rw [iC,iC,ih]
     funext x
     have hd:=smooth.differentiable_iteratedDeriv n
       (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))
     exact (u.hasFDerivAt.comp_hasDerivAt x (hd x).hasDerivAt).deriv
 rw [commute,cH,map_smul]
 simp [div_eq_inv_mul]
lemma xbg {ι E:Type*} [Dd ι]
   [Nd E] [IP ℂ E] [FD ℂ E] {L:ℕ}
   (f:Fi L→E) (dim:Mo ℂ E=Fy (Fi L)) (j:Fi L)
   (I:Fn ι) (nodes:ι→ℂ) (rstar R₀ R₁ Lstar S₁ S₂ M₁ δ E₀ E₁:ℝ) (t₀:ℕ)
   (hN:2≤I.card) (hr:0≤rstar) (hR₀:rstar+1≤R₀) (hR₁:R₀<R₁)
   (hδ:0≤δ) (hE₀:0≤E₀) (inside:∀ s∈I,‖nodes s‖≤rstar)
   (sep:∀ s∈I,∀ a∈I.erase s,2≤‖nodes s - nodes a‖)
   (lower:∀ s∈I,Lstar≤∑ a∈I.erase s,l0 ‖nodes s - nodes a‖)
   (sum₁:∀ s∈I,∑ a∈I.erase s,‖nodes s - nodes a‖⁻¹≤S₁/2)
   (sum₂:∀ s∈I,∑ a∈I.erase s,(‖nodes s - nodes a‖⁻¹)^2≤S₂/4)
   (F:ℂ→E) (smooth:CD ℂ ∞ F)
   (outer:∀ z:ℂ,‖z‖=R₁→‖F z‖≤ s0 L*M₁)
   (initial:∀ s∈I,∀ l<t₀,∃ v∈Su ℂ (f '' Set.Iio j),
     ‖(l.factorial:ℂ)⁻¹ • ie l F (nodes s) - v‖≤ s0 L*δ*E₀)
   (a:ι) (ha:a∈I) (t:ℕ) (c:Fi L→ℂ) (diagonal:ℂ) (hdiag:1≤‖diagonal‖)
   (err:E) (residual:‖err‖≤ s0 L*δ*E₁)
   (jet:(t.factorial:ℂ)⁻¹ • ie t F (nodes a) =
     (∑ i∈Iio j,c i • f i)+diagonal • f j+err) :
   ‖Ii ℂ (Ie dim f j) (f j)‖≤ s0 L *
     (ep (-y1 I nodes rstar R₀ R₁*t₀)*M₁ +
       δ*(xa9 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀*E₀+E₁)):=by
 let u:=innerSL ℂ (Ie dim f j)
 have unit:‖u‖=1:=(innerSL_apply_norm ℂ _).trans
   ((Ie dim f).orthonormal.norm_eq_one j)
 have contract (x:E):‖u x‖≤‖x‖:=by simpa only [unit,oe] using u.le_opNorm x
 have kill:Su ℂ (f '' Set.Iio j)≤La u.toLinearMap:=by
   apply So.mpr
   rintro x ⟨i,hi,rfl⟩
   exact Ip dim f hi
 have jets (s:ι) (hs:s∈I) (l:ℕ) (hl:l<t₀) :
     ‖ie l (u ∘ F) (nodes s)/(l.factorial:ℂ)‖≤ s0 L*δ*E₀:=by
   obtain ⟨v,hv,he⟩:=initial s hs l hl
   have zero:u v=0:=kill hv
   rw [j2 u F smooth]
   exact (by simpa only [mb,zero,s4] using
     (contract ((l.factorial:ℂ)⁻¹ • ie l F (nodes s) - v)).trans he)
 have hol:Di ℂ (u ∘ F):=u.differentiable.comp (smooth.differentiable (by simp))
 have onDisk:=xdu I nodes rstar R₀ R₁ Lstar S₁ S₂
   (s0 L*M₁) (s0 L*δ*E₀) t₀ hN hr hR₀ hR₁ (by positivity)
   inside sep lower sum₁ sum₂ (u ∘ F) hol.diffContOnCl
   (fun z hz↦(contract (F z)).trans (outer z hz)) jets
 apply xcf f dim j c diagonal _ err hdiag jet (u ∘ F) (nodes a) t
   R₀ _ M₁ δ _ E₀ E₁ hol.diffContOnCl (by linarith [inside a ha]) _ residual
   (j2 u F smooth t (nodes a)).symm
 intro z hz
 exact (onDisk z hz).trans_eq (by ring)
lemma jb {K ι:Type*} [Fe K] [Nb K]
   [Dd ι]
   {L cap:ℕ} (φ:K →+* ℂ) (A:Mt (Fi L) (Fi L) K) (hA:A.det≠0)
   (I₀:Fn (Fi L)) (hcap:cap<L) (hrank:I₀.card≤cap)
   (d Φ₀ Φ ρ:ℝ) (hd:(Mo ℚ K:ℝ)≤d) (hΦ₀:0≤Φ₀) (hρ:0≤ρ)
   (height₀:∀ j∈I₀,xm (fun i↦A i j)≤Φ₀)
   (height₁:∀ j,j∉I₀→xm (fun i↦A i j)≤Φ)
   (ordered:∀ j∉I₀,∀ i∈I₀,i<j)
   (I:Fn ι) (nodes:ι→ℂ) (rstar R₀ R₁ Lstar S₁ S₂ M₁ δ E₀ E₁:ℝ) (t₀:ℕ)
   (hN:2≤I.card) (hr:0≤rstar) (hR₀:rstar+1≤R₀) (hR₁:R₀<R₁)
   (hδ:0≤δ) (hE₀:0≤E₀) (hE₁:0≤E₁) (hM:0<M₁)
   (inside:∀ s∈I,‖nodes s‖≤rstar)
   (sep:∀ s∈I,∀ a∈I.erase s,2≤‖nodes s - nodes a‖)
   (lower:∀ s∈I,Lstar≤∑ a∈I.erase s,l0 ‖nodes s - nodes a‖)
   (sum₁:∀ s∈I,∑ a∈I.erase s,‖nodes s - nodes a‖⁻¹≤S₁/2)
   (sum₂:∀ s∈I,∑ a∈I.erase s,(‖nodes s - nodes a‖⁻¹)^2≤S₂/4)
   (F:ℂ→Eu ℂ (Fi L)) (smooth:CD ℂ ∞ F)
   (outer:∀ z:ℂ,‖z‖=R₁→‖F z‖≤ s0 L*M₁) :
   let f (j:Fi L):Eu ℂ (Fi L) :=
     Wi 2 (fun i↦φ (A i j))
   let q:=(cap:ℝ)/((L:ℝ) - cap)
   (∀ j∈I₀,‖f j‖≤ s0 L*ep ρ) →
   (∀ s∈I,∀ l<t₀,∃ v∈Su ℂ (f '' (I₀:Se (Fi L))),
     ‖(l.factorial:ℂ)⁻¹ • ie l F (nodes s) - v‖≤ s0 L*δ*E₀) →
   (∀ j∉I₀,∃ a∈I,∃ (t:ℕ) (c:Fi L→ℂ) (u:ℂ) (e:Eu ℂ (Fi L)),
     1≤‖u‖∧‖e‖≤ s0 L*δ*E₁ ∧
       (t.factorial:ℂ)⁻¹ • ie t F (nodes a) =
         (∑ i∈Iio j,c i • f i)+u • f j+e) →
   ep (-(d*(Φ+q*Φ₀)+q*ρ+(1+q)*(d+1)/2*l0 L)) ≤
     ep (-y1 I nodes rstar R₀ R₁*t₀)*M₁ +
       δ*(xa9 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀*E₀+E₁):=by
 classical
 intro f q early initial late
 have gpos:0≤xa9 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀:=by unfold xa9; positivity
 apply xcj φ A hA I₀ hrank hcap d Φ₀ Φ ρ _ hd hΦ₀ hρ
   (by positivity) height₀ height₁
 intro j
 by_cases hj:j∈I₀
 · rw [i2 hj]
   apply l8 (nk _ _) _
   rw [OrthonormalBasis.norm_eq_one,oe]
   exact early j hj
 · rw [ig hj]
   obtain ⟨a,ha,t,c,u,e,hu,he,eqn⟩:=late j hj
   apply xbg f (by simp) j I nodes rstar R₀ R₁ Lstar S₁ S₂
     M₁ δ E₀ E₁ t₀ hN hr hR₀ hR₁ hδ hE₀ inside sep lower sum₁ sum₂ F smooth outer _
     a ha t c u hu e he eqn
   intro s hs l hl
   obtain ⟨v,hv,ev⟩:=initial s hs l hl
   exact ⟨v,Submodule.span_mono (Set.image_mono (fun i hi↦ordered j hj i hi)) hv,ev⟩
lemma xih {K V:Type*} [Fe K] [AC V] [Module K V]
   {N:ℕ} (f:Fi N→V) :
   ∃ P:Fn (Fi N),∀ b:ℕ,
     let S:={i:Fi N | i∈P∧i.val<b}
     LinearIndepOn K f S∧Su K (f '' S) =
       Su K (f '' {i:Fi N | i.val<b}):=by
 classical
 let U (b:ℕ):={i:Fi N | i.val<b}
 let P:=ui.filter (fun i:Fi N↦f i∉Su K (f '' U i.val))
 let S (b:ℕ):={i:Fi N | i∈P∧i.val<b}
 refine ⟨P,?_⟩
 change ∀ b,LinearIndepOn K f (S b)∧Su K (f '' S b)=Su K (f '' U b)
 intro b
 induction b with
 | zero => simp [S,U]
 | succ b ih =>
   by_cases hb:b<N
   · let i:Fi N:=⟨b,hb⟩
     have eqi (x:Fi N):x=i↔x.val=b:=Fin.ext_iff
     have nextU:U (b+1)=insert i (U b):=by
       ext x
       change x.val<b+1↔x=i∨x.val<b
       rw [eqi]; omega
     by_cases h:i∈P
     · have nextS:S (b+1)=insert i (S b):=by
         ext x
         change x∈P∧x.val<b+1↔x=i∨(x∈P∧x.val<b)
         by_cases hx:x=i
         · subst x
           exact ⟨fun _↦Oi rf,fun _↦⟨h,lz b⟩⟩
         · have ne:=(eqi x).not.mp hx
           have ltiff:x.val<b+1↔x.val<b:=by omega
           simp only [hx,false_or,ltiff]
       have outside:f i∉Su K (f '' S b):=by
         rw [ih.2]
         exact (mi.mp h).2
       rw [nextU,nextS]
       exact ⟨ih.1.insert outside,by simp only [iT,Submodule.span_insert,ih.2]⟩
     · have nextS:S (b+1)=S b:=by
         ext x
         change x∈P∧x.val<b+1↔x∈P∧x.val<b
         by_cases hx:x=i
         · subst x; simp [h]
         · have ne:=(eqi x).not.mp hx
           have ltiff:x.val<b+1↔x.val<b:=by omega
           rw [ltiff]
       have inside:f i∈Su K (f '' U b):=by
         by_contra out
         exact h (mi.mpr ⟨mK _,out⟩)
       rw [nextS,nextU,iT,Submodule.span_insert_eq_span inside]
       exact ih
   · have lo (x:Fi N):x.val<b:=l6 x.isLt (lK hb)
     simpa [S,U,lo,fun x↦(lo x).trans (lz b)] using ih
lemma xjd {K V:Type*} [Fe K] [AC V] [Module K V]
   {N:ℕ} (f:Fi N→V) (full:Su K (rg f)=⊤) :
   ∃ (e:Fi (Mo K V) ↪o Fi N) (b:Md (Fi (Mo K V)) K V),
     (∀ j,b j=f (e j))∧∀ c:ℕ,
       Su K (f '' {i:Fi N | i∈rg e∧i.val<c}) =
       Su K (f '' {i:Fi N | i.val<c}):=by
 classical
 obtain ⟨P,prefixes⟩:=xih (K:=K) f
 have all:=prefixes N
 have endSet:{i:Fi N | i∈P∧i.val<N}=(P:Se (Fi N)):=by
   ext i; simp
 have allSet:{i:Fi N | i.val<N}=u2:=Set.eq_univ_of_forall Fin.isLt
 dsimp only at all
 rw [endSet,allSet,Set.image_univ,full] at all
 let b:Md P K V:=Module.Basis.mk all.1 (by
   rw [← Set.image_eq_range f (P:Se (Fi N)),all.2])
 have card:=(Module.finrank_eq_card_finset_basis b).symm
 refine ⟨P.orderEmbOfFin card,b.reindex (P.orderIsoOfFin card).symm.toEquiv,?_,?_⟩
 · intro j
   simp [b,Finset.coe_orderIsoOfFin_apply]
 · intro c
   rw [P.range_orderEmbOfFin card]
   exact (prefixes c).2
end G0
end
section
namespace G0
open Complex LSG.W0
lemma xgk (L:Pe) (θ z:ℂ) {a b i j:ℕ}
   (hi:i≤a) (hj:j≤b) {R W:ℝ} (hz:‖z‖≤R)
   (hθ:‖θ‖≤2) (hW:0≤W) (outer:∀ u:ℂ,‖u‖≤R+1→‖x4 L u‖≤W) :
   ‖zp L θ a b i j z‖≤W^(2*a+b)*3^a*(1+2*R)^b:=by
 have hR:=(nm z).trans hz
 have hs:=outer z (by linarith)
 have d (k:ℕ):=kf k (F:=x4 L) (z:=z)
   (yg L).differentiableOn.diffContOnCl (by linarith:‖z‖+1≤R+1) outer
 have h1:‖di (x4 L) z‖≤W:=by simpa using d 1
 have h2:‖di (di (x4 L)) z‖≤2*W:=by
   have two:=d 2
   rw [ni,nC,df (by positivity)] at two
   simpa [iC,mc] using two
 have x:‖di (x4 L) z^2 - x4 L z*di (di (x4 L)) z‖≤3*W^2:=by
   apply (n4 _ _).trans
   rw [np,n0]
   nlinarith [m0 hs h2 (nm _) hW,po (nm _) h1 2]
 have y:‖(di (x4 L) z-θ*z*x4 L z)/I‖≤(1+2*R)*W:=by
   rw [ni,norm_I,div_one]
   apply (n4 _ _).trans
   simp only [n0]
   have hp:=m0 (m0 hθ hz (nm _) (by norm_num)) hs
     (nm _) (by positivity)
   linarith
 have deg:2*a+b-2*i-j+2*i+j=2*a+b:=by omega
 unfold zp
 simp only [n0,np] at *
 calc
   _≤W^(2*a+b-2*i-j)*(3*W^2)^i*((1+2*R)*W)^j :=
     m0 (m0 (po (nm _) hs _) (po
         (nm _) x _)
       (by positivity) (by positivity)) (po (nm _) y _) (by positivity)
           (by positivity)
   _=W^(2*a+b)*3^i*(1+2*R)^j:=by
     rw [mw,mw,← p9]
     conv_rhs => rw [← deg,pa,pa]
     ring
   _≤_:=m0 (me (pl (by norm_num) hi) (by
       positivity))
     (pl (by linarith:1≤1+2*R) hj) (by positivity) (by positivity)
lemma qa {ι:Type*} [Fintype ι]
   (f:Eu ℂ ι) {B:ℝ} (hB:0≤B) (components:∀ i,‖f i‖≤B) :
   ‖f‖≤ s0 (Fy ι)*B:=by
 have squares:=sm (s:=ui) (fun i _ =>
   po (nm (f i)) (components i) 2)
 rw [← PiLp.norm_sq_eq_of_L2 (fun _:ι => ℂ) f] at squares
 simp only [sh,c4,nq] at squares
 have bound:0≤ s0 (Fy ι)*B:=by positivity
 have sq:(s0 (Fy ι)*B)^2=Fy ι*B^2:=by
   rw [mw,ss (by positivity)]
 nlinarith
end G0
end
section
namespace G0
open PowerSeries Finset
noncomputable section
lemma derivative_contact {K:Type*} [Fe K] (F:K⟦X⟧) (n:ℕ)
   (h:PS^(n+1)∣F):PS^n∣Pd _ F:=by
 apply PX.mpr
 intro j hj
 rw [Pv,PX.mp h (j+1) (by omega),Ml]
lemma xaz {K:Type*} [Fe K] (M a b:ℕ)
   (c:Fi M→K) (hc:Ij c)
   (P:Po K) (hP:P≠0) (hb:P.natDegree≤b)
   (l e:Fi M→ℕ) (meets:∀ i,0<l i→P.eval (c i)=0)
   (localBound:∀ i,l i - 1≤e i) (total:∑ i,e i≤4*a*b+2*b) :
   ∑ i,l i≤4*a*b+2*b+Mi M b:=by
 classical
 let Z:=ui.filter (fun i:Fi M↦0<l i)
 have image:Z.image c⊆P.roots.toFinset:=by
   intro y hy
   obtain ⟨i,hi,rfl⟩:=mT.mp hy
   simpa [aY hP] using meets i (mi.mp hi).2
 have cardRoots:=(cC image).trans (Mc _)
 rw [dD _ hc] at cardRoots
 have hz:Z.card≤Mi M b:=le_min (by simpa using dE Z)
   (cardRoots.trans (P.card_roots'.trans hb))
 have h:∑ i,l i≤∑ i:Fi M,(e i+if i∈Z then 1 else 0):=by
   apply sm; intro i _
   by_cases h:i∈Z
   · simp [h]; have:=localBound i; omega
   · have hi:l i=0:=by simpa [Z] using h
     simp [hi]
 simp only [sw] at h
 have cnt:(∑ i:Fi M,if i∈Z then 1 else 0:ℕ)=Z.card:=by simp
 rw [cnt] at h
 exact h.trans (Nat.add_le_add total hz)
lemma xl8 {R:Type*} [Cm R] {m:ℕ} (A:Mt (Fi m) (Fi m) R)
   (π:R) (e:Fi m→ℕ) (h:∀ i j,π^e i∣A i j):π^(∑ i,e i)∣A.det:=by
 classical
 choose B eq using h
 have ha:A=Mx (fun i j↦π^e i*B i j):=Matrix.ext fun i j↦eq i j
 rw [ha]
 change π^(∑ i,e i)∣(Mx (fun i j↦π^e i*(Mx B) i j)).det
 rw [Matrix.det_mul_column,pq]
 exact d7 _ _
lemma xc5 {K:Type*} [Fe K] {m:ℕ}
   (P:Fi m→Po K⟦X⟧) (z:Fi m→K⟦X⟧) (e:Fi m→ℕ)
   (hz:Ij (fun i↦Ps (z i)))
   (deg:∀ j,(P j).degree< m) (hit:∀ i j,PS^e i∣(P j).eval (z i)) :
   PS^(∑ i,e i)∣(Mx fun (i j:Fi m)↦(P j).coeff i).det:=by
 classical
 let A:=Mx fun (i j:Fi m)↦(P j).coeff i
 have unit:IsUnit (Mr z).det:=by
   apply pU.mpr
   rw [Rn]
   have hm:Ps.mapMatrix (Mr z) =
       Mr (fun i↦Ps (z i)):=by ext; simp [Mr]
   rw [hm]
   exact iz.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hz)
 apply unit.dvd_mul_left.mp
 rw [← Matrix.det_mul]
 apply xl8
 intro i j
 change PS^e i∣∑ k:Fi m,(z i)^k.val*(P j).coeff k.val
 by_cases hp:P j=0
 · simp [hp]
 have hdeg:(P j).natDegree< m:=(Polynomial.natDegree_lt_iff_degree_lt hp).mpr (deg j)
 have hv:=hit i j
 rw [Polynomial.eval_eq_sum_range' hdeg,← Fu] at hv
 simpa only [mc] using hv
lemma xd6 {R:Type*} [Cm R] (f g:Po R)
   (m n:ℕ) (hf:f.natDegree≤ m) (hg:g.natDegree≤n) :
   f.sylvester g m n=Mx (fun (i j:Fi (m+n)) ↦
     (j.addCases (fun k↦g*Py^k.val)
       (fun k↦f*Py^k.val):Po R).coeff i):=by
 ext i j
 induction j using Fd with
 | left j =>
   simp only [PJ,Mp,FC,
       bZ,
     Set.mem_Icc]
   split_ifs <;> first | rfl | omega | exact (Pz (by
       omega)).symm
 | right j =>
   simp only [PJ,Mp,Fg,
       bZ,
     Set.mem_Icc]
   split_ifs <;> first | rfl | omega | exact (Pz (by
       omega)).symm
lemma xce {K:Type*} [Fe K] (f g:Po K⟦X⟧)
   (m n:ℕ) (hf:f.natDegree≤ m) (hg:g.natDegree≤n)
   (z:Fi (m+n)→K⟦X⟧) (e:Fi (m+n)→ℕ)
   (hz:Ij (fun i↦Ps (z i)))
   (h₁:∀ i,PS^e i∣f.eval (z i)) (h₂:∀ i,PS^e i∣g.eval (z i)) :
   PS^(∑ i,e i)∣f.resultant g m n:=by
 rw [PH,xd6 f g m n hf hg]
 apply xc5 _ z e hz
 · intro j
   induction j using Fd with
   | left j =>
     simp only [FC]
     by_cases h:g=0
     · simp [h]
     rw [PO (mz h (pe _ bX)),
       b3 _ h,bq]
     omega
   | right j =>
     simp only [Fg]
     by_cases h:f=0
     · simp [h]
     rw [PO (mz h (pe _ bX)),
       b3 _ h,bq]
     omega
 · intro i j
   induction j using Fd with
   | left j => simpa only [FC,PE] using Dm (h₂ i) _
   | right j =>
       simpa only [Fg,PE] using Dm (h₁ i) _
lemma xjc {K:Type*} [Fe K] [I2 K] {M N:ℕ} (h:M≤N)
   (z:Fi M→K⟦X⟧) (e:Fi M→ℕ)
   (hz:Ij (fun i↦Ps (z i)))
   (P:K⟦X⟧→ℕ→Prop) (hit:∀ i,P (z i) (e i)) (zero:∀ w,P w 0) :
   ∃ (w:Fi N→K⟦X⟧) (n:Fi N→ℕ),Ij (fun i↦Ps (w i)) ∧
     (∑ i,n i)=∑ i,e i∧∀ i,P (w i) (n i):=by
 classical
 induction N,h using dG with
 | base => exact ⟨z,e,hz,rf,hit⟩
 | succ k _ ih =>
   obtain ⟨w,v,hw,hsum,hp⟩:=ih
   obtain ⟨c,hc⟩:=(Set.finite_range (fun i↦Ps (w i))).exists_notMem
   refine ⟨fo w (Pw c),fo v 0,?_,?_,?_⟩
   · have eq:(fun i↦Ps (fo (α:=fun _↦K⟦X⟧) w (Pw c) i)) =
         fo (fun i↦Ps (w i)) c:=by
       funext i; induction i using Fin.lastCases <;> simp
     rw [eq]; exact Fin.snoc_injective_iff.mpr ⟨hw,hc⟩
   · simpa [Fin.sum_univ_castSucc] using hsum
   · intro i; induction i using Fin.lastCases with
     | last => simpa using zero (Pw c)
     | cast i => simpa using hp i
lemma xfs {K:Type*} [Fe K] [I2 K] (f g:Po K⟦X⟧)
   (m n M:ℕ) (hm:M≤ m+n) (hf:f.natDegree≤ m) (hg:g.natDegree≤n)
   (z:Fi M→K⟦X⟧) (e:Fi M→ℕ)
   (hz:Ij (fun i↦Ps (z i)))
   (h₁:∀ i,PS^e i∣f.eval (z i)) (h₂:∀ i,PS^e i∣g.eval (z i)) :
   PS^(∑ i,e i)∣f.resultant g m n:=by
 obtain ⟨w,n',hconst,hsum,hval⟩:=xjc hm z e hz
   (fun w r↦PS^r∣f.eval w∧PS^r∣g.eval w)
   (fun i↦⟨h₁ i,h₂ i⟩) (by simp)
 rw [← hsum]
 exact xce f g m n hf hg w n' hconst (fun i↦(hval i).1) (fun i ↦
   (hval i).2)
end
end G0
end
section
namespace G0
open Polynomial
open scoped Differential
section
variable {K:Type*} [Cm K] [Dr K]
noncomputable abbrev qj (v:K):=Dl (Pl v)
lemma wo (v:K) (p:Po K) (i:ℕ) :
   (qj v p).coeff i=(p.coeff i)′+v*(p.coeff (i+1)*(i+1:ℕ)):=by
 simp [qj,Dl,Polynomial.coeff_derivative]
lemma xmy {B:Type*} [Cm B] [Dr B] [Ag K B]
   [Dt K B] (v:K) (p:Po K) :
   (qj v p).map (Al K B) =
     qj (Al K B v) (p.map (Al K B)):=by
 ext i
 simp [wo,deriv_algebraMap]
end
variable {K:Type*} [Fe K] [Dr K]
lemma xe8 (v:K) (p:Po K) :
   (qj v p).natDegree≤p.natDegree:=by
 apply Pq.mpr
 intro i hi
 simp [wo,Pz hi,
   Pz (by omega:p.natDegree< i+1)]
lemma xhn (v:K) {p:Po K} (hp:p.Monic) :
   (qj v p).degree<p.natDegree:=by
 apply (Polynomial.degree_lt_iff_coeff_zero ..).mpr
 intro i hi
 rw [wo,Pz (by omega:p.natDegree< i+1)]
 rcases ef hi with rfl | h
 · simp [P8,hp.leadingCoeff]
 · simp [Pz h]
variable [Ch K]
lemma xe4 (v:K) {p:Po K}
   (hp:p.Monic) (hn:0<p.natDegree) (hd:p∣qj v p) :
   ∃ c:K,c′=v:=by
 have dz:qj v p=0:=by
   by_contra h
   have bound:=b2 hd h
   have lt:=xhn v hp
   rw [PO h,bq] at lt
   omega
 have coef:=cA (fun f:Po K↦f.coeff (p.natDegree - 1)) dz
 rw [wo,sY hn,P8,hp.leadingCoeff,
   P4,oe] at coef
 refine ⟨-p.coeff (p.natDegree - 1)/(p.natDegree:K),?_⟩
 rw [Derivation.leibniz_div_const _ _ _ (Derivation.map_natCast _ _),mj,s7]
 have nz:(p.natDegree:K)≠0:=cz.mpr hn.ne'
 field_simp
 linear_combination -coef
lemma xjo (v:K) (noPrimitive:¬ ∃ c:K,c′=v)
   (f:Po K) (sf:Sr f):IsCoprime f (qj v f):=by
 classical
 apply isRelPrime_iff_isCoprime.mp
 intro d hd hD
 by_contra hunit
 obtain ⟨p,hp,hirr,hpd⟩:=exists_monic_irreducible_factor d hunit
 have hits:=hpd.trans hD
 obtain ⟨g,rfl⟩:=hpd.trans hd
 rw [Dv,s7,s7] at hits
 have hprod:=(dvd_add_right (d7 p _)).mp hits
 have hnot:¬ p∣g:=fun h↦hirr.not_isUnit (sf p (mul_dvd_mul_left p h))
 have inv:p∣qj v p:=(hirr.prime.dvd_mul.mp hprod).resolve_left hnot
 exact noPrimitive (xe4 v hp hirr.natDegree_pos inv)
lemma xjg (v:K) (noPrimitive:¬ ∃ c:K,c′=v)
   (f:Po K) (sf:Sr f) (hf:f≠0) :
   f.resultant (qj v f) f.natDegree f.natDegree≠0:=by
 have bound:=xe8 v f
 let g:=qj v f
 have h:=resultant_add_right_deg f g f.natDegree g.natDegree
   (f.natDegree - g.natDegree) lr
 rw [bE bound,P8] at h
 rw [show f.resultant (qj v f) f.natDegree f.natDegree=_ from h]
 exact mz (pe _ (Pg.mpr hf))
   (resultant_ne_zero _ _ (xjo v noPrimitive f sf))
end G0
end
section
namespace G0
open scoped Differential Topology
open Filter Set Polynomial
variable {R K:Type*} [Cm R] [IsDomain R] [Fe K]
 [Ag R K] [IsFractionRing R K] [Dr R] [Dr K] [Dt R K]
lemma xa8 [hc7:AD0] (L:Pe) (α:ℂ) (u:R)
   (ev:ℂ→R →+* ℂ)
   (regular:∀ a z,z∉L.lattice→Ha (fun w↦ev w a) (ev z a′) z)
   (period:∀ a ω,ω∈L.lattice→∀ z∉L.lattice,ev (z+ω) a=ev z a)
   (detect:∀ b:R,b≠0→∃ z∉L.lattice,ev z b≠0)
   (velocity:∀ z∉L.lattice,ev z u=-L.weierstrassP z - α) :
   ¬ ∃ c:K,c′=Al R K u:=by
 rintro ⟨c,hc⟩
 obtain ⟨a,b,hb,rfl⟩:=IsFractionRing.div_surjective R c
 have bn:b≠0:=nonZeroDivisors.ne_zero hb
 have bk:=(map_ne_zero_iff _ (IF R K)).mpr bn
 rw [Derivation.leibniz_div,s7,s7,s7,← dJ,
   ← dJ] at hc
 have ident:b*a′ - a*b′=u*b^2:=by
   apply IF R K
   simp only [mb,ma,m3]
   field_simp [bk] at hc
   linear_combination hc
 obtain ⟨z₀,hz₀,hden⟩:=detect b bn
 have analytics (a:R):An ℂ (fun z↦ev z a) (L.lattice:Se ℂ)ᶜ:=by
   apply DifferentiableOn.analyticOnNhd _ (LSG.W0.isOpen_compl_coe_lattice L)
   exact fun z hz↦(regular a z hz).differentiableAt.differentiableWithinAt
 have nb:=(regular b z₀ hz₀).continuousAt.eventually_ne hden
 have dom:∀ᶠ z in 𝓝 z₀,z∉L.lattice :=
   (LSG.W0.isOpen_compl_coe_lattice L).mem_nhds hz₀
 have both:=dom.and nb
 obtain ⟨r,hr,ball⟩:=dQ.mp both
 apply no_periodic_quotient_primitive L α _ _ (analytics a) (analytics b)
   (period a) (period b) z₀ r hr (fun z hz↦ball hz)
 intro z hz
 obtain ⟨off,nz⟩:=ball hz
 apply ((regular a z off).div (regular b z off) nz).congr_deriv
 rw [← velocity z off]
 apply (d3 (pe 2 nz)).mpr
 have eq:=cA (ev z) ident
 simpa [mc,mb,ma,m3] using eq
end G0
end
section
namespace G0
open scoped Differential
variable (R K:Type*) [Cm R] [Fe K] [Ag R K]
 [IsFractionRing R K] [Dr R]
noncomputable abbrev ja:Dr K:=by
 let:=AF (Rₘ:=K) (nonZeroDivisors R)
 let E:=Ka ℤ R K
 let D:=((Algebra.linearMap R K).compDer Differential.deriv).liftKaehlerDifferential
 exact ⟨((D.liftBaseChange K).comp E.symm.toLinearMap).compDer (Ke ℤ K)⟩
lemma xaw :
   letI:=ja R K
   Dt R K:=by
 let:=AF (Rₘ:=K) (nonZeroDivisors R)
 let:=ja R K
 constructor
 intro r
 change LinearMap.liftBaseChange K _
   ((Ka ℤ R K).symm
     (Ke ℤ K (Al R K r)))=_
 rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
   LinearMap.liftBaseChange_tmul,one_smul,Derivation.liftKaehlerDifferential_comp_D]
 rfl
end G0
end
section
noncomputable section
namespace G0
open scoped Topology Differential
open Set Filter LSG.W0
namespace Periodic
variable (L:Pe)
def Ring:Subring (ℂ→ℂ) where
 carrier:={f | An ℂ f (L.lattice:Se ℂ)ᶜ ∧
   (∀ ω∈L.lattice,∀ z∉L.lattice,f (z+ω)=f z) ∧
   (∀ z∈L.lattice,f z=f (L.ω₁/2))}
 zero_mem':=⟨aO,by simp,by simp⟩
 one_mem':=⟨aO,by simp,by simp⟩
 add_mem':=fun hf hg↦⟨hf.1.add hg.1,fun ω h z hz↦cj (·+·)
   (hf.2.1 ω h z hz) (hg.2.1 ω h z hz),fun z hz↦cj (·+·)
   (hf.2.2 z hz) (hg.2.2 z hz)⟩
 neg_mem':=fun hf↦⟨hf.1.neg,fun ω h z hz↦cA Neg.neg (hf.2.1 ω h z hz),
   fun z hz↦cA Neg.neg (hf.2.2 z hz)⟩
 mul_mem':=fun hf hg↦⟨hf.1.mul hg.1,fun ω h z hz↦cj (·*·)
   (hf.2.1 ω h z hz) (hg.2.1 ω h z hz),fun z hz↦cj (·*·)
   (hf.2.2 z hz) (hg.2.2 z hz)⟩
def ev (z:ℂ):Ring L →+* ℂ:=(Pi.evalRingHom _ z).comp (Ring L).subtype
lemma kw {a b:Ring L} (h:∀ z∉L.lattice,ev L z a=ev L z b):a=b:=by
 apply Sb
 funext z
 by_cases hz:z∈L.lattice
 · rw [a.property.2.2 z hz,b.property.2.2 z hz]
   exact h _ L.ω₁_div_two_notMem_lattice
 · exact h z hz
instance:NoZeroDivisors (Ring L) where
 eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab:=by
   have zero:∀ z∈(L.lattice:Se ℂ)ᶜ,a.val z*b.val z=0 :=
     fun z _↦cA (ev L z) hab
   rcases a.property.1.eq_zero_or_eq_zero_of_mul_eq_zero b.property.1 zero
     (v9 L).isPreconnected with h | h
   · exact Oi (kw L h)
   · exact On (kw L h)
instance:IsDomain (Ring L):=NoZeroDivisors.to_isDomain _
def xk9 (f:ℂ→ℂ) (ha:An ℂ f (L.lattice:Se ℂ)ᶜ)
   (hp:∀ ω∈L.lattice,∀ z∉L.lattice,f (z+ω)=f z):Ring L:=by
 classical
 let g:=fun z↦if z∈L.lattice then f (L.ω₁/2) else f z
 refine ⟨g,fun z hz↦(ha z hz).congr ?_,?_,?_⟩
 · filter_upwards [(isOpen_compl_coe_lattice L).mem_nhds hz] with w hw
   simp [g,show w∉L.lattice from hw]
 · intro ω hω z hz
   simpa [g,hz,qo L hz hω] using hp ω hω z hz
 · intro z hz
   simp [g,hz]
@[simp] theorem ofRegular_apply (f ha hp z) (hz:z∉L.lattice) :
   ev L z (xk9 L f ha hp)=f z:=by
 classical
 change (if z∈L.lattice then _ else _)=_
 simp [hz]
def diff (a:Ring L):Ring L:=xk9 L (di a.val)
 (fun z hz↦(a.property.1 z hz).deriv) (by
   intro ω hω z hz
   have same:(fun w↦a.val (w+ω)) =ᶠ[𝓝 z] a.val:=by
     filter_upwards [(isOpen_compl_coe_lattice L).mem_nhds hz] with w hw
     exact a.property.2.1 ω hω w hw
   have hd:=(a.property.1 _ (qo L hz hω)).differentiableAt.hasDerivAt
   have hc:=hd.comp z ((h5 z).add_const ω)
   simpa using ((hc.congr_of_eventuallyEq same.symm).deriv.symm))
lemma qi (a:Ring L) (z:ℂ) (hz:z∉L.lattice) :
   Ha (fun w↦ev L w a) (ev L z (diff L a)) z:=by
 classical
 change Ha a.val (if z∈L.lattice then _ else di a.val z) z
 rw [ig hz]
 exact (a.property.1 z hz).differentiableAt.hasDerivAt
instance:Dr (Ring L) where
 deriv:=Derivation.mk'
   (AddMonoidHom.toIntLinearMap
     { toFun:=diff L
       map_zero':=by
         apply kw L
         intro z hz
         exact (qi L 0 z hz).unique (h8 z 0)
       map_add':=by
         intro a b
         apply kw L
         intro z hz
         rw [m7]
         exact (qi L (a+b) z hz).unique ((qi L a z hz).add
           (qi L b z hz)) })
   (by
     intro a b
     apply kw L
     intro z hz
     change ev L z (diff L (a*b))=_
     simp only [s7,m7,ma]
     have h:=(qi L (a*b) z hz).unique
       ((qi L a z hz).mul (qi L b z hz))
     change ev L z (diff L (a*b))=ev L z (diff L a)*ev L z b +
       ev L z a*ev L z (diff L b) at h
     change ev L z (diff L (a*b))=ev L z a*ev L z (diff L b) +
       ev L z b*ev L z (diff L a)
     linear_combination h)
end Periodic
end G0
end
end
section
noncomputable section
namespace G0.Periodic
open Polynomial LSG.W0
open scoped Differential
variable (L:Pe)
def xf3:ℂ →+* Ring L where
 toFun a:=⟨fun _↦a,aO,by simp,by simp⟩
 map_zero':=rf
 map_one':=rf
 map_add' _ _:=rf
 map_mul' _ _:=rf
def wp:Ring L:=xk9 L L.weierstrassP
 L.analyticOnNhd_weierstrassP
 (fun ω hω z _↦L.weierstrassP_add_coe z ⟨ω,hω⟩)
def y9:Po ℂ →+* Ring L:=Pn (xf3 L) (wp L)
lemma xgp:Ij (y9 L):=by
 apply (injective_iff_map_eq_zero _).mpr
 intro p hp
 apply p.eq_zero_of_infinite_isRoot
 apply (xb5 L).mono
 rintro _ ⟨z,hz,rfl⟩
 have h:=cA (ev L z) hp
 change ev L z (p.eval₂ (xf3 L) (wp L))=ev L z 0 at h
 rw [hom_eval₂,m8] at h
 change p.eval₂ (RingHom.id ℂ) (ev L z (wp L))=0 at h
 have hw:ev L z (wp L)=L.weierstrassP z:=ofRegular_apply L _ _ _ z hz
 simpa [pI,hw] using h
abbrev xby:=FractionRing (Ring L)
instance:Ch (Ring L):=RingHom.charZero (ev L 0)
local instance:Dr (xby L):=ja (Ring L) (xby L)
local instance:Dt (Ring L) (xby L) :=
 xaw (Ring L) (xby L)
def slope (α:ℂ):Ring L:=-wp L - xf3 L α
lemma xh8 [hc7:AD0] (α:ℂ) :
   ¬ ∃ c:xby L,c′=Al _ _ (slope L α):=by
 apply xa8 L α (slope L α) (ev L) (qi L)
   (fun a↦a.property.2.1)
 · intro b hb
   by_contra! h
   exact hb (kw L h)
 · intro z hz
   simp only [slope,mb,mj]
   change -(ev L z (wp L)) - α=_
   rw [show ev L z (wp L)=L.weierstrassP z from ofRegular_apply L _ _ _ z hz]
lemma xcw {K:Type*} [Fe K] [Ch K]
   (ρ:Po ℂ →+* K) (inj:Ij ρ)
   (Q:Po (Po ℂ)) (irr:Ir Q) (hb:Q.natDegree≠0) :
   Sr (Q.map ρ):=by
 let F:=FractionRing (Po ℂ)
 let j:F →+* K:=IsFractionRing.lift inj
 have hj:j.comp (Al _ F)=ρ:=Ri (IsFractionRing.lift_algebraMap inj)
 have ir:=((irr.isPrimitive hb).irreducible_iff_irreducible_map_fraction_map (K:=F)).mp irr
 have sep:=ir.separable.map (f:=j)
 rw [Pp,hj] at sep
 exact sep.squarefree
lemma xfr {A K:Type*} [Cm A] [Fe K] [Ch K]
   [Ag A K] [Dr A] [Dr K] [Dt A K]
   (hι:Ij (Al A K))
   (x:Po ℂ →+* A) (hx:Ij x)
   (v:A) (hv:¬ ∃ c:K,c′=Al A K v)
   (Q:Po (Po ℂ)) (irr:Ir Q) (hb:Q.natDegree≠0) :
   (Q.map x).resultant (qj v (Q.map x)) Q.natDegree Q.natDegree≠0:=by
 let ρ:=(Al A K).comp x
 have inj:Ij ρ:=hι.comp hx
 have nd:=Pj (p:=Q) inj
 have nz:Q.map ρ≠0:=by
   intro h
   exact hb (by simpa [h] using nd.symm)
 have h:=xjg _ hv _ (xcw ρ inj Q irr hb) nz
 rw [nd] at h
 intro bad
 apply h
 have hm:=cA (Al A K) bad
 rw [← PI,xmy,Pp,m8] at hm
 exact hm
lemma xek [hc7:AD0] (α:ℂ) (Q:Po (Po ℂ))
   (irr:Ir Q) (hb:Q.natDegree≠0) :
   (Q.map (y9 L)).resultant (qj (slope L α) (Q.map (y9 L)))
     Q.natDegree Q.natDegree≠0 :=
 xfr (K:=xby L) (IF _ _)
   (y9 L) (xgp L) (slope L α) (xh8 L α) Q irr hb
end G0.Periodic
end
end
section
namespace G0
noncomputable section
open PowerSeries Finset
open WeierstrassCurve.Affine
variable {K:Type*} [Fe K] (W:Wa K)
def ys (d:ℕ) (r:W.CoordinateRing):Prop :=
 (Algebra.norm (Po K) r).degree≤d
lemma xie (d:ℕ):ys W d 0:=by
 have h:=Wr (W':=W) (0:Po K) (0:Po K)
 simpa [ys] using h.le.trans (show Ma (2 • (0:Po K).degree)
     (2 • (0:Po K).degree+3)≤(d:WithBot ℕ) by simp)
lemma xpr:ys W 0 1:=by simp [ys]
lemma xom {p q:W.CoordinateRing} {d:ℕ}
   (hp:ys W d p) (hq:ys W d q):ys W d (p+q):=by
 obtain ⟨a,b,rfl⟩:=Wt p
 obtain ⟨c,e,rfl⟩:=Wt q
 have comb:(a • (1:W.CoordinateRing)+b • Ws W Py) +
     (c • 1+e • Ws W Py) =
     (a+c) • 1+(b+e) • Ws W Py:=by
   rw [add_smul,add_smul]; abel
 rw [comb]
 simp only [ys,Wr,bx] at hp hq ⊢
 constructor
 · grw [b1]
   rcases le_total a.degree c.degree with h | h
   · simpa [mH h] using hq.1
   · simpa [mW h] using hp.1
 · grw [b1]
   rcases le_total b.degree e.degree with h | h
   · simpa [mH h] using hq.2
   · simpa [mW h] using hp.2
lemma xpt {p q:W.CoordinateRing} {a b:ℕ}
   (hp:ys W a p) (hq:ys W b q):ys W (a+b) (p*q):=by
 unfold ys at *
 rw [ma,Polynomial.degree_mul,c8]
 exact a1 hp hq
lemma xps {p:W.CoordinateRing} {d:ℕ} (hp:ys W d p) :
   ys W d (-p):=by
 obtain ⟨a,b,rfl⟩:=Wt p
 rw [neg_add,← neg_smul,← neg_smul]
 simpa only [ys,Wr,Polynomial.degree_neg] using hp
lemma xpu {m:ℕ} (A:Mt (Fi m) (Fi m) W.CoordinateRing) (d:Fi m→ℕ)
   (bound:∀ i j,ys W (d j) (A i j)):ys W (∑ i,d i) A.det:=by
 classical
 have terms (σ:Equiv.Perm (Fi m)) (s:Fn (Fi m)) :
     ys W (∑ j∈s,d j) (∏ j∈s,A (σ j) j):=by
   induction s using i7 with
   | empty => simpa using xpr W
   | insert j s hj ih => simpa [hj] using xpt W (bound (σ j) j) ih
 rw [My]
 apply sum_induction _ (fun z↦ys W (∑ i,d i) z) (fun _ _↦xom W) (xie W _)
 intro σ _
 rcases ue (Ev σ) with h | h
 · simpa [h] using terms σ ui
 · simpa [h] using xps W (terms σ ui)
set_option maxHeartbeats 1000000 in
lemma xej (f g:Po W.CoordinateRing) (m n a b:ℕ)
   (hf:∀ j,ys W a (f.coeff j)) (hg:∀ j,ys W b (g.coeff j)) :
   ys W (m*b+n*a) (f.resultant g m n):=by
 let d (j:Fi (m+n)):=Fd (m:=m) (n:=n) (motive:=fun _↦ℕ) (fun _ ↦
   b) (fun _↦a) j
 have sumd:∑ i,d i=m*b+n*a:=by simp [d,Fm]
 rw [← sumd,PH]
 apply xpu
 intro i j
 induction j using Fd with
 | left j =>
   simp only [PJ,Mp,d,FC]
   split <;> first | apply hg | apply xie
 | right j =>
   simp only [PJ,Mp,d,Fg]
   split <;> first | apply hf | apply xie
lemma xfc (φ:W.CoordinateRing →ₐ[K] K⟦X⟧)
   (u r:W.CoordinateRing) (hu:φ u=PS) (hr:r≠0) (n:ℕ)
   (ord:PS^n∣φ r):n≤(Algebra.norm (Po K) r).natDegree:=by
 classical
 let I:Ideal W.CoordinateRing:=Ia {r}
 have hI:I≠⊥:=Ideal.span_singleton_eq_bot.not.mpr hr
 let basis:=CoordinateRing.basis W
 let:MF K (W.CoordinateRing ⧸ I) :=
   Module.Finite.equiv (I.quotientEquivDirectSum K basis hI).symm
 let jets:W.CoordinateRing →ₗ[K] (Fi n→K) :=
   LinearMap.pi fun i:Fi n↦(Pr i).comp φ.toLinearMap
 have ker:I.restrictScalars K≤La jets:=by
   intro v hv
   obtain ⟨s,rfl⟩:=Ideal.mem_span_singleton.mp (show v∈I from hv)
   funext i
   change Pr i (φ (r*s))=0
   rw [ma]
   exact PX.mp (ord.mul_right _) i i.isLt
 let L:=(I.restrictScalars K).liftQ jets ker
 have surj:Function.Surjective L:=by
   intro a
   refine ⟨Submodule.Quotient.mk (∑ j:Fi n,Al K _ (a j)*u^j.val),?_⟩
   funext i
   change Pr i (φ _)=a i
   simp only [mM,ma,AlgHom.commutes,m3,hu,dL,
     pC,coeff_X_pow]
   simp [Fv,mul_ite]
 let E:=Submodule.Quotient.restrictScalarsEquiv K I
 have h:=LinearMap.finrank_le_finrank_of_surjective (f:=L.comp E.symm.toLinearMap)
   (surj.comp E.symm.surjective)
 rw [← finrank_quotient_span_eq_natDegree_norm basis hr]
 simpa [Mk,I] using h
lemma xdt [I2 K] (φ:W.CoordinateRing →ₐ[K] K⟦X⟧)
   (u:W.CoordinateRing) (hu:φ u=PS) (f g:Po W.CoordinateRing)
   (m n a b M:ℕ) (hf:f.natDegree≤ m) (hg:g.natDegree≤n)
   (cf:∀ j,ys W a (f.coeff j)) (cg:∀ j,ys W b (g.coeff j))
   (hne:f.resultant g m n≠0) (hm:M≤ m+n)
   (z:Fi M→K⟦X⟧) (e:Fi M→ℕ)
   (hz:Ij (fun i↦Ps (z i)))
   (h₁:∀ i,PS^e i∣(f.map φ.toRingHom).eval (z i))
   (h₂:∀ i,PS^e i∣(g.map φ.toRingHom).eval (z i)) :
   ∑ i,e i≤ m*b+n*a:=by
 have ord:=xfs _ _ m n M hm (pD.trans hf)
     (pD.trans hg) z e hz h₁ h₂
 rw [PI] at ord
 have first:=xfc W φ u _ hu hne _ ord
 exact first.trans (Polynomial.natDegree_le_of_degree_le (xej W f g m n a b
     cf cg))
lemma xel [I2 K] (φ:W.CoordinateRing →ₐ[K] K⟦X⟧)
   (u:W.CoordinateRing) (hu:φ u=PS) (f g:Po W.CoordinateRing)
   (a b M:ℕ) (hf:f.natDegree≤b) (hg:g.natDegree≤b)
   (cf:∀ j,ys W (2*a) (f.coeff j))
   (cg:∀ j,ys W (2*a+2) (g.coeff j)) (hne:f.resultant g b b≠0)
   (z:Fi M→K⟦X⟧) (l:Fi M→ℕ) (s:Fi M→K⟦X⟧)
   (hz:Ij (fun i↦Ps (z i)))
   (special:(f.map φ.toRingHom).map Ps≠0)
   (hit:∀ i,PS^l i∣(f.map φ.toRingHom).eval (z i))
   (chain:∀ i,(g.map φ.toRingHom).eval (z i) =
     Pd _ ((f.map φ.toRingHom).eval (z i))*s i) :
   ∑ i,l i≤4*a*b+2*b+Mi M b:=by
 classical
 let P:=(f.map φ.toRingHom).map Ps
 have hP:P≠0:=special
 let c:=fun i↦Ps (z i)
 have hb:P.natDegree≤b:=pD.trans
     (pD.trans hf)
 have meets (i) (pos:0<l i):P.eval (c i)=0:=by
   rw [show P.eval (c i)=Ps ((f.map φ.toRingHom).eval (z i)) by
     simp [P,c,PA,Polynomial.eval₂_at_apply]]
   simpa using PX.mp (hit i) 0 pos
 let Z:=ui.filter fun i:Fi M↦0<l i
 have sub:Z.image c⊆P.roots.toFinset:=by
   intro v hv
   obtain ⟨i,hi,rfl⟩:=mT.mp hv
   simpa [aY hP] using meets i (mi.mp hi).2
 have cnt:=(cC sub).trans (Mc _)
 rw [dD _ hz] at cnt
 have size:Fy ↥Z≤b+b:=by
   rw [fy]
   exact (cnt.trans (P.card_roots'.trans hb)).trans (by omega)
 let E:=(Fintype.equivFin ↥Z).symm
 let idx:=fun i↦(E i).val
 let e:=fun i↦l i - 1
 have bound:=xdt W φ u hu f g b b (2*a) (2*a+2) _ hf hg cf cg hne size
     (z ∘ idx) (e ∘ idx) (hz.comp (St.comp E.injective))
     (fun i↦(pow_dvd_pow PS (sA _ _)).trans (hit (idx i))) (by
       intro i
       change PS^(l (idx i) - 1)∣ _
       simp only [cH,chain]
       apply Dm
       apply derivative_contact
       have hp:=(mi.mp (E i).property).2
       convert hit (idx i) using 1
       simp [idx,sY (show 1≤l (E i).val from hp)])
 have eq:∑ i,(e ∘ idx) i=∑ i,e i:=by
   calc
     _=∑ i:↥Z,e i.val:=E.sum_comp _
     _=∑ i∈Z,e i:=sum_attach Z e
     _=∑ i,e i:=sum_subset (bo _) (by
       intro i _ hi; have hh:l i=0:=by simpa [Z] using hi
       simp [e,hh])
 rw [eq] at bound
 apply xaz M a b c hz P special hb l e meets (fun _↦lr)
 convert bound using 1
 ring
end
end G0
end
section
namespace G0
namespace E0
open Polynomial Periodic LSG.W0
open scoped Differential
variable (L:Pe)
def xkc:Wa ℂ:=⟨0,0,0,-L.g₂/4,-L.g₃/4⟩
abbrev R:=(xkc L).CoordinateRing
abbrev coord:Po ℂ →+* R L:=AdjoinRoot.of _
def yp:R L:=AdjoinRoot.root (xkc L).polynomial
def xd3:Periodic.Ring L:=diff L (wp L)*xf3 L (1/2)
lemma xp3 (z:ℂ) (hz:z∉L.lattice):ev L z (wp L)=L.weierstrassP z :=
 ofRegular_apply L _ _ _ _ hz
lemma xiz (z:ℂ) (hz:z∉L.lattice) :
   ev L z (xd3 L)=L.derivWeierstrassP z*(1/2):=by
 rw [xd3,ma]
 congr 1
 have:=(qi L (wp L) z hz).congr_of_eventuallyEq
   (eD ((x3 L).mem_nhds hz)
     (fun w hw => (xp3 L w hw).symm))
 exact this.unique (za L hz)
@[simp] theorem horizontal_val (p:Po ℂ) (z:ℂ) (hz:z∉L.lattice) :
   ev L z (y9 L p)=p.eval (L.weierstrassP z):=by
 change ev L z (p.eval₂ (xf3 L) (wp L))=_
 rw [hom_eval₂,xp3 L z hz]
 rfl
lemma xag:(xkc L).polynomial.eval₂ (y9 L) (xd3 L)=0:=by
 apply kw L
 intro z hz
 simp only [WC,eval₂_sub,eval₂_add,PY,PW,eval₂_X,
   PF,mb,m7,m3,ma,m8,horizontal_val _ _ _ hz,xiz _ _ hz,
   eval_X,eval_C,xkc]
 simp only [eval₂_zero,m8] at *
 linear_combination (L.derivWeierstrassP_sq z hz)/4
def xdb:R L →+* Periodic.Ring L :=
 AdjoinRoot.lift (y9 L) (xd3 L) (xag L)
lemma xev (p:Po ℂ):xdb L (coord L p)=y9 L p :=
 AdjoinRoot.lift_of (xag L)
lemma xg8:xdb L (yp L)=xd3 L :=
 AdjoinRoot.lift_root (xag L)
lemma xlq (p:Po ℂ) :
   diff L (y9 L p)=2*xd3 L*y9 L p.derivative:=by
 apply kw L
 intro z hz
 have h₁:=(qi L (y9 L p) z hz).congr_of_eventuallyEq
   (eD ((x3 L).mem_nhds hz)
     (fun w hw => (horizontal_val L p w hw).symm))
 have h₂:=(p.hasDerivAt (L.weierstrassP z)).comp z (za L hz)
 rw [h₁.unique h₂,ma,ma,mN,xiz L z hz,horizontal_val L _ z hz]
 ring
def vj (Q:Po (Po ℂ)) (α:ℂ) (i:ℕ):R L :=
 2*yp L*coord L (Q.coeff i).derivative +
   coord L (-Py-Pl α)*(coord L (Q.coeff (i+1))*(i+1:ℕ))
def leaf (Q:Po (Po ℂ)) (α:ℂ):Po (R L) :=
 ∑ i∈ra (Q.natDegree+1),py i (vj L Q α i)
lemma xf9 (Q:Po (Po ℂ)) (α:ℂ) (i:ℕ) :
   (leaf L Q α).coeff i=vj L Q α i:=by
 classical
 simp only [leaf,PN,P3,Finset.sum_ite_eq',mr]
 by_cases hi:i<Q.natDegree+1
 · simp [hi]
 · have hz:=Q.coeff_eq_zero_of_natDegree_lt (show Q.natDegree< i by omega)
   have hz':=Q.coeff_eq_zero_of_natDegree_lt (show Q.natDegree< i+1 by omega)
   simp [hi,vj,hz,hz']
lemma xku (Q:Po (Po ℂ)) (α:ℂ) :
   (leaf L Q α).map (xdb L)=qj (slope L α) (Q.map (y9 L)):=by
 apply PL
 intro i
 simp only [coeff_map,xf9,wo,vj,m7,ma,aw,
   mN,xev,xg8]
 change _=diff L (y9 L _)+_
 rw [xlq]
 simp [Periodic.slope,y9]
lemma xep [hc7:AD0] (α:ℂ) (Q:Po (Po ℂ))
   (irr:Ir Q) (hb:Q.natDegree≠0) :
   (Q.map (coord L)).resultant (leaf L Q α) Q.natDegree Q.natDegree≠0:=by
 intro h
 have H:=cA (xdb L) h
 have id:(xdb L).comp (coord L)=y9 L:=Ri (xev L)
 rw [← PI,Pp,id,xku,m8] at H
 exact xek L α Q irr hb H
lemma xid (Q:Po (Po ℂ)) (irr:Ir Q)
   (hb:Q.natDegree≠0) (x:ℂ):Q.map (evalRingHom x)≠0:=by
 intro h
 apply not_isUnit_X_sub_C x ((irr.isPrimitive hb) (Py-Pl x) _)
 apply (C_dvd_iff_dvd_coeff _ _).mpr
 intro i
 apply dvd_iff_isRoot.mpr
 have:=cA (fun q:Po ℂ => q.coeff i) h
 simpa [pI] using this
lemma xmn (p:Po ℂ) (a:ℕ) (hp:p.natDegree≤a) :
   ys (xkc L) (2*a) (coord L p):=by
 have eqn:coord L p=p • (1:R L)+(0:Po ℂ) • yp L:=by
   rw [zero_smul,a2,Ae,m5]; rfl
 rw [eqn]
 unfold ys
 rw [show yp L=Ws (xkc L) Py from rf,
   Wr]
 simp only [degree_zero,two_nsmul,WithBot.bot_add,WithBot.add_bot,max_bot_right,tw,
     c8]
 exact a1 (P9 hp) (P9 hp)
lemma xmv (p:Po ℂ) (a:ℕ) (hp:p.natDegree≤a) :
   ys (xkc L) (2*a+3) (coord L p*yp L):=by
 have eqn:coord L p*yp L=(0:Po ℂ) • (1:R L)+p • yp L:=by
   rw [zero_smul,ze,Ae]; rfl
 rw [eqn]
 unfold ys
 rw [show yp L=Ws (xkc L) Py from rf,
   Wr]
 simp only [degree_zero,two_nsmul,WithBot.bot_add,max_bot_left,tw,c8,cN]
 exact a1 (a1 (P9 hp) (P9 hp)) lr
lemma xph (Q:Po (Po ℂ)) (α:ℂ) (a i:ℕ)
   (ha:∀ j,(Q.coeff j).natDegree≤a) :
   ys (xkc L) (2*a+2) ((leaf L Q α).coeff i):=by
 rw [xf9,vj]
 apply xom
 · let p:=Q.coeff i
   by_cases hp:p.natDegree=0
   · have hconst:=PV hp
     change ys _ _ (2*yp L*coord L p.derivative)
     rw [hconst,derivative_C,m8,Mu]
     exact xie _ _
   · have hp':p.derivative.natDegree≤a-1:=(natDegree_derivative_le p).trans
         (Nat.sub_le_sub_right (ha i) 1)
     have hb:((2:Po ℂ)*p.derivative).natDegree≤a-1:=by
       apply PQ.trans
       simpa using hp'
     have h:=xmv L _ _ hb
     have hdeg:2*(a-1)+3≤2*a+2:=by have:=ha i; change p.natDegree≤a at this; omega
     change ys _ _ (2*yp L*coord L p.derivative)
     rw [show 2*yp L*coord L p.derivative =
         coord L ((2:Po ℂ)*p.derivative)*yp L by rw [ma,mN]; ring]
     exact h.trans (by exact_mod_cast hdeg)
 · let b:Po ℂ:=-Py-Pl α
   have hb:b.natDegree≤1:=(natDegree_sub_le _ _).trans (by simp)
   have hi:((i+1:ℕ):Po ℂ).natDegree≤0:=by rw [natDegree_natCast]
   have hd:=(PQ (p:=b) (q:=(Q.coeff (i+1))*((i+1:ℕ):Po ℂ))).trans
     (a1 hb ((PQ.trans (a1 (ha _) hi))))
   have bound:=xmn L (b*((Q.coeff (i+1))*((i+1:ℕ):Po ℂ))) (a+1) (by omega)
   simpa [b,ma,mX] using bound
end E0
end G0
end
section
namespace G0
open Finset PowerSeries NumberField
noncomputable section
def hexKernelCoeff (n:ℕ):ℕ:=if 3∣n then (n/3).centralBinom else 0
def xpk {K:Type*} [Fe K] [Ch K] (row:ℤ) (sign x y h:K):K⟦X⟧ :=
 bz fun t↦match t with
   | 0 => -2*((row:K)+1/3)*x
   | n+1 => sign*(y*hexKernelCoeff n +
       h*(if n=0 then 0 else (hexKernelCoeff (n-1):K)))/(n+1)
abbrev xob {K:Type*} [Fe K] [Ch K] (row:ℤ) (sign x y:K):K⟦X⟧ :=
 xpk row sign x y 1
def xpj {K:Type*} [Fe K] [Ch K] (row:ℤ) (sign x y:K) (i j t:ℕ):K :=
 Pr t (PS^i*(xob row sign x y)^j)
lemma xjj (t:ℕ) (a e:ℕ→ℂ) (W B δ:ℝ) (hW:0≤W) (hB:0≤B)
   (hd:0≤δ) (ha:∀ l≤t,‖a l‖≤16^t*W*(1/8:ℝ)^l)
   (he:∀ l≤t,‖e l‖≤4^l*B*δ) :
   ‖∑ l∈ra (t+1),a l*e l‖≤(8/7)*64^t*W*B*δ:=by
 have series:=geom_sum_mul ((1/8):ℝ) (t+1)
 have total:∑ l∈ra (t+1),(1/8:ℝ)^l≤8/7:=by
   linarith [pw (by norm_num:0≤(1/8:ℝ)) (t+1)]
 apply (n6 _ _).trans
 calc
   _≤∑ l∈ra (t+1),(64^t*W*B*δ)*(1/8:ℝ)^l:=by
     apply sm; intro l hl
     have lt:=lf (mr.mp hl)
     rw [n0]
     have u:=(he l lt).trans (mg
       (mg (pl (by norm_num:(1:ℝ)≤4) lt) hB) hd)
     apply (m0 (ha l lt) u (nm _) (by positivity)).trans_eq
     rw [show (64:ℝ)^t=16^t*4^t by rw [← mw]; norm_num]; ring
   _≤_:=by rw [← m2]; nlinarith [me total
                 (show 0≤(64:ℝ)^t*W*B*δ by positivity)]
end
end G0
end
section
namespace G0
open Finset PowerSeries NumberField
noncomputable section
def jetDen (b t:ℕ):=3^b*∏ j:Fi b,(Ic 1 (t/(j.val+1))).lcm id
lemma xlg (b t:ℕ) :
   jetDen (b+1) t=jetDen b t*(3*(Ic 1 (t/(b+1))).lcm id):=by
 unfold jetDen
 rw [Fin.prod_univ_castSucc,pc]
 simp only [Fin.val_castSucc,Fin.val_last]; ring
lemma xo1 {j b:ℕ} (h:j≤b) (t:ℕ):jetDen j t∣jetDen b t:=by
 induction b,h using dG with
 | base => rfl
 | succ k _ ih => exact ih.trans (by rw [xlg]; exact d7 _ _)
lemma xoz (b t:ℕ):0<jetDen b t:=by
 induction b with
 | zero => simp [jetDen]
 | succ b ih =>
   rw [xlg]
   apply Nat.mul_pos ih (Nat.mul_pos (by decide) _)
   apply pz
   simp [lY]
variable {K:Type*} [Fe K] [Nb K]
lemma xgb (v:Nu K) (n:ℕ):v (n:K)≤1 :=
 (show Ih (v ·) from Ni v).apply_natCast_le_one
lemma wa (v:Nu K) (n:ℤ):v (n:K)≤1 :=
 (show Ih (v ·) from Ni v).apply_intCast_le_one
lemma xnr (v:Nu K) (f:K⟦X⟧) (A:ℝ) (hA:1≤A)
   (boundCoeff:∀ l,v (((3*Ma 1 l:ℕ):K)*Pr l f)≤A)
   (j b q t:ℕ) (hj:j≤b) (hq:q≤t) :
   v ((jetDen b t:K)*Pr q (f^j))≤A^b:=by
 classical
 have hA₀:=zo.trans hA
 rw [show f^j=∏ _a:Fi j,f by simp,coeff_prod,m2]
 apply wb _ _ _ _ (pw hA₀ _)
 intro l hl
 let d (a:Fi j):=3*Ma 1 (l a)
 have ht:∑ a:Fi j,l a≤t :=(mem_finsuppAntidiag.mp hl).1.le.trans hq
 obtain ⟨c,hc⟩:=(xiy (fun a↦l a) d ht (fun _↦dvd_refl _)).trans
   (xo1 hj t)
 have eq:(jetDen b t:K)*(∏ a:Fi j,Pr (l a) f) =
     (c:K)*∏ a:Fi j,(d a:K)*Pr (l a) f:=by
   rw [hc,c7,bI,pd]; ring
 rw [eq,ma,map_prod]
 have bound:=p3 (s:=ui) (fun (a:Fi j) _ ↦
   No v.val ((d a:K)*Pr (l a) f))
   (fun a _↦boundCoeff (l a))
 simp only [p7,c4,Fp] at bound
 exact ((m0 (xgb v c) bound (p4 fun a _↦No v.val _) zo
   ).trans_eq (oe _)).trans (pl hA hj)
lemma w3 {ι κ:Type*} [Ft ι] [Ft κ]
   (raw:ι→K) (param:κ→K) (D b:ℕ) (C:ℝ) (hD:0<D) (hC:1≤C)
   (arch:∀ (v:Nm K) i,v (raw i)≤C*(⨆ k,v (xt param k))^b)
   (finite:∀ (v:Nu K) i,v ((D:K)*raw i)≤(⨆ k,v (xt param k))^b) :
   xm raw≤l0 D+l0 C+b*xm param:=by
 classical
 let a (v:As K ℝ):=⨆ k,v (xt param k)
 let u (v:As K ℝ):=⨆ k,v (xt raw k)
 let n:=Mo ℚ K
 have hn:(0:ℝ)<n:=c3.mpr Mf
 have hd:(D:K)≠0:=cz.mpr hD.ne'
 have hc₀:=zl.trans_le hC
 have arch' (v:Nm K):u v.val≤C*(a v.val)^b:=by
   apply cS; intro i
   cases i with
   | none =>
     simpa [a,xt,InfinitePlace.coe_apply] using om hC
       (oo (yd v.val param) (n:=b))
   | some i => exact arch v i
 have finite' (v:Nu K):v (D:K)*u v.val≤(a v.val)^b:=by
   obtain ⟨i,hi⟩:=ec (f:=fun k↦v (xt raw k))
   change v _*(⨆ k,v (xt raw k))≤_
   rw [← hi]
   cases i with
   | none =>
     simpa [a,xt,Nt] using (xgb v D).trans
       (oo (yd v.val param) (n:=b))
   | some i => simpa [a,xt,ma,Nt] using finite v i
 have hu:Hs (fun v:Nu K↦u v.val) :=
   yy raw
 have ha:Hs (fun v:Nu K↦a v.val) :=
   yy param
 have hdv:=Nl hd
 have hf:(∏ᶠ v:Nu K,v (D:K))*(∏ᶠ v:Nu K,u v.val) ≤
     (∏ᶠ v:Nu K,a v.val)^b:=by
   rw [← fm hdv hu,fw ha]
   apply fe (hdv.mul hu) (fun v↦mo (No v.val _)
     (x8 v.val raw)) _ finite'
   exact ha.pow b
 have hi:(∏ v:Nm K,(u v.val)^v.mult) ≤
     C^n*(∏ v:Nm K,(a v.val)^v.mult)^b:=by
   calc
     _≤∏ v:Nm K,(C*(a v.val)^b)^v.mult :=
       p3 (fun v _↦pw (x8 v.val raw) _)
         (fun v _↦po (x8 v.val raw) (arch' v) _)
     _=_:=by simp_rw [mw,pow_right_comm (a _ ) b]; rw [pd,
                      pq,Nn,p8]
 have pf:=Np hd
 have dinf (v:Nm K):v (D:K)=D:=by
   rw [← Nr,aw,nC]
 simp_rw [dinf] at pf
 rw [pq,Nn] at pf
 have mulbd:zv raw≤(D:ℝ)^n*C^n*(zv param)^b:=by
   rw [wn,wn,mw]
   change (∏ v:Nm K,(u v.val)^v.mult)*(∏ᶠ v:Nu K,u v.val) ≤
     (D:ℝ)^n*C^n*((∏ v:Nm K,(a v.val)^v.mult)^b*(∏ᶠ v:Nu K,a v.val)^b)
   calc
     _=(D:ℝ)^n*((∏ v:Nm K,(u v.val)^v.mult) *
         ((∏ᶠ v:Nu K,v (D:K))*(∏ᶠ v:Nu K,u v.val))):=by
           have h:=cA (fun z:ℝ↦z*(∏ v:Nm K,(u v.val)^v.mult) *
               (∏ᶠ v:Nu K,u v.val)) pf
           simp only [oe] at h
           simpa only [m1,mZ,mc,n] using h.symm
     _≤_:=by
       apply (me (m0 hi hf
         (mo (fp fun v↦No v.val _)
           (fp fun v↦x8 v.val raw))
         (mo (pw hc₀.le _) (pw (p4 fun v _ ↦
           pw (x8 v.val param) _) _))) (by positivity)).trans_eq
       ring
 have logs:=l5 (vy raw) mulbd
 rw [ll (by positivity) (p5 (vy param) b).ne',
     ll (by positivity) (p5 hc₀ n).ne',l2,l2,
         l2] at logs
 change l0 (zv raw)/n≤_+_+_*(l0 (zv param)/n)
 rw [df hn]
 refine logs.trans_eq ?_
 field_simp
lemma xo0 (b t:ℕ)
   (rs:∀ n:ℕ,l0 ((Ic 1 n).lcm id:ℕ)≤(3:ℝ)*n) :
   l0 (jetDen b t)≤b*l0 3+3*t*(1+l0 b):=by
 have positive (n:ℕ):(0:ℝ)<((Ic 1 n).lcm id:ℕ):=by
   exact_mod_cast pz (by simp [lY])
 have denom (j:Fi b):l0 ((Ic 1 (t/(j.val+1))).lcm id:ℕ) ≤
     (3*t)*((j.val:ℝ)+1)⁻¹:=by
   apply (rs _).trans
   convert me (Nat.cast_div_le (α:=ℝ) (m:=t) (n:=j.val+1)) (by norm_num :
     (0:ℝ)≤3) using 1
   push_cast; rw [dq]; ring
 have harmonic':∑ j:Fi b,((j.val:ℝ)+1)⁻¹≤1+l0 b:=by
   rw [Fu (fun j:ℕ↦((j:ℝ)+1)⁻¹)]
   simpa [harmonic] using harmonic_le_one_add_log b
 simp only [jetDen,c7,Nat.cast_pow,bI,cN]
 rw [ll (by positivity) (pv (fun _ _↦positive _)).ne',l2,
   lC (fun _ _↦(positive _).ne')]
 apply aW
 apply (sm (fun j _↦denom j)).trans
 rw [← m2]
 exact me harmonic' (by positivity)
end
end G0
end
section
namespace G0
open PowerSeries Finset
noncomputable section
variable {K:Type*} [Fe K] [Ch K]
lemma xd7 {f g:K⟦X⟧}
   (h:Pd _ f=Pd _ g) (h0:Pr 0 f=Pr 0 g):f=g:=by
 ext n
 cases n with
 | zero => exact h0
 | succ n =>
   have he:=cA (Pr (R:=K) n) h
   simp only [Pv] at he
   exact mQ (by exact_mod_cast Nat.succ_ne_zero n) he
lemma xh9 (S V:ℂ⟦X⟧) (W:ℝ) (hW:0≤W)
   (hS:∀ n,‖Pr n S‖≤16^n*W)
   (mass:∀ n,∑ k∈ra (n+1),‖Pr k V‖/16^k≤1/8) (l t:ℕ) :
   ‖Pr t (S*V^l)‖≤16^t*W*(1/8:ℝ)^l:=by
 induction l generalizing t with
 | zero => simpa using hS t
 | succ l ih =>
   rw [pc,mc (V^l) V,← m1,mul_right_comm S V (V^l),mc _ V,
     P2,Fs]
   apply (n6 _ _).trans
   calc
     _≤∑ k∈ra (t+1),(16^t*W*(1/8:ℝ)^l)*(‖Pr k V‖/16^k):=by
       apply sm; intro k hk
       have le:k≤t:=by simpa using hk
       rw [n0]
       apply (me (ih (t-k)) (nm _)).trans_eq
       rw [show (16:ℝ)^t=16^(t-k)*16^k by rw [← pa,sY le]]
       field_simp
     _≤_:=by
       rw [← m2,pc]
       apply (me (mass t) (by positivity)).trans_eq
       ring
lemma xj4 {K:Type*} [Fe K] (S V F:K⟦X⟧)
   (h0:Pr 0 V=0) (t:ℕ) :
   Pr t (S*Pu V F) =
     ∑ l∈ra (t+1),Pr t (S*V^l)*Pr l F:=by
 have const0:Ps V=0:=by simpa only [PC] using h0
 have hV:=pH const0
 have trunc (n:ℕ) (hn:n≤t):Pr n (Pu V F) =
     ∑ l∈ra (t+1),Pr l F*Pr n (V^l):=by
   rw [coeff_subst' hV]; simp only [s7]
   apply finsum_eq_sum_of_support_subset
   intro l hl
   change l∈ra (t+1)
   by_contra outside
   have hlt:n<l:=by simp at outside; omega
   have hz:=PX.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr const0) l) n hlt
   exact hl (by simp [hz])
 rw [P2,Fs]
 calc
   _=∑ q∈ra (t+1),∑ l∈ra (t+1),
       Pr q S*(Pr l F*Pr (t-q) (V^l)):=by
     apply s9 rf; intro q _
     rw [trunc _ (sA _ _),m2]
   _=_:=by
     rw [sum_comm]
     apply s9 rf; intro l _
     rw [P2,Fs,sV]
     apply s9 rf; intros; ring
lemma xhe {K:Type*} [Fe K] (S V:K⟦X⟧) (h0:Pr 0 V=0) (t:ℕ) :
   Pr t (S*V^t)=Pr 0 S*(Pr 1 V)^t:=by
 obtain ⟨U,hU⟩:=X_dvd_iff.mpr (show Ps V=0 by
   simpa only [PC] using h0)
 rw [hU,mw,show S*(PS^t*U^t)=PS^t*(S*U^t) by ring,coeff_X_pow_mul',
   i2 lr,Nat.sub_self,pX,PC]
 simp
lemma xkj {S:ℂ⟦X⟧} {f:ℂ→ℂ} {z:ℂ} {R W:ℝ}
   (hW:0≤W) (analytic:Df ℂ f (b0 z 1)) (node:‖z‖+1≤R)
   (bound:∀ w:ℂ,‖w‖≤R→‖f w‖≤W)
   (taylor:∀ n,Pr n S=ie n f z/(n.factorial:ℂ)) (n:ℕ) :
   ‖Pr n S‖≤16^n*W:=by
 rw [taylor]
 exact (kf n analytic node bound).trans
   (l9 hW (oo (by norm_num)))
end
end G0
end
section
namespace G0
open Finset PowerSeries
noncomputable section
def jetMass (R:ℝ) (n:ℕ) (F:ℂ⟦X⟧):=∑ i∈ra n,‖Pr i F‖/R^i
lemma zn {R:ℝ} (hR:0≤R) (n:ℕ) (F:ℂ⟦X⟧):0≤jetMass R n F :=
 sv fun _ _↦dg (nm _) (pw hR _)
lemma vg {R:ℝ} (hR:0<R) (n:ℕ) (F G:ℂ⟦X⟧) :
   jetMass R n (F*G)≤jetMass R n F*jetMass R n G:=by
 let w (F:ℂ⟦X⟧) (i:ℕ):=‖Pr i F‖/R^i
 change (∑ i∈ra n,w (F*G) i)≤_
 calc
   _≤∑ i∈ra n,∑ k∈ra (i+1),w F k*w G (i-k):=by
     apply sm; intro i _
     unfold w
     rw [P2,Fs]
     apply (dd (n6 _ _) (pw hR.le i)).trans_eq
     rw [sy]
     apply s9 rf; intro k hk
     rw [n0,← mul_div_mul_comm,← pa,bE (by simpa using hk:k≤ i)]
   _=∑ i∈ra n,∑ k∈ra (n-i),w F i*w G k:=by
     simpa using sum_range_diag_flip n (fun k l↦w F k*w G l)
   _≤∑ i∈ra n,∑ k∈ra n,w F i*w G k:=by
     apply sm; intro i _
     apply aU (range_mono (sA _ _))
     intros; dsimp [w]; positivity
   _=_:=by simp only [jetMass,w,← m2,← sV]
lemma w1 {R:ℝ} (hR:0<R) (n:ℕ) (F G:ℂ⟦X⟧) :
   jetMass R n (F+G)≤jetMass R n F+jetMass R n G:=by
 unfold jetMass
 rw [← sw]
 apply sm; intro i _
 rw [m7,← add_div]
 exact dd (n3 _ _) (pw hR.le _)
lemma q3 (R:ℝ) (n:ℕ) (c:ℂ) (F:ℂ⟦X⟧) :
   jetMass R n (Pw c*F)=‖c‖*jetMass R n F:=by
 simp only [jetMass,pC,n0,my,m2]
lemma xfz (R:ℝ) (n:ℕ) (c:ℂ) :
   jetMass R n (Pw c)≤‖c‖:=by
 cases n with
 | zero => simp [jetMass]
 | succ n => simp [jetMass,coeff_C,sP]
lemma xbs (R:ℝ) (n:ℕ) (F:ℂ⟦X⟧) :
   jetMass R (n+1) (PS*F)=jetMass R n F/R:=by
 simp [jetMass,sP,pX,pc,← sy,
   d9]
lemma xnq {R:ℝ} (hR:0<R) (n:ℕ) :
   jetMass R n (PS^2)≤1/R^2:=by
 cases n with
 | zero => simp only [jetMass,r5,coeff_X_pow,sU,oi,iv]; positivity
 | succ n =>
   rw [p6,xbs]
   cases n with
   | zero => simp only [jetMass,r5,sU,zero_div,oi,iv]; positivity
   | succ n =>
     rw [show (PS:ℂ⟦X⟧)=PS* Pw 1 by simp,xbs]
     have h:=xfz R n 1
     simp only [norm_one] at h
     rw [← d9,← p6]
     exact dd h (by positivity)
lemma xkh {R:ℝ} (hR:0<R) (n:ℕ) (F G:ℂ⟦X⟧)
   (hF:Ps F=0) :
   jetMass R (n+1) (F*G)≤jetMass R (n+1) F*jetMass R n G:=by
 obtain ⟨U,rfl⟩:=X_dvd_iff.mpr hF
 rw [m1,xbs,xbs]
 exact (dd (vg hR n U G) hR.le).trans_eq (by ring)
lemma xh7 (T:ℂ⟦X⟧) (hz:Ps T=0)
   (eqn:T*(1 - T)*(1 - 2*T)=PS^2) (n:ℕ):jetMass 4 n T≤1/8:=by
 induction n with
 | zero => norm_num [jetMass]
 | succ n ih =>
   have rep:T=PS^2+T*(Pw 3*T+Pw (-2)*T^2):=by
     simp only [mj,mN]
     linear_combination eqn
   have ln:=zn (by norm_num:(0:ℝ)≤4) n T
   have upper:jetMass 4 n (Pw 3*T+Pw (-2)*T^2)≤3*(1/8)+2*(1/8)^2:=by
     apply (w1 (by norm_num) _ _ _).trans
     rw [q3,q3,p6]
     norm_num
     have hh:=(vg (by norm_num:(0:ℝ)<4) n T T).trans (m0 ih ih ln (by
         norm_num))
     linarith
   have h:=w1 (by norm_num:(0:ℝ)<4) (n+1) (PS^2) (T*(Pw 3*T+Pw (-2)*T^2))
   rw [← rep] at h
   have hp:=(xkh (by norm_num:(0:ℝ)<4) n T _ hz).trans
     (me upper (zn (by norm_num) _ _))
   linarith [xnq (by norm_num:(0:ℝ)<4) (n+1)]
def ko:ℤ⟦X⟧:=PS*(1-PS)*(1-2*PS)
lemma jz:Pr 1 ko=1:=by
 rw [ko,m1,pX 0,PC]; simp
def x9:ℤ⟦X⟧ :=
 Pu (PS^2:ℤ⟦X⟧) (ko.substInvOfIsUnit (jz ▸ iU))
def x6:ℤ⟦X⟧:=1-2*x9
def w8:ℤ⟦X⟧:=1-6*x9+6*x9^2
def zy:ℤ⟦X⟧:=w8.invOfUnit 1
lemma wh:Ps x9=0:=by
 simp [x9,constantCoeff_subst_X_pow (by decide:2≠0)]
lemma wy:x9*(1-x9)*(1-2*x9)=PS^2:=by
 let Q:=ko.substInvOfIsUnit (jz ▸ iU)
 have hQ:HasSubst Q:=HasSubst.substInvOfIsUnit ..
 have h:=subst_substInvOfIsUnit_right ko (by simp [ko]) (jz
     ▸ iU)
 change Pu Q ko=PS at h
 rw [ko,← Pb hQ,ma,ma,mb,mb,m6,ma,mN,
   Pb,subst_X hQ] at h
 have hh:=cA (Pt (R:=ℤ) (HasSubst.X_pow (by decide:2≠0)
   (R:=ℤ))) h
 rw [ma,ma,mb,mb,m6,ma,mN,Pb,
     subst_X (HasSubst.X_pow (by decide:2≠0))] at hh
 exact hh
lemma jm:w8*zy=1:=by
 apply mul_invOfUnit
 simp [w8,wh]
def xw {K:Type*} [Fe K] [Ch K] (row:ℤ) (x y:K):K⟦X⟧ :=
 bz fun t↦match t with
   | 0 => -2*(row:K)*x
   | n+1 => -((Pr n (x6*zy):ℤ)+y*(Pr n zy:ℤ))/(n+1)
def zj {K:Type*} [Fe K] [Ch K] (row:ℤ) (x y:K) (i j t:ℕ):K :=
 Pr t ((x6.map (cR K))^i*(xw row x y)^j)
lemma qw {K:Type*} [Fe K] [Ch K] (row:ℤ) (x y:K) :
   Pd _ (xw row x y) =
     -((x6.map (cR K)+Pw y)*zy.map (cR K)):=by
 ext n
 rw [Pv,mj,a6,m7,pC,← ma,Pf,Pf]
 simp only [xw,coeff_mk,cZ]
 field_simp
lemma vn (n:ℕ) :
   jetMass 4 n (x6.map (cR ℂ))≤5/4∧jetMass 4 n (zy.map (cR ℂ))≤32/5:=by
 have z:Ps (x9.map (cR ℂ))=0:=by
   rw [← Pc,Pf,Pc,
       wh,m8]
 have cubic:=cA (P1 (cR ℂ)) wy
 simp only [ma,m6,mb,mN,m3,map_X] at cubic
 have ht:=xh7 (x9.map (cR ℂ)) z cubic n
 have eqX:(x6.map (cR ℂ))=Pw 1+Pw (-2)*(x9.map (cR ℂ)):=by
   simp only [x6,mb,ma,m6,mj,mN]; ring
 have boundX:=w1 (by norm_num:(0:ℝ)<4) n (Pw 1) (Pw (-2)*(x9.map (cR ℂ)))
 rw [← eqX,q3] at boundX
 have c1:=xfz 4 n 1
 norm_num at boundX c1
 refine ⟨by linarith,?_⟩
 have inv:=cA (P1 (cR ℂ)) jm
 simp only [w8,ma,m6,m7,mb,mN,m3] at inv
 have rep:(zy.map (cR ℂ))=Pw 1+(Pw 6*(x9.map (cR ℂ))+Pw (-6)*(x9.map (cR ℂ))^2)*(zy.map (cR ℂ)):=by
   simp only [m6,mN,mj]
   linear_combination inv
 have hpos:=zn (by norm_num:(0:ℝ)≤4) n (x9.map (cR ℂ))
 have hh:=(vg (by norm_num:(0:ℝ)<4) n (x9.map (cR ℂ)) (x9.map (cR ℂ))).trans (m0 ht ht hpos (by
     norm_num))
 have sum:=w1 (by norm_num:(0:ℝ)<4) n (Pw 6*(x9.map (cR ℂ))) (Pw (-6)*(x9.map (cR ℂ))^2)
 rw [q3,q3,p6] at sum
 norm_num at sum
 have ku:jetMass 4 n (Pw 6*(x9.map (cR ℂ))+Pw (-6)*(x9.map (cR ℂ))^2)≤27/32:=by
   simp only [p6,mj,n5]; linarith
 have pr:=(vg (by norm_num:(0:ℝ)<4) n (Pw 6*(x9.map (cR ℂ))+Pw (-6)*(x9.map (cR ℂ))^2) (zy.map (cR ℂ))).trans
   (mg ku (zn (by norm_num) _ _))
 have e:=w1 (by norm_num:(0:ℝ)<4) n (Pw 1) ((Pw 6*(x9.map (cR ℂ))+Pw (-6)*(x9.map (cR ℂ))^2)*(zy.map (cR ℂ)))
 rw [← rep,m6] at e
 linarith
lemma xlf (R:ℝ) (n:ℕ) (F:ℂ⟦X⟧) :
   jetMass R n (-F)=jetMass R n F:=by simp [jetMass]
lemma k0 {R:ℝ} (hR:0<R) (n:ℕ) (F:ℂ⟦X⟧) :
   jetMass R (n+1) F≤‖Pr 0 F‖+jetMass R n (Pd _ F)/R:=by
 simp only [jetMass,sP,pow_zero,div_one]
 rw [a9,add_le_add_iff_left,sy]
 apply sm; intro k _
 rw [Pv,n0,← d9,pc]
 apply dd _ (by positivity)
 apply lk (nm _)
 have ek:‖(k:ℂ)+1‖=k+1:=by simpa using nC (k+1)
 rw [ek]; linarith [c0 (α:=ℝ) k]
lemma k6 (row:ℤ) (x y:ℂ) (M A:ℝ) (hA:1≤A)
   (hx:‖x‖≤A) (hy:‖y‖≤A) (hr:2*|(row:ℝ)|≤M) (n:ℕ) :
   jetMass 4 n (xw row x y)≤(M+4)*A:=by
 have hm:0≤M:=(mo (by norm_num) (ag _)).trans hr
 have ha:=zo.trans hA
 cases n with
 | zero => simp only [jetMass,r5,sU,ge_iff_le]; positivity
 | succ n =>
   have bound:=k0 (by norm_num:(0:ℝ)<4) n (xw row x y)
   rw [qw,xlf] at bound
   have z:‖Pr 0 (xw row x y)‖≤M*A:=by
     simp only [xw,coeff_mk,n0,ng,nt]
     norm_num
     exact m0 hr hx (nm _) hm
   obtain ⟨hxg,hbg⟩:=vn n
   have h1:=(w1 (by norm_num:(0:ℝ)<4) n (x6.map (cR ℂ)) (Pw y)).trans
     (a1 hxg ((xfz _ n y).trans hy))
   have h2:=(vg (by norm_num:(0:ℝ)<4) n ((x6.map (cR ℂ))+Pw y) (zy.map (cR ℂ))).trans
     (m0 h1 hbg (zn (by norm_num) _ _) (by positivity))
   linarith
lemma xed {R U:ℝ} (hR:0<R) (hU:1≤U) (n:ℕ) (F:ℂ⟦X⟧)
   (hF:jetMass R n F≤U) (j:ℕ):jetMass R n (F^j)≤U^j:=by
 induction j with
 | zero => simpa using xfz R n 1
 | succ j ih =>
   rw [pc,pc]
   exact (vg hR _ _ _).trans
     (m0 ih hF (zn hR.le _ _) (pw (zo.trans hU) _))
lemma xio {R:ℝ} (hR:0<R) (F:ℂ⟦X⟧) (t:ℕ) :
   ‖Pr t F‖≤R^t*jetMass R (t+1) F:=by
 rw [mc,← df (p5 hR t)]
 exact bR (fun i _↦dg (nm (Pr i F)) (pw hR.le i))
   (mr.mpr (lz t))
lemma xfk (row:ℤ) (x y:ℂ) (M A:ℝ) (hA:1≤A)
   (hx:‖x‖≤A) (hy:‖y‖≤A) (hr:2*|(row:ℝ)|≤M) (i j t:ℕ) :
   ‖zj row x y i j t‖≤4^t*((5/4)^i*((M+4)*A)^j):=by
 have hm:0≤M:=(mo (by norm_num) (ag _)).trans hr
 have h1:1≤(M+4)*A:=om (by linarith) hA
 apply (xio (by norm_num:(0:ℝ)<4) _ t).trans
 apply me _ (by positivity)
 apply (vg (by norm_num:(0:ℝ)<4) _ _ _).trans
 exact m0 (xed (by norm_num) (by norm_num) _ _ (vn _).1 i)
   (xed (by norm_num) h1 _ _ (k6 row x y M A hA hx hy hr _) j)
   (zn (by norm_num) _ _) (by positivity)
lemma xa0 {K L:Type*} [Fe K] [Ch K] [Fe L] [Ch L]
   (e:K →+* L) (row:ℤ) (x y:K) (i j t:ℕ) :
   e (zj row x y i j t)=zj row (e x) (e y) i j t:=by
 have vert:(xw row x y).map e=xw row (e x) (e y):=by
   ext n
   cases n with
   | zero => norm_num [xw,mN]
   | succ n => simp [xw]
 have hor:(x6.map (cR K)).map e =
     x6.map (cR L):=by ext n; simp
 simp only [zj,← Pf,ma,m3,vert,hor]
open NumberField in
lemma xi7 {K:Type*} [Fe K] [Nb K] (v:Nu K)
   (row:ℤ) (x y:K) (A:ℝ) (hA:1≤A) (hx:v x≤A) (hy:v y≤A)
   (i j b t:ℕ) (hj:j≤b):v ((jetDen b t:K)*zj row x y i j t)≤A^b:=by
 have ha:=zo.trans hA
 have hc (l:ℕ):v (((3*Ma 1 l:ℕ):K)*Pr l (xw row x y))≤A:=by
   cases l with
   | zero =>
     have eq:(((3*Ma 1 0:ℕ):K)*Pr 0 (xw row x y)) =
         ((-6*row:ℤ):K)*x:=by simp [xw]; ring
     rw [eq,ma]
     exact (m0 (wa v _) hx (No v.val _) zo).trans_eq
         (oe _)
   | succ n =>
     let u:=Pr n (x6*zy)
     let z:=Pr n zy
     have eq:(((3*Ma 1 (n+1):ℕ):K)*Pr (n+1) (xw row x y)) =
         ((-3:ℤ):K)*((u:K)+y*(z:K)):=by
       simp [xw,u,z]; field_simp; ring
     rw [eq,ma]
     have h2:v (y*(z:K))≤A:=by
       rw [ma]; exact (m0 hy (wa v _) (No v.val _)
           ha).trans_eq (m5 _)
     have sum:=(Ni v (u:K) (y*(z:K))).trans (mL ((wa v
         u).trans hA) h2)
     exact (m0 (wa v _) sum (No v.val _) zo).trans_eq
         (oe _)
 rw [zj,← m3,P2,Fs,m2]
 apply wb v _ _ _ (pw ha b)
 intro k _
 rw [Pf,mZ,ma]
 exact (m0 (wa v _) (xnr v _ A hA hc j b _ t hj (sA _ _))
   (No v.val _) zo).trans_eq (oe _)
open NumberField in
lemma xgf {K:Type*} [Fe K] [Nb K] (row:ℤ) (p:Fi 2→K) (M:ℝ)
   (hr:2*|(row:ℝ)|≤M) (a b t:ℕ)
   (rs:∀ n:ℕ,l0 ((Ic 1 n).lcm id:ℕ)≤(3:ℝ)*n) :
   xm (fun ij:Fi (a+1) × Fi (b+1) ↦
     zj row (p 0) (p 1) ij.1 ij.2 t) ≤
       t*(l0 4+3*(1+l0 b))+a*l0 (5/4) +
       b*(xm p+l0 (3*(M+4))):=by
 let raw:=fun ij:Fi (a+1) × Fi (b+1)↦zj row (p 0) (p 1) ij.1 ij.2 t
 have hm:0≤M:=(mo (by norm_num) (ag _)).trans hr
 have hc:1≤(4:ℝ)^t*(5/4)^a*(M+4)^b:=by
   apply om _ (oo (by linarith))
   exact om (oo (by norm_num)) (oo (by norm_num))
 have bound:=w3 raw p (jetDen b t) b _ (xoz b t) hc
 apply (bound ?_ ?_).trans
 · rw [ll (by positivity) (by positivity),ll (by positivity) (by positivity),
     l2,l2,l2,ll (by norm_num:(3:ℝ)≠0) (by positivity)]
   linarith only [xo0 b t rs]
 · intro v ij
   let A:=⨆ k,v (xt p k)
   have hA:1≤A:=yd v.val p
   change v (zj row (p 0) (p 1) ij.1 ij.2 t)≤_
   rw [← Nr,xa0]
   apply (xfk row _ _ M A hA
     (by rw [Nr]; exact yq v.val p 0)
     (by rw [Nr]; exact yq v.val p 1) hr _ _
         t).trans
   have h1:1≤(M+4)*A:=om (by linarith) hA
   have hu:=m0 (pl (by norm_num:1≤(5/4:ℝ)) (lf
       ij.1.isLt))
     (pl h1 (lf ij.2.isLt)) (by positivity) (by positivity)
   exact (me hu (by positivity:0≤(4:ℝ)^t)).trans_eq (by
     rw [mw]; ring)
 · intro v ij
   exact xi7 v row _ _ _ (yd v.val p)
       (yq v.val p 0)
     (yq v.val p 1) ij.1 ij.2 b t (lf ij.2.isLt)
lemma xfj (row:ℤ) (x y x' y':ℂ) (M δ:ℝ)
   (hr:2*|(row:ℝ)|≤M) (dx:‖x - x'‖≤δ) (dy:‖y - y'‖≤δ) (n:ℕ) :
   jetMass 4 n (xw row x y - xw row x' y')≤(M+4)*δ:=by
 have hm:0≤M:=(mo (by norm_num) (ag _)).trans hr
 have hd:=(nm _).trans dx
 cases n with
 | zero => simp only [jetMass,r5,mb,sU,ge_iff_le]; positivity
 | succ n =>
   have deriv:Pd _ (xw row x y - xw row x' y')=-(Pw (y-y')*(zy.map (cR ℂ)))
       := by
     rw [mb,qw,qw,mb]; ring
   have z:‖Pr 0 (xw row x y-xw row x' y')‖≤M*δ:=by
     simp only [mb,xw,coeff_mk,← mR,n0,ng]
     rw [nt]
     norm_num
     exact m0 hr dx (nm _) hm
   have h:=k0 (by norm_num:(0:ℝ)<4) n (xw row x y-xw
       row x' y')
   rw [deriv,xlf,q3] at h
   have hdv:=m0 dy (vn n).2 (zn (by norm_num) _ _) hd
   linarith
lemma xld {R U δ:ℝ} (hR:0<R) (hU:1≤U) (hδ:0≤δ) (n:ℕ)
   (F G:ℂ⟦X⟧) (hf:jetMass R n F≤U) (hg:jetMass R n G≤U)
   (hd:jetMass R n (F - G)≤U*δ) (j:ℕ) :
   jetMass R n (F^j-G^j)≤j*U^j*δ:=by
 induction j with
 | zero => simp [jetMass]
 | succ j ih =>
   rw [show F^(j+1)-G^(j+1)=(F^j-G^j)*F+G^j*(F-G) by ring]
   apply (w1 hR _ _ _).trans
   apply (a1 ((vg hR _ _ _).trans (m0 ih hf (zn hR.le _ _)
       (by positivity)))
     ((vg hR _ _ _).trans (m0 (xed hR hU _ _ hg j) hd
       (zn hR.le _ _) (by positivity)))).trans_eq
   push_cast; ring
lemma xj1 (row:ℤ) (x y x' y':ℂ) (M δ:ℝ)
   (hx:‖x‖≤4) (hy:‖y‖≤4) (hx':‖x'‖≤4) (hy':‖y'‖≤4)
   (dx:‖x - x'‖≤δ) (dy:‖y - y'‖≤δ) (hr:2*|(row:ℝ)|≤M)
   (i j a b t:ℕ) (hi:i≤a) (hj:j≤b) :
   ‖zj row x y i j t - zj row x' y' i j t‖ ≤
     4^t*((5/4)^a*b*(4*(M+4))^b)*δ:=by
 let U:=(M+4)*4
 have hm:0≤M:=(mo (by norm_num) (ag _)).trans hr
 have hd:=(nm _).trans dx
 have hU:1≤U:=by dsimp [U]; linarith
 let n:=t+1
 have m₁:=k6 row x y M 4 (by norm_num) hx hy hr n
 have m₂:=k6 row x' y' M 4 (by norm_num) hx' hy' hr n
 have diff:=(xfj row x y x' y' M δ hr dx dy n).trans
   (mg (show M+4≤U by dsimp [U]; linarith) hd)
 have power:=xld (by norm_num:(0:ℝ)<4) hU hd n _ _ m₁ m₂ diff j
 have hb:=(vg (by norm_num:(0:ℝ)<4) n ((x6.map (cR ℂ))^i) _).trans
   (m0 (xed (by norm_num) (by norm_num) _ _ (vn _).1 i)
     power (zn (by norm_num) _ _) (by positivity))
 simp only [zj,← mb,← mR]
 apply (xio (by norm_num:(0:ℝ)<4) _ t).trans
 apply (me hb (by positivity:0≤(4:ℝ)^t)).trans
 rw [mc 4 (M+4)]
 change _≤4^t*((5/4)^a*b*U^b)*δ
 calc
   _=4^t*((5/4)^i*j*U^j)*δ:=by ring
   _≤_:=by gcongr; norm_num
lemma xfl (H V:ℂ⟦X⟧) (hz:Pr 0 H=0) (vz:Pr 0 V=0)
   (eqH:Pd _ H=Pw (4*Complex.I)*V)
   (eqV:Pd _ V=Pw (-Complex.I)*(Pw 1+Pw 3*H+Pw (3/2)*H^2)) (n:ℕ) :
   jetMass 16 n H≤1/8∧jetMass 16 n V≤1/8:=by
 induction n with
 | zero => norm_num [jetMass]
 | succ n ih =>
   have h:=k0 (by norm_num:(0:ℝ)<16) n H
   rw [hz,eqH,q3] at h
   norm_num [n0] at h
   have v:=k0 (by norm_num:(0:ℝ)<16) n V
   rw [vz,eqV,q3] at v
   norm_num at v
   have ha:=w1 (by norm_num:(0:ℝ)<16) n (Pw 1) (Pw 3*H)
   have hb:=w1 (by norm_num:(0:ℝ)<16) n (Pw 1+Pw 3*H) (Pw (3/2)*H^2)
   rw [q3] at ha hb
   have one:=xfz 16 n 1
   have hs:=(vg (by norm_num:(0:ℝ)<16) n H H).trans
     (m0 ih.1 ih.1 (zn (by norm_num) _ _) (by norm_num))
   simp only [p6] at hb
   norm_num [ni] at one ha hb v
   simp only [p6] at v
   constructor <;> linarith [ih.1,ih.2]
lemma xge {K:Type*} [Fe K] [Ch K] (x y:K) (hx:x≠0) :
   Ij (fun row:ℤ↦Pr 0 (xw row x y)):=by
 intro row row' he
 simp only [xw,coeff_mk] at he
 have h:=mQ hx he
 have hi:(row:K)=row':=by linear_combination -(1/2:K)*h
 exact_mod_cast hi
end
end G0
end
section
namespace G0.E0
open Polynomial
open scoped Differential
variable (L:Pe)
abbrev xao:=pS ℂ
abbrev CC:=Pw (R:=ℂ)
def xb6 (x y:xao)
   (curve:y^2=x^3+CC (-L.g₂/4)*x+CC (-L.g₃/4)):R L →ₐ[ℂ] xao :=
 AdjoinRoot.liftAlgHom (S:=ℂ) (xkc L).polynomial (Pa x) y (by
   simp [xkc,WC,curve]
   ; simp [PY,PF] )
private abbrev xj7 (r:xao):Dr xao:=by
 let:Ag ℤ xao:=Ring.toIntAlgebra xao
 exact ⟨Derivation.mk' (((r • Pd (R:=ℂ)).toAddMonoidHom).toIntLinearMap)
     (fun a b => (r • Pd (R:=ℂ)).leibniz a b)⟩
lemma xmb (φ:R L →ₐ[ℂ] xao) (x y r Z:xao) (α:ℂ)
   (hx:∀ p,φ (coord L p)=Pa x p) (hy:φ (yp L)=y)
   (xd:Pd _ x*r=2*y)
   (zd:Pd _ Z*r=-x - CC α)
   (Q:Po (Po ℂ)) :
   ((leaf L Q α).map φ.toRingHom).eval Z =
     Pd _ (((Q.map (coord L)).map φ.toRingHom).eval Z)*r:=by
 let:Dr xao:=xj7 r
 let p:=(Q.map (coord L)).map φ.toRingHom
 have rate (s:xao):s′=Pd _ s*r:=by
   change r*Pd _ s=_
   ring
 have Z':Z′=-x - CC α:=(rate Z).trans zd
 have id (a:Po ℂ):(Pa x a)′=(2*y)*Pa x a.derivative:=by
   rw [rate,Derivation.comp_aeval_eq]
   change Pa x a.derivative*Pd _ x*r=_
   rw [m1,xd,mc]
 have eqn:(leaf L Q α).map φ.toRingHom=qj (-x-CC α) p:=by
   apply PL
   intro i
   simp only [coeff_map,xf9,vj,m7,ma,aw,mN,
     AH,RingHom.coe_coe,hx,hy,wo,p,id]
   simp
 rw [eqn,← rate]
 exact (Differential.deriv_aeval_eq_implicitDeriv Z (Pl (-x-CC α)) (by simpa using Z') p).symm
lemma xko [hc7:AD0] (φ:R L →ₐ[ℂ] xao) (x y r:xao) (α:ℂ)
   (hx:∀ p,φ (coord L p)=Pa x p) (hy:φ (yp L)=y)
   (xd:Pd _ x*r=2*y) (u:R L) (hu:φ u=PS)
   (Q:Po (Po ℂ)) (irr:Ir Q) (hb:Q.natDegree≠0)
   (a M:ℕ) (ha:∀ i,(Q.coeff i).natDegree≤a)
   (Z:Fi M→xao) (e:Fi M→ℕ)
   (distinct:Ij fun i => Ps (Z i))
   (zd:∀ i,Pd _ (Z i)*r=-x - CC α)
   (hit:∀ i,PS^(e i)∣(((Q.map (coord L)).map φ.toRingHom).eval (Z i))) :
   ∑ i,e i≤4*a*Q.natDegree+2*Q.natDegree+Mi M Q.natDegree:=by
 apply xel (xkc L) φ u hu _ (leaf L Q α) a Q.natDegree M
   pD _ (fun i => by rw [coeff_map]; exact xmn L _ _ (ha i))
   (xph L Q α a · ha) (xep L α Q irr hb) Z e (fun _ => r) distinct _ hit
   (fun i => xmb L φ x y r (Z i) α hx hy xd (zd i) Q)
 · apply Pq.mpr
   intro n hn
   simp [xf9,vj,Q.coeff_eq_zero_of_natDegree_lt hn,
     Q.coeff_eq_zero_of_natDegree_lt (show Q.natDegree<n+1 by omega)]
 · have ident:(Ps (R:=ℂ)).comp (φ.toRingHom.comp (coord L)) =
       evalRingHom (Ps x):=by
     ext a
     · simp [hx]
     · simp [hx]
   rw [Pp,Pp]
   change Q.map (Ps.comp (φ.toRingHom.comp (coord L)))≠0
   rw [ident]
   exact xid Q irr hb _
end G0.E0
end
section
open PowerSeries Complex
namespace G0.E0
private lemma xlv (L:Pe) {x y:xao} (h) (p:Po ℂ) :
   xb6 L x y h (coord L p)=Pa x p:=by unfold xb6 coord; simp
private lemma xg4 (L:Pe) {x y:xao} (h) :
   xb6 L x y h (yp L)=y:=by unfold xb6 yp; simp
lemma square_factor_orders [hc7:AD0] (α β:ℂ) (hβ:β≠0)
   (Q:Po (Po ℂ)) (irr:Ir Q) (hb:Q.natDegree≠0)
   (a M:ℕ) (ha:∀ j,(Q.coeff j).natDegree≤a) (rows:Fi M→ℤ)
   (hr:Ij rows) (e:Fi M→ℕ)
   (hit:∀ j,PS^(e j)∣Q.eval₂
     (Pn CC (x6.map (cR ℂ)))
     (CC I*xw (rows j) β α)) :
   ∑ j,e j≤4*a*Q.natDegree+2*Q.natDegree+Mi M Q.natDegree:=by
 let L:=CM.xg
 let T:=x9.map (cR ℂ)
 let x:=x6.map (cR ℂ)
 let y:xao:=2*CC I*PS
 let J:xao:=1-6*T+6*T^2
 let r:=-CC I*J
 have hi:(CC I)^2=-1:=by rw [← m3,Iq]; simp
 have H:=cA (P1 (cR ℂ)) wy
 simp only [ma,m6,mb,mN,m3,map_X] at H
 change T*(1-T)*(1-2*T)=PS^2 at H
 have hx:x=1-2*T:=by simp only [x,T,x6,mb,m6,ma,mN]
 have curve:y^2=x^3+CC (-L.g₂/4)*x+CC (-L.g₃/4):=by
   dsimp only [L]
   rw [CM.zb.1,CM.zb.2,hx]
   norm_num
   dsimp only [y]
   linear_combination 4*H+4*PS^2*hi
 let φ:=xb6 L x y curve
 have φx:=xlv L curve
 have mapped:(Q.map (coord L)).map φ.toRingHom=Q.map (Pn CC x):=by
   rw [Pp]; congr 1
   exact Ri φx
 let Z (i:Fi M):=CC I*xw (rows i) β α
 let u:=coord L (Pl (1/(2*I)))*yp L
 have param:φ u=PS:=by
   simp only [φ,u,ma,xlv,xg4,Polynomial.aeval_C,
       dL,y]
   have h:CC (1/(2*I))*2*CC I=1:=by
     simpa only [ma,mN,m6] using
       cA CC (show 1/(2*I)*2*I=1 by field_simp)
   linear_combination PS*h
 have xd:Pd _ x*r=2*y:=by
   have H':=cA (Pd (R:=ℂ)) H
   simp only [Dv,mb,Da,s7,zu,
       neg_add_rev,aE,Derivation.leibniz_pow,Nat.add_one_sub_one,pow_one,
       derivative_X,m5,nq,cN] at H'
   rw [hx]
   simp only [mb,Da,Dv,s7,zu,
       neg_add_rev,n5,aE,r,J,y]
   have h₂:Pd _ (2:xao)=0:=by simpa only [mN] using (derivative_C :
       Pd _ (Pw (2:ℂ))=0)
   rw [h₂] at H' ⊢
   linear_combination 2*CC I*H'
 apply xko L φ x y r α φx (xg4 L curve) xd u param Q irr hb a M ha Z e
 · intro i j he
   apply hr
   apply xge β α hβ
   simpa [Z,PC] using he
 · intro i
   have inv:=cA (P1 (cR ℂ)) jm
   simp only [w8,m3,m7,mb,ma,m6,mN] at inv
   change J*zy.map (cR ℂ)=1 at inv
   change Pd _ (CC I*_)*_=_
   rw [Dv,derivative_C,qw]
   simp only [s7,Mu,a2]
   change _*(-CC I*J)=-x-CC α
   linear_combination (x+CC α)*J*(zy.map (cR ℂ))*hi -
     (x+CC α)*inv
 · intro i
   rw [mapped,PA]
   exact hit i
end G0.E0
end
section
namespace G0
open Polynomial
abbrev xcv:=Po (Po ℂ)
lemma xdc (Q:xcv) (i j:ℕ) :
   ((Pm Q).coeff j).coeff i=(Q.coeff i).coeff j:=by
 induction Q using PM with
 | add a b ha hb => simp [m7,ha,hb]
 | monomial n f =>
   induction f using PM with
   | add a b ha hb => simpa [m7] using cj (·+·) ha hb
   | monomial m c =>
     rw [Bivariate.swap_monomial_monomial]
     by_cases hn:n=i <;> by_cases hm:m=j <;> simp [P3,hn,hm]
lemma xdp (Q:xcv) (a:ℕ) :
   (Pm Q).natDegree≤a↔∀ i,(Q.coeff i).natDegree≤a:=by
 constructor
 · intro h i
   apply Pq.mpr
   intro n hn
   rw [← xdc,Pq.mp h n hn,P4]
 · intro h
   apply Pq.mpr
   intro n hn
   apply PL
   intro i
   rw [xdc,P4,Pq.mp (h i) n hn]
lemma xl4 {M K:ℕ} (f:Fi M→pS ℂ)
   (h:∀ e:Fi M→ℕ,(∀ i,PS^(e i)∣f i)→∑ i,e i≤K) :
   (∀ i,f i≠0)∧∑ i,(f i).order.toNat≤K:=by
 constructor
 · intro i hi
   let e (j:Fi M):=if i=j then K+1 else 0
   have he (j:Fi M):PS^(e j)∣f j:=by
     by_cases hj:i=j
     · subst j
       simp [e,hi]
     · simp [e,hj]
   have bound:=h e he
   simp [e] at bound
 · exact h _ fun i => PowerSeries.X_pow_order_dvd
lemma xk8 {M b:ℕ} (E:Fi M→xcv →+* pS ℂ)
   (fac:∀ Q:xcv,Ir Q→Q.natDegree≤b →
     (∀ i,E i Q≠0)∧∑ i,(E i Q).order.toNat ≤
       4*b*(Pm Q).natDegree+3*Q.natDegree)
   (P:xcv) (hp:P≠0) (hy:P.natDegree≤b) :
   (∀ i,E i P≠0)∧∑ i,(E i P).order.toNat ≤
     4*b*(Pm P).natDegree+3*P.natDegree:=by
 induction P using WfDvdMonoid.induction_on_irreducible with
 | zero => exact (hp rf).elim
 | unit P u =>
   refine ⟨fun i => (u.map (E i)).ne_zero,?_⟩
   simp [bB (u.map (E _))]
 | mul P Q hp₀ hq ih =>
   rw [Pk hq.ne_zero hp₀] at hy
   obtain ⟨pn,pb⟩:=ih hp₀ (by omega)
   obtain ⟨qn,qb⟩:=fac Q hq (by omega)
   refine ⟨fun i => by rw [ma]; exact mz (qn i) (pn i),?_⟩
   simp only [ma,P5,Pk hq.ne_zero hp₀,
     Pk (fun h => hq.ne_zero (Pm.injective (h.trans (m8
         _).symm)))
       (fun h => hp₀ (Pm.injective (h.trans (m8 _).symm)))]
   simp only [ENat.toNat_add (bA.not.mpr (qn _))
     (bA.not.mpr (pn _)),sw]
   nlinarith
lemma xgj {M a b T:ℕ} (E:Fi M→xcv →+* pS ℂ)
   (fac:∀ Q:xcv,Ir Q→Q.natDegree≤b →
     (∀ i,E i Q≠0)∧∑ i,(E i Q).order.toNat ≤
       4*b*(Pm Q).natDegree+3*Q.natDegree)
   (P:xcv) (ax:∀ i,(P.coeff i).natDegree≤a) (byDeg:P.natDegree≤b)
   (cutoff:4*a*b+3*b<M*T) (jets:∀ i,PS^T∣E i P):P=0:=by
 by_contra hn
 obtain ⟨nz,budget⟩:=xk8 E fac P hn byDeg
 have lower (i:Fi M):T≤(E i P).order.toNat:=by
   have ho:=PowerSeries.nat_le_order _ T (PX.mp (jets i))
   rw [← ENat.natCast_toNat_eq_self.mpr (bA.not.mpr (nz i))] at ho
   exact_mod_cast ho
 have sum:=sm (s:=ui) (fun i _ => lower i)
 simp only [sh,c4,Fp,nq] at sum
 have hh:=(xdp P a).mpr ax
 nlinarith [mD (4*b) hh]
open PowerSeries in
lemma xn0 {M a b T ν:ℕ} (x:ℂ⟦X⟧) (z:Fi M→ℂ⟦X⟧) (u:ℂ)
   (hx:Ps x=u) (hν:(x - Pw u).order=ν)
   (y9:ν*M≤4*b)
   (factor:∀ (Q:xcv),Ir Q→Q.natDegree≠0→∀ e:Fi M→ℕ,
     (∀ i,PS^(e i)∣Q.eval₂ (Pn Pw x) (z i)) →
       ∑ i,e i≤4*(Pm Q).natDegree*Q.natDegree+2*Q.natDegree+Mi M Q.natDegree)
   (P:xcv) (ax:∀ i,(P.coeff i).natDegree≤a) (byDeg:P.natDegree≤b)
   (cutoff:4*a*b+3*b<M*T)
   (jets:∀ i,PS^T∣P.eval₂ (Pn Pw x) (z i)):P=0:=by
 let E (i:Fi M):=Pn (Pn Pw x) (z i)
 apply xgj E _ P ax byDeg cutoff jets
 intro Q irr hQ
 by_cases ho:Q.natDegree=0
 · obtain ⟨p,hp⟩:∃ p:Po ℂ,Q=Pl p:=⟨_,PV ho⟩
   have pn:p≠0:=by intro hh; exact irr.ne_zero (by simp [hp,hh])
   have ord (i:Fi M):(E i Q).order=(p.rootMultiplicity u*ν:ℕ):=by
     rw [hp]; change (Polynomial.eval₂ (Pn Pw x) (z i) (Pl
         p)).order=_
     rw [PF]
     exact xiq x u ν hx hν p pn
   refine ⟨fun i h => ?_,?_⟩
   · have hh:=ord i
     rw [h,PowerSeries.order_zero] at hh
     exact (ENat.natCast_ne_top _ hh.symm).elim
   simp_rw [ord]
   simp only [ENat.toNat_natCast,sh,c4,Fp,nq,
     ho,Mu,a2]
   rw [hp,Bivariate.swap_C,Pj
       (Polynomial.C_injective (R:=ℂ))]
   have hm:p.rootMultiplicity u≤p.natDegree:=by
     simpa using b2 ((p.pow_rootMultiplicity_dvd u)) pn
   calc M*(p.rootMultiplicity u*ν)=(ν*M)*p.rootMultiplicity u:=by ring
        _≤_:=Nat.mul_le_mul y9 hm
 · apply xl4 (fun i => E i Q)
   intro e he
   have v:=factor Q irr ho e he
   have deg:=mD (4*(Pm Q).natDegree) hQ
   nlinarith [mv M Q.natDegree]
open PowerSeries in
lemma xfm [hc7:AD0] {a b M T:ℕ} (rows:Fi M→ℤ) (hr:Ij rows)
   (α β:ℂ) (hβ:β≠0) (hm:M≤b)
   (cutoff:4*a*b+3*b<M*T) (P:xcv) (ax:∀ i,(P.coeff i).natDegree≤a)
   (byDeg:P.natDegree≤b) (jets:∀ i,PS^T ∣
     P.eval₂ (Pn Pw (x6.map (cR ℂ)))
       (Pw Complex.I*xw (rows i) β α)):P=0:=by
 let F:=P1 (cR ℂ)
 let V:=F x9
 have h₀:Ps V=0:=by
   change Ps (P1 _ x9)=0
   rw [← Pc,Pf,Pc,
     wh,m8]
 have curve:=cA F wy
 simp only [ma,m3,m6,mb,mN] at curve
 rw [show F PS=PS from PowerSeries.map_X _] at curve
 change V*(1-V)*(1-2*V)=PS^2 at curve
 have ord (s:ℂ⟦X⟧) (h:Ps s≠0):s.order=0 :=
   bB (pU.mpr (iz.mpr h))
 have hv:=cA PowerSeries.order curve
 rw [P5,P5,ord (1-V) (by simp [h₀]),ord (1-2*V) (by simp [h₀]),
   a2,a2,order_X_pow] at hv
 have hX:F x6=1 - 2*V:=by
   simp only [F,V,x6,mb,ma,mN,m6]
 apply xn0 (ν:=2) (F x6) _ 1 (by simp [hX,h₀]) _ (by omega) _ P ax byDeg
     cutoff jets
 · rw [hX,m6,show 1-2*V-1=(-2)*V by ring,P5,ord (-2) (by
     simp only [mj,mN]; norm_num),ze]
   exact hv
 · intro Q ir hb e he
   exact E0.square_factor_orders α β hβ Q ir hb _ M
     ((xdp Q _).mp lr) rows hr e he
end G0
end
section
namespace G0
open Polynomial PowerSeries Finset
abbrev xcd (a b:ℕ):=Fi (a+1) × Fi (b+1)
def v8 {a b:ℕ} (c:xcd a b→ℂ):xcv :=
 ∑ k,py k.2.val (py k.1.val (c k/Complex.I^k.2.val))
private lemma xo9 {a b:ℕ} (c:xcd a b→ℂ) :
   (∀ n,((v8 c).coeff n).natDegree≤a)∧(v8 c).natDegree≤b:=by
 constructor
 · intro n
   rw [v8,PN]
   apply bY
   intro k _
   rw [P3]
   split
   · exact (natDegree_monomial_le _).trans (by omega)
   · simp
 · apply bY
   intro k _
   exact (natDegree_monomial_le _).trans (by omega)
private lemma xqf {a b:ℕ} (c:xcd a b→ℂ) (hp:v8 c=0):c=0:=by
 funext k
 have h:=cA (fun q:xcv => (q.coeff k.2.val).coeff k.1.val) hp
 simp only [v8,PN,P4] at h
 rw [sK k] at h
 · simpa only [Polynomial.coeff_monomial_same,div_eq_zero_iff,pow_eq_zero_iff',
     Iz,false_and,or_false,Pi.zero_apply] using h
 · intro l _ hne
   by_cases h₂:l.2=k.2
   · have h₁:l.1≠k.1:=fun he => hne (Px he h₂)
     simp only [P3,Fv,h₂,i1,h₁,ia]
   · simp only [P3,Fv,h₂,ia,P4]
 · simp
private lemma xp2 {a b:ℕ} (c:xcd a b→ℂ) (x z:pS ℂ) :
   (v8 c).eval₂ (Pn Pw x) (Pw Complex.I*z) =
     ∑ k,Pw (c k)*x^k.1.val*z^k.2.val:=by
 change Pn _ _ _=_
 rw [v8,mM]
 apply s9 rf
 intro k _
 change (py k.2.val _).eval₂ _ _=_
 rw [PG]
 change (py k.1.val _).eval₂ Pw x*_=_
 rw [PG,mw]
 have hc:Pw (c k/Complex.I^k.2.val)*Pw Complex.I^k.2.val =
     Pw (c k):=by
   rw [← m3,← ma,d4 _ (pe _ Iz)]
 linear_combination (x^k.1.val*z^k.2.val)*hc
lemma xk6 {a b M T:ℕ} {K:Type*} [Fe K] (emb:K →+* ℂ)
   (x:pS ℂ) (Z:Fi M→pS ℂ)
   (mat:Mt (Fi M × Fi T) (xcd a b) K)
   (entries:∀ j k,emb (mat j k)=Pr j.2 (x^k.1.val*(Z j.1)^k.2.val))
   (kernel:∀ P:xcv,(∀ i,(P.coeff i).natDegree≤a)→P.natDegree≤b →
     (∀ i,PS^T∣P.eval₂ (Pn Pw x) (Pw Complex.I*Z
         i))→P=0) :
   mat.rank=(a+1)*(b+1):=by
 classical
 have ker:La mat.mulVecLin=⊥:=by
   apply LinearMap.ker_eq_bot'.mpr
   intro c hc
   let C' (i:xcd a b):=emb (c i)
   obtain ⟨hx,hy⟩:=xo9 C'
   have allZero:=kernel (v8 C') hx hy (by
     intro i
     rw [xp2,PX]
     intro n hn
     obtain h:=cA emb (cF hc (i,⟨n,hn⟩))
     change emb (∑ j,mat (i,⟨n,hn⟩) j*c j)=emb 0 at h
     simp only [mM,ma,m8,entries] at h
     simp only [mM]
     convert h using 1
     apply s9 rf
     intro j _
     rw [m1,pC,mc])
   have hz:=xqf C' allZero
   funext i
   exact emb.injective ((cF hz i).trans emb.map_zero.symm)
 have h:=mat.mulVecLin.finrank_range_add_finrank_ker
 rw [ker] at h
 simpa [Matrix.rank,Mk,xcd] using h
lemma xky [hc7:AD0] {K:Type*} [Fe K] [Ch K] (emb:K →+* ℂ)
   {a b M T:ℕ} (rows:Fi M→ℤ) (hr:Ij rows) (α β:K) (hβ:β≠0)
   (hm:M≤b) (cutoff:4*a*b+3*b<M*T) :
   (Mx (fun (j:Fi M × Fi T) (k:xcd a b) =>
     zj (rows j.1) β α k.1 k.2 j.2)).rank=(a+1)*(b+1) :=
 xk6 emb (x6.map (cR ℂ))
   (fun i => xw (rows i) (emb β) (emb α)) _
   (fun j k => xa0 emb (rows j.1) β α k.1 k.2 j.2)
   (fun P => xfm rows hr _ _ ((aT emb).mpr hβ) hm cutoff P)
end G0
end
section
namespace G0
def xjy (τ H:ℝ):ℕ:=⌈τ*H⌉₊
def xbi (R:ℝ) (M b t:ℕ):ℕ:=⌈R*M*t/(b+1)⌉₊
def xbx (M a b:ℕ):ℕ:=(4*a*b+3*b)/M+1
lemma xfq {M:ℕ} (hM:0<M) (a b:ℕ) :
   4*a*b+3*b<M*xbx M a b:=by
 have h:=Nat.mod_lt (4*a*b+3*b) hM
 have id:=Nat.div_add_mod (4*a*b+3*b) M
 unfold xbx; rw [mX,mY]; omega
lemma xjw (R:ℝ) (M b t:ℕ) (hR:1<R) (hM:0<M) (hm:M≤b) (ht:0<t) :
   let a:=xbi R M b t
   R*M*t<((a+1)*(b+1):ℕ)∧M*t<(a+1)*(b+1)∧t<xbx M a b:=by
 intro a
 have hb:0<(b:ℝ)+1:=by positivity
 have ca:=(df hb).mp (lL (R*M*t/(b+1)))
 change R*M*t≤(a:ℝ)*(b+1) at ca
 have mt:(M:ℝ)*t<R*M*t:=by
   nlinarith [m4 (sG.mpr hR) (m4 (c3.mpr hM) (c3.mpr ht))]
 have cap:R*M*t<((a+1)*(b+1):ℕ):=by push_cast; nlinarith
 refine ⟨cap,?_,?_⟩
 · exact_mod_cast (mt.trans cap:(M:ℝ)*t<((a+1)*(b+1):ℕ))
 · have lb:1≤b:=hM.trans_le hm
   have upper:M*t≤a*(b+1):=by exact_mod_cast (mt.le.trans ca)
   have f:=xfq hM a b
   have:a*(b+1)≤4*a*b+3*b:=by nlinarith [mD a lb]
   exact (Nat.mul_lt_mul_left hM).mp (upper.trans_lt (this.trans_lt f))
lemma xnj (H H₀ τ R:ℝ) (M b:ℕ)
   (h₀:0<H₀) (hh:H₀≤H) (hτ:0<τ) (hR:1<R) (hM:0<M) (hm:M≤b) :
   let t:=xjy τ H
   let a:=xbi R M b t
   let T:=xbx M a b
   let Tmin:=τ*H₀
   let abar:=R*M/(b+1)+1/Tmin
   Tmin≤t∧(t:ℝ)≤(τ+1/H₀)*H∧(a:ℝ)≤abar*t ∧
     (T:ℝ)≤((4*abar*b+3*b/Tmin)/M+1/Tmin)*t ∧
     ((M*t:ℕ):ℝ)/(((a+1)*(b+1):ℕ)-(M*t:ℕ):ℝ)≤1/(R-1):=by
 intro t a T Tmin abar
 have hp:=h₀.trans_le hh
 have tpos:0<Tmin:=m4 hτ h₀
 have th:τ*H≤(t:ℝ):=lL _
 have tl:Tmin≤t:=(me hh hτ.le).trans th
 have tu:(t:ℝ)<τ*H+1:=bS (mo hτ.le hp.le)
 have hra:0≤R:=l8 zo hR.le
 have av:=bS (show 0≤R*M*t/(b+1) by positivity)
 change (a:ℝ)<R*M*t/(b+1)+1 at av
 have one:1≤1/Tmin*t:=by rw [dm]; exact (ld tpos).mpr (by linarith)
 have af:(a:ℝ)≤abar*t:=by
   dsimp only [abar]; rw [a6]; linarith only [av,one,show R*M*t/(b+1)=R*M/(b+1)*t by ring]
 have mpos:0<(M:ℝ):=by exact_mod_cast hM
 have hti:0<t:=by exact_mod_cast tpos.trans_le tl
 obtain ⟨cap,cap',_⟩:=xjw R M b t hR hM hm hti
 change R*M*t<((a+1)*(b+1):ℕ) at cap
 change M*t<(a+1)*(b+1) at cap'
 refine ⟨tl,?_,af,?_,?_⟩
 · rw [a6,dm]
   linarith only [tu,show 1≤1*H/H₀ by rw [oe]; exact (one_le_div h₀).mpr hh]
 · have de:=Nat.div_mul_le_self (4*a*b+3*b) M
   have dreal:((T:ℝ)-1)*M≤4*(a:ℝ)*b+3*b:=by
     dsimp only [T,xbx]; push_cast; simp only [bL]; exact_mod_cast de
   have bpos:0≤(b:ℝ):=c0 _
   have x:=mg af (mo (by norm_num:(0:ℝ)≤4) bpos)
   have y:=mg one (mo (by norm_num:(0:ℝ)≤3) bpos)
   rw [a6,dm]
   apply (mul_le_mul_iff_left₀ mpos).mp
   rw [a6,d4 _ mpos.ne']
   nlinarith [mg one mpos.le,
     show 3*(b:ℝ)/Tmin*t=1/Tmin*t*(3*b) by ring]
 · have dc:(0:ℝ)<((a+1)*(b+1):ℕ) - ((M*t:ℕ):ℝ):=by
     exact_mod_cast (sG.mpr (show ((M*t:ℕ):ℤ)<((a+1)*(b+1):ℕ) by exact_mod_cast cap'))
   rw [dA dc (sG.mpr hR),oe]
   push_cast at *; nlinarith only [cap]
end G0
end
section
namespace G0
open Finset Submodule
def y6 {K:Type*} [Fe K] {L:ℕ} (φ:K →+* ℂ) :
   (Fi L→K) →ₛₗ[φ] Eu ℂ (Fi L) where
 toFun v:=Wi 2 (fun i => φ (v i))
 map_add' a b:=by ext i; exact m7 φ _ _
 map_smul' a b:=by ext i; exact ma φ _ _
lemma xe5 {K:Type*} [Fe K] {L N:ℕ}
   (φ:K →+* ℂ) (A:Mt (Fi L) (Fi N) K) (full:A.rank=L) :
   ∃ e:Fi L ↪o Fi N,
     (A.submatrix id e).det≠0 ∧
     ∀ (q:ℕ) (i:Fi N),i.val<q →
       y6 φ (A.col i)∈Su ℂ
         ((fun j => y6 φ (A.col (e j))) '' {j | (e j).val<q}):=by
 classical
 have allCols:Su K (rg A.col)=⊤:=by
   apply Submodule.eq_top_of_finrank_eq
   simpa [Matrix.rank_eq_finrank_span_cols] using full
 have pivot:=xjd A.col allCols
 rw [show Mo K (Fi L→K)=L by simp] at pivot
 obtain ⟨e,b,basis,prefixes⟩:=pivot
 refine ⟨e,?_,?_⟩
 · apply Matrix.nonsingular_iff_det_ne_zero.mp
   apply Matrix.Nonsingular.of_linearIndependent_col
   convert! b.linearIndependent using 1
   exact fu (fun j => (basis j).symm)
 · intro q i hq
   let S:=Su ℂ ((fun j => y6 φ (A.col (e j))) '' {j | (e j).val<q})
   change A.col i∈S.comap (y6 φ)
   have inc:Su K (A.col '' {u:Fi N | u.val<q})≤S.comap (y6 φ):=by
     rw [← prefixes q]
     apply So.mpr
     rintro _ ⟨_,⟨⟨j,rfl⟩,hj⟩,rfl⟩
     exact Sm ⟨j,hj,rf⟩
   exact inc (Sm ⟨i,hq,rf⟩)
lemma xj8 {K:Type*} [Fe K] {L N:ℕ}
   (φ:K →+* ℂ) (A:Mt (Fi L) (Fi N) K) (e:Fi L ↪o Fi N)
   (prefixes:∀ (q:ℕ) (i:Fi N),i.val<q →
     y6 φ (A.col i)∈Su ℂ
       ((fun j => y6 φ (A.col (e j))) '' {j | (e j).val<q}))
   (j:Fi L) (v:Eu ℂ (Fi L))
   (hv:v∈Su ℂ ((fun i => y6 φ (A.col i)) '' {i | i<e j})) :
   ∃ c:Fi L→ℂ,∑ i∈Iio j,c i • y6 φ (A.col (e i))=v:=by
 apply (Submodule.mem_span_image_finset_iff_exists_fun' ..).mp
 refine (So.mpr ?_:Su ℂ _≤Su ℂ _) hv
 rintro _ ⟨i,hi,rfl⟩
 have h:=prefixes (e j).val i hi
 simpa [Set.Iio_def] using h
lemma xif {L N:ℕ} (e:Fi L ↪o Fi N) (cut:ℕ) :
   (ui.filter (fun j => (e j).val<cut)).card≤cut:=by
 classical
 let S:=ui.filter (fun j => (e j).val<cut)
 let f (j:S):Fi cut:=⟨e j.val,(mi.mp j.prop).2⟩
 have inj:Ij f:=by
   intro a b eqn
   apply Sb
   apply e.injective
   exact Fx (cA (fun k:Fi cut => k.val) eqn)
 change S.card≤cut
 simpa only [fy,Fp] using Fintype.card_le_of_injective f inj
lemma xik {M T:ℕ} (r r':Fi M) {l t:Fi T} (h:l<t) :
   fi (l,r)<fi (t,r'):=by
 change r.val+M*l.val<r'.val+M*t.val
 have step:=mD M (show l.val+1≤t.val from h)
 rw [mX,mY] at step
 omega
lemma xit {K:Type*} [Fe K] {L N:ℕ}
   (φ:K →+* ℂ) (A:Mt (Fi L) (Fi N) K) (raw:ℕ→Fi N) (weight:ℕ→ℂ)
   (t:ℕ) (v:Eu ℂ (Fi L)) {B:ℝ} (hB:0≤B)
   (entry:∀ i,‖v i - ∑ l∈ra (t+1),weight l*φ (A i (raw l))‖≤B) :
   ‖v - ∑ l∈ra (t+1),weight l • y6 φ (A.col (raw l))‖≤ s0 L*B:=by
 apply (qa _ hB ?_).trans_eq (by simp)
 intro i
 change ‖EuclideanSpace.projₗ i (v - _)‖≤B
 simp only [mb,mM,map_smul]
 exact entry i
lemma xch {L N:ℕ} (f:Fi N→Eu ℂ (Fi L))
   (e:Fi L ↪o Fi N) (cut t:ℕ) (idx:ℕ→Fi N) (weight:ℕ→ℂ)
   (prefixes:∀ i:Fi N,i.val<cut→f i∈Su ℂ
     ((f ∘ e) '' {j | (e j).val<cut})) (lower:∀ l≤t,(idx l).val<cut)
   (v:Eu ℂ (Fi L)) {B:ℝ}
   (err:‖v - ∑ l∈ra (t+1),weight l • f (idx l)‖≤B) :
   ∃ w∈Su ℂ ((f ∘ e) '' {j | (e j).val<cut}),‖v-w‖≤B:=by
 refine ⟨_,Sd _ ?_,err⟩
 exact fun l hl => Sl _ _ (prefixes _ (lower _ (by simpa using hl)))
lemma xec {K:Type*} [Fe K] {L N:ℕ}
   (φ:K →+* ℂ) (A:Mt (Fi L) (Fi N) K) (e:Fi L ↪o Fi N)
   (prefixes:∀ (q:ℕ) (i:Fi N),i.val<q →
     y6 φ (A.col i)∈Su ℂ
       ((fun j => y6 φ (A.col (e j))) '' {j | (e j).val<q}))
   (j:Fi L) (t:ℕ) (idx:ℕ→Fi N) (weight:ℕ→ℂ) (v:Eu ℂ (Fi L))
   {B:ℝ} (pivot:idx t=e j) (lower:∀ l<t,idx l<e j)
   (err:‖v - ∑ l∈ra (t+1),weight l • y6 φ (A.col (idx l))‖≤B) :
   ∃ c:Fi L→ℂ,∃ residual:Eu ℂ (Fi L),‖residual‖≤B ∧
     v=(∑ i∈Iio j,c i • y6 φ (A.col (e i))) +
       weight t • y6 φ (A.col (e j))+residual:=by
 let w:=∑ l∈ra t,weight l • y6 φ (A.col (idx l))
 have hw:w∈Su ℂ ((fun i => y6 φ (A.col i)) '' {i | i<e j}):=by
   apply Sd
   exact fun l hl => Sl _ _ (Sm ⟨_,lower _ (mr.mp hl),rf⟩)
 obtain ⟨c,dec⟩:=xj8 φ A e prefixes j w hw
 refine ⟨c,_,err,?_⟩
 rw [dec,sB,pivot]
 abel
def xbh {K:Type*} {a b M T:ℕ}
   (A:Mt (Fi M × Fi T) (xcd a b) K) :
   Mt (Fi ((a+1)*(b+1))) (Fi (T*M)) K :=
 A.transpose.submatrix fi.symm (fi.symm.trans (Equiv.prodComm _ _))
lemma xfy {K:Type*} [Fe K] {a b M T:ℕ}
   (A:Mt (Fi M × Fi T) (xcd a b) K) :
   (xbh A).rank=A.rank:=by
 rw [xbh,Matrix.rank_submatrix,Matrix.rank_transpose]
end G0
end
section
namespace G0
open Real
lemma xa3 {x t u v s:ℝ}
   (hx:0<x) (hxt:x≤t) (hs:0≤ s)
   (growth:l0 v≤l0 u+s*l0 (t/x)) (small:s≤l0 u) :
   l0 v/t≤l0 u/x:=by
 have ht:=hx.trans_le hxt
 have ratio:1≤t/x:=(one_le_div hx).mpr hxt
 have tangent:=ly (ds ht hx)
 have bound:l0 v≤l0 u+l0 u*(t/x - 1) :=
   growth.trans (aW ((me tangent hs).trans
     (mg small (sg.mpr ratio))) _)
 rw [dA ht hx]
 have id:(l0 u+l0 u*(t/x-1))*x=l0 u*t:=by field_simp; ring
 exact (mg bound hx.le).trans_eq id
lemma xjb {x t A a b:ℝ} (hx:0<x) (hxt:x≤t)
   (hA:0≤A) (ha:0≤a) (hb:0<b+1) (xhf:a≤A*t)
   (small:1≤l0 ((A*x+1)*(b+1))) :
   l0 ((a+1)*(b+1))/t≤l0 ((A*x+1)*(b+1))/x:=by
 have ht:=hx.trans_le hxt
 have hu:0<(A*x+1)*(b+1):=m4 (by positivity) hb
 have hv:0<(a+1)*(b+1):=m4 (by positivity) hb
 apply xa3 hx hxt zo _ small
 rw [oe,← ll hu.ne' (ds ht hx).ne']
 apply l5 hv
 rw [← my,ld hx]
 nlinarith [mg (mg xhf hx.le) hb.le,
   mg hxt hb.le]
lemma xk0 {x t N:ℝ} (hx:0<x) (hxt:x≤t) (hN:0<N)
   (small:2≤l0 (2*N*x^2)) :
   l0 (2*N*t^2)/t≤l0 (2*N*x^2)/x:=by
 have ht:=hx.trans_le hxt
 apply xa3 hx hxt (by norm_num:(0:ℝ)≤2) _ small
 rw [ll (by positivity:2*N≠0) (pe 2 ht.ne'),
   ll (by positivity:2*N≠0) (pe 2 hx.ne'),l2,l2,
   lj ht.ne' hx.ne']
 push_cast
 linarith
lemma xk1 {x t τ H h b a A k z ell lx lc:ℝ}
   (hx:0<x) (hxt:x≤t) (hτ:0<τ) (htH:τ*H≤t)
   (hh:h≤H) (hb:0≤b) (hk:k≤t*z) (ha:a≤A*t)
   (hl:0≤ell) (hX:0≤lx) (hlc:0≤lc) :
   k*ell+a*lx+b*(h+lc)≤t*(z*ell+A*lx+b/τ+b*lc/x):=by
 have bh:b*h≤t*(b/τ):=by
   rw [← my,ld hτ]
   nlinarith [me ((me hh hτ.le).trans htH) hb]
 have last:b*lc≤t*(b*lc/x):=by
   rw [← my,ld hx]
   nlinarith [mg hxt (mo hb hlc)]
 nlinarith only [bh,last,mg hk hl,mg ha hX]
lemma xgh {t d q Q Φ Φ₀ ρ h h₀ i L v:ℝ}
   (ht:0≤t) (hd:0≤d) (hq:0≤q) (hcap:q≤Q)
   (positive₀:0≤h₀) (positiveI:0≤ i) (positiveV:0≤v)
   (late:Φ≤t*h) (early:Φ₀≤t*h₀) (initial:ρ≤t*i) (dimension:l0 L≤t*v) :
   d*(Φ+q*Φ₀)+q*ρ+(1+q)*(d+1)/2*l0 L ≤
     t*(d*(h+Q*h₀)+Q*i+(1+Q)*(d+1)*v/2):=by
 have e:=me early hq |>.trans
   (mg hcap (mo ht positive₀))
 have a:=me initial hq |>.trans
   (mg hcap (mo ht positiveI))
 have b:=me dimension (by positivity:0≤(1+q)*(d+1)/2) |>.trans
   (mg (by nlinarith [mg hcap (by positivity :
       0≤d+1)] :
     (1+q)*(d+1)/2≤(1+Q)*(d+1)/2) (mo ht positiveV))
 nlinarith only [a,b,me (a1 late e) hd]
lemma xlx {ι:Type*} (I:Fn ι) (nodes:ι→ℂ)
   (r R₀ R₁ L S₁ S₂ x:ℝ) (t:ℕ)
   (hI:I.Nonempty) (hx:0<x) (hxt:x≤t) (ht:0<t)
   (small:2≤l0 (2*(I.card:ℝ)*x^2)) :
   l0 (xa9 I nodes r R₀ R₁ L S₁ S₂ t) ≤
     t*(Ma (x7 I nodes r L R₀) (x7 I nodes r L R₁-y1 I nodes r R₀ R₁) +
       S₁/2+S₂/4+l0 (2*(I.card:ℝ)*x^2)/x):=by
 classical
 rw [xoy _ _ _ _ _ _ _ _ _ hI ht]
 conv_rhs => rw [mA]
 apply aW
 have bound:=xk0 hx hxt (c3.mpr (c5.mpr hI)) small
 have hpos:0<(t:ℝ):=c3.mpr ht
 simpa [mc] using (df hpos).mp bound
lemma xbq
   {t x H c S δ P cost gain growth err₀ err₁ M G E₀ E₁:ℝ}
   (hx:0<x) (hxt:x≤t) (hc:0<c) (height:t≤c*H) (hS:0≤S)
   (distance:0≤δ)
   (det:ep (-P)≤ep (-gain*t)*M+δ*(G*E₀+E₁))
   (hP:P≤t*cost) (outer:M≤ep (t*growth))
   (early:G*E₀≤ep (t*err₀)) (late:E₁≤ep (t*err₁))
   (margin₁:cost+growth+l0 3/x<gain)
   (margin₂:cost+Ma err₀ err₁+l0 3/x<S/c) :
   ep (-S*H)<δ:=by
 by_contra! close
 have ht:=hx.trans_le hxt
 have reserve:l0 3≤t*(l0 3/x):=by
   rw [← my,ld hx]
   nlinarith [mg hxt (l1 (by norm_num:(1:ℝ)≤3))]
 have scaled:t*(S/c)≤S*H:=by
   rw [← my,df hc]
   nlinarith [mg height hS]
 have third {v:ℝ} (hv:v< -P-l0 3):ep v<ep (-P)/3:=by
   calc ep v<ep (-P - l0 3):=ee.mpr hv
        _=ep (-P)/3:=by rw [exp_sub,eg (by norm_num:(0:ℝ)<3)]
 have out:ep (-gain*t)*M<ep (-P)/3:=by
   apply lE (me outer (eo _).le)
   rw [← ea]
   apply third
   nlinarith [mJ margin₁ ht]
 have errors {y e:ℝ} (up:y≤ep (t*e)) (lemax:e≤Ma err₀ err₁) :
     δ*y<ep (-P)/3:=by
   apply lE ((me up distance).trans
     (mg close (eo _).le))
   rw [← ea]
   apply third
   nlinarith [mJ margin₂ ht,me lemax ht.le]
 have a:=errors early (la _ _)
 have b:=errors late (lh _ _)
 rw [mA] at det
 linarith
end G0
end
section
open scoped ContDiff
namespace G0
open Finset NumberField
def qk (M T:ℕ) [NZ M] [NZ T] (i:ℤ × ℤ) (l:ℕ):Fi (T*M) :=
 fi (Fo T l,Fo M (i.2+(M/2:ℕ)).toNat)
lemma xki {M T t₀:ℕ} [NZ M] [NZ T] (ord:t₀≤T)
   (s:ℤ × ℤ) {l:ℕ} (hl:l<t₀):(qk M T s l).val<M*t₀:=by
 change (Fo M _).val+M*(l%T)<M*t₀
 rw [mP (hl.trans_le ord)]
 have h:=mD M (show l+1≤t₀ from hl)
 rw [mX,mY] at h
 omega
lemma xcl (hex:Bo) {M W T t₀:ℕ} [NZ M] [NZ T]
   (odd:M % 2=1) (size:3≤M) (width:M≤W)
   (i:Fi (T*M)) (afterCut:M*t₀≤ i.val) :
   ∃ s∈xq hex M W,∃ t<T,t₀≤t∧qk M T s t=i ∧
     ∀ l<t,qk M T s l< i:=by
 obtain ⟨⟨t,r⟩,rfl⟩:=fi.surjective i
 let n:ℤ:=(r.val:ℤ)-(M/2:ℕ)
 have hi:n≤(M/2:ℕ):=by dsimp [n]; omega
 have lo:-(↑(M/2):ℤ)≤n:=by dsimp [n]; omega
 obtain ⟨s,hs⟩:=xnx hex odd size width n lo hi
 have rr:Fo M (n+(M/2:ℕ)).toNat=r:=by
   apply Fx
   dsimp only [n]
   simp [Fo,mP r.isLt]
 have eqn:qk M T (s,n) t.val=fi (t,r):=by
   unfold qk
   rw [rr]
   congr 2
   exact Fx (mP t.isLt)
 refine ⟨(s,n),hs,t.val,t.isLt,?_,eqn,?_⟩
 · by_contra! lt
   have h:=mD M (show t.val+1≤t₀ from lt)
   rw [mX,mY] at h
   change M*t₀≤r.val+M*t.val at afterCut
   omega
 · intro l hl
   unfold qk
   rw [rr]
   apply xik
   exact (mP (hl.trans t.isLt)).trans_lt hl
lemma xal {K ι:Type*} [Fe K] [Nb K] [Dd ι]
   {L N cap T t₀:ℕ} (φ:K →+* ℂ) (A:Mt (Fi L) (Fi N) K)
   (full:A.rank=L) (hcap:cap<L) (orders:t₀≤T)
   (d Φ₀ Φ ρ:ℝ) (hd:(Mo ℚ K:ℝ)≤d) (hΦ₀:0≤Φ₀) (hρ:0≤ρ)
   (height₀:∀ i:Fi N,i.val<cap→xm (A.col i)≤Φ₀)
   (height₁:∀ i:Fi N,cap≤ i.val→xm (A.col i)≤Φ)
   (earlyNorm:∀ (i:Fi N),i.val<cap→∀ k,‖φ (A k i)‖≤ep ρ)
   (I:Fn ι) (nodes:ι→ℂ) (r R₀ R₁ Lstar S₁ S₂ M₁ δ E₀ E₁:ℝ)
   (hN:2≤I.card) (hr:0≤r) (inner:r+1≤R₀) (radii:R₀<R₁)
   (hδ:0≤δ) (hE₀:0≤E₀) (hE₁:0≤E₁) (hM:0<M₁)
   (inside:∀ s∈I,‖nodes s‖≤r)
   (sep:∀ s∈I,∀ a∈I.erase s,2≤‖nodes s-nodes a‖)
   (logs:∀ s∈I,Lstar≤∑ a∈I.erase s,l0 ‖nodes s-nodes a‖)
   (sum₁:∀ s∈I,∑ a∈I.erase s,‖nodes s-nodes a‖⁻¹≤S₁/2)
   (sum₂:∀ s∈I,∑ a∈I.erase s,(‖nodes s-nodes a‖⁻¹)^2≤S₂/4)
   (F:ℂ→Eu ℂ (Fi L)) (smooth:CD ℂ ∞ F)
   (outer:∀ z:ℂ,‖z‖=R₁→∀ k,‖F z k‖≤M₁)
   (idx:ι→ℕ→Fi N) (weight:ι→ℕ→ℕ→ℂ)
   (earlyIdx:∀ s∈I,∀ l<t₀,(idx s l).val<cap)
   (laterIdx:∀ i:Fi N,cap≤ i.val→∃ s∈I,∃ t<T,t₀≤t ∧
     idx s t=i∧∀ l<t,idx s l< i)
   (diag:∀ s∈I,∀ t<T,1≤‖weight s t t‖)
   (entries:∀ s∈I,∀ t<T,∀ k,
     ‖(((t.factorial:ℂ)⁻¹ • ie t F (nodes s)):Eu ℂ (Fi L)) k -
       ∑ l∈ra (t+1),weight s t l*φ (A k (idx s l))‖≤δ*(if t<t₀ then E₀ else E₁)) :
   let q:=(cap:ℝ)/((L:ℝ)-cap)
   ep (-(d*(Φ+q*Φ₀)+q*ρ+(1+q)*(d+1)/2*l0 L)) ≤
     ep (-y1 I nodes r R₀ R₁*t₀)*M₁ +
       δ*(xa9 I nodes r R₀ R₁ Lstar S₁ S₂ t₀*E₀+E₁):=by
 classical
 obtain ⟨e,nonzero,prefixes⟩:=xe5 φ A full
 let cut:=ui.filter (fun j => (e j).val<cap)
 let P:=A.submatrix id e
 have low (j:Fi L):j∈cut↔(e j).val<cap:=by simp [cut]
 have later (j:Fi L) (hj:j∉cut):cap≤(e j).val:=lK (mt (low j).mpr hj)
 have emb (j:Fi L):y6 φ (A.col (e j))=Wi 2 (fun i => φ (P i j)):=rf
 have vjet (s:ι) (hs:s∈I) (t:ℕ) (ht:t<T) :=
   xit φ A (idx s) (weight s t) t
     ((t.factorial:ℂ)⁻¹ • ie t F (nodes s))
     (mo hδ (show 0≤ if t<t₀ then E₀ else E₁ by
       split <;> assumption)) (entries s hs t ht)
 have ordered:∀ j∉cut,∀ i∈cut,i<j:=by
   intro j hj i hi
   exact e.lt_iff_lt.mp ((low i).mp hi |>.trans_le (later j hj):(e i).val<(e j).val)
 apply jb φ P nonzero cut hcap (xif e cap)
   d Φ₀ Φ ρ hd hΦ₀ hρ (fun j hj => height₀ (e j) ((low j).mp hj))
   (fun j hj => height₁ (e j) (later j hj)) ordered I nodes r R₀ R₁ Lstar S₁ S₂ M₁ δ E₀ E₁
   t₀ hN hr inner radii hδ hE₀ hE₁ hM inside sep logs sum₁ sum₂ F smooth
   (fun z hz => by simpa using qa (F z) hM.le (outer z hz))
 · intro j hj
   simpa only [emb,Fp] using qa (y6 φ
       (A.col (e j))) (eo _).le
     (earlyNorm (e j) ((low j).mp hj))
 · intro s hs l hl
   have est:=vjet s hs l (hl.trans_le orders)
   rw [i2 hl,← m1] at est
   have rep:=xch (fun i => y6 φ (A.col i)) e cap l (idx s)
     (weight s l) (prefixes cap) (fun i hi => earlyIdx s hs i (hi.trans_lt hl)) _ est
   simpa [cut,emb] using rep
 · intro j hj
   obtain ⟨s,hs,t,ht,h₀,eqn,lt⟩:=laterIdx (e j) (later j hj)
   have est:=vjet s hs t ht
   rw [ig (Nat.not_lt.mpr h₀),← m1] at est
   obtain ⟨c,v,hv,rep⟩:=xec φ A e prefixes j t (idx s) (weight s t) _
     eqn lt est
   exact ⟨s,hs,t,c,weight s t t,v,diag s hs t ht,hv,rep⟩
end G0
end
section
open Filter Complex PeriodPair LSG.W0 PowerSeries Finset
open scoped Topology
namespace G0
def xv (f:ℂ→ℂ) (z:ℂ):ℂ⟦X⟧ :=
 bz fun n => ie n f z/(n.factorial:ℂ)
@[simp] theorem coeff_analyticJet (f:ℂ→ℂ) (z:ℂ) (n:ℕ) :
   Pr n (xv f z)=ie n f z/(n.factorial:ℂ):=coeff_mk _ _
lemma q9 {f g:ℂ→ℂ} {z:ℂ} (h:f =ᶠ[𝓝 z] g) :
   xv f z=xv g z:=by
 ext n
 rw [coeff_analyticJet,coeff_analyticJet,h.iteratedDeriv_eq n]
lemma k3 (f:ℂ→ℂ) (z:ℂ) :
   Pd _ (xv f z)=xv (di f) z:=by
 ext n
 simp only [Pv,coeff_analyticJet,Nat.factorial_succ,c7,
   iR]
 field_simp ; push_cast ; ring
lemma xah {f g:ℂ→ℂ} {z:ℂ} (hf:Aa ℂ f z)
   (hg:Aa ℂ g z):xv (f*g) z=xv f z*xv g z:=by
 ext n
 simp only [coeff_analyticJet,iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
   sy,P2,Fs]
 apply s9 rf
 intro i hi
 rw [Nat.cast_choose _ (by grind)]
 field_simp [fa]
lemma yw (f:ℂ→ℂ) (c z:ℂ) :
   xv (fun w => c*f w) z=Pw c*xv f z:=by
 ext n
 simp only [pC,coeff_analyticJet,iD]
 ring
lemma kx {f g:ℂ→ℂ} {z:ℂ} (hf:Aa ℂ f z) (hg:Aa ℂ g z) :
   xv (f+g) z=xv f z+xv g z:=by
 ext n
 simp [coeff_analyticJet,iteratedDeriv_add hf.contDiffAt hg.contDiffAt,add_div]
@[simp] theorem analyticJet_const (c z:ℂ):xv (fun _ => c) z=Pw c:=by
 ext n
 cases n <;> simp [coeff_analyticJet,iR]
lemma xcn [hc7:AD0] (s:ℂ) (hs:s∈CM.xg.lattice) (t:ℕ) :
   let z:=CM.xg.ω₁/2+s
   let H:=xv (fun w => CM.xg.weierstrassP w-1) z
   let V:=xv (fun w => -I/4*CM.xg.derivWeierstrassP w) z
   jetMass 16 t H≤1/8∧jetMass 16 t V≤1/8:=by
 let L:=CM.xg
 let z:=L.ω₁/2+s
 let x:=L.weierstrassP
 let y:=L.derivWeierstrassP
 let h:ℂ→ℂ:=fun w => x w-1
 let v:ℂ→ℂ:=fun w => -I/4*y w
 have hz:z∉L.lattice:=fun H => L.ω₁_div_two_notMem_lattice (by simpa [z] using sF H hs)
 have hx:x z=1:=(L.weierstrassP_add_coe (L.ω₁/2) ⟨s,hs⟩).trans CM.z4.1
 have hy:y z=0:=(L.derivWeierstrassP_add_coe (L.ω₁/2) ⟨s,hs⟩).trans CM.z4.2
 have hh:Aa ℂ h z:=(L.analyticOnNhd_weierstrassP z hz).sub ay
 change jetMass 16 t (xv h z)≤1/8∧jetMass 16 t (xv v z)≤1/8
 apply xfl
 · simp [h,hx]
 · simp [v,hy]
 · rw [k3,← yw]
   apply q9
   filter_upwards [(x3 L).mem_nhds hz] with w hw
   rw [((za L hw).sub_const 1).deriv]
   unfold v y
   linear_combination (L.derivWeierstrassP w)*Iq
 · have eqn:di v =ᶠ[𝓝 z] fun w => -I *
       (((fun _:ℂ => (1:ℂ))+(fun w => 3*h w)+(fun w => (3/2:ℂ)*(h*h) w)) w):=by
     filter_upwards [(x3 L).mem_nhds hz] with w hw
     rw [((z9 L hw).const_mul (-I/4)).deriv,CM.zb.1]
     simp [h,x]
     ring
   have h₀:Aa ℂ (fun _:ℂ => (1:ℂ)) z:=ay
   have h₁:Aa ℂ (fun w => 3*h w) z:=ay.mul hh
   have h₂:Aa ℂ (fun w => (3/2:ℂ)*(h*h) w) z:=ay.mul (hh.mul hh)
   rw [k3,q9 eqn,yw,
     kx (h₀.add h₁) h₂,kx h₀ h₁,analyticJet_const,
     yw,yw,xah hh hh,sq]
end G0
end
section
namespace G0
open Filter Complex PeriodPair LSG.W0 PowerSeries
open scoped Topology
lemma qg {a:ℂ⟦X⟧} (ha:Ps a=0)
   (f:ℂ⟦X⟧):Ps (Pu a f)=Ps f:=by
 have h:Ps (Pu a (f - Pw (Ps f)))=0 :=
   constantCoeff_subst_eq_zero ha _ (by simp)
 rw [subst_sub (HasSubst.of_constantCoeff_zero ha),mb] at h
 have e:Pu a (Pw (Ps f))=Pw (Ps f):=subst_C _
 rwa [e,constantCoeff_C,s5] at h
lemma vm {f:ℂ→ℂ} {z:ℂ} (hf:Aa ℂ f z) (n:ℕ) :
   xv (f^n) z=xv f z^n:=by
 induction n with
 | zero =>
   rw [pow_zero,pow_zero]; change xv (fun _ => (1:ℂ)) z=1
   rw [analyticJet_const,m6]
 | succ n ih => rw [pc,pc,xah (hf.pow n) hf,ih]
lemma xbw (L:Pe) (θ z:ℂ) (hz:z∉L.lattice) :
   Pd _ (xv (fun w => (zeta L w-θ*w)/I) z) =
     Pw I*(Pw θ+xv L.weierstrassP z):=by
 rw [k3]
 have h:di (fun w => (zeta L w-θ*w)/I) =ᶠ[𝓝 z]
     fun w => I*(((fun _:ℂ => θ)+L.weierstrassP) w):=by
   filter_upwards [(x3 L).mem_nhds hz] with w hw
   have eqd:Ha (fun v => (zeta L v-θ*v)/I) ((-L.weierstrassP w-θ*1)/I) w :=
     (((hasDerivAt_zeta L hw).sub ((h7 w).const_mul θ)).div_const I)
   rw [eqd.deriv]
   simp only [Pi.add_apply,m5]
   field_simp
   linear_combination -(θ+L.weierstrassP w)*Iq
 rw [q9 h,yw,
   kx ay (L.analyticOnNhd_weierstrassP z hz),analyticJet_const]
private lemma xj2 [hc7:AD0] {z:ℂ} (hz:z∉CM.xg.lattice) :
   let L:=CM.xg
   let x:=xv L.weierstrassP z
   let V:=xv (fun u => -I/4*L.derivWeierstrassP u) z
   4*V^2=x-x^3∧2*Pd _ V= -Pw I*(3*x^2-1):=by
 intro L x V
 have hx:=L.analyticOnNhd_weierstrassP z hz
 have hy:=L.analyticOnNhd_derivWeierstrassP z hz
 have he:(L.derivWeierstrassP^2) =ᶠ[𝓝 z]
     (fun u => (4:ℂ)*(L.weierstrassP^3) u)+(fun u => (-4:ℂ)*L.weierstrassP u):=by
   filter_upwards [(x3 L).mem_nhds hz] with u hu
   simpa [L,CM.zb.1,CM.zb.2,sE] using
       L.derivWeierstrassP_sq u hu
 have h4:Aa ℂ (fun u => (4:ℂ)*(L.weierstrassP^3) u) z:=ay.mul (hx.pow 3)
 have hn:Aa ℂ (fun u => (-4:ℂ)*L.weierstrassP u) z:=ay.mul hx
 have hc:Pw (-I/4)^2=(Pw (-1/16):ℂ⟦X⟧):=by
   rw [← m3]; congr 1; linear_combination Iq/16
 constructor
 · dsimp only [V,x]; rw [yw,mw,hc,← vm
     hy,q9 he,
     kx h4 hn,yw,yw,vm hx]
   have h16:(Pw (-1/16:ℂ):ℂ⟦X⟧)*16=-1:=by
     rw [← mN (Pw (R:=ℂ)) 16,← ma]; norm_num
   simp only [mj,mN]
   linear_combination ((xv L.weierstrassP z)^3-xv L.weierstrassP z)*h16
 · have hd:di (fun u => -I/4*L.derivWeierstrassP u) =ᶠ[𝓝 z]
       fun u => (-I/4)*(((fun u => (6:ℂ)*(L.weierstrassP^2) u)+fun _:ℂ => (-2:ℂ)) u):=by
     filter_upwards [(x3 L).mem_nhds hz] with u hu
     rw [((z9 L hu).const_mul (-I/4)).deriv,CM.zb.1]
     simp; ring
   have h6:Aa ℂ (fun u => (6:ℂ)*(L.weierstrassP^2) u) z :=
     ay.mul (hx.pow 2)
   dsimp only [V,x]; rw [k3,q9 hd,yw,
     kx h6 (ay (v:=(-2:ℂ))),yw,vm
         hx,analyticJet_const]
   have hI:Pw (-I/4)*4=(-Pw I:ℂ⟦X⟧):=by
     rw [← mN (Pw (R:=ℂ)) 4,← ma,← mj]; congr 1; ring
   simp only [mj,mN]
   linear_combination (3*x^2-1)*hI
private lemma xi6 (V x:ℂ⟦X⟧) (hV:Ps V=0)
   (hx:Ps x=1) (hc:4*V^2=x - x^3)
   (hd:2*Pd _ V=-Pw I*(3*x^2 - 1)) :
   Pu V (x6.map (cR ℂ))=x ∧
   Pu V (zy.map (cR ℂ))*Pd _ V= -Pw I:=by
 let h:=pH hV
 let φ:=(Pt (R:=ℂ) h).toRingHom.comp (P1 (cR ℂ))
 have app (v:ℤ⟦X⟧):φ v=Pu V (v.map (cR ℂ)):=by
   simp only [φ,RingHom.comp_apply,AH,RingHom.coe_coe,Pb]
 let T:=φ x9
 have h₀:Ps T=0:=by
   rw [show T=_ from app x9,
     show Ps (Pu V (x9.map (cR ℂ))) =
       Ps (x9.map (cR ℂ)) from
           qg hV _,
     ← Pc,Pf,Pc,
         wh,m8]
 have hX:φ PS=V:=by rw [app,map_X,subst_X h]
 have cubic:=cA φ wy
 simp only [ma,mb,m6,mN,m3,hX] at cubic
 change T*(1-T)*(1-2*T)=V^2 at cubic
 let y:=1-2*T
 have key:(x-y)*(x^2+x*y+y^2-1)=0:=by dsimp only [y]; linear_combination hc+4*cubic
 have nz:x^2+x*y+y^2-1≠0:=by
   intro he
   have contra:=cA (Ps (R:=ℂ)) he
   norm_num [y,hx,h₀] at contra
 have xy:=s5.mp ((mq.mp key).resolve_right nz)
 have jac:=cA φ jm
 simp only [w8,ma,mb,m7,m6,mN,m3] at jac
 rw [← app,← app,xy]
 constructor
 · simp only [y,T,x6,mb,ma,m6,mN]
 · rw [xy] at hd
   change (1-6*T+6*T^2)*φ zy=1 at jac
   dsimp only [y] at hd
   apply aB (show (2:ℂ⟦X⟧)≠0 by
     intro eq
     have bad:=cA (Ps (R:=ℂ)) eq
     simp only [mN,m8] at bad
     norm_num at bad)
   linear_combination (φ zy)*hd - 2*Pw I*jac
lemma xe2 [hc7:AD0] (m n:ℤ) :
   let L:=CM.xg
   let z:=L.ω₁/2+((m:ℂ)*L.ω₁+n*L.ω₂)
   let θ:=(p0:ℂ)/(LSG.L0.varpi:ℂ)^2
   let V:=xv (fun u => -I/4*L.derivWeierstrassP u) z
   xv L.weierstrassP z=Pu V (x6.map (cR ℂ)) ∧
   xv (fun w => (zeta L w-θ*w)/I) z =
     Pu V (xw n ((p0:ℂ)/LSG.L0.varpi) θ):=by
 intro L z θ V
 have hs:(m:ℂ)*L.ω₁+(n:ℂ)*L.ω₂∈L.lattice:=PP.mpr ⟨m,n,rf⟩
 have hz:z∉L.lattice:=fun q => L.ω₁_div_two_notMem_lattice (by simpa [z] using sF q hs)
 have hv:Ps V=0:=by
   rw [← Pc]
   simp [V,z,L.derivWeierstrassP_add_coe (L.ω₁/2) ⟨_,hs⟩,CM.z4.2,L]
 have hx:Ps (xv L.weierstrassP z)=1:=by
   rw [← Pc]
   simp [z,L.weierstrassP_add_coe (L.ω₁/2) ⟨_,hs⟩,CM.z4.1,L]
 obtain ⟨sq,der⟩:=xj2 hz
 obtain ⟨hor,jac⟩:=xi6 V _ hv hx sq der
 refine ⟨hor.symm,xd7 ?_ ?_⟩
 · have h:=pH hv
   rw [xbw L θ z hz,derivative_subst h,qw,
     ← Pb (R:=ℂ) h,mj,ma,m7,
     show (Pt (R:=ℂ) h) (Pw θ)=Pw θ from (Pt h).commutes θ]
   simp only [Pb,hor,n5,m1,jac]
   ring
 · have cs:Ps (Pu V (xw n ((p0:ℂ)/LSG.L0.varpi) θ)) =
       Ps (xw n ((p0:ℂ)/LSG.L0.varpi) θ) :=
     qg hv _
   rw [PC,cs,← Pc,←
       Pc]
   simpa [z,L,θ,xw] using CM.xbf m n
lemma xhs (L:Pe) (θ z:ℂ) (hz:z∉L.lattice)
   (V x Z:ℂ⟦X⟧) (hv:Pr 0 V=0)
   (hx:xv L.weierstrassP z=Pu V x)
   (hZ:xv (fun w => (zeta L w - θ*w)/I) z=Pu V Z)
   {a b i j:ℕ} (hi:i≤a) (hj:j≤b) (t:ℕ) :
   let S:=xv (x4 L) z^(2*a+b)
   Pr t (xv (zp L θ a b i j) z) =
     ∑ l∈ra (t+1),Pr t (S*V^l)*Pr l (x^i*Z^j):=by
 intro S
 let f:ℂ→ℂ:=fun w => (zeta L w-θ*w)/I
 have hs:=(yg L).analyticAt z
 have hp:=L.analyticOnNhd_weierstrassP z hz
 have hf:Aa ℂ f z:=by
   have hζ:=(v6 L).analyticAt ((x3 L).mem_nhds hz)
   exact (hζ.sub (ay.mul analyticAt_id)).div ay Iz
 have eqn:zp L θ a b i j =ᶠ[𝓝 z] (x4 L)^(2*a+b)*L.weierstrassP^i*f^j:=by
   filter_upwards [(x3 L).mem_nhds hz] with w hw
   exact xjl L θ hi hj hw
 have hc:Ps V=0:=by rwa [← Pc]
 have h:=pH hc
 rw [q9 eqn,xah ((hs.pow _).mul (hp.pow _)) (hf.pow _),
   xah (hs.pow _) (hp.pow _),vm hs,vm hp,vm
       hf,hx]
 change Pr t (S*Pu V x^i*xv (fun w => (zeta L w-θ*w)/I) z^j)=_
 rw [hZ,m1,← xj4 S V _ hv,← Pb (R:=ℂ) h,
   ma (Pt (R:=ℂ) h),m3 (Pt (R:=ℂ) h),m3 (Pt (R:=ℂ) h)]
end G0
end
section
namespace G0
open Complex PeriodPair LSG.W0 PowerSeries Finset
lemma xh1 (L:Pe) (θ z:ℂ) (hz:z∉L.lattice)
   (V x Z:ℂ⟦X⟧) (hv:Pr 0 V=0)
   (hx:xv L.weierstrassP z=Pu V x)
   (hZ:xv (fun w => (zeta L w - θ*w)/I) z=Pu V Z)
   {a b i j:ℕ} (hi:i≤a) (hj:j≤b) (t:ℕ) (W R δ B:ℝ)
   (node:‖z‖+1≤R) (hW:0≤W) (hd:0≤δ) (hB:0≤B)
   (bound:∀ w:ℂ,‖w‖≤R→‖x4 L w‖≤W)
   (mass:∀ k,jetMass 16 (k+1) V≤1/8) (raw:ℕ→ℂ)
   (error:∀ l≤t,‖Pr l (x^i*Z^j)-raw l‖≤4^l*B*δ) :
   let S:=xv (x4 L) z^(2*a+b)
   ‖Pr t (xv (zp L θ a b i j) z) -
     ∑ l∈ra (t+1),Pr t (S*V^l)*raw l‖≤(8/7)*64^t*W^(2*a+b)*B*δ:=by
 intro S
 have hs:=(yg L).analyticAt z
 have hPow:∀ n,‖Pr n S‖≤16^n*W^(2*a+b):=by
   apply xkj (f:=(x4 L)^(2*a+b)) (by positivity) ((yg L).pow
       _).diffContOnCl node
   · intro w hw; simpa using po (nm _) (bound w hw) (2*a+b)
   · intro n; rw [← coeff_analyticJet,vm hs]
 have jets:=xhs L θ z hz V x Z hv hx hZ hi hj t
 change Pr t _=∑ l∈ra (t+1),Pr t (S*V^l)*Pr l (x^i*Z^j) at jets
 rw [jets,← sM]
 simp only [← mR]
 apply xjj t _ _ _ _ _ (by positivity) hB hd _ error
 intro l _
 exact xh9 S V _ (by positivity) hPow mass l t
lemma xi8 [hc7:AD0] (m n:ℤ) {a b i j:ℕ} (hi:i≤a) (hj:j≤b)
   (t:ℕ) (A₁ A₂:ℂ) (W R M δ:ℝ) :
   let L:=CM.xg
   let shift:=(m:ℂ)*L.ω₁+(n:ℂ)*L.ω₂
   let z:=L.ω₁/2+shift
   let β:=(p0:ℂ)/LSG.L0.varpi
   let θ:=(p0:ℂ)/(LSG.L0.varpi:ℂ)^2
   let V:=xv (fun u => -I/4*L.derivWeierstrassP u) z
   let S:=xv (x4 L) z^(2*a+b)
   ‖β‖≤4→‖θ‖≤4→‖A₁‖≤4→‖A₂‖≤4→‖β-A₁‖≤δ→‖θ-A₂‖≤δ →
   2*|(n:ℝ)|≤M→‖z‖+1≤R→0≤W→(∀ w:ℂ,‖w‖≤R→‖x4 L w‖≤W) →
   ‖Pr t (xv (zp L θ a b i j) z) -
     ∑ l∈ra (t+1),Pr t (S*V^l)*zj n A₁ A₂ i j l‖ ≤
     (8/7)*64^t*W^(2*a+b)*((5/4)^a*b*(4*(M+4))^b)*δ:=by
 intro L shift z β θ V S hβ hθ h₁ h₂ dx dy nr node hW bound
 have hs:shift∈L.lattice:=PP.mpr ⟨m,n,rf⟩
 have hz:z∉L.lattice:=fun q => L.ω₁_div_two_notMem_lattice (by simpa [z] using sF q hs)
 have hv:Pr 0 V=0:=by simp [V,z,L.derivWeierstrassP_add_coe (L.ω₁/2)
     ⟨shift,hs⟩,CM.z4.2,L]
 have hm:0≤M:=(by positivity:0≤2*|(n:ℝ)|).trans nr
 obtain ⟨hx,hZ⟩:=xe2 m n
 apply xh1 L θ z hz V _ _ hv hx hZ hi hj t W R δ _ node hW
   ((nm _).trans dx) (by positivity) bound (fun k =>
     (xcn shift hs (k+1)).2)
 intro l hl
 exact xj1 n β θ A₁ A₂ M δ hβ hθ h₁ h₂ dx dy nr i j a b l hi hj
end G0
end
section
namespace G0
open Complex PeriodPair LSG.W0 PowerSeries
open scoped ContDiff
def jj (L:Pe) (θ:ℂ) (a b:ℕ) (z:ℂ) :
   Eu ℂ (Fi ((a+1)*(b+1))) :=
 Wi 2 (fun i =>
   let k:=(fi:Fi (a+1) × Fi (b+1) ≃ _).symm i
   zp L θ a b k.1 k.2 z)
lemma xbd (L:Pe) (θ:ℂ) (a b:ℕ) :
   CD ℂ ∞ (jj L θ a b):=by
 apply (contDiff_piLp 2).mpr
 intro i
 exact (xbj L θ a b _ _).contDiff
lemma xi0 (L:Pe) (θ z:ℂ) (a b t:ℕ)
   (i:Fi ((a+1)*(b+1))) :
   let k:=(fi:Fi (a+1) × Fi (b+1) ≃ _).symm i
   (((t.factorial:ℂ)⁻¹ • ie t (jj L θ a b) z) :
       Eu ℂ (Fi ((a+1)*(b+1)))) i =
     Pr t (xv (zp L θ a b k.1 k.2) z):=by
 intro k
 rw [coeff_analyticJet]
 exact (j2 (EuclideanSpace.proj i) _ (xbd L θ a b) t z).symm
lemma xgx (L:Pe) (θ z:ℂ) (a b:ℕ) {R W:ℝ}
   (hz:‖z‖≤R) (hθ:‖θ‖≤2) (hW:0≤W)
   (outer:∀ u:ℂ,‖u‖≤R+1→‖x4 L u‖≤W) (i:Fi ((a+1)*(b+1))) :
   ‖jj L θ a b z i‖≤W^(2*a+b)*3^a*(1+2*R)^b:=by
 let k:=(fi:Fi (a+1) × Fi (b+1) ≃ _).symm i
 exact xgk L θ z (i:=k.1) (j:=k.2)
   (lf k.1.isLt) (lf k.2.isLt) hz hθ hW outer
lemma xmx (L:Pe) (z:ℂ) (V:ℂ⟦X⟧) (e t:ℕ)
   (h0:Pr 0 V=0) (h1:‖Pr 1 V‖=1) (sigmaLower:1≤‖x4 L z‖) :
   1≤‖Pr t (xv (x4 L) z^e*V^t)‖:=by
 rw [xhe _ _ h0,n0,np,h1,ow,m5,
   Pc,m3,← Pc,
   coeff_analyticJet]
 simpa using oo sigmaLower (n:=e)
lemma xe0 [hc7:AD0] (m n:ℤ) (e t:ℕ) :
   let L:=CM.xg
   let s:=m*L.ω₁+n*L.ω₂
   let z:=L.ω₁/2+s
   let V:=xv (fun w => -I/4*L.derivWeierstrassP w) z
   1≤‖Pr t (xv (x4 L) z^e*V^t)‖:=by
 intro L s z V
 have hs:s∈L.lattice:=PP.mpr ⟨m,n,rf⟩
 have hz:z∉L.lattice:=fun q => L.ω₁_div_two_notMem_lattice (by simpa [z] using sF q hs)
 have hx:L.weierstrassP z=1:=(L.weierstrassP_add_coe (L.ω₁/2) ⟨s,hs⟩).trans CM.z4.1
 have hy:L.derivWeierstrassP z=0:=(L.derivWeierstrassP_add_coe (L.ω₁/2) ⟨s,hs⟩).trans
     CM.z4.2
 apply xmx _ _ _ _ _ _ _ (CM.xaq m n).le
 · simp [V,hy]
 · change ‖Pr 1 (xv _ z)‖=1
   simp only [coeff_analyticJet,iteratedDeriv_one,Nat.factorial_one,c9,div_one]
   rw [((z9 L hz).const_mul (-I/4)).deriv,hx,CM.zb.1]
   norm_num [n0,ni]
end G0
end
section
namespace G0
open Complex NumberField Finset PowerSeries LSG.W0
def xbv {K:Type*} [Fe K] [Ch K] (hex sign:Bo)
   (row:ℤ) (p:Fi 2→K) (i j t:ℕ):K :=
 if hex then xpj row (if sign then 1 else -1) (p 0) (p 1) i j t
 else zj row (p 0) (p 1) i j t
def wf {K:Type*} [Fe K] [Ch K] (hex sign:Bo) (a b M T:ℕ)
   (p:Fi 2→K):Mt (Fi ((a+1)*(b+1))) (Fi (T*M)) K :=
 xbh (a:=a) (b:=b) (Mx (fun j k =>
   xbv hex sign ((j.1.val:ℤ)-(M/2:ℕ)) p k.1 k.2 j.2))
lemma xjs [hc7:AD0] {K:Type*} [Fe K] [Ch K] (φ:K →+* ℂ)
   (hex sign:Bo) (hhex:hex=Bl) {a b M T:ℕ} (p:Fi 2→K) (hne:p 0≠0)
   (hm:M≤b) (cutoff:4*a*b+3*b<M*T) :
   (wf hex sign a b M T p).rank=(a+1)*(b+1):=by
 rw [wf,xfy]
 cases hex
 · exact xky φ _ (xn9 M) _ _ hne hm cutoff
 · cases hhex
lemma xae {K:Type*} [Fe K] [Ch K] (hex sign:Bo)
   (a b M T:ℕ) (p:Fi 2→K) (i:Fi ((a+1)*(b+1))) (t:Fi T) (r:Fi M) :
   let k:=(fi:xcd a b ≃ _).symm i
   wf hex sign a b M T p i (fi (t,r)) =
     xbv hex sign ((r.val:ℤ)-(M/2:ℕ)) p k.1 k.2 t:=by
 intro k
 let f:Fi T × Fi M→K:=fun j => xbv hex sign ((j.2.val:ℤ)-(M/2:ℕ)) p k.1 k.2 j.1
 change f (fi.symm (fi (t,r)))=f (t,r)
 rw [Equiv.symm_apply_apply]
lemma xaf (hex:Bo) {M:ℕ} (odd:M % 2=1) (i:Fi M) :
   2*|(((i.val:ℤ)-(M/2:ℕ):ℤ):ℝ)+(if hex then 1/3 else 0)|≤M:=by
 have hin:=i.isLt
 have Msplit:(M:ℝ)=2*(↑(M/2):ℝ)+1:=by exact_mod_cast (show M=2*(M/2)+1 by omega)
 have il:0≤(i.val:ℝ):=by positivity
 have iu:(i.val:ℝ)+1≤M:=by exact_mod_cast hin
 suffices u:|(((i.val:ℤ)-(M/2:ℕ):ℤ):ℝ)+(if hex then 1/3 else 0)|≤(M:ℝ)/2 by linarith
 apply a0.mpr
 simp only [cV,cT]
 cases hex <;> simp only [Bf,ia,i1,a2] <;> constructor <;>
     linarith
lemma xf7 {K α β:Type*} [Fe K] [Nb K]
   [Ft α] [Ft β] (e:α ≃ β) (x:β→K) :
   xm (x ∘ e)=xm x:=by
 have h:xt (x ∘ e)=xt x ∘ e.optionCongr:=by
   funext k; cases k <;> rfl
 unfold xm z5
 rw [h,Height.logHeight_comp_equiv]
lemma xh0 {K:Type*} [Fe K] [Nb K] (hex sign:Bo) (hhex:hex=Bl)
   (a b M T:ℕ) (odd:M % 2=1) (p:Fi 2→K) (t:Fi T) (r:Fi M)
   (rs:∀ n:ℕ,l0 ((Ic 1 n).lcm id:ℕ)≤(3:ℝ)*n) :
   xm ((wf hex sign a b M T p).col (fi (t,r))) ≤
     t.val*(l0 4+3*(1+l0 b))+a*(if hex then 0 else l0 (5/4)) +
     b*(xm p+l0 (3*((M:ℝ)+4))):=by
 let row:=(r.val:ℤ)-(M/2:ℕ)
 let raw (k:xcd a b):=xbv hex sign row p k.1 k.2 t
 have eqn:(wf hex sign a b M T p).col (fi (t,r)) =
     raw ∘ fi.symm:=fu (fun _ => xae ..)
 rw [eqn,xf7]
 have u:=xaf hex odd r
 cases hex
 · apply xgf row p _ _ a b _ rs
   simpa [row] using u
 · cases hhex
lemma xjt {K:Type*} [Fe K] [Ch K] (φ:K →+* ℂ)
   (hex sign:Bo) (hhex:hex=Bl) (a b M T:ℕ) (odd:M % 2=1) (p:Fi 2→K)
   (near:∀ i,‖φ (p i)‖≤4) (t:Fi T) (r:Fi M) (k:Fi ((a+1)*(b+1))) :
   ‖φ (wf hex sign a b M T p k (fi (t,r)))‖ ≤
     4^t.val*((if hex then 1 else (5/4:ℝ))^a*(4*((M:ℝ)+4))^b):=by
 let u:=(fi:xcd a b ≃ _).symm k
 let row:=(r.val:ℤ)-(M/2:ℕ)
 have rb:=xaf hex odd r
 rw [xae]; change ‖φ (xbv hex sign row p u.1 u.2 t)‖≤_
 have B:1≤((M:ℝ)+4)*4:=by linarith [c0 (α:=ℝ) M]
 have hy:=pl B (lf u.2.isLt)
 have hx:=pl (by norm_num:(1:ℝ)≤5/4) (lf u.1.isLt)
 cases hex
 · simp only [xbv,Bf,ia,xa0]
   apply (xfk row _ _ _ 4 (by norm_num) (near 0) (near 1)
     (by simpa [row] using rb) u.1 u.2 t).trans
   rw [mc (4:ℝ) (M+4)]
   gcongr
 · cases hhex
lemma xes {K:Type*} [Fe K] [Ch K] (hex sign:Bo)
   {a b M W T:ℕ} [NZ M] [NZ T] (odd:M % 2=1) (p:Fi 2→K)
   {i:ℤ × ℤ} (hi:i∈xq hex M W) {l:ℕ} (hl:l<T)
   (k:Fi ((a+1)*(b+1))) :
   let u:=(fi:xcd a b ≃ _).symm k
   wf hex sign a b M T p k (qk M T i l) =
     xbv hex sign i.2 p u.1 u.2 l:=by
 have limits:=mI.mp (m9.mp (mi.mp hi).1).2
 have pos:0≤ i.2+(M/2:ℕ):=by omega
 have lt:(i.2+(M/2:ℕ)).toNat<M:=by omega
 rw [qk,xae]
 dsimp only [Fo]
 rw [mP hl,mP lt,tN pos]
 simp
def ya (hex:Bo):Pe:=if hex then CM.x5 else CM.xg
def x1 (hex:Bo):ℝ:=if hex then CM.yo else CM.varpi
def zz (hex:Bo):ℂ :=
 if hex then CM.xml/(CM.yo:ℂ) else (p0:ℂ)/(CM.varpi:ℂ)^2
def q0 (hex:Bo):ℂ:=(p0:ℂ)/(x1 hex:ℂ)
def xcb (hex:Bo) (a b:ℕ) (z:ℂ) (t l:ℕ):ℂ :=
 let L:=ya hex
 let V:=if hex then xv L.weierstrassP z
          else xv (fun w => -I/4*L.derivWeierstrassP w) z
 Pr t (xv (x4 L) z^(2*a+b)*V^l)
lemma xma [hc7:AD0] (hex:Bo) (hhex:hex=Bl) {a b M W:ℕ} {s:ℤ × ℤ}
   (hs:s∈xq hex M W) (t:ℕ) :
   1≤‖xcb hex a b (xr hex (x1 hex) s) t t‖:=by
 obtain ⟨m,hm⟩:=qd hex hs
 rcases s with ⟨j,n⟩
 cases hex
 · simp only [Bf,ia,s4] at hm
   subst j
   simp only [x1,Bf,ia,jw]
   exact xe0 m n _ t
 · cases hhex
lemma xer [hc7:AD0] {K:Type*} [Fe K] [Ch K] (φ:K →+* ℂ)
   (hex sign:Bo) (hhex:hex=Bl) {a b M W T:ℕ} [NZ M] [NZ T] (odd:M % 2=1)
   (p:Fi 2→K) {s:ℤ × ℤ} (hs:s∈xq hex M W) {t:ℕ} (ht:t<T)
   (k:Fi ((a+1)*(b+1))) (B R δ:ℝ)
   (sgn:hex=Bt→ CM.x5.derivWeierstrassP CM.xoc =
     (if sign then (1:ℂ) else -1)*I)
   (par:∀ i,‖φ (p i)‖≤4) (hβ:‖q0 hex‖≤4) (hθ:‖zz hex‖≤4)
   (dx:‖q0 hex - φ (p 0)‖≤δ) (dy:‖zz hex - φ (p 1)‖≤δ)
   (node:‖xr hex (x1 hex) s‖+1≤R) (hB:0≤B)
   (bound:∀ w:ℂ,‖w‖≤R→‖x4 (ya hex) w‖≤B) :
   let z:=xr hex (x1 hex) s
   let F:=jj (ya hex) (zz hex) a b
   ‖(((t.factorial:ℂ)⁻¹ • ie t F z):Eu ℂ _) k -
     ∑ l∈ra (t+1),xcb hex a b z t l *
       φ (wf hex sign a b M T p k (qk M T s l))‖ ≤
     (8/7)*64^t*B^(2*a+b)*((if hex then 1 else (5/4:ℝ))^a*b*(4*(M+4:ℝ))^b)*δ:=by
 dsimp only
 rw [xi0]
 let u:=(fi:xcd a b ≃ _).symm k
 have xi:=lf u.1.isLt
 have yi:=lf u.2.isLt
 have sumEq :
     (∑ l∈ra (t+1),xcb hex a b (xr hex (x1 hex) s) t l *
       φ (wf hex sign a b M T p k (qk M T s l))) =
     ∑ l∈ra (t+1),xcb hex a b (xr hex (x1 hex) s) t l *
       φ (xbv hex sign s.2 p u.1 u.2 l):=by
   apply s9 rf
   intro l hl
   rw [xes hex sign odd p hs ((lf (mr.mp
       hl)).trans_lt ht)]
 rw [sumEq]
 obtain ⟨m,hm⟩:=qd hex hs
 rcases s with ⟨j,n⟩
 have limits:=mI.mp (m9.mp (mi.mp hs).1).2
 let row:Fi M:=⟨(n+(M/2:ℕ)).toNat,by dsimp at limits; omega⟩
 have er:(row.val:ℤ)-(M/2:ℕ)=n:=by dsimp [row] at *; omega
 have nr:=xaf hex odd row
 rw [er] at nr
 cases hex
 · simp only [Bf,ia,s4] at hm
   subst j
   simp only [x1,Bf,ia,jw,xbv,
     xa0] at node ⊢
   exact xi8 m n xi yi t _ _ _ _ _ _ hβ hθ (par 0) (par 1) dx dy
     (by simpa using nr) node hB bound
 · cases hhex
end G0
end
section
namespace G0
open Finset
def xz (hex:Bo) (v:ℤ × ℤ):ℤ :=
 v.1^2+v.2^2 - (if hex then v.1*v.2 else 0)
def y3 (hex:Bo) (i:ℤ × ℤ):ℤ × ℤ :=
 ((i.1+(if hex then i.2 else 0))/2,i.2)
lemma q1 (hex:Bo) {M W:ℕ} {i:ℤ × ℤ}
   (hi:i∈xq hex M W) :
   i.1=2*(y3 hex i).1 - (if hex then i.2 else 0)+1:=by
 obtain ⟨m,hm⟩:=qd hex hi
 simp only [y3]
 omega
lemma jr (hex:Bo) {M W:ℕ} :
   I1 (y3 hex) (xq hex M W:Se (ℤ × ℤ)):=by
 intro i hi j hj e
 have ex:=cA P6 e
 have ey:=cA P7 e
 change i.2=j.2 at ey
 have a:=q1 hex hi
 have b:=q1 hex hj
 exact Px (by rw [a,b,ex,ey]) ey
lemma xbo (hex:Bo) {M W:ℕ} (s:ℤ × ℤ) :
   I1 (fun i => y3 hex i-y3 hex s)
     (xq hex M W:Se (ℤ × ℤ)):=by
 intro _ hi _ hj h
 exact jr hex hi hj (sub_left_inj.mp h)
lemma xlp (hex:Bo) {M W:ℕ} {s i:ℤ × ℤ}
   (hs:s∈xq hex M W) (hi:i∈xq hex M W) (ω:ℝ) :
   ‖xr hex ω i-xr hex ω s‖^2 =
     ω^2*(xz hex (y3 hex i-y3 hex s):ℝ):=by
 have ei:=q1 hex hi
 have es:=q1 hex hs
 rw [sx,nS,sT,sS]
 cases hex <;> simp only [Bf,ia,i1,s4] at ei es <;>
   simp only [xz,Prod.fst_sub,Prod.snd_sub,cV,cQ,cK,
     b4,xr,yp,jf,i1,Bf,ia,
     cU,dF,s4]
 · rw [ei,es]
   push_cast
   change _=ω^2*((_ - _)^2+((i.2:ℝ)-s.2)^2)
   ring
 · rw [ei,es]
   push_cast
   change _=ω^2*((_ - _)^2+((i.2:ℝ)-s.2)^2 - (_ - _)*((i.2:ℝ)-s.2))
   ring_nf
   rw [ss (by norm_num:(0:ℝ)≤3)]
   ring
def yf (hex:Bo):Fn (ℤ × ℤ) :=
 ((Ic (-16) 16) ×ˢ (Ic (-16) 16)).filter (fun v =>
   1≤xz hex v∧xz hex v≤64)
lemma zk (hex:Bo) (v:ℤ × ℤ) :
   v∈yf hex↔v≠0∧xz hex v≤64:=by
 have lower (ne:v≠0):1≤xz hex v:=by
   apply xcr
   by_contra! h
   exact ne (Px h.1 h.2)
 have twice:v.1^2+v.2^2≤2*xz hex v:=by
   cases hex <;> simp [xz] <;> nlinarith [se (v.1-v.2),se
       v.1,se v.2]
 simp only [yf,mi,m9,mI]
 constructor
 · rintro ⟨_,h⟩
   exact ⟨fun e => by subst v; cases hex <;> norm_num [xz] at h,h.2⟩
 · rintro ⟨ne,le⟩
   refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,lower ne,le⟩ <;>
     nlinarith [se v.1,se v.2,se (v.1-8),se (v.1+8),
       se (v.2-8),se (v.2+8)]
def xe (hex:Bo):ℝ:=if hex then s0 3/2 else 1
lemma yt (hex:Bo):0<xe hex:=by cases hex <;> simp [xe]
lemma j9 (hex:Bo) (I:Fn (ℤ × ℤ)) {R:ℝ}
   (hr:0<R) (nonzero:(0:ℤ × ℤ)∉I)
   (radius:∀ i∈I,(xz hex i:ℝ)≤R^2) :
   (I.card:ℝ)+1≤p0/xe hex*(R+9/10)^2:=by
 let offset:=fun j:ℤ => if hex then (j:ℝ)/2 else 0
 have small:xe hex≤1:=by
   cases hex
   · norm_num [xe]
   · simp only [xe,i1]
     nlinarith [ss (by norm_num:(0:ℝ)≤3)]
 have count:=xin (insert 0 I) offset hr (yt hex) small (by
   intro i hi
   have bound:(xz hex i:ℝ)≤R^2:=by
     rcases mem_insert.mp hi with h|h
     · subst i; cases hex <;> simpa [xz] using se R
     · exact radius i h
   apply l8 _ bound
   cases hex
   · simp [xz,xe,offset]
   · simp [xz,xe,offset]
     nlinarith only [show s0 3 ^2*(i.2:ℝ)^2=3*(i.2:ℝ)^2 by
       rw [ss (by norm_num:(0:ℝ)≤3)]])
 simpa [nonzero] using count
end G0
end
section
namespace G0
open Real
private lemma kv (x y a b:ℝ) (hx:0<x) (hy:0<y)
   (ha:0≤a) (hb:0≤b) (hs:a+b=1) :
   Ga (a*x+b*y)≤a*Ga x+b*Ga y :=
 cM.2 (x:=x) (y:=y) hx hy ha hb hs
private lemma ws {x:ℝ} (hx:0<x) (hu:x<1) :
   1≤(1+x*(1 - x))*x*Ga x:=by
 have h:=kv (x+1) (x+1+1) x (1 - x)
   (by linarith) (by linarith) hx.le (by linarith) (by ring)
 rw [show x*(x+1)+(1 - x)*(x+1+1)=2 by ring,
   show Ga 2=1 by simp,
   Gm (by linarith:x+1≠0),Gm hx.ne'] at h
 linarith only [h]
private lemma wr {x:ℝ} (hx:0<x) (hu:x≤1/2) :
   x*Ga x≤1 - 2*x+x*s0 π:=by
 have h:=kv 1 (1/2+1) (1 - 2*x) (2*x)
   (by norm_num) (by norm_num) (by linarith) (by linarith) (by ring)
 rw [show (1 - 2*x)*1+2*x*(1/2+1)=x+1 by ring,
   Gm hx.ne',Gn,Gm (by norm_num:(1/2:ℝ)≠0),
   Go] at h
 linarith only [h]
lemma yz (hex:Bo) :
   2≤x1 hex∧6*x1 hex/π<8:=by
 have sp:=ss ps.le
 have s2:=ss (show 0≤2*π by positivity)
 have upper:s0 π<9/5:=by nlinarith [ph,s6 π]
 cases hex
 · change 2≤Ga (1/4)^2/(2*s0 (2*π))∧_
   change _∧6*(Ga (1/4)^2/(2*s0 (2*π)))/π<8
   have lo:=ws (x:=1/4) (by norm_num) (by norm_num)
   have hi:=wr (x:=1/4) (by norm_num) (by norm_num)
   have g1:(33/10:ℝ)≤Ga (1/4):=by linarith
   have g2:Ga (1/4)≤4:=by linarith
   have z1:2<s0 (2*π):=by nlinarith [s6 (2*π),pg]
   have z2:s0 (2*π)<13/5:=by nlinarith [ph]
   constructor
   · apply (ld (by positivity)).2
     nlinarith [po (by norm_num) g1 2]
   · rw [d0 ps,← my,d0 (by positivity)]
     nlinarith [po (Gp (by norm_num)).le g2 2,
       mJ z1 ps,pg]
 · change 2≤Ga (1/3)^3/(2*π)∧_
   change _∧6*(Ga (1/3)^3/(2*π))/π<8
   have lo:=ws (x:=1/3) (by norm_num) (by norm_num)
   have hi:=wr (x:=1/3) (by norm_num) (by norm_num)
   have g1:(12/5:ℝ)≤Ga (1/3):=by linarith
   have g2:Ga (1/3)≤14/5:=by linarith
   constructor
   · apply (ld (by positivity)).2
     nlinarith [po (by norm_num) g1 3,ph]
   · rw [d0 ps,← my,d0 (by positivity)]
     nlinarith [po (Gp (by norm_num)).le g2 3,
       po (by norm_num:(0:ℝ)≤3) pg.le 2]
lemma xcx (hex:Bo) :
   3/4≤xe hex∧xe hex≤1:=by
 cases hex <;> simp only [xe,Bf,↓rd]
 · norm_num
 · constructor <;> nlinarith [ss (by norm_num:(0:ℝ)≤3),s6 3]
end G0
end
section
namespace G0.U0
open Complex Finset Real
def z7 (hex:Bo):ℝ:=if hex then xe hex/3 else 0
private lemma xmj (hex:Bo) :
   0≤z7 hex∧z7 hex≤xe hex/3:=by
 have:=yt hex
 cases hex <;> simp only [z7,Bf,↓rd] <;>
   constructor <;> linarith
lemma wj (hex:Bo) (s n:ℤ) :
   (xr hex 1 (s,n)).re=s/2 ∧
   (xr hex 1 (s,n)).im=xe hex*n+z7 hex:=by
 constructor <;> cases hex <;> simp [xr,jf,yp,xe,z7] <;>
   ring
def xmk (hex:Bo) (i:ℤ × ℤ) (z:ℂ):Prop :=
 |z.re - (xr hex 1 i).re|≤1/2 ∧
   |z.im - (xr hex 1 i).im|≤xe hex/2
def ke (hex:Bo):ℝ:=s0 (1+xe hex^2)/2
private lemma xh5 {hex:Bo} {i:ℤ × ℤ} {z:ℂ} (h:xmk hex i z) :
   ‖z-xr hex 1 i‖≤ke hex:=by
 have v:=yt hex
 obtain ⟨hx,hy⟩:=h
 have x2:=sH.mpr (hx.trans_eq (ao (by norm_num)).symm)
 have y2:=sH.mpr (hy.trans_eq (ao (by positivity)).symm)
 have eqn:=sx (z-xr hex 1 i)
 rw [nS] at eqn
 simp only [sT,sS] at eqn
 dsimp [ke]
 nlinarith [ss (by positivity:0≤1+xe hex^2),
   s6 (1+xe hex^2)]
lemma xns (hex:Bo) (k W:ℕ) {z:ℂ}
   (disk:‖z‖≤(W:ℝ)/2 - ke hex)
   (strip:|z.im|≤(k:ℝ)*xe hex) :
   ∃ i∈xq hex (2*k+1) W,xmk hex i z:=by
 let v:=xe hex
 let off:=z7 hex
 let n:=r0 ((z.im-off)/v)
 let parity:ℤ:=(1 - (if hex then n else 0)) % 2
 let j:=r0 (z.re - (parity:ℝ)/2)
 let s:=2*j+parity
 have vp:0<v:=yt hex
 have ⟨op,ou⟩:0≤off∧off≤v/3:=xmj _
 have yn:|z.im-(v*n+off)|≤v/2:=by
   have rr:=aD ((z.im-off)/v)
   have ident:z.im-(v*n+off)=(((z.im-off)/v)-n)*v:=by field_simp; ring
   rw [ident,a5,ao vp]
   linarith [mg rr vp.le]
 have xn:|z.re - (s:ℝ)/2|≤1/2:=by
   have rr:=aD (z.re - (parity:ℝ)/2)
   convert! rr using 2
   dsimp [s,j]; push_cast; ring
 have tile:xmk hex (s,n) z:=by
   simpa only [xmk,(wj hex s n).1,(wj hex s n).2] using
     Ai xn yn
 have node:‖xr hex 1 (s,n)‖≤(W:ℝ)/2:=by
   have tr:=n4 z (z-xr hex 1 (s,n))
   rw [sub_sub_cancel] at tr
   linarith [xh5 tile]
 have y9:-(W:ℤ)≤ s∧s≤W:=by
   have side:=(bc (xr hex 1 (s,n))).trans node
   rw [(wj hex s n).1,a0] at side
   constructor
   · exact_mod_cast (by linarith:-(W:ℝ)≤(s:ℝ))
   · exact_mod_cast (by linarith:(s:ℝ)≤W)
 have vertical:-(k:ℤ)≤n∧n≤k:=by
   obtain ⟨yl,yu⟩:=a0.mp yn
   obtain ⟨sl,su⟩:=a0.mp strip
   have lo:-(k:ℝ)-1<n:=by
     apply lH (a:=v)
     · dsimp [v] at *
       nlinarith
     · positivity
   have hi:(n:ℝ)<(k:ℝ)+1:=by
     apply lH (a:=v)
     · dsimp [v] at *
       nlinarith
     · positivity
   have l:-(k:ℤ)-1<n:=by exact_mod_cast lo
   have u:n<(k:ℤ)+1:=by exact_mod_cast hi
   omega
 refine ⟨(s,n),?_,tile⟩
 simp only [xq,mi,m9,mI,show (2*k+1)/2=k by omega]
 refine ⟨⟨y9,vertical⟩,?_,?_⟩
 · dsimp [s,parity]; omega
 · have en:=jp hex 1 (s,n)
   simp only [ow,oe] at en
   have upper:=po (nm _) node 2
   exact_mod_cast (by nlinarith:(zt hex s n:ℝ)≤9*(W:ℝ)^2)
lemma xnf (hex:Bo) (k W:ℕ) {i:ℤ × ℤ}
   (mem:i∈xq hex (2*k+1) W) {z:ℂ} (tile:xmk hex i z) :
   ‖z‖≤(W:ℝ)/2+ke hex ∧
     |z.im|≤(k:ℝ)*xe hex+xe hex/2+z7 hex:=by
 constructor
 · have node:=xb9 hex zo mem
   have tr:=n3 (z-xr hex 1 i) (xr hex 1 i)
   rw [sN] at tr
   linarith [xh5 tile]
 · obtain ⟨_,rows⟩:=m9.mp (mi.mp mem).1
   have yr:=mI.mp rows
   rw [show (2*k+1)/2=k by omega] at yr
   have rn:|(i.2:ℝ)|≤k:=by exact_mod_cast (a0.mpr yr:|i.2|≤(k:ℤ))
   have v:=yt hex
   have o:=(xmj hex).1
   have tr:=abs_add_le (z.im - (xr hex 1 i).im) ((xr hex 1 i).im)
   rw [sN] at tr
   have c:=(wj hex i.1 i.2).2
   have loc:=tile.2
   have b:=abs_add_le (xe hex*i.2) (z7 hex)
   rw [a5,ao v,a4 o] at b
   rw [c] at tr loc
   linarith [me rn v.le]
end G0.U0
end
section
namespace G0.U0
open Finset Real Set MeasureTheory
open scoped Interval
def v7 (R h:ℝ) :=
 let u:=ah (h/R)
 R^2*(2*u+si (2*u))
private def xdh (R h:ℝ):Se (ℝ × ℝ) :=
 regionBetween (fun y => -xbb R y) (xbb R) (ic (-h) h)
private lemma xk4 {R h:ℝ} (rp:0<R) (hp:0≤h) (cap:h≤R) :
   (Me.prod Me) (xdh R h) = o1 (v7 R h):=by
 have c:Ct (xbb R):=by unfold xbb; fun_prop
 have id:((xbb R) - fun y => -xbb R y)=fun y => 2*xbb R y:=by
   ext y; simp; ring
 rw [xdh,volume_regionBetween_eq_integral (μ:=Me) (f:=fun y => -xbb R y)
   c.neg.continuousOn.integrableOn_Icc
   c.continuousOn.integrableOn_Icc bw (fun y _ => by
     have:=s6 (R^2-y^2); dsimp [xbb]; linarith)]
 congr 1
 rw [id,iV,
   ← i3 (by linarith:-h≤h)]
 exact (xca rp hp cap).1
private def rect (hex:Bo) (i:ℤ × ℤ):Se (ℝ × ℝ) :=
 let w:=xr hex 1 i
 ic (w.im-xe hex/2) (w.im+xe hex/2) ×ˢ
   ic (w.re-1/2) (w.re+1/2)
private lemma xpd (hex:Bo) (i:ℤ × ℤ) :
   (Me.prod Me) (rect hex i) = o1 (xe hex):=by
 rw [rect,pR,vo,vo]
 norm_num [show ∀ a b:ℝ,a+b/2-(a-b/2)=b from fun _ _ => by ring]
lemma xhx (hex:Bo) (k W:ℕ) {R h:ℝ}
   (rp:0<R) (hp:0≤h) (cap:h≤R)
   (radius:R≤(W:ℝ)/2 - ke hex) (rows:h≤(k:ℝ)*xe hex) :
   v7 R h≤(xq hex (2*k+1) W).card*xe hex:=by
 let I:=xq hex (2*k+1) W
 have incl:xdh R h⊆⋃ i∈I,rect hex i:=by
   rintro ⟨y,x⟩ ⟨⟨lo,hi⟩,xl,xh⟩
   let z:ℂ:=⟨x,y⟩
   have yc:|y|≤R:=(a0.mpr ⟨lo,hi⟩).trans cap
   have sq:0≤R^2-y^2:=by
     have:=sH.mpr (yc.trans_eq (ao rp).symm)
     linarith
   have xc:|x|≤xbb R y:=a0.mpr ⟨xl.le,xh.le⟩
   have xs:=sH.mpr (xc.trans_eq (a4 (s6 _)).symm)
   have norm:‖z‖≤R:=by
     have eqn:=sx z
     change ‖z‖^2=x*x+y*y at eqn
     change x^2≤(s0 (R^2-y^2))^2 at xs
     nlinarith [ss sq]
   obtain ⟨i,mem,hz⟩:=xns hex k W (z:=z) (norm.trans radius)
     ((a0.mpr ⟨lo,hi⟩).trans rows)
   refine aA.2 ⟨i,aA.2 ⟨mem,?_⟩⟩
   have ⟨a,b⟩:=a0.mp hz.1
   have ⟨c,d⟩:=a0.mp hz.2
   change (_≤y∧y≤_)∧(_≤x∧x≤_)
   change _≤x - _ at a
   change x - _≤_ at b
   change _≤y - _ at c
   change y - _≤_ at d
   exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
 have bound:=(measure_mono (μ:=Me.prod Me) incl).trans
   (measure_biUnion_finset_le I (rect hex))
 simp only [xpd,sh,nq,xk4 rp hp cap] at bound
 have:=yt hex
 apply (ENNReal.ofReal_le_ofReal_iff (by positivity :
   0≤(I.card:ℝ)*xe hex)).1
 rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
 exact bound
private def xbr (hex:Bo) (i:ℤ × ℤ):Se (ℝ × ℝ) :=
 let w:=xr hex 1 i
 Io (w.im-xe hex/2) (w.im+xe hex/2) ×ˢ
   Io (w.re-1/2) (w.re+1/2)
private lemma xmu (hex:Bo) (i:ℤ × ℤ) :
   (Me.prod Me) (xbr hex i) = o1 (xe hex):=by
 rw [xbr,pR,vl,vl]
 norm_num [show ∀ a b:ℝ,a+b/2-(a-b/2)=b from fun _ _ => by ring]
private lemma xdo (hex:Bo) (k W:ℕ) :
   Set.PairwiseDisjoint (xq hex (2*k+1) W:Se (ℤ × ℤ)) (xbr hex):=by
 intro i hi j hj ne
 apply Set.disjoint_left.mpr
 rintro ⟨y,x⟩ ⟨⟨yi,iy⟩,xi,ix⟩ ⟨⟨yj,jy⟩,xj,jx⟩
 have parI:=(mi.mp hi).2.1
 have parJ:=(mi.mp hj).2.1
 obtain ⟨xi',yi'⟩:=wj hex i.1 i.2
 obtain ⟨xj',yj'⟩:=wj hex j.1 j.2
 change (xr hex 1 i).im - _<y at yi
 change y<(xr hex 1 i).im+_ at iy
 change (xr hex 1 j).im - _<y at yj
 change y<(xr hex 1 j).im+_ at jy
 rw [yi'] at yi iy
 rw [yj'] at yj jy
 have v:=yt hex
 have low:(i.2:ℝ)<(j.2:ℝ)+1:=by
   apply lH (a:=xe hex) <;> nlinarith
 have high:(j.2:ℝ)<(i.2:ℝ)+1:=by
   apply lH (a:=xe hex) <;> nlinarith
 have low':i.2<j.2+1:=by exact_mod_cast low
 have high':j.2< i.2+1:=by exact_mod_cast high
 have eqy:i.2=j.2:=by omega
 change (xr hex 1 i).re - _<x at xi
 change x<(xr hex 1 i).re+_ at ix
 change (xr hex 1 j).re - _<x at xj
 change x<(xr hex 1 j).re+_ at jx
 rw [xi'] at xi ix
 rw [xj'] at xj jx
 have lx:i.1<j.1+2:=by exact_mod_cast (by linarith:(i.1:ℝ)<(j.1:ℝ)+2)
 have ux:j.1< i.1+2:=by exact_mod_cast (by linarith:(j.1:ℝ)<(i.1:ℝ)+2)
 rw [eqy] at parI
 exact ne (Px (by omega) eqy)
private lemma xdj (hex:Bo) (k W:ℕ) {R h:ℝ}
   (radius:(W:ℝ)/2+ke hex<R)
   (rows:(k:ℝ)*xe hex+xe hex/2+z7 hex≤h) :
   (⋃ i∈xq hex (2*k+1) W,xbr hex i)⊆xdh R h:=by
 rintro ⟨y,x⟩ mem
 obtain ⟨i,mem⟩:=aA.mp mem
 obtain ⟨ok,⟨⟨yl,yh⟩,xl,xh⟩⟩:=aA.mp mem
 let z:ℂ:=⟨x,y⟩
 have tile:xmk hex i z:=by
   change (xr hex 1 i).im - _<y at yl
   change y<(xr hex 1 i).im+_ at yh
   change (xr hex 1 i).re - _<x at xl
   change x<(xr hex 1 i).re+_ at xh
   change |x-_|≤_∧|y-_|≤_
   exact ⟨a0.mpr ⟨by linarith,by linarith⟩,a0.mpr ⟨by linarith,by linarith⟩⟩
 obtain ⟨disk,strip⟩:=xnf hex k W ok tile
 have norm:=disk.trans_lt radius
 have sq:=pO norm (nm z) (by decide:2≠0)
 have eqn:=sx z
 change ‖z‖^2=x*x+y*y at eqn
 have xx:x^2<R^2-y^2:=by linarith only [sq,eqn]
 have side:|x|<xbb R y:=(Real.lt_sqrt (ag x)).2 (by simpa using xx)
 exact ⟨a0.mp (strip.trans rows),abs_lt.mp side⟩
lemma xhw (hex:Bo) (k W:ℕ) {R h:ℝ}
   (rp:0<R) (hp:0≤h) (cap:h≤R)
   (radius:(W:ℝ)/2+ke hex<R)
   (rows:(k:ℝ)*xe hex+xe hex/2+z7 hex≤h) :
   (xq hex (2*k+1) W).card*xe hex≤v7 R h:=by
 let I:=xq hex (2*k+1) W
 have incl:=xdj hex k W radius rows
 have comparison:=measure_mono (μ:=Me.prod Me) incl
 rw [measure_biUnion_finset (xdo hex k W)
   (fun i _ => mS.prod mS),xk4 rp hp cap] at comparison
 simp only [xmu,sh,nq] at comparison
 have normed:=ENNReal.toReal_mono ENNReal.ofReal_ne_top comparison
 have ar:0≤v7 R h:=by
   rw [v7,← (xca rp hp cap).1]
   apply iY (by linarith)
   intro x _
   exact mo (by norm_num) (s6 _)
 simpa [ENNReal.toReal_mul,(yt hex).le,ar] using normed
private def weight (p:ℝ × ℝ):=p.1^2+p.2^2
private lemma kl {a b c d:ℝ} :
   Ig weight (ic a b ×ˢ ic c d) (Me.prod Me):=by
 apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
 unfold weight
 fun_prop
private lemma xnb (y x v:ℝ) (vp:0<v) :
   ∫ p in Io (y-v/2) (y+v/2) ×ˢ Io (x-1/2) (x+1/2),
     weight p ∂Me.prod Me=v*(y^2+x^2+(1+v^2)/12):=by
 have integ:Ig weight
     (Io (y-v/2) (y+v/2) ×ˢ Io (x-1/2) (x+1/2)) (Me.prod Me) :=
   kl.mono_set (pQ Iu Iu)
 rw [setIntegral_prod _ integ]
 have inner (w:ℝ):(∫ u in Io (x-1/2) (x+1/2),weight (w,u))=w^2+x^2+1/12:=by
   rw [← iI,
     ← i3 (by linarith:x-1/2≤x+1/2)]
   change (∫ u in x-1/2..x+1/2,w^2+u^2)=_
   rw [i0 ib
     ((show Ct (fun z:ℝ => z^2) by fun_prop).intervalIntegrable ..),
     i8,iF]
   simp only [s7,rA,cN]
   ring
 simp_rw [inner]
 rw [← iI,
   ← i3 (by linarith:y-v/2≤y+v/2)]
 rw [i0 (by apply iL; fun_prop)
   ib,i0
     ((show Ct (fun z:ℝ => z^2) by fun_prop).intervalIntegrable ..)
     ib,
   iF,i8,i8]
 simp only [s7,rA,cN]
 ring
private lemma xdg {R h:ℝ} (rp:0≤R) :
   Ig weight (xdh R h) (Me.prod Me):=by
 apply (kl (a:=-h) (b:=h) (c:=-R) (d:=R)).mono_set
 rintro ⟨y,x⟩ ⟨hy,xl,xu⟩
 have ch:xbb R y≤R:=sI.mpr ⟨rp,by linarith [se y]⟩
 exact ⟨hy,by dsimp at xl xu ch ⊢; exact ⟨by linarith,by linarith⟩⟩
def ka (R h:ℝ) :=
 let u:=ah (h/R)
 R^4*(u+si (2*u)/3 - si (4*u)/12)
private lemma xmt {R h:ℝ} (rp:0<R) (hp:0≤h) (cap:h≤R) :
   (∫ p in xdh R h,weight p ∂Me.prod Me)=ka R h:=by
 classical
 have ct:Ct (xbb R):=by unfold xbb; fun_prop
 have meas:MeasurableSet (xdh R h) :=
   measurableSet_regionBetween ct.neg.measurable ct.measurable bw
 rw [← iK meas,
   integral_prod _ ((integrable_indicator_iff meas).2 (xdg rp.le))]
 have slice (y:ℝ) :
     (∫ x:ℝ,(xdh R h).indicator weight (y,x)) =
       (ic (-h) h).indicator (jq R) y:=by
   by_cases hy:y∈ic (-h) h
   · rw [iA hy]
     let w:=xbb R y
     have pos:0≤w:=s6 _
     have eqn:(fun x:ℝ => (xdh R h).indicator weight (y,x)) =
         (Io (-w) w).indicator (fun x => y^2+x^2):=by
       funext x
       by_cases hx:x∈Io (-w) w
       · exact (iA (show (y,x)∈xdh R h from ⟨hy,hx⟩) _).trans
           (iA hx (fun x:ℝ => y^2+x^2)).symm
       · rw [iM hx,iM (by
           exact fun m => hx m.2:(y,x)∉xdh R h)]
     rw [eqn,iK mS,← iI,
       ← i3 (by linarith:-w≤w),i0
         ib
         ((show Ct (fun z:ℝ => z^2) by fun_prop).intervalIntegrable ..),
       i8,iF]
     change _=2*w^3/3+2*y^2*w
     simp only [s7,rA,cN]
     ring
   · rw [iM hy]
     have eqn (x:ℝ):(xdh R h).indicator weight (y,x)=0 :=
       iM (fun (m:(y,x)∈xdh R h) => hy m.1) _
     simp_rw [eqn]
     simp
 simp_rw [slice]
 rw [iK bw,iV,
   ← i3 (by linarith:-h≤h)]
 exact (xca rp hp cap).2
lemma xc8 (hex:Bo) (k W:ℕ) {R h:ℝ}
   (rp:0<R) (hp:0≤h) (cap:h≤R)
   (radius:(W:ℝ)/2+ke hex<R)
   (rows:(k:ℝ)*xe hex+xe hex/2+z7 hex≤h) :
   let I:=xq hex (2*k+1) W
   xe hex*((∑ i∈I,‖xr hex 1 i‖^2) +
     I.card*((1+xe hex^2)/12))≤ka R h:=by
 intro I
 have incl:=xdj hex k W radius rows
 have reg:=xdg (h:=h) rp.le
 have cmp:=setIntegral_mono_set reg (FE
   (fun p => (by dsimp [weight]; positivity:0≤weight p))) (FE (fun _ => @incl _))
 change (∫ z in ⋃ i∈I,xbr hex i,weight z ∂Me.prod Me)≤_ at cmp
 rw [xmt rp hp cap,integral_biUnion_finset I (s:=xbr hex)
   (fun i _ => mS.prod mS) (xdo hex k W)
   (fun i _ => kl.mono_set (pQ Iu
     Iu))] at cmp
 change (∑ i∈I,∫ p in xbr hex i,weight p ∂Me.prod Me)≤_ at cmp
 have each (i:ℤ × ℤ):(∫ p in xbr hex i,weight p ∂Me.prod Me) =
     xe hex*(‖xr hex 1 i‖^2+(1+xe hex^2)/12):=by
   rw [xbr,xnb _ _ _ (yt hex),sx]
   simp only [nS]
   ring
 simpa only [each,← m2,sw,sh,nq] using cmp
end G0.U0
end
section
namespace G0
open Finset Real
def w0 (hex:Bo) (I:Fn (ℤ × ℤ)):Fi I.card ≃ I :=
 let e:Fi I.card ≃ I:=(I.equivFin).symm
 (Tp (fun j => xz hex (e j))).trans e
lemma xke (hex:Bo) (I:Fn (ℤ × ℤ)) :
   Mn (fun j => xz hex (w0 hex I j)):=by
 exact Tu (fun j:Fi I.card => xz hex ((I.equivFin.symm j):ℤ × ℤ))
lemma xav (hex:Bo) (I:Fn (ℤ × ℤ)) (j:Fi I.card) (a:ℤ) :
   j.val<(I.filter (fun i => xz hex i≤a)).card ↔
     xz hex (w0 hex I j)≤a:=by
 let e:=w0 hex I
 have count:(ui.filter (fun k:Fi I.card => xz hex (e k)≤a)).card =
     (I.filter (fun i => xz hex i≤a)).card:=by
   apply Finset.card_bij (fun x _ => (e x).val)
   · intro x hx; exact mi.mpr ⟨(e x).property,(mi.mp hx).2⟩
   · intro i _ j _ he; exact e.injective (Sb he)
   · intro y hy
     obtain ⟨mem,le⟩:=mi.mp hy
     refine ⟨e.symm ⟨y,mem⟩,?_,?_⟩ <;> simp [le]
 rw [←count]
 exact Tuple.lt_card_le_iff_apply_le_of_monotone (xke hex I)
def yk (hex:Bo) (I:Fn (ℤ × ℤ)) (j:Fi I.card):ℝ :=
 s0 (xz hex (w0 hex I j):ℝ)
lemma xgl (hex:Bo) (I:Fn (ℤ × ℤ)) (hI:(0:ℤ × ℤ)∉I)
   (j:Fi I.card) :
   s0 (((j.val:ℝ)+2)/(π/xe hex)) - 9/10≤yk hex I j:=by
 let v:=w0 hex I j
 have nz:(v:ℤ × ℤ)≠0:=fun eq => hI (eq ▸ v.property)
 have pos:1≤xz hex v:=by
   apply xcr
   by_contra! h
   exact nz (Px h.1 h.2)
 have rp:0<yk hex I j:=s3.mpr (by exact_mod_cast (by omega :
     0<xz hex v))
 let A:=I.filter (fun u => xz hex u≤xz hex v)
 have idx:j.val<A.card:=(xav hex I j _).mpr lr
 have sq:=ss (by exact_mod_cast (by omega:0≤xz hex v) :
     (0:ℝ)≤xz hex v)
 have count:=j9 hex A rp (fun h => hI (mi.mp h).1) (by
   intro i hi
   change _≤ s0 (xz hex v:ℝ)^2
   rw [sq]
   exact_mod_cast (mi.mp hi).2)
 have bound:(j.val:ℝ)+2≤π/xe hex*(yk hex I j+9/10)^2:=by
   have d:(j.val:ℝ)+1≤A.card:=by exact_mod_cast idx
   linarith
 apply bT.mpr
 apply sI.mpr
 refine ⟨by positivity,?_⟩
 rw [df (ds ps (yt hex))]
 linarith
lemma xbn (hex:Bo) (I:Fn (ℤ × ℤ)) (hI:(0:ℤ × ℤ)∉I)
   (j:Fi I.card) :
   let S:=yf hex
   if h:j.val<S.card then
     yk hex S ⟨j.val,h⟩≤yk hex I j
   else 8<yk hex I j:=by
 intro S
 let b:=xz hex (w0 hex I j)
 have idx:j.val<(I.filter (fun u => xz hex u≤b)).card :=
   (xav hex I j b).mpr lr
 have cnt (le:b≤64):j.val<(S.filter (fun u => xz hex u≤b)).card:=by
   apply idx.trans_le
   apply cC
   intro u hu
   obtain ⟨mem,ub⟩:=mi.mp hu
   exact mi.mpr ⟨(zk hex u).mpr ⟨fun eq => hI (eq ▸ mem),
     ub.trans le⟩,ub⟩
 split
 · rename_i h
   apply sQ
   apply Int.cast_le.mpr
   by_cases le:b≤64
   · exact (xav hex S ⟨j.val,h⟩ b).mp (cnt le)
   · exact ((zk hex _).mp (w0 hex S ⟨j.val,h⟩).property).2.trans
       (by omega)
 · rename_i h
   have neg:¬ b≤64:=fun le => h ((cnt le).trans_le (Finset.card_filter_le ..))
   have high:(64:ℝ)<(b:ℝ):=by exact_mod_cast (by omega:64<b)
   change 8<s0 (b:ℝ)
   exact Real.lt_sqrt_of_sq_lt (by linarith)
def y4 (hex:Bo) (x:ℝ):ℝ :=
 Ma 8 (s0 ((x+1)/(π/xe hex))-9/10)
lemma xg9 (hex:Bo):Mn (y4 hex):=by
 intro x y h
 unfold y4
 gcongr
 exact ds ps (yt hex) |>.le
lemma xnn (hex:Bo) (I:Fn (ℤ × ℤ)) (hI:(0:ℤ × ℤ)∉I)
   (j:Fi I.card) (beyond:(yf hex).card≤j.val) :
   y4 hex ((j.val:ℝ)+1)≤yk hex I j:=by
 have short:=xbn hex I hI j
 simp only [Nat.not_lt.mpr beyond,↓reduceDIte] at short
 apply mL short.le
 simpa only [aP,one_add_one_eq_two] using xgl hex I hI j
lemma xgq (hex:Bo) (I:Fn (ℤ × ℤ)) (hI:(0:ℤ × ℤ)∉I)
   (cut n:ℕ) (start:(yf hex).card≤cut) (stop:cut+n≤I.card)
   (F:ℝ→ℝ) (mono:MonotoneOn F (Set.Ici 8)) :
   (∫ x:ℝ in (cut:ℝ)..((cut:ℝ)+n),F (y4 hex x)) ≤
     ∑ i:Fi n,F (yk hex I ⟨cut+i.val,by omega⟩):=by
 have h:Mn (fun x => F (y4 hex x)):=by
   intro x y le
   have low (t:ℝ):8≤y4 hex t:=la _ _
   exact mono (low x) (low y) (xg9 hex le)
 have b:=MonotoneOn.integral_le_sum (a:=n) (x₀:=(cut:ℝ))
   (h.monotoneOn (s:=ic (cut:ℝ) ((cut:ℝ)+n)))
 apply b.trans
 rw [← Fu]
 apply sm
 intro i _
 let j:Fi I.card:=⟨cut+i.val,by omega⟩
 have order:=xnn hex I hI j (by dsimp [j]; omega)
 have arg:(cut:ℝ)+((i.val+1:ℕ):ℝ)=j.val+1:=by simp [j]; ring
 change F (y4 hex _)≤F (yk hex I j)
 rw [arg]
 have low:8≤y4 hex ((j.val:ℝ)+1):=la _ _
 exact mono low (low.trans order) order
end G0
end
section
namespace G0
open Real Set
open scoped Interval
inductive T0 | logarithm | reciprocal | reciprocalSquare
def T0.weight (mode:T0) (u:ℝ):ℝ:=match mode with
 | .logarithm => l0 u
 | .reciprocal => 1/u
 | .reciprocalSquare => 1/u^2
def T0.primitive (mode:T0) (c u:ℝ):ℝ:=match mode with
 | .logarithm => u^2*(l0 u/2-1/4)+c*u*(l0 u-1)
 | .reciprocal => u+c*l0 u
 | .reciprocalSquare => l0 u-c/u
lemma xh3 (mode:T0) {u:ℝ} (hu:0<u) (c:ℝ) :
   Ha (mode.primitive c) ((u+c)*mode.weight u) u:=by
 have x:=h5 u
 have logx:=Real.hasDerivAt_log hu.ne'
 have con (z:ℝ):=h8 u z
 cases mode
 · convert! ((x.pow 2).mul ((logx.div_const 2).sub (con (1/4)))).add
     (((con c).mul x).mul (logx.sub (con 1))) using 1
   change (u+c)*l0 u=_
   dsimp
   field_simp
   ring
 · convert! x.add ((con c).mul logx) using 1
   change (u+c)*(1/u)=_
   field_simp
   ring
 · convert! logx.sub ((con c).div x hu.ne') using 1
   change (u+c)*(1/u^2)=_
   dsimp
   field_simp
   ring
def v2 (A c x:ℝ):ℝ:=s0 ((x+1)/A) - c
lemma xgn {A x:ℝ} (hA:0<A) (hx:0<x+1) (c:ℝ) :
   Ha (v2 A c) ((2*A*(v2 A c x+c))⁻¹) x:=by
 have pos:=ds hx hA
 convert! ((((h5 x).add_const 1).div_const A).sqrt pos.ne').sub_const c using 1
 simp only [mc,v2,dq,sN,mul_inv_rev,m5,
     id_eq]
 exact m1 ..
lemma xk7 (mode:T0) {A c a b:ℝ} (hA:0<A) (hc:0≤c)
   (hab:a≤b) (ha:0<v2 A c a) :
   let u:=v2 A c
   (∫ x in a..b,mode.weight (u x))=2*A*(mode.primitive c (u b)-mode.primitive c (u a)):=by
 intro u
 have mono:Mn u:=by
   intro x y h
   dsimp [u,v2]; gcongr
 have positive (x:ℝ) (hx:x∈uc a b):0<u x:=ha.trans_le (mono ((uI hab ▸ hx).1))
 have der (x:ℝ) (hx:x∈uc a b) :
     Ha (fun y => 2*A*mode.primitive c (u y)) (mode.weight (u x)) x:=by
   have hux:=positive x hx
   have pos:0<x+1:=by
     have hs:0<s0 ((x+1)/A):=by change 0<s0 ((x+1)/A)-c at hux; linarith
     exact (div_pos_iff_of_pos_right hA).mp (s3.mp hs)
   have nonzero:u x+c≠0:=by linarith
   convert! (((xh3 mode hux c).comp x (xgn hA pos c)).const_mul
       (2*A)) using 1
   change _=2*A*((u x+c)*mode.weight (u x)*(2*A*(u x+c))⁻¹)
   field_simp
 have continuity:Ci (fun x => mode.weight (u x)) (uc a b):=by
   have cu:Ct u:=by change Ct (fun x:ℝ => s0 ((x+1)/A)-c); fun_prop
   cases mode
   · exact cu.continuousOn.log (fun x hx => (positive x hx).ne')
   · exact cO.div cu.continuousOn (fun x hx => (positive x hx).ne')
   · exact cO.div (cu.pow 2).continuousOn (fun x hx =>
     pe _ (positive x hx).ne')
 rw [iq der continuity.intervalIntegrable]
 ring
lemma xba (mode:T0) (hex:Bo) {a b:ℝ} (hab:a≤b) :
   let A:=π/xe hex
   let c:ℝ:=9/10
   let mid:=Mi (Ma (A*(8+c)^2-1) a) b
   let u:=v2 A c
   (∫ x in a..b,mode.weight (y4 hex x)) =
     (mid-a)*mode.weight 8 +
       if mid=b then 0 else 2*A*(mode.primitive c (u b)-mode.primitive c (u mid)):=by
 intro A c mid u
 have ha:0<A:=ds ps (yt hex)
 have hc:0≤c:=by norm_num [c]
 let cross:=A*(8+c)^2-1
 have lo:a≤ mid:=le_min (lh _ _) hab
 have hi:mid≤b:=mv _ _
 have base (x:ℝ) (hx:x≤cross):y4 hex x=8:=by
   apply mW
   apply bT.mpr
   apply sI.mpr
   refine ⟨by positivity,(df ha).mpr ?_⟩
   change x≤A*(8+c)^2-1 at hx
   change x+1≤(8+c)^2*A
   linarith
 have high (x:ℝ) (hx:cross≤x):8≤u x:=by
   apply le_sub_iff_add_le.mpr
   apply lI
   apply (ld ha).mpr
   change A*(8+c)^2-1≤x at hx
   linarith
 have continuousW:Ci (fun x => mode.weight (y4 hex x)) u2:=by
   have h:Ct (y4 hex):=by unfold y4; fun_prop
   have pos (x:ℝ):0<y4 hex x:=l6 (by norm_num:(0:ℝ)<8)
       (la _ _)
   cases mode
   · exact h.continuousOn.log (fun x _ => (pos x).ne')
   · exact cO.div h.continuousOn (fun x _ => (pos x).ne')
   · exact cO.div (h.pow 2).continuousOn (fun x _ => pe _ (pos x).ne')
 have continuousF:=continuousOn_univ.mp continuousW
 rw [← iN (continuousF.intervalIntegrable a mid)
   (continuousF.intervalIntegrable mid b)]
 congr 1
 · by_cases e:a=mid
   · rw [←e]; simp
   · have xle:mid≤cross:=by
       apply (mF ..).trans
       apply mL lr
       by_contra! hx
       exact e (by change a=Mi (Ma cross a) b; rw [mH hx.le,min_eq_left hab])
     rw [ik (g:=fun _ => mode.weight 8)
       (fun x hx => by rw [base x (((uI lo ▸ hx).2).trans xle)])]
     simp
 · split
   · next e => rw [e]; simp
   · next e =>
       have eqn:mid=Ma cross a:=min_eq_left (by
         by_contra! gt
         exact e (min_eq_right gt.le))
       have hmid:cross≤ mid:=eqn ▸ la _ _
       rw [ik (g:=fun x => mode.weight (u x)) (fun x hx => by
         change mode.weight (Ma 8 (u x))=_
         rw [mH (high x (hmid.trans ((uI hi ▸ hx).1)))])]
       exact xk7 mode ha hc hi (l6 (by norm_num) (high mid hmid))
end G0
end
section
namespace G0
open Finset Real Set
open scoped Interval
def T0.sign (mode:T0):ℝ:=match mode with
 | .logarithm => 1
 | _ => -1
lemma xcp (mode:T0) :
   MonotoneOn (fun x => mode.sign*mode.weight x) (Ici 1):=by
 intro x hx y _ h
 have pos:0<x:=l6 zl hx
 cases mode
 · simpa [T0.sign,T0.weight] using l5 pos h
 · simpa [T0.sign,T0.weight] using nx (ov pos h)
 · simpa [T0.sign,T0.weight] using
     nx (ov (sj pos) (po pos.le h 2))
lemma ki (hex:Bo) (I:Fn (ℤ × ℤ)) (hI:(0:ℤ × ℤ)∉I)
   (j:Fi I.card):1≤yk hex I j:=by
 let v:=w0 hex I j
 have ne:(v:ℤ × ℤ)≠0:=fun eq => hI (eq ▸ v.property)
 have lo:1≤xz hex v:=by
   apply xcr
   by_contra! h
   exact ne (Px h.1 h.2)
 apply lI
 norm_num
 exact_mod_cast lo
lemma xfx (hex:Bo) (I:Fn (ℤ × ℤ))
   (hI:(0:ℤ × ℤ)∉I) (mode:T0) :
   let S:=yf hex
   let cut:=Mi I.card S.card
   (∑ j:Fi cut,mode.sign*mode.weight
     (yk hex S ⟨j.val,j.isLt.trans_le (mv ..)⟩)) +
     mode.sign*(∫ x in (cut:ℝ)..(I.card:ℝ),mode.weight (y4 hex x)) ≤
     ∑ j:Fi I.card,mode.sign*mode.weight (yk hex I j):=by
 intro S cut
 let n:=I.card-cut
 have hc:cut≤I.card:=mF ..
 have hS:cut≤S.card:=mv ..
 have len:cut+n=I.card:=by dsimp [n]; omega
 let F:=fun x => mode.sign*mode.weight x
 let g (j:Fi (cut+n)):=F (yk hex I (j.cast len))
 have splitSum:(∑ j:Fi I.card,F (yk hex I j))=∑ j,g j:=by
   apply fq (finCongr len.symm)
   intro j; rfl
 change _≤∑ j:Fi I.card,F (yk hex I j)
 rw [splitSum,Fm]
 apply a1
 · apply sm
   intro j _
   let i:Fi I.card:=⟨j,j.isLt.trans_le hc⟩
   have bounds:=xbn hex I hI i
   have small:i.val<(yf hex).card:=j.isLt.trans_le hS
   simp only [small,↓reduceDIte] at bounds
   have nonzero:(0:ℤ × ℤ)∉S:=fun h => ((zk hex 0).mp h).1 rf
   exact xcp mode (ki hex S nonzero _) (ki hex I
       hI _) bounds
 · by_cases e:n=0
   · have stop:cut=I.card:=by omega
     haveI:IsEmpty (Fi n):=by rw [e]; infer_instance
     simp [stop,Fintype.sum_empty]
   · have large:S.card≤cut:=by dsimp [n,cut] at *; omega
     have z:=xgq hex I hI cut n large len.le F
       ((xcp mode).mono (Ici_subset_Ici.mpr (by norm_num)))
     rw [show (cut:ℝ)+n=(I.card:ℝ) by exact_mod_cast len] at z
     change (∫ x in (cut:ℝ)..(I.card:ℝ),mode.sign*mode.weight (y4 hex x))≤_ at z
     rw [dX] at z
     apply z.trans_eq
     apply s9 rf
     intro j _
     apply cA F
     apply cA (yk hex I)
     apply Fx
     simp [Fin.natAdd]
def kp (hex:Bo) (M W:ℕ) (s:ℤ × ℤ):Fn (ℤ × ℤ) :=
 ((xq hex M W).erase s).image (fun i => y3 hex i-y3 hex s)
lemma xfw (hex:Bo) {M W:ℕ} {s:ℤ × ℤ}
   (hs:s∈xq hex M W) :
   (kp hex M W s).card=(xq hex M W).card-1:=by
 rw [kp,dC,cP hs]
 exact (xbo hex s).mono (eC ..)
lemma xdm (hex:Bo) {M W:ℕ} {s:ℤ × ℤ}
   (hs:s∈xq hex M W):(0:ℤ × ℤ)∉kp hex M W s:=by
 intro h
 obtain ⟨i,hi,e⟩:=mT.mp h
 obtain ⟨ne,mem⟩:=mC.mp hi
 exact ne (jr hex mem hs (s5.mp e))
lemma xka (hex:Bo) {M W:ℕ} {s:ℤ × ℤ} (hs:s∈xq hex M W)
   (ω:ℝ) (hω:0<ω) (F:ℝ→ℝ) :
   let I:=kp hex M W s
   (∑ i∈(xq hex M W).erase s,F (‖xr hex ω s-xr hex ω i‖/ω)) =
     ∑ j:Fi I.card,F (yk hex I j):=by
 intro I
 let e:=w0 hex I
 have sorting:(∑ j:Fi I.card,F (yk hex I j)) =
     ∑ v:I,F (s0 (xz hex v:ℝ)):=fq e _ _ (fun _ => rf)
 rw [sorting]
 rw [I.sum_coe_sort (fun v:ℤ × ℤ => F (s0 (xz hex v:ℝ)))]
 apply Finset.sum_bij (fun i _ => y3 hex i-y3 hex s)
 · intro i hi; exact mem_image_of_mem _ hi
 · intro i hi j hj eqn
   exact xbo hex s (mC.mp hi).2 (mC.mp hj).2 eqn
 · intro j hj
   obtain ⟨a,ha,e⟩:=mT.mp hj
   exact ⟨a,ha,e⟩
 · intro i hi
   congr 1
   have eqn:=xlp hex hs (mC.mp hi).2 ω
   rw [nv]
   apply (d3 hω.ne').mpr
   have nz:0≤(xz hex (y3 hex i-y3 hex s):ℝ):=by
     by_contra! neg
     linarith [bU (sj hω) neg,se (‖xr hex ω
         i-xr hex ω s‖)]
   nlinarith [ss nz,mo (s6
     (xz hex (y3 hex i-y3 hex s):ℝ)) hω.le,
     nm (xr hex ω i-xr hex ω s),
     mg (ss nz).le (se ω),
     mg (ss nz).ge (se ω)]
def xo (mode:T0) (hex:Bo) (n:ℕ):ℝ :=
 let S:=yf hex
 let cut:=Mi n S.card
 let A:=π/xe hex
 let c:ℝ:=9/10
 let mid:=Mi (Ma (A*(8+c)^2-1) (cut:ℝ)) (n:ℝ)
 let u:=v2 A c
 (∑ j:Fi cut,mode.weight (yk hex S ⟨j.val,j.isLt.trans_le (mv ..)⟩)) +
   ((mid-cut)*mode.weight 8+if mid=(n:ℝ) then 0
     else 2*A*(mode.primitive c (u n)-mode.primitive c (u mid)))
lemma wd (mode:T0) (hex:Bo) {M W:ℕ}
   {s:ℤ × ℤ} (hs:s∈xq hex M W) {ω:ℝ} (hω:0<ω) :
   mode.sign*xo mode hex ((xq hex M W).card-1) ≤
     ∑ i∈(xq hex M W).erase s,
       mode.sign*mode.weight (‖xr hex ω s-xr hex ω i‖/ω):=by
 let I:=kp hex M W s
 rw [xka hex hs ω hω (fun r => mode.sign*mode.weight r)]
 rw [← xfw hex hs]
 have bound:=xfx hex I (xdm hex hs) mode
 let cut:=Mi I.card (yf hex).card
 have le:(cut:ℝ)≤(I.card:ℝ):=by exact_mod_cast (mF I.card (yf
     hex).card)
 dsimp only at bound
 rw [xba mode hex le,← m2,← mA] at bound
 exact bound
lemma wm (hex:Bo) {M W:ℕ} {s:ℤ × ℤ}
   (hs:s∈xq hex M W) {ω:ℝ} (hω:2≤ω) :
   let I:=xq hex M W
   let n:=I.card-1
   let d:=fun i => ‖xr hex ω s-xr hex ω i‖
   (n:ℝ)*l0 ω+xo .logarithm hex n≤∑ i∈I.erase s,l0 (d i) ∧
   (∑ i∈I.erase s,(d i)⁻¹)≤xo .reciprocal hex n/2 ∧
   (∑ i∈I.erase s,((d i)⁻¹)^2)≤xo .reciprocalSquare hex n/4:=by
 intro I n d
 have pos:0<ω:=by linarith
 have distpos (i:ℤ × ℤ) (hi:i∈I.erase s):0<d i :=
   pos.trans_le (xdz hex hs (mC.mp hi).2 (mC.mp hi).1.symm)
 have L:=wd .logarithm hex hs pos
 have S:=wd .reciprocal hex hs pos
 have T:=wd .reciprocalSquare hex hs pos
 change _*xo _ hex n≤∑ i∈I.erase s,_*T0.weight _ (d i/ω) at L S T
 simp only [T0.sign,T0.weight,oe,n9,sC,
     neg_le_neg_iff] at L S T
 have rewriteL:(∑ i∈I.erase s,l0 (d i/ω))=(∑ i∈I.erase s,l0 (d i))-(n:ℝ)*l0 ω:=by
   calc
     _=∑ i∈I.erase s,(l0 (d i)-l0 ω):=s9 rf (fun i hi =>
       lj (distpos i hi).ne' pos.ne')
     _=_:=by rw [sM,sh,nq,cP hs]
 have R:(∑ i∈I.erase s,1/(d i/ω))=ω*∑ i∈I.erase s,(d i)⁻¹:=by
   rw [m2]; apply s9 rf; intro i _; simp [dq,mc]
 have R2:(∑ i∈I.erase s,1/(d i/ω)^2)=ω^2*∑ i∈I.erase s,((d i)⁻¹)^2:=by
   rw [m2]; apply s9 rf; intro i _; simp [dq,mc,mw]
 rw [rewriteL] at L
 rw [R] at S
 rw [R2] at T
 refine ⟨by linarith,?_,?_⟩
 · have nonneg:0≤∑ i∈I.erase s,(d i)⁻¹ :=
     sv (fun i hi => iv.mpr (distpos i hi).le)
   nlinarith [mg hω nonneg]
 · have nonneg:0≤∑ i∈I.erase s,((d i)⁻¹)^2:=sv (fun i _ => se _)
   have scale:4≤ω^2:=by nlinarith [se (ω-2)]
   nlinarith [mg scale nonneg]
end G0
end
section
namespace G0.U0
open Real Finset MeasureTheory Set
open scoped Interval
private lemma xg2 (hex:Bo):3<π/xe hex ∧
   π/xe hex<4:=by
 have hp:=yt hex
 have lo:(4/5:ℝ)≤xe hex:=by
   cases hex <;> simp only [xe,Bf,↓rd]
   · norm_num
   · nlinarith [ss (by norm_num:(0:ℝ)≤3),s6 3]
 constructor
 · rw [lq hp]; linarith [(xcx hex).2,pg]
 · rw [d0 hp]; linarith [ph]
private lemma xkz (hex:Bo):(yf hex).card≤400:=by
 let S:=yf hex
 have nz:(0:ℤ × ℤ)∉S:=fun h => ((zk hex _).1 h).1 rf
 have pack:=j9 hex S (R:=8) (by norm_num) nz (by
   intro i hi
   exact_mod_cast (by simpa using ((zk hex _).1 hi).2 :
     xz hex i≤(8:ℤ)^2))
 have:(S.card:ℝ)≤400:=by linarith [(xg2 hex).2]
 exact_mod_cast this
private def cut (hex:Bo) (n:ℕ):=Mi n (yf hex).card
private lemma xfh (mode:T0) (hex:Bo) (n:ℕ) :
   xo mode hex n =
   (∑ j:Fi (cut hex n),mode.weight (yk hex (yf hex)
     ⟨j.val,j.isLt.trans_le (mv ..)⟩)) +
   ∫ x in ((cut hex n:ℕ):ℝ)..(n:ℝ),mode.weight (y4 hex x):=by
 rw [xba mode hex (by exact_mod_cast (mF n _ :
   cut hex n≤n))]
 rfl
private lemma xjx {f:ℝ→ℝ} {a b B:ℝ} (h:a≤b) (cont:Ct f)
   (bound:∀ x,f x≤B):(∫ x in a..b,f x)≤(b-a)*B:=by
 simpa using iX (μ:=Me) h (cont.intervalIntegrable a b)
   (ib (c:=B)) (fun x _ => bound x)
lemma xk5 (hex:Bo) (n:ℕ) :
   xo .reciprocal hex n≤n/8+400 ∧
   xo .reciprocalSquare hex n≤n/64+400:=by
 let S:=yf hex
 let k:=cut hex n
 have kn:(k:ℝ)≤n:=by exact_mod_cast (mF ..:k≤n)
 have ks:(k:ℝ)≤400:=by
   exact_mod_cast ((mv ..:k≤S.card).trans (xkz hex))
 have nz:(0:ℤ×ℤ)∉S:=fun h => ((zk hex _).1 h).1 rf
 have pos (x:ℝ):0<y4 hex x:=l6 (by norm_num:(0:ℝ)<8)
   (la ..)
 have eight (x:ℝ):8≤y4 hex x:=la ..
 have ct:Ct (y4 hex):=by unfold y4; fun_prop
 have prefix_bound (f:ℝ→ℝ) (bound:∀ r ≥ 1,f r≤1) :
     (∑ j:Fi k,f (yk hex S ⟨j.val,j.isLt.trans_le (mv ..)⟩))≤k:=by
   exact (sm (fun j _ => bound _ (ki hex S nz _))).trans_eq (by simp)
 constructor
 · rw [xfh]
   have a:=prefix_bound (fun r => 1/r) (fun r h => (d1 (by linarith)).2 h)
   have b:=xjx kn (cG.div ct (fun x => (pos x).ne'))
     (fun x => ov (by norm_num:(0:ℝ)<8) (eight x))
   change _+_≤_
   apply (a1 a b).trans
   linarith [c0 (α:=ℝ) k]
 · rw [xfh]
   have a:=prefix_bound (fun r => 1/r^2)
     (fun r h => (d1 (by positivity)).2 (by nlinarith))
   have b:=xjx kn
     (cG.div (ct.pow 2) (fun x => (sj (pos x)).ne'))
     (fun x => ov (by norm_num:(0:ℝ)<8^2)
       (po (by norm_num) (eight x) 2))
   apply (a1 a b).trans
   linarith [c0 (α:=ℝ) k]
lemma xlb (hex:Bo) (n:ℕ) (hn:400≤n) :
   let c:=π/xe hex
   (n:ℝ)/2*l0 (n/c)+n*(l0 (9/10) - 1/2) - 900 ≤
     xo .logarithm hex n:=by
 intro c
 obtain ⟨cl,cu⟩:3<c∧c<4:=xg2 hex
 have cp:0<c:=by linarith
 let S:=yf hex
 let k:=cut hex n
 have ks:(k:ℝ)≤400:=by
   exact_mod_cast ((mv ..:k≤S.card).trans (xkz hex))
 have nd:(400:ℝ)≤n:=by exact_mod_cast hn
 have nz:(0:ℤ×ℤ)∉S:=fun h => ((zk hex _).1 h).1 rf
 have pref:0≤∑ j:Fi k,l0 (yk hex S ⟨j.val,
     j.isLt.trans_le (mv ..)⟩) :=
   sv (fun _ _ => l1 (ki hex S nz _))
 let f (x:ℝ):=l0 (y4 hex x)
 let b (x:ℝ):=l0 (x/c)/2+l0 (9/10)
 let B (x:ℝ):=x*(b x-1/2)
 have ct:Ct f:=by
   apply Continuous.log (by unfold y4; fun_prop)
   exact fun x => (l6 (by norm_num:(0:ℝ)<8) (la ..)).ne'
 have fpos (x:ℝ):0≤f x:=l1
   (l8 (by norm_num:(1:ℝ)≤8) (la ..))
 have span:0≤∫ x in (k:ℝ)..400,f x :=
   iY ks (fun x _ => fpos x)
 have dom (x:ℝ) (hx:400≤x):b x≤f x:=by
   have xpos:0<x/c:=ds (by linarith) cp
   have nine:9≤ s0 (x/c):=lI ((ld cp).2 (by linarith))
   have inc:s0 (x/c)≤ s0 ((x+1)/c):=by gcongr; linarith
   have radius:(9/10)*s0 (x/c)≤y4 hex x :=
     (by linarith:(9/10)*sqrt (x/c)≤ sqrt ((x+1)/c) - 9/10).trans (lh ..)
   have cmp:=l5 (m4 (by norm_num) (s3.mpr xpos)) radius
   rw [ll (by norm_num) (s3.mpr xpos).ne',lB xpos.le] at cmp
   dsimp [b,f]; linarith
 have bcont:Ci b (uc 400 (n:ℝ)):=by
   apply ContinuousOn.add _ cO
   apply ContinuousOn.div_const
   apply ContinuousOn.log (by fun_prop)
   intro x hx
   have:=(uI nd ▸ hx).1
   exact (ds (by linarith) cp).ne'
 have deriv (x:ℝ) (hx:x∈uc 400 (n:ℝ)):Ha B (b x) x:=by
   have:=(uI nd ▸ hx).1
   have xp:0<x:=by linarith
   have der:=(((((h5 x).div_const c).log (ds xp cp).ne').div_const 2
     ).add_const (l0 (9/10))).sub_const (1/2)
   convert! (h5 x).mul der using 1
   change b x=1*(b x-1/2)+x*((1/c/(x/c))/2)
   field_simp
   ring
 have integral:=iX (μ:=Me) nd bcont.intervalIntegrable
   (ct.intervalIntegrable _ _) (fun x hx => dom x hx.1)
 rw [iq deriv bcont.intervalIntegrable] at integral
 have upper:l0 (400/c)≤8*l0 2:=by
   rw [show (8:ℝ)*l0 2=l0 (2^8) by rw [l2]; norm_num]
   apply l5 (ds (by norm_num) cp)
   apply (df cp).2
   linarith
 have fixed:B 400≤900:=by
   dsimp [B,b]
   linarith [lQ,ly (by norm_num:(0:ℝ)<9/10)]
 rw [xfh]
 change _≤_+∫ x in (k:ℝ)..n,f x
 rw [← iN (ct.intervalIntegrable (k:ℝ) 400)
   (ct.intervalIntegrable 400 n)]
 change _≤(∑ j:Fi k,l0 (yk hex S _))+_
 dsimp only [B,b] at integral
 dsimp only [B,b] at fixed
 linarith
end G0.U0
end
section
namespace G0.U0
open Real Finset
def v3 (hex:Bo):=20+(1/2 - ke hex)/48
def w5 (hex:Bo):=20+(51/100+ke hex)/48
def zm (hex:Bo):=18*xe hex
def qs (hex:Bo) :=
 zm hex+(xe hex/2+z7 hex)/48
private lemma xpa (R h:ℝ) {t:ℝ} (ht:0<t) :
   v7 (t*R) (t*h)=t^2*v7 R h:=by
 unfold v7
 rw [aS _ _ ht.ne']
 ring
private lemma xno (R h:ℝ) {t:ℝ} (ht:0<t) :
   ka (t*R) (t*h)=t^4*ka R h:=by
 unfold ka
 rw [aS _ _ ht.ne']
 ring
private lemma xlu (hex:Bo) :
   1/2≤ke hex∧ke hex≤1 ∧
   0<v3 hex∧0<w5 hex ∧
   0≤zm hex∧zm hex≤v3 hex ∧
   0≤qs hex∧qs hex≤w5 hex:=by
 have v:=yt hex
 have vu:=(xcx hex).2
 have off:0≤z7 hex∧z7 hex≤xe hex/3:=by
   cases hex <;> simp only [z7,Bf,↓rd] <;>
     constructor <;> linarith
 have sq:=ss (by positivity:0≤1+xe hex^2)
 have pos:=s6 (1+xe hex^2)
 have bound:=po v.le vu 2
 unfold ke v3 w5 qs zm
 unfold ke
 constructor
 · nlinarith [se (xe hex)]
 constructor
 · nlinarith
 repeat' apply Ai
 all_goals nlinarith [off.1,off.2,se (xe hex)]
lemma xfp (hex:Bo) (t:ℕ) (floor:48≤t) :
   let I:=xq hex (36*t+1) (40*t+1)
   let v:=xe hex
   let A₀:=v7 (v3 hex) (zm hex)
   let A₁:=v7 (w5 hex) (qs hex)
   let I₁:=ka (w5 hex) (qs hex)
   (t:ℝ)^2*A₀≤I.card*v∧I.card*v≤(t:ℝ)^2*A₁ ∧
     v*(∑ i∈I,‖xr hex 1 i‖^2)≤(t:ℝ)^4*I₁:=by
 intro I v A₀ A₁ I₁
 obtain ⟨pb,pu,rp,sp,hp,hr,op,os⟩:=xlu hex
 have tp:(48:ℝ)≤t:=by exact_mod_cast floor
 have pos:(0:ℝ)<t:=by linarith
 have vp:=yt hex
 have off:0≤z7 hex:=by
   unfold z7
   split <;> positivity
 have radiusL:(t:ℝ)*v3 hex≤((40*t+1:ℕ):ℝ)/2-ke hex:=by
   unfold v3
   push_cast
   nlinarith [mo (sg.mpr tp) (sg.mpr pb)]
 have radiusU:((40*t+1:ℕ):ℝ)/2+ke hex<(t:ℝ)*w5 hex:=by
   unfold w5
   push_cast
   nlinarith [mo (sg.mpr tp) (by linarith:0≤51/100+ke hex)]
 have rowL:(t:ℝ)*zm hex≤((18*t:ℕ):ℝ)*xe hex:=by
   unfold zm; push_cast; linarith only
 have rowU:((18*t:ℕ):ℝ)*xe hex+xe hex/2+z7 hex ≤
     (t:ℝ)*qs hex:=by
   unfold qs zm
   push_cast
   nlinarith [mo (sg.mpr tp)
     (by linarith:0≤xe hex/2+z7 hex)]
 have low:=xhx hex (18*t) (40*t+1) (m4 pos rp)
   (mo pos.le hp) (me hr pos.le) radiusL rowL
 have high:=xhw hex (18*t) (40*t+1) (m4 pos sp)
   (mo pos.le op) (me os pos.le) radiusU rowU
 have energy:=xc8 hex (18*t) (40*t+1) (m4 pos sp)
   (mo pos.le op) (me os pos.le) radiusU rowU
 rw [xpa _ _ pos] at low high
 rw [xno _ _ pos] at energy
 have indices:2*(18*t)+1=36*t+1:=by omega
 rw [indices] at low high energy
 refine ⟨low,high,?_⟩
 apply l8 _ energy
 apply me _ vp.le
 apply le_add_of_nonneg_right
 positivity
lemma xhp (hex:Bo):0<v7 (v3 hex) (zm hex):=by
 obtain ⟨_,_,r,_,_,_,_,_⟩:=xlu hex
 have h:0<zm hex:=m4 (by norm_num) (yt hex)
 have u:=arcsin_pos.mpr (ds h r)
 have upper:=b9 (zm hex/v3 hex)
 have s:=sin_nonneg_of_mem_Icc (show 2*ah (zm hex/v3 hex) ∈
   ic 0 π from ⟨by linarith,by linarith⟩)
 exact m4 (sj r) (by linarith)
lemma xia (hex:Bo) (t:ℕ) (floor:48≤t) :
   let I:=xq hex (36*t+1) (40*t+1)
   we I (xr hex 1)≤(t:ℝ)^2 *
     (ka (w5 hex) (qs hex) /
       v7 (v3 hex) (zm hex)):=by
 intro I
 have area:=xhp hex
 obtain ⟨lo,_,energy⟩:=xfp hex t floor
 have tp:0<(t:ℝ):=by exact_mod_cast (by omega:0<t)
 have vp:=yt hex
 have nc:(0:ℝ)<I.card:=by
   change (t:ℝ)^2*_≤(I.card:ℝ)*_ at lo
   have:=(m4 (sj tp) area).trans_le lo
   exact (mul_pos_iff_of_pos_right vp).1 this
 have eqn (i:ℤ × ℤ):‖xr hex 1 i‖^2 ≥ 0:=se _
 have nn:=sv (s:=I) (fun i _ => eqn i)
 unfold we
 apply (df nc).2
 rw [← my,dm,ld area]
 change (t:ℝ)^2*_≤(I.card:ℝ)*_ at lo
 have scale:=me lo nn
 have outside:=mg energy (c0 (α:=ℝ) I.card)
 apply le_of_mul_le_mul_left (a:=(t:ℝ)^2) _ (sj tp)
 nlinarith only [scale,outside]
lemma xj9 (hex:Bo) (t:ℕ) (floor:48≤t) {ω:ℝ} (hp:0≤ω) :
   let I:=xq hex (36*t+1) (40*t+1)
   wt I (xr hex ω)≤(if hex then ω*s0 3/3 else 0) ∧
   we I (xr hex ω)≤(ω*(t:ℝ))^2 *
     (ka (w5 hex) (qs hex) /
       v7 (v3 hex) (zm hex)):=by
 intro I
 refine ⟨xf0 hex hp _ _,?_⟩
 have scaled:=me (xia hex t floor) (se ω)
 rw [xgt] at scaled ⊢
 simpa only [ow,oe,my,mw,m1] using scaled
lemma xhi (hex:Bo) (t:ℕ) (floor:48≤t) :
   let n:=(xq hex (36*t+1) (40*t+1)).card - 1
   let c:=π/xe hex
   (n:ℝ)/2*l0 (n/c)+n*(l0 (9/10) - 1/2) - 900 ≤
     xo .logarithm hex n ∧
   xo .reciprocal hex n≤n/8+400 ∧
     xo .reciprocalSquare hex n≤n/64+400:=by
 intro n c
 have fits:(2*0+1)^2+(2*(18*t)+1)^2≤(40*t+1)^2:=by nlinarith
 have count:=xew hex (18*t) 0 (40*t+1) fits
 simp only [Nat.mul_zero,ze,mY,← aL] at count
 norm_num at count
 have enough:400≤n:=by dsimp [n]; omega
 exact ⟨xlb hex n enough,xk5 hex n⟩
end G0.U0
end
section
namespace G0.U0
open Scalar Real
def xqj (hex outer:Bo) (ratio:Value) :=
 match hex,outer with
 | Bl,Bl => xm9 ratio 1.120215250 1.120215262
 | Bl,Bt => xm9 ratio 1.118350542 1.118350555
 | Bt,Bl => xm9 ratio 0.893953347 0.893953360
 | Bt,Bt => xm9 ratio 0.893426356 0.893426369
def xju (hex outer:Bo) (radius height:Value):Value × Value :=
 let u:=xqj hex outer (height/radius)
 let s:=sine (2*u)
 (radius^(2:ℕ)*(2*u+s),radius^(4:ℕ)*(u+s/3-sine (4*u)/12))
def xmp (hex:Bo):Value:=if hex then root 3/2 else 1
def xm5:Value:=1/48
def v5 (hex:Bo):Value × Value × Value :=
 let v:=xmp hex
 let offset:=if hex then v/3 else 0
 let pad:=root (1+v^(2:ℕ))/2
 let ri:=20+(1/2-pad)*xm5
 let ro:=20+(51/100+pad)*xm5
 let ai:=(xju hex Bl ri (18*v)).1
 let outer:=xju hex Bt ro (18*v+(v/2+offset)*xm5)
 (ai/v,outer.1/v,root (outer.2/ai))
lemma xm3 (hex:Bo) :
   (v5 hex).1.val=v7 (v3 hex) (zm hex)/xe hex ∧
   (v5 hex).2.1.val=v7 (w5 hex) (qs hex)/xe hex ∧
   (v5 hex).2.2.val=s0 (ka (w5 hex) (qs hex) /
     v7 (v3 hex) (zm hex)):=by
 have ang (outer:Bo) (x:Value):(xqj hex outer x).val=ah x.val:=by
   cases hex <;> cases outer <;> rfl
 have sn (x:Value):(sine x).val=si x.val:=by rfl
 have sq (x:Value):(root x).val=s0 x.val:=by rfl
 cases hex <;>
   norm_num [v5,xju,xmp,xm5,v7,ka,v3,
     w5,zm,qs,ke,z7,xe,ang,sn,sq,
     dq]
lemma xl0 (a:Value) (r:ℚ) (h:a.ok && Dc (r<a.lo)):(r:ℝ)<a.val:=by
 obtain ⟨ok,lower⟩:=Ba.mp h
 exact (by exact_mod_cast od lower:(r:ℝ)<a.lo).trans_le (a.sound ok).1
end G0.U0
end
section
namespace G0
open Finset NumberField LSG.W0
def xay (hex:Bo) (a b M t:ℕ) (H:ℝ):ℝ :=
 t*(l0 4+3*(1+l0 b))+a*(if hex then 0 else l0 (5/4)) +
   b*(H+l0 (3*((M:ℝ)+4)))
def xnw (hex:Bo) (a b M t:ℕ):ℝ :=
 4^t*((if hex then 1 else (5/4:ℝ))^a*(4*((M:ℝ)+4))^b)
def xmm (hex:Bo) (a b M t:ℕ) (B:ℝ):ℝ :=
 (8/7)*64^t*B^(2*a+b)*((if hex then 1 else (5/4:ℝ))^a*b*(4*((M:ℝ)+4))^b)
lemma xfg [hc7:AD0] {K:Type*} [Fe K] [Nb K]
   (φ:K →+* ℂ) (hex sign:Bo) (hhex:hex=Bl) (p:Fi 2→K) (hne:p 0≠0)
   {a b M W T t₀:ℕ} [NZ M] [NZ T]
   (odd:M % 2=1) (size:3≤M) (width:M≤W) (vb:M≤b)
   (cutoff:4*a*b+3*b<M*T) (cap:M*t₀<(a+1)*(b+1)) (ord:t₀≤T)
   (H d Φ₀ Φ ρ R₀ R₁ B₀ B₁ Δ E₀ E₁ M₁:ℝ)
   (height:xm p≤H) (degree:(Mo ℚ K:ℝ)≤d)
   (posΦ:0≤Φ₀) (posρ:0≤ρ) (posE₀:0≤E₀) (posE₁:0≤E₁) (posM:0<M₁)
   (rs:∀ n:ℕ,l0 ((Ic 1 n).lcm id:ℕ)≤(3:ℝ)*n)
   (hω:2≤x1 hex) (nNodes:2≤(xq hex M W).card)
   (inner:x1 hex*W/2+1≤R₀) (outer:R₀<R₁)
   (sgn:hex=Bt→ CM.x5.derivWeierstrassP CM.xoc =
     (if sign then (1:ℂ) else -1)*Complex.I)
   (near:∀ k,‖φ (p k)‖≤4) (beta:‖q0 hex‖≤4) (theta:‖zz hex‖≤2)
   (dx:‖q0 hex-φ (p 0)‖≤Δ) (dy:‖zz hex-φ (p 1)‖≤Δ)
   (pB₀:0≤B₀) (pB₁:0≤B₁)
   (sigma₀:∀ z:ℂ,‖z‖≤R₀→‖x4 (ya hex) z‖≤B₀)
   (sigma₁:∀ z:ℂ,‖z‖≤R₁+1→‖x4 (ya hex) z‖≤B₁)
   (earlyH:∀ t<t₀,xay hex a b M t H≤Φ₀)
   (lateH:∀ t<T,xay hex a b M t H≤Φ)
   (earlyN:∀ t<t₀,xnw hex a b M t≤ep ρ)
   (errors:∀ t<T,xmm hex a b M t B₀≤ if t<t₀ then E₀ else E₁)
   (global:B₁^(2*a+b)*3^a*(1+2*R₁)^b≤M₁) :
   let I:=xq hex M W
   let ω:=x1 hex
   let nodes:=xr hex ω
   let r:=ω*W/2
   let n:=I.card-1
   let L:=(a+1)*(b+1)
   let q:=((M*t₀:ℕ):ℝ)/((L:ℝ)-(M*t₀:ℕ))
   let logs:=(n:ℝ)*l0 ω+xo .logarithm hex n
   ep (-(d*(Φ+q*Φ₀)+q*ρ+(1+q)*(d+1)/2*l0 L)) ≤
     ep (-y1 I nodes r R₀ R₁*t₀)*M₁+
       Δ*(xa9 I nodes r R₀ R₁ logs (xo .reciprocal hex n)
            (xo .reciprocalSquare hex n) t₀*E₀+E₁):=by
 intro I ω nodes r n L q logs
 let A:=wf hex sign a b M T p
 have rank:=xjs φ hex sign hhex p hne vb cutoff
 have bound (t:Fi T) (j:Fi M):xm (A.col (fi (t,j))) ≤
     xay hex a b M t.val H:=by
   apply (xh0 hex sign hhex _ _ _ _ odd p t j rs).trans
   unfold xay
   gcongr
 have idxEarly (t:Fi T) (j:Fi M) (le:(fi (t,j)).val<M*t₀):t.val<t₀:=by
   change j.val+M*t.val<M*t₀ at le
   by_contra! h
   linarith [mD M h]
 have inside (s:ℤ × ℤ) (hs:s∈I):‖nodes s‖≤r :=
   xb9 (ω:=ω) hex (by dsimp [ω]; linarith) hs
 have dpos:=(nm _).trans dx
 apply xal φ A rank cap ord d Φ₀ Φ ρ degree posΦ posρ _ _ _
   I nodes r R₀ R₁ logs _ _ M₁ Δ E₀ E₁ nNodes (by dsimp [r,ω]; positivity)
   inner outer dpos posE₀ posE₁ posM inside _ _ _ _
   (jj (ya hex) (zz hex) a b) (xbd ..) _
   (qk M T) (fun s => xcb hex a b (nodes s)) _ _ _ _
 · rintro i early
   obtain ⟨⟨t,j⟩,rfl⟩:=fi.surjective i
   exact (bound t j).trans (earlyH t (idxEarly t j early))
 · rintro i _
   obtain ⟨⟨t,j⟩,rfl⟩:=fi.surjective i
   exact (bound t j).trans (lateH t t.isLt)
 · rintro i early k
   obtain ⟨⟨t,j⟩,rfl⟩:=fi.surjective i
   exact (xjt φ hex sign hhex _ _ _ _ odd p near t j k).trans (earlyN t (idxEarly t j
       early))
 · intro s hs i hi
   exact hω.trans (xdz hex hs (mC.mp hi).2 (mC.mp hi).1.symm)
 · intro s hs; exact (wm hex hs hω).1
 · intro s hs; exact (wm hex hs hω).2.1
 · intro s hs; exact (wm hex hs hω).2.2
 · intro z hz k; exact (xgx _ _ _ _ _ hz.le theta pB₁ sigma₁ k).trans global
 · intro s _ l hl; exact xki ord s hl
 · exact fun i h => xcl hex odd size width i h
 · intro s hs t _; exact xma hex hhex hs t
 · intro s hs t ht k
   apply (xer φ hex sign hhex odd p hs ht k B₀ R₀ Δ sgn near beta
     (by linarith) dx dy ((add_le_add_left (inside s hs) 1).trans inner) pB₀ sigma₀).trans
   exact (mg (errors t ht) dpos).trans_eq (mc ..)
end G0
end
section
namespace G0
open Real
def xap (hex:Bo):ℝ:=if hex then 1 else 5/4
lemma jk (hex:Bo):1≤xap hex:=by cases hex <;> norm_num [xap]
def xga (hex:Bo) (M b:ℕ) (τ A x z:ℝ) :=
 z*(l0 4+3*(1+l0 b))+A*l0 (xap hex)+b/τ+b*l0 (3*((M:ℝ)+4))/x
lemma j3 (hex:Bo) {M b a k:ℕ} {τ A H x t z:ℝ}
   (hx:0<x) (hxt:x≤t) (hτ:0<τ) (hH:τ*H≤t) (hb:1≤b)
   (hk:(k:ℝ)≤t*z) (ha:(a:ℝ)≤A*t) :
   xay hex a b M k H≤t*xga hex M b τ A x z:=by
 have mx:1≤3*((M:ℝ)+4):=by linarith [c0 (α:=ℝ) M]
 have lx:(if hex then 0 else l0 (5/4))=l0 (xap hex):=by cases hex <;> simp [xap]
 unfold xay xga
 rw [lx]
 apply xk1 hx hxt hτ hH lr (by positivity) hk ha _ (l1 (jk
     hex)) (l1 mx)
 have:0≤l0 (b:ℝ):=l1 (by exact_mod_cast hb)
 linarith [l1 (by norm_num:(1:ℝ)≤4)]
lemma xbu {t x C:ℝ} (hx:0<x) (hxt:x≤t) (hc:0≤C):C≤t*(C/x):=by
 rw [← my,ld hx]
 linarith [mg hxt hc]
def xef (hex:Bo) (M b:ℕ) (A x:ℝ) :=
 l0 4+A*l0 (xap hex)+b*l0 (4*((M:ℝ)+4))/x
lemma xfu (hex:Bo) {M b a k:ℕ} {A x t:ℝ}
   (hx:0<x) (hxt:x≤t) (hk:(k:ℝ)≤t) (ha:(a:ℝ)≤A*t) :
   xnw hex a b M k≤ep (t*xef hex M b A x):=by
 have xf:=(zl.trans_le (jk hex))
 have K:1≤4*((M:ℝ)+4):=by linarith [c0 (α:=ℝ) M]
 have Kpos:=zl.trans_le K
 change 4^k*(xap hex^a*(4*((M:ℝ)+4))^b)≤_
 rw [← lA (by positivity),ll (by positivity) (by positivity),
   ll (by positivity) (by positivity),l2,l2,l2]
 unfold xef
 have j:=xbu hx hxt (mo (c0 b) (l1 K))
 nlinarith only [j,mg ha (l1 (jk hex)),
   mg hk (l1 (by norm_num:(1:ℝ)≤4))]
def xde (b:ℕ) (A x V:ℝ):=(2*A+b/x)*V
lemma xa2 {a b:ℕ} {A x t V:ℝ} (hx:0<x) (hxt:x≤t)
   (ha:(a:ℝ)≤A*t) (hV:0≤V):((2*a+b:ℕ):ℝ)*V≤t*xde b A x V:=by
 have h:=xbu hx hxt (c0 b)
 unfold xde
 push_cast
 nlinarith only [mg ha hV,mg h hV]
def xig (b:ℕ) (A x R V:ℝ):=xde b A x V+A*l0 3+b*l0 (1+2*R)/x
lemma xe6 {a b:ℕ} {A x t R V:ℝ} (hx:0<x) (hxt:x≤t)
   (ha:(a:ℝ)≤A*t) (hR:0≤R) (hV:0≤V) :
   (ep V)^(2*a+b)*3^a*(1+2*R)^b≤ep (t*xig b A x R V):=by
 have Rpos:0<1+2*R:=by linarith
 rw [← lA (by positivity),ll (by positivity) (by positivity),
   ll (by positivity) (by positivity),l2,l2,l2,l7]
 unfold xig
 have c:=xbu hx hxt (mo (c0 b) (l1 (by linarith :
     1≤1+2*R)))
 nlinarith only [c,xa2 (b:=b) hx hxt ha hV,
   mg ha (l1 (by norm_num:(1:ℝ)≤3))]
def xac (hex:Bo) (M b:ℕ) (A x V:ℝ) :=
 xde b A x V+A*l0 (xap hex) +
   (l0 (8/7)+l0 b+b*l0 (4*((M:ℝ)+4)))/x
lemma xam (hex:Bo) {M b a k:ℕ} {A x t V z:ℝ}
   (hx:0<x) (hxt:x≤t) (ha:(a:ℝ)≤A*t) (hV:0≤V) (hb:1≤b)
   (hk:(k:ℝ)≤t*z) :
   xmm hex a b M k (ep V)≤ep (t*(z*l0 64+xac hex M b A x V)):=by
 have B:1≤4*((M:ℝ)+4):=by linarith [c0 (α:=ℝ) M]
 have Bpos:=zl.trans_le B
 have bpos:0<(b:ℝ):=by exact_mod_cast hb
 have xf:=zl.trans_le (jk hex)
 change 8/7*64^k*ep V^(2*a+b)*(xap hex^a*(b:ℝ)*(4*((M:ℝ)+4))^b)≤_
 rw [← lA (by positivity)]
 repeat rw [ll (by positivity) (by positivity)]
 simp only [l2,l7]
 unfold xac
 have f:=xbu hx hxt (aC (aC
   (l1 (by norm_num:(1:ℝ)≤8/7)) (l1 (by exact_mod_cast hb:(1:ℝ)≤ b)))
   (mo (c0 b) (l1 B)))
 nlinarith only [f,xa2 (b:=b) hx hxt ha hV,
   mg ha (l1 (jk hex)),
   mg hk (l1 (by norm_num:(1:ℝ)≤64))]
end G0
end
section
open Real Polynomial
namespace G0
def wl:ℝ:=s0 (2*π)/Ga (1/4)
def xn3:ℝ:=s0 3*π/Ga (1/3)^2
lemma xic :
   wl^3*Ga (1/4)=π/CM.varpi ∧
   2*wl^4=π/CM.varpi^2:=by
 have hg:=(Gp (by norm_num:(0:ℝ)<1/4)).ne'
 have hs:=ss (by positivity:0≤2*π)
 unfold wl CM.varpi LSG.L0.varpi
 constructor <;> field_simp [hg,pG] <;> grind
end G0
end
section
namespace G0
open NumberField Polynomial Real
def vk {K:Type*} [Fe K] (square:Bo) (z v:K):Fi 2→K :=
 if square then ![z^3*v,2*z^4] else ![2*z^2*v/3,8*z^3/9]
def wi (D:ℕ) (square:Bo) (x y K:ℝ):Prop :=
 ∀ (F:It ℚ ℂ) [Nb F] (α:Fi 2→F) (d:ℕ) (H:ℝ),
   Mo ℚ F≤d→d≤D→1000000≤H→xm α≤H →
   ep (-(K*d*H))≤Ma ‖((α 0: F):ℂ) - vk square (x:ℂ) (y:ℂ) 0‖
     ‖((α 1:F):ℂ) - vk square (x:ℂ) (y:ℂ) 1‖
end G0
end
section
namespace G0
structure D0 where
 lowerDegree:ℕ
 upperDegree:ℕ
 rows:ℕ
 width:ℕ
 verticalDegree:ℕ
 rankTenths:ℕ
 outerTenths:ℕ
 jetScale:ℕ
 slope:ℕ
 nodes:ℕ
 sumEnergy:ℕ
 sumOrdinate:ℕ
def D0.degreeTriple (c:D0):ℕ × ℕ × ℕ :=
 (c.lowerDegree,c.upperDegree,c.slope)
def D0.valid (c:D0):Bo :=
 c.lowerDegree > 0 && c.lowerDegree≤c.upperDegree && c.rows % 2 == 1 &&
   c.width % 2 == 1 && 3≤c.rows && c.rows≤c.width && c.width≤200000000 &&
   c.rows≤c.verticalDegree && 10<c.rankTenths && 10<c.outerTenths &&
   0<c.jetScale && 0<c.slope && 1<c.nodes && 0<c.sumEnergy
def xjv (row:ℕ × ℕ × ℕ) (square:Bo) (x y:ℝ):Prop :=
 ∀ (F:It ℚ ℂ) [Nb F] (α:Fi 2→F) (H:ℝ),
   Mo ℚ F≤row.2.1→1000000≤H→xm α≤H →
   ep (-(row.2.2:ℝ)*H)≤Ma ‖((α 0:F):ℂ)-vk square (x:ℂ) (y:ℂ) 0‖
     ‖((α 1:F):ℂ)-vk square (x:ℂ) (y:ℂ) 1‖
end G0
end
section
namespace G0
open Real Finset NumberField LSG.W0
namespace D0
def I (c:D0) (hex:Bo):=xq hex c.rows c.width
def node (hex:Bo):=xr hex (x1 hex)
def radius (c:D0) (hex:Bo):=x1 hex*c.width/2
def inner (c:D0) (hex:Bo):=c.radius hex+x1 hex
def outer (c:D0) (hex:Bo):=c.inner hex*c.outerTenths/10
def rankRatio (c:D0):ℝ:=(c.rankTenths:ℝ)/10
def x (c:D0):ℝ:=c.jetScale*1000000
def A (c:D0):=c.rankRatio*c.rows/(c.verticalDegree+1)+1/c.x
def V (c:D0):=(4*c.A*c.verticalDegree+3*c.verticalDegree/c.x)/c.rows+1/c.x
def Q (c:D0):=1/(c.rankRatio-1)
def logPrefix (c:D0) (hex:Bo) :=
 let n:=(c.I hex).card-1
 (n:ℝ)*l0 (x1 hex)+xo .logarithm hex n
def gain (c:D0) (hex:Bo):=y1 (c.I hex) (node hex) (c.radius hex) (c.inner
   hex) (c.outer hex)
def dimRate (c:D0):=l0 ((c.A*c.x+1)*(c.verticalDegree+1))/c.x
def height (c:D0) (hex:Bo) (z:ℝ) :=
 xga hex c.rows c.verticalDegree c.jetScale c.A c.x z
def initial (c:D0) (hex:Bo):=xef hex c.rows c.verticalDegree c.A c.x
def cost (c:D0) (hex:Bo) :=
 c.upperDegree*(c.height hex c.V+c.Q*c.height hex 1)+c.Q*c.initial hex+
   (1+c.Q)*(c.upperDegree+1)*c.dimRate/2
def logSigma (hex:Bo) (R:ℝ):=l0 8+π*(R+1)^2/(2*xe hex*(x1 hex)^2)
def growth (c:D0) (hex:Bo) :=
 xig c.verticalDegree c.A c.x (c.outer hex) (logSigma hex (c.outer hex))
def common (c:D0) (hex:Bo) :=
 xac hex c.rows c.verticalDegree c.A c.x (logSigma hex (c.inner hex))
def hermite (c:D0) (hex:Bo) :=
 let I:=c.I hex
 let n:=I.card-1
 let X:=x7 I (node hex) (c.radius hex) (c.logPrefix hex)
 Ma (X (c.inner hex)) (X (c.outer hex)-c.gain hex) +
   xo .reciprocal hex n/2+xo .reciprocalSquare hex n/4 +
   l0 (2*(I.card:ℝ)*c.x^2)/c.x
structure Margins (c:D0) (hex:Bo):Prop where
 count:2≤(c.I hex).card
 smallDimension:1≤l0 ((c.A*c.x+1)*(c.verticalDegree+1))
 smallHermite:2≤l0 (2*((c.I hex).card:ℝ)*c.x^2)
 contraction:c.cost hex+c.growth hex+l0 3/c.x<c.gain hex
 separation:c.cost hex+(Ma (c.hermite hex+l0 64) (c.V*l0 64)+c.common hex)+l0 3/c.x <
   c.slope/(c.jetScale+1/1000000:ℝ)
lemma logSigma_nonneg (hex:Bo) (R:ℝ):0≤logSigma hex R:=by
 unfold logSigma
 have h:=yt hex
 positivity
lemma size_bounds_of_valid (c:D0) (valid:c.valid=Bt) :
   8<(c.A*c.x+1)*(c.verticalDegree+1)∧10<c.x:=by
 have hs:0<c.jetScale∧0<c.rankTenths∧0<c.rows∧3≤c.verticalDegree:=by
   simp [D0.valid] at valid
   omega
 obtain ⟨hs,hr,hm,hb⟩:=hs
 have scale:(1:ℝ)≤c.jetScale:=by exact_mod_cast hs
 have order:10<c.x:=by unfold x; linarith
 have hx:c.x≠0:=by linarith
 have hb':(3:ℝ)≤c.verticalDegree:=by exact_mod_cast hb
 have denom:(c.verticalDegree:ℝ)+1≠0:=by positivity
 have pos:0<c.rankRatio*c.rows*c.x:=by
   unfold rankRatio
   exact m4 (m4 (ds (c3.mpr hr) (by norm_num))
     (c3.mpr hm)) (by linarith)
 have identity:(c.A*c.x+1)*(c.verticalDegree+1) =
     c.rankRatio*c.rows*c.x+2*(c.verticalDegree+1):=by
   unfold A
   field_simp
   ring
 exact ⟨identity ▸ (by linarith),order⟩
end D0
lemma xcm [hc7:AD0] (c:D0) (hex sign:Bo) (hhex:hex=Bl) (ok:c.valid=Bt)
   (xb2:c.Margins hex) {K:Type*} [Fe K] [Nb K]
   (φ:K →+* ℂ) (params:Fi 2→K) (nonzero:params 0≠0) (H Δ:ℝ)
   (Hmin:1000000≤H) (height:xm params≤H)
   (degree:(Mo ℚ K:ℝ)≤c.upperDegree)
   (rs:∀ n:ℕ,l0 ((Ic 1 n).lcm id:ℕ)≤(3:ℝ)*n)
   (period:2≤x1 hex)
   (sgn:hex=Bt→ CM.x5.derivWeierstrassP CM.xoc =
     (if sign then (1:ℂ) else -1)*Complex.I)
   (near:∀ k,‖φ (params k)‖≤4) (beta:‖q0 hex‖≤4) (theta:‖zz hex‖≤2)
   (dx:‖q0 hex-φ (params 0)‖≤Δ) (dy:‖zz hex-φ (params 1)‖≤Δ)
   (sigmaBound:∀ (R:ℝ),0≤R→∀ z:ℂ,‖z‖≤R+1 →
     ‖x4 (ya hex) z‖≤ep (D0.logSigma hex R)) :
   ep (-(c.slope:ℝ)*H)<Δ:=by
 obtain ⟨loD,hiD,odd,oddW,size,width,widthMax,vb,rankScale,outerScale,tau,slope,nn,_⟩ :
   0<c.lowerDegree∧c.lowerDegree≤c.upperDegree∧c.rows%2=1∧c.width%2=1 ∧
   3≤c.rows∧c.rows≤c.width∧c.width≤200000000∧c.rows≤c.verticalDegree ∧
   10<c.rankTenths∧10<c.outerTenths∧0<c.jetScale∧0<c.slope∧1<c.nodes∧0<c.sumEnergy:=by
     simpa [D0.valid,and_assoc] using ok
 let M:=c.rows
 let b:=c.verticalDegree
 let t:=xjy c.jetScale H
 let a:=xbi c.rankRatio M b t
 let T:=xbx M a b
 have τpos:0<(c.jetScale:ℝ):=by exact_mod_cast tau
 have hrank:1<c.rankRatio:=by
   unfold D0.rankRatio
   exact (lq (by norm_num)).mpr (by exact_mod_cast rankScale)
 have mpos:0<M:=by dsimp [M]; omega
 have bpos:1≤b:=by dsimp [b]; omega
 have xp:0<c.x:=by unfold D0.x; positivity
 have aPos:0≤c.A:=by have:=hrank.le; unfold D0.A; positivity
 have vPos:0≤c.V:=by unfold D0.V; positivity
 have qPos:0≤c.Q:=by apply one_div_nonneg.mpr; linarith
 obtain ⟨low,tall,hA,hV,hQ⟩:=xnj H 1000000 c.jetScale c.rankRatio M b
   (by norm_num) Hmin τpos hrank mpos vb
 change c.x≤(t:ℝ) at low
 change (t:ℝ)≤_ at tall
 change (a:ℝ)≤c.A*t at hA
 change (T:ℝ)≤c.V*t at hV
 have tpos:0<t:=c3.mp (xp.trans_le low)
 obtain ⟨_,cap,orders⟩:=xjw c.rankRatio M b t hrank mpos vb tpos
 let _:NZ M:=⟨mpos.ne'⟩
 let _:NZ T:=⟨(tpos.trans orders).ne'⟩
 have rowRank:=xfq mpos a b
 have dpos:=(nm _).trans dx
 have hH:(c.jetScale:ℝ)*H≤t:=lL _
 have Rpos:0≤c.radius hex:=by dsimp [D0.radius]; positivity
 have innerpos:0<c.inner hex:=by unfold D0.inner; linarith
 have radii:c.inner hex<c.outer hex:=by
   apply (lq (by norm_num:(0:ℝ)<10)).mpr
   exact mJ (by exact_mod_cast outerScale) innerpos
 let e₀:=l0 64+c.common hex
 let e₁:=c.V*l0 64+c.common hex
 let G:=xa9 (c.I hex) (D0.node hex) (c.radius hex) (c.inner hex) (c.outer hex)
   (c.logPrefix hex) (xo .reciprocal hex ((c.I hex).card-1))
     (xo .reciprocalSquare hex ((c.I hex).card-1)) t
 have hheight (z:ℝ) (hz:0≤z):0≤c.height hex z:=by
   have lb:=l1 (by exact_mod_cast bpos:(1:ℝ)≤b)
   have lx:=l1 (jk hex)
   have l4:=l1 (by norm_num:(1:ℝ)≤4)
   have lc:=l1 (by linarith [c0 (α:=ℝ) M]:1≤3*((M:ℝ)+4))
   change 0≤z*(l0 4+3*(1+l0 b))+c.A*l0 (xap hex)+b/c.jetScale+b*l0
       (3*((M:ℝ)+4))/c.x
   positivity
 have hi:0≤c.initial hex:=by
   have lx:=l1 (jk hex)
   have lc:=l1 (by linarith [c0 (α:=ℝ) M]:1≤4*((M:ℝ)+4))
   change 0≤l0 4+c.A*l0 (xap hex)+b*l0 (4*((M:ℝ)+4))/c.x
   positivity
 have h₀:=hheight 1 zo
 have tnon:0≤(t:ℝ):=by positivity
 have det:=xfg φ hex sign hhex params nonzero odd size width vb rowRank cap
     orders.le
   H c.upperDegree (t*c.height hex 1) (t*c.height hex c.V) (t*c.initial hex)
   (c.inner hex) (c.outer hex) (ep (D0.logSigma hex (c.inner hex)))
   (ep (D0.logSigma hex (c.outer hex))) Δ (ep (t*e₀)) (ep (t*e₁)) (ep (t*c.growth hex))
   height degree (mo tnon h₀) (mo tnon hi) (eo _).le (eo _).le
       (eo _) rs period xb2.count
   (by unfold D0.inner D0.radius; linarith) radii sgn near beta theta dx dy
   (eo _).le (eo _).le
   (fun z hz => sigmaBound _ innerpos.le z (by linarith)) (sigmaBound _ (innerpos.trans radii).le)
   (fun k hk => j3 hex xp low τpos hH bpos (by simpa using
       (c6.mpr hk.le:(k:ℝ)≤t)) hA)
   (fun k hk => j3 hex xp low τpos hH bpos (by
     simpa [mc] using (c6.mpr hk.le).trans hV) hA)
   (fun k hk => xfu hex xp low (by exact_mod_cast hk.le) hA)
   (fun k hk => by
     split
     · rename_i h
       simpa only [e₀,D0.common,oe] using xam hex xp low hA
           (D0.logSigma_nonneg ..)
         bpos (z:=1) (by simpa using (c6.mpr h.le:(k:ℝ)≤t))
     · exact xam hex xp low hA (D0.logSigma_nonneg ..)
         bpos (by simpa [mc] using (c6.mpr hk.le).trans hV))
   (xe6 xp low hA (innerpos.trans radii).le (D0.logSigma_nonneg ..))
 let L:=(a+1)*(b+1)
 let q:=((M*t:ℕ):ℝ)/((L:ℝ)-(M*t:ℕ))
 have qnon:0≤q:=by apply dg (by positivity); exact sg.mpr (c6.mpr
     cap.le)
 have dim:l0 (L:ℝ)≤t*c.dimRate:=by
   have v:=xjb xp low aPos (c0 a) (by positivity:0<(b:ℝ)+1) hA
       xb2.smallDimension
   have up:=(df (xp.trans_le low)).mp v
   simpa [D0.dimRate,L,mc] using up
 have dp:0≤c.dimRate:=dg (by linarith [xb2.smallDimension]) xp.le
 have cost:=xgh tnon (c0 c.upperDegree) qnon hQ h₀ hi dp
   (le_refl (t*c.height hex c.V)) (le_refl (t*c.height hex 1)) (le_refl (t*c.initial hex)) dim
 have gn:=c5.mp (Nat.zero_lt_of_lt xb2.count)
 have g:=xlx (c.I hex) (D0.node hex) (c.radius hex) (c.inner hex) (c.outer hex)
   (c.logPrefix hex) (xo .reciprocal hex ((c.I hex).card-1))
   (xo .reciprocalSquare hex ((c.I hex).card-1)) c.x t gn xp low tpos
       xb2.smallHermite
 change l0 G≤t*c.hermite hex at g
 have GG:0<G:=by unfold G xa9; positivity
 have early:G*ep (t*e₀)≤ep (t*(c.hermite hex+e₀)):=by
   rw [← lA (by positivity),ll GG.ne' (eo _).ne',l7]; linarith
 apply xbq xp low (by positivity) tall (c0 c.slope) dpos det
   cost lr early lr xb2.contraction
 change c.cost hex+Ma (c.hermite hex+e₀) e₁+l0 3/c.x<_
 dsimp only [e₀,e₁]
 rw [← aP,max_add_add_right]
 exact xb2.separation
end G0
end
section
open Complex LSG.W0 Filter
open scoped Topology
namespace G0
def y0 (hex:Bo):ℝ :=
 p0/(2*xe hex*x1 hex^2)
lemma xad [hc7:AD0] (hex:Bo) (hhex:hex=Bl) (z:ℂ) :
   ‖x4 (ya hex) z‖≤x1 hex*ep (y0 hex*‖z‖^2):=by
 cases hex
 · exact (hc7.elliptic Bl rf CM.xg rf rf).2.2.2 z
 · cases hhex
end G0
namespace G0
lemma xhy [hc7:AD0] (hex:Bo) (hhex:hex=Bl) (R:ℝ) (_hR:0≤R) (z:ℂ) (hz:‖z‖≤R+1) :
   ‖x4 (ya hex) z‖≤ep (D0.logSigma hex R):=by
 have hw:=(yz hex).2
 rw [d0 ps] at hw
 have small:x1 hex≤8:=by linarith [pk]
 have pos:0≤y0 hex:=by
   unfold y0
   have:=yt hex
   positivity
 apply (xad hex hhex z).trans
 rw [D0.logSigma,ea,eg (by norm_num:0<(8:ℝ))]
 apply m0 small _ (eo _).le (by norm_num)
 apply el.mpr
 apply (me (po (nm _) hz 2) pos).trans_eq
 unfold y0
 ring
end G0
end
section
namespace G0
open Real Complex Filter NumberField LSG.W0
open scoped Topology
lemma xkp (hex:Bo) :
   ‖zz hex‖=p0/(xe hex*(x1 hex)^2):=by
 cases hex
 · simp [zz,xe,x1,np,na,
     n1,ao CM.varpi_pos,ao ps]
 · have h:=CM.xa1
   have h3:0<s0 3:=by positivity
   simp [zz,CM.xml,CM.r3,x1,xe,
     na,n1,ao h,ao h3,ao ps]
   ring
lemma xcs (hex:Bo) :
   ‖zz hex‖≤2:=by
 have hp:=(yz hex).1
 rw [xkp,df (m4 (yt hex) (sj (by linarith)))]
 have h:=m0 (xcx hex).1
   (po (by norm_num:(0:ℝ)≤2) hp 2) (by norm_num) (yt hex).le
 nlinarith [pk]
lemma xhj (hex:Bo) (hhex:hex=Bl) :
   let square:=!hex
   let x:=if hex then xn3 else wl
   let y:=if hex then Ga (1/3) else Ga (1/4)
   vk square (x:ℂ) (y:ℂ)=![q0 hex,zz hex]:=by
 cases hex
 · have eq₁:=cA o4 xic.1
   have eq₂:=cA o4 xic.2
   funext j; fin_cases j
   · simpa [vk,q0,x1] using eq₁
   · simpa [vk,zz] using eq₂
 · cases hhex
lemma j1 [hc7:AD0] (hex:Bo) (hhex:hex=Bl) (c:D0) (ok:c.valid=Bt)
   (xb2:c.Margins hex)
   (rs:∀ n:ℕ,l0 ((Ic 1 n).lcm id:ℕ)≤(3:ℝ)*n) :
   xjv c.degreeTriple (!hex)
     (if hex then xn3 else wl) (if hex then Ga (1/3) else Ga (1/4))
         := by
 intro F nf p H degree Hmin height
 rw [xhj hex hhex]
 let φ:F →+* ℂ:=F.subtype
 let Δ:=Ma ‖q0 hex-φ (p 0)‖ ‖zz hex-φ (p 1)‖
 change ep (-(c.slope:ℝ)*H)≤Ma ‖φ (p 0)-q0 hex‖ ‖φ (p 1)-zz hex‖
 rw [nv (φ (p 0)),nv (φ (p 1))]
 change _≤Δ
 have hpos:0<x1 hex:=by linarith [(yz hex).1]
 have βnorm:‖q0 hex‖=p0/x1 hex:=by
   simp [q0,na,n1,ao ps,ao hpos]
 have half:1/2≤‖q0 hex‖:=by
   rw [βnorm,ld hpos]
   have h:=(d0 ps).mp (yz hex).2
   linarith
 have beta:‖q0 hex‖≤3:=by
   rw [βnorm,df hpos]; linarith [pk,(yz hex).1]
 by_cases close:Δ<1/2
 · have dx:‖q0 hex-φ (p 0)‖≤Δ:=la ..
   have dy:‖zz hex-φ (p 1)‖≤Δ:=lh ..
   have nz:p 0≠0:=by
     intro e
     rw [e,m8,s4] at dx
     linarith
   have triangle (v u:ℂ):‖v‖≤‖u‖+‖u-v‖:=by
     simpa only [sub_sub_cancel] using n4 u (u-v)
   have near:∀ j,‖φ (p j)‖≤4:=by
     intro j; fin_cases j
     · change ‖φ (p 0)‖≤4
       exact (triangle (φ (p 0)) (q0 hex)).trans (by linarith [dx])
     · change ‖φ (p 1)‖≤4
       exact (triangle (φ (p 1)) (zz hex)).trans
         (by linarith [dy,xcs hex])
   apply (xcm c hex Bt hhex ok xb2 φ p nz H Δ Hmin height
     (by exact_mod_cast degree) rs (yz hex).1 (fun hh => a3 hh (by simp [hhex])) near
     (by linarith) (xcs hex) dx dy
     (xhy hex hhex)).le
 · have cs:0<c.slope:=by
     simp [D0.valid] at ok
     grind
   have scale:1≤(c.slope:ℝ)*H:=om
     (by exact_mod_cast cs) (by linarith)
   have up:=aZ ((c.slope:ℝ)*H)
   rw [n5,eb,inv_eq_one_div]
   apply l8 _ (le_of_not_gt close)
   exact (df (eo _)).mpr (by linarith)
abbrev xi1:=∀ n:ℕ,l0 ((Ic 1 n).lcm id:ℕ)≤(3:ℝ)*n
end G0
end
section
open Real Finset
namespace G0.U0
def scale (d:ℕ):ℕ:=Ma 48 ((d - 1).sqrt+1)
def qz (hex:Bo):ℕ:=if hex then 1000000000000 else 1000000000000
def vc (hex:Bo):ℕ:=if hex then 65000 else 65000
lemma jt (d D:ℕ) (h:1≤d) (cap:d≤D) :
   48≤ scale d∧scale d≤ scale D∧d≤(scale d)^2 ∧
     (scale d)^3≤Ma (48^3) (scale D+7)*d:=by
 let m:=(d - 1).sqrt
 have lo:m^2<d:=by
   have bound:m^2≤d - 1:=Nat.sqrt_le' _
   omega
 have hi:d≤(m+1)^2:=by
   have bound:d - 1<(m+1)^2:=Nat.lt_succ_sqrt' _
   omega
 have mono:scale d≤ scale D :=
   max_le_max_left _ (Nat.add_le_add_right (Nat.sqrt_le_sqrt (by omega)) 1)
 have small:=la 48 (m+1)
 have large:=lh 48 (m+1)
 refine ⟨small,mono,hi.trans (Nat.pow_le_pow_left large _),?_⟩
 by_cases hm:m+1≤48
 · rw [show scale d=48 from mW hm]
   exact (Nat.le_mul_of_pos_right _ h).trans
     (aN d (la _ _))
 · have eqn:scale d=m+1:=mH (by omega)
   have md:m≤d:=by nlinarith only [lo,lW m]
   have hmD:m≤ scale D:=by omega
   have cube:(m+1)^3≤(m+7)*d:=by
     nlinarith only [lo,md,h,mD m lo.le]
   rw [eqn]
   have bound:m+7≤Ma (48^3) (scale D+7) :=
     (by omega:m+7≤ scale D+7).trans (lh _ _)
   exact cube.trans (aN d bound)
def cell (hex:Bo) (d:ℕ):D0 :=
 let t:=scale d
 let M:=36*t+1
 let W:=40*t+1
 let I:=xq hex M W
 ⟨d,d,M,W,64*M,18,40,24*t,vc hex*t^3,I.card,
   (∑ i∈I,zt hex i.1 i.2).toNat,(∑ i∈I,yp hex i.2).natAbs⟩
private lemma xor (hex:Bo) (t:ℕ) (ht:48≤t) :
   2≤(xq hex (36*t+1) (40*t+1)).card:=by
 have fits:(2*(8*t)+1)^2+(2*(18*t)+1)^2≤(40*t+1)^2:=by
   nlinarith [lW t]
 have inc:=xew hex (18*t) (8*t) (40*t+1) fits
 simp only [← aL] at inc
 norm_num at inc
 nlinarith [inc]
private lemma xo5 (hex:Bo) (t:ℕ) (ht:48≤t) :
   0<∑ i∈xq hex (36*t+1) (40*t+1),zt hex i.1 i.2:=by
 let I:=xq hex (36*t+1) (40*t+1)
 have w:(3:ℤ)≤((40*t+1:ℕ):ℤ):=by omega
 have mem:((1,0):ℤ × ℤ)∈I:=by
   simp only [I,xq,mi,m9,mI]
   refine ⟨⟨⟨by omega,by omega⟩,⟨by simp; omega,by simp; omega⟩⟩,?_,?_⟩
   · cases hex <;> decide
   · have w2:(3:ℤ)^2≤((40*t+1:ℕ):ℤ)^2:=by nlinarith
     have low:zt hex 1 0≤12:=by cases hex <;> decide
     exact low.trans (by nlinarith)
 have nonneg (i:ℤ × ℤ):0≤zt hex i.1 i.2:=by
   unfold zt
   cases hex <;> positivity
 have le:=bR (f:=fun i:ℤ × ℤ => zt hex i.1 i.2)
   (fun i _ => nonneg i) mem
 exact l6 (by cases hex <;> decide:0<zt hex 1 0) le
lemma valid (hex:Bo) (d:ℕ) (hd:1≤d) (cap:d≤qz hex) :
   (cell hex d).valid=Bt:=by
 obtain ⟨ht,bound,_,_⟩:=jt d (qz hex) hd cap
 have top:scale (qz hex)≤1000000:=by
   cases hex <;> simp only [qz,Bf,↓rd,scale,bx]
   all_goals
     constructor
     · norm_num
     · apply bF
       rw [Nat.sqrt_lt']
       decide
 have hc:=xor hex (scale d) ht
 have he:=xo5 hex (scale d) ht
 have hs:0<vc hex*(scale d)^3:=by
   have:0<vc hex:=by cases hex <;> decide
   positivity
 simp only [D0.valid,cell,Bool.and_eq_true,beq_iff_eq]
 repeat' apply Ai
 all_goals try apply decide_eq_true
 all_goals first | exact hs | omega
structure Budgets (hex:Bo):Prop where
 contraction:∀ d,1≤d→d≤qz hex →
   let c:=cell hex d
   c.cost hex+c.growth hex+l0 3/c.x<c.gain hex
 separation:∀ d,1≤d→d≤qz hex →
   let c:=cell hex d
   c.cost hex+(Ma (c.hermite hex+l0 64) (c.V*l0 64)+c.common hex) +
     l0 3/c.x<c.slope/(c.jetScale+1/1000000:ℝ)
lemma xb2 {hex:Bo} (bud:Budgets hex) {d:ℕ} (lo:1≤d)
   (hi:d≤qz hex):(cell hex d).Margins hex:=by
 let c:=cell hex d
 have ok:=valid hex d lo hi
 have ⟨dim,ord⟩:=D0.size_bounds_of_valid c ok
 have nc:2≤(c.I hex).card:=xor hex _ (la ..)
 refine ⟨nc,?_,?_,bud.contraction d lo hi,bud.separation d lo hi⟩
 · exact (lZ (by linarith)).2 (by linarith [eB])
 · have n:(2:ℝ)≤(c.I hex).card:=by exact_mod_cast nc
   rw [lZ (by positivity),show (2:ℝ)=1+1 by norm_num,ea]
   have bound:ep 1*ep 1≤9:=by
     nlinarith [mul_self_le_mul_self (eo 1).le eB.le]
   nlinarith [se (c.x-10),mg n (se c.x)]
def xf8 (hex:Bo):ℕ:=vc hex*Ma (48^3) (scale (qz hex)+7)
lemma pair [hc7:AD0] {hex:Bo} (hhex:hex=Bl) (primes:xi1)
   (bud:Budgets hex):wi (qz hex) (!hex)
     (if hex then xn3 else wl) (if hex then Ga (1/3) else Ga (1/4))
     (xf8 hex):=by
 intro F nf α d H dim cap high height
 have lo:=Mf.trans_le dim
 have sep:=j1 hex hhex (cell hex d) (valid hex d lo cap)
   (xb2 bud lo cap) primes F α H dim high height
 apply l8 _ sep
 apply el.mpr
 have rate:vc hex*(scale d)^3≤xf8 hex*d:=by
   rw [xf8,aL]
   exact mD _ (jt d _ lo cap).2.2.2
 have rate':((cell hex d).slope:ℝ)≤(xf8 hex:ℝ)*d:=by exact_mod_cast rate
 change -((xf8 hex:ℝ)*d*H)≤-((cell hex d).slope:ℝ)*H
 nlinarith [mg rate' (by linarith:0≤H)]
end G0.U0
end
section
namespace G0.U0
open Real Finset Scalar
def xdi (v:ℝ) (l u:ℚ):Value :=
 ⟨Ma l (Mi u v),l,u,Dc (l≤u),by
   intro h
   exact ⟨la ..,mL (by exact_mod_cast od h) (mF ..)⟩⟩
lemma w9 {v:ℝ} {l u:ℚ} (h:(l:ℝ)≤v∧v≤u) :
   (xdi v l u).val=v:=by
 change Ma _ (Mi _ _)=_
 rw [min_eq_right h.2,mH h.1]
structure N0 where
 scale:ℝ
 dimension:ℝ
 count:ℝ
 centroid:ℝ
 moment:ℝ
 period:ℝ
 deriving Inhabited
def xeo (hex:Bo):ℚ:=if hex then 1276.40 else 1209.26
def xls (hex:Bo):ℚ:=if hex then 1279.58 else 1212.30
def xpb (hex:Bo):ℚ:=if hex then 13.505 else 13.941
def xd1 (hex:Bo):ℚ:=if hex then 0.01203 else 0
def xij (hex:Bo):ℚ:=if hex then 1000000 else 1000000
structure N0.Valid (hex:Bo) (i:N0):Prop where
 t:48≤ i.scale∧i.scale≤xij hex
 d:0≤ i.dimension∧i.dimension≤1
 n:(xeo hex:ℝ)≤ i.count∧i.count≤xls hex
 m₁:0≤ i.centroid∧i.centroid≤xd1 hex
 m₂:0≤ i.moment∧i.moment≤((xpb hex)^2:ℚ)
 ω:2≤ i.period∧i.period≤6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma xlj (hex:Bo) :
   (xeo hex:ℝ)≤(v5 hex).1.val ∧
   (v5 hex).2.1.val≤xls hex∧(v5 hex).2.2.val≤xpb hex:=by
 have check:(v5 hex).1.ok && (v5 hex).2.1.ok && (v5 hex).2.2.ok &&
     Dc (xeo hex≤(v5 hex).1.lo∧(v5 hex).2.1.hi≤xls hex ∧
       (v5 hex).2.2.hi≤xpb hex):=by
   cases hex <;> decide +kernel
 simp only [Ba,d6] at check
 obtain ⟨⟨⟨v,w⟩,z⟩,lo,hi,rms⟩:=check
 exact ⟨(by exact_mod_cast lo:(xeo hex:ℝ)≤(v5 hex).1.lo).trans
     (((v5 hex).1.sound v).1),
   (((v5 hex).2.1.sound w).2).trans (by exact_mod_cast hi),
   (((v5 hex).2.2.sound z).2).trans (by exact_mod_cast rms)⟩
def kz (hex:Bo) (d:ℕ):N0 :=
 let t:ℝ:=scale d
 let I:=(cell hex d).I hex
 let ω:=x1 hex
 ⟨t,d/t^2,I.card/t^2,wt I (D0.node hex)/(ω*t),
   we I (D0.node hex)/(ω*t)^2,ω⟩
lemma xgz {hex:Bo} {d:ℕ} (hd:1≤d) (cap:d≤qz hex) :
   (kz hex d).Valid hex:=by
 let t:=scale d
 let I:=(cell hex d).I hex
 let ω:=x1 hex
 obtain ⟨floor,upper,dim,_⟩:=jt d (qz hex) hd cap
 have floor':(48:ℝ)≤t:=by exact_mod_cast floor
 have tp:0<(t:ℝ):=by linarith
 have tp2:=sj tp
 have tmax:(scale (qz hex):ℝ)≤xij hex:=by
   have hs:scale (qz hex)≤(if hex then 1000000 else 1000000):=by
     cases hex <;> decide +kernel
   cases hex <;> norm_num [xij] at hs ⊢ <;> exact_mod_cast hs
 have vp:=yt hex
 have ⟨op,ou⟩:=yz hex
 have op':0<ω:=by dsimp [ω]; linarith
 have top:ω≤6:=by
   have:=(d0 ps).mp ou
   dsimp [ω]
   linarith [pk]
 have ⟨nl,nu,_⟩:=xfp hex t floor
 have ⟨ml,mu⟩:=xj9 hex t floor op'.le
 have ⟨gl,gu,gr⟩:=xlj hex
 obtain ⟨cl,cu,cr⟩:=xm3 hex
 rw [cl] at gl
 rw [cu] at gu
 rw [cr] at gr
 have countL:=(ld vp).mp gl
 have countU:=(df vp).mp gu
 have lb:=me countL tp2.le
 have ub:=me countU tp2.le
 change (t:ℝ)^2*_≤(I.card:ℝ)*_ at nl
 change (I.card:ℝ)*_≤(t:ℝ)^2*_ at nu
 have den:=m4 op' tp
 have rmsB:=(sI).mp gr
 constructor
 · exact ⟨floor',(by exact_mod_cast upper:(t:ℝ)≤ scale (qz hex)).trans tmax⟩
 · exact ⟨dg (c0 _) tp2.le,(d1 tp2).mpr (by exact_mod_cast dim)⟩
 · change (xeo hex:ℝ)≤(I.card:ℝ)/(t:ℝ)^2∧(I.card:ℝ)/(t:ℝ)^2≤(xls hex:ℝ)
   rw [ld tp2,df tp2]
   constructor
   · apply lP (a:=xe hex) _ vp
     nlinarith only [lb,nl]
   · apply lP (a:=xe hex) _ vp
     nlinarith only [ub,nu]
 · change 0≤wt I _/_∧_≤_
   constructor
   · exact dg (dg (nm _) (c0 _)) den.le
   · apply (df den).mpr
     apply ml.trans
     cases hex
     · norm_num [xd1]
     · have sq:=ss (by positivity:0≤(3:ℝ))
       have lim:s0 3≤1.7321:=by nlinarith [s6 3]
       norm_num [xd1]
       nlinarith only [op',me lim op'.le,
         me floor' op'.le]
 · constructor
   · exact dg (dg (sv (fun _ _ => se _)) (c0 _))
       (se _)
   · change we I _/(ω*(t:ℝ))^2≤_
     push_cast
     change we I (D0.node hex)≤(ω*(t:ℝ))^2*_ at mu
     rw [mc ((ω*(t:ℝ))^2)] at mu
     exact ((df (sj den)).mpr mu).trans rmsB.2
 · exact ⟨op,top⟩
def xeu (a b:Value):Prop:=a.lo=b.lo∧a.hi=b.hi∧a.ok=b.ok
structure B0 where
 atInput:N0→Value
 independent:∀ i j,xeu (atInput i) (atInput j)
namespace B0
def constant (v:Value):B0:=⟨fun _ => v,fun _ _ => ⟨rf,rf,rf⟩⟩
def coord (f:N0→ℝ) (l u:ℚ):B0 :=
 ⟨fun i => xdi (f i) l u,fun _ _ => ⟨rf,rf,rf⟩⟩
def xp7 (f:Value→Value)
   (hf:∀ a b,xeu a b→xeu (f a) (f b)) (a:B0):B0 :=
 ⟨fun i => f (a.atInput i),fun i j => hf _ _ (a.independent i j)⟩
def xn1 (f:Value→Value→Value)
   (hf:∀ a b c d,xeu a c→xeu b d→xeu (f a b) (f c d))
   (a b:B0):B0 :=
 ⟨fun i => f (a.atInput i) (b.atInput i),
   fun i j => hf _ _ _ _ (a.independent i j) (b.independent i j)⟩
def add:=xn1 plus (by
 rintro ⟨av,al,au,ak,sa⟩ ⟨bv,bl,bu,bk,sb⟩ ⟨cv,cl,cu,ck,sc⟩ ⟨dv,dl,du,dk,sd⟩ ha hb
 change al=cl∧au=cu∧ak=ck at ha
 change bl=dl∧bu=du∧bk=dk at hb
 obtain ⟨rfl,rfl,rfl⟩:=ha
 obtain ⟨rfl,rfl,rfl⟩:=hb
 exact ⟨rf,rf,rf⟩)
def sub:=xn1 xqg (by
 rintro ⟨av,al,au,ak,sa⟩ ⟨bv,bl,bu,bk,sb⟩ ⟨cv,cl,cu,ck,sc⟩ ⟨dv,dl,du,dk,sd⟩ ha hb
 change al=cl∧au=cu∧ak=ck at ha
 change bl=dl∧bu=du∧bk=dk at hb
 obtain ⟨rfl,rfl,rfl⟩:=ha
 obtain ⟨rfl,rfl,rfl⟩:=hb
 exact ⟨rf,rf,rf⟩)
def mul:=xn1 xou (by
 rintro ⟨av,al,au,ak,sa⟩ ⟨bv,bl,bu,bk,sb⟩ ⟨cv,cl,cu,ck,sc⟩ ⟨dv,dl,du,dk,sd⟩ ha hb
 change al=cl∧au=cu∧ak=ck at ha
 change bl=dl∧bu=du∧bk=dk at hb
 obtain ⟨rfl,rfl,rfl⟩:=ha
 obtain ⟨rfl,rfl,rfl⟩:=hb
 exact ⟨rf,rf,rf⟩)
def div:=xn1 xp5 (by
 rintro ⟨av,al,au,ak,sa⟩ ⟨bv,bl,bu,bk,sb⟩ ⟨cv,cl,cu,ck,sc⟩ ⟨dv,dl,du,dk,sd⟩ ha hb
 change al=cl∧au=cu∧ak=ck at ha
 change bl=dl∧bu=du∧bk=dk at hb
 obtain ⟨rfl,rfl,rfl⟩:=ha
 obtain ⟨rfl,rfl,rfl⟩:=hb
 exact ⟨rf,rf,rf⟩)
def max:=xn1 xn8 (by
 rintro ⟨av,al,au,ak,sa⟩ ⟨bv,bl,bu,bk,sb⟩ ⟨cv,cl,cu,ck,sc⟩ ⟨dv,dl,du,dk,sd⟩ ha hb
 change al=cl∧au=cu∧ak=ck at ha
 change bl=dl∧bu=du∧bk=dk at hb
 obtain ⟨rfl,rfl,rfl⟩:=ha
 obtain ⟨rfl,rfl,rfl⟩:=hb
 exact ⟨rf,rf,rf⟩)
def sqrt:=xp7 root (by
 rintro ⟨av,al,au,ak,sa⟩ ⟨bv,bl,bu,bk,sb⟩ ha
 change al=bl∧au=bu∧ak=bk at ha
 obtain ⟨rfl,rfl,rfl⟩:=ha
 exact ⟨rf,rf,rf⟩)
def log:=xp7 logarithm (by
 rintro ⟨av,al,au,ak,sa⟩ ⟨bv,bl,bu,bk,sb⟩ ha
 change al=bl∧au=bu∧ak=bk at ha
 obtain ⟨rfl,rfl,rfl⟩:=ha
 exact ⟨rf,rf,rf⟩)
instance:Add B0:=⟨add⟩
instance:Sub B0:=⟨sub⟩
instance:Mul B0:=⟨mul⟩
instance:Div B0:=⟨div⟩
instance (n:ℕ):OfNat B0 n:=⟨constant (rat n)⟩
def pow (a:B0) (n:ℕ):B0:=xp7 (fun v => v^n) (by
 intro u v h
 induction n with
 | zero => exact ⟨rf,rf,rf⟩
 | succ n ih =>
   have f:∀ a b c d,xeu a c→xeu b d→xeu (xou a b) (xou c d):=by
     rintro ⟨av,al,au,ak,sa⟩ ⟨bv,bl,bu,bk,sb⟩ ⟨cv,cl,cu,ck,sc⟩ ⟨dv,dl,du,dk,sd⟩ ha hb
     change al=cl∧au=cu∧ak=ck at ha
     change bl=dl∧bu=du∧bk=dk at hb
     obtain ⟨rfl,rfl,rfl⟩:=ha
     obtain ⟨rfl,rfl,rfl⟩:=hb
     exact ⟨rf,rf,rf⟩
   exact f _ _ _ _ ih h) a
instance:HPow B0 ℕ B0:=⟨pow⟩
@[simp] theorem at_plus (a b:B0) (i):(a+b).atInput i=a.atInput i+b.atInput i:=rf
@[simp] theorem at_minus (a b:B0) (i):(a-b).atInput i=a.atInput i - b.atInput i:=rf
@[simp] theorem at_times (a b:B0) (i):(a*b).atInput i=a.atInput i*b.atInput i:=rf
@[simp] theorem at_divide (a b:B0) (i):(a/b).atInput i=a.atInput i/b.atInput i:=rf
@[simp] theorem at_num (n:ℕ) (i):(ofNat(n):B0).atInput i = ofNat(n):=rf
@[simp] theorem at_pow (a:B0) (n:ℕ) (i) :
   (a^n).atInput i=(a.atInput i)^n:=rf
@[simp] theorem at_sqrt (a:B0) (i):a.sqrt.atInput i=root (a.atInput i):=rf
@[simp] theorem at_log (a:B0) (i):a.log.atInput i=logarithm (a.atInput i):=rf
@[simp] theorem at_max (a b:B0) (i) :
   (max a b).atInput i=xn8 (a.atInput i) (b.atInput i):=rf
@[simp] theorem at_constant (a:Value) (i):(constant a).atInput i=a:=rf
@[simp] theorem at_coord (f:N0→ℝ) (l u:ℚ) (i) :
   (coord f l u).atInput i=xdi (f i) l u:=rf
end B0
def q5 (hex:Bo):B0 × B0 :=
 let t:=B0.coord N0.scale 48 (xij hex)
 let d:=B0.coord N0.dimension 0 1
 let N:=B0.coord N0.count (xeo hex) (xls hex)
 let m₁:=B0.coord N0.centroid 0 (xd1 hex)
 let m₂:=B0.coord N0.moment 0 ((xpb hex)^2)
 let ω:=B0.coord N0.period 2 6
 let e:=1/t
 let e2:=e^(2:ℕ)
 let x:=24000000*t
 let bs:=64*(36+e)
 let b:=bs*t
 let K:=(36+e)*t+4
 let A:=(9/5)/(64+1/((36+e)*t))+1/x
 let Z:=4*A*64+3*64/x+1/x
 let lx:=if hex then 0 else B0.log (5/4)
 let ρ:=B0.log 4+A*lx+bs*B0.log (4*K)/24000000
 let col:=A*lx+bs/24+bs*B0.log (3*K)/24000000
 let ell:=B0.log 4+B0.constant (rat (3))*(1+B0.log b)
 let q:B0:=5/4
 let cost:=d*((1+q)*col+(Z+q)*ell)+q*ρ*e2+
   (1+q)*(d+e2)*B0.log ((A*x+1)*(b+1))/(2*x)+B0.log 3*e2/x
 let rad:=20+e/2
 let r:=20+3*e/2
 let out:=4*r
 let v:=B0.constant (xmp hex)
 let σ (w:B0):=B0.log 8*e2+(B0.constant xqa)*(w+e/ω)^(2:ℕ)/(2*v)
 let cf:=2*A+bs/24000000
 let growth:=cf*σ out+A*B0.log 3*e2+bs/24000000*B0.log (1+2*ω*t*out)*e2
 let common:=cf*σ r+A*lx*e2+(B0.log (8/7)+B0.log b)*e2/x+
   bs*B0.log (4*K)/24000000*e2
 let V (w:B0):=w^(2:ℕ)+m₂+2*w*m₁
 let vs:=1/(16*r)
 let gain:=N*(B0.log (out/B0.sqrt (V r))-vs*m₁-vs^(2:ℕ)*m₂/(2*(1-vs*rad)))
 let n:=N-e2
 let c:=(B0.constant xqa)/v
 let X (w:B0):=n*(B0.log ((1+e2/n)*c*V w/n)/2+1/2-B0.log (9/10))+
   e2*(900+B0.log (ω*(w+rad)*t))
 let hermite:=B0.max (X r) (X out-gain)+(n/8+400*e2)/2+(n/64+400*e2)/4+
   B0.log (2*N*t^(2:ℕ)*x*x)*e2/x
 let err:=B0.max (hermite+B0.log 64*e2) (Z*B0.log 64*e2)+common
 (gain-cost-growth,(if hex then 65000 else 65000)-(24+e/1000000)*(cost+err))
def xau (hex:Bo) (i:N0):Value × Value :=
 ((q5 hex).1.atInput i,(q5 hex).2.atInput i)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
lemma xhm (hex:Bo) (i:N0) :
   0<(xau hex i).1.val∧0<(xau hex i).2.val:=by
 have lower (a:B0) (h:(a.atInput default).ok && Dc (0<(a.atInput default).lo)) :
     0<(a.atInput i).val:=by
   apply lE (by norm_num:(0:ℝ)≤((0:ℚ):ℝ))
   apply xl0
   obtain ⟨l,_,k⟩:=a.independent i default
   rwa [l,k]
 have check (h:Bo):0<((q5 h).1.atInput i).val ∧
     0<((q5 h).2.atInput i).val:=by
   cases h
   · exact ⟨lower (q5 Bl).1 (by decide +kernel),
       lower (q5 Bl).2 (by decide +kernel)⟩
   · exact ⟨lower (q5 Bt).1 (by decide +kernel),
       lower (q5 Bt).2 (by decide +kernel)⟩
 exact check hex
end G0.U0
end
section
namespace G0.U0
open Real Finset
lemma xmc {n t ω V R c L:ℝ} (hn:0<n) (ht:0<t) (ho:0<ω)
   (hv:0<V) (hc:0<c)
   (low:n/2*l0 (n/c)+n*(l0 (9/10) - 1/2) - 900≤L) :
   n/2*l0 ((n+1)*(ω*t)^2*V/n)+l0 (ω*t*R)-(n*l0 ω+L) ≤
     t^2*((n/t^2)*(l0 ((1+(1/t)^2/(n/t^2))*c*V/(n/t^2))/2+
       1/2-l0 (9/10))+(1/t)^2*(900+l0 (ω*R*t))):=by
 have h1:1+(1/t)^2/(n/t^2)=(n+1)/n:=by field_simp
 have h2:(n+1)*(ω*t)^2*V/n=ω^2*((n+1)/n*c*V/(n/t^2))*(n/c):=by
   field_simp
 have pos:0<(n+1)/n*c*V/(n/t^2):=by positivity
 rw [h1,h2,ll (by positivity) (by positivity),ll (by positivity) pos.ne',
   l2,show ω*t*R=ω*R*t by ring]
 have ident (a b:ℝ):t^2*(n/t^2*a+(1/t)^2*b)=n*a+b:=by field_simp
 rw [ident]
 linarith
namespace N0
def e (i:N0):=1/i.scale
def x (i:N0):=24000000*i.scale
def bs (i:N0):=64*(36+i.e)
def b (i:N0):=i.bs*i.scale
def K (i:N0):=(36+i.e)*i.scale+4
def A (i:N0):=(9/5)/(64+1/((36+i.e)*i.scale))+1/i.x
def Z (i:N0):=4*i.A*64+3*64/i.x+1/i.x
def lx (hex:Bo):ℝ:=if hex then 0 else l0 (5/4)
def ρ (i:N0) (hex:Bo) :=
 l0 4+i.A*lx hex+i.bs*l0 (4*i.K)/24000000
def col (i:N0) (hex:Bo) :=
 i.A*lx hex+i.bs/24+i.bs*l0 (3*i.K)/24000000
def ell (i:N0):=l0 4+(3)*(1+l0 i.b)
def cost (i:N0) (hex:Bo) :=
 let q:ℝ:=5/4
 i.dimension*((1+q)*i.col hex+(i.Z+q)*i.ell)+q*i.ρ hex*i.e^2+
   (1+q)*(i.dimension+i.e^2)*l0 ((i.A*i.x+1)*(i.b+1))/(2*i.x)+l0 3*i.e^2/i.x
def rad (i:N0):=20+i.e/2
def r (i:N0):=20+3*i.e/2
def σ (i:N0) (hex:Bo) (w:ℝ) :=
 l0 8*i.e^2+π*(w+i.e/i.period)^2/(2*xe hex)
def cf (i:N0):=2*i.A+i.bs/24000000
def growth (i:N0) (hex:Bo) :=
 let w:=4*i.r
 i.cf*i.σ hex w+i.A*l0 3*i.e^2+i.bs/24000000*l0 (1+2*i.period*i.scale*w)*i.e^2
def common (i:N0) (hex:Bo) :=
 i.cf*i.σ hex i.r+i.A*lx hex*i.e^2+(l0 (8/7)+l0 i.b)*i.e^2/i.x+
   i.bs*l0 (4*i.K)/24000000*i.e^2
def V (i:N0) (w:ℝ):=w^2+i.moment+2*w*i.centroid
def vs (i:N0):=1/(16*i.r)
def gain (i:N0) :=
 i.count*(l0 (4*i.r/s0 (i.V i.r))-i.vs*i.centroid-i.vs^2*i.moment/(2*(1-i.vs*i.rad)))
def n (i:N0):=i.count-i.e^2
def X (i:N0) (hex:Bo) (w:ℝ) :=
 let c:=π/xe hex
 i.n*(l0 ((1+i.e^2/i.n)*c*i.V w/i.n)/2+1/2-l0 (9/10))+
   i.e^2*(900+l0 (i.period*(w+i.rad)*i.scale))
def hermite (i:N0) (hex:Bo) :=
 Ma (i.X hex i.r) (i.X hex (4*i.r)-i.gain)+(i.n/8+400*i.e^2)/2+
   (i.n/64+400*i.e^2)/4+l0 (2*i.count*i.scale^2*i.x*i.x)*i.e^2/i.x
def error (i:N0) (hex:Bo) :=
 Ma (i.hermite hex+l0 64*i.e^2) (i.Z*l0 64*i.e^2)+i.common hex
end N0
open Scalar
lemma xje {hex:Bo} {i:N0} (v:i.Valid hex) :
   0< i.gain-i.cost hex-i.growth hex ∧
   0<(vc hex:ℝ)-(24+i.e/1000000)*(i.cost hex+i.error hex):=by
 have h:=xhm hex i
 have rt (x:Value):(root x).val=s0 x.val:=rf
 have lg (x:Value):(logarithm x).val=l0 x.val:=rf
 have mx (x y:Value):(xn8 x y).val=Ma x.val y.val:=rf
 have u:(xdi i.scale 48 (xij hex)).val=i.scale :=
   w9 (by simpa using v.t)
 have d:(xdi i.dimension 0 1).val=i.dimension :=
   w9 (by simpa using v.d)
 have m₁:=w9 (v:=i.centroid) (l:=0) (u:=xd1 hex) (by simpa using v.m₁)
 have m₂:=w9 (v:=i.moment) (l:=0) (u:=(xpb hex)^2) (by simpa using v.m₂)
 have ω:=w9 (v:=i.period) (l:=2) (u:=6) (by simpa using v.ω)
 have cnt:=w9 v.n
 cases hex <;>
   simpa only [xau,q5,B0.at_plus,B0.at_minus,
     B0.at_times,B0.at_divide,B0.at_sqrt,B0.at_pow,
     B0.at_log,B0.at_max,B0.at_coord,B0.at_num,
     B0.at_constant,vc,N0.e,N0.x,
     N0.bs,N0.b,N0.K,N0.A,
     N0.Z,N0.lx,N0.ρ,N0.col,
     N0.ell,N0.cost,N0.rad,N0.r,
     N0.σ,N0.cf,N0.growth,N0.common,
     N0.V,N0.vs,N0.gain,N0.n,
     N0.X,N0.hermite,N0.error,xmp,xe,
     ↓rd,Bf,val_add,val_mul,val_sub,val_div,val_pow,val_num,
     rat_val,rt,lg,mx,u,d,m₁,m₂,ω,cnt,cN,c9,cb,
     Rat.cast_div,Rat.cast_ofNat,
     show xqa.val=π from rf] using h
structure R0 (hex:Bo) (c:D0) (i:N0):Prop where
 tp:0< i.scale
 wp:0< i.period
 period:x1 hex=i.period
 dim:(c.upperDegree:ℝ)=i.dimension*i.scale^2
 card:((c.I hex).card:ℝ)=i.count*i.scale^2
 count:2≤(c.I hex).card
 m₁:wt (c.I hex) (D0.node hex)=(i.period*i.scale)*i.centroid
 m₂:we (c.I hex) (D0.node hex)=(i.period*i.scale)^2*i.moment
 x:c.x=i.x
 A:c.A=i.A
 Z:c.V=i.Z
 Q:c.Q=5/4
 rows:(c.rows:ℝ)+4=i.K
 b:(c.verticalDegree:ℝ)=i.b
 jet:(c.jetScale:ℝ)=24*i.scale
 rad:c.radius hex=i.period*i.scale*i.rad
 inner:c.inner hex=i.period*i.scale*i.r
 outer:c.outer hex=i.period*i.scale*(4*i.r)
 slope:(c.slope:ℝ)=(vc hex:ℝ)*i.scale^3
lemma xp8 {hex:Bo} {d:ℕ} (hd:1≤d) (cap:d≤qz hex) :
   R0 hex (cell hex d) (kz hex d):=by
 let t:ℝ:=scale d
 let ω:=x1 hex
 let c:=cell hex d
 have h:0<t:=by
   have h:(48:ℝ)≤t:=by dsimp [t]; exact_mod_cast (jt d _ hd cap).1
   linarith
 have o:0<ω:=by
   have:=(yz hex).1
   dsimp [ω]; linarith
 have hrow:0<(36*t+1):=by positivity
 have eqb:(36+1/t)*t=36*t+1:=by field_simp
 have eqA:(9/5:ℝ)*(36*t+1)/(64*(36*t+1)+1) =
     (9/5)/(64+1/((36+1/t)*t)):=by
   rw [eqb]
   have den:64+1/(36*t+1)≠0:=by positivity
   have den':64*(36*t+1)+1≠0:=by positivity
   field_simp
 have card:2≤(c.I hex).card:=by
   let v:=xgz hd cap
   have hn:=v.n.1
   have l:(2:ℝ)≤xeo hex:=by cases hex <;> norm_num [xeo]
   change (xeo hex:ℝ)≤((c.I hex).card:ℝ)/t^2 at hn
   have b:=(ld (sj h)).mp (l.trans hn)
   have ht:(48:ℝ)≤t:=by dsimp [t]; exact_mod_cast (jt d _ hd cap).1
   exact_mod_cast (by nlinarith [se (t-1)]:(2:ℝ)≤(c.I hex).card)
 have hx:(cell hex d).x=(kz hex d).x:=by
   change (((24*scale d:ℕ):ℝ)*1000000)=24000000*t
   push_cast; dsimp [t]; ring
 have ha:(cell hex d).A=(kz hex d).A:=by
   unfold D0.A N0.A
   rw [hx]
   congr 1
   change (18:ℝ)/10*((36*scale d+1:ℕ):ℝ)/(((64*(36*scale d+1):ℕ):ℝ)+1)=_
   push_cast
   rw [show (18:ℝ)/10=9/5 by norm_num]
   exact eqA
 constructor
 · exact h
 · exact o
 · rfl
 · change (d:ℝ)=d/t^2*t^2; field_simp
 · change ((c.I hex).card:ℝ)=((c.I hex).card:ℝ)/t^2*t^2; field_simp
 · exact card
 · change _=(ω*t)*(_/(ω*t)); field_simp
 · change _=(ω*t)^2*(_/(ω*t)^2); field_simp
 · exact hx
 · exact ha
 · unfold D0.V N0.Z
   rw [hx,ha]
   change (4*_*((64*(36*scale d+1):ℕ):ℝ) +
     3*((64*(36*scale d+1):ℕ):ℝ)/(24000000*t)) /
       ((36*scale d+1:ℕ):ℝ)+1/(24000000*t)=_
   push_cast
   change (4*_*(64*(36*t+1))+3*(64*(36*t+1))/(24000000*t))/(36*t+1)+1/(24000000*t) =
     4*(kz hex d).A*64+3*64/(24000000*t)+1/(24000000*t)
   field_simp
 · norm_num [D0.Q,D0.rankRatio,cell]
 · change ((36*scale d+1:ℕ):ℝ)+4=((36+1/t)*t)+4
   rw [eqb]; push_cast; rfl
 · change ((64*(36*scale d+1):ℕ):ℝ)=64*(36+1/t)*t
   rw [m1,eqb]; push_cast; rfl
 · change ((24*scale d:ℕ):ℝ)=24*t
   push_cast; rfl
 · change ω*((40*scale d+1:ℕ):ℝ)/2=ω*t*(20+(1/t)/2)
   push_cast; simp only [show ((scale d:ℕ):ℝ)=t from rf]; field_simp; ring
 · change ω*((40*scale d+1:ℕ):ℝ)/2+ω=ω*t*(20+3*(1/t)/2)
   push_cast; simp only [show ((scale d:ℕ):ℝ)=t from rf]; field_simp; ring
 · change (ω*((40*scale d+1:ℕ):ℝ)/2+ω)*40/10=ω*t*(4*(20+3*(1/t)/2))
   push_cast; simp only [show ((scale d:ℕ):ℝ)=t from rf]; field_simp; ring
 · change ((vc hex*(scale d)^3:ℕ):ℝ)=_*t^3
   push_cast; rfl
end G0.U0
end
section
namespace G0.U0
open Real Finset
namespace R0
variable {hex:Bo} {c:D0} {i:N0}
lemma arithmetic (h:R0 hex c i) :
   c.cost hex+l0 3/c.x=i.scale^2*i.cost hex ∧
   c.growth hex=i.scale^2*i.growth hex∧c.common hex=i.scale^2*i.common hex:=by
 have tp:=h.tp
 have wp:=h.wp
 have xp:0< i.x:=by unfold N0.x; positivity
 have v:=yt hex
 have lx:l0 (xap hex)=N0.lx hex:=by
   cases hex <;> simp [xap,N0.lx]
 have ba:i.b/i.x=i.bs/24000000:=by
   unfold N0.b N0.x
   field_simp
 have bj:i.b/(24*i.scale)=i.bs/24:=by unfold N0.b; field_simp
 have hat (z:ℝ):c.height hex z=z*i.ell+i.col hex:=by
   unfold D0.height xga N0.col N0.ell
   rw [h.A,h.b,h.jet,h.x,h.rows,lx,bj]
   rw [show i.b*l0 (3*i.K)/i.x=(i.b/i.x)*l0 (3*i.K) by ring,ba]
   ring
 have ini:c.initial hex=i.ρ hex:=by
   unfold D0.initial xef N0.ρ
   rw [h.A,h.b,h.x,h.rows,lx,show i.b*l0 (4*i.K)/i.x=(i.b/i.x)*l0 (4*i.K) by ring,ba]
   ring
 have sig (w:ℝ):D0.logSigma hex (i.period*i.scale*w)=i.scale^2*i.σ hex w:=by
   unfold D0.logSigma N0.σ N0.e
   rw [h.period]
   field_simp
 have coeff:2*c.A+(c.verticalDegree:ℝ)/c.x=i.cf:=by
   rw [h.A,h.b,h.x,ba]; rfl
 constructor
 · unfold D0.cost D0.dimRate
   rw [hat,hat,ini,h.dim,h.Q,h.A,h.Z,h.b,h.x]
   unfold N0.cost N0.e
   field_simp
   ring
 constructor
 · unfold D0.growth xig xde
   rw [coeff,h.outer,sig,h.A,h.b,h.x]
   unfold N0.growth N0.e
   have bt:i.b=i.bs*i.scale:=rf
   rw [bt]
   unfold N0.x
   ring_nf
   field_simp
   ring
 · unfold D0.common xac xde
   rw [coeff,h.inner,sig,h.A,h.b,h.rows,h.x,lx]
   unfold N0.common N0.e
   have term:i.b*l0 (4*i.K)/i.x=i.bs*l0 (4*i.K)/24000000:=by
     rw [show i.b*_/i.x=i.b/i.x*l0 (4*i.K) by ring,ba]
     ring
   rw [add_div,term]
   field_simp
   ring
lemma diskV_eq (h:R0 hex c i) (w:ℝ) :
   xem (c.I hex) (D0.node hex) (i.period*i.scale*w) =
     (i.period*i.scale)^2*i.V w:=by
 unfold xem N0.V
 rw [h.m₁,h.m₂]
 ring
lemma gain_eq (h:R0 hex c i) :
   c.gain hex=i.scale^2*i.gain:=by
 have ht:=h.tp
 have hp:=h.wp
 have hr:0< i.r:=by unfold N0.r N0.e; positivity
 let w:=i.period*i.scale
 have wp:0<w:=m4 hp ht
 have lhs:(w*i.r)/(w*(4*i.r))^2=i.vs/w:=by
   unfold N0.vs
   field_simp
   norm_num
 have lratio:w*(4*i.r)/s0 (w^2*i.V i.r)=4*i.r/s0 (i.V i.r):=by
   rw [sO (se w),sJ wp.le,aS _ _ wp.ne']
 unfold D0.gain y1 N0.gain
 rw [h.inner,h.outer,h.rad,h.m₁,h.m₂,h.card,h.diskV_eq]
 simp only [show i.period*i.scale=w from rf]
 rw [lhs,lratio]
 rw [show i.vs/w*(w*i.rad)=i.vs*i.rad by field_simp]
 rw [show i.vs/w*(w*i.centroid)=i.vs*i.centroid by field_simp]
 rw [show (i.vs/w)^2*(w^2*i.moment)=i.vs^2*i.moment by field_simp]
 ring
lemma hermite_le (h:R0 hex c i) (bound:i.Valid hex)
   (neighbours :
     let n:=(c.I hex).card - 1
     (n:ℝ)/2*l0 (n/(π/xe hex))+n*(l0 (9/10) - 1/2) - 900 ≤
         xo .logarithm hex n ∧
     xo .reciprocal hex n≤n/8+400 ∧
     xo .reciprocalSquare hex n≤n/64+400) :
   c.hermite hex≤ i.scale^2*i.hermite hex:=by
 let n:=(c.I hex).card-1
 let w:=i.period*i.scale
 have ht:=h.tp
 have ho:=h.wp
 have npos:0<(n:ℝ):=by
   have:=h.count
   exact_mod_cast (by dsimp [n]; omega:0<n)
 have nc:((c.I hex).card:ℝ)=(n:ℝ)+1:=by
   have:=h.count
   exact_mod_cast (by dsimp [n]; omega:(c.I hex).card=n+1)
 have sn:(n:ℝ)/i.scale^2=i.n:=by
   have cn:((c.I hex).card:ℝ)/i.scale^2=i.count :=
     (d3 (pe 2 ht.ne')).mpr h.card
   rw [N0.n,N0.e,← cn]
   field_simp
   linarith only [nc]
 have n_id:(n:ℝ)=i.n*i.scale^2:=(d3 (pe 2 ht.ne')).mp sn
 obtain ⟨low,s1,s2⟩:=neighbours
 let X:=x7 (c.I hex) (D0.node hex) (c.radius hex) (c.logPrefix hex)
 have xb (a:ℝ) (ap:0<a):X (w*a)≤ i.scale^2*i.X hex a:=by
   have vp:0< i.V a:=by
     unfold N0.V
     nlinarith only [sj ap,bound.m₂.1,mo ap.le bound.m₁.1]
   have C:=xmc (t:=i.scale) (ω:=i.period) (R:=a+i.rad) npos ht ho vp
     (ds ps (yt hex)) low
   unfold X x7 D0.logPrefix
   change _≤_
   rw [h.rad,h.diskV_eq,nc,h.period]
   rw [show (n:ℝ)+1-1=n by ring,show w*a+i.period*i.scale*i.rad=w*(a+i.rad) by dsimp [w]; ring]
   unfold N0.X N0.e
   rw [← sn]
   simpa only [w,m1] using C
 have rp:0< i.r:=by unfold N0.r N0.e; positivity
 have hi:=xb _ rp
 have ou:=xb _ (m4 (by norm_num:(0:ℝ)<4) rp)
 have mx:=aI hi (aV ou (i.scale^2*i.gain))
 rw [show i.scale^2*i.X hex (4*i.r)-i.scale^2*i.gain =
       i.scale^2*(i.X hex (4*i.r)-i.gain) by ring,
     ← aX _ _ (se i.scale)] at mx
 have tail:2*((c.I hex).card:ℝ)*c.x^2=2*i.count*i.scale^2*i.x*i.x:=by
   rw [h.card,h.x]; ring
 unfold D0.hermite
 dsimp only
 rw [h.inner,h.outer,h.gain_eq,tail,h.x]
 change Ma (X (w*i.r)) (X (w*(4*i.r))-_)+_+_+_≤_
 unfold N0.hermite N0.e
 have e:i.scale^2*(1/i.scale)^2=1:=by field_simp
 have hs1:xo .reciprocal hex n≤ i.n*i.scale^2/8+400:=by
   simpa only [← n_id] using s1
 have hs2:xo .reciprocalSquare hex n≤ i.n*i.scale^2/64+400:=by
   simpa only [← n_id] using s2
 have cancel (a:ℝ):i.scale^2*((1/i.scale)^2*a)=a:=by rw [← m1,e,oe]
 rw [show l0 (2*i.count*i.scale^2*i.x*i.x)*(1/i.scale)^2/i.x =
   (1/i.scale)^2*(l0 (2*i.count*i.scale^2*i.x*i.x)/i.x) by ring]
 simp only [mA,cancel,mul_div_assoc']
 nlinarith only [mx,hs1,hs2,e]
end R0
lemma xkv (hex:Bo):Budgets hex:=by
 suffices both:∀ d,1≤d→d≤qz hex →
     let c:=cell hex d
     c.cost hex+c.growth hex+l0 3/c.x<c.gain hex ∧
     c.cost hex+(Ma (c.hermite hex+l0 64) (c.V*l0 64)+c.common hex)+l0 3/c.x <
       c.slope/(c.jetScale+1/1000000:ℝ) from
   ⟨fun d lo hi => (both d lo hi).1,fun d lo hi => (both d lo hi).2⟩
 intro d hd cap
 let c:=cell hex d
 let i:=kz hex d
 have v:i.Valid hex:=xgz hd cap
 have h:R0 hex c i:=xp8 hd cap
 have pos:=xje v
 have tp:=h.tp
 have ts:=sj tp
 have ⟨co,gr,cm⟩:=h.arithmetic
 have he:=h.hermite_le v (xhi hex _ (jt d _ hd cap).1)
 have e:i.scale^2*i.e^2=1:=by unfold N0.e; field_simp
 have z {a:ℝ}:i.scale^2*(a*i.e^2)=a:=by
   calc
     _=a*(i.scale^2*i.e^2):=by ring
     _=a:=by rw [e,m5]
 have hh:c.hermite hex+l0 64≤ i.scale^2*(i.hermite hex+l0 64*i.e^2):=by
   rw [mA,z]; linarith only [he]
 have hz:c.V*l0 64=i.scale^2*(i.Z*l0 64*i.e^2):=by rw [z,h.Z]
 have hm:=aI hh hz.le
 rw [← aX _ _ ts.le] at hm
 change c.cost hex+_+_<_∧c.cost hex+_+_<_
 constructor
 · have p:=m4 ts pos.1
   rw [h.gain_eq,gr]
   linarith only [p,co]
 · have den:0<24+i.e/1000000:=by unfold N0.e; positivity
   have p:=(lq den).mpr (by linarith only [pos.2] :
     (i.cost hex+i.error hex)*(24+i.e/1000000)<(vc hex:ℝ))
   have p':=mJ p ts
   have eqn:(c.slope:ℝ)/(c.jetScale+1/1000000:ℝ) =
       i.scale^2*((vc hex:ℝ)/(24+i.e/1000000)):=by
     rw [h.slope,h.jet]
     unfold N0.e
     have u:0<24*i.scale+1/1000000:=by positivity
     have w:0<24+(1/i.scale)/1000000:=by positivity
     field_simp
   rw [eqn,cm]
   unfold N0.error at p'
   linarith only [co,hm,p']
end G0.U0
end
open Real G0 G0.U0
lemma xpi:xi1:=by
 intro n
 cases n with
 | zero => simp
 | succ n =>
   rw [← Nat.lcmUpto,← Chebyshev.psi_eq_log_lcmUpto]
   have h:(1:ℝ)≤↑(n+1:ℕ):=by exact_mod_cast sZ n
   refine (Chebyshev.psi_le h).trans ?_
   generalize (↑(n+1:ℕ):ℝ)=x at h ⊢
   have xp:0<x:=by linarith
   have xs:0<√x:=by positivity
   have e:0<ep 1:=eo _
   have a:=ly (ds xs e)
   rw [lj xs.ne' e.ne',l7,lB xp.le] at a
   have b:l0 x/2≤√x/ep 1:=by linarith
   have c:l0 x/2≤(2/5)*√x:=by
     refine b.trans ((df e).mpr ?_)
     nlinarith only [me exp_one_gt_d9.le xs.le,xs.le]
   have d:l0 4≤7/5:=by
     rw [show (4:ℝ)=2^2 by norm_num,l2]
     push_cast
     linarith [lQ]
   nlinarith only [me c xs.le,mg d xp.le,
     ss xp.le]
open Complex in
lemma separation:(∀ (b:Bo) (hb:b=Bl) (L:Pe),
   let w:ℝ:=if b then Ga (1/3)^3/(2*π) else Ga (1/4)^2/(2*√(2*π))
   let v:ℂ:=√(3:ℝ)
   L.ω₁=w→ L.ω₂=(if b then (-1+I*v)/2 else I)*w →
   let u:=if b then (2*L.ω₁+L.ω₂)/3 else L.ω₁/2
   let θ:=if b then 2*π/(v*w)/(w:ℂ) else (π:ℂ)/(w:ℂ)^2
   let S:=fun z:ℂ => z*∏' l:L.lattice,
     (1-z/l)*e6 (z/l+(z/l)^2/2)
   let Z:=fun z:ℂ => ∑' l:L.lattice,(1/(z-l)+1/(l:ℂ)+z/(l:ℂ)^2)
   (L.g₂=(if b then 0 else 4)∧L.g₃=(if b then 1 else 0)) ∧
   (L.weierstrassP u=(if b then 0 else 1) ∧
     (if b then L.derivWeierstrassP u=I∨L.derivWeierstrassP u=-I
      else L.derivWeierstrassP u=0)) ∧
   (∀ m n:ℤ,let z:=u+(m*L.ω₁+n*L.ω₂);
               (Z z-θ*z)/I=-2*(if b then (n:ℂ)+1/3 else n)*((π:ℂ)/w)∧1<‖S z‖) ∧
   ∀ z:ℂ,‖S z‖≤w*ep (π/(2*(if b then √3/2 else 1)*w^2)*‖z‖^2))→(∀ (L:Pe) (α:ℂ) (A B:ℂ→ℂ),
   An ℂ A (L.lattice:Se ℂ)ᶜ→ An ℂ B (L.lattice:Se ℂ)ᶜ →
   (∀ ω∈L.lattice,∀ z∉L.lattice,A (z+ω)=A z) →
   (∀ ω∈L.lattice,∀ z∉L.lattice,B (z+ω)=B z) →
   ∀ z₀:ℂ,∀ R:ℝ,0<R →
   (∀ z∈b0 z₀ R,z∉L.lattice∧B z≠0) →
   ¬ ∀ z∈b0 z₀ R,Ha (fun w↦A w/B w) (-L.weierstrassP z - α) z)→(let y:=Ga (1/4)
 let x:ℂ:=↑(s0 (2*p0)/y)
 ∀ (F:It ℚ ℂ) [Nb F] (a:Fi 2→F) (d:ℕ) (H:ℝ),
   Mo ℚ F≤d→d≤1000000000000→1000000≤H →
   He (Ot (1:F) a)/(Mo ℚ F:ℝ)≤H →
   ep (-(65000455000*d*H))≤Ma ‖(a 0:ℂ) - x^3*y‖ ‖(a 1:ℂ) - 2*x^4‖):=by
 intro ell obs
 letI:AD0:=⟨ell,obs⟩
 have h:=U0.pair rf xpi (xkv Bl)
 have cap:xf8 Bl=65000455000:=by decide +kernel
 rw [cap] at h
 exact h
lemma solution:C2.H3:=separation
end
namespace H4
noncomputable section
section
namespace G0
open Finset
lemma xdx {D m h β U c K η ℓ:ℝ}
   (hD:0<D) (hm:0< m) (hh:0<h)
   (accept:U*D+c*K*m+1<η*D*m)
   (margin:2*η<β - 1/3 - ℓ/(m*h)) :
   ¬ β*D*(m*h)≤D*(m*h)/3+2*((U*D+c*K*m)*h)+D*ℓ:=by
 have hmh:=m4 hm hh
 have hbudget:ℓ/(m*h)<β-1/3-2*η:=by linarith
 have hlog:=(d0 hmh).mp hbudget
 nlinarith [mJ hlog hD,mul_lt_mul_of_pos_right accept hh]
lemma xlr (d:ℕ) (hd:0<d) (v R B τ:ℝ)
   (hv:0≤v) (far:ep (-B)≤R)
   (diaz:R^6≤v^3*(2:ℝ)^(3*d)*(d:ℝ)^((d:ℝ)/2)*ep (τ*d)) :
   0<v∧-l0 v≤(d:ℝ)*τ/3+2*B+d*l0 2+d*l0 d/6:=by
 have hR:=(eo _).trans_le far
 have hd':(0:ℝ)<d:=by exact_mod_cast hd
 have hv':0<v:=by
   rcases hv.eq_or_lt with he|h
   · rw [← he] at diaz
     simp only [ne_eq,Of,n8,zw,Ml] at diaz
     exact False.elim ((not_le.mpr (p5 hR 6)) diaz)
   · exact h
 have hl:=l5 (p5 hR 6) diaz
 have hlR:=l5 (eo _) far
 rw [l7] at hlR
 rw [l2,ll (by positivity) (by positivity),
   ll (by positivity) (by positivity),ll (by positivity) (by positivity),
   l2,l2,b8 hd',l7] at hl
 push_cast at hl
 exact ⟨hv',by linarith⟩
lemma xho {ι:Type*} [Fintype ι] (f:ι→ℝ) (W:ℝ)
   (hW:0<W) (n:ℕ) (hn:0<n) (hc:n+1<Fy ι)
   (hf:∀ i,0≤f i∧f i≤W) :
   ∃ i j,i≠j∧|f i-f j|<W/n:=by
 let g (i:ι):=(n:ℝ)*f i/W
 have h₀ i:0≤g i:=dg (mo (c0 _) (hf i).1) hW.le
 have h₁ i:g i≤n:=(df hW).mpr (by gcongr; exact (hf i).2)
 let bin (i:ι):Fi (n+1):=⟨⌊g i⌋₊,lX (Nat.floor_le_of_le (h₁ i))⟩
 obtain ⟨i,j,ne,eq⟩:=Fintype.exists_ne_map_eq_of_card_lt bin (by simpa)
 have he:⌊g i⌋₊=⌊g j⌋₊:=cA Fin.val eq
 have a:=fl (h₀ i)
 have b:=fl (h₀ j)
 have c:=lM (g i)
 have d:=lM (g j)
 rw [he] at a c
 have hdist:|g i-g j|<1:=abs_lt.mpr ⟨by linarith,by linarith⟩
 dsimp [g] at hdist
 rw [← sub_div,← mR,abs_div,a5,ao hW,a4 (c0 n),
   dj hW] at hdist
 exact ⟨i,j,ne,(lq (by exact_mod_cast hn:(0:ℝ)<n)).mpr (by linarith)⟩
lemma xm6 (D H:ℕ) (hD:0<D) (hH:0<H) (x:ℝ)
   (hx:0≤x) (hx':x≤1) :
   ∃ a:Fi (D+1)→ℤ,a≠0∧(∀ i,|a i|≤(H:ℤ)) ∧
     |∑ i,(a i:ℝ)*x^i.val|<(D+1:ℝ)/(H:ℝ)^D:=by
 let f (w:Fi (D+1)→Fi (H+1)):=∑ i,(w i:ℝ)*x^i.val
 have hH':(0:ℝ)<H:=by exact_mod_cast hH
 have size:H^(D+1)+1<(H+1)^(D+1):=by
   have hl:H^D<(H+1)^D:=Nat.pow_lt_pow_left (lz H) (Nat.ne_of_gt hD)
   have hpow:1≤H^D:=Nat.one_le_pow _ _ hH
   rw [pc,pc]
   nlinarith [aN H (bF hl)]
 obtain ⟨u,v,hne,hclose⟩:=xho f ((D+1:ℝ)*H) (by positivity) (H^(D+1))
   (by positivity) (by simpa using size) (by
     intro w; constructor
     · exact sv (fun _ _↦by positivity)
     · calc
         _≤∑ _i:Fi (D+1),(H:ℝ)*1:=sm (fun i _ ↦
           m0 (by exact_mod_cast lf (w i).isLt)
             (pF hx hx') (pw hx _) (c0 _))
         _=_:=by simp)
 refine ⟨fun i↦((u i).val:ℤ)-(v i).val,?_,?_,?_⟩
 · intro he
   apply hne
   funext i; apply Fx
   have h:=cF he i
   change ((u i).val:ℤ)-(v i).val=0 at h
   omega
 · intro i
   have hu:=(u i).isLt
   have hv:=(v i).isLt
   change |((u i).val:ℤ)-(v i).val|≤(H:ℤ)
   rw [a0]; omega
 · push_cast
   simp_rw [sX,sM]
   apply hclose.trans_le
   push_cast; rw [pc]
   field_simp
   exact lr
open Polynomial in
lemma xgw (D H:ℕ) (hD:0<D) (hH:0<H) (x:ℝ)
   (hx:0≤x) (hx':x≤1) :
   ∃ P:Po ℤ,P≠0∧P.natDegree≤D ∧
     (P.map (cR ℂ)).mahlerMeasure≤ s0 (D+1)*H ∧
     |P.eval₂ (cR ℝ) x|<(D+1:ℝ)/(H:ℝ)^D:=by
 obtain ⟨a,ha,hab,hsmall⟩:=xm6 D H hD hH x hx hx'
 let P:=ofFn (D+1) a
 have hdeg:P.natDegree≤D:=lf (ofFn_natDegree_lt (by omega) a)
 refine ⟨P,fun hp↦ha (injective_ofFn _ (hp.trans (ofFn_zero _).symm)),hdeg,?_,?_⟩
 · let Q:=P.map (cR ℂ)
   have hqdeg:Q.natDegree≤D:=pD.trans hdeg
   obtain ⟨i,hi⟩:=Q.exists_eq_supNorm
   have hn:Q.supNorm≤H:=by
     rw [hi]
     dsimp only [Q,P]; rw [coeff_map]
     by_cases hlt:i<D+1
     · rw [ofFn_coeff_eq_val_of_lt a hlt]
       change ‖((a ⟨i,hlt⟩:ℤ):ℂ)‖≤H
       rw [nt]; exact_mod_cast hab ⟨i,hlt⟩
     · simp [ofFn_coeff_eq_zero_of_ge a (lK hlt)]
   apply Q.mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm.trans
   gcongr
   exact Q.supNorm_nonneg
 · simpa [P,ofFn_eq_sum_monomial,eval₂_finsetSum,PG] using hsmall
open InnerProductSpace in
lemma v1 {E:Type*} [Nd E] [IP ℂ E]
   [FD ℂ E] {n:ℕ} (b:Oh (Fi n) ℂ E)
   (f:Fi n→E) (hd:Mo ℂ E=Fy (Fi n))
   (budget:Fi n→ℝ)
   (proj:∀ i,‖Ii ℂ ((Ie hd f) i) (f i)‖≤budget i) :
   ‖b.toBasis.det f‖≤∏ i,budget i:=by
 let g:=Ie hd f
 have changeBasis:b.toBasis.det f=b.toBasis.det g*g.toBasis.det f:=by
   conv_lhs => rw [b.toBasis.det.eq_smul_basis_det g.toBasis]
   rfl
 rw [changeBasis,n0,Oo,oe]
 change ‖(Ie hd f).toBasis.det f‖≤_
 rw [gramSchmidtOrthonormalBasis_det,n2]
 exact p3 (fun _ _↦nm _) (fun i _↦proj i)
lemma xdq (D:ℕ) (hD:0<D) (x t β:ℝ)
   (hx:0≤x) (hx':x≤1) (hβ:0≤β) (ht:0≤t)
   (margin:l0 (2*s0 (D+1))+l0 (D+1)/D<(1 - β)*t) :
   ∃ P:Po ℤ,P≠0∧P.natDegree≤D ∧
     (P.map (cR ℂ)).mahlerMeasure≤ep t ∧
     |P.eval₂ (cR ℝ) x|<ep (-β*D*t):=by
 let R:=s0 ((D:ℝ)+1)
 have hR:0<R:=by dsimp [R]; positivity
 have hd:(0:ℝ)<D:=by exact_mod_cast hD
 have hlog:0≤l0 ((D:ℝ)+1):=l1 (by linarith)
 change l0 (2*R)+_<_ at margin
 have h2:2*R<ep t:=by
   rw [← eg (show 0<2*R by positivity),ee]
   nlinarith [dg hlog hd.le,mo hβ ht]
 let H:=⌊ep t/R⌋₊
 have floor_lo:=lM (ep t/R)
 change ep t/R<(H:ℝ)+1 at floor_lo
 have hratio:2<ep t/R:=(lq hR).mpr h2
 have hH:0<H:=by
   by_contra! h
   have hz:H=0:=by omega
   rw [hz,cb,ze] at floor_lo
   linarith
 have hHr:(0:ℝ)<H:=by exact_mod_cast hH
 have hhalf:ep t/(2*R)≤H:=by
   rw [div_mul_eq_div_div_swap]
   linarith [show (1:ℝ)≤H by exact_mod_cast hH]
 obtain ⟨P,hP,hdeg,hM,hval⟩:=xgw D H hD hH x hx hx'
 refine ⟨P,hP,hdeg,hM.trans ?_,hval.trans_le ?_⟩
 · have hh:=fl (show 0≤ep t/R by positivity)
   exact (mc R (H:ℝ)) ▸ (ld hR).mp hh
 · have lower:=l5 (show 0<ep t/(2*R) by positivity) hhalf
   rw [lj (ez _) (by positivity),l7] at lower
   rw [← lA (by positivity),lj (by positivity) (by positivity),
     l2]
   nlinarith [(d0 hd).mp (show l0 ((D:ℝ)+1)/D<(1-β)*t-l0 (2*R) by linarith),
     me lower hd.le]
lemma xhz (z x:ℂ) (hz:‖z‖≤2) (hx:‖x‖≤1) (n:ℕ) :
   ‖z^n-x^n‖≤((2:ℝ)^n-1)*‖z-x‖:=by
 induction n with
 | zero => simp
 | succ n ih =>
   have h₁:=n3 (z*(z^n-x^n)) ((z-x)*x^n)
   rw [← show z*z^n+x^n*(-x)=z*(z^n-x^n)+(z-x)*x^n by ring] at h₁
   simp only [n0,np] at h₁
   have h₂:=m0 hz ih (nm _) (by norm_num)
   have h₃:=me (pF (nm _) hx (n :=
     n)) (nm (z-x))
   rw [show z^(n+1)-x^(n+1)=z*z^n+x^n*(-x) by ring,pc (2:ℝ)]
   linarith
lemma xjp (z x v y:ℂ) (hx:‖x‖≤1) (hy:‖y‖≤4)
   (near:‖z - x‖≤1) :
   let R:=100*Ma ‖z-x‖ ‖v-y‖
   (‖z^3*v-x^3*y‖≤R∧‖2*z^4-2*x^4‖≤R) ∧
   (‖2*z^2*v/3-2*x^2*y/3‖≤R∧‖8*z^3/9-8*x^3/9‖≤R):=by
 have hz:‖z‖≤2:=by linarith [show ‖z‖≤‖z-x‖+‖x‖ by simpa using n3 (z-x) x]
 let R:=Ma ‖z-x‖ ‖v-y‖
 have hr₁:‖z-x‖≤R:=la _ _
 have hr₂:‖v-y‖≤R:=lh _ _
 have hr:0≤R:=(nm _).trans hr₁
 have prod (n:ℕ):‖z^n*v-x^n*y‖≤(2:ℝ)^n*R+((2:ℝ)^n-1)*R*4:=by
   rw [show z^n*v-x^n*y=z^n*(v-y)+(z^n-x^n)*y by ring]
   apply (n3 _ _).trans
   simp only [n0,np]
   have hp:0≤(2:ℝ)^n-1:=sg.mpr (oo (by norm_num))
   exact a1 (m0 (po (nm z) hz n) hr₂ (nm _) (by
       positivity))
     (m0 ((xhz z x hz hx n).trans (me hr₁ hp)) hy
         (nm _) (mo hp hr))
 have p₂:=prod 2; have p₃:=prod 3
 have d₃:=xhz z x hz hx 3; have d₄:=xhz z x hz hx 4
 change (_≤100*R∧_≤100*R)∧(_≤100*R∧_≤100*R)
 rw [show 2*z^4-2*x^4=2*(z^4-x^4) by ring,
     show 2*z^2*v/3-2*x^2*y/3=2*(z^2*v-x^2*y)/3 by ring,
     show 8*z^3/9-8*x^3/9=8*(z^3-x^3)/9 by ring]
 norm_num [ni,n0] at *
 constructor <;> constructor <;> linarith
lemma xc4 (x A B:ℝ) (hB:0≤B) (D:ℕ) (P:Po ℤ)
   (factor:∀ Q:Po ℤ,Q∣P→Ir Q→0<Q.natDegree→Q.natDegree≤D →
     ep (-(A*Q.natDegree+B*l0 ((Q.map (cR ℂ)).mahlerMeasure))) ≤
       |Q.eval₂ (cR ℝ) x|) (hp:P≠0) (hd:P.natDegree≤D) :
   ep (-(A*P.natDegree+B*l0 ((P.map (cR ℂ)).mahlerMeasure))) ≤
     |P.eval₂ (cR ℝ) x|:=by
 let good (Q:Po ℤ):=ep (-(A*Q.natDegree+
     B*l0 ((Q.map (cR ℂ)).mahlerMeasure)))≤|Q.eval₂ (cR ℝ) x|
 have const (Q:Po ℤ) (nz:Q≠0) (deg:Q.natDegree=0):good Q:=by
   have h₁:=Ph nz
   have hv:1≤|Q.eval₂ (cR ℝ) x|:=by
     obtain ⟨c,hc⟩:∃ c:ℤ,Q=Pl c :=
       ⟨_,PV deg⟩
     have hn:c≠0:=by intro h; simp [hc,h] at nz
     rw [hc,PF]
     change (1:ℝ)≤|(c:ℝ)|
     exact_mod_cast (ob hn)
   change ep _≤_
   apply l8 _ hv
   rw [deg,cb,Mu,ze]
   exact e9.mpr (neg_nonpos.mpr (mo hB (l1 h₁)))
 change good P
 induction P using UniqueFactorizationMonoid.induction_on_prime with
 | h₁ => exact (hp rf).elim
 | h₂ Q h => exact const Q hp (Polynomial.natDegree_eq_zero_of_isUnit h)
 | h₃ Q R nz pr ih =>
   have de:=Pk pr.ne_zero nz
   rw [de] at hd
   have hQ:=ih (fun F hf↦factor F (dvd_mul_of_dvd_right hf R)) nz (by omega)
   have hR:good R:=by
     by_cases h:R.natDegree=0
     · exact const R pr.ne_zero h
     · exact factor R (d7 R Q) pr.irreducible (pz h) (by omega)
   have pos (F:Po ℤ) (hne:F≠0):0<(F.map (cR ℂ)).mahlerMeasure :=
     l6 zl (Ph hne)
   dsimp only [good] at *
   rw [de,c8,PZ,pM,ll (pos R
       pr.ne_zero).ne' (pos Q nz).ne',
     PW,a5]
   rw [show -(A*((R.natDegree:ℝ)+Q.natDegree)+B*(l0 ((R.map (cR
       ℂ)).mahlerMeasure)+
     l0 ((Q.map (cR ℂ)).mahlerMeasure))) =
     -(A*R.natDegree+B*l0 ((R.map (cR ℂ)).mahlerMeasure)) +
     -(A*Q.natDegree+B*l0 ((Q.map (cR ℂ)).mahlerMeasure)) by ring,ea]
   exact m0 hR hQ (eo _).le (ag _)
lemma xi9 (D:ℕ) (hD:0<D) (x t β A B:ℝ)
   (hx:0≤x) (hx':x≤1) (hβ:0≤β) (ht:0≤t)
   (hA:0≤A) (hB:0≤B)
   (box:l0 (2*s0 (D+1))+l0 (D+1)/D<(1 - β)*t)
   (budget:A*D+B*t≤β*D*t) :
   ∃ Q:Po ℤ,Ir Q∧0<Q.natDegree∧Q.natDegree≤D ∧
     l0 ((Q.map (cR ℂ)).mahlerMeasure)≤t ∧
     |Q.eval₂ (cR ℝ) x| <
       ep (-(A*Q.natDegree+B*l0 ((Q.map (cR ℂ)).mahlerMeasure))):=by
 obtain ⟨P,hp,hd,hm,hv⟩:=xdq D hD x t β hx hx' hβ ht box
 let τ (Q:Po ℤ):=l0 ((Q.map (cR ℂ)).mahlerMeasure)
 have pos (Q:Po ℤ) (nz:Q≠0):0<(Q.map (cR ℂ)).mahlerMeasure :=
   zl.trans_le (Ph nz)
 have mass:τ P≤t:=(lA (pos P hp)).mpr hm
 by_contra! none
 have allFactors (Q:Po ℤ) (div:Q∣P) (irr:Ir Q) (h₁:0<Q.natDegree)
     (h₂:Q.natDegree≤D):ep (-(A*Q.natDegree+B*τ Q))≤|Q.eval₂ (cR ℝ)
         x|:=by
   apply none Q irr h₁ h₂
   apply l8 _ mass
   obtain ⟨R,eq⟩:=div
   have nz:R≠0:=by intro hz; simp [eq,hz] at hp
   dsimp [τ]; rw [eq,PZ,pM,
     ll (pos Q irr.ne_zero).ne' (pos R nz).ne']
   linarith [l1 (Ph nz)]
 have bound:=xc4 x A B hB D P allFactors hp hd
 apply (not_lt_of_ge bound) (hv.trans_le ?_)
 apply el.mpr
 have hd':(P.natDegree:ℝ)≤D:=by exact_mod_cast hd
 change -β*D*t≤-(A*P.natDegree+B*τ P)
 linarith [me hd' hA,me mass hB]
lemma xlt (D:ℕ) (x m h β η U K c:ℝ)
   (hD:0<D) (hx:0≤x) (hx':x≤1) (hm:0< m) (hh:0<h)
   (hβ:0≤β) (hK:0≤K) (hc:0≤c) (hU:0≤U)
   (box:l0 (2*s0 (D+1))+l0 (D+1)/D<(1 - β)*(m*h))
   (heightBudget:10*K+l0 100≤(U - K)*h)
   (accept:U*D+c*K*m+1<η*D*m)
   (margin:2*η<β - 1/3 - (l0 2+l0 D/6)/(m*h))
   (diaz:∀ Q:Po ℤ,Ir Q→0<Q.natDegree →
     |Q.eval₂ (cR ℝ) x|≤1→∃ z:ℂ,Q.eval₂ (cR ℂ) z=0 ∧
     ‖(x:ℂ)-z‖^6≤|Q.eval₂ (cR ℝ) x|^3*(2:ℝ)^(3*Q.natDegree)*
       (Q.natDegree:ℝ)^((Q.natDegree:ℝ)/2)*
       ep (l0 ((Q.map (cR ℂ)).mahlerMeasure)*Q.natDegree)) :
   ∃ (Q:Po ℤ) (z:ℂ),Ir Q∧0<Q.natDegree∧Q.natDegree≤D ∧
     l0 ((Q.map (cR ℂ)).mahlerMeasure)≤ m*h∧Q.eval₂ (cR ℂ) z
         = 0 ∧
     ‖(x:ℂ)-z‖<ep (-(K*Q.natDegree*(h+10)+c*K*
       l0 ((Q.map (cR ℂ)).mahlerMeasure)+l0 100)):=by
 let ℓ:=l0 2+l0 D/6
 let A:=2*U*h+ℓ
 let B:=(D:ℝ)/3+2*c*K
 have hd:(1:ℝ)≤D:=by exact_mod_cast hD
 have hl:0≤ℓ:=by dsimp [ℓ]; positivity [l1 hd]
 have ha:0≤A:=by dsimp [A]; positivity
 have hb:0≤B:=by dsimp [B]; positivity
 have cost:=lt_of_not_ge (xdx (by linarith:0<(D:ℝ)) hm hh accept margin)
 have bud:A*D+B*(m*h)≤β*D*(m*h):=by dsimp [A,B,ℓ]; nlinarith [cost]
 obtain ⟨Q,irr,hq,hqd,mass,small⟩:=xi9 D hD x (m*h) β A B hx hx' hβ
   (m4 hm hh).le ha hb box bud
 let d:ℝ:=Q.natDegree
 let τ:=l0 ((Q.map (cR ℂ)).mahlerMeasure)
 let v:=|Q.eval₂ (cR ℝ) x|
 let C:=K*d*(h+10)+c*K*τ+l0 100
 have hτ:0≤τ:=l1 (Ph irr.ne_zero)
 have hq':1≤d:=by dsimp [d]; exact_mod_cast hq
 have hqd':d≤D:=by dsimp [d]; exact_mod_cast hqd
 change v<ep (-(A*d+B*τ)) at small
 obtain ⟨z,hz,dz⟩:=diaz Q irr hq (small.le.trans (e9.mpr (by
   exact neg_nonpos.mpr (aC (mo ha (by linarith)) (mo hb hτ)))))
 refine ⟨Q,z,irr,hq,hqd,mass,hz,?_⟩
 by_contra! far
 obtain ⟨vp,w⟩:=xlr Q.natDegree hq v _ C τ (ag _) far dz
 have hs:=(Real.log_lt_iff_lt_exp vp).mpr small
 change -l0 v≤d*τ/3+2*C+d*l0 2+d*l0 d/6 at w
 have boundC:C≤U*d*h+c*K*τ:=by
   dsimp [C]
   nlinarith [me heightBudget (show 0≤d by linarith),
     mo (sg.mpr hq') (l1 (by norm_num:(1:ℝ)≤100))]
 have logBound:=l5 (by linarith:0<d) hqd'
 dsimp [A,B,ℓ] at hs
 nlinarith [mg hqd' hτ,
   me logBound (show 0≤d by linarith)]
noncomputable def k2 (square:Bo) (z x v y:ℂ):ℝ :=
 if square then Ma ‖z^3*v-x^3*y‖ ‖2*z^4-2*x^4‖
 else Ma ‖2*z^2*v/3-2*x^2*y/3‖ ‖8*z^3/9-8*x^3/9‖
lemma xkq (square:Bo) (z x v y:ℂ) (d τ K c U D m h:ℝ)
   (hx:‖x‖≤1) (hy:‖y‖≤4) (hh:0<h) (hK:0≤K)
   (hc:0≤c) (hU:0≤U) (hd:1≤d) (hD:d≤D) (hτ:0≤τ) (mass:τ≤ m*h)
   (height:10*K+l0 100≤(U - K)*h)
   (close:‖x - z‖<ep (-(K*d*(h+10)+c*K*τ+l0 100)))
   (sep:ep (-(K*d*(h+10)+c*K*τ))≤k2 square z x v y) :
   ep (-((U*D+c*K*m+1)*h))<‖v-y‖:=by
 let C:=K*d*(h+10)+c*K*τ+l0 100
 have hlg:0≤l0 100:=l1 (by norm_num)
 have hd₀:0≤d:=by linarith
 have hC:0≤C:=by dsimp [C]; positivity
 have hbudget:C<(U*D+c*K*m+1)*h:=by
   dsimp [C]
   nlinarith [me height hd₀,mo (sg.mpr hd) hlg,
     mo (mo hU hh.le) (sg.mpr hD),
     me mass (mo hc hK)]
 by_contra! hv
 have nearv:‖v-y‖<ep (-C):=hv.trans_lt (ee.mpr (by linarith))
 rw [nv] at close
 change ‖z-x‖<ep (-C) at close
 have ch:=xjp z x v y hx hy (close.le.trans (e9.mpr (by
     linarith)))
 have upper:k2 square z x v y≤100*Ma ‖z-x‖ ‖v-y‖:=by
   cases square <;> simp only [k2,Bf,ia,i1,
       bx] <;> tauto
 have strict:=(sep.trans upper).trans_lt (mJ (max_lt close nearv) (by
     norm_num:(0:ℝ)<100))
 have eqn:100*ep (-C)=ep (-(K*d*(h+10)+c*K*τ)):=by
   calc
     _=ep (l0 100+(-C)):=by rw [ea,eg (by norm_num :
         (0:ℝ)<100)]
     _=_:=by congr 1; dsimp [C]; ring
 exact (lJ _) (strict.trans_eq eqn)
lemma xbz (D:ℕ) (square:Bo) (x y v m h β η U K c:ℝ) (hy:|y|≤4)
   (hD:0<D) (hx:0≤x) (hx':x≤1) (hm:0< m) (hh:0<h)
   (hβ:0≤β) (hK:0≤K) (hc:0≤c) (hU:0≤U)
   (box:l0 (2*s0 (D+1))+l0 (D+1)/D<(1 - β)*(m*h))
   (heightBudget:10*K+l0 100≤(U - K)*h)
   (accept:U*D+c*K*m+1<η*D*m)
   (margin:2*η<β - 1/3 - (l0 2+l0 D/6)/(m*h))
   (diaz:∀ Q:Po ℤ,Ir Q→0<Q.natDegree →
     |Q.eval₂ (cR ℝ) x|≤1→∃ z:ℂ,Q.eval₂ (cR ℂ) z=0 ∧
     ‖(x:ℂ)-z‖^6≤|Q.eval₂ (cR ℝ) x|^3*(2:ℝ)^(3*Q.natDegree)*
       (Q.natDegree:ℝ)^((Q.natDegree:ℝ)/2)*
       ep (l0 ((Q.map (cR ℂ)).mahlerMeasure)*Q.natDegree))
   (separation:∀ (Q:Po ℤ) (z:ℂ),Ir Q→0<Q.natDegree→Q.natDegree≤D →
     l0 ((Q.map (cR ℂ)).mahlerMeasure)≤ m*h→Q.eval₂ (cR ℂ) z
         = 0 →
     ep (-(K*Q.natDegree*(h+10)+c*K*l0 ((Q.map (cR ℂ)).mahlerMeasure))) ≤
       k2 square z x v y) :
   ep (-((U*D+c*K*m+1)*h))< |v-y|:=by
 obtain ⟨Q,z,irr,dpos,dbound,mass,hroot,close⟩ :=
   xlt D x m h β η U K c hD hx hx' hm hh hβ hK hc hU box heightBudget accept margin
       diaz
 have h:=xkq square z (x:ℂ) (v:ℂ) (y:ℂ) _ _ K c U D m h
   (by simpa [a4 hx]) (by simpa using hy) hh hK hc hU (by exact_mod_cast dpos)
   (by exact_mod_cast dbound) (l1 (Ph
       irr.ne_zero)) mass
   heightBudget close (separation Q z irr dpos dbound mass hroot)
 simpa only [← o5,na,n1] using h
open InnerProductSpace in
lemma k8 {L:ℕ} (M:Mt (Fi L) (Fi L) ℂ) (C:Fi L→ℝ)
   (hC:∀ j,0≤C j) (hM:∀ i j,‖M i j‖≤C j) :
   ‖M.det‖≤(s0 L)^L*∏ j,C j:=by
 let b:=Ec (Fi L) ℂ
 let f:Fi L→Eu ℂ (Fi L):=fun j↦Wi 2 (fun i↦M i j)
 have hmat:b.toBasis.toMatrix f=M:=by
   ext i j
   rw [b.toBasis.toMatrix_apply]
   rfl
 have hdet:b.toBasis.det f=M.det:=by
   rw [b.toBasis.det_apply,hmat]
 have hd:Mo ℂ (Eu ℂ (Fi L))=Fy (Fi L):=by
   simp
 have hproj (j:Fi L) :
     ‖Ii ℂ ((Ie hd f) j) (f j)‖≤ s0 L*C j:=by
   have hcs:=nk (𝕜:=ℂ) ((Ie hd f) j) (f j)
   have hunit:‖(Ie hd f) j‖=1 :=
     (Ie hd f).orthonormal.norm_eq_one j
   rw [hunit,oe] at hcs
   refine hcs.trans ?_
   rw [El]
   have hsq:∑ i:Fi L,‖(f j).ofLp i‖^2≤(L:ℝ)*(C j)^2:=by
     calc
       ∑ i:Fi L,‖(f j).ofLp i‖^2
           ≤ ∑ _i:Fi L,(C j)^2:=by
             refine sm fun i _↦?_
             have hij:‖M i j‖≤C j:=hM i j
             simpa [f] using po (nm _) hij 2
       _=(L:ℝ)*(C j)^2:=by simp
   calc
     s0 (∑ i:Fi L,‖(f j).ofLp i‖^2)
         ≤ s0 ((L:ℝ)*(C j)^2):=sQ hsq
     _=s0 L*s0 ((C j)^2):=sO (c0 L) _
     _=s0 L*C j:=by rw [sJ (hC j)]
 have hpd:=v1 b f hd (fun j↦s0 L*C j) hproj
 rw [hdet,pd,p7,c4,Fp] at hpd
 exact hpd
end G0
open Real Polynomial
namespace G0
def wl:ℝ:=s0 (2*π)/Ga (1/4)
private lemma kv {u v a b:ℝ} (hu:0<u) (hv:0<v)
   (ha:0≤a) (hb:0≤b) (hab:a+b=1) :
   Ga (a*u+b*v)≤a*Ga u+b*Ga v :=
 cM.2 hu hv ha hb hab
private lemma xjk :
   7/8<Ga (3/2)∧Ga (3/2)<1:=by
 refine ⟨?_,Real.Gamma_three_div_two_lt_one⟩
 rw [show (3/2:ℝ)=1/2+1 by norm_num,Gm (by norm_num),Go]
 nlinarith [Real.pi_gt_d2,ss ps.le,s6 p0]
lemma xc1 :
   (0≤wl∧wl≤1)∧|Ga (1/4)|<4:=by
 have h:=xjk
 have hu:=kv (u:=1) (v:=3/2) (a:=1/2) (b:=1/2)
   (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
 have hl:=kv (u:=1/4+1) (v:=2) (a:=2/3) (b:=1/3)
   (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
 norm_num only [Gn,Real.Gamma_two] at hu hl
 rw [show (5/4:ℝ)=1/4+1 by norm_num,Gm (by norm_num)] at hu hl
 have hp:=Gp (by norm_num:(0:ℝ)<1/4)
 refine ⟨⟨by unfold wl; positivity,(d1 hp).mpr ?_⟩,?_⟩
 · apply (sI).mpr
   exact ⟨hp.le,by nlinarith [pk]⟩
 · rw [ao hp]; linarith
def xp6 (x:ℝ):Prop :=
 ∀ Q:Po ℤ,Ir Q→0<Q.natDegree →
     |Q.eval₂ (cR ℝ) x|≤1→∃ z:ℂ,Q.eval₂ (cR ℂ) z=0 ∧
     ‖(x:ℂ)-z‖^6≤|Q.eval₂ (cR ℝ) x|^3*(2:ℝ)^(3*Q.natDegree)*
       (Q.natDegree:ℝ)^((Q.natDegree:ℝ)/2)*
       ep (l0 ((Q.map (cR ℂ)).mahlerMeasure)*Q.natDegree)
def xg5 (D:ℕ) (square:Bo) (x y v m h K c:ℝ):Prop :=
 ∀ (Q:Po ℤ) (z:ℂ),Ir Q→0<Q.natDegree→Q.natDegree≤D →
   l0 ((Q.map (cR ℂ)).mahlerMeasure)≤ m*h→Q.eval₂ (cR ℂ) z=0 →
   ep (-(K*Q.natDegree*(h+10)+c*K*l0 ((Q.map (cR ℂ)).mahlerMeasure))) ≤
     k2 square z x v y
private lemma xg3 (x:ℝ) (hx:0<x) (h:x≤2^40):l0 x≤40:=by
 have h₁:=l5 hx h
 rw [l2] at h₁
 have h₂:=ly (by norm_num:(0:ℝ)<2)
 norm_num at h₁ h₂
 linarith
lemma xhu (D:ℕ) (K U c m J x y v h:ℝ) (square:Bo)
   (hD:1≤D) (hm:10^9≤ m) (hd:(D:ℝ)+1≤2^40) (hH:1000000≤h)
   (hK:0≤K) (hc:0≤c) (hU:K≤U)
   (height:10*K+100≤(U - K)*1000000)
   (acc:J<208/625*D*m) (hJ:J=U*D+c*K*m+1)
   (hx:0≤x) (hx':x≤1) (hy:|y|≤4)
   (diaz:xp6 x) (separate:xg5 D square x y v m h K c) :
   ep (-J*h)< |v-y|:=by
 have dpos:(0:ℝ)<D:=by exact_mod_cast hD
 have dge:(1:ℝ)≤D:=by exact_mod_cast hD
 have hlog:=xg3 _ (by positivity:(0:ℝ)<D+1) hd
 have hlog':=xg3 _ dpos ((by linarith:(D:ℝ)≤D+1).trans hd)
 have hl₂:=ly (by norm_num:(0:ℝ)<2)
 have hl₁:=ly (by norm_num:(0:ℝ)<100)
 have mh:(10:ℝ)^15≤ m*h:=by
   calc (10:ℝ)^15=10^9*1000000:=by norm_num
        _≤_:=m0 hm hH (by norm_num) (by linarith)
 rw [hJ,n5]
 apply xbz D square x y v m h (999/1000) (208/625) U K c hy hD hx hx'
   (by linarith) (by linarith) (by norm_num) hK hc (hK.trans hU) _ _ (hJ ▸ acc) _ diaz separate
 · rw [ll (by norm_num) (by positivity),lB (by positivity)]
   have hq:l0 ((D:ℝ)+1)/D≤40:=(df dpos).mpr (by linarith)
   linarith
 · have hbud:=me hH (sg.mpr hU)
   linarith
 · have hquot:(l0 2+l0 D/6)/(m*h)<1/10000000:=by
     rw [d0 (show 0< m*h by linarith)]
     linarith
   linarith
end G0
namespace G0
open Finset Matrix
lemma xf2 {n:ℕ} (v:Fi n→ℂ) :
   ‖(Mr v).det‖≤(s0 n)^n*∏ j,(Ma 1 ‖v j‖)^(n - 1):=by
 rw [← Matrix.det_transpose]
 apply k8
 · intro j
   positivity
 · intro i j
   rw [transpose_apply,vandermonde_apply,np]
   exact (po (nm _) (lh _ _) _).trans
     (pl (la 1 _) (by omega:i.val≤n - 1))
lemma xgs {n:ℕ} (x z₁ z₂ z₃:ℂ) (v:Fi n→ℂ)
   (h₁₂:‖x - z₁‖≤‖x - z₂‖) (h₂₃:‖x - z₂‖≤‖x - z₃‖)
   (hv:∀ j,‖x - z₃‖≤‖x - v j‖) :
   ‖x - z₁‖^6*(‖z₂ - z₁‖*‖z₃ - z₁‖*‖z₃ - z₂‖ *
     ∏ j,(‖v j - z₁‖*‖v j - z₂‖*‖v j - z₃‖)) ≤
   2^(3*n+3)*(‖x - z₁‖*‖x - z₂‖*‖x - z₃‖*∏ j,‖x - v j‖)^3:=by
 have near (a b:ℂ) (h:‖x - a‖≤‖x - b‖):‖b - a‖≤2*‖x - b‖:=by
   calc ‖b - a‖≤‖b - x‖+‖x - a‖:=norm_sub_le_norm_sub_add_norm_sub _ _ _
        _≤2*‖x - b‖:=by rw [nv b]; linarith
 have tail:(∏ j,(‖v j - z₁‖*‖v j - z₂‖*‖v j - z₃‖)) ≤
     ∏ j,((2*‖x - v j‖)^3):=by
   apply p3 (fun _ _↦by positivity)
   intro j _
   rw [pc,p6]
   gcongr
   · exact near _ _ (h₁₂.trans (h₂₃.trans (hv j)))
   · exact near _ _ (h₂₃.trans (hv j))
   · exact near _ _ (hv j)
 have first:‖x - z₁‖^6≤‖x - z₁‖^3*‖x - z₂‖^2*‖x - z₃‖:=by
   calc _=‖x - z₁‖^3*‖x - z₁‖^2*‖x - z₁‖:=by ring
        _≤_:=by
          gcongr
          exact h₁₂.trans h₂₃
 calc
   _≤(‖x - z₁‖^3*‖x - z₂‖^2*‖x - z₃‖) *
       ((2*‖x - z₂‖)*(2*‖x - z₃‖)*(2*‖x - z₃‖)*∏ j,(2*‖x - v j‖)^3):=by
         gcongr
         · exact near _ _ h₁₂
         · exact near _ _ (h₁₂.trans h₂₃)
         · exact near _ _ h₂₃
   _=_:=by
     rw [p8,pd,p7,c4,Fp,pa,
       aM 3 n,p9]
     ring
end G0
namespace G0
open Polynomial Finset Matrix
private lemma xnm (n:ℕ) (v:Fi n→ℂ) :
   (∏ i,∏ j,(if i=j then 1 else ‖v i - v j‖))=‖(Mr v).det‖^2:=by
 classical
 let f (i j:Fi n):ℝ:=if i<j then ‖v j - v i‖ else 1
 have fac (i j:Fi n):(if i=j then 1 else ‖v i - v j‖)=f i j*f j i:=by
   rcases lt_trichotomy i j with h|h|h
   · simp [f,h,h.ne,h.not_gt,nv]
   · subst j; simp [f]
   · simp [f,h,h.ne',h.not_gt]
 have vdet:(∏ i,∏ j,f i j)=‖(Mr v).det‖:=by
   rw [det_vandermonde,n2]
   apply pj rf
   intro i _
   rw [n2]
   change (∏ j:Fi n,if i<j then _ else 1)=_
   rw [← prod_filter]
   congr 1
   ext j
   simp
 simp_rw [fac,pd]
 rw [pL (f:=fun i j↦f j i),vdet,p6]
private lemma xdf {Q:ℤ[X]} (hi:Ir Q) (hd:0<Q.natDegree) :
   (Q.map (cR ℂ)).Separable:=by
 have prim:=hi.isPrimitive hd.ne'
 have h:=(dK prim).mp hi
 simpa only [Pp,show (Rat.castHom ℂ).comp (cR ℚ) =
   cR ℂ from Ss _ _] using (h.separable.map (f:=Rat.castHom ℂ))
private lemma xln {P:ℂ[X]} (hp:P.Separable) (x:ℂ) :
   ∃ v:Fi P.natDegree→ℂ,Ij v ∧
     Mn (fun i↦‖x-v i‖)∧P.roots=ui.val.map v:=by
 classical
 have hn:=nodup_roots hp
 have hc:Fy P.roots.toFinset=P.natDegree:=by
   rw [fy,Multiset.toFinset_card_of_nodup hn,
     ← (IA P).natDegree_eq_card_roots]
 let e:=(Fintype.equivFinOfCardEq hc).symm
 let perm:=Tp (fun i↦‖x-(e i:ℂ)‖)
 let f:=perm.trans e
 refine ⟨(fun i↦(f i:ℂ)),St.comp f.injective,
   Tu (fun i↦‖x-(e i:ℂ)‖),?_⟩
 apply (Multiset.Nodup.ext hn (ui.nodup.map (St.comp f.injective))).2
 · intro y
   simp only [Multiset.mem_map,mem_val,mK,true_and]
   constructor
   · intro hy
     exact ⟨f.symm ⟨y,by simpa using hy⟩,by simp⟩
   · rintro ⟨i,rfl⟩
     exact Multiset.mem_toFinset.mp (f i).property
private lemma xc2 {P:ℂ[X]} {n:ℕ} {v:Fi n→ℂ}
   (roots:P.roots=ui.val.map v) (i:Fi n) :
   ‖P.derivative.eval (v i)‖ =
     ‖P.leadingCoeff‖*∏ j,(if i=j then 1 else ‖v i-v j‖):=by
 classical
 have hi:v i∈P.roots:=by simp [roots]
 have deriv:P.derivative.eval (v i) =
     P.leadingCoeff*((P.roots.erase (v i)).map (fun t↦v i - t)).prod:=by
   conv_lhs => rw [(IA P).eq_prod_roots]
   rw [derivative_C_mul,PE,eval_C,eval_multiset_prod_X_sub_C_derivative hi]
 rw [deriv,n0,roots]
 congr 1
 rw [← Multiset.map_erase_of_mem _ _ (by simp:i∈(univ:Finset (Fin n)).val)]
 simp only [Ms]
 change ‖∏ j∈ui.erase i,(v i - v j)‖=_
 rw [n2,← mul_prod_erase ui (fun j↦if i=j then 1 else ‖v i-v j‖) (mK i)]
 simp only [oe,↓rd]
 apply pj rf
 intro j hj
 simp [(mC.mp hj).1.symm]
private lemma xm7 {n:ℕ} (v:Fi (n+1)→ℂ) :
   ‖(Mr v).det‖=(∏ j:Fi n,‖v j.succ - v 0‖)*‖(Mr (Fa v)).det‖:=by
 simp only [det_vandermonde,n2,ft]
 rw [Fr]
 simp [Fin.Ioi_zero_eq_map,Fin.prod_Ioi_succ]
private lemma xnc {Q:ℤ[X]} (hi:Ir Q) (hd:0<Q.natDegree)
   {n:ℕ} (hn:Q.natDegree=n) (v:Fi n→ℂ)
   (roots:(Q.map (cR ℂ)).roots=ui.val.map v) :
   1≤‖((Q.leadingCoeff:ℤ):ℂ)‖^n*‖(Mr v).det‖:=by
 classical
 let P:=Q.map (cR ℂ)
 let A:=‖P.leadingCoeff‖
 have hinj:Ij (cR ℂ):=cE
 have deg:P.natDegree=n:=(Pj hinj Q).trans hn
 have lc:P.leadingCoeff=(Q.leadingCoeff:ℂ) :=
   PU hinj _
 have age:1≤A:=by
   rw [show A=_ from cA norm lc,nt]
   exact_mod_cast ob (Pg.mpr hi.ne_zero)
 let R:=PH Q Q.derivative Q.natDegree (Q.natDegree-1)
 have castR:(R:ℂ)=PH P P.derivative P.natDegree (P.natDegree-1):=by
   dsimp only [R,P]
   rw [derivative_map,PI,Pj hinj]
   rfl
 have sep:=xdf hi hd
 have nz:R≠0:=by
   intro h
   have:=resultant_ne_zero P P.derivative sep
   apply this
   rw [natDegree_derivative,← castR,h,cW]
 have low:1≤‖(R:ℂ)‖:=by
   rw [nt]; exact_mod_cast ob nz
 have eqR:‖(R:ℂ)‖=(A^(n-1)*A^n)*‖(Mr v).det‖^2:=by
   rw [castR,resultant_eq_prod_eval _ _ _ (by simp [natDegree_derivative]) (IA P),
     deg,roots,Ms,n0,np]
   change _*‖∏ j,P.derivative.eval (v j)‖=_
   rw [n2]
   change A^(n-1)*(∏ j,‖P.derivative.eval (v j)‖)=_
   simp_rw [xc2 (P:=P) roots]
   rw [pd,p7,c4,Fp,xnm,m1]
 change 1≤‖(Q.leadingCoeff:ℂ)‖^n*‖(Mr v).det‖
 rw [← lc]
 apply lO (n:=2) (by decide) (by positivity)
 rw [ow,mw,sq (‖P.leadingCoeff‖^n)]
 exact (low.trans_eq eqR).trans (mg
   (mg (pl age (sA n 1)) (by positivity))
   (se _))
private lemma xi5 {n:ℕ} (x:ℂ) (v:Fi (n+3)→ℂ)
   (mon:Mn fun i↦‖x - v i‖) (A:ℝ) (ha:1≤A)
   (lower:1≤A^(n+3)*‖(Mr v).det‖) :
   ‖x-v 0‖^6≤(A*∏ i,‖x-v i‖)^3*(2:ℝ)^(3*(n+3)) *
     ((n+3:ℕ):ℝ)^(((n+3:ℕ):ℝ)/2)*(A*∏ i,Ma 1 ‖v i‖)^(n+3):=by
 classical
 let z₁:=v 0
 let z₂:=Fa v 0
 let z₃:=Fa (Fa v) 0
 let u:=Fa (Fa (Fa v))
 let H:=∏ j,Ma 1 ‖u j‖
 let X:=∏ i,‖x-v i‖
 let M:=∏ i,Ma 1 ‖v i‖
 have small:=xgs x z₁ z₂ z₃ u
   (mon (Fin.zero_le _))
   (mon (show (0:Fi (n+2)).succ≤(0:Fi (n+1)).succ.succ by change (1:ℕ)≤2; decide))
   (fun j↦mon (show (0:Fi (n+1)).succ.succ≤j.succ.succ.succ by
     change 2≤j.val+3; omega))
 let U:=‖z₂-z₁‖*‖z₃-z₁‖*‖z₃-z₂‖ *
   ∏ j,(‖u j-z₁‖*‖u j-z₂‖*‖u j-z₃‖)
 have hx:‖x-z₁‖^6*U≤2^(3*n+3)*X^3:=by
   convert small using 2
   dsimp only [X,z₁,z₂,z₃,u]
   rw [Fr,Fr (n:=n+1),Fr (n:=n)]
   simp [ft,m1]
 have dv:‖(Mr v).det‖=U*‖(Mr u).det‖:=by
   rw [xm7 v,xm7 (Fa v),xm7 (Fa (Fa v))]
   dsimp only [U,z₁,z₂,z₃,u]
   rw [Fr (n:=n+1),Fr (n:=n),
     Fr (n:=n)]
   simp only [ft,pd]
   ring
 have htail:‖(Mr u).det‖≤(s0 n)^n*H^(n-1):=by
   simpa only [H,p8] using xf2 u
 have hH:1≤H:=o3 fun j _↦la _ _
 have hM:H≤M:=by
   dsimp only [M]
   rw [Fr,Fr (n:=n+1),Fr (n:=n)]
   change H≤Ma 1 _*(Ma 1 _*(Ma 1 _*H))
   exact (l9 (by linarith) (la ..)).trans
     ((l9 (by positivity) (la ..)).trans
     (l9 (by positivity) (la ..)))
 have qH:H^(n-1)≤M^(n+3) :=
   (po (by linarith) hM _).trans (pl (hH.trans hM) (by omega))
 have q2:(2:ℝ)^(3*n+3)≤2^(3*(n+3)):=pl (by norm_num) (by omega)
 have qn:(s0 n)^n≤((n+3:ℕ):ℝ)^(((n+3:ℕ):ℝ)/2):=by
   have h1:1≤ s0 ((n+3:ℕ):ℝ):=by rw [Real.one_le_sqrt]; push_cast; linarith
   calc
     _≤(s0 ((n+3:ℕ):ℝ))^n:=by gcongr; exact_mod_cast (by omega:n≤n+3)
     _≤(s0 ((n+3:ℕ):ℝ))^(n+3):=pl h1 (by omega)
     _=_:=by rw [bm,← rC,
       ← rm (by positivity)]; congr 1; ring
 have x0:0≤X:=p4 fun _ _↦nm _
 have xa:X^3≤(A*X)^3 :=
   po x0 (l9 x0 ha) _
 change ‖x-z₁‖^6≤_*_*_*(A*M)^(n+3)
 calc
   _≤‖x-z₁‖^6*(A^(n+3)*‖(Mr v).det‖) :=
     lk (by positivity) lower
   _=(‖x-z₁‖^6*U)*‖(Mr u).det‖*A^(n+3):=by rw [dv]; ring
   _≤(2^(3*n+3)*X^3)*((s0 n)^n*H^(n-1))*A^(n+3):=by
     gcongr
   _≤(2^(3*(n+3))*(A*X)^3)*(((n+3:ℕ):ℝ)^(((n+3:ℕ):ℝ)/2)*M^(n+3))*A^(n+3):=by
     gcongr
   _=_:=by rw [mw]; ring
private lemma xms {n:ℕ} (x:ℂ) (v:Fi n→ℂ)
   (hn:0<n) (mon:Mn fun i↦‖x - v i‖) (A:ℝ) (ha:1≤A)
   (he:A*(∏ i,‖x - v i‖)≤1) (lower:1≤A^n*‖(Mr v).det‖) :
   ∃ i,‖x-v i‖^6≤(A*∏ j,‖x-v j‖)^3*(2:ℝ)^(3*n) *
     (n:ℝ)^((n:ℝ)/2)*(A*∏ j,Ma 1 ‖v j‖)^n:=by
 by_cases big:3≤n
 · obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le' big
   exact ⟨0,xi5 x v mon A ha lower⟩
 let i:Fi n:=⟨0,hn⟩
 let t:=‖x-v i‖
 let E:=A*∏ j,‖x-v j‖
 have hE:t^n≤E:=by
   calc
     t^n=∏ _j:Fi n,t:=by simp
     _≤∏ j,‖x-v j‖:=p3 (fun _ _↦nm _)
       (fun j _↦mon (show i≤j from z3 _))
     _≤E:=l9 (p4 fun _ _↦nm _) ha
 have ht:t≤1:=lO hn.ne' zo (by simpa using hE.trans he)
 have tn:0≤t:=nm _
 have h₆:t^6≤E^3:=by
   calc
     _≤t^(n*3):=pow_le_pow_of_le_one tn ht (by omega)
     _=(t^n)^3:=p9 _ _ _
     _≤E^3:=po (pw tn _) hE _
 have nd:(1:ℝ)≤n:=by exact_mod_cast hn
 have cp:1≤(n:ℝ)^((n:ℝ)/2):=Real.one_le_rpow nd (by positivity)
 have mp:1≤A*∏ j,Ma 1 ‖v j‖:=om ha
   (o3 fun _ _↦la ..)
 refine ⟨i,h₆.trans ?_⟩
 change E^3≤E^3*_*_*_
 calc
   E^3≤E^3*(2:ℝ)^(3*n) :=
     lk (by dsimp [E]; positivity) (oo (by norm_num))
   _≤_:=(lk (by dsimp [E]; positivity) cp).trans
     (lk (by dsimp [E]; positivity) (oo mp))
lemma xo7 (x:ℝ):xp6 x:=by
 classical
 intro Q hi hd he
 let P:=Q.map (cR ℂ)
 have hinj:Ij (cR ℂ):=cE
 have deg:P.natDegree=Q.natDegree:=Pj hinj _
 have lc:P.leadingCoeff=(Q.leadingCoeff:ℂ):=PU hinj _
 obtain ⟨v,_,mon,roots⟩:=xln (xdf hi hd) (x:ℂ)
 have ev:‖P.eval (x:ℂ)‖=|Q.eval₂ (cR ℝ) x|:=by
   have coe:P.eval (x:ℂ)=(Q.eval₂ (cR ℝ) x:ℝ):=by
     change (Q.map (cR ℂ)).eval (x:ℂ) = oH _
     rw [PA,hom_eval₂,show oH.comp (cR ℝ)=cR ℂ
         from Ss _ _,Complex.ofRealHom_eq_coe]
   rw [coe,na,n1]
 have value:‖P.eval (x:ℂ)‖=‖P.leadingCoeff‖*∏ i,‖(x:ℂ)-v i‖:=by
   rw [(IA P).eval_eq_prod_roots,roots,Ms,n0]
   exact cA (_*·) (n2 _ _)
 have measure:P.mahlerMeasure=‖P.leadingCoeff‖*∏ i,Ma 1 ‖v i‖:=by
   rw [b6,roots,Ms]
   rfl
 have ha:1≤‖P.leadingCoeff‖:=by
   rw [lc,nt]
   exact_mod_cast ob (Pg.mpr hi.ne_zero)
 have low:=xnc hi hd deg.symm v roots
 rw [← lc] at low
 obtain ⟨i,bound⟩:=xms (x:ℂ) v (deg ▸ hd) mon _ ha
   (by rwa [← value,ev]) low
 refine ⟨v i,?_,?_⟩
 · have hr:v i∈P.roots:=by rw [roots]; simp
   simpa only [P,pI,PA] using (isRoot_of_mem_roots hr)
 · have pos:=(zl.trans_le (Ph hi.ne_zero))
   rw [← value,ev,← measure,deg] at bound
   rw [mc (l0 _) _,eu,eg pos]
   exact bound
end G0
end
section
namespace G0
open _root_.C1.H3.G0
open Finset PowerSeries NumberField
noncomputable section
variable {K:Type*} [Fe K] [Nb K]
lemma xgb (v:Nu K) (n:ℕ):v (n:K)≤1 :=
 (show Ih (v ·) from Ni v).apply_natCast_le_one
lemma wa (v:Nu K) (n:ℤ):v (n:K)≤1 :=
 (show Ih (v ·) from Ni v).apply_intCast_le_one
lemma w3 {ι κ:Type*} [Ft ι] [Ft κ]
   (raw:ι→K) (param:κ→K) (D b:ℕ) (C:ℝ) (hD:0<D) (hC:1≤C)
   (arch:∀ (v:Nm K) i,v (raw i)≤C*(⨆ k,v (xt param k))^b)
   (finite:∀ (v:Nu K) i,v ((D:K)*raw i)≤(⨆ k,v (xt param k))^b) :
   xm raw≤l0 D+l0 C+b*xm param:=by
 classical
 let a (v:As K ℝ):=⨆ k,v (xt param k)
 let u (v:As K ℝ):=⨆ k,v (xt raw k)
 let n:=Mo ℚ K
 have hn:(0:ℝ)<n:=c3.mpr Mf
 have hd:(D:K)≠0:=cz.mpr hD.ne'
 have hc₀:=zl.trans_le hC
 have arch' (v:Nm K):u v.val≤C*(a v.val)^b:=by
   apply cS; intro i
   cases i with
   | none =>
     simpa [a,xt,InfinitePlace.coe_apply] using om hC
       (oo (yd v.val param) (n:=b))
   | some i => exact arch v i
 have finite' (v:Nu K):v (D:K)*u v.val≤(a v.val)^b:=by
   obtain ⟨i,hi⟩:=ec (f:=fun k↦v (xt raw k))
   change v _*(⨆ k,v (xt raw k))≤_
   rw [← hi]
   cases i with
   | none =>
     simpa [a,xt,Nt] using (xgb v D).trans
       (oo (yd v.val param) (n:=b))
   | some i => simpa [a,xt,ma,Nt] using finite v i
 have hu:Hs (fun v:Nu K↦u v.val) :=
   yy raw
 have ha:Hs (fun v:Nu K↦a v.val) :=
   yy param
 have hdv:=Nl hd
 have hf:(∏ᶠ v:Nu K,v (D:K))*(∏ᶠ v:Nu K,u v.val) ≤
     (∏ᶠ v:Nu K,a v.val)^b:=by
   rw [← fm hdv hu,fw ha]
   apply fe (hdv.mul hu) (fun v↦mo (No v.val _)
     (x8 v.val raw)) _ finite'
   exact ha.pow b
 have hi:(∏ v:Nm K,(u v.val)^v.mult) ≤
     C^n*(∏ v:Nm K,(a v.val)^v.mult)^b:=by
   calc
     _≤∏ v:Nm K,(C*(a v.val)^b)^v.mult :=
       p3 (fun v _↦pw (x8 v.val raw) _)
         (fun v _↦po (x8 v.val raw) (arch' v) _)
     _=_:=by simp_rw [mw,pow_right_comm (a _ ) b]; rw [pd,
                      pq,Nn,p8]
 have pf:=Np hd
 have dinf (v:Nm K):v (D:K)=D:=by
   rw [← Nr,aw,nC]
 simp_rw [dinf] at pf
 rw [pq,Nn] at pf
 have mulbd:zv raw≤(D:ℝ)^n*C^n*(zv param)^b:=by
   rw [wn,wn,mw]
   change (∏ v:Nm K,(u v.val)^v.mult)*(∏ᶠ v:Nu K,u v.val) ≤
     (D:ℝ)^n*C^n*((∏ v:Nm K,(a v.val)^v.mult)^b*(∏ᶠ v:Nu K,a v.val)^b)
   calc
     _=(D:ℝ)^n*((∏ v:Nm K,(u v.val)^v.mult) *
         ((∏ᶠ v:Nu K,v (D:K))*(∏ᶠ v:Nu K,u v.val))):=by
           have h:=cA (fun z:ℝ↦z*(∏ v:Nm K,(u v.val)^v.mult) *
               (∏ᶠ v:Nu K,u v.val)) pf
           simp only [oe] at h
           simpa only [m1,mZ,mc,n] using h.symm
     _≤_:=by
       apply (me (m0 hi hf
         (mo (fp fun v↦No v.val _)
           (fp fun v↦x8 v.val raw))
         (mo (pw hc₀.le _) (pw (p4 fun v _ ↦
           pw (x8 v.val param) _) _))) (by positivity)).trans_eq
       ring
 have logs:=l5 (vy raw) mulbd
 rw [ll (by positivity) (p5 (vy param) b).ne',
     ll (by positivity) (p5 hc₀ n).ne',l2,l2,
         l2] at logs
 change l0 (zv raw)/n≤_+_+_*(l0 (zv param)/n)
 rw [df hn]
 refine logs.trans_eq ?_
 field_simp
end
end G0
end
namespace G0
open _root_.C1.H3.G0
def ky (a:ℤ) (q:ℕ):ℝ:=l0 (Ma |(a:ℝ)| (q:ℝ))
end G0
section
namespace G0
open _root_.C1.H3.G0
open NumberField Polynomial Real
def vk {K:Type*} [Fe K] (square:Bo) (z v:K):Fi 2→K :=
 if square then ![z^3*v,2*z^4] else ![2*z^2*v/3,8*z^3/9]
def xet (square:Bo):ℕ:=if square then 4 else 3
lemma xeq {K:Type*} [Fe K] [Nb K]
   (z:K) (raw:Fi 2→K) (D d:ℕ) (hD:0<D) (A:ℝ) (hA:1≤A)
   (c:Fi 2→ℤ) (e:Fi 2→ℕ) (he:∀ i,e i≤d)
   (hsize:∀ i,|(c i:ℝ)|≤A*(D:ℝ))
   (clr:∀ i,(D:K)*raw i=(c i:K)*z^(e i)) :
   xm raw≤l0 D+l0 A+d*xm (fun _:Un => z):=by
 apply w3 _ _ D d A hD hA
 · intro v i
   let B:=⨆ k,v (xt (fun _:Un => z) k)
   have hB:1≤B:=yd v.val _
   have hz:v z≤B:=yq v.val (fun _:Un => z) ()
   have hpow:=(po (No v.val _) hz (e i)).trans (pl hB
       (he i))
   have dn:v (D:K)=D:=by
     rw [← Nr,aw,nC]
   have cn:v (c i:K)=|(c i:ℝ)|:=by
     rw [← Nr,mO,nt]
   have eqn:=cA (fun t => v t) (clr i)
   simp only [ma,m3,dn,cn] at eqn
   have bnd:=m0 (hsize i) hpow (pw (No v.val _) _) (by positivity)
   change v (raw i)≤A*B^d
   apply (mul_le_mul_iff_right₀ (show (0:ℝ)<D by exact_mod_cast hD)).mp
   calc _=|(c i:ℝ)| *v z^e i:=by linarith only [eqn]
        _≤_:=bnd
        _=_:=by ring
 · intro v i
   rw [clr,ma,m3]
   let B:=⨆ k,v (xt (fun _:Un => z) k)
   have hB:1≤B:=yd v.val _
   have hz:v z≤B:=yq v.val (fun _:Un => z) ()
   have hpow:=(po (No v.val _) hz (e i)).trans (pl hB
       (he i))
   exact (m0 (wa v _) hpow (pw (No v.val _) _)
       zo).trans_eq (oe _)
lemma xjr {K:Type*} [Fe K] [Nb K] (square:Bo)
   (z:K) (a:ℤ) (q:ℕ) (hq:0<q) :
   xm (vk square z ((a:K)/q)) ≤
     ky a q+(xet square:ℝ)*xm (fun _:Un => z)+10:=by
 let H:=Ma |(a:ℝ)| (q:ℝ)
 let e:Fi 2→ℕ:=if square then ![3,4] else ![2,3]
 let c:Fi 2→ℤ:=if square then ![9*a,18*(q:ℤ)] else ![6*a,8*(q:ℤ)]
 have hqr:(0:ℝ)<q:=by exact_mod_cast hq
 have hqK:(q:K)≠0:=cz.mpr hq.ne'
 have hH:(q:ℝ)≤H:=lh _ _
 have hH':|(a:ℝ)|≤H:=la _ _
 have hHp:0<H:=hqr.trans_le hH
 have hA:1≤2*H/q:=(ld hqr).mpr (by linarith)
 have size (i:Fi 2):|(c i:ℝ)|≤2*H/q*((9*q:ℕ):ℝ):=by
   rw [c7,cN,show 2*H/q*(9*q)=18*H by field_simp; ring]
   cases square <;> fin_cases i <;> simp [c,a5,a4 hqr.le] <;> linarith
 have bound:=xeq z (vk square z ((a:K)/q)) (9*q) (xet square)
   (by omega) (2*H/q) hA c e (by intro i; cases square <;> fin_cases i <;> decide) size (by
       intro i; cases square <;> fin_cases i <;> simp [c,e,vk] <;> field_simp <;> ring)
 have sumlog:l0 ((9*q:ℕ):ℝ)+l0 (2*H/q)=l0 18+l0 H:=by
   rw [← ll (by positivity) (by positivity),← ll (by norm_num) hHp.ne']
   congr 1; push_cast; field_simp; ring
 have l18:l0 18≤10:=by
   have t:=l5 (by norm_num:(0:ℝ)<18) (by norm_num:(18:ℝ)≤2^5)
   rw [l2] at t
   norm_num at t
   linarith [ly (by norm_num:(0:ℝ)<2)]
 rw [sumlog] at bound
 change _≤l0 H+_+10
 linarith
def xbp:Prop :=
 ∀ (Q:Po ℤ) (z:ℂ),Ir Q→0<Q.natDegree →
   Q.eval₂ (cR ℂ) z=0 →
   ∃ (F:It ℚ ℂ) (_nf:Nb F) (u:F),
     (u:ℂ)=z∧Mo ℚ F≤Q.natDegree ∧
     (Q.natDegree:ℝ)*xm (fun _:Un => u) ≤
       l0 ((Q.map (cR ℂ)).mahlerMeasure)
def wi (D:ℕ) (square:Bo) (x y K:ℝ):Prop :=
 ∀ (F:It ℚ ℂ) [Nb F] (α:Fi 2→F) (d:ℕ) (H:ℝ),
   Mo ℚ F≤d→d≤D→1000000≤H→xm α≤H →
   ep (-(K*d*H))≤Ma ‖((α 0: F):ℂ) - vk square (x:ℂ) (y:ℂ) 0‖
     ‖((α 1:F):ℂ) - vk square (x:ℂ) (y:ℂ) 1‖
lemma xat (D:ℕ) (square:Bo) (x y m K:ℝ) (hK:0≤K)
   (compare:xbp) (separate:wi D square x y K) :
   ∀ (a:ℤ) (q:ℕ),0<q→1000000≤ky a q →
     xg5 D square x y ((a:ℝ)/q) m (ky a q) K
       (xet square):=by
 intro a q hq hH Q z hQ hd hD hM hz
 obtain ⟨F,nf,u,hu,dim,mass⟩:=compare Q z hQ hd hz
 let α:=vk square u ((a:F)/q)
 let h:=ky a q
 let b:=xm (fun _:Un => u)
 let c:ℝ:=xet square
 have hb:0≤b:=by
   unfold b xm z5
   exact dg (Height.logHeight_nonneg _) (c0 _)
 have hc:0≤c:=c0 _
 have hα:xm α≤h+c*b+10:=xjr square u a q hq
 have hp:=separate F α Q.natDegree (h+c*b+10) dim hD (by nlinarith [mo hc hb]) hα
 have cmp:ep (-(K*Q.natDegree*(h+10)+c*K*l0 ((Q.map (cR ℂ)).mahlerMeasure))) ≤
     ep (-(K*Q.natDegree*(h+c*b+10))):=by
   apply el.mpr
   change (Q.natDegree:ℝ)*b≤_ at mass
   nlinarith [me mass (mo hc hK)]
 apply cmp.trans
 refine hp.trans_eq ?_
 cases square <;> simp [k2,vk,α,hu] <;> norm_cast
end G0
end
section
namespace G0
open _root_.C1.H3.G0
open AddSubgroup Finset Polynomial
lemma xff {G:Type*} [AC G] (L:Au G)
   (x:G) (c:ℤ) (hc:c • x∈L) :
   L.relIndex (L ⊔ zmultiples x)∣c.natAbs:=by
 rw [relIndex_sup_left,← range_zmultiplesHom,← index_comap]
 rw [← Int.index_zmultiples]
 exact index_dvd_of_le (zmultiples_le.mpr hc)
def yb {K:Type*} [Fe K] (z:K):ℕ→ Au K
 | 0 => ⊥
 | k+1 => yb z k ⊔ zmultiples (z^k)
lemma kd {K:Type*} [Fe K] (z:K) {i k:ℕ} (hi:i<k) :
   z^i∈yb z k:=by
 induction k with
 | zero => omega
 | succ k ih =>
   by_cases eqn:i=k
   · subst i; exact (le_sup_right:zmultiples (z^k)≤yb z (k+1)) (mem_zmultiples _)
   · exact (lF:yb z k≤yb z (k+1)) (ih (by omega))
lemma xhh {K:Type*} [Fe K] (z:K) (Q:Po ℤ)
   (root:Q.eval₂ (cR K) z=0) (k:ℕ) :
   (yb z Q.natDegree).relIndex (yb z (Q.natDegree+k)) ∣
       Q.leadingCoeff.natAbs^k:=by
 have step (j:ℕ):(yb z (Q.natDegree+j)).relIndex (yb z
     (Q.natDegree+j+1))∣Q.leadingCoeff.natAbs:=by
   apply xff
   let L:=yb z (Q.natDegree+j)
   have sumMem:∑ i∈ra Q.natDegree,(Q.coeff i:K)*z^(i+j)∈L:=by
     apply L.sum_mem
     intro i hi
     rw [← zs]
     exact L.zsmul_mem (kd z (Nat.add_lt_add_right (mr.mp hi) j)) _
   apply L.neg_mem sumMem |> Eq.mpr ?_
   congr 1
   rw [zs,← ej (show
     (Q.leadingCoeff:K)*z^(Q.natDegree+j)+(∑ i∈ra Q.natDegree,(Q.coeff i:K)*z^(i+j))=0 by
       rw [eval₂_eq_sum_range,sB] at root
       simp only [cZ] at root
       simp_rw [pa,← m1,← sV]
       rw [← a6,a9]
       simpa only [P8,root,Ml] using cA (fun w:K => w*z^j) root)]
 induction k with
 | zero => simp
 | succ k ih =>
   have inc:∀ j,yb z Q.natDegree≤yb z (Q.natDegree+j):=by
     intro j; induction j with
     | zero => simp
     | succ j ih => exact ih.trans lF
   rw [Nat.add_succ,pc,← relIndex_mul_relIndex _ _ _ (inc k) (show yb z
       (Q.natDegree+k)≤yb z (Q.natDegree+k+1) from lF)]
   exact Nat.mul_dvd_mul ih (step k)
lemma xcz {K:Type*} [Fe K] (z:K) (k d:ℕ) :
   ∀ x∈yb z d,z^k*x∈yb z (d+k):=by
 induction d with
 | zero => simp [yb]
 | succ d ih =>
   intro x hx
   obtain ⟨a,ha,b,hb,rfl⟩:=Ar.mp hx
   obtain ⟨e,rfl⟩:=AddSubgroup.mem_zmultiples_iff.mp hb
   have inc:yb z (d+k)≤yb z (d+1+k):=by
     rw [show d+1+k=(d+k)+1 by omega]; exact lF
   rw [mA,show z^k*(e • z^d)=e • z^(k+d) by simp only [zs,pa]; ring]
   exact Ad (inc (ih _ ha)) (zsmul_mem (kd z (by omega:k+d<d+1+k)) _)
def y7 {K:Type*} [Fe K] (L:Au K) (x:K) :=
 L ⊔ L.map (AM x)
lemma xc3 {K:Type*} [Fe K] (z:K) (Q:Po ℤ)
   (hQ:Q≠0) (root:Q.eval₂ (cR K) z=0) (L:Au K)
   (hL:L≤yb z Q.natDegree) (hi:L.relIndex (yb z Q.natDegree)≠0)
   (k:ℕ) :
   L.relIndex (y7 L (z^k))≤L.relIndex (yb z
       Q.natDegree)*Q.leadingCoeff.natAbs^k:=by
 let A:=yb z Q.natDegree
 let B:=yb z (Q.natDegree+k)
 have ab:A≤B:=by
   dsimp [A,B]; induction k with
   | zero => simp
   | succ k ih => exact ih.trans lF
 have contain:y7 L (z^k)≤B:=by
   refine sup_le (hL.trans ab) ?_
   rintro _ ⟨a,ha,rfl⟩
   exact xcz z k _ a (hL ha)
 have dv:=xhh z Q root k
 have pos:0<Q.leadingCoeff.natAbs^k:=p5 (nD.mpr (Pg.mpr
     hQ)) _
 have nz:A.relIndex B≠0:=fun zero => pos.ne' (zero_dvd_iff.mp (zero ▸ dv))
 have eqn:=relIndex_mul_relIndex L A B hL ab
 have total:=(mz hi nz:L.relIndex A*A.relIndex B≠0)
 rw [eqn] at total
 exact (relIndex_le_of_le_right contain total).trans (eqn ▸ mD _
     (Nat.le_of_dvd pos dv))
lemma xak {K:Type*} [Fe K] (z:K) (Q:Po ℤ)
   (hQ:Q≠0) (root:Q.eval₂ (cR K) z=0) (L:Au K)
   (hL:L≤yb z Q.natDegree) (hi:L.relIndex (yb z Q.natDegree)≠0)
   (v:ℝ) (hpow:∀ k:ℕ,v^k≤L.relIndex (y7 L (z^k))) :
   v≤Q.leadingCoeff.natAbs:=by
 by_contra! hv
 have cpos:(0:ℝ)<Q.leadingCoeff.natAbs:=by
   exact_mod_cast nD.mpr (Pg.mpr hQ)
 obtain ⟨k,hk⟩:=pow_unbounded_of_one_lt (L.relIndex (yb z Q.natDegree):ℝ)
     ((one_lt_div cpos).mpr hv)
 rw [dw,lq (p5 cpos k)] at hk
 have up:=xc3 z Q hQ root L hL hi k
 exact hk.not_ge ((hpow k).trans (by exact_mod_cast up))
end G0
end
section
namespace G0
open _root_.C1.H3.G0
open NumberField Finset AddSubgroup
variable {K:Type*} [Fe K] [Nb K]
def kr (K:Type*) [Fe K] [Nb K]:Au K :=
 (Al (𝓞 K) K).toAddMonoidHom.range
def q7 (x:K):ℝ:=∏ᶠ v:Nu K,Ma 1 (v x)
private lemma xg1 (x:K) :
   Hs (fun v:Nu K => Ma 1 (v x)):=by
 by_cases hx:x=0
 · simp [hx,Function.hasFiniteMulSupport_one]
 apply (Nl hx).subset
 intro v hv
 simp only [bQ] at hv ⊢
 exact fun h => hv (by rw [h,max_self])
lemma xkk (x:K) (k:ℕ):q7 (x^k)=q7 x^k:=by
 unfold q7
 rw [fw (xg1 x)]
 apply finprod_congr
 intro v
 rw [m3]
 rcases le_total (v x) 1 with h|h
 · rw [mW h,ow,mW (pF (show 0≤v x from No v.val _) h)]
 · rw [mH h,mH (oo h)]
private lemma xf5 (x:K) (m:ℕ) (hm:0< m)
   (a:𝓞 K) (ha:(m:K)*x=a) :
   let J:=Ia ({(m:𝓞 K)}:Se (𝓞 K))
   let I:=Ia ({(m:𝓞 K),a}:Se (𝓞 K))
   I.absNorm*q7 x=(J.absNorm:ℝ):=by
 intro J I
 let pair:Fi 2→𝓞 K:=![m,a]
 have pairnz:pair≠0:=by
   intro eq; have h:=cF eq 0; exact (cz.mpr hm.ne':(m:𝓞 K)≠0) h
 have eqp:=Na pairnz
 have pp:rg pair={(m:𝓞 K),a}:=by ext z; simp [pair,eq_comm,or_comm]
 rw [pp] at eqp
 have loc (v:Nu K):(⨆ i,v ((pair i:𝓞 K):K))=v (m:K)*Ma 1 (v x):=by
   have H:(⨆ i,v ((pair i:𝓞 K):K))=Ma (v (m:K)) (v (a:K)):=by
     apply lS
     · apply cS; intro i; fin_cases i <;> simp [pair]
     · apply mL
       · exact Fl (f:=fun i => v ((pair i:𝓞 K):K)) 0 (by simp [pair])
       · exact Fl (f:=fun i => v ((pair i:𝓞 K):K)) 1 (by simp [pair])
   rw [H,← ha,ma,aX _ _ (show 0≤v (m:K) from No v.val _),m5]
 have mf:=Nl (cz.mpr hm.ne':(m:K)≠0)
 simp_rw [loc] at eqp
 rw [fm mf (xg1 x)] at eqp
 let one:Un→𝓞 K:=fun _ => m
 have onenz:one≠0:=by intro eq; exact (cz.mpr hm.ne':(m:𝓞 K)≠0) (cF
     eq ())
 have eq1:=Na onenz
 have op:rg one={(m:𝓞 K)}:=Set.range_const
 rw [op] at eq1
 have loc1 (v:Nu K):(⨆ i,v ((one i:𝓞 K):K))=v (m:K):=by simp [one]
 simp_rw [loc1] at eq1
 change (I.absNorm:ℝ)*((∏ᶠ v:Nu K,v (m:K))*q7 x)=1 at eqp
 change (J.absNorm:ℝ)*(∏ᶠ v:Nu K,v (m:K))=1 at eq1
 have nz:(∏ᶠ v:Nu K,v (m:K))≠0:=fun h => by simp [h] at eq1
 exact mQ nz (by linear_combination eqp-eq1)
lemma xdr (x:K) :
   q7 x=((kr K).relIndex (y7 (kr K) x):ℝ)
       := by
 obtain ⟨m,hm,a,ha,hN⟩ :=
   NumberField.exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
 let J:=Ia ({(m:𝓞 K)}:Se (𝓞 K))
 let I:=Ia ({(m:𝓞 K),a}:Se (𝓞 K))
 let O:=kr K
 let T:=y7 O x
 let f:𝓞 K →+ K:=(AM (m:K)⁻¹).comp (Al (𝓞 K) K).toAddMonoidHom
 have mn:(m:K)≠0:=cz.mpr hm
 have app (e:𝓞 K):f e=(m:K)⁻¹*(e:K):=rf
 have inj:Ij f:=by
   intro a b eq; apply Sb; exact aB (inv_ne_zero mn) eq
 have mapJ:J.toAddSubgroup.map f = O:=by
   ext y; constructor
   · rintro ⟨e,he,rfl⟩
     obtain ⟨s,rfl⟩:=I4.mp (show e∈J from he)
     refine ⟨s,?_⟩
     rw [app]; change (s:K)=_; push_cast; field_simp
   · rintro ⟨s,rfl⟩
     refine ⟨s*m,I4.mpr ⟨s,rf⟩,?_⟩
     rw [app]; change _=(s:K); push_cast; field_simp
 have ha':(m:K)*x=(a:K):=ha
 have mapI:I.toAddSubgroup.map f=T:=by
   ext y; constructor
   · rintro ⟨e,he,rfl⟩
     obtain ⟨s,t,rfl⟩:=I3.mp (show e∈I from he)
     refine Ar.mpr ⟨(s:K),⟨s,rf⟩,x*(t:K),⟨(t:K),⟨t,rf⟩,rf⟩,?_⟩
     rw [app]; push_cast; field_simp; linear_combination (t:K)*ha'
   · intro hy
     obtain ⟨_,⟨s,rfl⟩,_,⟨_,⟨t,rfl⟩,rfl⟩,rfl⟩:=Ar.mp (show y∈O ⊔ _ from hy)
     refine ⟨s*m+t*a,I3.mpr ⟨s,t,rf⟩,?_⟩
     rw [app]; change _=(s:K)+x*(t:K); push_cast; field_simp; linear_combination -(t:K)*ha'
 have ij:J≤I:=Ideal.span_mono (by simp)
 have idx:=AddSubgroup.relIndex_mul_index (show J.toAddSubgroup≤I.toAddSubgroup from ij)
 rw [← Il,← Il] at idx
 have eqn:=xf5 x m (pz hm) a ha
 change (I.absNorm:ℝ)*q7 x=(J.absNorm:ℝ) at eqn
 have hI:(I.absNorm:ℝ)≠0:=by
   change (↑((Ia {(m:𝓞 K),a}).absNorm):ℝ)≠0
   rw [hN]; positivity
 have rel:O.relIndex T=J.toAddSubgroup.relIndex I.toAddSubgroup:=by
   rw [← mapJ,← mapI,Ap _ _ inj]
 change q7 x=(O.relIndex T:ℝ)
 rw [rel]; apply aB hI
 rw [eqn,mc,← c7,idx]
end G0
end
section
namespace G0
open _root_.C1.H3.G0
open Module Finset Polynomial NumberField AddSubgroup
def y5 {K ι:Type*} [Fe K] [Ag ℚ K] (b:Md ι ℚ K):Au K :=
 (Su ℤ (rg b)).toAddSubgroup
lemma xcc {K ι κ:Type*} [Fe K] [Ag ℚ K] [Ft ι] [Ft κ]
   (b:Md ι ℚ K) (c:Md κ ℚ K) :
   ∃ n:ℕ,n≠0∧(y5 b).map (nA n)≤y5 c:=by
 classical
 let:=Ff ι
 let:=Ff κ
 classical
 let coeff (ij:ι × κ):=c.repr (b ij.1) ij.2
 let n:=∏ ij,(coeff ij).den
 refine ⟨n,pN.mpr (fun ij _ => (coeff ij).den_ne_zero),?_⟩
 have gen (i:ι):n • b i∈y5 c:=by
   have hx:n • b i=∑ j,(n • (coeff (i,j))) • c j:=by
          conv_lhs => rw [← c.sum_repr (b i)]
          simp only [bH,smul_assoc,coeff]
   rw [hx]
   apply AddSubgroup.sum_mem
   intro j _
   let a:=coeff (i,j)
   obtain ⟨k,hk⟩:a.den∣n:=Finset.dvd_prod_of_mem _ (mK (i,j))
   have eqn:n • a=((k:ℤ)*a.num:ℤ):=by
     change (n:ℚ)*a=_
     have iden:=(d3 (cz.mpr a.den_ne_zero:(a.den:ℚ)≠0)).mp
         a.num_div_den
     rw [hk,c7,cK,cT,iden]
     ring
   change (n • a) • c j∈_
   rw [eqn,Int.cast_smul_eq_zsmul ℚ]
   exact (y5 c).zsmul_mem (Sm (dI j)) _
 rintro _ ⟨x,hx,rfl⟩
 let I:=Su ℤ (rg b)
 have xb:(x:K)=∑ i,((b.restrictScalars ℤ).repr (⟨x,hx⟩:I) i) • b i:=by
   simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Basis.restrictScalars_apply] using
     (cA Subtype.val ((b.restrictScalars ℤ).sum_repr (⟨x,hx⟩:I))).symm
 change n • x∈_
 nth_rw 1 [xb]
 rw [bH]
 exact (y5 c).sum_mem (fun i _ => by
   rw [smul_comm]; exact (y5 c).zsmul_mem (gen i) _)
lemma xd2 {K ι κ:Type*} [Fe K] [Ag ℚ K] [Ft ι] [Ft κ]
   (b:Md ι ℚ K) (c:Md κ ℚ K) :
   ∃ n:ℕ,n≠0∧(y5 b).map (nA n)≤y5 c ∧
     ((y5 b).map (nA n)).relIndex (y5 c)≠0:=by
 classical
 let:=Ff ι
 let:=Ff κ
 obtain ⟨n,hn,inc⟩:=xcc b c
 obtain ⟨m,hm,rev⟩:=xcc c b
 refine ⟨n,hn,inc,?_⟩
 have sub:(y5 c).map (nA (n*m)) ≤
     (y5 b).map (nA n):=by
   rintro _ ⟨x,hx,rfl⟩
   refine ⟨m • x,rev ⟨x,hx,rf⟩,?_⟩
   exact (mul_smul n m x).symm
 let S:=Su ℤ (rg c)
 let:M0 ℤ S:=Module.Free.of_basis (c.restrictScalars ℤ)
 let:MF ℤ S:=Module.Finite.of_basis (c.restrictScalars ℤ)
 let:M0 ℤ (y5 c).toIntSubmodule:=‹M0 ℤ S›
 let:MF ℤ (y5 c).toIntSubmodule:=‹MF ℤ S›
 have dv:=AddSubgroup.relIndex_dvd_of_le_left (y5 c) sub
 rw [AddSubgroup.relIndex_map_nsmul] at dv
 intro zero
 rw [zero,zero_dvd_iff] at dv
 exact (pe _ (mz hn hm)) dv
lemma xe9 (K:Type*) [Fe K] [Nb K] :
   y5 (integralBasis K)=kr K:=by
 ext x
 exact mem_span_integralBasis K
lemma xgv {K:Type*} [Fe K] [Ag ℚ K] (pb:PK ℚ K) :
   y5 pb.basis=yb pb.gen pb.dim:=by
 apply lS
 · change (Su ℤ (rg pb.basis)).toAddSubgroup≤_
   apply (show Su ℤ (rg pb.basis)≤(yb pb.gen
       pb.dim).toIntSubmodule from ?_)
   apply So.mpr
   rintro _ ⟨i,rfl⟩
   rw [pb.basis_eq_pow]
   exact kd pb.gen i.isLt
 · suffices ∀ k≤pb.dim,yb pb.gen k≤y5 pb.basis from this _ lr
   intro k
   induction k with
   | zero => simp [yb]
   | succ k ih =>
     intro hk
     apply sup_le (ih (by omega))
     exact zmultiples_le.mpr (by
       rw [← pb.basis_eq_pow ⟨k,by omega⟩]
       exact Sm (dI _))
lemma w6 {K:Type*} [Fe K] [Nb K]
   (pb:PK ℚ K) (Q:Po ℤ) (hQ:Q≠0)
   (hd:pb.dim=Q.natDegree) (root:Q.eval₂ (cR K) pb.gen=0) :
   q7 pb.gen≤Q.leadingCoeff.natAbs:=by
 obtain ⟨n,hn,inc,idx⟩:=xd2 (integralBasis K) pb.basis
 rw [xe9,xgv,hd] at inc idx
 apply xak pb.gen Q hQ root _ inc idx
 intro k
 rw [← xkk,xdr]
 let f:=nA (α:=K) n
 let O:=kr K
 let x:=pb.gen^k
 have comm:(y7 O x).map f=y7 (O.map f) x:=by
   unfold y7
   rw [AddSubgroup.map_sup,Ao,Ao]
   congr 2
   ext t
   exact map_nsmul (AM x) n t |>.symm
 have inj:=AddSubgroup.nsmulAddMonoidHom_injective_of_isTorsionFree (M:=K) hn
 exact le_of_eq (by
   change (O.relIndex (y7 O x):ℝ)=((O.map f).relIndex (y7
       (O.map f) x):ℝ)
   rw [← comm,Ap _ _ inj])
end G0
end
section
namespace G0
open _root_.C1.H3.G0
open NumberField Finset Polynomial Module
open scoped IntermediateField
private lemma xof {K:Type*} [Fe K] [Nb K] (pb:PK ℚ K) :
   ∏ w:Nm K,(Ma 1 (w pb.gen))^w.mult =
     ((minpoly ℚ pb.gen).map (Al ℚ ℂ)).mahlerMeasure:=by
 classical
 let x:=pb.gen
 have emb:∏ w:Nm K,(Ma 1 (w x))^w.mult =
     ∏ φ:K →ₐ[ℚ] ℂ,Ma 1 ‖φ x‖:=by
   rw [← Fq (RingHom.equivRatAlgHom K ℂ) (fun f => Ma 1 ‖f x‖)
     (fun φ => Ma 1 ‖φ x‖) fun _ => by simp [RingHom.equivRatAlgHom_apply]]
   rw [← Finset.prod_fiberwise ui Nf (fun φ => Ma 1 ‖φ x‖)]
   have h (w:Nm K) (φ) (hφ:φ∈({φ | Nf φ=w}:Fn _)) :
       Ma 1 ‖φ x‖=Ma 1 (w x):=by rw [← (mi.mp hφ).2,InfinitePlace.apply]
   simp_rw [pj rf (h _),p7,InfinitePlace.card_filter_mk_eq]
 rw [emb,b6]
 rw [((minpoly.monic pb.isIntegral_gen).map _).leadingCoeff,norm_one,oe]
 rw [Fq pb.liftEquiv' (fun σ:K →ₐ[ℚ] ℂ => Ma 1 ‖σ x‖)
     (fun y => Ma 1 ‖(y:ℂ)‖) (fun _ => rf)]
 rw [Finset.prod_mem_multiset,Finset.prod_eq_multiset_prod,Multiset.toFinset_val,
     Multiset.dedup_eq_self.mpr]
 · exact nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable ℚ pb.gen))
 · intro _; rfl
private lemma xgg {K:Type*} [Fe K] [Nb K] (x:K) :
   zv (fun _:Un => x) =
     (∏ w:Nm K,(Ma 1 (w x))^w.mult)*q7 x:=by
 classical
 have hi (v:As K ℝ) :
     (⨆ i,v (xt (fun _:Un => x) i))=Ma 1 (v x):=by
   apply lS
   · apply cS
     intro i
     cases i <;> simp [xt]
   · exact mL (yd v _) (yq v (fun _:Un => x) ())
 rw [zv,NH (xcu _)]
 change _=_*(∏ᶠ v:Nu K,Ma 1 (v x))
 congr 1
 · apply pj rf
   intro w _
   rw [show (⨆ i,w (xt (fun _:Un => x) i))=Ma 1 (w x) from hi w.val]
 · apply finprod_congr
   intro v
   exact hi v.val
lemma xe3:xbp:=by
 intro Q z hQ hd root
 have comp (F:Type) [Fe F] [Ag ℚ F] :
     (Al ℚ F).comp (cR ℚ)=cR F:=Ss _ _
 let R:=Q.map (cR ℚ)
 have hir:Ir R:=(dK
     (hQ.isPrimitive hd.ne')).mp hQ
 have rz:Pa z R=0:=by
   change Q.eval₂ _ z=0 at root
   rw [aeval_def,show R=Q.map (cR ℚ) from rf,eval₂_map,comp ℂ]
   exact root
 have hz:IsIntegral ℚ z:=(isAlgebraic_iff_isIntegral.mp ⟨R,hir.ne_zero,rz⟩)
 let F:=ℚ⟮z⟯
 let pb:PK ℚ F:=IntermediateField.adjoin.powerBasis hz
 let:FD ℚ F:=pb.finite
 let:Nb F:=NumberField.of_module_finite ℚ F
 have vz:(pb.gen:ℂ)=z:=rf
 have ru:R.aeval pb.gen=0:=by
   apply (Al F ℂ).injective
   simpa [← aeval_algebraMap_apply,vz] using rz
 have fac:=minpoly.Irreducible.eq_minpoly hir ru
 have dr:R.natDegree=Q.natDegree:=Q.natDegree_map_eq_of_injective (cE (α
     := ℚ))
 have dc:pb.dim=Q.natDegree:=by
   rw [← dr]
   conv_rhs => rw [fac,natDegree_C_mul (Pg.mpr hir.ne_zero)]
   exact pb.natDegree_minpoly.symm
 refine ⟨F,inferInstance,pb.gen,vz,(pb.finrank.trans dc).le,?_⟩
 rw [← dc,← pb.finrank,← vt,vd]
 apply l5 (vy _)
 have qr:Q.eval₂ (cR F) pb.gen=0:=by
   rw [aeval_def,show R=Q.map (cR ℚ) from rf,eval₂_map,comp F] at ru
   exact ru
 have up:=w6 pb Q hQ.ne_zero dc qr
 rw [xgg,xof pb]
 have cfac:=cA (Polynomial.map (Al ℚ ℂ)) fac
 have cf:Q.map (cR ℂ)=Pl (Q.leadingCoeff:ℂ)*(minpoly ℚ pb.gen).map
     (Al ℚ ℂ):=by
   change (Q.map (cR ℚ)).map (Al ℚ ℂ) =
     (Pl (Q.map (cR ℚ)).leadingCoeff*minpoly ℚ pb.gen).map (Al ℚ ℂ) at cfac
   rw [Pp,comp ℂ,PZ,Polynomial.map_C,
     PU (cE (α:=ℚ))] at cfac
   simpa only [cZ,mO] using cfac
 rw [cf,pM,mahlerMeasure_const,mc]
 apply mg _ (mahlerMeasure_nonneg _)
 simpa [nt,Int.natCast_natAbs] using up
end G0
end
open G0
lemma xo8:(let y:=Ga (1/4)
 let x:ℂ:=↑(s0 (2*p0)/y)
 ∀ (F:It ℚ ℂ) [Nb F] (a:Fi 2→F) (d:ℕ) (H:ℝ),
   Mo ℚ F≤d→d≤1000000000000→1000000≤H →
   He (Ot (1:F) a)/(Mo ℚ F:ℝ)≤H →
   ep (-(65000455000*d*H))≤Ma ‖(a 0:ℂ) - x^3*y‖ ‖(a 1:ℂ) - 2*x^4‖)→(∀ (p:ℤ) (q:ℕ),0<q →
   let h:=l0 (Ma |(p:ℝ)| (q:ℝ))
   1000000≤h→ep (-(2665019655000000000000001:ℝ)*h)< |(p:ℝ)/q - Ga (1/4)|):=by
 intro pair p q pos hgt high
 have sep:wi 1000000000000 Bt wl (Ga (1/4)) 65000455000:=pair
 have h:=xat 1000000000000 Bt wl (Ga (1/4))
   10000000000000 65000455000 (by norm_num) xe3 sep
 apply xhu 1000000000000 65000455000 65001455000 4 10000000000000 _ _ _ _ _ Bt
   (by decide) (by norm_num) (by norm_num) high (by norm_num) (by norm_num) (by norm_num)
   (by norm_num) (by norm_num) (by norm_num) xc1.1.1 xc1.1.2
   xc1.2.le (xo7 wl) (h p q pos high)
lemma solution:C2.H4:=xo8
end
end H4
end H3
end C1
theorem OMA.solution : type_of% @Constant7b.c7b_upper_bound_improved :=
 C2.main C1.solution C1.H2.solution C1.H3.solution C1.H3.H4.solution

/-
本步证明两个周期格的 Weierstrass 不变量与扭点值，进而得到格点平移
公式和 sigma 函数的统一增长界。周期采用完整周期。

改编自 Prajay Basu, github.com/prajaybasu/gamma-measure, 8ffad043。
适配 Lean 4.33.1 并重新选取估计常数。
Gamma irrationality measures
Copyright (c) 2026 Prajay Basu

Original contributions are supplied under the MIT License in LICENSE.
The following adaptations retain the Apache License, Version 2.0. Its
full text is included in Constant7b.c7b_upper_bound.R2.H1.lean.

Shawn Krisman and contributors, telaviv/waldschmidt-subgroup-theorem
https://github.com/telaviv/waldschmidt-subgroup-theorem
Revision e116a28c34810a802868965d00d2ae986fa627e7
The files under lean/LSG/ and the adaptations in GammaCMPeriods.lean
and GammaAnalyticRows.lean use this work. Changes include module and
Mathlib API updates and normalization to full periods.

Bastiaan J Braams, lean-DLMF
https://github.com/bjbraams/lean-DLMF
Revision 1585f72ef686b908561923261945614cd174d852
GammaHexIntegral.lean, GammaHexLattice.lean and GammaHexPeriod.lean
adapt the equianharmonic period calculation to the full-period API.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

MIT License

Copyright (c) 2026 Prajay Basu

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

