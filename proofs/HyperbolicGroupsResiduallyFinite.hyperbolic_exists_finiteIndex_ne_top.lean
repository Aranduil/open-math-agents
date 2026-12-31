import FormalConjectures.Other.HyperbolicGroupsResiduallyFinite
import Mathlib
open _root_ renaming AddCommGroup->Ad,AddCommMonoid->AC,Bool->Bo,CategoryTheory.Category.assoc->Co,
 CategoryTheory.End.of->Ct,CategoryTheory.Functor.map_comp->Cy,CategoryTheory.Functor.map_id->CT,
 CategoryTheory.Groupoid.inv->Ca,CategoryTheory.Groupoid.inv_eq_inv->Cg,
 CategoryTheory.Quotient->CQ,CategoryTheory.Quotient.functor->Ce,CategoryTheory.Quotient.lift->Ch,
 CategoryTheory.Quotient.sound->Cr,Classical.decEq->Cl,Classical.propDecidable->Cs,CommGroup->Cm,
 DecidableEq->De,Disjoint->Di,Equiv.Perm->Ei,Equiv.Perm.SameCycle.refl->Ee,
 Equiv.Perm.SameCycle.setoid->EP,Equiv.Perm.mul_apply->Eu,Equiv.Perm.one_apply->Er,
 Equiv.Perm.sameCycle_apply_right->Em,Equiv.Perm.sameCycle_pow_right->Eh,
 Equiv.Perm.sameCycle_subtypePerm->Eb,Equiv.Perm.subtypePerm_mul->eP,Equiv.addRight->ER,
 Equiv.ext->Ex,Equiv.mul_swap_eq_swap_mul->el,Equiv.ofBijective->Eo,Equiv.prodCongr->Ed,
 Equiv.refl->eu,Equiv.sigmaFiberEquiv->Eg,Equiv.sigmaFiberEquiv_apply->EE,
 Equiv.subtypeEquivRight->Et,Equiv.subtypeQuotientEquivQuotientSubtype->En,Equiv.sumCompl->EC,
 Equiv.sumCompl_apply_inl->eC,Equiv.sumCompl_apply_inr->ey,Equiv.sum_comp->ec,Equiv.swap->Ev,
 Equiv.swap_apply_def->Ew,Equiv.swap_apply_left->Ep,Equiv.swap_apply_of_ne_of_ne->Es,
 Equiv.swap_apply_right->El,Equiv.swap_apply_self->Ey,Equiv.swap_mul_self->Ea,Equiv.swap_self->Ef,
 EuclideanSpace->Ec,Fact->Fa,False->fl,False.elim->fa,Field->Fl,Fin->Fi,Fin.elim0->Fm,Fin.ext->Fe,
 Fin.ext_iff->Fx,Fin.ofNat->Ff,Fin.sum_univ_eq_sum_range->F3,Fin.sum_univ_succ->Fc,Fin.val_add->fv,
 Fin.val_ne_of_ne->fo,Fin.val_sub->Fv,Fin.val_succ->fu,Fin.val_zero->Fz,Finite->F0,Finset->Fs,
 Finsupp.domLCongr->FL,Finsupp.lhom_ext->Fh,Finsupp.linearCombination->FC,
 Finsupp.linearCombination_single->fC,Finsupp.single->Fu,Fintype->Fn,Fintype.card->Ft,
 Fintype.card_coe->ft,Fintype.card_congr->Fp,Fintype.card_fin->Fy,Fintype.card_fun->Fd,
 Fintype.card_pos->F4,Fintype.card_subtype->Fr,Fintype.card_subtype_compl->Fb,
 Fintype.card_subtype_le->fc,Fintype.card_sum->F6,Fintype.card_unique->F5,
 Fintype.equivFinOfCardEq->FF,Fintype.equivOfCardEq->FO,Fintype.expect_const->fx,
 Fintype.expect_eq_sum_div_card->Fq,Fintype.ofFinite->Fo,Fintype.prod_of_injective->Fj,
 Fintype.sum_eq_add_sum_subtype_ne->fb,Fintype.sum_equiv->fq,Fintype.sum_prod_type->fy,
 Fintype.sum_sigma->Fg,Fintype.sum_sum_type->fm,FreeGroup->fe,FreeGroup.lift_apply_of->fG,
 Function.Embedding.coeFn_mk->FE,Function.IsPeriodicPt.minimalPeriod_le->FI,Group->Gr,
 Group.Generators->Go,Group.Generators.wordProd_cons->Gp,Group.Generators.wordProd_nil->GG,
 Group.IsHyperbolic->Gu,Group.IsHyperbolic.exists_isHyperbolicWith->GI,Group.ResiduallyFinite->GR,
 Iff.rfl->If,IsCyclic.commGroup->IC,IsEmpty->IE,LinearEquiv.apply_symm_apply->aq,
 LinearEquiv.coe_coe->lq,LinearIndependent->lI,LinearMap.comp_apply->av,LinearMap.congr_fun->LM,
 LinearMap.sum_apply->lM,List->Li,List.Disjoint->LD,List.Nodup.getElem_inj_iff->lN,
 List.Nodup.of_map->LN,List.append_assoc->Ld,List.append_nil->ln,List.append_of_mem->LW,
 List.exists_mem_of_ne_nil->lx,List.ext_getElem->Lx,List.formPerm_apply_getLast->lL,
 List.formPerm_apply_lt_getElem->LP,List.formPerm_apply_mem_ne_self_iff->aA,
 List.formPerm_apply_mem_of_mem->Ly,List.formPerm_apply_of_notMem->lP,List.formPerm_cons_cons->LQ,
 List.getElem_append_left->L6,List.getElem_append_right->L7,List.getElem_cons_succ->Lu,
 List.getElem_cons_zero->lz,List.getElem_drop->af,List.getElem_map->L4,List.getElem_mem->lE,
 List.getElem_ofFn->Lg,List.getElem_of_mem->Lj,List.getElem_pmap->ll,List.getElem_reverse->LX,
 List.getElem_rotate->LA,List.isChain_cons_cons->LR,List.isChain_nil->ax,
 List.isChain_singleton->lC,List.length_append->L5,List.length_cons->Ln,List.length_drop->Lz,
 List.length_map->Lh,List.length_ofFn->Ll,List.length_pmap->lh,List.length_pos_of_ne_nil->L9,
 List.length_reverse->LH,List.length_rotate->LB,List.map->LK,List.map_append->La,List.map_cons->Lo,
 List.map_eq_nil_iff->LY,List.map_map->la,List.map_ofFn->lF,List.map_pmap->Lb,List.map_reverse->lv,
 List.map_rotate->ay,List.map_singleton->LZ,List.mem_append->L2,List.mem_append_left->LC,
 List.mem_append_right->LG,List.mem_cons->Lc,List.mem_cons_of_mem->Lf,List.mem_map->Lm,
 List.mem_map_of_mem->lf,List.mem_reverse->Lv,List.mem_rotate->L0,List.mem_toFinset->aw,
 List.nodup_cons->L3,List.not_mem_nil->LI,List.ofFn->Lt,List.ofFn_succ->LF,List.pmap_eq_map->LU,
 List.prod_append->ld,List.prod_cons->Lr,List.prod_inv_reverse->ak,List.prod_singleton->Lw,
 List.rotate_append_length_eq->Lq,List.rotate_cons_succ->LO,List.singleton_append->LJ,
 List.sum_append->L8,List.sum_cons->L1,List.take_of_length_le->ag,List.take_succ_cons->Lk,
 List.take_succ_eq_append_getElem->lk,List.take_zero->LV,List.toFinset_card_of_nodup->LL,
 Matrix->Ma,Matrix.blockDiagonal'->Mb,Matrix.det_mul->Me,Matrix.mul_apply->Mi,Matrix.of->Mt,
 Matrix.of_apply->Mr,Matrix.permMatrixHom->Mm,Matrix.rank_mul_le_left->Mk,
 Matrix.rank_submatrix_le->M0,Matrix.submatrix_map->Ms,Matrix.sum_apply->Mx,Matrix.trace_sum->Mc,
 Module->Md,Monoid.CoprodI.Word->MC,Monoid.CoprodI.induction_on->Mp,Monoid.CoprodI.of->Mo,
 MonoidAlgebra->Mn,MulAction.toPermHom->MA,MulOpposite.op->Mu,MulOpposite.unop->MO,
 MulOpposite.unop_injective->Ml,NeZero->NZ,Nonempty->No,Nontrivial->Nn,Not->Nt,Or.inl->On,
 Or.inr->Oi,Polynomial->Po,Polynomial.C->Pl,Polynomial.eval_mul->Pn,
 Polynomial.natDegree_prod_le->Py,PresentedGroup.of->Ps,PresentedGroup.one_of_mem->Pe,
 Projectivization->Pr,Projectivization.mk->Pj,Projectivization.mk_eq_mk_iff'->Pc,
 Quiver.FreeGroupoid.of->Qr,Quiver.FreeGroupoid.redStep->QF,Quiver.Hom.toPosPath->QH,
 Quiver.Path->Qv,Quiver.Path.reverse->QP,Quiver.Symmetrify->Qi,Quiver.reverse->Qs,
 Quiver.symmetrifyQuiver->Qy,Quotient->Qu,Quotient.congr->Qc,Quotient.exact->Qe,
 Quotient.exists_rep->Qx,Quotient.inductionOn->Qd,Quotient.lift->Ql,Quotient.mk->Qo,
 Quotient.mk_surjective->Qm,Quotient.out_eq->Qq,Quotient.sound->Qt,QuotientGroup.eq_one_iff->QG,
 QuotientGroup.mk'->Qn,QuotientGroup.rightRel->Qp,QuotientGroup.rightRel_apply->Qg,
 Relation.EqvGen->Rl,Rep.applyAsHom->Rp,Rep.leftRegular->Rf,Representation.leftRegular->Re,
 RingHom.map_det->Ri,Semiring->Sn,Set->Se,Setoid->St,Setoid.ker->S0,Setoid.sup_def->SF,
 SimpleGraph->Sm,SimpleGraph.Adj.reachable->S8,SimpleGraph.Connected.mk->S9,
 SimpleGraph.Embedding.sumInl->SE,SimpleGraph.Reachable.refl->Sa,
 SimpleGraph.Walk.getVert_cons_succ->sV,SimpleGraph.Walk.getVert_copy->Sk,
 SimpleGraph.Walk.getVert_length->Sz,SimpleGraph.Walk.getVert_map->Sw,
 SimpleGraph.Walk.getVert_zero->SV,SimpleGraph.Walk.length_cons->Sh,
 SimpleGraph.Walk.length_copy->Sl,SimpleGraph.Walk.length_map->SG,
 SimpleGraph.Walk.length_reverse->Sv,SimpleGraph.Walk.start_mem_support->sW,
 SimpleGraph.Walk.support_reverse->sG,SimpleGraph.Walk.take_length->Sx,SimpleGraph.dist_comm->Sp,
 SimpleGraph.dist_eq_one_iff_adj->Sq,SimpleGraph.dist_self->Sd,SimpleGraph.mulCayley->Si,
 SimpleGraph.mulCayley_adj'->SC,SimpleGraph.sum_adj_inl->Sf,Subgroup->Sg,Subgroup.closure->Sr,
 Subgroup.closure_induction->Sc,Subgroup.inv_mem->S7,Subgroup.mul_mem->S3,Subgroup.one_mem->S4,
 Subgroup.subset_closure->S5,Subgroup.subset_normalClosure->S2,Subgroup.zpowers->So,
 Submodule.span->S6,Subsingleton->si,Subsingleton.elim->Ss,Subtype.ext->Su,Subtype.fintype->SD,
 Subtype.val->Sb,Subtype.val_injective->Sy,True.intro->Tr,WithLp.toLp->Wi,ZMod->ZM,ZMod.card->Zo,
 ZMod.val_natCast_of_lt->Zd,abs_add_le->a0,abs_mul->au,abs_nonneg->an,abs_sub_comm->a2,absurd->ab,
 add_comm->a7,add_le_add->a3,add_left_cancel->al,add_right_cancel->ai,add_zero->ar,cond->c6,
 congrArg->cn,congrArg₂->cA,div_eq_mul_inv->dv,div_le_div_iff₀->de,eq_inv_mul_iff_mul_eq->en,
 eq_inv_of_mul_eq_one_left->eo,exists_eq_right->et,finRotate->fi,finRotate_apply->fR,if_neg->ie,
 if_pos->ip,inferInstance->ir,inv_mul_cancel->iv,inv_mul_cancel_right->ic,inv_mul_cancel₀->i1,
 inv_mul_eq_iff_eq_mul->iq,inv_one->i0,ite_false->ia,ite_true->iu,le_antisymm->ly,le_max_left->l1,
 le_of_eq->l3,le_rfl->lr,le_sup_left->lu,le_sup_right->lg,le_trans->l0,lt_of_le_of_lt->l4,
 lt_of_le_of_ne->l6,lt_or_gt_of_ne->l2,map_inv->mv,map_list_prod->m9,map_mul->ma,map_one->mn,
 map_sub->mb,map_zero->mz,min_eq_left->mq,mul_assoc->ml,mul_comm->mc,mul_inv_cancel->m6,
 mul_inv_cancel_right->mE,mul_inv_eq_one->mD,mul_inv_rev->m5,mul_le_mul->m3,
 mul_le_mul_of_nonneg_left->mf,mul_le_mul_of_nonneg_right->mj,mul_left_cancel->mh,mul_nonneg->m2,
 mul_one->mo,neg_zero->ng,not_congr->nt,nsmul_eq_mul->nm,nsmul_right_injective->nr,one_mul->oe,
 one_smul->os,or_false->oa,orderOf->od,pow_add->pa,pow_le_pow_left₀->pl,pow_le_pow_right₀->pg,
 pow_nonneg->pe,pow_one->pn,pow_orderOf_eq_one->pO,pow_succ->ps,pow_succ'->po,pow_two->pw,
 pow_zero->pz,propext->pr,reduceIte->rd,rfl->rf,smul_eq_mul->s4,smul_smul->sF,sq_nonneg->s6,
 sub_add_cancel->sx,sub_eq_zero->s7,sub_self->sf,sub_sub_cancel->s8,sub_zero->s9,sup_le->s0,
 top_unique->tp,true_and->tu,uniqueOfSubsingleton->uq,zero_add->ze,zpow_natCast->zo,
 Metric.gromovProduct_eq->gr
open Finset renaming Icc->Ic,Ico->Io,abs_sum_le_sum_abs->a1,add_sum_erase->a6,card_eq_one->cq,
 card_erase_of_mem->c9,card_filter->cj,card_filter_add_card_filter_not->ch,card_image_le->ck,
 card_image_of_injective->cv,card_le_univ->cu,card_univ->cd,exists_subset_card_eq->er,
 expect_add_distrib->ea,expect_congr->ee,expect_le_expect->e7,expect_sub_distrib->eb,
 expect_sum_comm->ep,filter_filter->ff,le_sup->l5,mem_Ico->mI,mem_coe->mw,mem_erase->my,
 mem_filter->mm,mem_image->mg,mem_range->mr,mem_univ->me,mul_expect->mx,mul_sum->m1,
 ne_of_mem_erase->nf,prod_congr->pd,prod_const->pc,prod_eq_one->pq,prod_eq_zero->p3,
 prod_ite_eq'->p0,prod_mul_distrib->pb,range->rn,subset_univ->sy,sum_add_distrib->sa,sum_apply->sP,
 sum_boole->sE,sum_comm->s3,sum_congr->su,sum_const->sn,sum_eq_zero->s5,
 sum_fiberwise_of_maps_to->sj,sum_filter->sv,sum_image->sJ,sum_ite_eq'->sO,sum_le_sum->sm,
 sum_le_sum_of_subset_of_nonneg->sH,sum_mul->sQ,sum_nbij->sC,sum_neg_distrib->sN,sum_range_add->sB,
 sum_range_one->sK,sum_range_succ->ss,sum_sub_distrib->sD,sum_subset->sL,sum_subtype->sM,univ->ui
open Function renaming Bijective->Bi,Injective->Ij,Involutive->Iv,IsPeriodicPt->IP,LeftInverse->LS,
 Surjective->Sj,comp_apply->cp,comp_def->cf,iterate_injOn_Iio_minimalPeriod->ij,
 iterate_minimalPeriod->il,iterate_succ_apply'->iy,minimalPeriod->mi,
 minimalPeriod_pos_of_mem_periodicPts->mP
open Int renaming cast->c5,castRingHom->cR
open Nat renaming add_assoc->aa,add_comm->a4,add_le_add->a8,add_le_add_left->a9,
 add_le_add_right->ah,add_mod->a5,add_sub_of_le->aj,add_zero->ao,card->c0,card_congr->c7,
 card_eq_fintype_card->cr,cast_nonneg->ct,cast_one->cy,cast_pow->cw,cast_sub->cx,ceil->c8,
 div_le_self->di,exists_eq_succ_of_ne_zero->ei,exists_infinite_primes->ef,find_min'->f0,
 find_spec->f1,mod_add_div->mC,mod_eq_of_lt->md,mod_lt->m0,mod_self->m4,mul_comm->mA,
 mul_le_mul_left->m7,mul_le_mul_right->mB,mul_succ->m8,one_pos->oo,strong_induction_on->sg,
 sub_add_cancel->sI,sub_le->sb,sub_self->sA,sub_sub_self->sh,sub_zero->se
open Set renaming finite_range->f2,range->ra
-- Credit: @GusEllerm
-- Adapted under Apache-2.0 from lefttosolve2/open-math-agents (main):
--   proofs/HyperbolicGroupsResiduallyFinite.hyperbolic_residuallyFinite.lean (0bb1c865, adapted from openai/math 3344da59, (c) OpenAI, Apache-2.0)
--   proofs/HyperbolicGroupsResiduallyFinite.hyperbolic_residuallyFinite_iff_exists_finiteIndex_ne_top.lean (9d03ddfa, @ihateSAS, Apache-2.0)
-- Changes: merged OAI.Release075 counterexample with FreeProdSC (H2), compacted whitespace/internal identifiers.
noncomputable section
section
namespace OAI
namespace A5
universe u v
def TorsionFree (G:Type u) [Gr G]:Prop:=∀ (g:G) (n:ℕ),0 < n→ g ^ n=1→ g=1
def Geodesic {V:Type u} (X:Sm V) {x y:V} (p:X.Walk x y):Prop :=
 p.length=X.dist x y
def MF {V:Type u} (X:Sm V) (δ:ℕ) {x y z:V} (p:X.Walk x y) (q:X.Walk y z) (r:X.Walk z x):Prop :=
 ∀ a∈p.support,∃ b,(b∈q.support∨b∈r.support)∧X.dist a b≤δ
def WordHyperbolic (G:Type u) [Gr G]:Prop:=∃ S:Se G,S.Finite∧(Si S).Connected∧∃ δ:ℕ,∀ (x y z:G)
   (p:(Si S).Walk x y)
   (q:(Si S).Walk y z)
   (r:(Si S).Walk z x),
   Geodesic (Si S) p →
   Geodesic (Si S) q →
   Geodesic (Si S) r →
   MF (Si S) δ p q r ∧
   MF (Si S) δ q r p ∧
   MF (Si S) δ r p q
end A5
end OAI
end
section
namespace OAI
namespace A5
universe u v
open scoped BigOperators
lemma Mv {n:ℕ} (A:Ma (Fi n) (Fi n) ℝ) :
  |A.det|≤∏ i,‖(Wi 2 (A i):Ec ℝ (Fi n))‖:=by
 let b:=EuclideanSpace.basisFun (Fi n) ℝ
 let v:Fi n→ Ec ℝ (Fi n):=fun i=>Wi 2 (A i)
 have:Fa (Module.finrank ℝ (Ec ℝ (Fi n))=n):=⟨by simp⟩
 have h:=b.toBasis.orientation.abs_volumeForm_apply_le v
 rw [b.toBasis.orientation.volumeForm_robust b rf] at h
 have jd:b.toBasis.toMatrix v=A.transpose :=by ext i j;simp [Module.Basis.toMatrix_apply,b,v,Matrix.transpose_apply]
 simpa [Module.Basis.det_apply,jd,Matrix.det_transpose,v] using h
lemma IV {ι κ K:Type*} [Fn ι] [Fn κ] [Fl K] (M:Ma ι κ K):∃ S:Fs ι,S.card=M.rank∧lI K (fun i:S=>M i.val)∧∀ i,∃ c:S→ K,M i=∑ j:S,c j • M j.val:=by
 classical
 obtain ⟨T,_,_,YN,jh⟩:=exists_linearIndepOn_extension
  (linearIndepOn_empty K M.row) (Set.empty_subset (Set.univ:Se ι))
 let S:=T.toFinset
 have hS:(S:Se ι)=T:=Set.coe_toFinset T
 have bN:LinearIndepOn K M.row (S:Se ι):=by rw [hS];exact jh
 have X1:ra (fun i:S=>M.row i.val)=M.row '' (S:Se ι) :=by ext x;simp
 have gP:S6 K (ra (fun i:S=>M.row i.val))=S6 K (ra M.row):=by
  rw [X1];apply ly
  ·exact Submodule.span_mono (Set.image_subset_range _ _)
  ·apply Submodule.span_le.mpr
   rw [hS];simpa only [Set.image_univ] using YN
 refine ⟨S,?_,bN,?_⟩
 ·rw [M.rank_eq_finrank_span_row,← gP]
  simpa only [Finset.coe_sort_coe,ft] using (finrank_span_eq_card bN).symm
 ·intro i
  have hi:M.row i∈S6 K (ra (fun j:S=>M.row j.val)) :=by rw [gP];exact Submodule.subset_span (Set.mem_range_self i)
  rcases (Submodule.mem_span_range_iff_exists_fun K).mp hi with ⟨c,hc⟩
  exact ⟨c,hc.symm⟩
lemma P2 {ι:Type*} [Fn ι] [De ι] (A:Ma ι ι ℤ) (S:Fs ι) (q:ℤ) (h:∀ i,i∉S→ ∀ j,q∣A i j):q ^ (Ft ι - S.card)∣A.det:=by
 classical
 have hd:∀ i j,(if i∈S then (1:ℤ) else q)∣A i j:=by
  intro i j
  split_ifs with hi
  ·exact one_dvd _
  ·exact h i hi j
 choose B hB using hd
 have hA:A=Mt (fun i j=>(if i∈S then (1:ℤ) else q)*B i j) :=by ext i j;exact hB i j
 have GQ:(∏ i:ι,if i∈S then (1:ℤ) else q)=q ^ (Ft ι - S.card):=by
  simp only [Finset.prod_ite,Finset.prod_const_one,oe,pc];congr 1
  have G6:=ch (s:=ui) (·∈S)
  have b5:ui.filter (·∈S)=S:=by ext;simp
  rw [b5,cd] at G6;omega
 refine ⟨Matrix.det (Mt B),?_⟩
 rw [hA]
 simpa only [GQ,Mr] using Matrix.det_mul_column (fun i=>if i∈S then (1:ℤ) else q) (Mt B)
lemma KM {ι:Type*} [Fn ι] [De ι] (A:Ma ι ι ℤ) (q:ℕ) [Fa q.Prime]:(q:ℤ) ^ (Ft ι - (A.map (c5:ℤ→ ZM q)).rank)∣A.det:=by
 classical
 let M:Ma ι ι (ZM q):=A.map c5
 obtain ⟨S,TG,_,YN⟩:=IV M
 choose c hc using YN
 let C:Ma ι ι ℤ:=fun i j =>
  if i∈S then 0 else if hj:j∈S then (c i ⟨j,hj⟩).cast else 0
 have mS:C*C=0:=by
  ext i j;simp only [Mi,Matrix.zero_apply];apply s5;intro k _
  by_cases hk:k∈S
  ·simp [C,hk]
  ·by_cases hi:i∈S <;> simp [C,hi,hk]
 have YJ:IsUnit (1-C).det:=by
  apply isUnit_iff_dvd_one.mpr
  refine ⟨(1+C).det,?_⟩
  rw [← Me]
  have hinv:(1-C)*(1+C)=1 :=by simp [mul_add,sub_mul,mS]
  rw [hinv,Matrix.det_one]
 have hdiv:∀ i,i∉S→ ∀ j,(q:ℤ)∣((1-C)*A) i j:=by
  intro i hi j;apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp;rw [sub_mul,oe];simp only [Matrix.sub_apply,Mi,Int.cast_sub,Int.cast_sum,Int.cast_mul];apply s7.mpr
  have Ya:(∑ k:ι,(C i k:ZM q)*(A k j:ZM q))=∑ k∈S,(C i k:ZM q)*(A k j:ZM q):=by
   symm
   apply sL (sy S);intro k _ hk;simp [C,hi,hk]
  rw [Ya,← Finset.sum_coe_sort]
  have heval:=cn (fun v:ι→ ZM q=>v j) (hc i)
  simpa [C,hi,M,Matrix.map_apply,sP,Pi.smul_apply,s4] using heval
 have hd:=P2 ((1-C)*A) S (q:ℤ) hdiv
 rw [Me] at hd;rw [← TG];exact YJ.dvd_mul_left.mp hd
lemma Ih {ι κ K:Type*} [Fn ι] [Fn κ] [Fl K] (M:Ma ι κ K):∃ (f:Fi M.rank→ ι) (g:Fi M.rank→ κ),Ij f∧Ij g∧(M.submatrix f g).det≠0:=by
 classical
 obtain ⟨S,TG,gq,_⟩:=IV M
 have hScard':Ft S=M.rank:=by simpa using TG
 let eS:Fi M.rank ≃ S:=(FF hScard').symm
 let f:Fi M.rank→ ι:=fun i=>(eS i).val
 let R:Ma (Fi M.rank) κ K:=M.submatrix f id
 have gs:lI K R.row:=gq.comp eS eS.injective
 have dY:R.rank=M.rank :=by simpa only [Fy] using gs.rank_matrix
 obtain ⟨T,Xb,go,_⟩:=IV R.transpose
 have hTcard':Ft T=M.rank :=by simpa only [ft,Matrix.rank_transpose,dY] using Xb
 let eT:Fi M.rank ≃ T:=(FF hTcard').symm
 let g:Fi M.rank→ κ:=fun i=>(eT i).val
 have gx:lI K (M.submatrix f g).col:=go.comp eT eT.injective
 refine ⟨f,g,Sy.comp eS.injective,Sy.comp eT.injective,?_⟩
 exact Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.Nonsingular.of_linearIndependent_col gx)
lemma KF {n:ℕ} (A:Ma (Fi n) (Fi n) ℝ) (r:ℝ) (YB:∀ i,∑ j,A i j ^ 2 ≤ r):A.det ^ 2 ≤ r ^ n:=by
 have h:=Mv A
 have XI:A.det ^ 2≤(∏ i,‖(Wi 2 (A i):Ec ℝ (Fi n))‖) ^ 2 :=by simpa only [sq_abs] using pl (an A.det) h 2
 rw [← Finset.prod_pow] at XI;apply XI.trans
 calc
  (∏ i,‖(Wi 2 (A i):Ec ℝ (Fi n))‖ ^ 2)
   ≤∏ _i:Fi n,r:=by
   apply Finset.prod_le_prod
   ·intro i _;positivity
   ·intro i _
    simpa only [EuclideanSpace.real_norm_sq_eq] using YB i
  _=r ^ n:=by simp
lemma Iu {n:ℕ} (A:Ma (Fi n) (Fi n) ℤ) (YF:A.det≠0) (r:ℝ) (hr:1 ≤ r) (YB:∀ i,∑ j,(A i j:ℝ) ^ 2 ≤ r) (q:ℕ) [Fa q.Prime] (bu:r < q):n≤2*(A.map (c5:ℤ→ ZM q)).rank:=by
 let AR:Ma (Fi n) (Fi n) ℝ:=A.map c5
 let d:=(A.map (c5:ℤ→ ZM q)).rank
 have ZG:AR.det=(A.det:ℝ) :=by simpa [AR] using (Ri (cR ℝ) A).symm
 have hbound:AR.det ^ 2 ≤ r ^ n:=KF AR r YB
 have hdiv:(q:ℤ) ^ (n-d)∣A.det :=by simpa only [Fy] using KM A q
 have jj:(q:ℤ) ^ (n-d)≤|A.det| :=
  Int.le_of_dvd (abs_pos.mpr YF) ((dvd_abs _ _).mpr hdiv)
 have ji:(q:ℝ) ^ (n-d)≤|AR.det| :=by rw [ZG];exact_mod_cast jj
 have im:=pl (pe (ct q) (n-d)) ji 2
 rw [sq_abs,← pow_mul] at im
 by_cases hn:n=0
 ·simp [hn]
 have Zw:0 ≤ r:=l0 zero_le_one hr
 have Vr:(q:ℝ) ^ ((n-d)*2)<(q:ℝ) ^ n:=(im.trans hbound).trans_lt (pow_lt_pow_left₀ bu Zw hn)
 have f7:(n-d)*2 < n:=(pow_lt_pow_iff_right₀ (l4 hr bu)).mp Vr
 change n≤2*d;omega
lemma Pw {ι κ:Type*} [Fn ι] [Fn κ] (M:Ma ι κ ℤ) (r:ℝ) (hr:1 ≤ r) (YB:∀ i,∑ j,(M i j:ℝ) ^ 2 ≤ r) (q:ℕ) [Fa q.Prime] (bu:r < q):(M.map (c5:ℤ→ ℝ)).rank≤2*(M.map (c5:ℤ→ ZM q)).rank:=by
 classical
 let MR:=M.map (c5:ℤ→ ℝ)
 obtain ⟨f,g,_,hg,YF⟩:=Ih MR
 let B:=M.submatrix f g
 have mU:B.map (c5:ℤ→ ℝ)=MR.submatrix f g :=by rw [Ms]
 have gy:B.det≠0:=by
  intro h;apply YF
  have hcast:(B.map (c5:ℤ→ ℝ)).det=(B.det:ℝ) :=by simpa using (Ri (cR ℝ) B).symm
  rw [← mU,hcast,h];simp
 have gv:∀ i,∑ j,(B i j:ℝ) ^ 2 ≤ r:=by
  intro i;apply l0 _ (YB (f i));change (∑ j,(M (f i) (g j):ℝ) ^ 2)≤_
  rw [← sJ (f:=fun j=>(M (f i) j:ℝ) ^ 2) (s:=ui) hg.injOn]
  exact sH (sy _) (by
   intro j _ _;positivity)
 have hh:=Iu B gy r hr gv q bu
 apply hh.trans;apply m7;change ((M.submatrix f g).map (c5:ℤ→ ZM q)).rank≤_;rw [← Ms];exact M0 _ _ _
lemma Jo {ι:Type*} [Fn ι] (A:Ma ι ι ℝ) (hA:A.IsHermitian):A.trace ^ 2≤(A.rank:ℝ)*(A*A).trace:=by
 classical
 have da:(A*A).trace=∑ i,hA.eigenvalues i ^ 2:=by
  conv_lhs=>rw [hA.spectral_theorem,← ma,Matrix.diagonal_mul_diagonal,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,oe,Matrix.trace_diagonal]
  simp [pw]
 rw [hA.trace_eq_sum_eigenvalues,da,hA.rank_eq_card_non_zero_eigs]
 let T:Fs ι:=ui.filter (fun i=>hA.eigenvalues i≠0)
 have G6:Ft {i // hA.eigenvalues i≠0}=T.card :=by simp [T,Fr]
 have hsum:(∑ i∈T,hA.eigenvalues i)=∑ i,hA.eigenvalues i:=Finset.sum_filter_ne_zero _
 have fA:(∑ i∈T,hA.eigenvalues i ^ 2)=∑ i,hA.eigenvalues i ^ 2:=by
  apply sL (Finset.filter_subset _ _);intro i _ hi
  have:hA.eigenvalues i=0:=by simpa [T] using hi
  simp [this]
 have lT:=Finset.sum_mul_sq_le_sq_mul_sq T (fun _=>(1:ℝ)) hA.eigenvalues
 simpa [hsum,fA,G6] using lT
lemma ST {ι κ K:Type*} [Fn ι] [Fn κ] [Fl K] (A B:Ma ι κ K):(A+B).rank ≤ A.rank+B.rank:=by
 rw [Matrix.rank,Matrix.mulVecLin_add];exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
  (Submodule.finrank_add_le_finrank_add_finrank _ _)
lemma Wn {ι κ τ K:Type*} [Fn ι] [Fn κ] [Fl K] (s:Fs τ) (A:τ→ Ma ι κ K):(∑ t∈s,A t).rank≤∑ t∈s,(A t).rank:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp [Matrix.rank_zero]
 | @insert t s ht ih =>
  simp only [Finset.sum_insert ht];exact (ST _ _).trans (a9 ih _)
def Cq {F R:Type*} [Gr F] [Fn F] [De F] [Sn R]:F →* Ma F F R:=Mm.comp (MA F F)
lemma DE {F R:Type*} [Gr F] [Fn F] [De F] [Sn R] (g a b:F):Cq (R:=R) g a b=if a=g*b then 1 else 0 :=by simp [Cq,Mm,Equiv.Perm.permMatrix,PEquiv.toMatrix,Equiv.toPEquiv_apply,iq]
lemma MX {F R:Type*} [Gr F] [Fn F] [De F] [Sn R] (g:F):(Cq (R:=R) g).transpose=Cq g⁻¹ :=by ext a b;simp [DE,en,eq_comm]
lemma H2 {F R:Type*} [Gr F] [Fn F] [De F] [Sn R] (g:F):(Cq (R:=R) g).trace=if g=1 then (Ft F:R) else 0:=by
 by_cases hg:g=1
 ·subst g;simp
 ·have Vd:∀ a:F,a≠g*a:=by
   intro a ha
   exact hg (mul_right_cancel (show g*a=1*a by simpa using ha.symm))
  simp [DE,Matrix.trace,Vd,hg]
def C4 {ι κ α β R:Type*} (A:Ma ι κ (Ma α β R)):Ma (ι × α) (κ × β) R:=fun i j=>A i.1 j.1 i.2 j.2
lemma H4 {ι κ α β R:Type*} (A:Ma ι κ (Ma α β R)) (i:ι × α) (j:κ × β):C4 A i j=A i.1 j.1 i.2 j.2:=rf
lemma KZ {ι κ τ F R:Type*} [Fn κ] [Fn F] [De F] [Sn R] (A:Ma ι κ (Ma F F R)) (B:Ma κ τ (Ma F F R)):C4 (A*B)=C4 A*C4 B :=by ext ⟨i,a⟩ ⟨j,b⟩;simp [C4,Mi,fy,Mx]
lemma N3 {ι κ α β R:Type*} (A:Ma ι κ (Ma α β R)):(C4 A).transpose=C4 (Mt fun i j=>(A j i).transpose):=rf
lemma JK {ι F R:Type*} [Fn ι] [Fn F] [AC R] (A:Ma ι ι (Ma F F R)):(C4 A).trace=∑ i,(A i i).trace :=by simp [Matrix.trace,fy,C4]
def AG {ι F R:Type*} [Gr F] [Fn F] [De F] [Sn R] (g:ι→ ι→ F):Ma (ι × F) (ι × F) R :=
 C4 (Mt fun u v=>Cq (g u v))
lemma JF {ι F R:Type*} [Fn ι] [Gr F] [Fn F] [De F] [Sn R] (g:ι→ ι→ F):AG (R:=R) g*(AG g).transpose =
   C4 (Mt fun u u'=>∑ v,Cq (g u v*(g u' v)⁻¹)):=by
 rw [AG,N3,← KZ];congr 1;ext u u' a b;simp [DE,MX,H2,H4,Mr,Mi,Mx,← ma]
lemma KK {ι F R:Type*} [Fn ι] [Gr F] [Fn F] [De F] [Sn R] (g:ι→ ι→ F):(AG (R:=R) g*(AG g).transpose).trace =
   (Ft ι:R) ^ 2*Ft F:=by
 rw [JF,JK];simp only [Mr,m6,mn,Mc];simp [pw,ml]
lemma JB {ι F R:Type*} [Fn ι] [Gr F] [Fn F] [De F] [Sn R] (g:ι→ ι→ F):((AG (R:=R) g*(AG g).transpose) *
   (AG g*(AG g).transpose)).trace=∑ u,∑ u',∑ v,∑ v',(Cq (R:=R)
     (g u v*(g u' v)⁻¹*g u' v'*(g u v')⁻¹)).trace:=by
 rw [JF,← KZ,JK];simp only [Mi,Mr,Matrix.sum_mul,Matrix.mul_sum,← ma,Mc,ml];apply su rf;intro u _;apply su rf;intro u' _;exact s3
def CB {ι F:Type*} [Gr F] (g:ι→ ι→ F):Prop :=
 ∀ u u' v v',u≠u'→ v≠v'→ g u v*(g u' v)⁻¹*g u' v'*(g u v')⁻¹≠1
lemma FA {ι F R:Type*} [Fn ι] [Gr F] [Fn F] [De F] [CommRing R] (g:ι→ ι→ F) (hg:CB g):((AG (R:=R) g*(AG g).transpose) *
   (AG g*(AG g).transpose)).trace =
   (2*(Ft ι:R) ^ 3-(Ft ι:R) ^ 2)*Ft F:=by
 classical
 rw [JB]
 have ht (u u' v v':ι):(Cq (R:=R) (g u v*(g u' v)⁻¹*g u' v'*(g u v')⁻¹)).trace=(if u=u' then (Ft F:R) else 0)+(if v=v' then (Ft F:R) else 0) -
   (if u=u'∧v=v' then (Ft F:R) else 0):=by
  by_cases hu:u=u'
  ·subst u'
   simp only [m6,oe,H2,tu,add_sub_cancel_right]
  ·by_cases hv:v=v'
   ·subst v'
    simp [ml,hu]
   ·simp only [H2,ie (hg u u' v v' hu hv),ie hu,ie hv,ie (not_and.mpr (fun h=>(hu h).elim)),ar,s9]
 simp only [ht,sD,sa,ite_and];simp [ps,ml,sub_mul];ring
lemma O7 {ι F:Type*} [Fn ι] [Gr F] [Fn F] [De F] (g:ι→ ι→ F) (i:ι × F):∑ j,((AG (R:=ℤ) g i j:ℤ):ℝ) ^ 2=Ft ι :=by rw [fy];simp [DE,AG,C4,Mr,← iq]
lemma Ku {ι F R:Type*} [Gr F] [Fn F] [De F] [Ring R] (g:ι→ ι→ F):(AG (R:=ℤ) g).map (c5:ℤ→ R)=AG (R:=R) g :=by ext i j;simp [DE,AG,C4]
lemma J0 {ι F:Type*} [Fn ι] [Gr F] [Fn F] [De F] (g:ι→ ι→ F) (hg:CB g):Ft ι*Ft F≤2*(AG (R:=ℝ) g).rank:=by
 by_cases hzero:Ft ι=0
 ·simp [hzero]
 let Y:=AG (R:=ℝ) g
 have hA:(Y*Y.transpose).IsHermitian :=by exact Matrix.isHermitian_mul_conjTranspose_self Y
 have e8:(Y*Y.transpose).rank=Y.rank :=by exact Matrix.rank_self_mul_conjTranspose Y
 have h:=Jo (Y*Y.transpose) hA
 rw [e8] at h;change (AG (R:=ℝ) g*(AG g).transpose).trace ^ 2≤_ at h;rw [KK] at h;change _≤(Y.rank:ℝ)*((AG (R:=ℝ) g*(AG g).transpose)*(AG g*(AG g).transpose)).trace at h;rw [FA g hg] at h
 let r:ℝ:=Ft ι
 let D:ℝ:=Ft F
 have hr:0 < r :=by dsimp [r];exact_mod_cast Nat.pos_of_ne_zero hzero
 have hD:0 < D :=by dsimp [D];exact_mod_cast (F4:0 < Ft F)
 have hk:0≤(Y.rank:ℝ):=ct _
 have bg:(r ^ 3*D)*(r*D)≤(r ^ 3*D)*(2*(Y.rank:ℝ)):=by
  calc
   _=(r ^ 2*D) ^ 2:=by ring
   _≤(Y.rank:ℝ)*((2*r ^ 3-r ^ 2)*D):=h
   _≤_:=by nlinarith [m2 (m2 hk (s6 r)) hD.le]
 have hf:=(mul_le_mul_iff_right₀ (show 0 < r ^ 3*D by positivity)).mp bg
 dsimp [r,D,Y] at hf;exact_mod_cast hf
lemma Jp {ι F:Type*} [Fn ι] [Gr F] [Fn F] [De F] (g:ι→ ι→ F) (hg:CB g) (q:ℕ) [Fa q.Prime] (hq:Ft ι < q):Ft ι*Ft F≤4*(AG (R:=ZM q) g).rank:=by
 by_cases hzero:Ft ι=0
 ·simp [hzero]
 have hr:(1:ℝ) ≤ Ft ι:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hzero
 have bu:(Ft ι:ℝ) < q:=by exact_mod_cast hq
 have Gz:=Pw (AG (R:=ℤ) g) (Ft ι) hr
  (fun i=>(O7 g i).le) q bu
 rw [Ku,Ku] at Gz
 have kl:=J0 g hg
 omega
def D0 {I ι κ K:Type*} [De I] [Zero K] (Y:I→ Ma ι κ K):Ma (I × ι) (I × κ) K :=
 Mt fun x y=>if x.1=y.1 then Y x.1 x.2 y.2 else 0
lemma Iq {I ι κ K:Type*} [Fn I] [Fn ι] [Fn κ] [De I] [Fl K] (Y:I→ Ma ι κ K):(∑ i,(Y i).rank)≤(D0 Y).rank:=by
 classical
 choose f g hf hg YF using fun i=>Ih (Y i)
 let B:∀ i,Ma (Fi (Y i).rank) (Fi (Y i).rank) K :=
  fun i=>(Y i).submatrix (f i) (g i)
 let cD:(Σ i,Fi (Y i).rank)→ I × ι:=fun x=>(x.1,f x.1 x.2)
 let cY:(Σ i,Fi (Y i).rank)→ I × κ:=fun x=>(x.1,g x.1 x.2)
 have dA:(D0 Y).submatrix cD cY=Mb B:=by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hij:i=j
  ·subst j
   simp [D0,cD,cY,B]
  ·simp [D0,cD,cY,Matrix.blockDiagonal'_apply_ne _ _ _ hij,hij]
 have e0:IsUnit B:=Pi.isUnit_iff.mpr (fun i =>
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (YF i)))
 have YJ:IsUnit (Mb B):=e0.map (Matrix.blockDiagonal'RingHom (fun i=>Fi (Y i).rank) K)
 have bJ:=Matrix.rank_of_isUnit (Mb B) YJ
 calc
  (∑ i,(Y i).rank)=Ft (Σ i,Fi (Y i).rank):=by simp
  _=(Mb B).rank:=bJ.symm
  _≤(D0 Y).rank :=by rw [← dA];exact M0 _ _ _
lemma Zr {ι κ K:Type*} [Fn ι] [Fn κ] [Fl K] (A:Ma ι κ K):(-A).rank=A.rank:=by
 simpa using Matrix.rank_smul_of_mem_nonZeroDivisors A
  (mem_nonZeroDivisors_of_ne_zero (show (-1:K)≠0 by simp))
def DM {I ι κ K:Type*} [Mul K] (f:I→ K) (Z:Ma ι κ K):Ma (I × ι) (I × κ) K:=Mt fun x y=>f x.1*f y.1*Z x.2 y.2
lemma Nx {I ι κ K:Type*} [Fn I] [Fn ι] [Fn κ] [Fl K] (f:I→ K) (Z:Ma ι κ K):(DM f Z).rank ≤ Z.rank:=by
 classical
 let L:Ma (I × ι) ι K:=Mt fun x a=>if x.2=a then f x.1 else 0
 let R:Ma κ (I × κ) K:=Mt fun b y=>if b=y.2 then f y.1 else 0
 have Vz:DM f Z=L*Z*R :=by ext ⟨i,a⟩ ⟨j,b⟩;simp [DM,L,R,Mi,mul_ite,ite_mul];ring
 rw [Vz];exact (Mk _ _).trans (Matrix.rank_mul_le_right _ _)
lemma Q9 {P I ι κ K:Type*} [Fn P] [Fn I] [De I] [Fl K] (inc:P→ Fs I) (f:P→ I→ K) (Y:I→ Ma ι κ K) (W4:∀ i j k,(∑ z,if i∈inc z then f z j*f z k else 0)=-(if j=i∧k=i then 1 else 0)):(∑ z,DM (f z) (∑ i∈inc z,Y i))=-D0 Y:=by
 classical
 ext ⟨j,a⟩ ⟨k,b⟩;simp only [Mx,DM,Mr,Matrix.neg_apply,D0];simp only [m1]
 have hsum (z:P):(∑ i∈inc z,f z j*f z k*Y i a b)=∑ i,(if i∈inc z then f z j*f z k else 0)*Y i a b :=by simp [ite_mul]
 simp_rw [hsum]
 rw [s3]
 simp_rw [← sQ,W4,neg_mul,ite_mul,oe,zero_mul]
 by_cases Xw:j=k
 ·subst k
  simp
 ·simp [Xw,show ∀ i,¬(j=i∧k=i) by rintro i ⟨rfl,rfl⟩;exact Xw rf]
lemma It {P I ι κ K:Type*} [Fn P] [Fn I] [Fn ι] [Fn κ] [De I] [Fl K] (inc:P→ Fs I) (f:P→ I→ K) (Y:I→ Ma ι κ K) (W4:∀ i j k,(∑ z,if i∈inc z then f z j*f z k else 0)=-(if j=i∧k=i then 1 else 0)):(∑ i,(Y i).rank)≤∑ z,(∑ i∈inc z,Y i).rank:=by
 calc
  _≤(D0 Y).rank:=Iq Y
  _=(-D0 Y).rank:=(Zr _).symm
  _=(∑ z,DM (f z) (∑ i∈inc z,Y i)).rank :=by rw [Q9 inc f Y W4]
  _≤∑ z,(DM (f z) (∑ i∈inc z,Y i)).rank:=Wn _ _
  _≤_:=sm (fun z _=>Nx _ _)
lemma KC {ι s t F K:Type*} [Fn ι] [Fn s] [Fn t] [Gr F] [Fn F] [De F] [Fl K] (L:ι→ s→ F) (R:ι→ t→ F):(∑ j:s,∑ k:t,AG (R:=K) (fun u v=>(L u j)⁻¹*R v k)).rank ≤
   Ft F:=by
 classical
 let A:Ma (ι × F) F K:=Mt fun x a =>
  (∑ j,Cq (R:=K) (L x.1 j)⁻¹) x.2 a
 let B:Ma F (ι × F) K:=Mt fun b y =>
  (∑ k,Cq (R:=K) (R y.1 k)) b y.2
 have Vz:(∑ j:s,∑ k:t,AG (R:=K) (fun u v=>(L u j)⁻¹*R v k))=A*B:=by
  ext ⟨u,a⟩ ⟨v,b⟩;simp only [Mx,AG,H4,Mr,ma,Mi,A,B];simp only [sQ,m1]
  simp_rw [s3 (s:=(ui:Fs t)) (t:=(ui:Fs F))]
  rw [s3];apply su rf;intro j _;exact s3
 rw [Vz];exact (Mk _ _).trans (Matrix.rank_le_card_width _)
lemma KB {ι B s t F K:Type*} [Fn B] [Fn s] [Fn t] [Gr F] [Fn F] [De F] [Sn K] (g:B→ ι→ ι→ F) (L:ι→ s→ F) (R:ι→ t→ F) (e:ι→ ι→ B ≃ s × t) (h:∀ i u v,g i u v=(L u (e u v i).1)⁻¹*R v (e u v i).2):(∑ i,AG (R:=K) (g i)) =
   ∑ j:s,∑ k:t,AG (R:=K) (fun u v=>(L u j)⁻¹*R v k):=by
 ext ⟨u,a⟩ ⟨v,b⟩;simp only [Mx,AG,H4,Mr,h]
 exact (ec (e u v) (fun p:s × t =>
  (Cq (R:=K) ((L u p.1)⁻¹*R v p.2)) a b)).trans
   (fy _)
lemma NC {K:Type*} [Fl K] [Fn K] (p:Po K) (HQ:p.natDegree < Ft K-1):∑ x,p.eval x=0 :=by simp only [Polynomial.eval_eq_sum_range];rw [s3];apply s5;intro i hi;rw [← m1,FiniteField.sum_pow_lt_card_sub_one K i (l4 (Nat.le_of_lt_succ (mr.mp hi)) HQ),mul_zero]
def BR {T K:Type*} [Fn T] [Fl K] [De K] (S:Fs K) (a x:T→ K):K :=
 ∏ t,∏ w∈S.erase (a t),(x t-w) / (a t-w)
lemma Rj {T K:Type*} [Fn T] [Fl K] [De K] (S:Fs K) (a:T→ K):BR S a a=1 :=by apply pq;intro t _;apply pq;intro w hw;exact div_self (sub_ne_zero.mpr (my.mp hw).1.symm)
lemma Qw {T K:Type*} [Fn T] [Fl K] [De K] (S:Fs K) (a x:T→ K) (hx:∀ t,x t∈S) (bw:a≠x):BR S a x=0:=by
 classical
 obtain ⟨t,ht⟩:=Function.ne_iff.mp bw;apply p3 (me t);apply p3 (my.mpr ⟨ht.symm,hx t⟩);simp
def ES {T K:Type*} [Fn T] [Fl K] [De K] (S:Fs K) (a b v:T→ K):Po K :=
 ∏ t,∏ w∈S.erase (a t),(Pl (b t-w)+Polynomial.X*Pl (v t))*Pl ((a t-w)⁻¹)
lemma Oe {T K:Type*} [Fn T] [Fl K] [De K] (S:Fs K) (a b v:T→ K) (x:K):(ES S a b v).eval x=BR S a (fun t=>b t+x*v t) :=by simp only [ES,BR,Polynomial.eval_prod,Pn,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X,dv];apply pd rf;intro t _;apply pd rf;intro w _;ring
lemma EV {T K:Type*} [Fn T] [Fl K] [De K] (S:Fs K) (a b v:T→ K) (ha:∀ t,a t∈S):(ES S a b v).natDegree ≤ Ft T*(S.card-1):=by
 apply (Py _ _).trans
 calc
  _≤∑ t:T,(S.card-1):=by
   apply sm;intro t _;apply (Py _ _).trans
   calc
    _≤∑ _w∈S.erase (a t),1:=by
     apply sm;intro w _;apply Po.natDegree_mul_le.trans;simp only [Polynomial.natDegree_C,ar];apply (Polynomial.natDegree_add_le _ _).trans;apply max_le
     ·simp
     ·exact Po.natDegree_mul_le.trans (by simp)
    _=S.card-1:=by simp [c9 (ha t)]
  _=_:=by simp
lemma MZ {T K:Type*} [Fn T] [Fl K] [Fn K] [De K] (S:Fs K) (a a' b v:T→ K) (ha:∀ t,a t∈S) (ha':∀ t,a' t∈S) (HQ:2*(Ft T*(S.card-1)) < Ft K-1):(∑ x:K,BR S a (fun t=>b t+x*v t)*BR S a' (fun t=>b t+x*v t))=0:=by
 have h:=NC (ES S a b v*ES S a' b v)
  (l4 (Po.natDegree_mul_le.trans (a8 (EV S a b v ha) (EV S a' b v ha'))) (by omega))
 simpa only [Pn,Oe] using h
lemma Iy {G:Type u} {ι:Type v} [Gr G] [Fn ι] [GR G] (w:ι→ G) (hw:∀ i,w i≠1):∃ (Q:Type (max u v)) (_:Gr Q) (_:Fn Q) (φ:G →* Q),∀ i,φ (w i)≠1:=by
 classical
 choose H hH using fun i=>Group.exists_finiteIndexNormalSubgroup_notMem (w i) (hw i)
 let Q:=∀ i,G ⧸ (H i).toSubgroup
 let:∀ i,Fn (G ⧸ (H i).toSubgroup):=fun i=>Fo _
 let φ:G →* Q:=MonoidHom.pi (fun i=>Qn (H i).toSubgroup)
 refine ⟨Q,ir,ir,φ,?_⟩
 intro i hi
 have h:=congrFun hi i
 exact hH i ((QG (w i)).mp h)
def CH {T K:Type*} [Fl K] (a v:T→ K) (x:K):T→ K :=
 fun t=>a t+x*v t
lemma HO {T K:Type*} [Fl K] (a v:T→ K) (hv:v≠0):Ij (CH a v):=by
 classical
 obtain ⟨t,ht⟩:=Function.ne_iff.mp hv;intro x y NW
 have h:=congrFun NW t
 exact mul_right_cancel₀ ht (al h)
def FX {T K:Type*} [Fn T] [Fl K] [Fn K] (a v:T→ K):Fs (T→ K):=by
 classical
 exact (ui.erase 0).image (CH a v)
lemma R9 {T K R:Type*} [Fn T] [Fl K] [Fn K] [Ad R] (a v:T→ K) (hv:v≠0) (w:(T→ K)→ R):(∑ z∈FX a v,w z)=(∑ x,w (CH a v x))-w a:=by
 classical
 have hzero:CH a v 0=a:=by ext t;simp [CH]
 rw [FX,sJ (HO a v hv).injOn,Finset.sum_erase_eq_sub (me 0),hzero]
def EA {T I K:Type*} [Fn T] [Fn I] [Fl K] [Fn K] (a v:I→ T→ K) (z:T→ K):Fs I:=by
 classical
 exact ui.filter (fun i=>z∈FX (a i) (v i))
lemma Od {T I K:Type*} [Fn T] [Fn I] [De T] [De I] [Fl K] [Fn K] [De K] (S:Fs K) (a v:I→ T→ K) (ha:∀ i t,a i t∈S) (hinj:Ij a) (hv:∀ i,v i≠0) (HQ:2*(Ft T*(S.card-1)) < Ft K-1):∀ i j k,(∑ z,if i∈EA a v z then BR S (a j) z*BR S (a k) z else 0)=-(if j=i∧k=i then 1 else 0):=by
 classical
 intro i j k
 have heval (j:I):BR S (a j) (a i)=if j=i then 1 else 0:=by
  by_cases k2:j=i
  ·subst j;simp [Rj]
  ·rw [ie k2]
   exact Qw S (a j) (a i) (ha i) (fun h=>k2 (hinj h))
 have hs:(∑ z,if i∈EA a v z then
   BR S (a j) z*BR S (a k) z else 0) =
   ∑ z∈FX (a i) (v i),BR S (a j) z*BR S (a k) z:=by
  simp [EA]
 rw [hs,R9 (a i) (v i) (hv i)];rw [show (∑ x,BR S (a j) (CH (a i) (v i) x)*BR S (a k) (CH (a i) (v i) x))=0 from MZ S (a j) (a k) (a i) (v i) (ha j) (ha k) HQ]
 by_cases hj:j=i <;> by_cases hk:k=i <;> simp_all
lemma T6 (r d:ℕ) (hr:0 < r) (hd:4*r ^ 2 ≤ d):∃ n₁ n₂:ℕ,r ≤ n₁∧r ≤ n₂∧n₂<2*r∧d=r*n₁+(r+1)*n₂:=by
 have aB:d % r < r:=m0 d hr
 have kn:4*r ≤ d / r:=(Nat.le_div_iff_mul_le hr).mpr (by nlinarith)
 have Ip:r+1+d % r ≤ d / r:=by omega
 refine ⟨d / r-(r+1+d % r),r+d % r,by omega,by omega,by omega,?_⟩
 have XM:=Nat.div_add_mod d r
 have JE:=sI Ip
 nlinarith
structure Bt (I:Type*) (r:ℕ) where
 s:ℕ
 t:ℕ
 hs:r ≤ s
 ht:r ≤ t
 cC:0 < s
 cB:0 < t
 labels:Fs I
 BA:labels ≃ ZM s × ZM t
instance {I:Type*} {r:ℕ} (b:Bt I r):NZ b.s:=⟨b.cC.ne'⟩
instance {I:Type*} {r:ℕ} (b:Bt I r):NZ b.t:=⟨b.cB.ne'⟩
def Bt.aG {I:Type*} {r:ℕ} (b:Bt I r) (u v:Fi r):b.labels ≃ ZM b.s × ZM b.t :=
 b.BA.trans (Ed (ER (v.val:ZM b.s)) (ER (u.val:ZM b.t)))
lemma Bt.MS {I F K:Type*} {r:ℕ} [Gr F] [Fn F] [De F] [Fl K] (b:Bt I r) (g:I→ Fi r→ Fi r→ F) (L:Fi r→ ZM b.s→ F) (R:Fi r→ ZM b.t→ F) (Vc:∀ (i:b.labels) u v,g i u v=(L u ((b.BA i).1+(v.val:ZM b.s)))⁻¹*R v ((b.BA i).2+(u.val:ZM b.t))):(∑ i∈b.labels,AG (R:=K) (g i)).rank ≤ Ft F:=by
 classical
 rw [sM b.labels (fun _=>If)]
 rw [KB (fun i:b.labels=>g i) L R b.aG Vc]
 exact KC L R
lemma JY {I:Type*} [De I] (r:ℕ) (hr:0 < r) (A:Fs I) (hA:4*r ^ 2 ≤ A.card):∃ b₀ b₁:Bt I r,Di b₀.labels b₁.labels∧b₀.labels∪b₁.labels=A:=by
 classical
 obtain ⟨n₁,n₂,hn₁,hn₂,_,heq⟩:=T6 r A.card hr hA
 obtain ⟨A₀,hA₀,G6⟩:=er (show r*n₁ ≤ A.card by omega)
 let A₁:=A \ A₀
 have G6₁:A₁.card=(r+1)*n₂:=by rw [Finset.card_sdiff_of_subset hA₀,G6,heq];omega
 let:NZ r:=⟨hr.ne'⟩
 let:NZ n₁:=⟨(hr.trans_le hn₁).ne'⟩
 let:NZ n₂:=⟨(hr.trans_le hn₂).ne'⟩
 let b₀:Bt I r :=
  {s:=r,t:=n₁,hs:=lr,ht:=hn₁,cC:=hr,cB:=hr.trans_le hn₁,
   labels:=A₀,BA:=FO (by simpa using G6)}
 let b₁:Bt I r :=
  {s:=r+1,t:=n₂,hs:=Nat.le_succ r,ht:=hn₂,cC:=Nat.succ_pos r,
   cB:=hr.trans_le hn₂,
   labels:=A₁,BA:=FO (by simpa using G6₁)}
 refine ⟨b₀,b₁,?_,?_⟩
 ·exact Finset.disjoint_sdiff
 ·exact Finset.union_sdiff_of_subset hA₀
lemma Il {P I F:Type*} [Fn P] [Fn I] [De I] [Gr F] [Fn F] [De F] (r q:ℕ) [Fa q.Prime] (hq:r < q) (inc:P→ Fs I) (f:P→ I→ ZM q) (E:Fs P) (g:I→ Fi r→ Fi r→ F) (hg:∀ i,CB (g i)) (W4:∀ i j k,(∑ z,if i∈inc z then f z j*f z k else 0)=-(if j=i∧k=i then 1 else 0)) (dG:∀ z,z∉E→ (∑ i∈inc z,AG (R:=ZM q) (g i)).rank ≤
   2*Ft F)
  (Tq:4*(2*Ft P+r*E.card) < Ft I*r):fl:=by
 classical
 let D:=Ft F
 let Y:=fun i=>AG (R:=ZM q) (g i)
 let Z:=fun z=>∑ i∈inc z,Y i
 have lower:Ft I*r*D≤4*∑ i,(Y i).rank:=by
  have h:=sm (fun i (_:i∈(ui:Fs I)) =>
   Jp (g i) (hg i) q (by simpa using hq))
  simpa [Y,D,← m1,ml] using h
 have middle:(∑ i,(Y i).rank)≤∑ z,(Z z).rank:=It inc f Y W4
 have upper:(∑ z,(Z z).rank)≤(2*Ft P+r*E.card)*D:=by
  have hbound (z:P):(Z z).rank≤2*D+if z∈E then r*D else 0:=by
   by_cases hz:z∈E
   ·rw [ip hz]
    have bJ:(Z z).rank ≤ r*D :=by simpa [D] using Matrix.rank_le_card_height (Z z)
    omega
   ·rw [ie hz,ar]
    exact dG z hz
  calc
   _≤∑ z,(2*D+if z∈E then r*D else 0):=sm (fun z _=>hbound z)
   _=_:=by simp [sa,add_mul];ring
 have hc:Ft I*r*D≤(4*(2*Ft P+r*E.card))*D:=by
  calc
   _≤4*∑ i,(Y i).rank:=lower
   _≤4*∑ z,(Z z).rank:=m7 _ middle
   _≤4*((2*Ft P+r*E.card)*D):=m7 _ upper
   _=_:=by ring
 exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right Tq (F4:0 < D))) hc
def Bt.Relations {I G:Type*} [Gr G] {r:ℕ} (b:Bt I r) (g:I→ Fi r→ Fi r→ G):Prop :=
 ∃ (L:Fi r→ ZM b.s→ G) (R:Fi r→ ZM b.t→ G),∀ (i:b.labels) u v,g i u v=(L u ((b.BA i).1+(v.val:ZM b.s)))⁻¹*R v ((b.BA i).2+(u.val:ZM b.t))
lemma Bt.Relations.map {I G F:Type*} [Gr G] [Gr F] {r:ℕ} {b:Bt I r} {g:I→ Fi r→ Fi r→ G} (h:b.Relations g) (φ:G →* F):b.Relations (fun i u v=>φ (g i u v)):=by
 obtain ⟨L,R,Vc⟩:=h
 refine ⟨fun u j=>φ (L u j),fun v k=>φ (R v k),?_⟩
 intros;simp [Vc]
lemma Kz {I F K:Type*} [De I] [Gr F] [Fn F] [De F] [Fl K] {r:ℕ} (A:Fs I) (g:I→ Fi r→ Fi r→ F) (b₀ b₁:Bt I r) (YE:Di b₀.labels b₁.labels) (d9:b₀.labels∪b₁.labels=A) (h₀:b₀.Relations g) (h₁:b₁.Relations g):(∑ i∈A,AG (R:=K) (g i)).rank≤2*Ft F:=by
 obtain ⟨L₀,R₀,h₀⟩:=h₀;obtain ⟨L₁,R₁,h₁⟩:=h₁;rw [← d9,Finset.sum_union YE]
 have h:=(ST _ _).trans (a8 (b₀.MS (K:=K) g L₀ R₀ h₀) (b₁.MS (K:=K) g L₁ R₁ h₁))
 simpa [two_mul] using h
lemma Ho {I:Type u} {G:Type v} [Fn I] [Gr G] [GR G] {r:ℕ} (g:I→ Fi r→ Fi r→ G) (hg:∀ i,CB (g i)):∃ (Q:Type (max u v)) (_:Gr Q) (_:Fn Q) (φ:G →* Q),∀ i,CB (fun u v=>φ (g i u v)):=by
 classical
 let J:={x:I × Fi r × Fi r × Fi r × Fi r // x.2.1≠x.2.2.1∧x.2.2.2.1≠x.2.2.2.2}
 let w:J→ G:=fun x=>g x.val.1 x.val.2.1 x.val.2.2.2.1 *
  (g x.val.1 x.val.2.2.1 x.val.2.2.2.1)⁻¹ *
  g x.val.1 x.val.2.2.1 x.val.2.2.2.2*(g x.val.1 x.val.2.1 x.val.2.2.2.2)⁻¹
 have hw (x:J):w x≠1:=hg _ _ _ _ _ x.property.1 x.property.2
 obtain ⟨Q,hQ,cQ,φ,hφ⟩:=Iy w hw
 refine ⟨Q,hQ,cQ,φ,?_⟩
 intro i u u' v v' hu hv
 have h:=hφ ⟨(i,u,u',v,v'),hu,hv⟩
 simpa [w] using h
lemma Hn {T I G:Type*} [Fn T] [Fn I] [De T] [De I] [Gr G] (r q:ℕ) [Fa q.Prime] (hq:r < q) (S:Fs (ZM q)) (a v:I→ T→ ZM q) (ha:∀ i t,a i t∈S) (hinj:Ij a) (hv:∀ i,v i≠0) (HQ:2*(Ft T*(S.card-1)) < q-1) (E:Fs (T→ ZM q)) (g:I→ Fi r→ Fi r→ G) (hg:∀ i,CB (g i)) (bh:∀ z,z∉E→ ∃ b₀ b₁:Bt I r,Di b₀.labels b₁.labels∧b₀.labels∪b₁.labels=EA a v z∧b₀.Relations g∧b₁.Relations g) (Tq:4*(2*Ft (T→ ZM q)+r*E.card) < Ft I*r):¬ GR G:=by
 classical
 intro mu
 let:=mu
 obtain ⟨Q,hQ,cQ,φ,hφ⟩:=Ho g hg
 let:=hQ
 let:=cQ
 apply Il r q hq (EA a v)
  (fun z i=>BR S (a i) z) E (fun i u v=>φ (g i u v)) hφ
  (Od S a v ha hinj hv (by simpa using HQ)) _ Tq
 intro z hz;obtain ⟨b₀,b₁,hd,hu,h₀,h₁⟩:=bh z hz;exact Kz _ _ b₀ b₁ hd hu (h₀.map φ) (h₁.map φ)
end A5
end OAI
end
section
namespace OAI
namespace A5
open scoped BigOperators
section
open scoped Classical
lemma Ia {I D:Type*} [Fn I] [De I] [Fn D] (f:I→ D→ ℝ):(𝔼 ω:I→ D,∏ i,f i (ω i))=∏ i,𝔼 d,f i d:=by
 classical
 simp only [Fq];rw [← Fintype.prod_sum];simp only [Fintype.card_pi,Nat.cast_prod,Finset.prod_div_distrib]
lemma Ro {I D:Type*} [Fn I] [De I] [Fn D] [No D] (i:I) (f:D→ ℝ):(𝔼 ω:I→ D,f (ω i))=𝔼 d,f d:=by
 classical
 have h:=Ia (fun j d=>if j=i then f d else 1)
 have hm (j:I):(𝔼 d,if j=i then f d else (1:ℝ))=if j=i then (𝔼 d,f d) else 1 :=by by_cases hj:j=i <;> simp [hj]
 simpa only [hm,p0,me,iu] using h
lemma NK {I D:Type*} [Fn I] [De I] [Fn D] [No D] (i j:I) (hij:i≠j) (f g:D→ ℝ):(𝔼 ω:I→ D,f (ω i)*g (ω j))=(𝔼 d,f d)*(𝔼 d,g d):=by
 classical
 let F:I→ D→ ℝ:=fun k d =>
  (if k=i then f d else 1)*(if k=j then g d else 1)
 have GQ (ω:I→ D):(∏ k,F k (ω k))=f (ω i)*g (ω j) :=by simp only [F,pb];simp
 have YV (k:I):(𝔼 d,F k d)=(if k=i then (𝔼 d,f d) else 1)*(if k=j then (𝔼 d,g d) else 1):=by
  by_cases hi:k=i
  ·subst k;simp [F,hij]
  ·by_cases hj:k=j
   ·subst k;simp [F,hi]
   ·simp [F,hi,hj]
 have h:=Ia F
 simpa only [GQ,YV,pb,p0,me,iu] using h
lemma N5 {Ω:Type*} [Fn Ω] (X:Ω→ ℝ) (μ t:ℝ) (ht:t<μ):(𝔼 ω,if X ω < t then (1:ℝ) else 0)≤(𝔼 ω,(X ω - μ)^2) / (μ-t)^2:=by
 classical
 have hd:0<(μ-t)^2:=sq_pos_of_pos (sub_pos.mpr ht)
 rw [le_div_iff₀ hd,Finset.expect_mul];apply e7;intro ω _
 split_ifs with h
 ·have hh:(μ-t)^2≤(μ-X ω)^2:=(sq_le_sq₀ (by linarith:0≤μ-t) (by linarith:0≤μ-X ω)).mpr (by linarith)
  nlinarith
 ·simpa only [zero_mul] using s6 (X ω - μ)
lemma PJ {Ω:Type*} [Fn Ω] [No Ω] (X:Ω→ ℝ) (a:ℝ) (h:(𝔼 ω,X ω) < a):∃ ω,X ω < a :=by obtain ⟨ω,_,hω⟩:=Finset.exists_lt_of_expect_lt Finset.univ_nonempty h;exact ⟨ω,hω⟩
lemma NM {I D:Type*} [Fn I] [De I] [Fn D] [No D] (b:I→ D→ ℝ) (p:I→ ℝ) (hp:∀ i,(𝔼 d,b i d)=p i):(𝔼 ω:I→ D,((∑ i,b i (ω i)) - ∑ i,p i)^2)=∑ i,(𝔼 d,(b i d-p i)^2):=by
 classical
 let X:I→ D→ ℝ:=fun i d=>b i d-p i
 have hzero (i:I):(𝔼 d,X i d)=0 :=by simp [X,eb,hp]
 have dO (i j:I):(𝔼 ω:I→ D,X i (ω i)*X j (ω j))=if i=j then (𝔼 d,(X i d)^2) else 0:=by
  by_cases hij:i=j
  ·subst j
   simp only [← sq]
   exact Ro i (fun d=>(X i d)^2)
  ·rw [ie hij,NK i j hij,hzero,zero_mul]
 calc
  _=𝔼 ω:I→ D,∑ i,∑ j,X i (ω i)*X j (ω j) :=by apply ee rf;intro ω _;rw [← sD,sq,Finset.sum_mul_sum]
  _=∑ i,∑ j,𝔼 ω:I→ D,X i (ω i)*X j (ω j) :=by rw [ep];congr 1;ext i;rw [ep]
  _=_:=by simp [dO,X]
lemma KD {I D:Type*} [Fn I] [De I] [Fn D] [No D] (b:I→ D→ ℝ) (p:I→ ℝ) (hb:∀ i d,b i d=0∨b i d=1) (hp:∀ i,(𝔼 d,b i d)=p i):(𝔼 ω:I→ D,((∑ i,b i (ω i)) - ∑ i,p i)^2)≤∑ i,p i:=by
 classical
 rw [NM b p hp];apply sm;intro i _
 have heq:(𝔼 d,(b i d-p i)^2)=p i-(p i)^2:=by
  calc
   _=𝔼 d,(b i d-2*p i*b i d+(p i)^2):=by
    apply ee rf;intro d _
    rcases hb i d with h | h <;> rw [h] <;> ring
   _=_ :=by rw [ea,eb,← mx,hp];simp only [fx];ring
 rw [heq];linarith [s6 (p i)]
lemma N4 {A I D:Type*} [Fn A] [Fn I] [De I] [Fn D] [No D] (e:A ↪ I) (f:A→ D→ ℝ):(𝔼 ω:I→ D,∏ a,f a (ω (e a)))=∏ a,𝔼 d,f a d:=by
 classical
 let F:I→ D→ ℝ:=fun i d=>Function.extend e (fun a=>f a d) (fun _=>1) i
 have gV (a:A) (d:D):F (e a) d=f a d:=e.injective.extend_apply _ _ _
 have JN (i:I) (hi:i∉ra e) (d:D):F i d=1:=Function.extend_apply' _ _ _ hi
 have GQ (ω:I→ D):(∏ a,f a (ω (e a)))=∏ i,F i (ω i):=Fj e e.injective _ _ (fun i hi=>JN i hi _) (fun a=>(gV _ _).symm)
 have YV:(∏ a,𝔼 d,f a d)=∏ i,𝔼 d,F i d:=by
  apply Fj e e.injective
  ·intro i hi;simp only [JN i hi,fx]
  ·intro a;simp only [gV]
 simp_rw [GQ,YV]
 exact Ia F
section ProjectiveLines
variable {K V:Type*} [Fl K] [Ad V] [Md K V]
def I5 (a z:V) (d:Pr K V):Prop:=∃ t:K,a+t • d.rep=z
def B4 (a z:V) (d:Pr K V):Prop:=z≠a∧I5 a z d
lemma NB (a z:V) (KR:z≠a) (d:Pr K V):B4 a z d↔d=Pj K (z-a) (sub_ne_zero.mpr KR):=by
 have hd:=d.mk_rep
 rw [B4,and_iff_right KR];constructor
 ·rintro ⟨t,ht⟩
  rw [← hd,Pc]
  have ht':t • d.rep=z-a:=by rw [← ht];abel
  have Uk:t≠0:=by intro h;simp [h] at ht;exact KR ht.symm
  refine ⟨t⁻¹,?_⟩
  rw [← ht',sF,i1 Uk,os]
 ·intro h
  have hh:=(Pc K (z-a) d.rep (sub_ne_zero.mpr KR) d.rep_nonzero).mp (h.symm.trans hd.symm)
  obtain ⟨t,ht⟩:=hh
  exact ⟨t,by rw [ht];abel⟩
lemma Rg (a:V) (d:Pr K V):Ij (fun t:K=>a+t • d.rep) :=by intro t u h;exact smul_left_injective K d.rep_nonzero (al h)
lemma KN [Fn (Pr K V)] (a z:V) (KR:z≠a):(𝔼 d:Pr K V,if B4 a z d then (1:ℝ) else 0)=1 / Ft (Pr K V):=by
 classical
 simp only [NB a z KR,Fq,sO,me,iu]
end ProjectiveLines
section CycleCount
variable {A K V:Type*} [Fl K] [Ad V] [Md K V]
def FY (σ:A→ A) (p:A→ V) (t:A→ K) (a:A):V:=p a+t a • (p (σ a)-p a)
def BF (S:Fs V) (σ:A→ A) :=
 {c:(A→ V) × (A→ K) // Ij c.1 ∧
  (∀ a,c.1 (σ a)≠c.1 a) ∧
  (∀ a,FY σ c.1 c.2 a∈S) ∧
  Ij (FY σ c.1 c.2)}
instance [Fn A] [Fn K] [Fn V] (S:Fs V) (σ:A→ A) :
 Fn (BF (K:=K) S σ):=by unfold BF;infer_instance
namespace BF
variable {S:Fs V} {σ:A→ A}
def marks (c:BF (K:=K) S σ):A ↪ S where
 toFun a:=⟨FY σ c.val.1 c.val.2 a,c.property.2.2.1 a⟩
 inj':=fun _ _ h=>c.property.2.2.2 (cn Sb h)
def Dy (c:BF (K:=K) S σ) (a:A):Pr K V:=Pj K (c.val.1 (σ a)-c.val.1 a) (sub_ne_zero.mpr (c.property.2.1 a))
def Vl (c:BF (K:=K) S σ) (ω:S→ Pr K V):Prop:=∀ a,ω (c.marks a)=c.Dy a
lemma UD [Fn A] [Fn (Pr K V)] [Nn V] (c:BF (K:=K) S σ):(𝔼 ω:S→ Pr K V,if c.Vl ω then (1:ℝ) else 0)=(1 / Ft (Pr K V):ℝ) ^ Ft A:=by
 calc
  _=𝔼 ω:S→ Pr K V,∏ a,if ω (c.marks a)=c.Dy a then (1:ℝ) else 0:=by
   apply ee rf;intro ω _;rw [Fintype.prod_boole]
   by_cases h:∀ a:A,ω (c.marks a)=c.Dy a
   ·rw [ip h]
    exact ip h
   ·rw [ie h]
    exact ie h
  _=∏ a,(𝔼 d:Pr K V,if d=c.Dy a then (1:ℝ) else 0):=by
   exact N4 (D:=Pr K V) c.marks
    (fun a d=>if d=c.Dy a then (1:ℝ) else 0)
  _=_ :=by simp only [Fq,sO,me,iu,pc,cd]
end BF
def GB [Fn A] [Fn K] [Fn V] (S:Fs V) (σ:A→ A) (ω:S→ Pr K V):Fs (BF (K:=K) S σ):=ui.filter (fun c=>c.Vl ω)
lemma PH [Fn A] [Fn K] [Fn V] [Fn (Pr K V)] [Nn V] (S:Fs V) (σ:A→ A):(𝔼 ω:S→ Pr K V,((GB S σ ω).card:ℝ))≤(Ft V:ℝ)^Ft A*(Ft K:ℝ)^Ft A*(1 / Ft (Pr K V):ℝ)^Ft A:=by
 have G6:Ft (BF (K:=K) S σ) ≤ Ft V ^ Ft A*Ft K ^ Ft A:=by
  simpa [BF] using fc
   (fun c:(A→ V) × (A→ K)=>Ij c.1∧(∀ a,c.1 (σ a)≠c.1 a)∧(∀ a,FY σ c.1 c.2 a∈S)∧Ij (FY σ c.1 c.2))
 calc
  _=∑ c:BF (K:=K) S σ,𝔼 ω:S→ Pr K V,if c.Vl ω then (1:ℝ) else 0 :=by simp only [GB,← sE];exact ep _ _ _
  _=(Ft (BF (K:=K) S σ):ℝ)*(1 / Ft (Pr K V):ℝ)^Ft A :=by simp only [BF.UD,sn,cd,nm]
  _≤_:=by
   apply mj _ (by positivity)
   exact_mod_cast G6
end CycleCount
section Degrees
variable {K V:Type*} [Fl K] [Ad V] [Md K V]
 [Fn (Pr K V)] [Nn V]
def Dn (S:Fs V) (ω:S→ Pr K V) (z:V):ℕ:=(ui.filter (fun a:S=>B4 a.val z (ω a))).card
def CP (S:Fs V) (z:V):ℝ:=∑ a:S,if z≠a.val then 1 / (Ft (Pr K V):ℝ) else 0
omit [Nn V] in
lemma Ra (S:Fs V) (z:V):CP (K:=K) S z=(S.erase z).card / (Ft (Pr K V):ℝ):=by
 rw [CP,← sM S (fun _=>If) (fun a:V=>if z≠a then 1 / (Ft (Pr K V):ℝ) else 0)]
 rw [← sv]
 have hf:S.filter (fun a=>z≠a)=S.erase z :=by ext a;simp [ne_comm,and_comm]
 rw [hf];simp [dv]
lemma MV (S:Fs V) (z:V):(𝔼 ω:S→ Pr K V,((Dn S ω z:ℝ)-CP (K:=K) S z)^2) ≤ CP (K:=K) S z:=by
 let b:S→ Pr K V→ ℝ:=fun a d =>
  if B4 a.val z d then 1 else 0
 let p:S→ ℝ:=fun a=>if z≠a.val then
  1 / (Ft (Pr K V):ℝ) else 0
 have hp (a:S):(𝔼 d,b a d)=p a:=by
  by_cases ha:z=a.val
  ·simp [b,p,ha,B4]
  ·simp only [p,ip ha,b];exact KN a.val z ha
 have h:=KD b p (by intro a d;simp only [b];split_ifs <;> simp) hp
 simpa only [b,p,sE,Dn,CP] using h
lemma PG [Fn V] (S:Fs V) (T:ℕ) (μ:ℝ) (hμ:0<μ) (hT:2*(T:ℝ)≤μ) (X6:∀ z:V,μ ≤ CP (K:=K) S z):(𝔼 ω:S→ Pr K V,((ui.filter (fun z:V=>Dn S ω z < T)).card:ℝ))≤4*(Ft V:ℝ) / μ:=by
 have X4 (z:V):(𝔼 ω:S→ Pr K V,if Dn S ω z < T then (1:ℝ) else 0)≤4 / μ:=by
  have hz:=X6 z
  have hm:0 < CP (K:=K) S z:=hμ.trans_le hz
  have ht:(T:ℝ) < CP (K:=K) S z:=by linarith
  have gj:=N5 (fun ω:S→ Pr K V =>
   (Dn S ω z:ℝ)) (CP (K:=K) S z) (T:ℝ) ht
  have iY:=MV (K:=K) S z
  have f8:0<(CP (K:=K) S z-(T:ℝ))^2:=sq_pos_of_pos (by linarith)
  have j4:CP (K:=K) S z / (CP (K:=K) S z-(T:ℝ))^2≤4 / μ:=by
   apply (de f8 hμ).mpr
   have hbound:2*(T:ℝ) ≤ CP (K:=K) S z:=hT.trans hz
   have j9:0 ≤ CP (K:=K) S z-2*(T:ℝ):=by linarith
   have im:=s6 (CP (K:=K) S z-2*(T:ℝ))
   have GQ:=m2 j9 (show 0≤(T:ℝ) by positivity)
   have hmμ:=mf hz hm.le
   nlinarith
  have h:=gj.trans ((div_le_div_of_nonneg_right iY f8.le).trans j4)
  simpa only [Nat.cast_lt] using h
 simp only [← sE];rw [ep]
 calc
  _≤∑ z:V,(4 / μ:ℝ):=sm (fun z _=>X4 z)
  _=_:=by simp;ring
end Degrees
def Bu {A B:Type*} (R:A→ B→ Prop):Sm (A ⊕ B) where
 Adj x y:=match x,y with
  | .inl a,.inr b=>R a b
  | .inr b,.inl a=>R a b
  | _,_=>fl
 symm:=⟨by intro x y;cases x <;> cases y <;> simp⟩
 loopless:=⟨by intro x;cases x <;> simp⟩
def IT {A B:Type*} (R:A→ B→ Prop):(Bu R).Coloring Bo :=
 {toFun:=Sum.elim (fun _=>false) (fun _=>true)
  map_rel':=by intro x y h;cases x <;> cases y <;> simp_all [Bu]}
lemma DQ {A B:Type*} (R:A→ B→ Prop) {a:A} {v:A ⊕ B} (w:(Bu R).Walk (.inl a) v) (k:ℕ) (hk:2*k ≤ w.length):∃ b:A,w.getVert (2*k)=.inl b:=by
 have h:=(IT R).even_length_iff_congr (w.take (2*k))
 rw [Sx,inf_eq_left.mpr hk] at h
 have he:Even (2*k):=⟨k,by omega⟩
 have hh:=h.mp he
 cases hv : w.getVert (2*k) with
 | inl b=>exact ⟨b,rf⟩
 | inr b=>simp [hv,IT] at hh
lemma GT {A B:Type*} (R:A→ B→ Prop) {a:A} {v:A ⊕ B} (w:(Bu R).Walk (.inl a) v) (k:ℕ) (hk:2*k+1 ≤ w.length):∃ b:B,w.getVert (2*k+1)=.inr b:=by
 obtain ⟨a',ha⟩:=DQ R w k (by omega)
 have h:=w.adj_getVert_succ (by omega:2*k < w.length)
 rw [ha] at h
 cases hv : w.getVert (2*k+1) with
 | inl b=>rw [hv] at h;exact h.elim
 | inr b=>exact ⟨b,rf⟩
lemma FQ {A B:Type*} (R:A→ B→ Prop) {a:A} (w:(Bu R).Walk (.inl a) (.inl a)) (hw:w.IsCycle):∃ (s:ℕ) (_:2 ≤ s) (p:Fi s→ A) (l:Fi s→ B),w.length=2*s∧Ij p∧Ij l∧∀ i,R (p i) (l i)∧R (p (fi s i)) (l i):=by
 have he:=((IT R).even_length_iff_congr w).mpr If
 obtain ⟨s,hs⟩:=he
 have hlen:w.length=2*s:=by omega
 have kQ:2 ≤ s:=by have:=hw.three_le_length;omega
 let p:Fi s→ A:=fun i=>(DQ R w i.val (by omega)).choose
 let l:Fi s→ B:=fun i=>(GT R w i.val (by omega)).choose
 have hp (i:Fi s):w.getVert (2*i.val)=.inl (p i):=(DQ R w i.val (by omega)).choose_spec
 have hl (i:Fi s):w.getVert (2*i.val+1)=.inr (l i):=(GT R w i.val (by omega)).choose_spec
 have ds (i:Fi s):w.getVert (2*i.val+2)=.inl (p (fi s i)):=by
  have hv:(fi s i).val=(i.val+1)%s:=by
   have io:1 < s:=by omega
   simp [fR,Fin.add_def,md io]
  by_cases hi:i.val+1 < s
  ·rw [md hi] at hv
   simpa only [hv,mul_add,mo] using hp (fi s i)
  ·have hi':i.val+1=s:=by omega
   have hv':(fi s i).val=0:=by rw [hi',m4] at hv;exact hv
   have hzero:=hp (fi s i)
   rw [hv',mul_zero,SV] at hzero
   rw [show 2*i.val+2=w.length by omega,Sz]
   exact hzero
 refine ⟨s,kQ,p,l,hlen,?_,?_,?_⟩
 ·intro i j hij
  apply Fe
  have heq:w.getVert (2*i.val)=w.getVert (2*j.val):=by rw [hp,hp,hij]
  have hh:=hw.getVert_injOn' (by change 2*i.val ≤ w.length-1;omega)
   (by change 2*j.val ≤ w.length-1;omega) heq
  omega
 ·intro i j hij
  apply Fe
  have heq:w.getVert (2*i.val+1)=w.getVert (2*j.val+1):=by rw [hl,hl,hij]
  have hh:=hw.getVert_injOn' (by change 2*i.val+1 ≤ w.length-1;omega)
   (by change 2*j.val+1 ≤ w.length-1;omega) heq
  omega
 ·intro i
  have h₀:=w.adj_getVert_succ (by omega:2*i.val < w.length)
  have h₁:=w.adj_getVert_succ (by omega:2*i.val+1 < w.length)
  rw [hp,hl] at h₀
  rw [hl,show 2*i.val+1+1=2*i.val+2 by omega,ds] at h₁
  exact ⟨h₀,h₁⟩
lemma Ik {A B:Type*} (R:A→ B→ Prop) {a:A ⊕ B} (w:(Bu R).Walk a a) (hw:w.IsCycle):∃ (s:ℕ) (_:2 ≤ s) (p:Fi s→ A) (l:Fi s→ B),w.length=2*s∧Ij p∧Ij l∧∀ i,R (p i) (l i)∧R (p (fi s i)) (l i):=by
 cases a with
 | inl a=>exact FQ R w hw
 | inr b =>
  have hn:0 < w.length:=by have:=hw.three_le_length;omega
  have ha:=w.adj_getVert_succ hn
  rw [SV] at ha
  cases hv : w.getVert 1 with
  | inr c=>rw [hv] at ha;exact ha.elim
  | inl a =>
   have hm:Sum.inl a∈w.support:=hv ▸ w.getVert_mem_support 1
   obtain ⟨s,hs,p,l,hlen,hp,hl,h⟩:=FQ R (w.rotate (.inl a) hm) (hw.rotate hm)
   exact ⟨s,hs,p,l,by simpa using hlen,hp,hl,h⟩
section EncodingIncidence
variable {K V:Type*} [Fl K] [Ad V] [Md K V]
lemma T9 (a z z':V) (d:Pr K V) (gK:z'≠z) (hz:I5 a z d) (hz':I5 a z' d):∃ t:K,a=z+t • (z'-z)∧d=Pj K (z'-z) (sub_ne_zero.mpr gK):=by
 obtain ⟨u,hu⟩:=hz;obtain ⟨v,hv⟩:=hz'
 have JE:z'-z=(v-u) • d.rep:=by rw [← hu,← hv,sub_smul];abel
 have gM:v-u≠0 :=by intro h;rw [h,zero_smul] at JE;exact gK (s7.mp JE)
 refine ⟨-u / (v-u),?_,?_⟩
 ·rw [JE,sF,div_mul_cancel₀ _ gM,neg_smul,← hu]
  abel
 ·rw [← d.mk_rep,Pc]
  refine ⟨(v-u)⁻¹,?_⟩
  rw [JE,sF,i1 gM,os]
end EncodingIncidence
lemma Rn {s:ℕ} (hs:2 ≤ s) (i:Fi s):fi s i≠i:=by
 intro hi
 have io:1 < s:=by omega
 have he:=cn Fin.val hi
 have hv:(fi s i).val=(i.val+1)%s :=by simp [fR,Fin.add_def,md io]
 rw [hv] at he
 by_cases h:i.val+1 < s
 ·rw [md h] at he;omega
 ·have hi':i.val+1=s:=by omega
  rw [hi',m4] at he;omega
section Alteration
variable {K V:Type*} [Fl K] [Ad V] [Md K V]
lemma K0 {S:Fs V} (ω:S→ Pr K V) {s:ℕ} (hs:2 ≤ s) (p:Fi s→ V) (l:Fi s→ S) (hp:Ij p) (hl:Ij l) (h:∀ i,B4 (l i).val (p i) (ω (l i))∧B4 (l i).val (p (fi s i)) (ω (l i))):∃ c:BF (K:=K) S (fi s),c.Vl ω∧∀ i,c.marks i=l i:=by
 have az (i:Fi s):p (fi s i)≠p i:=hp.ne (Rn hs i)
 have hex (i:Fi s):=T9 (l i).val (p i) (p (fi s i)) (ω (l i))
  (az i) (h i).1.2 (h i).2.2
 let t:Fi s→ K:=fun i=>(hex i).choose
 have ht (i:Fi s):FY (fi s) p t i=(l i).val:=(hex i).choose_spec.1.symm
 let c:BF (K:=K) S (fi s) :=
  ⟨(p,t),hp,az,(fun i=>ht i ▸ (l i).property),by
   intro i j hij;apply hl;apply Su
   simpa only [ht] using hij⟩
 have hc (i:Fi s):c.marks i=l i:=Su (ht i)
 refine ⟨c,?_,hc⟩
 intro i;rw [hc];exact (hex i).choose_spec.2
variable [Fn K] [Fn V]
def BS (S:Fs V) (ω:S→ Pr K V):Fs S:=(Ic 2 6).biUnion fun s =>
  (GB S (fi s) ω).biUnion fun c=>ui.image c.marks
lemma P7 (S:Fs V) (ω:S→ Pr K V):(BS S ω).card≤6*∑ s∈Ic 2 6,(GB S (fi s) ω).card:=by
 apply Finset.card_biUnion_le.trans
 calc
  _≤∑ s∈Ic 2 6,6*(GB S (fi s) ω).card:=by
   apply sm;intro s hs;apply Finset.card_biUnion_le.trans
   calc
    _≤∑ _c∈GB S (fi s) ω,6:=by
     apply sm;intro c _
     have G6:(ui.image c.marks).card ≤ s :=by exact ck.trans (by simp)
     exact G6.trans (Finset.mem_Icc.mp hs).2
    _=_:=by simp [mc]
  _=_:=by rw [m1]
def FH (S:Fs V) (ω:S→ Pr K V):={a:S // a∉BS S ω}
lemma U5 (S:Fs V) (ω:S→ Pr K V) (a:V ⊕ FH S ω) (w:(Bu (fun z (i:FH S ω)=>B4 i.val.val z (ω i.val))).Walk a a) (hw:w.IsCycle):12 < w.length:=by
 by_contra hlen;obtain ⟨s,hs,p,l,heq,hp,hl,h⟩:=Ik _ w hw
 have kP:s≤6:=by omega
 let l':Fi s→ S:=fun i=>(l i).val
 have hl':Ij l' :=by intro i j hh;apply hl;exact Su hh
 obtain ⟨c,hc,N8⟩:=K0 ω hs p l' hp hl' h
 let i:Fi s:=⟨0,by omega⟩
 have XZ:c.marks i∈BS S ω:=by
  apply Finset.mem_biUnion.mpr
  refine ⟨s,Finset.mem_Icc.mpr ⟨hs,kP⟩,?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨c,mm.mpr ⟨me _,hc⟩,?_⟩
  exact mg.mpr ⟨i,me _,rf⟩
 rw [N8] at XZ;exact (l i).property XZ
end Alteration
section Exceptional
variable {K V:Type*} [Fl K] [Ad V] [Md K V]
variable [Fn K] [Fn V]
instance (S:Fs V) (ω:S→ Pr K V):Fn (FH S ω):=by
 unfold FH
 infer_instance
def GM (a:V) (d:Pr K V):Fs V:=ui.image (fun t:K=>a+t • d.rep)
omit [Fn V] in
lemma P4 (a z:V) (d:Pr K V):z∈GM a d↔I5 a z d :=by simp only [GM,mg,me,tu,I5]
omit [Fn V] in
lemma Om (a:V) (d:Pr K V):(GM a d).card=Ft K :=by exact (Finset.card_image_iff.mpr (Rg a d).injOn).trans (cd)
def J8 (S:Fs V) (ω:S→ Pr K V):Fs V:=(BS S ω).biUnion (fun a=>GM a.val (ω a))
lemma Ok (S:Fs V) (ω:S→ Pr K V):(J8 S ω).card ≤ Ft K*(BS S ω).card :=by apply Finset.card_biUnion_le.trans;simp only [Om,sn,nm,Nat.cast_id];exact l3 (mA _ _)
def D2 (S:Fs V) (ω:S→ Pr K V) (T:ℕ):Fs V:=ui.filter (fun z=>Dn S ω z < T)∪J8 S ω
lemma KO (S:Fs V) (ω:S→ Pr K V) (T:ℕ):(D2 S ω T).card≤(ui.filter (fun z=>Dn S ω z < T)).card+Ft K*(BS S ω).card:=(Finset.card_union_le _ _).trans (a9 (Ok S ω) _)
def I8 (S:Fs V) (ω:S→ Pr K V) (z:V):Fs (FH S ω):=ui.filter (fun a=>B4 a.val.val z (ω a.val))
lemma Oc (S:Fs V) (ω:S→ Pr K V) (z:V) (hz:z∉J8 S ω) (a:S) (ha:B4 a.val z (ω a)):a∉BS S ω :=by intro XZ;apply hz;exact Finset.mem_biUnion.mpr ⟨a,XZ,(P4 a.val z (ω a)).mpr ha.2⟩
lemma Nz (S:Fs V) (ω:S→ Pr K V) (z:V) (hz:z∉J8 S ω):(I8 S ω z).card=Dn S ω z:=by
 let e:{a:FH S ω // B4 a.val.val z (ω a.val)} ≃
    {a:S // B4 a.val z (ω a)} :=
  {toFun:=fun a=>⟨a.val.val,a.property⟩
   invFun:=fun a=>⟨⟨a.val,Oc S ω z hz a.val a.property⟩,a.property⟩
   left_inv:=fun a=>rf
   right_inv:=fun a=>rf}
 have h:=Fp e
 simpa only [Fr,Dn,I8] using h
lemma KI (S:Fs V) (ω:S→ Pr K V) (T:ℕ) (z:V) (hz:z∉D2 S ω T):T≤(I8 S ω z).card:=by
 have hz':=not_or.mp ((Finset.mem_union).not.mp hz)
 rw [Nz S ω z hz'.2]
 have hh:=hz'.1
 simpa only [mm,me,tu,not_lt] using hh
lemma Ux (S:Fs V) (ω:S→ Pr K V):Ft (FH S ω)=S.card-(BS S ω).card :=by change Ft {a:S // ¬ a∈BS S ω}=_;rw [Fb];simp
end Exceptional
section AlterationMean
variable {K V:Type*} [Fl K] [Ad V] [Md K V]
 [Fn K] [Fn V] [Nn V] [Fn (Pr K V)]
lemma NL (S:Fs V) (q:ℝ) (Oz:∀ s∈Ic 2 6,(Ft V:ℝ)^s*(Ft K:ℝ)^s*(1 / Ft (Pr K V):ℝ)^s ≤ q^12):(𝔼 ω:S→ Pr K V,((BS S ω).card:ℝ))≤30*q^12:=by
 have X4 (ω:S→ Pr K V):((BS S ω).card:ℝ)≤6*∑ s∈Ic 2 6,((GB S (fi s) ω).card:ℝ) :=by exact_mod_cast P7 S ω
 calc
  _≤𝔼 ω:S→ Pr K V,6*∑ s∈Ic 2 6,((GB S (fi s) ω).card:ℝ):=e7 (fun ω _=>X4 ω)
  _=6*∑ s∈Ic 2 6,𝔼 ω:S→ Pr K V,((GB S (fi s) ω).card:ℝ) :=by rw [← mx,ep]
  _≤6*∑ _s∈Ic 2 6,q^12:=by
   apply mf _ (by norm_num)
   apply sm;intro s hs
   have hh:=PH (K:=K) S (fi s)
   simp only [Fy] at hh;exact hh.trans (Oz s hs)
  _=30*q^12:=by norm_num [sn];ring
lemma Mq (S:Fs V) (r T:ℕ) (μ B:ℝ) (hμ:0<μ) (hT:2*(T:ℝ)≤μ) (X6:∀ z:V,μ ≤ CP (K:=K) S z)
  (XZ:(𝔼 ω:S→ Pr K V,((BS S ω).card:ℝ)) ≤ B)
  (Tq:8*(Ft V:ℝ)+16*r*(Ft V:ℝ)/μ+r*(4*(Ft K:ℝ)+1)*B<(S.card:ℝ)*r) :
  ∃ ω:S→ Pr K V,4*(2*Ft V+r*(D2 S ω T).card) < Ft (FH S ω)*r:=by
 let cost:(S→ Pr K V)→ ℝ:=fun ω =>
  4*r*((ui.filter (fun z:V=>Dn S ω z < T)).card:ℝ) +
  r*(4*(Ft K:ℝ)+1)*((BS S ω).card:ℝ)
 have f7:(𝔼 ω,cost ω)≤16*r*(Ft V:ℝ)/μ+r*(4*(Ft K:ℝ)+1)*B:=by
  simp only [cost,ea,← mx]
  have jg:=PG (K:=K) S T μ hμ hT X6
  have h₁:=mf jg (show 0≤4*(r:ℝ) by positivity)
  have h₂:=mf XZ
   (show 0≤(r:ℝ)*(4*(Ft K:ℝ)+1) by positivity)
  convert a3 h₁ h₂ using 2 <;> first | rfl | ring
 obtain ⟨ω,hω⟩:=PJ cost ((S.card:ℝ)*r-8*Ft V)
  (f7.trans_lt (by linarith))
 refine ⟨ω,?_⟩
 have hE:=KO S ω T
 have hD:(BS S ω).card ≤ S.card:=(cu _).trans_eq (ft _)
 have hN:=Ux S ω
 have hN':(Ft (FH S ω):ℝ)=S.card-(BS S ω).card :=by rw [hN,cx hD]
 have hE':((D2 S ω T).card:ℝ)≤(ui.filter (fun z:V=>Dn S ω z < T)).card+(Ft K:ℝ)*(BS S ω).card:=by exact_mod_cast hE
 have nz:=mf hE' (show 0≤4*(r:ℝ) by positivity)
 have hh:4*(2*(Ft V:ℝ)+r*(D2 S ω T).card)<(Ft (FH S ω):ℝ)*r :=by dsimp [cost] at hω;rw [hN'];nlinarith
 exact_mod_cast hh
end AlterationMean
lemma Ie {q:ℝ} (hq:2 ≤ q):q^19≤∑ i∈rn 20,q^i∧∑ i∈rn 20,q^i≤2*q^19:=by
 have bX:0 < q:=by linarith
 constructor
 ·exact Finset.single_le_sum (fun i _=>pe bX.le i) (by norm_num)
 ·have hg:=geom_sum_mul q 20
  have hp:q^20=q^19*q:=by ring
  have hh:2*q^19*(q-1)≥q^20-1:=by
   rw [hp]
   nlinarith [m2 (pe bX.le 19) (show 0 ≤ q-2 by linarith)]
  exact (mul_le_mul_iff_left₀ (show 0 < q-1 by linarith)).mp (by nlinarith [hg])
lemma PL {q J:ℝ} (hq:1 ≤ q) (hJ:q^19 ≤ J) {s:ℕ} (hs:s≤6):(q^20)^s*q^s*(1/J)^s ≤ q^12:=by
 have bX:0 < q:=by linarith
 have mJ:0 < J:=(pow_pos bX 19).trans_le hJ
 have hf:q^20*q / J ≤ q^2:=by
  apply (div_le_iff₀ mJ).mpr
  have hj:=mf hJ (s6 q)
  convert hj using 1;ring
 calc
  _=(q^20*q/J)^s:=by simp only [div_pow,mul_pow,one_pow];ring
  _≤(q^2)^s:=pl (by positivity) hf s
  _=q^(2*s):=by rw [pow_mul]
  _ ≤ q^12:=pg hq (by omega)
lemma Mh {q d r M:ℝ} (hd:1 ≤ d) (hr:r=200*d) (hq:1000*d*r^2 ≤ q) (hM:q^20 ≤ d*M):0 < q/(4*d)∧8*r^2 ≤ q/(4*d)∧8*q^20+16*r*q^20/(q/(4*d))+r*(4*q+1)*(30*q^12) < M*r:=by
 have k7:0 < d:=by linarith
 have np:1 ≤ r:=by rw [hr];linarith
 have nq:0 < r:=by linarith
 have gR:r ≤ r^2:=by nlinarith
 have fN:128*r*d ≤ q:=by
  calc
   _≤1000*d*r^2:=by nlinarith [mf gR k7.le]
   _ ≤ q:=hq
 have fM:300*r ≤ q:=by
  have h₁:300*r≤1000*d*r:=by nlinarith
  exact h₁.trans ((mf gR (by positivity:0≤1000*d)).trans hq)
 have kX:1 ≤ q:=by linarith
 have bX:0 < q:=by linarith
 have lQ:0<4*d:=by positivity
 refine ⟨by positivity,(le_div_iff₀ lQ).mpr ?_,?_⟩
 ·nlinarith [m2 k7.le (s6 r)]
 ·have Yi:16*r*q^20/(q/(4*d))=64*r*d*q^19:=by
   field_simp;ring
  have jI:2*(16*r*q^20/(q/(4*d))) ≤ q^20:=by
   rw [Yi]
   have h:=mj fN (pe bX.le 19)
   nlinarith only [h]
  have kV:q ≤ q^7:=by simpa using pg kX (show 1≤7 by norm_num)
  have hO:2*(r*(4*q+1)*(30*q^12)) ≤ q^20:=by
   calc
    _≤300*r*q^13:=by
     have hh:=m2 (show 0≤60*r*q^12 by positivity) (show 0 ≤ q-1 by linarith)
     nlinarith only [hh]
    _ ≤ q^7*q^13:=by gcongr;exact fM.trans kV
    _=q^20:=by ring
  have fh:200*q^20 ≤ M*r :=by rw [hr];nlinarith [hM]
  have Ou:0 < q^20:=pow_pos bX 20
  linarith
lemma MT {q:ℕ} (hq:200 ≤ q):(q:ℝ)^20≤(200:ℝ)^20*((q/100:ℕ):ℝ)^20:=by
 have hh:q≤200*(q/100):=by omega
 have hh':(q:ℝ)≤200*((q/100:ℕ):ℝ):=by exact_mod_cast hh
 have h:=pl (by positivity:(0:ℝ) ≤ q) hh' 20
 simpa only [mul_pow] using h
section DimensionTwenty
variable (q:ℕ) [Fa q.Prime]
def BZ (S:Fs (ZM q)):Fs (Fi 20→ ZM q):=Fintype.piFinset (fun _=>S)
omit [Fa q.Prime] in
lemma Km (S:Fs (ZM q)):(BZ q S).card=S.card^20 :=by simp [BZ,Fintype.card_piFinset]
lemma Ii [Fn (Pr (ZM q) (Fi 20→ ZM q))]:Ft (Pr (ZM q) (Fi 20→ ZM q))=∑ i∈rn 20,q^i:=by
 simpa only [cr,Zo] using
  Projectivization.card_of_finrank (ZM q) (Fi 20→ ZM q)
   (Module.finrank_fin_fun (ZM q))
variable [Fn (Pr (ZM q) (Fi 20→ ZM q))]
lemma T8 (hq:200 ≤ q) (S:Fs (ZM q)) (hS:S.card=q/100) (z:Fi 20→ ZM q):(q:ℝ)/(4*(200:ℝ)^20) ≤ CP (K:=ZM q) (BZ q S) z:=by
 classical
 have kW:(2:ℝ) ≤ q:=by exact_mod_cast (show 2 ≤ q by omega)
 have hJ:=Ie kW
 have dZ:(Ft (Pr (ZM q) (Fi 20→ ZM q)):ℝ)=∑ i∈rn 20,(q:ℝ)^i :=by rw [Ii];push_cast;rfl
 rw [← dZ] at hJ
 have gu:(0:ℝ) < Ft (Pr (ZM q) (Fi 20→ ZM q)):=by
  have hpow:(0:ℝ)<(q:ℝ)^19:=by positivity
  exact hpow.trans_le hJ.1
 have hM:(q:ℝ)^20≤(200:ℝ)^20*(BZ q S).card :=by rw [Km,hS,cw];exact MT hq
 have mG:2≤(BZ q S).card:=by
  rw [Km,hS]
  exact (show 2 ≤ q/100 by omega).trans (Nat.le_pow (by norm_num))
 have he:((BZ q S).card:ℝ)≤2*((BZ q S).erase z).card:=by
  by_cases hz:z∈BZ q S
  ·rw [c9 hz,cx (by omega),cy]
   have hh:(2:ℝ)≤(BZ q S).card:=by exact_mod_cast mG
   linarith
  ·rw [Finset.erase_eq_of_notMem hz]
   have hh:(0:ℝ)≤(BZ q S).card:=by positivity
   linarith
 rw [Ra]
 apply (de (by positivity:(0:ℝ)<4*(200:ℝ)^20) gu).mpr
 have h₁:=mf hJ.2 (show (0:ℝ) ≤ q by positivity)
 have h₂:=mf he (show (0:ℝ)≤(200:ℝ)^20 by positivity)
 calc
  _≤(q:ℝ)*(2*(q:ℝ)^19):=h₁
  _=2*(q:ℝ)^20:=by ring
  _≤2*((200:ℝ)^20*(BZ q S).card):=mf hM (by norm_num)
  _≤2*((200:ℝ)^20*(2*((BZ q S).erase z).card)):=mf h₂ (by norm_num)
  _=_:=by ring_nf;congr 3;ext i;simp
lemma Mg (r:ℕ) (hr:r=200*200^20) (PQ:200 ≤ q) (hq:1000*200^20*r^2 ≤ q) (S:Fs (ZM q)) (hS:S.card=q/100):∃ ω:BZ q S→ Pr (ZM q) (Fi 20→ ZM q),4*(2*Ft (Fi 20→ ZM q)+r*(D2 (BZ q S) ω (4*r^2)).card) < Ft (FH (BZ q S) ω)*r:=by
 have hM:(q:ℝ)^20≤(200:ℝ)^20*(BZ q S).card :=by rw [Km,hS,cw];exact MT PQ
 have hr':(r:ℝ)=200*(200:ℝ)^20:=by exact_mod_cast hr
 have hq':1000*(200:ℝ)^20*(r:ℝ)^2 ≤ q:=by exact_mod_cast hq
 have hn:=Mh (by norm_num:(1:ℝ)≤(200:ℝ)^20) hr' hq' hM
 have hJ:(q:ℝ)^19 ≤ Ft (Pr (ZM q) (Fi 20→ ZM q)):=by
  rw [Ii];push_cast
  exact (Ie (by exact_mod_cast (show 2 ≤ q by omega))).1
 have Oz:=NL (K:=ZM q) (BZ q S) (q:ℝ) (by
  intro s hs;simp only [Fd,Fy,Zo,cw]
  exact PL (by exact_mod_cast (show 1 ≤ q by omega)) hJ (Finset.mem_Icc.mp hs).2)
 apply Mq (BZ q S) r (4*r^2) ((q:ℝ)/(4*(200:ℝ)^20))
  (30*(q:ℝ)^12) hn.1
 ·simp only [Nat.cast_mul,Nat.cast_ofNat,cw]
  nlinarith only [hn.2.1]
 ·exact T8 q PQ S hS
 ·exact Oz
 ·simpa only [Fd,Fy,Zo,cw] using hn.2.2
end DimensionTwenty
structure AM (q r:ℕ) [Fa q.Prime] where
 Kg:Fs (ZM q)
 UZ:Kg.card=q/100
 G7:Type
 [labelFintype:Fn G7]
 Ut:G7→ Fi 20→ ZM q
 Dy:G7→ Pr (ZM q) (Fi 20→ ZM q)
 US:∀ i t,Ut i t∈Kg
 Jx:Ij Ut
 E6:Fs (Fi 20→ ZM q)
 degree:∀ z,z∉E6→ 4*r^2 ≤
  (ui.filter (fun i=>B4 (Ut i) z (Dy i))).card
 Xd:4*(2*q^20+r*E6.card) < Ft G7*r
 bQ:∀ a (w:(Bu (fun z i =>
  B4 (Ut i) z (Dy i))).Walk a a),w.IsCycle→ 12 < w.length
instance {q r:ℕ} [Fa q.Prime] (d:AM q r):Fn d.G7:=d.labelFintype
lemma Oh:∃ (q r:ℕ) (hq:q.Prime),let _:Fa q.Prime:=⟨hq⟩
   0 < r∧r < q∧100*100^20 ≤ r∧No (AM q r):=by
 classical
 let r:ℕ:=200*200^20
 obtain ⟨q,hq,Vg⟩:=ef (1000*200^20*r^2+400)
 let:Fa q.Prime:=⟨Vg⟩
 let:Fn (Pr (ZM q) (Fi 20→ ZM q)):=Fo _
 have PQ:200 ≤ q:=by omega
 have fL:1000*200^20*r^2 ≤ q:=by omega
 have hr:0 < r:=by norm_num [r]
 have it:r < q:=by
  have hh:r<1000*200^20*r^2+400:=by norm_num [r]
  exact hh.trans_le hq
 have kT:100*100^20 ≤ r:=by norm_num [r]
 obtain ⟨S,_,hS⟩:=er
  (s:=(ui:Fs (ZM q))) (n:=q/100) (by
   simpa only [cd,Zo] using di q 100)
 obtain ⟨ω,hω⟩:=Mg q r rf PQ fL S hS
 refine ⟨q,r,Vg,hr,it,kT,⟨?_⟩⟩
 exact
  {Kg:=S
   UZ:=hS
   G7:=FH (BZ q S) ω
   Ut:=fun i=>i.val.val
   Dy:=fun i=>ω i.val
   US:=fun i=>Fintype.mem_piFinset.mp i.val.property
   Jx:=fun _ _ h=>Su (Su h)
   E6:=D2 (BZ q S) ω (4*r^2)
   degree:=KI (BZ q S) ω (4*r^2)
   Xd:=by simpa only [Fd,Fy,Zo] using hω
   bQ:=U5 (BZ q S) ω }
namespace AM
variable {q r:ℕ} [Fa q.Prime] (d:AM q r)
lemma Ue:Ft d.G7 ≤ q^20:=by
 simpa only [Fd,Fy,Zo] using
  Fintype.card_le_of_injective d.Ut d.Jx
lemma OP:∃ z,z∉d.E6:=by
 classical
 by_contra! h
 have hE:d.E6=ui:=Finset.eq_univ_of_forall h
 have hc:d.E6.card=q^20:=by simp only [hE,cd,Fd,Fy,Zo]
 have hd:=d.Xd
 rw [hc] at hd
 have hm:=mB r d.Ue
 rw [mA (q^20) r] at hm;omega
lemma UF (hq:200 ≤ q):2*(20*(d.Kg.card-1)) < q-1 :=by rw [d.UZ];omega
end AM
end
end A5
end OAI
end
section
namespace OAI
namespace A5
def B0 {V:Type*} {G:Sm V} {a b:V} (p:G.Walk a b):Prop :=
 ∀ n,n+2 ≤ p.length→ p.getVert n≠p.getVert (n+2)
lemma B0.tail {V:Type*} {G:Sm V} {a b c:V} {e:G.Adj a b} {p:G.Walk b c} (h:B0 (p.cons e)):B0 p:=by
 intro n hn
 have hh:=h (n+1) (by simpa using ah hn 1)
 simpa only [sV,Nat.add_right_comm n 1 2] using hh
def IX {V W:Type*} {G:Sm V} {H:Sm W} (f:G →g H):Prop :=
 ∀ a b c,G.Adj a b→ G.Adj a c→ f b=f c→ b=c
lemma B0.map {V W:Type*} {G:Sm V} {H:Sm W} (f:G →g H) (hf:IX f) {a b:V} {p:G.Walk a b} (hp:B0 p):B0 (p.map f):=by
 intro n hn heq;simp only [SG] at hn;simp only [Sw] at heq;apply hp n hn;apply hf (p.getVert (n+1)) _ _
  (p.adj_getVert_succ (by omega)).symm (p.adj_getVert_succ (by omega)) heq
lemma O4 {V:Type*} {G:Sm V} {a b:V} (p:G.Walk a b) (hp:B0 p):p.IsPath∨∃ (c:V) (w:G.Walk c c),w.IsCycle∧w.length ≤ p.length:=by
 classical
 induction p with
 | nil=>exact On SimpleGraph.Walk.IsPath.nil
 | @cons a b c e p ih =>
  rcases ih hp.tail with XB | ⟨d,w,hw,hlen⟩
  ·by_cases ha:a∈p.support
   ·right
    let t:=p.takeUntil a ha
    have ht:t.IsPath:=XB.takeUntil ha
    have YW:s(a,b)∉t.edges:=by
     intro he
     have he':s(b,a)∈t.edges:=by simpa only [Sym2.eq_swap] using he
     have hlen:t.length=1:=ht.length_eq_one_of_mem_edges he'
     have Pp:p.getVert 1=a :=by change (p.takeUntil a ha).length=1 at hlen;simpa only [hlen] using p.getVert_length_takeUntil ha
     have bZ:=hp 0 (by
      simp only [Sh]
      have hh:=p.length_takeUntil_le_length ha
      change t.length ≤ p.length at hh
      omega)
     apply bZ;simpa only [SV,sV] using Pp.symm
    exact ⟨a,t.cons e,(Sm.Walk.cons_isCycle_iff _ _).mpr ⟨ht,YW⟩,ah (p.length_takeUntil_le_length ha) 1⟩
   ·exact On ((Sm.Walk.cons_isPath_iff _ _).mpr ⟨XB,ha⟩)
  ·exact Oi ⟨d,w,hw,hlen.trans (by simp)⟩
lemma Yx {V:Type*} {G:Sm V} (k:ℕ) (TF:∀ a (w:G.Walk a a),w.IsCycle→ k ≤ w.length) {a:V} (p:G.Walk a a) (DU:0 < p.length) (hp:B0 p):k ≤ p.length:=by
 rcases O4 p hp with XB | ⟨c,w,hw,hlen⟩
 ·have h:=Sm.Walk.length_eq_zero_iff.mpr (Sm.Walk.isPath_iff_nil.mp XB)
  omega
 ·exact (TF c w hw).trans hlen
lemma Hh {V W:Type*} {G:Sm V} {H:Sm W} (f:G →g H) (hf:IX f) (k:ℕ) (TF:∀ a (w:H.Walk a a),w.IsCycle→ k ≤ w.length) {a b:V} (az:a≠b) (heq:f a=f b) (p:G.Walk a b) (hp:B0 p):k ≤ p.length:=by
 have Ou:0 < p.length:=Nat.pos_iff_ne_zero.mpr (fun h=>az (p.eq_of_length_eq_zero h))
 let w:=(p.map f).copy rf heq.symm
 have hr:B0 w:=by
  intro n hn;simpa only [w,Sl,Sk] using
   (hp.map f hf n (by simpa only [w,Sl] using hn))
 simpa [w] using Yx k TF w (by simpa [w] using Ou) hr
lemma Gw {A B:Type*} (R:A→ B→ Prop) (a:A ⊕ B) (p:(Bu R).Walk a a) (hp:p.IsCycle):4 ≤ p.length:=by
 let c:(Bu R).Coloring Bo :=
  {toFun:=Sum.elim (fun _=>false) (fun _=>true)
   map_rel':=by intro x y h;cases x <;> cases y <;> simp_all [Bu]}
 have he:=(c.even_length_iff_congr p).mpr If
 have ht:=hp.three_le_length
 obtain ⟨n,hn⟩:=he;omega
lemma Og (r s:ℕ) (hs:r ≤ s):Ij (fun v:Fi r=>(v.val:ZM s)):=by
 intro v w h
 by_cases kM:s=0
 ·have:r=0:=by omega
  exact Fm (this ▸ v)
 ·let:NZ s:=⟨kM⟩
  apply Fe
  have hh:=cn ZMod.val h
  simpa only [ZMod.val_natCast,md (v.isLt.trans_le hs),md (w.isLt.trans_le hs)] using hh
structure Gi (I P B:Type*) (r:ℕ) (inc:P→ Fs I) where
 size:B→ ℕ
 Vm:∀ b,r ≤ size b
 labels:B→ Fs I
 Za:∀ b,{i // i∈labels b}→ ZM (size b)
 Ah:B→ P
 QU:∀ b i,i∈labels b→ i∈inc (Ah b)
 Ow:∀ b c i,Ah b=Ah c→ i∈labels b→ i∈labels c→ b=c
namespace Gi
variable {I P B:Type*} {r:ℕ} {inc:P→ Fs I} (d:Gi I P B r inc)
abbrev Kh:=I × Fi r × Fi r
abbrev Ki:=Σ b:B,Fi r × ZM (d.size b)
def ZS (x:Kh (I:=I) (r:=r)) (l:d.Ki):Prop:=∃ hi:x.1∈d.labels l.1,x.2.1=l.2.1∧l.2.2=d.Za l.1 ⟨x.1,hi⟩+(x.2.2.val:ZM (d.size l.1))
def link:Sm ((Kh (I:=I) (r:=r)) ⊕ d.Ki):=Bu d.ZS
def projection:d.link →g Bu (fun i z=>i∈inc z) where
 toFun:=Sum.map (fun x=>x.1) (fun l=>d.Ah l.1)
 map_rel':=by
  intro x y h
  cases x with
  | inl x=>cases y with
   | inl y=>exact h.elim
   | inr l=>obtain ⟨hi,_,_⟩:=h;exact d.QU l.1 x.1 hi
  | inr l=>cases y with
   | inr m=>exact h.elim
   | inl x=>obtain ⟨hi,_,_⟩:=h;exact d.QU l.1 x.1 hi
lemma cz:IX d.projection:=by
 intro a b c hab gY heq
 cases a with
 | inl x =>
  cases b with
  | inl y=>exact hab.elim
  | inr b =>
   cases c with
   | inl y=>exact gY.elim
   | inr c =>
    obtain ⟨i,u,v⟩:=x;obtain ⟨b,ub,j⟩:=b;obtain ⟨c,uc,k⟩:=c;obtain ⟨hi,ig,hj⟩:=hab;obtain ⟨hi',hui',hk⟩:=gY
    have VR:d.Ah b=d.Ah c:=Sum.inr.inj heq
    have hbc':=d.Ow b c i VR hi hi'
    subst c
    have hu:ub=uc:=ig.symm.trans hui'
    subst uc
    have Xw:j=k:=hj.trans hk.symm
    subst k;rfl
 | inr l =>
  cases b with
  | inr m=>exact hab.elim
  | inl x =>
   cases c with
   | inr m=>exact gY.elim
   | inl y =>
    obtain ⟨b,ub,j⟩:=l;obtain ⟨i,u,v⟩:=x;obtain ⟨i',u',v'⟩:=y
    have nx:i=i':=Sum.inl.inj heq
    subst i';obtain ⟨hi,hu,hj⟩:=hab;obtain ⟨hi',hu',hj'⟩:=gY
    have nj:u=u':=hu.trans hu'.symm
    subst u'
    have kB:(v.val:ZM (d.size b))=(v'.val:ZM (d.size b)):=al (hj.symm.trans hj')
    have hv:=Og r (d.size b) (d.Vm b) kB
    subst v';rfl
lemma KY (k:ℕ) (TF:∀ a (w:(Bu (fun i z=>i∈inc z)).Walk a a),w.IsCycle→ k ≤ w.length) (a:Kh (I:=I) (r:=r) ⊕ d.Ki)
  (p:d.link.Walk a a) (hp:p.IsCycle):k ≤ p.length:=by
 have Gz:B0 p:=by
  intro n hn he
  have h3:=hp.three_le_length
  by_cases gT:n=0
  ·subst n
   have he':p.getVert p.length=p.getVert 2:=by simpa using he
   have hh:=hp.getVert_injOn (by exact ⟨by omega,lr⟩)
    (by exact ⟨by omega,by omega⟩) he'
   omega
  ·have hh:=hp.getVert_injOn (by exact ⟨by omega,by omega⟩)
    (by exact ⟨by omega,hn⟩) he
   omega
 have N9:=Gz.map d.projection d.cz
 simpa using Yx k TF (p.map d.projection)
  (by have h3:=hp.three_le_length;simp only [SG];omega) N9
end Gi
end A5
namespace A5
structure Al (I B:Type*) (r:ℕ) where
 BN:B→ Bt I r
 MM:B
 ML:Fi r
namespace Al
variable {I B:Type*} {r:ℕ} (d:Al I B r)
abbrev UO:=I × Fi r × Fi r
abbrev SR:=Σ b:B,Fi r × ZM (d.BN b).s
abbrev SQ:=Σ b:B,Fi r × ZM (d.BN b).t
abbrev Edge:=UO (I:=I) (r:=r) ⊕ (d.SR ⊕ d.SQ)
def I1 (b:B) (i:(d.BN b).labels) (u v:Fi r):fe d.Edge:=fe.of (.inr (.inl ⟨b,u,((d.BN b).BA i).1+(v.val:ZM (d.BN b).s)⟩))*fe.of (.inl (i.val,u,v))*(fe.of (.inr (.inr ⟨b,v,((d.BN b).BA i).2+(u.val:ZM (d.BN b).t)⟩)))⁻¹
def Ty:d.Edge:=.inr (.inl ⟨d.MM,d.ML,0⟩)
def Tx:d.Edge:=.inr (.inr ⟨d.MM,d.ML,0⟩)
def QT:Se (fe d.Edge) :=
 {w | (∃ b i u v,w=d.I1 b i u v) ∨
  w=fe.of d.Ty∨w=fe.of d.Tx}
abbrev B3:=PresentedGroup d.QT
def edge (e:d.Edge):d.B3:=Ps e
def x (i:I) (u v:Fi r):d.B3:=d.edge (.inl (i,u,v))
def l (b:B) (u:Fi r) (j:ZM (d.BN b).s):d.B3:=d.edge (.inr (.inl ⟨b,u,j⟩))
def rr (b:B) (v:Fi r) (k:ZM (d.BN b).t):d.B3:=d.edge (.inr (.inr ⟨b,v,k⟩))
lemma G8 (b:B) (i:(d.BN b).labels) (u v:Fi r):d.x i u v=(d.l b u (((d.BN b).BA i).1+(v.val:ZM (d.BN b).s)))⁻¹*d.rr b v (((d.BN b).BA i).2+(u.val:ZM (d.BN b).t)):=by
 have h:=Pe (rels:=d.QT)
  (show d.I1 b i u v∈d.QT from On ⟨b,i,u,v,rf⟩)
 apply (en).mpr
 exact mD.mp (by simpa only [I1,ma,mv,edge,x,l,rr,Ps] using h)
lemma NV (b:B):(d.BN b).Relations d.x:=⟨d.l b,d.rr b,d.G8 b⟩
lemma QZ:d.edge d.Ty=1:=Pe (Oi (On rf))
lemma QY:d.edge d.Tx=1:=Pe (Oi (Oi rf))
lemma VO:Sr (ra d.edge)=⊤:=PresentedGroup.closure_range_of d.QT
end Al
def Xs {G:Type*} [Gr G] (S:Se G) (a:G):Si S →g Si S where
 toFun:=(a*·)
 map_rel':=by
  intro x y h
  exact (SimpleGraph.mulCayley_adj_mul_iff_right).mpr h
lemma GY {G:Type*} [Gr G] (S:Se G) (a:G) {b c:G} (h:(Si S).Reachable b c):(Si S).Reachable (a*b) (a*c):=h.map (Xs S a)
lemma K2 {G:Type*} [Gr G] (S:Se G) (hS:Sr S=⊤):(Si S).Connected:=by
 classical
 have Ze (g:G):(Si S).Reachable 1 g:=by
  have hg:g∈Sr S:=by rw [hS];exact Subgroup.mem_top _
  induction hg using Sc with
  | mem g hg =>
   by_cases h:1=g
   ·subst g;exact Sa _
   ·exact (SC S 1 g |>.mpr
    ⟨h,g,hg,On (oe g)⟩).reachable
  | one=>exact Sa _
  | mul a b _ _ ha hb =>
   exact ha.trans (by simpa using GY S a hb)
  | inv a _ ha =>
   have hh:=GY S a⁻¹ ha
   simpa using hh.symm
 exact ⟨fun a b=>(Ze a).symm.trans (Ze b)⟩
namespace Al
variable {I B:Type*} {r:ℕ} (d:Al I B r)
instance [Fn I] [Fn B]:Fn d.Edge:=by
 unfold Edge SR SQ
 infer_instance
lemma Rk [Fn I] [Fn B]:(ra d.edge).Finite:=f2 d.edge
lemma Cw:(Si (ra d.edge)).Connected:=K2 _ d.VO
end Al
end A5
namespace A5
section
open scoped BigOperators
local instance (α:Type*):De α:=Cl α
lemma Iw {T K:Type*} [Fn T] [Fl K] [Fn K] (a z:T→ K) (d:Pr K (T→ K)):z∈FX a d.rep↔B4 a z d:=by
 classical
 simp only [FX,mg,my,me,and_true];constructor
 ·rintro ⟨t,ht,rfl⟩
  refine ⟨?_,t,?_⟩
  ·intro h
   have hh:CH a d.rep t=CH a d.rep 0:=by
    rw [show CH a d.rep 0=a by ext t;simp [CH]]
    exact h
   exact ht (HO a d.rep d.rep_nonzero hh)
  ·rfl
 ·rintro ⟨hz,t,ht⟩
  refine ⟨t,?_,ht⟩
  intro he;subst t;simp only [zero_smul,ar] at ht;exact hz ht.symm
structure Lp (I:Type*) (r:ℕ) (A:Fs I) where
 zero:Bt I r
 one:Bt I r
 TV:Di zero.labels one.labels
 bR:zero.labels∪one.labels=A
namespace AM
variable {q r:ℕ} [Fa q.Prime] (d:AM q r)
def Db (z:Fi 20→ ZM q):Fs d.G7:=EA d.Ut (fun i=>(d.Dy i).rep) z
lemma Kl (z:Fi 20→ ZM q) (i:d.G7):i∈d.Db z↔B4 (d.Ut i) z (d.Dy i):=by
 classical
 simp only [Db,EA,mm,me,tu];exact Iw _ _ _
lemma Qk (z:Fi 20→ ZM q) (hz:z∉d.E6):4*r^2≤(d.Db z).card:=by
 convert d.degree z hz using 1
 congr 1;ext i;simp only [d.Kl,mm,me,tu]
abbrev Regular:={z:Fi 20→ ZM q // z∉d.E6}
abbrev IR:=d.Regular × Bo
instance:Fn d.Regular:=Fo _
def partition (hr:0 < r) (z:d.Regular):Lp d.G7 r (d.Db z):=by
 classical
 have hn:No (Lp d.G7 r (d.Db z)):=by
  obtain ⟨b₀,b₁,hd,hu⟩:=JY r hr (d.Db z)
   (d.Qk z z.property)
  exact ⟨⟨b₀,b₁,hd,hu⟩⟩
 exact Classical.choice hn
def BN (hr:0 < r) (b:d.IR):Bt d.G7 r:=if b.2 then (d.partition hr b.1).one else (d.partition hr b.1).zero
lemma OT (hr:0 < r) (b:d.IR) (i:d.G7) (hi:i∈(d.BN hr b).labels):i∈d.Db b.1:=by
 rw [← (d.partition hr b.1).bR]
 rcases b with ⟨z,e⟩
 cases e with
 | false=>exact Finset.mem_union_left _ hi
 | true=>exact Finset.mem_union_right _ hi
lemma R5 (hr:0 < r) (b c:d.IR) (i:d.G7) (hz:b.1.val=c.1.val) (hi:i∈(d.BN hr b).labels) (hi':i∈(d.BN hr c).labels):b=c:=by
 rcases b with ⟨z,e⟩
 rcases c with ⟨w,f⟩
 have hw:z=w:=Su hz
 subst w
 cases e <;> cases f
 ·rfl
 ·exact ((Finset.disjoint_left.mp (d.partition hr z).TV) hi hi').elim
 ·exact ((Finset.disjoint_left.mp (d.partition hr z).TV) hi' hi).elim
 ·rfl
def Ak (hr:0 < r):Al d.G7 d.IR r where
 BN:=d.BN hr
 MM:=(⟨d.OP.choose,d.OP.choose_spec⟩,false)
 ML:=⟨0,hr⟩
def Hm (hr:0 < r):Prop:=∀ i,CB ((d.Ak hr).x i)
lemma HR (hr:0 < r) (hq:r < q) (PQ:200 ≤ q) (fI:d.Hm hr):¬ GR (d.Ak hr).B3:=by
 classical
 apply Hn r q hq d.Kg d.Ut
  (fun i=>(d.Dy i).rep) d.US d.Jx
  (fun i=>(d.Dy i).rep_nonzero) (by simpa only [Fy] using d.UF PQ)
  d.E6 (d.Ak hr).x fI _ (by
   simpa only [Fd,Fy,Zo] using d.Xd)
 intro z hz
 let p:=d.partition hr ⟨z,hz⟩
 refine ⟨p.zero,p.one,p.TV,p.bR,?_,?_⟩
 ·exact (d.Ak hr).NV (⟨z,hz⟩,false)
 ·exact (d.Ak hr).NV (⟨z,hz⟩,true)
def RA (hr:0 < r):Gi d.G7 (Fi 20→ ZM q) d.IR r d.Db where
 size b:=(d.BN hr b).s
 Vm b:=(d.BN hr b).hs
 labels b:=(d.BN hr b).labels
 Za b i:=((d.BN hr b).BA i).1
 Ah b:=b.1
 QU:=d.OT hr
 Ow:=d.R5 hr
def Rz (hr:0 < r):Gi d.G7 (Fi 20→ ZM q) d.IR r d.Db where
 size b:=(d.BN hr b).t
 Vm b:=(d.BN hr b).ht
 labels b:=(d.BN hr b).labels
 Za b i:=((d.BN hr b).BA i).2
 Ah b:=b.1
 QU:=d.OT hr
 Ow:=d.R5 hr
def M3:Bu (fun i z=>i∈d.Db z) →g Bu (fun z i=>B4 (d.Ut i) z (d.Dy i)) where
 toFun:=Sum.swap
 map_rel':=by
  intro x y h
  cases x with
  | inl i=>cases y with
   | inl j=>exact h.elim
   | inr z=>exact (d.Kl z i).mp h
  | inr z=>cases y with
   | inr w=>exact h.elim
   | inl i=>exact (d.Kl z i).mp h
lemma GJ (a:d.G7 ⊕ (Fi 20→ ZM q)) (p:(Bu (fun i z=>i∈d.Db z)).Walk a a) (hp:p.IsCycle):14 ≤ p.length:=by
 have hi:Ij d.M3:=by
  intro x y h
  have hh:=cn Sum.swap h
  simpa [M3] using hh
 have hh:=d.bQ _ (p.map d.M3) (hp.map hi)
 simp only [SG] at hh
 have he:=Gw (fun i z=>i∈d.Db z) a p hp
 let c:(Bu (fun i z=>i∈d.Db z)).Coloring Bo :=
  {toFun:=Sum.elim (fun _=>false) (fun _=>true)
   map_rel':=by intro x y h;cases x <;> cases y <;> simp_all [Bu]}
 obtain ⟨n,hn⟩:=(c.even_length_iff_congr p).mpr If;omega
lemma VH (hr:0 < r) (a) (p:(d.RA hr).link.Walk a a) (hp:p.IsCycle):14 ≤ p.length:=(d.RA hr).KY 14 d.GJ a p hp
lemma VG (hr:0 < r) (a) (p:(d.Rz hr).link.Walk a a) (hp:p.IsCycle):14 ≤ p.length:=(d.Rz hr).KY 14 d.GJ a p hp
end AM
end
end A5
end OAI
end
section
namespace OAI
namespace A5
namespace Al
open CategoryTheory
variable {I B:Type} {r:ℕ} (d:Al I B r)
inductive Bc (d:Al I B r):Type
 | o | v | w
inductive Arrow:d.Bc→ d.Bc→ Type
 | x (e:UO (I:=I) (r:=r)):Arrow .v .w
 | l (e:d.SR):Arrow .o .v
 | rr (e:d.SQ):Arrow .o .w
instance bn:Quiver d.Bc:=⟨d.Arrow⟩
abbrev Ph:=Quiver.FreeGroupoid d.Bc
def Hy (a:d.Bc):d.Ph:=(Qr d.Bc).obj a
def Z7 (e:UO (I:=I) (r:=r)):d.Hy .v ⟶ d.Hy .w:=(Qr d.Bc).map (.x e)
def Z9 (e:d.SR):d.Hy .o ⟶ d.Hy .v:=(Qr d.Bc).map (.l e)
def Z8 (e:d.SQ):d.Hy .o ⟶ d.Hy .w:=(Qr d.Bc).map (.rr e)
inductive Cc:HomRel d.Ph
 | Bn (b:B) (i:(d.BN b).labels) (u v:Fi r) :
  Cc
   (d.Z9 ⟨b,u,((d.BN b).BA i).1+(v.val:ZM (d.BN b).s)⟩ ≫
    d.Z7 (i.val,u,v))
   (d.Z8 ⟨b,v,((d.BN b).BA i).2+(u.val:ZM (d.BN b).t)⟩)
abbrev FundamentalGroupoid:=CQ d.Cc
def vertex (a:d.Bc):d.FundamentalGroupoid:=(Ce d.Cc).obj (d.Hy a)
def K6 (e:UO (I:=I) (r:=r)):d.vertex .v ⟶ d.vertex .w:=(Ce d.Cc).map (d.Z7 e)
def SN (e:d.SR):d.vertex .o ⟶ d.vertex .v:=(Ce d.Cc).map (d.Z9 e)
def SM (e:d.SQ):d.vertex .o ⟶ d.vertex .w:=(Ce d.Cc).map (d.Z8 e)
lemma UA (b:B) (i:(d.BN b).labels) (u v:Fi r):(d.SN ⟨b,u,((d.BN b).BA i).1+(v.val:ZM (d.BN b).s)⟩ ≫ d.K6 (i.val,u,v))=d.SM ⟨b,v,((d.BN b).BA i).2+(u.val:ZM (d.BN b).t)⟩:=by
 have h:=Cr d.Cc (Cc.Bn (d:=d) b i u v)
 simpa only [Cy,K6,SN,SM,vertex] using h
abbrev FundamentalGroup:=(End (d.vertex .o))ᵐᵒᵖ
def D4:d.vertex .o ⟶ d.vertex .v:=d.SN ⟨d.MM,d.ML,0⟩
def E0:d.vertex .o ⟶ d.vertex .w:=d.SM ⟨d.MM,d.ML,0⟩
def HF:d.Edge→ d.FundamentalGroup
 | .inl e=>Mu (d.D4 ≫ d.K6 e ≫ Ca d.E0)
 | .inr (.inl e)=>Mu (d.SN e ≫ Ca d.D4)
 | .inr (.inr e)=>Mu (d.SM e ≫ Ca d.E0)
lemma Uf (b:B) (i:(d.BN b).labels) (u v:Fi r):(FreeGroup.lift d.HF) (d.I1 b i u v)=1 :=by simp only [I1,ma,mv,fG];apply (mD (G:=d.FundamentalGroup)).mpr;apply Ml;change ((d.SN _ ≫ Ca d.D4) ≫ (d.D4 ≫ d.K6 _ ≫ Ca d.E0))=(d.SM _ ≫ Ca d.E0);simp only [Co,Cg,IsIso.inv_hom_id_assoc];rw [← Co,d.UA]
lemma Wz:d.HF d.Ty=1 :=by apply Ml;change (d.D4 ≫ Ca d.D4)=𝟙 _;simp
lemma Wy:d.HF d.Tx=1 :=by apply Ml;change (d.E0 ≫ Ca d.E0)=𝟙 _;simp
def BK:d.B3 →* d.FundamentalGroup:=PresentedGroup.toGroup (f:=d.HF) (fun w hw=>by
  rcases hw with ⟨b,i,u,v,rfl⟩ | rfl | rfl
  ·exact d.Uf b i u v
  ·simpa only [fG] using d.Wz
  ·simpa only [fG] using d.Wy)
lemma WO (e:d.Edge):d.BK (d.edge e)=d.HF e:=PresentedGroup.toGroup.of _
def Uc:d.Bc ⥤q SingleObj d.B3ᵐᵒᵖ where
 obj _:=SingleObj.star _
 map f:=match f with
  | .x e=>Mu (d.edge (.inl e))
  | .l e=>Mu (d.edge (.inr (.inl e)))
  | .rr e=>Mu (d.edge (.inr (.inr e)))
def U9:d.Ph ⥤ SingleObj d.B3ᵐᵒᵖ:=Quiver.FreeGroupoid.lift d.Uc
def evaluation:d.FundamentalGroupoid ⥤ SingleObj d.B3ᵐᵒᵖ:=Ch d.Cc d.U9 (by
  intro a c f g h
  cases h with
  | Bn b i u v =>
   simp only [Z9,Z7,Z8];apply Ml;change d.l b u _*d.x i u v=d.rr b v _
   exact (en).mp (d.G8 b i u v))
def WF:d.FundamentalGroup →* d.B3 where
 toFun g:=MO (d.evaluation.map (MO g))
 map_one':=by
  change MO (d.evaluation.map (𝟙 _))=1
  rw [CT]
  rfl
 map_mul' g h:=by
  change MO (d.evaluation.map (MO g ≫ MO h))=_
  rw [Cy]
  rfl
abbrev D8:=CategoryTheory.Paths (Qi d.Bc)
def CD (a:d.Bc):d.D8:=(CategoryTheory.Paths.of _).obj a
def WQ (e:UO (I:=I) (r:=r)):d.CD .v ⟶ d.CD .w:=@QH d.Bc ir .v .w (.x e)
def eX (e:d.SR):d.CD .o ⟶ d.CD .v:=@QH d.Bc ir .o .v (.l e)
def eW (e:d.SQ):d.CD .o ⟶ d.CD .w:=@QH d.Bc ir .o .w (.rr e)
inductive Dt:HomRel d.D8
 | backtrack {a c:d.D8} {p q:a ⟶ c} :
  QF p q→ Dt p q
 | Bn (b:B) (i:(d.BN b).labels) (u v:Fi r) :
  Dt
   (d.eX ⟨b,u,((d.BN b).BA i).1+(v.val:ZM (d.BN b).s)⟩ ≫
    d.WQ (i.val,u,v))
   (d.eW ⟨b,v,((d.BN b).BA i).2+(u.val:ZM (d.BN b).t)⟩)
def Ej {a c:d.D8} (p q:a ⟶ c):Prop :=
 Rl (@HomRel.CompClosure _ _ d.Dt a c) p q
abbrev OI:=CQ d.Dt
def Rm:d.Ph ⥤ d.OI:=Ch QF
  (Ce d.Dt) (by
   intro a c p q h
   exact Cr d.Dt (Dt.backtrack h))
def Mj:d.FundamentalGroupoid ⥤ d.OI:=Ch d.Cc d.Rm (by
  intro a c p q h
  cases h with
  | Bn b i u v =>
   change (Ce d.Dt).map
    (d.eX _ ≫ d.WQ _)=(Ce d.Dt).map (d.eW _)
   exact Cr d.Dt (Dt.Bn b i u v))
def Bw:d.D8 ⥤ d.FundamentalGroupoid:=Ce QF ⋙
  Ce d.Cc
lemma Uy {a c:d.D8} {p q:a ⟶ c} (h:d.Dt p q):d.Bw.map p=d.Bw.map q:=by
 cases h with
 | backtrack h =>
  exact cn ((Ce d.Cc).map)
   (Cr QF h)
 | Bn b i u v =>
  exact Cr d.Cc (Cc.Bn b i u v)
def Mf:d.OI ⥤ d.FundamentalGroupoid:=Ch d.Dt d.Bw (fun _ _ _ _ h=>d.Uy h)
lemma MQ {a c:d.D8} (p q:a ⟶ c):d.Bw.map p=d.Bw.map q↔d.Ej p q:=by
 constructor
 ·intro h
  have hh:=cn (d.Mj.map) h
  change (Ce d.Dt).map p=(Ce d.Dt).map q at hh;exact Quot.eq.mp hh
 ·intro h
  have hh:(Ce d.Dt).map p=(Ce d.Dt).map q:=Quot.eq.mpr h
  exact cn (d.Mf.map) hh
def R0 (i:I) (u u' v v':Fi r):d.CD .v ⟶ d.CD .v:=d.WQ (i,u,v) ≫ QP (d.WQ (i,u',v)) ≫
  d.WQ (i,u',v') ≫ QP (d.WQ (i,u,v'))
lemma Qb (e:UO (I:=I) (r:=r)):d.Bw.map (d.WQ e)=d.K6 e:=rf
lemma M9 {a c:d.D8} (p:a ⟶ c):d.Bw.map (QP p)=Ca (d.Bw.map p):=rf
private lemma N7 {C:Type*} [Groupoid C] {a b c:C} (A:a ⟶ b) (B:a ⟶ c) (f g h k:b ⟶ c):(Mu (Ct (A ≫ f ≫ Ca B)):(End a)ᵐᵒᵖ)*(Mu (Ct (A ≫ g ≫ Ca B)))⁻¹*Mu (Ct (A ≫ h ≫ Ca B))*(Mu (Ct (A ≫ k ≫ Ca B)))⁻¹=Mu (Ct (A ≫ (f ≫ Ca g ≫ h ≫ Ca k) ≫ Ca A)):=by
 apply Ml;change ((((A ≫ f ≫ Ca B) ≫ Ca (A ≫ g ≫ Ca B)) ≫ (A ≫ h ≫ Ca B)) ≫ Ca (A ≫ k ≫ Ca B))=_;simp [Cg,Co]
lemma H7 (i:I) (u u' v v':Fi r) (h:d.x i u v*(d.x i u' v)⁻¹*d.x i u' v'*(d.x i u v')⁻¹=1):d.Ej (d.R0 i u u' v v') (𝟙 _):=by
 have hh:=cn d.BK h
 simp only [ma,mv,mn,x,WO,HF] at hh;rw [N7] at hh
 have hu:=cn MO hh
 change (d.D4 ≫ (d.K6 (i,u,v) ≫ Ca (d.K6 (i,u',v)) ≫ d.K6 (i,u',v') ≫ Ca (d.K6 (i,u,v'))) ≫ Ca d.D4)=𝟙 _ at hu;apply (d.MQ _ _).mp;simp only [R0,Cy,Qb,M9,CT];change (d.K6 (i,u,v) ≫ Ca (d.K6 (i,u',v)) ≫ d.K6 (i,u',v') ≫ Ca (d.K6 (i,u,v')))=𝟙 (d.vertex .v)
 have hc:=cn (fun f=>(Ca d.D4 ≫ f ≫ d.D4)) hu
 simpa [Cg,Co] using hc
end Al
end A5
end OAI
end
section
namespace OAI
namespace A5
open scoped BigOperators
open Equiv
namespace AA
open scoped Classical
variable {A:Type*} [Fn A]
abbrev B5 (f:Ei A):=Qu (EP f)
instance (f:Ei A):Fn (B5 f):=Fo _
def cl (f:Ei A) (a:A):B5 f:=Qo _ a
omit [Fn A] in
lemma CF (f:Ei A) (a b:A):cl f a=cl f b↔f.SameCycle a b:=Quotient.eq
omit [Fn A] in
lemma BL (f:Ei A):Sj (cl f):=Qm
def DK (f:Ei A) (a:A):Fs A:=by
 classical
 exact ui.filter (f.SameCycle a)
lemma Dw (f:Ei A) (a b:A):b∈DK f a↔f.SameCycle a b:=by
 classical
 simp [DK]
lemma EO (f:Ei A) (a:A) {n:ℕ} (hn:0 < n) (hp:(f^n) a=a):DK f a=ui.image (fun i:Fi n=>(f^i.val) a):=by
 classical
 ext b;rw [Dw,mg];constructor
 ·intro hb
  obtain ⟨k,hk⟩:=hb.exists_nat_pow_eq
  refine ⟨⟨k % n,m0 _ hn⟩,me _,?_⟩
  have hp':IP (f:A→ A) n a :=by change f^[n] a=a;simpa only [← Perm.coe_pow] using hp
  calc
   (f^(k%n)) a=f^[k%n] a:=rf
   _=f^[k] a:=hp'.iterate_mod_apply k
   _=b:=hk
 ·rintro ⟨⟨k,hk⟩,_,rfl⟩
  exact (Eh).mpr (Ee f a)
lemma Ds (f:Ei A) (a:A) {n:ℕ} (hn:0 < n) (hp:(f^n) a=a) (hinj:Ij (fun i:Fi n=>(f^i.val) a)):(DK f a).card=n:=by
 classical
 rw [EO f a hn hp,cv _ hinj,cd,Fy]
def Te (f:Ei A) (a:A):{b:A // cl f b=cl f a} ≃ (DK f a) where
 toFun b:=⟨b,by simpa only [Dw] using (CF f b a).mp b.property |>.symm⟩
 invFun b:=⟨b,(CF f b a).mpr ((Dw f a b).mp b.property).symm⟩
 left_inv _:=rf
 right_inv _:=rf
lemma Hz (f:Ei A) (a:A):Ft {b:A // cl f b=cl f a}=(DK f a).card:=by
 classical
 simpa only [ft] using Fp (Te f a)
lemma E1 (f:Ei A):(∑ c:B5 f,Ft {a:A // cl f a=c})=Ft A:=by
 classical
 rw [← Fintype.card_sigma];exact Fp (Eg (cl f))
lemma WN (f:Ei A) (n:ℕ) (h:∀ a,(DK f a).card=n):Ft A=n*Ft (B5 f):=by
 classical
 rw [← E1 f]
 have hf (c:B5 f):Ft {a:A // cl f a=c}=n :=by obtain ⟨a,rfl⟩:=BL f c;rw [Hz f a,h a]
 simp [hf,mc]
lemma Yw (f:Ei A) (h:Iv f) (DU:∀ a,f a≠a) (a:A):(DK f a).card=2:=by
 apply Ds f a (by omega:0<2)
 ·simpa [pw] using h a
 ·intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [pn,pz,eq_comm]
lemma GH (f:Ei A) (a:A) (hp:(f^3) a=a) (DU:f a≠a):(DK f a).card=3:=by
 apply Ds f a (by omega:0<3) hp
 have h2:(f^2) a≠a:=by
  intro he
  have hx:=cn f he
  have hh:f ((f^2) a)=a:=by simpa [po,Eu] using hp
  rw [hh] at hx;exact DU hx.symm
 intro i j hij;fin_cases i <;> fin_cases j
 ·rfl
 ·exact fa (DU (by simpa using hij.symm))
 ·exact fa (h2 (by simpa using hij.symm))
 ·exact fa (DU (by simpa using hij))
 ·rfl
 ·have hx:f a=f (f a):=by simpa [pw] using hij
  exact fa (DU (f.injective hx).symm)
 ·exact fa (h2 (by simpa using hij))
 ·have hx:f (f a)=f a:=by simpa [pw] using hij
  exact fa (DU (f.injective hx))
 ·rfl
lemma WM (f:Ei A) (a:A):0 < mi (f:A→ A) a:=mP (f.injective.mem_periodicPts a)
lemma XV (f:Ei A) (a:A):(DK f a).card=mi (f:A→ A) a:=by
 apply Ds f a (WM f a)
 ·exact il
 ·intro i j hij
  apply Fe;exact ij i.isLt j.isLt hij
omit [Fn A] in
lemma Wm (f:Ei A) (a:A):cl f (f a)=cl f a:=(CF f _ _).mpr ((Perm.sameCycle_apply_left).mpr (Ee f a))
end AA
end A5
namespace A5.AA
open Equiv
open scoped Classical
variable {A:Type*} [Fn A]
lemma JJ {B:Type*} (f:Ei A) (q:A→ B) (h:∀ x,q (f x)=q x) {x y:A} (NW:f.SameCycle x y):q x=q y:=by
 obtain ⟨n,rfl⟩:=NW.exists_nat_pow_eq;clear NW
 induction n with
 | zero=>rfl
 | succ n ih =>
  simpa only [po,Eu,h] using ih
def Tt {B:Type*} (f:Ei A) (q:A→ B) (h:∀ x,q (f x)=q x):B5 f→ B :=
 Ql q (fun _ _ hh=>JJ f q h hh)
lemma U3 {B:Type*} (f:Ei A) (q:A→ B) (h:∀ x,q (f x)=q x) (a:A):Tt f q h (cl f a)=q a:=rf
lemma Jg (f:Ei A) {a b:A} (hab:¬ f.SameCycle a b):(Ev a b*f).SameCycle a b:=by
 let g:=Ev a b*f
 let n:=mi (f:A→ A) a
 have hn:0 < n:=WM f a
 have ha:(f^n) a=a:=il
 have fX (k:ℕ) (hk:0 < k) (iD:k < n):(f^k) a≠a:=by
  intro he
  have hij:=ij (f:=(f:A→ A))
   (x:=a) iD hn he
  omega
 have UI (k:ℕ):(f^k) a≠b :=by intro he;apply hab;exact he ▸ ((Eh).mpr (Ee f a))
 have hm (k:ℕ) (hk:k < n):(g^k) a=(f^k) a:=by
  induction k with
  | zero=>rfl
  | succ k ih =>
   rw [po,Eu,ih (by omega),po,Eu]
   change Ev a b (f ((f^k) a))=f ((f^k) a);apply Es
   ·simpa only [po,Eu] using fX (k+1) (by omega) hk
   ·simpa only [po,Eu] using UI (k+1)
 have hg:(g^n) a=b:=by
  obtain ⟨k,hk⟩:=ei (by omega:n≠0)
  rw [hk,po,Eu,hm k (by omega)]
  change Ev a b (f ((f^k) a))=b
  have hh:f ((f^k) a)=a:=by simpa only [hk,po,Eu] using ha
  rw [hh,Ep]
 exact ⟨(n:ℤ),by simpa only [zo] using hg⟩
lemma GU (f:Ei A) (a b:A) (hm:(Ev a b*f).SameCycle a b) {x y:A} (NW:f.SameCycle x y):(Ev a b*f).SameCycle x y:=by
 let g:=Ev a b*f
 have step (z:A):cl g (f z)=cl g z:=by
  have hz:=Wm g z
  change cl g (Ev a b (f z))=cl g z at hz
  by_cases ha:f z=a
  ·rw [ha,Ep] at hz
   rw [ha];exact ((CF g a b).mpr hm).trans hz
  by_cases hb:f z=b
  ·rw [hb,El] at hz
   rw [hb];exact ((CF g a b).mpr hm).symm.trans hz
  ·simpa only [Es ha hb] using hz
 exact (CF g x y).mp (JJ f (cl g) step NW)
lemma ET {C:Type*} [Fn C] (c:C):c0 {x:C // x≠c}+1=Ft C:=by
 classical
 have he:ui.filter (fun x:C=>x≠c)=ui.erase c :=by ext x;simp
 rw [cr,Fr,he];simpa only [cd] using Finset.card_erase_add_one (me c)
lemma CM (f:Ei A) {a b:A} (hab:¬ f.SameCycle a b):Ft (B5 (Ev a b*f))+1=Ft (B5 f):=by
 let g:=Ev a b*f
 have hm:g.SameCycle a b:=Jg f hab
 have hc:cl f a≠cl f b:=fun h=>hab ((CF f a b).mp h)
 let collapse:B5 f→ B5 f:=fun c=>if c=cl f b then cl f a else c
 have ha:collapse (cl f a)=cl f a:=by simp [collapse]
 have hb:collapse (cl f b)=cl f a:=by simp [collapse]
 have DU (c:B5 f):collapse c≠cl f b:=by
  by_cases h:c=cl f b
  ·simpa only [collapse,ip h] using hc
  ·simpa only [collapse,ie h] using h
 have W1 (z:A):collapse (cl f (Ev a b z))=collapse (cl f z):=by
  by_cases KR:z=a
  ·subst z;simp only [Ep,ha,hb]
  by_cases Uj:z=b
  ·subst z;simp only [El,ha,hb]
  ·rw [Es KR Uj]
 let q:A→ {c:B5 f // c≠cl f b}:=fun x=>⟨collapse (cl f x),DU _⟩
 have hq (x:A):q (g x)=q x :=by apply Su;change collapse (cl f (Ev a b (f x)))=collapse (cl f x);rw [W1,Wm]
 let Q:=Tt g q hq
 let j:B5 f→ B5 g:=Ql (cl g) (by
  intro x y h
  exact (CF g x y).mpr (GU f a b hm h))
 have hj:j (cl f a)=j (cl f b):=(CF g a b).mpr hm
 have iF (c:B5 f):j (collapse c)=j c:=by
  by_cases h:c=cl f b
  ·simpa [collapse,h] using hj
  ·simp only [collapse,ie h]
 have CW:LS (fun c=>j c.val) Q:=by
  intro c
  induction c using Qd with
  | h x=>exact iF (cl f x)
 have YM:Sj Q:=by
  intro c;obtain ⟨x,hx⟩:=BL f c.val
  refine ⟨cl g x,?_⟩
  apply Su;change collapse (cl f x)=c.val;rw [hx];simp only [collapse,ie c.property]
 have G6:=Fp (Eo Q ⟨CW.injective,YM⟩)
 rw [G6];rw [← cr];exact ET (cl f b)
lemma Gf (f:Ei A) {a b:A} (DU:a≠b) (hab:f.SameCycle a b):¬ (Ev a b*f).SameCycle a b:=by
 let n:=mi (f:A→ A) a
 have hn:0 < n:=WM f a
 have hp:(f^n) a=a:=il
 have hb:b∈DK f a:=(Dw f a b).mpr hab
 rw [EO f a hn hp,mg] at hb;obtain ⟨⟨k,iD⟩,_,hk⟩:=hb
 have Pk:0 < k:=by
  by_contra hh
  have hz:k=0:=by omega
  simp only [hz,pz,Er] at hk;exact DU hk
 have Xx (j:ℕ) (Xw:j < k):(f^j) a≠b:=by
  intro hj
  have he:(f^j) a=(f^k) a:=hj.trans hk.symm
  have hinj:=ij (f:=(f:A→ A))
   (x:=a) (by omega:j < n) iD he
  omega
 have UK (j:ℕ) (hj:0 < j) (Xw:j < k):(f^j) a≠a:=by
  intro he
  have hinj:=ij (f:=(f:A→ A))
   (x:=a) (by omega:j < n) hn he
  omega
 let g:=Ev a b*f
 have k5 (j:ℕ) (Xw:j < k):(g^j) a=(f^j) a:=by
  induction j with
  | zero=>rfl
  | succ j ih =>
   rw [po,Eu,ih (by omega),po,Eu]
   change Ev a b (f ((f^j) a))=f ((f^j) a);apply Es
   ·simpa only [po,Eu] using UK (j+1) (by omega) Xw
   ·simpa only [po,Eu] using Xx (j+1) Xw
 have lH:(g^k) a=a:=by
  obtain ⟨j,rfl⟩:=ei (by omega:k≠0)
  rw [po,Eu,k5 j (by omega)]
  change Ev a b (f ((f^j) a))=a
  have hh:f ((f^j) a)=b:=by simpa only [po,Eu] using hk
  rw [hh,El]
 intro jo
 have Ek:=(Dw g a b).mpr jo
 rw [EO g a Pk lH,mg] at Ek;obtain ⟨⟨j,Xw⟩,_,hj⟩:=Ek;exact Xx j Xw ((k5 j Xw).symm.trans hj)
lemma ae (f:Ei A) {a b:A} (DU:a≠b) (hab:f.SameCycle a b):Ft (B5 (Ev a b*f))=Ft (B5 f)+1:=by
 have h:=CM (Ev a b*f) (Gf f DU hab)
 have he:Ev a b*(Ev a b*f)=f :=by rw [← ml,Ea,oe]
 rw [he] at h;exact h.symm
end A5.AA
namespace A5.AA
open Equiv
open scoped Classical
variable {A:Type*} [Fn A]
def CO (s:St A) (a b:A):St A:=Rl.setoid (fun x y=>s x y∨(x=a∧y=b))
omit [Fn A] in
lemma HI (s:St A) (a b:A):s ≤ CO s a b:=fun x y h=>Rl.rel x y (On h)
omit [Fn A] in
lemma JU (s:St A) (a b:A):CO s a b a b:=Rl.rel a b (Oi ⟨rf,rf⟩)
omit [Fn A] in
lemma Ji {s t:St A} {a b:A} (h:s ≤ t) (hab:t a b):CO s a b ≤ t:=by
 apply Setoid.eqvGen_le;intro x y hh
 rcases hh with hh | ⟨rfl,rfl⟩
 ·exact h hh
 ·exact hab
omit [Fn A] in
lemma DO (s:St A) {a b:A} (hab:s a b):CO s a b=s:=ly (Ji lr hab) (HI s a b)
lemma Hc (s:St A) {a b:A} (hab:¬ s a b):c0 (Qu (CO s a b))+1=c0 (Qu s):=by
 let:Fn (Qu s):=Fo _
 let:Fn (Qu (CO s a b)):=Fo _
 let c:A→ Qu s:=Qo s
 have hc:c a≠c b:=fun h=>hab (Qe h)
 let collapse:Qu s→ Qu s:=fun v=>if v=c b then c a else v
 have DU (v:Qu s):collapse v≠c b:=by
  by_cases h:v=c b
  ·simpa only [collapse,ip h] using hc
  ·simpa only [collapse,ie h] using h
 let q:A→ {v:Qu s // v≠c b}:=fun x=>⟨collapse (c x),DU _⟩
 have hq:CO s a b ≤ S0 q:=by
  apply Ji
  ·intro x y h
   apply Su;change collapse (c x)=collapse (c y);rw [show c x=c y from Qt h]
  ·apply Su
   change collapse (c a)=collapse (c b);simp [collapse]
 let Q:Qu (CO s a b)→ {v:Qu s // v≠c b} :=
  Ql q (fun _ _ h=>hq h)
 let j:Qu s→ Qu (CO s a b):=Setoid.map_of_le (HI s a b)
 have hj:j (c a)=j (c b):=Qt (JU s a b)
 have iF (v:Qu s):j (collapse v)=j v:=by
  by_cases h:v=c b
  ·simpa [collapse,h] using hj
  ·simp only [collapse,ie h]
 have CW:LS (fun v=>j v.val) Q:=by
  intro v
  induction v using Qd with
  | h x=>exact iF (c x)
 have YM:Sj Q:=by
  intro v;obtain ⟨x,hx⟩:=Qm v.val
  refine ⟨Qo _ x,?_⟩
  apply Su;change collapse (c x)=v.val;rw [show c x=v.val from hx];simp only [collapse,ie v.property]
 rw [c7 (Eo Q ⟨CW.injective,YM⟩)];simpa only [cr] using ET (c b)
abbrev A1 (f g:Ei A):St A:=EP f ⊔ EP g
def A8 (f:Ei A):ℕ:=c0 (B5 f)
def Ae (f g:Ei A):ℕ:=c0 (Qu (A1 f g))
lemma XU (f:Ei A) (s:St A) (h:∀ a,s a (f a)):EP f ≤ s:=by
 intro x y NW;obtain ⟨n,rfl⟩:=NW.exists_nat_pow_eq;clear NW
 induction n with
 | zero=>exact s.refl x
 | succ n ih =>
  rw [po,Eu];exact s.trans ih (h _)
lemma VY (f g:Ei A):EP (f*g) ≤ A1 f g:=by
 apply XU;intro a;exact (A1 f g).trans
  ((show EP g ≤ A1 f g from lg) ((Em).mpr (Ee g a)))
  ((show EP f ≤ A1 f g from lu) ((Em).mpr (Ee f (g a))))
lemma am (f g:Ei A) {a b:A} (hab:¬ f.SameCycle a b):A1 (Ev a b*f) g=CO (A1 f g) a b:=by
 let t:=CO (A1 f g) a b
 have bB:A1 f g ≤ t:=HI _ a b
 have W1 (z:A):t z (Ev a b z):=by
  by_cases ha:z=a
  ·subst z
   rw [Ep];exact JU _ a b
  by_cases hb:z=b
  ·subst z
   rw [El];exact t.symm (JU _ a b)
  ·rw [Es ha hb]
 apply ly
 ·apply s0
  ·apply XU
   intro z;exact t.trans (bB ((show EP f ≤ A1 f g from lu) ((Em).mpr (Ee f z)))) (W1 (f z))
  ·exact l0 lg bB
 ·apply Ji
  ·apply s0
   ·intro x y NW
    exact (show EP (Ev a b*f) ≤ A1 (Ev a b*f) g from lu)
     (GU f a b (Jg f hab) NW)
   ·exact lg
  ·exact (show EP (Ev a b*f) ≤ A1 (Ev a b*f) g from lu) (Jg f hab)
lemma I7:A8 (1:Ei A)=Ft A:=by
 have hinj:Ij (cl (1:Ei A)) :=by intro x y h;exact Perm.sameCycle_one.mp ((CF 1 x y).mp h)
 have hh:=c7 (Eo (cl (1:Ei A)) ⟨hinj,BL 1⟩)
 simpa only [A8,cr] using hh.symm
omit [Fn A] in
lemma Ud (g:Ei A):A1 1 g=EP g:=by
 apply sup_eq_right.mpr;intro x y h
 have he:=Perm.sameCycle_one.mp h
 subst y;exact Ee g x
omit [Fn A] in
lemma HE (g:Ei A):Ae 1 g=A8 g :=by simp only [Ae,Ud,A8,B5]
lemma VX (f:Ei A) {a b:A} (hab:¬ f.SameCycle a b):A8 (Ev a b*f)+1=A8 f :=by simpa only [A8,cr] using CM f hab
lemma Kx (f:Ei A) (a b:A):A8 (Ev a b*f) ≤ A8 f+1:=by
 by_cases h:a=b
 ·subst b
  simp only [Ef];change A8 (1*f) ≤ A8 f+1;rw [oe];omega
 by_cases hab:f.SameCycle a b
 ·have hs:=ae f h hab
  simpa only [A8,cr] using hs.le
 ·have hs:=VX f hab
  omega
lemma KU (f g:Ei A):A8 f+A8 g+A8 (f*g) ≤ Ft A+2*Ae f g:=by
 generalize hn:f.support.card=n
 induction n using sg generalizing f with
 | h n ih =>
  by_cases hf:f=1
  ·subst f
   simp only [I7,oe,HE];omega
  have hex:∃ x,f x≠x:=by
   by_contra hh
   push Nt at hh
   exact hf (Ex hh)
  obtain ⟨x,hx⟩:=hex
  let f':=Ev x (f x)*f
  have kO:f.SameCycle x (f x):=Perm.sameCycle_apply_right.mpr (Ee f x)
  have HT:¬ f'.SameCycle x (f x):=Gf f hx.symm kO
  have ju:f'.support.card < n :=by rw [← hn];exact Perm.card_support_swap_mul hx
  have hi:=ih _ ju (f:=f') rf
  have MD:Ev x (f x)*f'=f :=by dsimp [f'];rw [← ml,Ea,oe]
  have hc:A8 f+1=A8 f':=by
   have h:=VX f' HT
   rwa [MD] at h
  have hj:A1 f g=CO (A1 f' g) x (f x):=by
   have h:=am f' g HT
   rwa [MD] at h
  have GQ:Ev x (f x)*(f'*g)=f*g:=by rw [← ml,MD]
  by_cases NW:A1 f' g x (f x)
  ·have hcomp:Ae f g=Ae f' g:=by
    simp only [Ae,hj,DO _ NW]
   have hp:=Kx (f'*g) x (f x)
   rw [GQ] at hp;omega
  ·have hcomp:Ae f g+1=Ae f' g:=by
    simpa only [Ae,hj] using Hc (A1 f' g) NW
   have iA:¬ (f'*g).SameCycle x (f x):=fun h =>
    NW (VY f' g h)
   have hp:=VX (f'*g) iA
   rw [GQ] at hp;omega
end A5.AA
end OAI
end
section
namespace OAI
namespace A5.AA
open Equiv
open scoped Classical
variable {A:Type*} [Fn A]
lemma EK {C:Type*} (f:Ei A) (A6:A→ C) (RF:∀ z,A6 (f z)=A6 z) (a b x y:A) (ha:A6 x≠A6 a) (hb:A6 x≠A6 b):(Ev a b*f).SameCycle x y↔f.SameCycle x y:=by
 have hp (n:ℕ):A6 ((f^n) x)=A6 x:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simpa only [po,Eu,RF] using ih
 have he (n:ℕ):((Ev a b*f)^n) x=(f^n) x:=by
  induction n with
  | zero=>rfl
  | succ n ih =>
   rw [po,Eu,ih,po,Eu];change Ev a b (f ((f^n) x))=f ((f^n) x);apply Es
   ·intro h
    exact ha (((RF _).trans (hp n)).symm.trans (cn A6 h))
   ·intro h
    exact hb (((RF _).trans (hp n)).symm.trans (cn A6 h))
 constructor
 ·intro h
  obtain ⟨n,hn⟩:=h.exists_nat_pow_eq
  exact ⟨(n:ℤ),by simpa only [zo,he] using hn⟩
 ·intro h
  obtain ⟨n,hn⟩:=h.exists_nat_pow_eq
  exact ⟨(n:ℤ),by simpa only [zo,he] using hn⟩
omit [Fn A] in
lemma Wc (s:St A) {a b:A} (hab:s a b) (z:A):s z (Ev a b z):=by
 by_cases ha:z=a
 ·subst z
  simpa only [Ep] using hab
 by_cases hb:z=b
 ·subst z
  simpa only [El] using s.symm hab
 ·rw [Es ha hb]
lemma G9 (f:Ei A) (s:St A) {a b:A} (hf:EP f ≤ s) (hab:s a b):EP (Ev a b*f*Ev a b) ≤ s :=by apply XU;intro z;exact s.trans (Wc s hab z) (s.trans (hf (Perm.sameCycle_apply_right.mpr (Ee f _))) (Wc s hab _))
lemma D7 (f g:Ei A) {a b:A} (hab:A1 f g a b):A1 f g=CO (A1 (Ev a b*f*Ev a b) g) a b:=by
 let f':=Ev a b*f*Ev a b
 have MD:Ev a b*f'*Ev a b=f :=by dsimp [f'];simp only [ml,Ea,mo];rw [← ml,Ea,oe]
 have ja:A1 f' g ≤ A1 f g:=by
  apply s0
  ·exact G9 f _ lu hab
  ·exact lg
 apply ly
 ·let s:=CO (A1 f' g) a b
  have hs:A1 f' g ≤ s:=HI _ a b
  apply s0
  ·have hh:=G9 f' s (l0 lu hs) (JU _ a b)
   rwa [MD] at hh
  ·exact l0 lg hs
 ·exact Ji ja hab
def BX (reverse:Ei A) (a b:A):Ei A:=Ev (reverse a) b*reverse*Ev (reverse a) b
omit [Fn A] in
lemma Dg (reverse face:Ei A) (hi:Iv reverse) (a b:A):BX reverse a b*face=Ev (reverse a) b*Ev a (reverse b)*(reverse*face) :=by unfold BX;rw [ml (Ev (reverse a) b) reverse (Ev (reverse a) b),el reverse (reverse a) b,hi a];simp only [ml]
omit [Fn A] in
lemma Th (f t:Ei A):A8 (t*f*t⁻¹)=A8 f:=by
 let e:B5 f ≃ B5 (t*f*t⁻¹):=Qc t (by
  intro x y;change f.SameCycle x y↔(t*f*t⁻¹).SameCycle (t x) (t y)
  simp [Perm.sameCycle_conj])
 exact (c7 e).symm
omit [Fn A] in
lemma Ib (reverse:Ei A) (a b:A):A8 (BX reverse a b)=A8 reverse :=by simpa only [BX,Equiv.swap_inv] using Th reverse (Ev (reverse a) b)
omit [Fn A] in
lemma CA (reverse:Ei A) (hi:Iv reverse) (a b:A):Iv (BX reverse a b) :=by intro z;simp only [BX,Eu,Ey];rw [hi,Ey]
omit [Fn A] in
lemma K4 (reverse:Ei A) (hn:∀ z,reverse z≠z) (a b z:A):BX reverse a b z≠z:=by
 intro h
 have hh:=cn (Ev (reverse a) b) h
 simp only [BX,Eu,Ey] at hh;exact hn _ hh
omit [Fn A] in
lemma Br {C:Type*} (A6:A→ C) {a b:A} (hab:A6 a=A6 b) (z:A):A6 (Ev a b z)=A6 z:=by
 by_cases ha:z=a
 ·subst z
  simpa only [Ep] using hab.symm
 by_cases hb:z=b
 ·subst z
  simpa only [El] using hab
 ·rw [Es ha hb]
omit [Fn A] in
lemma CI (reverse:Ei A) (hn:∀ z,reverse z≠z) {a b:A} (hab:a≠b):BX reverse a b a=b :=by simp only [BX,Eu,Es (hn a).symm hab,Ep]
omit [Fn A] in
lemma C1 (reverse:Ei A) (hn:∀ z,reverse z≠z) {a b:A} (hab:a≠b):BX reverse a b (reverse a)=reverse b :=by simp only [BX,Eu,Ep];exact Es (reverse.injective.ne hab.symm) (hn b)
def An (reverse face:Ei A):Prop:=A8 reverse+A8 face+A8 (reverse*face)=Ft A+2*Ae reverse face
lemma Uz {C:Type*} (reverse face:Ei A) (hi:Iv reverse) (hn:∀ z,reverse z≠z) (A6:A→ C) (RF:∀ z,A6 ((reverse*face) z)=A6 z) {a b:A} (hab:A6 a≠A6 b) (CW:A6 (reverse a)=A6 b) (Ci:A6 a=A6 (reverse b)) (bK:reverse a≠b) (Oz:(reverse*face).SameCycle (reverse a) b) (KT:An reverse face):An (BX reverse a b) face:=by
 let v:=reverse*face
 let r':=BX reverse a b
 let v':=r'*face
 let u:=Ev a (reverse b)*v
 have hab':a≠b:=fun h=>hab (cn A6 h)
 have XN:A8 r'=A8 reverse:=Ib reverse a b
 have hv':v'=Ev (reverse a) b*u:=Dg reverse face hi a b
 have Zn:A6 (reverse a)≠A6 a:=by rw [CW];exact hab.symm
 have dV:A6 (reverse a)≠A6 (reverse b):=by rw [← Ci];exact Zn
 have aK:u.SameCycle (reverse a) b:=(EK v A6 RF a (reverse b) (reverse a) b Zn dV).mpr Oz
 have Jv:A8 v'=A8 u+1:=by
  have h:=ae u bK aK
  simpa only [← hv',A8,cr] using h
 have jb:a≠reverse b :=by intro h;apply bK;rw [h,hi b]
 have ek:A8 v ≤ A8 v':=by
  by_cases hc:v.SameCycle a (reverse b)
  ·have hh:=ae v jb hc
   have hh':A8 u=A8 v+1 :=by simpa only [A8,cr] using hh
   omega
  ·have hh:A8 u+1=A8 v:=VX v hc
   omega
 have hj:A1 reverse face=CO (A1 r' face) (reverse a) b:=D7 reverse face (VY reverse face Oz)
 have aJ:∀ z,A6 (v' z)=A6 z :=by intro z;rw [hv'];change A6 (Ev (reverse a) b (Ev a (reverse b) (v z)))=A6 z;rw [Br A6 CW,Br A6 Ci,RF]
 by_cases hc:A1 r' face (reverse a) b
 ·have hcomp:Ae reverse face=Ae r' face:=by
   simp only [Ae,hj,DO _ hc]
  have hbound:=KU r' face
  dsimp [An] at KT ⊢;change A8 reverse+A8 face+A8 v=Ft A+2*Ae reverse face at KT;change A8 r'+A8 face+A8 v' ≤ Ft A+2*Ae r' face at hbound;change A8 r'+A8 face+A8 v'=Ft A+2*Ae r' face;omega
 ·have hcomp:Ae reverse face+1=Ae r' face:=by
   simpa only [Ae,hj] using Hc (A1 r' face) hc
  have cK:A1 r' face a b:=by
   have hh:r'.SameCycle a (r' a):=Perm.sameCycle_apply_right.mpr (Ee r' a)
   rw [CI reverse hn hab'] at hh;exact (show EP r' ≤ A1 r' face from lu) hh
  have j5:A1 r' face (reverse a) (reverse b):=by
   have hh:r'.SameCycle (reverse a) (r' (reverse a)):=Perm.sameCycle_apply_right.mpr (Ee r' (reverse a))
   rw [C1 reverse hn hab'] at hh;exact (show EP r' ≤ A1 r' face from lu) hh
  have YA:¬ v'.SameCycle a (reverse b):=by
   intro h
   have hh:=VY r' face h
   exact hc ((A1 r' face).trans j5 ((A1 r' face).trans ((A1 r' face).symm hh) cK))
  have dU:A6 a≠A6 (reverse a):=by rw [CW];exact hab
  have fH:Ev (reverse a) b*v'=u :=by rw [hv',← ml,Ea,oe]
  have HT:¬ u.SameCycle a (reverse b):=by
   rw [← fH]
   exact fun h=>YA ((EK v' A6 aJ (reverse a) b a (reverse b) dU hab).mp h)
  have fF:Ev a (reverse b)*u=v :=by dsimp [u];rw [← ml,Ea,oe]
  have dB:=VX u HT
  rw [fF] at dB;dsimp [An] at KT ⊢;change A8 reverse+A8 face+A8 v=Ft A+2*Ae reverse face at KT;change A8 r'+A8 face+A8 v'=Ft A+2*Ae r' face;omega
end A5.AA
namespace A5.AA
open Equiv
open scoped Classical
variable {A:Type*} [Fn A]
lemma VW (f:Ei A) (p:A→ Prop) (hp:∀ a,p (f a)↔p a) {a b:A} (h:f.SameCycle a b):p a↔p b:=by
 obtain ⟨n,rfl⟩:=h.exists_nat_pow_eq;clear h
 induction n with
 | zero=>rfl
 | succ n ih=>simpa only [po,Eu,hp] using ih
lemma HN (s:St A) (p:A→ Prop) (hp:∀ a b,s a b→ (p a↔p b)):c0 (Qu s)=c0 (Qu (s.comap (Sb:{a // p a}→ A)))+c0 (Qu (s.comap (Sb:{a // ¬p a}→ A))):=by
 let q:Qu s→ Prop:=Ql p (fun a b h=>pr (hp a b h))
 let e₁:=En p (s₁:=s)
  (s₂:=s.comap Sb) q (fun _=>If) (fun _ _=>If)
 let e₂:=En (fun a=>¬p a) (s₁:=s)
  (s₂:=s.comap Sb) (fun a=>¬ q a) (fun _=>If) (fun _ _=>If)
 rw [← c7 e₁,← c7 e₂,← Nat.card_sum];exact (c7 (EC q)).symm
lemma Cn (f:Ei A) (p:A→ Prop) (hp:∀ a,p (f a)↔p a):A8 f=A8 (f.subtypePerm hp)+A8 (f.subtypePerm (p:=fun a=>¬p a) (fun a=>nt (hp a))):=by
 have h:=HN (EP f) p
  (fun _ _ h=>VW f p hp h)
 have hs:EP (f.subtypePerm hp)=(EP f).comap Sb :=by ext;exact Eb
 have ht:EP (f.subtypePerm (p:=fun a=>¬p a) (fun a=>nt (hp a)))=(EP f).comap Sb :=by ext;exact Eb
 simpa only [A8,B5,hs,ht] using h
lemma HD (f g:Ei A) (p:A→ Prop) (hf:∀ a,p (f a)↔p a) (hg:∀ a,p (g a)↔p a):A1 (f.subtypePerm hf) (g.subtypePerm hg)=(A1 f g).comap Sb:=by
 have hinv:∀ a b,A1 f g a b→ (p a↔p b):=by
  intro a b h
  have hh:A1 f g ≤ S0 p:=by
   apply s0
   ·intro a b h;exact pr (VW f p hf h)
   ·intro a b h;exact pr (VW g p hg h)
  exact propext_iff.mp (hh h)
 apply ly
 ·apply s0
  ·intro x y h
   exact (show EP f ≤ A1 f g from lu)
    (Perm.sameCycle_subtypePerm.mp h)
  ·intro x y h
   exact (show EP g ≤ A1 f g from lg)
    (Perm.sameCycle_subtypePerm.mp h)
 ·intro x y h
  change A1 f g x.val y.val at h;rw [A1,SF] at h
  have hh (a b:A) (h:Rl (⇑(EP f) ⊔ ⇑(EP g)) a b):∀ ha:p a,∀ hb:p b,A1 (f.subtypePerm hf) (g.subtypePerm hg) ⟨a,ha⟩ ⟨b,hb⟩:=by
   induction h with
   | rel a b h =>
    intro ha hb
    rcases h with h | h
    ·exact (show EP (f.subtypePerm hf)≤_ from lu)
      (Perm.sameCycle_subtypePerm.mpr h)
    ·exact (show EP (g.subtypePerm hg)≤_ from lg)
      (Perm.sameCycle_subtypePerm.mpr h)
   | refl a=>intros;exact (A1 (f.subtypePerm hf) (g.subtypePerm hg)).refl _
   | symm a b h ih=>intros;exact (A1 (f.subtypePerm hf) (g.subtypePerm hg)).symm (ih _ _)
   | trans a b c hab VR ih₁ ih₂ =>
    intro ha hc
    have hab':A1 f g a b:=by rwa [A1,SF]
    have hb:p b:=(hinv a b hab').mp ha
    exact (A1 (f.subtypePerm hf) (g.subtypePerm hg)).trans (ih₁ ha hb) (ih₂ hb hc)
  exact hh _ _ h x.property y.property
lemma Hj (f g:Ei A) (p:A→ Prop) (hf:∀ a,p (f a)↔p a) (hg:∀ a,p (g a)↔p a):Ae f g=Ae (f.subtypePerm hf) (g.subtypePerm hg)+Ae (f.subtypePerm (p:=fun a=>¬p a) (fun a=>nt (hf a)))
    (g.subtypePerm (p:=fun a=>¬p a) (fun a=>nt (hg a))):=by
 have hh:A1 f g ≤ S0 p:=by
  apply s0
  ·intro a b h;exact pr (VW f p hf h)
  ·intro a b h;exact pr (VW g p hg h)
 simpa only [Ae,HD] using
  HN (A1 f g) p (fun _ _ h=>propext_iff.mp (hh h))
lemma An.restrict {f g:Ei A} (h:An f g) (p:A→ Prop) (hf:∀ a,p (f a)↔p a) (hg:∀ a,p (g a)↔p a):An (f.subtypePerm hf) (g.subtypePerm hg):=by
 have lJ:∀ a,p ((f*g) a)↔p a:=fun a=>(hf (g a)).trans (hg a)
 have hF:=Cn f p hf
 have hG:=Cn g p hg
 have mO:=Cn (f*g) p lJ
 rw [← eP f g hf hg,← eP (p:=fun a=>¬p a) f g (fun a=>nt (hf a)) (fun a=>nt (hg a))] at mO
 have hC:=Hj f g p hf hg
 have hA:Ft A=Ft {a // p a}+Ft {a // ¬p a} :=by simpa only [F6] using (Fp (EC p)).symm
 have hB:=KU (f.subtypePerm (p:=fun a=>¬p a) (fun a=>nt (hf a)))
  (g.subtypePerm (p:=fun a=>¬p a) (fun a=>nt (hg a)))
 have hB':=KU (f.subtypePerm hf) (g.subtypePerm hg)
 unfold An at h ⊢;omega
end A5.AA
namespace A5.AA
open Equiv
open scoped Classical
variable {A B:Type*} [Fn A] [Fn B]
omit [Fn A] [Fn B] in
lemma Dp (f:Ei A) (g:Ei B) (e:A→ B) (he:∀ a,e (f a)=g (e a)) (n:ℕ) (a:A):e ((f^n) a)=(g^n) (e a):=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw [po,Eu,he,ih,po,Eu]
lemma OZ (f:Ei A) (g:Ei B) (e:A ≃ B) (he:∀ a,e (f a)=g (e a)) (a b:A):f.SameCycle a b↔g.SameCycle (e a) (e b):=by
 constructor
 ·intro h
  obtain ⟨n,hn⟩:=h.exists_nat_pow_eq
  exact ⟨(n:ℤ),by rw [zo,← Dp f g e he,hn]⟩
 ·intro h
  obtain ⟨n,hn⟩:=h.exists_nat_pow_eq
  refine ⟨(n:ℤ),e.injective ?_⟩
  rwa [zo,Dp f g e he]
lemma DT (f:Ei A) (g:Ei B) (e:A ≃ B) (he:∀ a,e (f a)=g (e a)):A8 f=A8 g:=c7 (Qc e (OZ f g e he))
omit [Fn B] in
lemma OS (f g:Ei A) (f' g':Ei B) (e:A→ B) (hf:∀ a,e (f a)=f' (e a)) (hg:∀ a,e (g a)=g' (e a)):A1 f g≤(A1 f' g').comap e:=by
 apply s0
 ·apply XU
  intro a;change A1 f' g' (e a) (e (f a));rw [hf];exact (show EP f' ≤ A1 f' g' from lu)
   (Perm.sameCycle_apply_right.mpr (Ee f' _))
 ·apply XU
  intro a;change A1 f' g' (e a) (e (g a));rw [hg];exact (show EP g' ≤ A1 f' g' from lg)
   (Perm.sameCycle_apply_right.mpr (Ee g' _))
lemma Ol (f g:Ei A) (f' g':Ei B) (e:A ≃ B) (hf:∀ a,e (f a)=f' (e a)) (hg:∀ a,e (g a)=g' (e a)) (a b:A):A1 f g a b↔A1 f' g' (e a) (e b):=by
 constructor
 ·exact fun h=>OS f g f' g' e hf hg h
 ·intro h
  have hf' (b:B):e.symm (f' b)=f (e.symm b) :=by apply e.injective;simp only [e.apply_symm_apply,hf]
  have hg' (b:B):e.symm (g' b)=g (e.symm b) :=by apply e.injective;simp only [e.apply_symm_apply,hg]
  have hh:=OS f' g' f g e.symm hf' hg' h
  simpa only [Setoid.comap_rel,e.symm_apply_apply] using hh
lemma GX (f g:Ei A) (f' g':Ei B) (e:A ≃ B) (hf:∀ a,e (f a)=f' (e a)) (hg:∀ a,e (g a)=g' (e a)):Ae f g=Ae f' g':=c7 (Qc e (Ol f g f' g' e hf hg))
def E5:A ⊕ B→ Prop:=Sum.elim (fun _=>True) (fun _=>fl)
def Pf:{z:A ⊕ B // E5 z} ≃ A where
 toFun z:=match z with
  | ⟨.inl a,_⟩=>a
  | ⟨.inr _,h⟩=>fa h
 invFun a:=⟨.inl a,Tr⟩
 left_inv z:=by rcases z with ⟨a|b,h⟩;rfl;exact h.elim
 right_inv _:=rf
def Nj:{z:A ⊕ B // ¬E5 z} ≃ B where
 toFun z:=match z with
  | ⟨.inl _,h⟩=>fa (h Tr)
  | ⟨.inr b,_⟩=>b
 invFun b:=⟨.inr b,not_false⟩
 left_inv z:=by rcases z with ⟨a|b,h⟩;exact (h Tr).elim;rfl
 right_inv _:=rf
omit [Fn A] [Fn B] in
lemma Va (f:Ei A) (g:Ei B) (z:A ⊕ B):E5 ((f.sumCongr g) z)↔E5 z:=by cases z <;> rfl
omit [Fn A] [Fn B] in
lemma Gn (f:Ei A) (g:Ei B) (z:{z:A ⊕ B // E5 z}):Pf ((f.sumCongr g).subtypePerm (Va f g) z)=f (Pf z) :=by rcases z with ⟨a|b,h⟩;rfl;exact h.elim
omit [Fn A] [Fn B] in
lemma G1 (f:Ei A) (g:Ei B) (z:{z:A ⊕ B // ¬ E5 z}):Nj ((f.sumCongr g).subtypePerm (p:=fun z=>¬E5 z)
   (fun z=>nt (Va f g z)) z)=g (Nj z):=by
 rcases z with ⟨a|b,h⟩;exact (h Tr).elim;rfl
lemma Ko (f:Ei A) (g:Ei B):A8 (f.sumCongr g)=A8 f+A8 g :=by rw [Cn (f.sumCongr g) E5 (Va f g),DT _ f Pf (Gn f g),DT _ g Nj (G1 f g)]
lemma QE (f g:Ei A) (f' g':Ei B):Ae (f.sumCongr f') (g.sumCongr g')=Ae f g+Ae f' g':=by
 rw [Hj (f.sumCongr f') (g.sumCongr g') E5 (Va f f') (Va g g'),GX _ _ f g Pf (Gn f f') (Gn g g'),GX _ _ f' g' Nj (G1 f f') (G1 g g')]
omit [Fn A] [Fn B] in
lemma sum_mul (f g:Ei A) (f' g':Ei B):(f.sumCongr f')*(g.sumCongr g')=(f*g).sumCongr (f'*g') :=by ext z;cases z <;> rfl
lemma An.sum {f g:Ei A} {f' g':Ei B} (h:An f g) (h':An f' g'):An (f.sumCongr f') (g.sumCongr g'):=by
 unfold An at *
 rw [sum_mul,Ko,Ko,Ko,QE,F6];omega
end A5.AA
end OAI
end
section
namespace OAI
namespace A5.AA
open Equiv
open scoped Classical
variable {A:Type*} [Fn A]
lemma JL (f g:Ei A):A8 (f*g)=A8 (g*f):=DT (f*g) (g*f) g (fun _=>rf)
omit [Fn A] in
lemma Ht (f g:Ei A):A1 f g=A1 g f:=sup_comm _ _
omit [Fn A] in
lemma PM (f g:Ei A):Ae f g=Ae g f :=by simp only [Ae,Ht f g]
lemma An.symm {f g:Ei A} (h:An f g):An g f :=by simpa only [An,JL g f,PM g f,a4 (A8 g) (A8 f)] using h
lemma An.swap_left {f g:Ei A} (hp:An f g) {a b:A} (hab:f.SameCycle a b):An (Ev a b*f) g:=by
 by_cases he:a=b
 ·subst b
  rw [Ef];change An (1*f) g
  rwa [oe]
 let f':=Ev a b*f
 have hc:A8 f'=A8 f+1 :=by simpa only [A8,cr] using ae f he hab
 have HT:¬ f'.SameCycle a b:=Gf f he hab
 have MD:Ev a b*f'=f :=by dsimp [f'];rw [←ml,Ea,oe]
 have hj:A1 f g=CO (A1 f' g) a b:=by
  have h:=am f' g HT
  rwa [MD] at h
 have GQ:Ev a b*(f'*g)=f*g:=by rw [←ml,MD]
 by_cases Vc:A1 f' g a b
 ·have hcomp:Ae f g=Ae f' g:=by
   simp only [Ae,hj,DO _ Vc]
  have hb:=KU f' g
  have hh:=Kx (f'*g) a b
  rw [GQ] at hh;change An f' g;dsimp [An] at hp ⊢;omega
 ·have hcomp:Ae f g+1=Ae f' g:=by
   simpa only [Ae,hj] using Hc (A1 f' g) Vc
  have hh:A8 (f*g)+1=A8 (f'*g):=by
   have h:=VX (f'*g)
    (fun h=>Vc (VY f' g h))
   rwa [GQ] at h
  change An f' g;dsimp [An] at hp ⊢;omega
lemma An.swap_right {f g:Ei A} (hp:An f g) {a b:A} (hab:g.SameCycle a b):An f (Ev a b*g) :=
 (hp.symm.swap_left hab).symm
lemma An.Y2 {f g:Ei A} (hp:An f g) {a b:A} (hab:¬ A1 f g a b):An (Ev a b*f) g:=by
 have jY:¬ f.SameCycle a b:=fun h=>hab
  ((show EP f ≤ A1 f g from lu) h)
 have iA:¬ (f*g).SameCycle a b:=fun h=>hab (VY f g h)
 have hc:=VX f jY
 have hd:=VX (f*g) iA
 have hj:=am f g jY
 have hcomp:Ae (Ev a b*f) g+1=Ae f g :=by simpa only [Ae,hj] using Hc (A1 f g) hab
 rw [←ml] at hd;dsimp [An] at hp ⊢;omega
lemma An.Q4 {f g:Ei A} (hp:An f g) {a b:A} (hab:¬ A1 f g a b):An f (Ev a b*g):=by
 apply An.symm;apply hp.symm.Y2
 rwa [Ht]
omit [Fn A] in
lemma D9 {C:Type*} (r f:Ei A) (A6:A→ C) (hc:∀ a,A6 ((r*f) a)=A6 a) {a b:A} (hab:A6 (r a)=A6 (r b)):∀ z,A6 ((r*(Ev a b*f)) z)=A6 z :=by intro z;change (A6 ∘ r) (Ev a b (f z))=A6 z;rw [Br (A6 ∘ r) hab];exact hc z
end A5.AA
namespace A5.AA
open Equiv
open scoped Classical
variable {A:Type*} [Fn A]
omit [Fn A] in
lemma GE {C:Type*} (r f:Ei A) (hi:Iv r) (A6:A→ C) (hc:∀ z,A6 ((r*f) z)=A6 z) {a b:A} (hl:A6 (r a)=A6 b) (hr:A6 a=A6 (r b)):∀ z,A6 ((BX r a b*f) z)=A6 z :=by intro z;rw [Dg r f hi];change A6 (Ev (r a) b (Ev a (r b) ((r*f) z)))=A6 z;rw [Br A6 hl,Br A6 hr,hc]
lemma D5 {C:Type*} (r f:Ei A) (hi:Iv r) (hn:∀ z,r z≠z) (A6:A→ C) (hc:∀ z,A6 ((r*f) z)=A6 z) {a b:A} (hab:A6 a≠A6 b) (hl:A6 (r a)=A6 b) (hr:A6 a=A6 (r b)) (gX:(r*f).SameCycle (r a) b) (hp:An r f):An (BX r a b) f:=by
 by_cases h:r a=b
 ·have hr:BX r a b=r:=by
   unfold BX;rw [h,Ef];change 1*r*1=r;simp
  rwa [hr]
 ·exact Uz r f hi hn A6 hc hab hl hr h gX hp
omit [Fn A] in
lemma D1 (r:Ei A) (hi:Iv r) {a b z:A} (KR:z≠a) (Uj:z≠b) (bW:r z≠a) (ZU:r z≠b):BX r a b z=r z:=by
 have iV:z≠r a:=by intro h;apply bW;rw [h,hi]
 simp only [BX,Eu,Es iV Uj,Es (r.injective.ne KR) ZU]
def AO:Ei (Fi 6):=Ev 0 2*Ev 0 1*Ev 3 5*Ev 3 4
lemma NX:AO 0=1:=by norm_num [AO,Eu,Ew,Fx]
lemma MB:AO 1=2:=by norm_num [AO,Eu,Ew,Fx]
lemma T3:AO 2=0:=by norm_num [AO,Eu,Ew,Fx]
lemma PY:AO 3=4:=by norm_num [AO,Eu,Ew,Fx]
lemma Os:AO 4=5:=by norm_num [AO,Eu,Ew,Fx]
lemma QJ:AO 5=3:=by norm_num [AO,Eu,Ew,Fx]
def AN:Ei (Fi 6):=Ev 0 3*Ev 1 5*Ev 2 4
lemma Uq:AN 0=3:=by norm_num [AN,Eu,Ew,Fx]
lemma V8:AN 1=5:=by norm_num [AN,Eu,Ew,Fx]
lemma V9:AN 2=4:=by norm_num [AN,Eu,Ew,Fx]
lemma Ur:AN 3=0:=by norm_num [AN,Eu,Ew,Fx]
lemma Uo:AN 4=2:=by norm_num [AN,Eu,Ew,Fx]
lemma Un:AN 5=1:=by norm_num [AN,Eu,Ew,Fx]
lemma SH:A8 AO=2:=by
 have h:=WN AO 3 (fun a=>GH AO a (by fin_cases a <;> norm_num [po,Eu,AO,Ew,Fx]) (by fin_cases a <;> norm_num [AO,Eu,Ew,Fx]))
 have hh:(6:ℕ)=3*A8 AO :=by simpa only [Fy,A8,cr] using h
 omega
omit [Fn A] in
lemma Hs {B:Type*} (r:Ei A) (t:Ei B) (e:B→ A) (he:∀ b,r (e b)=e (t b)) (a:A):r a∈ra e↔a∈ra e:=by
 constructor
 ·rintro ⟨b,hb⟩
  refine ⟨t⁻¹ b,r.injective ?_⟩
  rw [he];change e (t (t.symm b))=r a
  rwa [t.apply_symm_apply]
 ·rintro ⟨b,rfl⟩
  exact ⟨t b,(he b).symm⟩
lemma Gv (r f:Ei A) {a b:A} (h:A1 r f (r a) b):A1 (BX r a b) f ≤ A1 r f :=by rw [D7 r f h];exact HI _ _ _
lemma OM {C:Type*} (r f:Ei A) (hi:Iv r) (hn:∀ z,r z≠z) (A6:A→ C) (hc:∀ z,A6 ((r*f) z)=A6 z) (e:Fi 6 ↪ A) (hf:∀ j,f (e j)=e (AO j)) (he:r (e 0)=e 3) (nC:A6 (e 1)≠A6 (e 0)) (nB:A6 (e 2)≠A6 (e 1)) (co:A6 (e 1)=A6 (e 4)) (hp:An r f):∃ r':Ei A,Iv r'∧(∀ z,r' z≠z)∧An r' f∧(∀ z,A6 ((r'*f) z)=A6 z)∧(∀ j,r' (e j)=e (AN j))∧r'=BX (BX r (e 1) (e 5)) (e 2) (e 4)∧A1 r' f ≤ A1 r f:=by
 have h3:r (e 3)=e 0:=by rw [← he,hi]
 have DU {i j:Fi 6} (h:i≠j):e i≠e j:=e.injective.ne h
 have kb:f (e 0)=e 1:=by simpa [NX,MB,T3,PY,Os,QJ] using hf 0
 have ka:f (e 1)=e 2:=by simpa [NX,MB,T3,PY,Os,QJ] using hf 1
 have mR:f (e 2)=e 0:=by simpa [NX,MB,T3,PY,Os,QJ] using hf 2
 have mQ:f (e 3)=e 4:=by simpa [NX,MB,T3,PY,Os,QJ] using hf 3
 have k9:f (e 4)=e 5:=by simpa [NX,MB,T3,PY,Os,QJ] using hf 4
 have k8:f (e 5)=e 3:=by simpa [NX,MB,T3,PY,Os,QJ] using hf 5
 have ke:A6 (e 5)=A6 (e 0) :=by simpa only [Eu,k8,h3] using (hc (e 5)).symm
 have mX:A6 (e 2)=A6 (e 3) :=by simpa only [Eu,mR,he] using (hc (e 2)).symm
 have hl₁:A6 (r (e 1))=A6 (e 5) :=by rw [ke];simpa only [Eu,kb] using hc (e 0)
 have hr₁:A6 (e 1)=A6 (r (e 5)) :=by rw [co];simpa only [Eu,k9] using (hc (e 4)).symm
 have gX₁:(r*f).SameCycle (r (e 1)) (e 5):=by
  have hA:(r*f).SameCycle (e 0) (r (e 1)):=by
   simpa only [Eu,kb] using
    (Perm.sameCycle_apply_right.mpr (Ee (r*f) (e 0)))
  have hB:(r*f).SameCycle (e 5) (e 0):=by
   simpa only [Eu,k8,h3] using
    (Perm.sameCycle_apply_right.mpr (Ee (r*f) (e 5)))
  exact (hB.trans hA).symm
 let r₁:=BX r (e 1) (e 5)
 have hi₁:Iv r₁:=CA r hi _ _
 have hn₁:∀ z,r₁ z≠z:=K4 r hn _ _
 have hp₁:An r₁ f:=D5 r f hi hn A6 hc
  (by rwa [ke]) hl₁ hr₁ gX₁ hp
 have hc₁:∀ z,A6 ((r₁*f) z)=A6 z:=GE r f hi A6 hc hl₁ hr₁
 have VT:r₁ (e 0)=e 3 :=by rw [D1 r hi (DU (by decide)) (DU (by decide)) (by rw [he];exact DU (by decide)) (by rw [he];exact DU (by decide)),he]
 have nA:r₁ (e 3)=e 0:=by rw [← VT,hi₁]
 have h7:r₁ (e 1)=e 5:=CI r hn (DU (by decide))
 have Yv:r₁ (e 5)=e 1:=by rw [← h7,hi₁]
 have hl₂:A6 (r₁ (e 2))=A6 (e 4) :=by rw [← co];simpa only [Eu,ka] using hc₁ (e 1)
 have hr₂:A6 (e 2)=A6 (r₁ (e 4)) :=by rw [mX];simpa only [Eu,mQ] using (hc₁ (e 3)).symm
 have gX₂:(r₁*f).SameCycle (r₁ (e 2)) (e 4):=by
  have hA:(r₁*f).SameCycle (e 1) (r₁ (e 2)):=by
   simpa only [Eu,ka] using
    (Perm.sameCycle_apply_right.mpr (Ee (r₁*f) (e 1)))
  have hB:(r₁*f).SameCycle (e 4) (e 1):=by
   simpa only [Eu,k9,Yv] using
    (Perm.sameCycle_apply_right.mpr (Ee (r₁*f) (e 4)))
  exact (hB.trans hA).symm
 let r₂:=BX r₁ (e 2) (e 4)
 have hi₂:Iv r₂:=CA r₁ hi₁ _ _
 have hn₂:∀ z,r₂ z≠z:=K4 r₁ hn₁ _ _
 have hp₂:An r₂ f:=D5 r₁ f hi₁ hn₁ A6 hc₁
  (by rwa [← co]) hl₂ hr₂ gX₂ hp₁
 have hc₂:∀ z,A6 ((r₂*f) z)=A6 z:=GE r₁ f hi₁ A6 hc₁ hl₂ hr₂
 have kh:r₂ (e 0)=e 3 :=by rw [D1 r₁ hi₁ (DU (by decide)) (DU (by decide)) (by rw [VT];exact DU (by decide)) (by rw [VT];exact DU (by decide)),VT]
 have Xz:r₂ (e 1)=e 5 :=by rw [D1 r₁ hi₁ (DU (by decide)) (DU (by decide)) (by rw [h7];exact DU (by decide)) (by rw [h7];exact DU (by decide)),h7]
 have kg:r₂ (e 2)=e 4:=CI r₁ hn₁ (DU (by decide))
 refine ⟨r₂,hi₂,hn₂,hp₂,hc₂,?_,rf,?_⟩
 ·intro j
  fin_cases j
  ·simpa [Uq,V8,V9,Ur,Uo,Un] using kh
  ·simpa [Uq,V8,V9,Ur,Uo,Un] using Xz
  ·simpa [Uq,V8,V9,Ur,Uo,Un] using kg
  ·change r₂ (e 3)=e (AN 3)
   simp only [Ur];rw [← kh,hi₂]
  ·change r₂ (e 4)=e (AN 4)
   simp only [Uo];rw [← kg,hi₂]
  ·change r₂ (e 5)=e (AN 5)
   simp only [Un];rw [← Xz,hi₂]
 ·exact (Gv r₁ f (VY r₁ f gX₂)).trans
   (Gv r f (VY r f gX₁))
end A5.AA
namespace A5.AA
open Equiv
open scoped Classical
variable {A B:Type*} [Fn A] [Fn B]
omit [Fn A] [Fn B] in
lemma Dh {E:Type*} (r:Ei A) (label:A→ E) (flip:E→ E) (hr:∀ a,label (r a)=flip (label a)) {a b:A} (hl:label (r a)=label b):∀ z,label (BX r a b z)=flip (label z) :=by intro z;simp only [BX,Eu,Br label hl,hr]
end A5.AA
namespace A5
open Equiv
open scoped Classical
variable {A:Type*}
lemma P6 (x y:A) (xs ys:Li A):(x :: xs ++ y :: ys).formPerm=(x :: xs).formPerm*Ev ((x::xs).getLast (by simp)) y*(y::ys).formPerm:=by
 induction xs generalizing x with
 | nil=>simp only [List.cons_append,List.nil_append,LQ,List.formPerm_singleton,
   List.getLast_singleton,oe]
 | cons z xs ih =>
  simpa only [List.cons_append,LQ,List.getLast_cons_cons,ml] using
   cn (fun p:Ei A=>Ev x z*p) (ih z)
lemma NR (x y:A) (xs ys:Li A) (hy:y∉x::xs):(x :: xs ++ y :: ys).formPerm=Ev x y*((x::xs).formPerm*(y::ys).formPerm) :=by rw [P6,el,lL,lP hy,ml]
def AI (f:Ei A) (l:Li A):Prop:=l.Nodup∧∀ a∈l,f a=l.formPerm a
lemma AI.mem_iff {f:Ei A} {l:Li A} (h:AI f l) (a:A):f a∈l↔a∈l:=by
 constructor
 ·intro ha
  let b:=l.formPerm.symm (f a)
  have hb:b∈l :=by apply List.mem_of_formPerm_apply_mem (l:=l);simpa only [b,Equiv.apply_symm_apply] using ha
  have he:f b=f a:=by rw [h.2 b hb];exact l.formPerm.apply_symm_apply _
  rwa [f.injective he] at hb
 ·intro ha
  rw [h.2 a ha];exact Ly ha
lemma AI.not_mem_iff {f:Ei A} {l:Li A} (h:AI f l) (a:A):f a∉l↔a∉l:=nt (h.mem_iff a)
lemma Dc {B:Type*} (e:A ↪ B) (l:Li A) (a:A):(l.map e).formPerm (e a)=e (l.formPerm a):=by
 induction l using List.twoStepInduction with
 | nil=>rfl
 | singleton x=>rfl
 | cons_cons x y xs _ ih =>
  change Ev (e x) (e y) (((y::xs).map e).formPerm (e a))=e (Ev x y ((y::xs).formPerm a));rw [ih y,e.injective.swap_apply]
lemma AI.conjugate {B:Type*} {f:Ei A} {g:Ei B} {l:Li A} (h:AI f l) (e:A ↪ B) (he:∀ a,g (e a)=e (f a)):AI g (l.map e):=by
 refine ⟨h.1.map e.injective,?_⟩
 intro b hb;obtain ⟨a,ha,rfl⟩:=Lm.mp hb;rw [he,h.2 a ha];exact (Dc e l a).symm
lemma AI.rotate {f:Ei A} {l:Li A} (h:AI f l) (n:ℕ):AI f (l.rotate n):=by
 refine ⟨List.nodup_rotate.mpr h.1,?_⟩
 intro a ha;rw [List.formPerm_rotate l h.1 n];exact h.2 a (L0.mp ha)
end A5
namespace A5.AA
open Equiv
open scoped Classical
variable {A:Type*} [Fn A]
lemma KP (r f:Ei A) {a b:A} (h:f.SameCycle a b):A1 r (Ev a b*f) ≤ A1 r f:=by
 by_cases he:a=b
 ·subst b
  simp only [Ef];change A1 r (1*f) ≤ A1 r f;rw [oe]
 have hn:=Gf f he h
 have hj:=am (Ev a b*f) r hn
 have hr:Ev a b*(Ev a b*f)=f :=by rw [←ml,Ea,oe]
 rw [hr,Ht f r,Ht (Ev a b*f) r] at hj;rw [hj];exact HI _ a b
lemma V1 {C E:Type*} (r f:Ei A) (hi:Iv r) (hn:∀ a,r a≠a) (label:A→ E) (flip:E→ E) (EU:Iv flip) (A6:E→ C) (YW:∀ e,A6 e≠A6 (flip e)) (hl:∀ a,label (r a)=flip (label a)) (hc:∀ a,A6 (label ((r*f) a))=A6 (label a)) (hp:An r f) {a b:A} (hab:a≠b) (hf:f b=a) (he:label a=flip (label b)):∃ r' f':Ei A,Iv r'∧(∀ z,r' z≠z)∧An r' f'∧(∀ z,label (r' z)=flip (label z))∧(∀ z,A6 (label ((r'*f') z))=A6 (label z))∧r' a=b∧r' b=a∧f' a=b∧f' b=a∧A1 r' f' ≤ A1 r f∧(∀ z,f z≠b→ f z≠f a→ f' z=f z)∧f'=Ev b (f a)*f:=by
 have CW:(A6 ∘ label) (r a)=(A6 ∘ label) b :=by dsimp;rw [hl,he,EU]
 have Ci:(A6 ∘ label) a=(A6 ∘ label) (r b) :=by dsimp;rw [hl,he]
 have WT:(A6 ∘ label) a≠(A6 ∘ label) b :=by dsimp;rw [he];exact (YW (label b)).symm
 have gX:(r*f).SameCycle (r a) b:=by
  have h:=Perm.sameCycle_apply_right.mpr (Ee (r*f) b)
  simpa only [Eu,hf] using h.symm
 let r':=BX r a b
 have hi':=CA r hi a b
 have hn':=K4 r hn a b
 have hp':An r' f:=D5 r f hi hn (A6 ∘ label) hc
  WT CW Ci gX hp
 have hc':∀ z,A6 (label ((r'*f) z))=A6 (label z):=GE r f hi (A6 ∘ label) hc CW Ci
 have ha:r' a=b:=CI r hn hab
 have hb:r' b=a:=by rw [←ha,hi']
 have dH:∀ z,label (r' z)=flip (label z):=Dh r label flip hl
  (by rw [hl,he,EU])
 let f':=Ev b (f a)*f
 have fd:f.SameCycle b (f a):=by
  have hh:f.SameCycle b a :=by simpa only [hf] using (Perm.sameCycle_apply_right.mpr (Ee f b))
  exact Perm.sameCycle_apply_right.mpr hh
 have hp'':An r' f':=hp'.swap_right fd
 have ha':f' a=b:=El b (f a)
 have hb':f' b=a:=by
  change Ev b (f a) (f b)=a;rw [hf,Es hab];intro h
  have:=f.injective (h.symm.trans hf.symm)
  exact hab this
 have W1:A6 (label (r' b))=A6 (label (r' (f a))) :=by rw [hb];exact (hc' a).symm
 have fY:A1 r' f' ≤ A1 r f:=(KP r' f fd).trans
   (Gv r f (VY r f gX))
 refine ⟨r',f',hi',hn',hp'',dH,D9 r' f (A6 ∘ label) hc' W1,ha,hb,ha',hb',fY,?_,rf⟩
 intro z hz₁ hz₂;exact Es hz₁ hz₂
end A5.AA
end OAI
end
section
namespace OAI
namespace A5
open Equiv AA
open scoped Classical
structure Ab {E V:Type} (flip:E→ E) (A6:E→ V)
  (face:E→ E→ E→ Prop) (w:Li E) where
 Aq:Type
 [finiteDart:Fn Aq]
 reverse:Ei Aq
 A3:Ei Aq
 Aa:Iv reverse
 Ay:∀ d,reverse d≠d
 label:Aq→ E
 Au:∀ d,label (reverse d)=flip (label d)
 color_next:∀ d,A6 (label ((reverse*A3) d))=A6 (label d)
 Bj:An reverse A3
 A4:Li Aq
 Ac:AI A3 A4
 Am:A4.map label=w
 triangular:∀ d,(∃ b∈A4,A1 reverse A3 d b)→ d∉A4 →
  (A3^3) d=d∧A3 d≠d∧face (label d) (label (A3 d)) (label ((A3^2) d))
instance {E V:Type} {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop} {w:Li E} (F:Ab flip A6 face w):Fn F.Aq:=F.finiteDart
namespace Ab
variable {E V:Type} {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop}
def empty:Ab flip A6 face [] where
 Aq:=Fi 0
 reverse:=1
 A3:=1
 Aa:=fun _=>rf
 Ay:=by intro d;exact Fm d
 label:=Fm
 Au:=by intro d;exact Fm d
 color_next:=by intro d;exact Fm d
 Bj :=by simp only [An,oe,I7,HE,Fy]
 A4:=[]
 Ac:=⟨by simp,by simp⟩
 Am:=rf
 triangular:=by intro d;exact Fm d
def rotate {w:Li E} (D:Ab flip A6 face w) (n:ℕ):Ab flip A6 face (w.rotate n) where
 Aq:=D.Aq
 reverse:=D.reverse
 A3:=D.A3
 Aa:=D.Aa
 Ay:=D.Ay
 label:=D.label
 Au:=D.Au
 color_next:=D.color_next
 Bj:=D.Bj
 A4:=D.A4.rotate n
 Ac:=D.Ac.rotate n
 Am:=by rw [ay,D.Am]
 triangular:=by
  intro d hd hn
  apply D.triangular d
  ·obtain ⟨b,hb,ZZ⟩:=hd
   exact ⟨b,L0.mp hb,ZZ⟩
  ·simpa only [L0] using hn
end Ab
end A5
namespace A5.AA
open Equiv
open scoped Classical
variable {A:Type*} [Fn A]
lemma An.involution (r:Ei A) (h:Iv r):An r r:=by
 have hr:r*r=1:=Ex h
 have hc:Ae r r=A8 r :=by simp only [Ae,A1,sup_idem,A8,B5]
 simp only [An,hr,I7,hc];omega
end A5.AA
namespace A5.Ab
open Equiv AA
open scoped Classical
variable {E V:Type} {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop}
def backtrack (EU:Iv flip) (e:E):Ab flip A6 face [e,flip e] where
 Aq:=Fi 2
 reverse:=Ev 0 1
 A3:=Ev 0 1
 Aa:=Ey 0 1
 Ay:=by intro a;fin_cases a <;> norm_num [Ew,Fx]
 label:=fun d=>if d=0 then e else flip e
 Au:=by
  intro d
  fin_cases d <;> norm_num [Ew,Fx]
  exact (EU e).symm
 color_next:=by intro d;simp only [Eu,Ey]
 Bj:=An.involution _ (Ey 0 1)
 A4:=[0,1]
 Ac:=⟨by decide,by intro a _;fin_cases a <;> simp⟩
 Am:=by simp
 triangular:=by intro d _ hn;fin_cases d <;> simp at hn
end A5.Ab
namespace A5
open Equiv AA
open scoped Classical
variable {A:Type*}
lemma AI.step {f:Ei A} {l:Li A} (h:AI f l) (n:ℕ) (hn:n+1 < l.length):f l[n]=l[n+1] :=by rw [h.2 _ (lE _)];exact LP l h.1 n hn
lemma AI.Nl {f:Ei A} {a b:A} {l:Li A} (h:AI f (b::a::l)):AI (Ev b (f a)*f) l∧(∀ z,z∉b::a::l→ (Ev b (f a)*f) z=f z):=by
 constructor
 ·refine ⟨h.1.of_cons.of_cons,?_⟩
  intro z hz
  cases l with
  | nil=>simp at hz
  | cons c cs =>
   have UK:f a=c:=h.step 1 (by simp)
   have lU:c∉[b,a]:=by
    have hh:=h.1
    simp only [L3,Lc] at hh ⊢
    tauto
   have fQ:(b::a::c::cs:Li A).formPerm=Ev b c*(Ev b a*(c::cs).formPerm) :=by simpa only [List.formPerm_pair,List.cons_append,List.nil_append] using NR b c [a] cs lU
   have Ek:(c::cs).formPerm z∈c::cs:=Ly hz
   have UI:(c::cs).formPerm z≠b :=by intro he;apply h.1.notMem;rw [←he];exact Lf a Ek
   have Oq:(c::cs).formPerm z≠a :=by intro he;apply h.1.of_cons.notMem;rwa [←he]
   have d4:z∈b::a::c::cs:=Lf b (Lf a hz)
   rw [Eu,UK,h.2 z d4,fQ];simp only [Eu,Ey,Es UI Oq]
 ·intro z hz
  have gW:=(h.not_mem_iff z).mpr hz
  have UK:=(h.mem_iff a).mpr (by simp)
  apply Es
  ·intro he;apply gW;simp [he]
  ·intro he;apply gW;rwa [he]
lemma WP {f g:Ei A} {l:Li A} (hb:AI f l) (he:∀ z,z∉l→ g z=f z) {a:A} (ha:a∉l) (n:ℕ):(g^n) a=(f^n) a:=by
 have ho (k:ℕ):(f^k) a∉l:=by
  induction k with
  | zero=>exact ha
  | succ k ih =>
   rw [po,Eu];exact (hb.not_mem_iff _).mpr ih
 induction n with
 | zero=>rfl
 | succ n ih=>simp only [po,Eu,ih,he _ (ho n)]
end A5
namespace A5.AA
open Equiv
open scoped Classical
variable {A:Type*}
lemma DC [Fn A] (r f:Ei A) (p:A→ Prop) (hr:∀ a,p (r a)↔p a) (hf:∀ a,p (f a)↔p a) {a b:A} (h:A1 r f a b):p a↔p b:=by
 have hh:A1 r f ≤ S0 p:=by
  apply s0
  ·intro x y h;exact pr (VW r p hr h)
  ·intro x y h;exact pr (VW f p hf h)
 exact propext_iff.mp (hh h)
lemma Dq (f:Ei A) {a b:A} (ha:f a=b) (hb:f b=a) (z:A):(f z=a∨f z=b)↔(z=a∨z=b):=by
 constructor
 ·rintro (h | h)
  ·exact Oi (f.injective (h.trans hb.symm))
  ·exact On (f.injective (h.trans ha.symm))
 ·rintro (rfl | rfl)
  ·exact Oi ha
  ·exact On hb
end A5.AA
namespace A5.Ab
open Equiv AA
open scoped Classical
variable {E V:Type} {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop}
lemma fold {w:Li E} (D:Ab flip A6 face w) (EU:Iv flip) (DU:∀ e,A6 e≠A6 (flip e)) {a b:D.Aq} {l:Li D.Aq} (hb:D.A4=b::a::l) (hl:D.label a=flip (D.label b)):No (Ab flip A6 face (l.map D.label)):=by
 have hbound:AI D.A3 (b::a::l):=hb ▸ D.Ac
 have hab:a≠b:=fun h=>hbound.1.notMem (by simp [h])
 have iP:D.A3 b=a:=by simpa using hbound.step 0 (by simp)
 obtain ⟨r',f',hi',hn',hp',hl',hc',bW,ZU,UK,Xx,hm,_,heq⟩:=V1 D.reverse D.A3 D.Aa D.Ay D.label flip EU
   A6 DU D.Au D.color_next D.Bj hab iP hl
 have K7:=hbound.Nl
 rw [←heq] at K7
 have hnot (z:D.Aq) (hz:z∈l):¬(z=a∨z=b):=by
  rintro (rfl | rfl)
  ·exact hbound.1.of_cons.notMem hz
  ·exact hbound.1.notMem (Lf a hz)
 refine ⟨{
  Aq:=D.Aq
  reverse:=r'
  A3:=f'
  Aa:=hi'
  Ay:=hn'
  label:=D.label
  Au:=hl'
  color_next:=hc'
  Bj:=hp'
  A4:=l
  Ac:=K7.1
  Am:=rf
  triangular:=?_ }⟩
 intro z hz ni;obtain ⟨c,N8,gL⟩:=hz
 have gC:¬(z=a∨z=b):=by
  intro hp
  exact hnot c N8 ((DC r' f' (fun x=>x=a∨x=b) (Dq r' bW ZU) (Dq f' UK Xx) gL).mp hp)
 have WK:z∉b::a::l:=by simp only [Lc];tauto
 have Uu:=D.triangular z ⟨c,by rw [hb];simp only [Lc];tauto,hm gL⟩
  (by rwa [hb])
 have he (n:ℕ):=WP hbound K7.2 WK n
 refine ⟨?_,?_,?_⟩
 ·rw [he 3];exact Uu.1
 ·have BU:f' z=D.A3 z:=K7.2 z WK
  rw [BU];exact Uu.2.1
 ·simpa only [K7.2 z WK,he 2] using Uu.2.2
end A5.Ab
namespace A5
open Equiv AA
open scoped Classical
variable {A:Type*}
lemma AI.join {f:Ei A} {x y:A} {xs ys:Li A} (hx:AI f (x::xs)) (hy:AI f (y::ys)) (hd:LD (x::xs) (y::ys)):AI (Ev x y*f) ((x::xs) ++ (y::ys)):=by
 refine ⟨List.nodup_append.mpr ⟨hx.1,hy.1,by rintro z hz t ht rfl;exact hd hz ht⟩,?_⟩
 intro z hz
 rw [NR x y xs ys (fun h=>hd h (by simp))]
 simp only [Eu];congr 1
 rcases L2.mp hz with hz|hz
 ·rw [lP (fun h=>hd hz h),hx.2 z hz]
 ·rw [lP (fun h=>hd h (Ly hz)),hy.2 z hz]
lemma AI.Nq {f:Ei A} {x y:A} {xs ys:Li A} (hx:AI f (x::xs)) (hy:AI f (y::ys)) (z:A) (hz:z∉(x::xs) ++ (y::ys)):(Ev x y*f) z=f z:=by
 have hn:=not_or.mp (L2.not.mp hz)
 apply Es
 ·intro he;apply (hx.not_mem_iff z).mpr hn.1;simp [he]
 ·intro he;apply (hy.not_mem_iff z).mpr hn.2;simp [he]
end A5
namespace A5.Ab
open Equiv AA
open scoped Classical
variable {E V:Type} {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop}
def DX {w:Li E} (D:Ab flip A6 face w) (a:D.Aq):Prop :=
 ∃ b∈D.A4,A1 D.reverse D.A3 a b
lemma Hl {w:Li E} (D:Ab flip A6 face w) {a b:D.Aq} (h:A1 D.reverse D.A3 a b):D.DX a↔D.DX b:=by
 constructor <;> rintro ⟨c,hc,hc'⟩
 ·exact ⟨c,hc,(A1 D.reverse D.A3).trans ((A1 D.reverse D.A3).symm h) hc'⟩
 ·exact ⟨c,hc,(A1 D.reverse D.A3).trans h hc'⟩
lemma Gl {w:Li E} (D:Ab flip A6 face w) (a:D.Aq):D.DX (D.reverse a)↔D.DX a :=
 D.Hl ((show EP D.reverse ≤ A1 D.reverse D.A3 from lu) (Perm.sameCycle_apply_left.mpr (Ee _ _)))
lemma Jj {w:Li E} (D:Ab flip A6 face w) (a:D.Aq):D.DX (D.A3 a)↔D.DX a :=
 D.Hl ((show EP D.A3 ≤ A1 D.reverse D.A3 from lg) (Perm.sameCycle_apply_left.mpr (Ee _ _)))
lemma Um {w:Li E} (D:Ab flip A6 face w) {a:D.Aq} (ha:a∈D.A4):D.DX a :=
 ⟨a,ha,(A1 D.reverse D.A3).refl _⟩
lemma wedge {w w':Li E} (D:Ab flip A6 face w) (D':Ab flip A6 face w') {a:D.Aq} {b:D'.Aq} {l:Li D.Aq} {l':Li D'.Aq} (ha:D.A4=a::l) (hb:D'.A4=b::l') (hc:A6 (flip (D.label a))=A6 (flip (D'.label b))):No (Ab flip A6 face (w++w')):=by
 let:De (D.Aq ⊕ D'.Aq):=Cl _
 let r:=D.reverse.sumCongr D'.reverse
 let f:=D.A3.sumCongr D'.A3
 let lab:D.Aq ⊕ D'.Aq→ E:=Sum.elim D.label D'.label
 let g:=Ev (Sum.inl a) (Sum.inr b)*f
 let bd:=(D.A4.map Sum.inl) ++ (D'.A4.map Sum.inr)
 have CW:AI f ((a::l).map Sum.inl):=(ha ▸ D.Ac).conjugate ⟨Sum.inl,Sum.inl_injective⟩ (fun _=>rf)
 have Ci:AI f ((b::l').map Sum.inr):=(hb ▸ D'.Ac).conjugate ⟨Sum.inr,Sum.inr_injective⟩ (fun _=>rf)
 have YE:LD ((a::l).map (@Sum.inl D.Aq D'.Aq))
   ((b::l').map Sum.inr):=by
  intro z hz hz';obtain ⟨x,_,rfl⟩:=Lm.mp hz;obtain ⟨y,_,hy⟩:=Lm.mp hz'
  cases hy
 have ZV:AI g bd :=by dsimp [g,bd];rw [ha,hb];exact CW.join Ci YE
 have YA:¬ A1 r f (Sum.inl a) (Sum.inr b) :=by intro h;exact (DC r f E5 (Va _ _) (Va _ _) h).mp Tr
 have hr:∀ z,lab (r z)=flip (lab z):=by
  intro z;cases z with
  | inl x=>exact D.Au x
  | inr x=>exact D'.Au x
 have WT:∀ z,A6 (lab ((r*f) z))=A6 (lab z):=by
  intro z;cases z with
  | inl x=>exact D.color_next x
  | inr x=>exact D'.color_next x
 have iL:∀ z,A6 (lab ((r*g) z))=A6 (lab z) :=by apply D9 r f (A6 ∘ lab) WT;change A6 (lab (r (Sum.inl a)))=A6 (lab (r (Sum.inr b)));rw [hr,hr];exact hc
 have H8:∀ z,z∉bd→ g z=f z :=by intro z hz;apply CW.Nq Ci z;simpa only [bd,ha,hb,Lo] using hz
 let act:D.Aq ⊕ D'.Aq→ Prop:=Sum.elim D.DX D'.DX
 have lW:∀ z,act (r z)↔act z:=by
  intro z;cases z with
  | inl x=>exact D.Gl x
  | inr x=>exact D'.Gl x
 have lZ:∀ z,act (f z)↔act z:=by
  intro z;cases z with
  | inl x=>exact D.Jj x
  | inr x=>exact D'.Jj x
 have ms:act (Sum.inl a):=D.Um (by rw [ha];simp)
 have hab:act (Sum.inr b):=D'.Um (by rw [hb];simp)
 have lY:∀ z,act (g z)↔act z :=by intro z;change act (Ev (Sum.inl a) (Sum.inr b) (f z))↔act z;rw [Br act (pr (iff_of_true ms hab))];exact lZ z
 have jx:∀ z,(∃ c∈bd,A1 r g z c)→ act z:=by
  rintro z ⟨c,hc,gL⟩;apply (DC r g act lW lY gL).mpr
  rcases L2.mp hc with hc|hc
  ·obtain ⟨d,hd,rfl⟩:=Lm.mp hc
   exact D.Um hd
  ·obtain ⟨d,hd,rfl⟩:=Lm.mp hc
   exact D'.Um hd
 refine ⟨{
  Aq:=D.Aq ⊕ D'.Aq
  reverse:=r
  A3:=g
  Aa:=?_
  Ay:=?_
  label:=lab
  Au:=hr
  color_next:=iL
  Bj:=(D.Bj.sum D'.Bj).Q4 YA
  A4:=bd
  Ac:=ZV
  Am:=?_
  triangular:=?_ }⟩
 ·intro z
  cases z with
  | inl x=>exact cn Sum.inl (D.Aa x)
  | inr x=>exact cn Sum.inr (D'.Aa x)
 ·intro z he
  cases z with
  | inl x=>exact D.Ay x (Sum.inl.inj he)
  | inr x=>exact D'.Ay x (Sum.inr.inj he)
 ·simp only [bd,La,la]
  change D.A4.map D.label ++ D'.A4.map D'.label=w++w';rw [D.Am,D'.Am]
 ·intro z hz hn
  have bC:=jx z hz
  have hpow (n:ℕ):(g^n) z=(f^n) z:=by
   symm
   apply WP ZV
   ·intro z hz;exact (H8 z hz).symm
   ·exact hn
  cases z with
  | inl x =>
   have bT:x∉D.A4 :=by intro hx;apply hn;exact LC _ (Lm.mpr ⟨x,hx,rf⟩)
   have ht:=D.triangular x bC bT
   have he (n:ℕ):(f^n) (Sum.inl x)=Sum.inl ((D.A3^n) x):=(Dp D.A3 f Sum.inl (fun _=>rf) n x).symm
   refine ⟨?_,?_,?_⟩
   ·rw [hpow 3,he 3,ht.1]
   ·rw [H8 _ hn];intro hh;exact ht.2.1 (Sum.inl.inj hh)
   ·rw [H8 _ hn,hpow 2,he 2]
    exact ht.2.2
  | inr x =>
   have bT:x∉D'.A4 :=by intro hx;apply hn;exact LG _ (Lm.mpr ⟨x,hx,rf⟩)
   have ht:=D'.triangular x bC bT
   have he (n:ℕ):(f^n) (Sum.inr x)=Sum.inr ((D'.A3^n) x):=(Dp D'.A3 f Sum.inr (fun _=>rf) n x).symm
   refine ⟨?_,?_,?_⟩
   ·rw [hpow 3,he 3,ht.1]
   ·rw [H8 _ hn];intro hh;exact ht.2.1 (Sum.inr.inj hh)
   ·rw [H8 _ hn,hpow 2,he 2]
    exact ht.2.2
end A5.Ab
namespace A5.AA
open Equiv
open scoped Classical
lemma Hi:Iv AN :=by intro j;fin_cases j <;> simp [NX,MB,T3,PY,Os,QJ,Uq,V8,V9,Ur,Uo,Un]
lemma MU (j:Fi 6):AN j≠j :=by fin_cases j <;> norm_num [AN,Eu,Ew,Fx]
lemma PK:A8 AN=3:=by
 have h:=WN AN 2 (Yw AN Hi MU)
 have hh:(6:ℕ)=2*A8 AN :=by simpa only [Fy,A8,cr] using h
 omega
lemma QC:A8 (AN*AO)=3:=by
 have hi:Iv (AN*AO) :=by intro j;fin_cases j <;> simp [NX,MB,T3,PY,Os,QJ,Uq,V8,V9,Ur,Uo,Un,Eu]
 have hn:∀ j,(AN*AO) j≠j :=by intro j;fin_cases j <;> norm_num [AN,AO,Eu,Ew,Fx]
 have h:=WN (AN*AO) 2
  (Yw _ hi hn)
 have hh:(6:ℕ)=2*A8 (AN*AO) :=by simpa only [Fy,A8,cr] using h
 omega
lemma Rs (a b:Fi 6):A1 AN AO a b:=by
 let s:=A1 AN AO
 have hr (j:Fi 6):s j (AN j):=(show EP AN ≤ s from lu)
   (Perm.sameCycle_apply_right.mpr (Ee _ _))
 have hf (j:Fi 6):s j (AO j):=(show EP AO ≤ s from lg)
   (Perm.sameCycle_apply_right.mpr (Ee _ _))
 have VT:s 0 1:=by simpa only [NX] using hf 0
 have Xz:s 1 2:=by simpa only [MB] using hf 1
 have eV:s 0 3:=by simpa only [Uq] using hr 0
 have kf:s 3 4:=by simpa only [PY] using hf 3
 have mV:s 4 5:=by simpa only [Os] using hf 4
 have h0 (j:Fi 6):s 0 j:=by
  fin_cases j
  ·exact s.refl 0
  ·exact VT
  ·exact s.trans VT Xz
  ·exact eV
  ·exact s.trans eV kf
  ·exact s.trans (s.trans eV kf) mV
 exact s.trans (s.symm (h0 a)) (h0 b)
lemma Oj:Ae AN AO=1:=by
 apply Nat.card_eq_one_iff_exists.mpr
 refine ⟨Qo _ 0,?_⟩
 intro z;obtain ⟨j,rfl⟩:=Qm z;exact Qt (Rs j 0)
lemma UE:An AN AO :=by simp only [An,PK,SH,QC,Oj,Fy]
end A5.AA
namespace A5.Ab
open Equiv AA
open scoped Classical
variable {E V:Type} {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop}
def Kb (a b c:E) (j:Fi 6):E:=if j=0 then a else if j=1 then b else if j=2 then c else
 if j=3 then flip a else if j=4 then flip c else flip b
def Bn (EU:Iv flip) (PZ:∀ a b c,face a b c→ face b c a) (a b c:E) (hab:A6 a=A6 (flip b)) (VR:A6 b=A6 (flip c)) (Xy:A6 c=A6 (flip a)) (H9:face (flip a) (flip c) (flip b)):Ab flip A6 face [a,b,c] where
 Aq:=Fi 6
 reverse:=AN
 A3:=AO
 Aa:=Hi
 Ay:=MU
 label:=Kb (flip:=flip) a b c
 Au:=by
  intro j;fin_cases j <;> simp [NX,MB,T3,PY,Os,QJ,Uq,V8,V9,Ur,Uo,Un,Kb]
  all_goals exact (EU _).symm
 color_next :=by intro j;fin_cases j <;> simp [NX,MB,T3,PY,Os,QJ,Uq,V8,V9,Ur,Uo,Un,Eu,Kb,hab,VR,Xy]
 Bj:=UE
 A4:=[0,1,2]
 Ac:=by
  constructor
  ·decide
  ·intro j hj
   simp only [Lc,LI,oa] at hj
   rcases hj with rfl|rfl|rfl <;> simp [NX,MB,T3,PY,Os,QJ,Uq,V8,V9,Ur,Uo,Un,LQ,Ew]
 Am:=by simp [NX,MB,T3,PY,Os,QJ,Uq,V8,V9,Ur,Uo,Un,Kb]
 triangular:=by
  intro j _ hj
  fin_cases j
  ·simp at hj
  ·simp at hj
  ·simp at hj
  ·norm_num [po,Eu,Kb,AO,Ew,Fx]
   exact H9
  ·norm_num [po,Eu,Kb,AO,Ew,Fx]
   exact PZ _ _ _ H9
  ·norm_num [po,Eu,Kb,AO,Ew,Fx]
   exact PZ _ _ _ (PZ _ _ _ H9)
end A5.Ab
namespace A5.AA
open Equiv
open scoped Classical
variable {A:Type*} [Fn A]
omit [Fn A] in
lemma OR (f:Ei A):A8 f⁻¹=A8 f:=by
 apply c7
 exact Qc (eu A) (fun _ _=>Perm.sameCycle_inv)
omit [Fn A] in
lemma Jn (r f:Ei A):A1 r f⁻¹=A1 r f:=by
 have hf:EP f⁻¹=EP f:=Setoid.ext (fun _ _=>Perm.sameCycle_inv)
 simp only [A1,hf]
lemma An.inv_right {r f:Ei A} (hi:Iv r) (hp:An r f):An r f⁻¹:=by
 have hr:r⁻¹=r :=by apply inv_eq_of_mul_eq_one_left;exact Ex hi
 have hc:A8 (r*f⁻¹)=A8 (r*f):=by
  rw [JL]
  have he:f⁻¹*r=(r*f)⁻¹:=by rw [m5,hr]
  rw [he,OR]
 simpa only [An,OR,hc,Ae,Jn] using hp
omit [Fn A] in
lemma Tu (f:Ei A) (a:A):f (f⁻¹ a)=a:=f.apply_symm_apply a
omit [Fn A] in
lemma Jy (f:Ei A) {a:A} (h:(f^3) a=a):f⁻¹ a=(f^2) a∧(f⁻¹^2) a=f a∧(f⁻¹^3) a=a:=by
 have he:f⁻¹ a=(f^2) a :=by apply f.injective;rw [Tu];exact h.symm
 refine ⟨he,?_,?_⟩
 ·rw [pw,Eu,he]
  change f⁻¹ (f (f a))=f a;exact f.symm_apply_apply _
 ·rw [inv_pow]
  apply (f^3).injective;rw [Tu,h]
end A5.AA
namespace A5
open Equiv AA
open scoped Classical
variable {A:Type*}
lemma AI.reverse {f:Ei A} {l:Li A} (h:AI f l):AI f⁻¹ l.reverse:=by
 refine ⟨List.nodup_reverse.mpr h.1,?_⟩
 intro a ha
 have ha':=Lv.mp ha
 have hb:f⁻¹ a∈l :=by apply (h.mem_iff _).mp;simpa only [Tu] using ha'
 rw [List.formPerm_reverse];apply l.formPerm.injective;rw [←h.2 _ hb,Tu,Tu]
end A5
namespace A5.Ab
open Equiv AA
open scoped Classical
variable {E V:Type} {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop}
def mirror {w:Li E} (D:Ab flip A6 face w) (EU:Iv flip) (H9:∀ a b c,face a b c→ face (flip a) (flip c) (flip b)):Ab flip A6 face (w.reverse.map flip) where
 Aq:=D.Aq
 reverse:=D.reverse
 A3:=D.A3⁻¹
 Aa:=D.Aa
 Ay:=D.Ay
 label:=flip ∘ D.label
 Au:=by
  intro a
  simp only [cp,D.Au]
 color_next:=by
  intro a
  simp only [cp,Eu,D.Au]
  rw [EU]
  have h:=D.color_next (D.A3⁻¹ a)
  simpa only [Eu,Tu,D.Au] using h.symm
 Bj:=D.Bj.inv_right D.Aa
 A4:=D.A4.reverse
 Ac:=D.Ac.reverse
 Am:=by rw [←la,lv,D.Am]
 triangular:=by
  intro a ha hn
  have ha':∃ b∈D.A4,A1 D.reverse D.A3 a b:=by
   obtain ⟨b,hb,hab⟩:=ha
   refine ⟨b,Lv.mp hb,?_⟩
   rw [Jn] at hab
   exact hab
  have ht:=D.triangular a ha' (by simpa only [Lv] using hn)
  have he:=Jy D.A3 ht.1
  refine ⟨he.2.2,?_,?_⟩
  ·intro h
   apply ht.2.1
   have hh:=cn D.A3 h
   simpa only [Tu] using hh.symm
  ·simp only [cp,he.1,he.2.1]
   exact H9 _ _ _ ht.2.2
end A5.Ab
namespace A5
open Equiv AA
open scoped Classical
variable {E V:Type} {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop}
def B7 (flip:E→ E) (A6:E→ V) (face:E→ E→ E→ Prop) (w:Li E):Prop:=No (Ab flip A6 face w)
namespace B7
lemma empty:B7 flip A6 face []:=⟨Ab.empty⟩
lemma E8 {u v:Li E} (h:B7 flip A6 face (u++v)):B7 flip A6 face (v++u):=by
 obtain ⟨D⟩:=h
 have h':No (Ab flip A6 face ((u++v).rotate u.length)):=⟨D.rotate u.length⟩
 simpa only [B7,Lq] using h'
lemma mirror {w:Li E} (h:B7 flip A6 face w) (hi:Iv flip) (hf:∀ a b c,face a b c→ face (flip a) (flip c) (flip b)):B7 flip A6 face (w.reverse.map flip) :=by obtain ⟨D⟩:=h;exact ⟨D.mirror hi hf⟩
lemma TT (hi:Iv flip) (hn:∀ e,A6 e≠A6 (flip e)) {e:E} {w:Li E} (h:B7 flip A6 face (e::flip e::w)):B7 flip A6 face w:=by
 obtain ⟨D⟩:=h;obtain ⟨b,bs,hb,he,iM⟩:=List.map_eq_cons_iff.mp D.Am;obtain ⟨a,l,ha,eQ,hl⟩:=List.map_eq_cons_iff.mp iM
 have hbound:D.A4=b::a::l:=by rw [hb,ha]
 have hab:D.label a=flip (D.label b):=by rw [he,eQ]
 have hf:=D.fold hi hn hbound hab
 rwa [hl] at hf
lemma erase (hi:Iv flip) (hn:∀ e,A6 e≠A6 (flip e)) (u v:Li E) (e:E) (h:B7 flip A6 face (u++e::flip e::v)):B7 flip A6 face (u++v):=by
 have h':B7 flip A6 face (e::flip e::(v++u)):=h.E8
 exact (h'.TT hi hn).E8
lemma app {u v:Li E} (hu:B7 flip A6 face u) (hv:B7 flip A6 face v) (gm:∀ e es f fs,u=e::es→ v=f::fs→ A6 (flip e)=A6 (flip f)):B7 flip A6 face (u++v):=by
 cases u with
 | nil=>exact hv
 | cons e es =>
  cases v with
  | nil=>simpa only [ln] using hu
  | cons f fs =>
   obtain ⟨D⟩:=hu;obtain ⟨D'⟩:=hv;obtain ⟨a,l,ha,ew,_⟩:=List.map_eq_cons_iff.mp D.Am;obtain ⟨b,l',hb,ev,_⟩:=List.map_eq_cons_iff.mp D'.Am;apply D.wedge D' ha hb;rw [ew,ev];exact gm e es f fs rf rf
lemma backtrack (hi:Iv flip) (e:E):B7 flip A6 face [e,flip e]:=⟨Ab.backtrack hi e⟩
lemma iU (hi:Iv flip) {w:Li E} (h:B7 flip A6 face w) (e:E) (hc:∀ a l,w=a::l→ A6 (flip a)=A6 e):B7 flip A6 face (e::w++[flip e]):=by
 have hb:B7 flip A6 face [flip e,e]:=by
  have h':=backtrack (A6:=A6) (face:=face) hi (flip e)
  rwa [hi e] at h'
 have hh:B7 flip A6 face ([flip e,e]++w):=hb.app h (by
  intro a l b m ha hm
  have eQ:a=flip e:=(List.cons.inj ha).1.symm
  rw [eQ,hi]
  exact (hc b m hm).symm)
 exact E8 (u:=[flip e]) (v:=e::w) hh
end B7
end A5
end OAI
end
section
namespace OAI
namespace A5
open scoped Classical
variable {E V:Type} {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop}
inductive AQ (flip:E→ E) (A6:E→ V):V→ V→ Li E→ Prop
 | nil (v:V):AQ flip A6 v v []
 | cons (e:E) {v:V} {w:Li E}:AQ flip A6 (A6 e) v w →
  AQ flip A6 (A6 (flip e)) v (e::w)
def AP (flip:E→ E) (w:Li E):Li E:=w.reverse.map flip
lemma V7:AP flip []=[]:=rf
lemma VV (e:E) (w:Li E):AP flip (e::w)=AP flip w ++ [flip e] :=by simp [AP]
lemma HB (w z:Li E):AP flip (w++z)=AP flip z ++ AP flip w :=by simp [AP]
lemma H1 (hi:Iv flip) (w:Li E):AP flip (AP flip w)=w :=by simp only [AP,lv,List.reverse_reverse,la];rw [show flip ∘ flip=id from funext hi];exact List.map_id w
namespace AQ
variable {a b c:V} {u v:Li E}
lemma source {e:E} {w:Li E} (h:AQ flip A6 a b (e::w)):A6 (flip e)=a:=by cases h;rfl
lemma append (h:AQ flip A6 a b u) (h':AQ flip A6 b c v):AQ flip A6 a c (u++v):=by
 induction h with
 | nil=>exact h'
 | cons e _ ih=>exact .cons e (ih h')
lemma singleton (e:E):AQ flip A6 (A6 (flip e)) (A6 e) [e]:=.cons e (.nil _)
lemma reverse (hi:Iv flip) (h:AQ flip A6 a b u):AQ flip A6 b a (AP flip u):=by
 induction h with
 | nil=>exact .nil _
 | cons e _ ih =>
  rw [VV];apply ih.append
  have hh:=singleton (A6:=A6) (flip:=flip) (flip e)
  rwa [hi] at hh
end AQ
namespace B7
variable (hi:Iv flip)
variable (hn:∀ e,A6 e≠A6 (flip e))
include hi hn in
lemma M6 (u v p:Li E) (h:B7 flip A6 face (u ++ AP flip p ++ p ++ v)):B7 flip A6 face (u++v):=by
 induction p generalizing u with
 | nil=>simpa only [V7,ln,List.nil_append] using h
 | cons e p ih =>
  simp only [VV,Ld,LJ] at h
  have h':B7 flip A6 face
    ((u++AP flip p) ++ flip e :: flip (flip e) :: (p++v)):=by
   rw [hi e];simpa only [Ld,List.cons_append] using h
  exact ih u (by simpa only [Ld] using (h'.erase hi hn (u++AP flip p) (p++v) (flip e)))
include hi in
lemma Wd {a b:V} {p w:Li E} (hp:AQ flip A6 a b p) (hw:AQ flip A6 b b w) (h:B7 flip A6 face w):B7 flip A6 face (p++w++AP flip p):=by
 induction hp with
 | nil=>simpa only [V7,List.nil_append,ln] using h
 | @cons e b p hp ih =>
  have KS:AQ flip A6 (A6 e) (A6 e)
    (p++w++AP flip p):=(hp.append hw).append (hp.reverse hi)
  have hh:=(ih hw).iU hi e (fun x xs hx=>by
   rw [hx] at KS
   exact KS.source)
  simpa only [VV,List.cons_append,Ld] using hh
include hi in
lemma Xh {a b:V} {p:Li E} (hp:AQ flip A6 a b p):B7 flip A6 face (p++AP flip p) :=by simpa only [ln] using (Wd hi hp (.nil b) (empty (flip:=flip) (A6:=A6) (face:=face)))
end B7
def AT (flip:E→ E) (A6:E→ V) (face:E→ E→ E→ Prop) (p q:Li E):Prop:=B7 flip A6 face (p++AP flip q)
namespace AT
variable (hi:Iv flip)
variable (hn:∀ e,A6 e≠A6 (flip e))
variable (hf:∀ a b c,face a b c→ face (flip a) (flip c) (flip b))
variable {a b c d:V} {p q r u v:Li E}
include hi in
lemma refl (hp:AQ flip A6 a b p):AT flip A6 face p p:=B7.Xh hi hp
include hi hf in
lemma symm (h:AT flip A6 face p q):AT flip A6 face q p:=by
 have hm:=B7.mirror h hi hf
 change B7 flip A6 face (AP flip (p++AP flip q)) at hm;simpa only [AT,HB,H1 hi] using hm
include hi hn in
lemma trans (hp:AQ flip A6 a b p) (hq:AQ flip A6 a b q) (hr:AQ flip A6 a b r) (h:AT flip A6 face p q) (h':AT flip A6 face q r):AT flip A6 face p r:=by
 have KS:=hp.append (hq.reverse hi)
 have hloop':=hq.append (hr.reverse hi)
 have hh:=B7.app h h' (by
  intro e es f fs he hf;rw [he] at KS;rw [hf] at hloop'
  exact KS.source.trans hloop'.source.symm)
 apply B7.M6 hi hn p (AP flip r) q;simpa only [Ld] using hh
include hi in
lemma whiskerLeft (hu:AQ flip A6 c a u) (hp:AQ flip A6 a b p) (hq:AQ flip A6 a b q) (h:AT flip A6 face p q):AT flip A6 face (u++p) (u++q):=by
 have hh:=B7.Wd hi hu (hp.append (hq.reverse hi)) h
 simpa only [AT,HB,Ld] using hh
include hi in
lemma whiskerRight (hp:AQ flip A6 a b p) (hq:AQ flip A6 a b q) (hv:AQ flip A6 b c v) (h:AT flip A6 face p q):AT flip A6 face (p++v) (q++v):=by
 have h':AT flip A6 face (AP flip q) (AP flip p):=by
  simpa only [AT,H1 hi] using
   (B7.E8 (u:=p) (v:=AP flip q) h)
 have hh:=whiskerLeft hi (hv.reverse hi) (hq.reverse hi) (hp.reverse hi) h'
 have hh':=B7.E8 hh
 simpa only [AT,HB,H1 hi,Ld] using hh'
end AT
end A5
namespace A5.Al
open CategoryTheory
variable {I B:Type} {r:ℕ} (d:Al I B r)
abbrev AL:=d.Edge × Bo
def AJ:d.AL→ d.AL:=fun ⟨e,s⟩=>(e,!s)
lemma NY (e:d.AL):d.AJ (d.AJ e)=e:=by
 rcases e with ⟨e,s⟩
 cases s <;> rfl
def AH:d.AL→ d.Bc
 | (.inl _,true)=>.w
 | (.inl _,false)=>.v
 | (.inr (.inl _),true)=>.v
 | (.inr (.inl _),false)=>.o
 | (.inr (.inr _),true)=>.w
 | (.inr (.inr _),false)=>.o
lemma PU (e:d.AL):d.AH e≠d.AH (d.AJ e):=by
 rcases e with ⟨e,s⟩
 rcases e with x|l|rr <;> cases s <;> simp [AH,AJ]
def U4 {a c:d.Bc}:d.Arrow a c→ d.Edge
 | .x e=>.inl e
 | .l e=>.inr (.inl e)
 | .rr e=>.inr (.inr e)
def B9 {a c:Qi d.Bc} (f:a ⟶ c):d.AL :=
 match f with
 | .inl e=>(d.U4 e,true)
 | .inr e=>(d.U4 e,false)
lemma DR {a c:Qi d.Bc} (f:a ⟶ c):d.B9 (Qs f)=d.AJ (d.B9 f):=by
 change d.Arrow a c ⊕ d.Arrow c a at f
 cases f <;> rfl
lemma Jk {a c:Qi d.Bc} (f:a ⟶ c):d.AH (d.B9 f)=c:=by
 change d.Arrow a c ⊕ d.Arrow c a at f
 rcases f with f|f
 ·change d.Arrow a c at f
  cases f <;> rfl
 ·change d.Arrow c a at f
  cases f <;> rfl
lemma P3 {a c:Qi d.Bc} (f:a ⟶ c):d.AH (d.AJ (d.B9 f))=a :=by rw [← d.DR];exact d.Jk _
def BC {a:Qi d.Bc} :
  ∀ {c:Qi d.Bc},
   @Qv (Qi d.Bc) (Qy d.Bc) a c→ Li d.AL
 | _,.nil=>[]
 | _,.cons p f=>BC p ++ [d.B9 f]
lemma SS (a:d.D8):d.BC (𝟙 a)=[]:=rf
lemma GF {a b c:d.D8} (p:a ⟶ b) (q:b ⟶ c):d.BC (p ≫ q)=d.BC p ++ d.BC q:=by
 change @Qv (Qi d.Bc) (Qy d.Bc) b c at q
 induction q with
 | nil =>
  change d.BC p=d.BC p ++ [];exact (ln _).symm
 | cons q f ih =>
  change d.BC (p ≫ q) ++ [d.B9 f]=d.BC p ++ (d.BC q ++ [d.B9 f]);rw [ih,Ld]
lemma R8 {a b c:Qi d.Bc} (p:Qv a b) (q:Qv b c):d.BC (p.comp q)=d.BC p ++ d.BC q:=by
 induction q with
 | nil=>exact (ln _).symm
 | cons q f ih =>
  change d.BC (p.comp q) ++ [d.B9 f]=d.BC p ++ (d.BC q ++ [d.B9 f]);rw [ih,Ld]
lemma U6 {a c:Qi d.Bc} (f:a ⟶ c):d.BC f.toPath=[d.B9 f]:=rf
lemma Mz {a c:Qi d.Bc} (p:Qv a c):AQ d.AJ d.AH a c (d.BC p):=by
 change @Qv (Qi d.Bc) (Qy d.Bc) a c at p
 induction p with
 | nil=>exact .nil _
 | cons p f ih =>
  apply ih.append
  have hs:=d.P3 f
  have ht:=d.Jk f
  have hh:=AQ.singleton (flip:=d.AJ) (A6:=d.AH) (d.B9 f)
  simpa only [hs,ht] using hh
def Da (b:B) (i:(d.BN b).labels) (u v:Fi r):d.AL:=(.inr (.inl ⟨b,u,((d.BN b).BA i).1+(v.val:ZM (d.BN b).s)⟩),true)
def BH (i:I) (u v:Fi r):d.AL:=(.inl (i,u,v),true)
def CE (b:B) (i:(d.BN b).labels) (u v:Fi r):d.AL:=(.inr (.inr ⟨b,v,((d.BN b).BA i).2+(u.val:ZM (d.BN b).t)⟩),true)
inductive Ao:d.AL→ d.AL→ d.AL→ Prop
 | pos₀ (b:B) (i:(d.BN b).labels) (u v:Fi r) :
  Ao (d.Da b i u v) (d.BH i u v) (d.AJ (d.CE b i u v))
 | pos₁ (b:B) (i:(d.BN b).labels) (u v:Fi r) :
  Ao (d.BH i u v) (d.AJ (d.CE b i u v)) (d.Da b i u v)
 | pos₂ (b:B) (i:(d.BN b).labels) (u v:Fi r) :
  Ao (d.AJ (d.CE b i u v)) (d.Da b i u v) (d.BH i u v)
 | neg₀ (b:B) (i:(d.BN b).labels) (u v:Fi r) :
  Ao (d.AJ (d.Da b i u v)) (d.CE b i u v) (d.AJ (d.BH i u v))
 | neg₁ (b:B) (i:(d.BN b).labels) (u v:Fi r) :
  Ao (d.CE b i u v) (d.AJ (d.BH i u v)) (d.AJ (d.Da b i u v))
 | neg₂ (b:B) (i:(d.BN b).labels) (u v:Fi r) :
  Ao (d.AJ (d.BH i u v)) (d.AJ (d.Da b i u v)) (d.CE b i u v)
lemma Ao.rotate {a b c:d.AL} (h:d.Ao a b c):d.Ao b c a:=by
 cases h with
 | pos₀ b i u v=>exact .pos₁ b i u v
 | pos₁ b i u v=>exact .pos₂ b i u v
 | pos₂ b i u v=>exact .pos₀ b i u v
 | neg₀ b i u v=>exact .neg₁ b i u v
 | neg₁ b i u v=>exact .neg₂ b i u v
 | neg₂ b i u v=>exact .neg₀ b i u v
lemma Ao.mirror {a b c:d.AL} (h:d.Ao a b c):d.Ao (d.AJ a) (d.AJ c) (d.AJ b):=by
 cases h with
 | pos₀ b i u v=>simpa only [NY] using Ao.neg₀ (d:=d) b i u v
 | pos₁ b i u v=>simpa only [NY] using Ao.neg₂ (d:=d) b i u v
 | pos₂ b i u v=>simpa only [NY] using Ao.neg₁ (d:=d) b i u v
 | neg₀ b i u v=>simpa only [NY] using Ao.pos₀ (d:=d) b i u v
 | neg₁ b i u v=>simpa only [NY] using Ao.pos₂ (d:=d) b i u v
 | neg₂ b i u v=>simpa only [NY] using Ao.pos₁ (d:=d) b i u v
lemma U7 {a c:d.D8} {p q:a ⟶ c} (h:d.Dt p q):AT d.AJ d.AH d.Ao (d.BC p) (d.BC q):=by
 cases h with
 | backtrack h =>
  cases h with
  | step a c f =>
   change B7 d.AJ d.AH d.Ao
    (AP d.AJ [d.B9 f,d.B9 (Qs f)])
   rw [d.DR];simp only [VV,V7,List.nil_append,NY,LJ];exact ⟨Ab.backtrack (d.NY) (d.B9 f)⟩
 | Bn b i u v =>
  change No (Ab d.AJ d.AH d.Ao [d.Da b i u v,d.BH i u v,d.AJ (d.CE b i u v)])
  exact ⟨Ab.Bn d.NY (fun _ _ _=>Ao.rotate d)
   _ _ _ rf rf rf (by simpa only [NY] using Ao.neg₀ (d:=d) b i u v)⟩
lemma Pv {a c:d.D8} {p q:a ⟶ c} (h:d.Ej p q):AT d.AJ d.AH d.Ao (d.BC p) (d.BC q):=by
 induction h with
 | rel p q h =>
  cases h with
  | intro a c u p q v h =>
   rw [d.GF,d.GF,d.GF,d.GF];exact AT.whiskerLeft d.NY (d.Mz u)
    ((d.Mz p).append (d.Mz v))
    ((d.Mz q).append (d.Mz v))
    (AT.whiskerRight d.NY (d.Mz p) (d.Mz q) (d.Mz v) (d.U7 h))
 | refl p=>exact AT.refl d.NY (d.Mz p)
 | symm p q _ ih =>
  exact AT.symm d.NY
   (fun _ _ _=>Ao.mirror d) ih
 | trans p q s _ _ ih ih' =>
  exact AT.trans d.NY d.PU
   (d.Mz p) (d.Mz q) (d.Mz s) ih ih'
lemma ND {a:d.D8} {p:a ⟶ a} (h:d.Ej p (𝟙 a)):B7 d.AJ d.AH d.Ao (d.BC p):=by
 simpa only [AT,SS,V7,ln] using
  d.Pv h
lemma JA (i:I) (u u' v v':Fi r) (h:d.x i u v*(d.x i u' v)⁻¹*d.x i u' v'*(d.x i u v')⁻¹=1):B7 d.AJ d.AH d.Ao [d.BH i u v,d.AJ (d.BH i u' v),d.BH i u' v',d.AJ (d.BH i u v')] :=by exact d.ND (d.H7 i u u' v v' h)
end A5.Al
namespace A5.Al
variable {I B:Type} {r:ℕ} (d:Al I B r)
def Je:d.Bc ≃ Fi 3 where
 toFun | .o=>0 | .v=>1 | .w=>2
 invFun j:=if j=0 then .o else if j=1 then .v else .w
 left_inv a:=by cases a <;> rfl
 right_inv j:=by fin_cases j <;> rfl
lemma Ao.RH {a b c:d.AL} (h:d.Ao a b c):d.AH a≠d.AH b∧d.AH b≠d.AH c∧d.AH c≠d.AH a :=by cases h <;> simp [Da,BH,CE,AJ,AH]
lemma Ao.typed {a b c:d.AL} (h:d.Ao a b c):d.AH (d.AJ b)=d.AH a∧d.AH (d.AJ c)=d.AH b∧d.AH (d.AJ a)=d.AH c :=by cases h <;> simp [Da,BH,CE,AJ,AH]
lemma Ao.Xe {a b c a' b' c':d.AL} (h:d.Ao a b c) (h':d.Ao a' b' c') (ha:a=a') (hb:b=b'):c=c':=by
 cases h <;> cases h' <;> simp only [Da,BH,CE,AJ,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,Bool.not_true,and_true,false_and] at ha hb ⊢
 all_goals
  first
  | have iO:=cn Sigma.fst ha;cases iO
  | have iO:=cn Sigma.fst hb;cases iO
 all_goals simp only [Sigma.mk.inj_iff,heq_eq_eq,Prod.mk.injEq,Subtype.val_inj,tu] at ha hb ⊢
 case pos₀.pos₀ b i u v u' v' i' =>
  rcases hb with ⟨rfl,rfl,rfl⟩
  simp
 case pos₁.pos₁ b i u v u' v' i' =>
  rcases ha with ⟨rfl,rfl,rfl⟩
  simp
 case pos₂.pos₂ b i u v u' v' i' =>
  rcases ha with ⟨rfl,hβ⟩
  rcases hb with ⟨rfl,hα⟩
  have hi:=(d.BN b).BA.injective
   (Prod.ext (ai hα) (ai hβ))
  subst i';exact ⟨rf,rf,rf⟩
 case neg₀.neg₀ b i u v u' v' i' =>
  rcases ha with ⟨rfl,hα⟩
  rcases hb with ⟨rfl,hβ⟩
  have hi:=(d.BN b).BA.injective
   (Prod.ext (ai hα) (ai hβ))
  subst i';exact ⟨rf,rf,rf⟩
 case neg₁.neg₁ b i u v u' v' i' =>
  rcases hb with ⟨rfl,rfl,rfl⟩
  simp
 case neg₂.neg₂ b i u v u' v' i' =>
  rcases ha with ⟨rfl,rfl,rfl⟩
  simp
lemma Ao.Ow {a b c c':d.AL} (h:d.Ao a b c) (h':d.Ao a b c'):c=c' :=
 Ao.Xe d h h' rf rf
end A5.Al
end OAI
end
section
namespace OAI
namespace A5.Ab
open Equiv AA
open scoped Classical
variable {E V:Type} {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop}
def BY {w:Li E} (D:Ab flip A6 face w):ℕ :=
 (ui.filter D.DX).card
structure CY {w:Li E} (D:Ab flip A6 face w) where
 CG:Fi 6 ↪ D.Aq
 CR:∀ j,D.A3 (CG j)=CG (AO j)
 CJ:D.reverse (CG 0)=CG 3
 JS:∀ j,CG j∉D.A4
 Vk:D.DX (CG 0)
 JQ:A6 (D.label (CG 1))≠A6 (D.label (CG 0))
 JP:A6 (D.label (CG 2))≠A6 (D.label (CG 1))
 J2:D.label (CG 5)=flip (D.label (CG 1))
 Hq:D.label (CG 4)=flip (D.label (CG 2))
lemma CY.cancel {w:Li E} {D:Ab flip A6 face w} (P:D.CY):∃ D':Ab flip A6 face w,D'.BY < D.BY:=by
 let e:=P.CG
 have co:A6 (D.label (e 1))=A6 (D.label (e 4)):=by
  have h:=D.color_next (P.CG 1)
  simp only [Eu,P.CR,MB,D.Au] at h;exact h.symm.trans (cn A6 P.Hq.symm)
 obtain ⟨r',hi',hn',hp',hc',he',heq,hm⟩:=OM D.reverse D.A3 D.Aa D.Ay
   (A6 ∘ D.label) D.color_next e P.CR P.CJ
   P.JQ P.JP co D.Bj
 have hl₁:∀ z,D.label (BX D.reverse (e 1) (e 5) z)=flip (D.label z):=Dh D.reverse D.label flip D.Au
   ((D.Au (e 1)).trans P.J2.symm)
 have hl':∀ z,D.label (r' z)=flip (D.label z) :=by rw [heq];exact Dh _ D.label flip hl₁ ((hl₁ (e 2)).trans P.Hq.symm)
 let D':Ab flip A6 face w:={
  Aq:=D.Aq
  reverse:=r'
  A3:=D.A3
  Aa:=hi'
  Ay:=hn'
  label:=D.label
  Au:=hl'
  color_next:=hc'
  Bj:=hp'
  A4:=D.A4
  Ac:=D.Ac
  Am:=D.Am
  triangular:=by
   intro z hz hn;obtain ⟨b,hb,Uj⟩:=hz
   exact D.triangular z ⟨b,hb,hm Uj⟩ hn }
 refine ⟨D',?_⟩
 have hle:∀ z,D'.DX z→ D.DX z :=by rintro z ⟨b,hb,Uj⟩;exact ⟨b,hb,hm Uj⟩
 have hnot:¬ D'.DX (e 0):=by
  rintro ⟨b,hb,lK⟩
  have Ek:b∈ra e:=(DC r' D.A3 (fun z=>z∈ra e) (Hs r' AN e he') (Hs D.A3 AO e P.CR) lK).mp ⟨0,rf⟩
  obtain ⟨j,rfl⟩:=Ek;exact P.JS j hb
 apply Finset.card_lt_card;apply Finset.ssubset_iff_subset_ne.mpr;constructor
 ·intro z hz
  simp only [mm,me,tu] at hz ⊢;exact hle z hz
 ·intro he
  have Ek:e 0∈ui.filter D.DX :=by simp only [mm,me,tu];exact P.Vk
  rw [← he] at Ek;exact hnot (mm.mp Ek).2
lemma NT {w:Li E} (h:B7 flip A6 face w):∃ D:Ab flip A6 face w,IE D.CY:=by
 have hex:∃ n:ℕ,∃ D:Ab flip A6 face w,D.BY=n :=by obtain ⟨D⟩:=h;exact ⟨D.BY,D,rf⟩
 obtain ⟨D,hD⟩:=f1 hex
 refine ⟨D,⟨fun P=>?_⟩⟩
 obtain ⟨D',kq⟩:=P.cancel
 have YC:=f0 hex (show ∃ A:Ab flip A6 face w,A.BY=D'.BY from ⟨D',rf⟩)
 omega
end A5.Ab
namespace A5.AA
open Equiv
open scoped Classical
variable {A:Type*} [Fn A]
def KV (f:Ei A) (a:A) (hp:(f^3) a=a) (hn:f a≠a):Fi 3 ↪ A where
 toFun i:=(f^i.val) a
 inj':=by
  intro i j h
  apply Fe
  have hm:mi (f:A→ A) a=3 :=
   (XV f a).symm.trans (GH f a hp hn)
  exact ij (f:=(f:A→ A))
   (x:=a) (by rw [hm];exact i.isLt) (by rw [hm];exact j.isLt) h
def FZ (f:Ei A) (a b:A) (ix:(f^3) a=a) (Oq:f a≠a) (iw:(f^3) b=b) (UI:f b≠b) (hab:¬ f.SameCycle a b):Fi 6 ↪ A :=
  let ca:=KV f a ix Oq
  let cb:=KV f b iw UI
  let e:Fi 3 ⊕ Fi 3 ↪ A:={
   toFun:=Sum.elim ca cb
   inj':=by
    intro i j h
    cases i with
    | inl i=>cases j with
     | inl j=>exact cn Sum.inl (ca.injective h)
     | inr j =>
      change ca i=cb j at h
      have hh:f.SameCycle a b:=by
       have hi:f.SameCycle a (ca i):=(Ee f a).pow_right
       have hj:f.SameCycle b (cb j):=(Ee f b).pow_right
       exact hi.trans (by rw [h];exact hj.symm)
      exact (hab hh).elim
    | inr i=>cases j with
     | inl j =>
      change cb i=ca j at h
      have hh:f.SameCycle b a:=by
       have hi:f.SameCycle b (cb i):=(Ee f b).pow_right
       have hj:f.SameCycle a (ca j):=(Ee f a).pow_right
       exact hi.trans (by rw [h];exact hj.symm)
      exact (hab hh.symm).elim
     | inr j=>exact cn Sum.inr (cb.injective h) }
  finSumFinEquiv.symm.toEmbedding.trans e
 lemma FN (f:Ei A) (a b:A)
   (ix:(f^3) a=a) (Oq:f a≠a) (iw:(f^3) b=b) (UI:f b≠b)
   (hab:¬ f.SameCycle a b) :
   let e:=FZ f a b ix Oq iw UI hab
   e 0=a∧e 1=f a∧e 2=(f^2) a ∧
   e 3=b∧e 4=f b∧e 5=(f^2) b:=by
  exact ⟨rf,rf,rf,rf,rf,rf⟩
end A5.AA
namespace A5.Ab
open Equiv AA
open scoped Classical
variable {E V:Type} {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop}
variable {w:Li E} (D:Ab flip A6 face w)
lemma G2 (a:D.Aq) (ha:D.DX a) (Oq:a∉D.A4) (hf:∀ a b c,face a b c→ A6 a≠A6 b∧A6 b≠A6 c∧A6 c≠A6 a):¬ D.A3.SameCycle a (D.reverse a):=by
 obtain ⟨hp,hn,H9⟩:=D.triangular a ha Oq;obtain ⟨VT,Xz,iS⟩:=hf _ _ _ H9;intro h
 have hm:D.reverse a∈DK D.A3 a:=(Dw _ _ _).mpr h
 rw [EO D.A3 a (by omega:0<3) hp] at hm
 obtain ⟨i,_,hi⟩:=mg.mp hm;fin_cases i
 ·exact D.Ay a hi.symm
 ·have h:=D.color_next ((D.A3^2) a)
  have h3:D.A3 ((D.A3^2) a)=a:=by simpa only [po,Eu] using hp
  simp only [Eu,h3,← hi] at h;exact Xz h
 ·have h:=D.color_next (D.A3 a)
  have hr:D.reverse ((D.A3^2) a)=a:=by rw [hi,D.Aa]
  change A6 (D.label (D.reverse ((D.A3^2) a)))=A6 (D.label (D.A3 a)) at h;rw [hr] at h;exact VT h
lemma EF (hf:∀ a b c,face a b c→ A6 a≠A6 b∧A6 b≠A6 c∧A6 c≠A6 a) (EU:∀ e,flip (flip e)=e) (Ng:∀ a b c,face a b c→ face (flip a) (flip c) (flip b)) (Nd:∀ a b c c',face a b c→ face a b c'→ c=c') (x:D.Aq) (hx:D.DX x) (cc:x∉D.A4) (UI:(D.reverse*D.A3) x∉D.A4) (Z2:D.label x=D.label ((D.reverse*D.A3) ((D.reverse*D.A3) x))):No D.CY:=by
 let a:=D.A3 x
 let b:=D.reverse a
 have ha:D.DX a:=(D.Jj x).mpr hx
 have Oq:a∉D.A4:=(D.Ac.not_mem_iff x).mpr cc
 have hb:D.DX b:=(D.Gl a).mpr ha
 obtain ⟨hp,DU,UK⟩:=D.triangular a ha Oq;obtain ⟨hp',hne',Xx⟩:=D.triangular b hb UI
 have ib:=(D.triangular x hx cc).1
 have bw:(D.A3^2) a=x :=by change (D.A3^2) (D.A3 x)=x;simpa only [ps,Eu] using ib
 have ad:D.label (D.A3 b)=flip (D.label ((D.A3^2) a)):=by
  have he:D.label x=flip (D.label (D.A3 b)):=Z2.trans (D.Au (D.A3 b))
  rw [bw,he,EU]
 have Yv:D.label ((D.A3^2) b)=flip (D.label (D.A3 a)) :=by apply Nd (D.label b) (D.label (D.A3 b)) _ _ Xx;rw [ad];change face (D.label (D.reverse a)) (flip (D.label ((D.A3^2) a))) (flip (D.label (D.A3 a)));rw [D.Au];exact Ng _ _ _ UK
 have hab:¬ D.A3.SameCycle a b:=D.G2 a ha Oq hf
 let e:=FZ D.A3 a b hp DU hp' hne' hab
 obtain ⟨em,ZY,ce,iK,iJ,iI⟩:=FN D.A3 a b hp DU hp' hne' hab
 have YT:∀ j,D.A3 (e j)=e (AO j):=by
  have h3:D.A3 ((D.A3^2) a)=a:=by simpa only [po,Eu] using hp
  have h3':D.A3 ((D.A3^2) b)=b:=by simpa only [po,Eu] using hp'
  intro j;fin_cases j <;> first | rfl | exact h3 | exact h3'
 have hnb':b∉D.A4:=UI
 have n4:(D.A3^2) a∉D.A4 :=by rw [bw];exact cc
 have n5:D.A3 a∉D.A4:=(D.Ac.not_mem_iff a).mpr Oq
 have jc:D.A3 b∉D.A4:=(D.Ac.not_mem_iff b).mpr hnb'
 have n3:(D.A3^2) b∉D.A4:=(D.Ac.not_mem_iff (D.A3 b)).mpr jc
 obtain ⟨VT,Xz,_⟩:=hf _ _ _ UK
 refine ⟨{
  CG:=e
  CR:=YT
  CJ:=by rw [em,iK]
  JS :=by intro j;fin_cases j <;> assumption
  Vk:=by rw [em];exact ha
  JQ:=by rw [ZY,em];exact VT.symm
  JP:=by rw [ce,ZY];exact Xz.symm
  J2:=by rw [iI,ZY];exact Yv
  Hq:=by rw [iJ,ce];exact ad }⟩
lemma G3 (hf:∀ a b c,face a b c→ A6 a≠A6 b∧A6 b≠A6 c∧A6 c≠A6 a) (EU:∀ e,flip (flip e)=e) (Ng:∀ a b c,face a b c→ face (flip a) (flip c) (flip b)) (Nd:∀ a b c c',face a b c→ face a b c'→ c=c') (hD:IE D.CY) (x:D.Aq) (hx:D.DX x) (cc:x∉D.A4) (UI:(D.reverse*D.A3) x∉D.A4):D.label x≠D.label ((D.reverse*D.A3) ((D.reverse*D.A3) x)):=by
 intro h;obtain ⟨P⟩:=D.EF hf EU Ng Nd x hx cc UI h;exact hD.false P
end A5.Ab
namespace A5
namespace Xu
variable {A V:Type*} {G:Sm V}
def walk (f:A→ A) (label:A→ V) (adj:∀ a,G.Adj (label a) (label (f a))) (n:ℕ) (a:A):G.Walk (label a) (label (f^[n] a)):=match n with
 | 0=>.nil
 | n+1=>(walk f label adj n (f a)).cons (adj a)
lemma HH (f:A→ A) (label:A→ V) (adj:∀ a,G.Adj (label a) (label (f a))) (n:ℕ) (a:A):(walk f label adj n a).length=n:=by
 induction n generalizing a with
 | zero=>rfl
 | succ n ih=>simp [walk,ih]
lemma I4 (f:A→ A) (label:A→ V) (adj:∀ a,G.Adj (label a) (label (f a))) (n:ℕ) (a:A) (i:ℕ) (hi:i ≤ n):(walk f label adj n a).getVert i=label (f^[i] a):=by
 induction n generalizing a i with
 | zero =>
  have:i=0:=by omega
  subst i;rfl
 | succ n ih =>
  cases i with
  | zero=>rfl
  | succ i =>
   simpa only [walk,sV,Function.iterate_succ_apply]
    using ih (f a) i (by omega)
lemma JR (f:A→ A) (label:A→ V) (adj:∀ a,G.Adj (label a) (label (f a))) (reduced:∀ a,label a≠label (f (f a))) (n:ℕ) (a:A):B0 (walk f label adj n a):=by
 intro i hi he;simp only [HH] at hi
 rw [I4 _ _ _ _ _ _ (by omega),I4 _ _ _ _ _ _ hi] at he
 apply reduced (f^[i] a)
 simpa only [show i+2=(i+1)+1 by omega,iy] using he
end Xu
end A5
end OAI
end
section
namespace OAI
namespace A5
open scoped BigOperators
structure FK where
 Bc:Type
 [vertexFintype:Fn Bc]
 edges:ℕ
 EM:ℕ
 CX:Bc→ ℕ
 EW:Bc→ ℝ
 Hd:∀ v,0 ≤ EW v
 UN:Ft Bc+EM=edges+1
 TU:(∑ v,CX v)+3*EM=2*edges
 RT:(∑ v,EW v)=5*EM
instance (D:FK):Fn D.Bc:=D.vertexFintype
namespace FK
variable (D:FK)
def IM (v:D.Bc):ℝ:=10-5*(D.CX v)-D.EW v
lemma VN:∑ v,D.IM v=10:=by
 have he:(Ft D.Bc:ℝ)+D.EM=D.edges+1:=by exact_mod_cast D.UN
 have hb:(∑ v,(D.CX v:ℝ))+3*D.EM=2*D.edges:=by exact_mod_cast D.TU
 simp only [IM,sD,sn,cd,nm,← m1];linarith [D.RT]
lemma Js (RN:∀ v,D.CX v=0→ 10 ≤ D.EW v) (MK:∀ v,D.CX v=1→ 5 ≤ D.EW v):fl:=by
 have aU (v:D.Bc):D.IM v≤0:=by
  by_cases h0:D.CX v=0
  ·have h:=RN v h0
   simp only [IM,h0,Nat.cast_zero,mul_zero,s9];linarith
  by_cases h1:D.CX v=1
  ·have h:=MK v h1
   simp only [IM,h1,cy,mo];linarith
  ·have h2:(2:ℝ) ≤ D.CX v:=by exact_mod_cast (show 2 ≤ D.CX v by omega)
   have ha:=D.Hd v
   dsimp [IM];linarith
 have hs:(∑ v,D.IM v)≤0:=Finset.sum_nonpos (fun v _=>aU v)
 rw [D.VN] at hs;norm_num at hs
def interior:Fs D.Bc:=by
 classical
 exact ui.filter (fun v=>D.CX v=0)
def A4:Fs D.Bc:=by
 classical
 exact ui.filter (fun v=>D.CX v≠0)
def Dr:ℕ:=∑ v,D.CX v
lemma Q8:D.interior.card+D.A4.card=Ft D.Bc:=by
 classical
 simpa only [interior,A4,cd] using
  ch (s:=ui) (fun v=>D.CX v=0)
lemma N6:D.A4.card ≤ D.Dr:=by
 classical
 calc
  D.A4.card=∑ v∈D.A4,1:=by simp
  _≤∑ v∈D.A4,D.CX v:=by
   apply sm;intro v hv
   have h:D.CX v≠0:=(mm.mp hv).2
   omega
  _ ≤ D.Dr:=Finset.sum_le_sum_of_subset (sy _)
lemma PF:D.EM+D.Dr+2=2*D.interior.card+2*D.A4.card:=by
 have he:=D.UN
 have hb:=D.TU
 have hp:=D.Q8
 change D.Dr+3*D.EM=2*D.edges at hb;omega
lemma Rd (RN:∀ v,D.CX v=0→ 12 ≤ D.EW v):D.EM+12≤6*D.Dr:=by
 classical
 have ha:(12:ℝ)*D.interior.card≤5*D.EM:=by
  calc
   (12:ℝ)*D.interior.card=∑ _v∈D.interior,(12:ℝ):=by simp [mc]
   _≤∑ v∈D.interior,D.EW v :=by apply sm;intro v hv;exact RN v (mm.mp hv).2
   _≤∑ v,D.EW v:=sH
    (sy _) (fun v _ _=>D.Hd v)
   _=5*D.EM:=D.RT
 have ha':12*D.interior.card≤5*D.EM:=by exact_mod_cast ha
 have hp:=D.PF
 have hb:=D.N6
 omega
end FK
end A5
namespace A5
open scoped BigOperators
open Equiv AA
open scoped Classical
structure AX where
 Aq:Type
 [dartFintype:Fn Aq]
 reverse:Ei Aq
 face:Ei Aq
 Ks:Iv reverse
 Ay:∀ d,reverse d≠d
 Iz:B5 face
 A6:B5 (reverse*face)→ Fi 3
 OG:∀ c:B5 face,c≠Iz →
  Bi (fun d:{d:Aq // cl face d=c}=>A6 (cl (reverse*face) d))
 UN:Ft (B5 (reverse*face)) +
   Ft {c:B5 face // c≠Iz}=Ft (B5 reverse)+1
instance (D:AX):Fn D.Aq:=D.dartFintype
namespace AX
variable (R:AX)
abbrev Ar:=R.reverse*R.face
abbrev Bc:=B5 R.Ar
abbrev Edge:=B5 R.reverse
abbrev YH:={c:B5 R.face // c≠R.Iz}
def weight (c:Fi 3):ℝ:=if c=0 then 3 else 1
def CS (d:R.Aq):ℝ:=if cl R.face d=R.Iz then 0 else weight (R.A6 (cl R.Ar d))
def CX (v:R.Bc):ℕ:=∑ d:R.Aq,if cl R.Ar d=v∧cl R.face d=R.Iz then 1 else 0
def EW (v:R.Bc):ℝ:=∑ d:R.Aq,if cl R.Ar d=v then R.CS d else 0
lemma QD (d:R.Aq):0 ≤ R.CS d :=by dsimp [CS,weight];split_ifs <;> norm_num
lemma Hd (v:R.Bc):0 ≤ R.EW v:=by
 apply Finset.sum_nonneg;intro d _;split_ifs
 ·exact R.QD d
 ·rfl
lemma Tj (c:B5 R.face) (hc:c≠R.Iz):Ft {d:R.Aq // cl R.face d=c}=3:=by
 have h:=Fp (Eo _ (R.OG c hc))
 simpa only [Fy] using h
lemma Ua (c:B5 R.face) (hc:c≠R.Iz):(∑ d:{d:R.Aq // cl R.face d=c},R.CS d)=5:=by
 have hh:(∑ d:{d:R.Aq // cl R.face d=c},
   weight (R.A6 (cl R.Ar d)))=∑ i:Fi 3,weight i :=
  (Eo _ (R.OG c hc)).sum_comp weight
 have he (d:{d:R.Aq // cl R.face d=c}):R.CS d =
   weight (R.A6 (cl R.Ar d)):=by
  simp only [CS,d.property,ie hc]
 simp only [he];rw [hh];norm_num [Fc,weight]
lemma V2:Ft R.Aq=2*Ft R.Edge:=WN R.reverse 2 (Yw R.reverse R.Ks R.Ay)
lemma TW:(∑ v:R.Bc,R.CX v)=Ft {d:R.Aq // cl R.face d=R.Iz}:=by
 simp only [CX];rw [s3]
 have hs (d:R.Aq):(∑ v:R.Bc,if cl R.Ar d=v∧cl R.face d=R.Iz then 1 else 0)=if cl R.face d=R.Iz then 1 else 0 :=by by_cases h:cl R.face d=R.Iz <;> simp [h]
 simp only [hs];rw [← cj];exact (Fr _).symm
lemma OO:(∑ v:R.Bc,R.CX v)+3*Ft R.YH=2*Ft R.Edge:=by
 rw [R.TW,← R.V2,← E1 R.face,fb _ R.Iz];congr 1
 have h3 (c:R.YH):Ft {d:R.Aq // cl R.face d=c.val}=3 :=
  R.Tj c.val c.property
 simp only [h3,sn,cd,s4,mc]
lemma Ug:(∑ v:R.Bc,R.EW v)=5*Ft R.YH:=by
 simp only [EW];rw [s3];simp only [Finset.sum_ite_eq,me,iu]
 have hh:(∑ c:B5 R.face,∑ d:{d:R.Aq // cl R.face d=c},
   R.CS d)=∑ d:R.Aq,R.CS d:=by
  simpa only [Fg,EE] using
   (Eg (cl R.face)).sum_comp R.CS
 rw [← hh,fb _ R.Iz]
 have h0:(∑ d:{d:R.Aq // cl R.face d=R.Iz},R.CS d)=0 :=by apply s5;intro d _;simp [CS,d.property]
 rw [h0,ze]
 have h5 (c:R.YH):(∑ d:{d:R.Aq // cl R.face d=c.val},R.CS d)=5 :=
  R.Ua c.val c.property
 simp only [h5,sn,cd,nm,mc]
def RG:FK where
 Bc:=R.Bc
 edges:=Ft R.Edge
 EM:=Ft R.YH
 CX:=R.CX
 EW:=R.EW
 Hd:=R.Hd
 UN:=R.UN
 TU:=R.OO
 RT:=R.Ug
end AX
end A5
namespace A5.SumWalk
variable {U V:Type*} {G:Sm U} {H:Sm V}
def left {a b:U}:(G.sum H).Walk (.inl a) (.inl b)→ G.Walk a b
 | .nil=>.nil
 | .cons (v:=.inl _) h p=>(left p).cons (Sf.mp h)
 | .cons (v:=.inr _) h _=>by simp at h
lemma Jh {a b:U} (p:(G.sum H).Walk (.inl a) (.inl b)):(left p).length=p.length :=by fun_induction left p <;> simp_all only [Sh,SimpleGraph.Walk.length_nil]
lemma Zs {a b:U} (p:(G.sum H).Walk (.inl a) (.inl b)):(left p).map SE.toHom=p:=by
  fun_induction left p <;> simp_all only [SimpleGraph.Walk.map_cons,SimpleGraph.Walk.map_nil] <;> rfl
 lemma JT {a b:U} {p:(G.sum H).Walk (.inl a) (.inl b)}
   (hp:B0 p):B0 (left p):=by
  intro i hi heq
  apply hp i (by simpa only [Jh] using hi)
  have hh:=cn (fun x:U=>(Sum.inl x:U ⊕ V)) heq
  have hm (j:ℕ):Sum.inl ((left p).getVert j)=p.getVert j:=by
   have h:=Sw (SE (G:=G) (H:=H)).toHom (left p) j
   rw [Zs p] at h;exact h.symm
  simpa only [hm] using hh
def right {a b:V} (p:(G.sum H).Walk (.inr a) (.inr b)):H.Walk a b :=
 left (p.map Sm.Iso.sumComm.toHom)
lemma GD {a b:V} (p:(G.sum H).Walk (.inr a) (.inr b)):(right p).length=p.length :=
  (Jh _).trans (SG _ _)
 lemma FW {a b:V} {p:(G.sum H).Walk (.inr a) (.inr b)}
   (hp:B0 p):B0 (right p):=by
  apply JT
  exact hp.map _ (fun _ _ _ _ _ h=>Sm.Iso.sumComm.injective h)
end A5.SumWalk
namespace A5
open Equiv AA
open scoped Classical
variable {A:Type*} [Fn A]
lemma AI.sameCycle {f:Ei A} {l:Li A} (h:AI f l) {a b:A} (ha:a∈l) (hb:b∈l):f.SameCycle a b:=by
 by_cases hab:a=b
 ·subst b;exact .refl _ _
 have hlen:2 ≤ l.length:=by
  cases l with
  | nil=>simp at ha
  | cons x xs =>
   cases xs with
   | nil=>simp_all
   | cons y ys=>simp
 have gb:l.formPerm.SameCycle a b:=(List.isCycle_formPerm h.1 hlen).sameCycle
   ((aA l h.1 a ha).mpr hlen)
   ((aA l h.1 b hb).mpr hlen)
 apply XU l.formPerm (EP f) _ gb;intro x
 by_cases hx:x∈l
 ·rw [← h.2 x hx]
  exact (Ee f x).apply_right
 ·rw [lP hx]
lemma AI.Rb {f:Ei A} {l:Li A} (h:AI f l) {b:A} (hb:b∈l) (a:A):a∈l↔f.SameCycle a b:=by
 refine ⟨fun ha=>h.sameCycle ha hb,fun hh=>?_⟩
 exact (VW f (·∈l) h.mem_iff hh).mpr hb
end A5
namespace A5.AA
open Equiv
open scoped Classical
variable {A:Type*} [Fn A]
lemma ID (f:Ei A) (a:A) (q:A→ Fi 3) (hp:(f^3) a=a) (DU:f a≠a) (hab:q a≠q (f a)) (VR:q (f a)≠q ((f^2) a)) (Xy:q ((f^2) a)≠q a):Bi (fun x:{x:A // cl f x=cl f a}=>q x):=by
 apply (Fintype.bijective_iff_injective_and_card _).mpr;constructor
 ·intro x y NW
  have hx:x.val∈DK f a:=(Dw f a x).mpr ((CF f _ _).mp x.property).symm
  have hy:y.val∈DK f a:=(Dw f a y).mpr ((CF f _ _).mp y.property).symm
  rw [EO f a (by omega:0<3) hp] at hx hy
  obtain ⟨i,_,hi⟩:=mg.mp hx;obtain ⟨j,_,hj⟩:=mg.mp hy;apply Su;rw [← hi,← hj];change q x.val=q y.val at NW;rw [← hi,← hj] at NW;fin_cases i <;> fin_cases j <;> norm_num only [pz,pn,Er] at NW ⊢
  all_goals first | exact (hab NW).elim | exact (hab NW.symm).elim |
   exact (VR NW).elim | exact (VR NW.symm).elim |
   exact (Xy NW).elim | exact (Xy NW.symm).elim
 ·rw [Hz,GH f a hp DU,Fy]
end A5.AA
namespace A5.Ab
open Equiv AA
open scoped Classical
variable {E V:Type} {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop}
variable {w:Li E} (D:Ab flip A6 face w)
abbrev Ck:={a:D.Aq // D.DX a}
def C5:Ei D.Ck:=D.reverse.subtypePerm D.Gl
def C7:Ei D.Ck:=D.A3.subtypePerm D.Jj
 lemma EG:Iv D.C5 :=by intro a;apply Su;exact D.Aa a
 lemma IW (a:D.Ck):D.C5 a≠a :=by intro h;exact D.Ay a (cn Sb h)
 lemma PX:An D.C5 D.C7:=D.Bj.restrict D.DX D.Gl D.Jj
 lemma Ru (a b:D.Ck):A1 D.C5 D.C7 a b:=by
  rw [C5,C7,HD];obtain ⟨x,hx,bw⟩:=a.property;obtain ⟨y,hy,lV⟩:=b.property
  have NW:A1 D.reverse D.A3 x y:=(show EP D.A3 ≤ A1 D.reverse D.A3 from lg)
    (D.Ac.sameCycle hx hy)
  exact (A1 D.reverse D.A3).trans bw
   ((A1 D.reverse D.A3).trans NW ((A1 D.reverse D.A3).symm lV))
 lemma Oo {b:D.Aq} (hb:b∈D.A4) :
   Ae D.C5 D.C7=1:=by
  apply Nat.card_eq_one_iff_unique.mpr;constructor
  ·refine ⟨?_⟩
   intro x y
   induction x using Qd with | h x =>
    induction y using Qd with | h y =>
     exact Qt (D.Ru x y)
  ·exact ⟨Qo _ ⟨b,D.Um hb⟩⟩
 lemma Rv (q:V→ Fi 3) (a:D.Ck):q (A6 (D.label ((D.C5*D.C7) a)))=q (A6 (D.label a)):=cn q (D.color_next a)
def OH (q:V→ Fi 3):B5 (D.C5*D.C7)→ Fi 3:=Tt _ (fun a=>q (A6 (D.label a))) (D.Rv q)
 lemma JM {b:D.Aq} (hb:b∈D.A4) (a:D.Ck) :
   cl D.C7 a=cl D.C7 ⟨b,D.Um hb⟩↔a.val∈D.A4:=by
  rw [CF,C7,Eb];exact (D.Ac.Rb hb a.val).symm
def cZ (q:V ≃ Fi 3) (hf:∀ a b c,face a b c→ A6 a≠A6 b∧A6 b≠A6 c∧A6 c≠A6 a) (b:D.Aq) (hb:b∈D.A4):AX where
 Aq:=D.Ck
 reverse:=D.C5
 face:=D.C7
 Ks:=D.EG
 Ay:=D.IW
 Iz:=cl D.C7 ⟨b,D.Um hb⟩
 A6:=D.OH q
 OG:=by
  intro c hc
  obtain ⟨a,rfl⟩:=BL D.C7 c
  have ha:a.val∉D.A4:=fun h=>hc ((D.JM hb a).mpr h)
  obtain ⟨hp,hn,H9⟩:=D.triangular a a.property ha
  obtain ⟨VT,Xz,iS⟩:=hf _ _ _ H9
  have hp':(D.C7^3) a=a:=by
   apply Su
   exact hp
  have hn':D.C7 a≠a:=fun h=>hn (cn Sb h)
  exact ID D.C7 a (fun x=>q (A6 (D.label x))) hp' hn'
   (fun h=>VT (q.injective h)) (fun h=>Xz (q.injective h))
   (fun h=>iS (q.injective h))
 UN:=by
  have hp:=D.PX
  have hr:=WN D.C5 2
   (Yw D.C5 D.EG D.IW)
  have hc:=D.Oo hb
  have hf':=ET (cl D.C7 ⟨b,D.Um hb⟩)
  simp only [An,A8,cr] at hp hc hf'
  omega
end A5.Ab
namespace A5.SequenceWalk
variable {E:Type*} (L:Sm E)
def walk (a:ℕ→ E):(n:ℕ)→ (∀ i,i < n→ L.Adj (a i) (a (i+1)))→ L.Walk (a 0) (a n)
 | 0,_=>.nil
 | n+1,h=>(walk (fun i=>a (i+1)) n (fun i hi=>h (i+1) (by omega))).cons (h 0 (by omega))
lemma HH (a:ℕ→ E) (n:ℕ) (h):(walk L a n h).length=n:=by
 induction n generalizing a with
 | zero=>rfl
 | succ n ih=>simp only [walk,Sh,ih]
lemma I4 (a:ℕ→ E) (n:ℕ) (h) (i:ℕ) (hi:i ≤ n):(walk L a n h).getVert i=a i:=by
 induction n generalizing a i with
 | zero=>
   have:i=0:=by omega
   subst i;rfl
 | succ n ih =>
  cases i with
  | zero=>rfl
  | succ i=>exact ih (fun j=>a (j+1)) _ i (by omega)
lemma JR (a:ℕ→ E) (n:ℕ) (h) (hr:∀ i,i+2 ≤ n→ a i≠a (i+2)):B0 (walk L a n h):=by
 intro i hi;simp only [HH] at hi
 rw [I4 L a n h i (by omega),I4 L a n h (i+2) hi]
 exact hr i hi
end A5.SequenceWalk
namespace A5.AA
open Equiv
open scoped Classical
variable {A:Type*} [Fn A]
lemma R4 (f:Ei A) (a:A):ui.filter (fun d=>cl f d=cl f a)=DK f a :=by ext d;simp only [mm,me,tu,CF,Dw,Perm.sameCycle_comm]
lemma Kk (f:Ei A) (a:A):(f^(DK f a).card) a=a :=by rw [XV];exact il
lemma MY (f:Ei A) (a:A) (n:ℕ) (hn:0 < n) (LE:n<(DK f a).card):(f^n) a≠a:=by
 intro h;rw [XV] at LE
 have hz:0 < mi (f:A→ A) a:=WM f a
 have hh:n=0:=ij (f:=(f:A→ A))
  (x:=a) LE hz h
 omega
end A5.AA
namespace A5.AX
open Equiv AA
open scoped BigOperators
open scoped Classical
variable (R:AX)
def Dv (a:R.Aq):Prop:=cl R.face a=R.Iz
def E9 (a:R.Aq):Fs R.Aq:=(DK R.Ar a).filter R.Dv
def EY (a:R.Aq):Fs R.Aq:=(DK R.Ar a).filter (fun b=>¬ R.Dv b)
lemma MG (a:R.Aq):R.CX (cl R.Ar a)=(R.E9 a).card :=by unfold CX E9 Dv;rw [← R4,ff,cj];apply su rf;intro d _;split_ifs <;> rfl
lemma V3 (a:R.Aq):R.EW (cl R.Ar a)=weight (R.A6 (cl R.Ar a))*(R.EY a).card:=by
 have hs:R.EW (cl R.Ar a)=∑ d∈R.EY a,weight (R.A6 (cl R.Ar a)):=by
  rw [EW,EY,← R4,ff,sv];apply su rf;intro d _;simp only [CS,Dv]
  by_cases h:cl R.Ar d=cl R.Ar a <;> by_cases ho:cl R.face d=R.Iz <;> simp [h,ho]
 rw [hs];simp only [sn,nm,mc]
lemma R3 (a:R.Aq):(R.EY a).card+(R.E9 a).card=(DK R.Ar a).card:=by
 have h:=ch (s:=DK R.Ar a) R.Dv
 change (R.E9 a).card+(R.EY a).card=_ at h;omega
lemma N0 (a:R.Aq) (h:R.CX (cl R.Ar a)=0) {b:R.Aq} (hb:R.Ar.SameCycle a b):¬ R.Dv b:=by
 intro ho;rw [R.MG,Finset.card_eq_zero] at h
 have hm:b∈R.E9 a:=mm.mpr ⟨(Dw _ _ _).mpr hb,ho⟩
 rw [h] at hm;exact Finset.notMem_empty _ hm
lemma Ky (a:R.Aq) (ha:R.Dv a) (h:R.CX (cl R.Ar a)=1) {b:R.Aq} (hb:R.Ar.SameCycle a b) (ho:R.Dv b):b=a:=by
 rw [R.MG,cq] at h;obtain ⟨c,hc⟩:=h
 have k0:a∈R.E9 a:=mm.mpr ⟨(Dw _ _ _).mpr (.refl _ _),ha⟩
 have jZ:b∈R.E9 a:=mm.mpr ⟨(Dw _ _ _).mpr hb,ho⟩
 rw [hc,Finset.mem_singleton] at k0 jZ;exact jZ.trans k0.symm
variable {E:Type*} (L:Sm E) (label:R.Aq→ E)
variable (Ju:∀ a,¬ R.Dv a→ L.Adj (label a) (label (R.Ar a)))
variable (Gz:∀ a,¬ R.Dv a→ ¬ R.Dv (R.Ar a)→ label a≠label (R.Ar (R.Ar a)))
include Ju Gz
lemma Jl (M:ℝ) (QS:∀ a (p:L.Walk (label a) (label a)),0 < p.length→ B0 p→ M ≤ weight (R.A6 (cl R.Ar a))*p.length) (v:R.Bc) (hv:R.CX v=0):M ≤ R.EW v:=by
 obtain ⟨a,rfl⟩:=BL R.Ar v
 let n:=(DK R.Ar a).card
 let seq:=fun i:ℕ=>label ((R.Ar^i) a)
 have hn:0 < n :=by change 0<(DK R.Ar a).card;rw [XV];exact WM _ _
 have JN (i:ℕ):¬ R.Dv ((R.Ar^i) a):=R.N0 a hv ((Ee _ _).pow_right)
 have hadj' (i:ℕ) (_hi:i < n):L.Adj (seq i) (seq (i+1)) :=by simpa only [seq,po,Eu] using Ju _ (JN i)
 have hred' (i:ℕ) (_hi:i+2 ≤ n):seq i≠seq (i+2):=by
  have hh:=Gz ((R.Ar^i) a) (JN i)
   (by simpa only [po,Eu] using JN (i+1))
  simpa only [seq,show i+2=(i+1)+1 by omega,po,Eu] using hh
 have Tw:seq n=label a:=cn label (Kk R.Ar a)
 have WZ:seq 0=label a:=rf
 let p:=(SequenceWalk.walk L seq n hadj').copy WZ Tw
 have hlen:p.length=n:=(Sl _ _ _).trans
  (SequenceWalk.HH L seq n hadj')
 have hr:B0 p:=by
  intro i hi;simpa only [p,Sk] using
   SequenceWalk.JR L seq n hadj' hred' i
    (by simpa only [p,Sl] using hi)
 have hh:=QS a p (by rw [hlen];exact hn) hr
 have hc:(R.EY a).card=n:=by
  have hc:=R.R3 a
  rw [← R.MG,hv] at hc;omega
 rw [R.V3,hc];simpa only [hlen] using hh
lemma P8 (MK:∀ a,R.Dv a→ ∀ p:L.Walk (label (R.Ar a)) (label a),B0 p→ 5 ≤ weight (R.A6 (cl R.Ar a))*p.length) (v:R.Bc) (hv:R.CX v=1):5 ≤ R.EW v:=by
 obtain ⟨a,ha⟩:∃ a,cl R.Ar a=v∧R.Dv a:=by
  obtain ⟨b,rfl⟩:=BL R.Ar v;rw [R.MG,cq] at hv;obtain ⟨a,ha⟩:=hv
  have hm:a∈R.E9 b:=by rw [ha];simp
  obtain ⟨hc,ho⟩:=mm.mp hm;exact ⟨a,(CF _ _ _).mpr ((Dw _ _ _).mp hc).symm,ho⟩
 obtain ⟨rfl,ha⟩:=ha
 let n:=(DK R.Ar a).card
 let seq:=fun i:ℕ=>label ((R.Ar^(i+1)) a)
 have hn:0 < n :=by change 0<(DK R.Ar a).card;rw [XV];exact WM _ _
 have JN (i:ℕ) (hi:0 < i) (gV:i < n):¬ R.Dv ((R.Ar^i) a):=by
  intro ho
  have hh:=R.Ky a ha hv
   ((Ee _ _).pow_right) ho
  exact MY R.Ar a i hi gV hh
 have hadj' (i:ℕ) (hi:i < n-1):L.Adj (seq i) (seq (i+1)):=by
  simpa only [seq,po,Eu] using
   Ju ((R.Ar^(i+1)) a) (JN (i+1) (by omega) (by omega))
 have hred' (i:ℕ) (hi:i+2 ≤ n-1):seq i≠seq (i+2):=by
  have hh:=Gz ((R.Ar^(i+1)) a) (JN (i+1) (by omega) (by omega))
   (by simpa only [po,Eu] using JN (i+2) (by omega) (by omega))
  simpa only [seq,show i+2+1=(i+1)+1+1 by omega,po,Eu] using hh
 have WZ:seq 0=label (R.Ar a):=rf
 have Tw:seq (n-1)=label a :=by dsimp [seq];rw [sI hn,Kk]
 let p:=(SequenceWalk.walk L seq (n-1) hadj').copy WZ Tw
 have hr:B0 p:=by
  intro i hi;simpa only [p,Sk] using
   SequenceWalk.JR L seq (n-1) hadj' hred' i
    (by simpa only [p,Sl] using hi)
 have hh:=MK a ha p hr
 have hc:(R.EY a).card=n-1:=by
  have hc:=R.R3 a
  rw [← R.MG,hv] at hc;omega
 rw [R.V3,hc];simpa only [p,Sl,SequenceWalk.HH] using hh
lemma NE (QS:∀ a (p:L.Walk (label a) (label a)),0 < p.length→ B0 p→ 10 ≤ weight (R.A6 (cl R.Ar a))*p.length) (MK:∀ a,R.Dv a→ ∀ p:L.Walk (label (R.Ar a)) (label a),B0 p→ 5 ≤ weight (R.A6 (cl R.Ar a))*p.length):fl:=R.RG.Js
  (R.Jl L label Ju Gz 10 QS)
  (R.P8 L label Ju Gz MK)
end A5.AX
end OAI
end
section
namespace OAI
namespace A5.AM
variable {q r:ℕ} [Fa q.Prime] (d:AM q r) (hr:0 < r)
abbrev WE:=(d.Ak hr).SR ⊕ (d.Ak hr).SQ
abbrev WC:=Gi.Kh (I:=d.G7) (r:=r) ⊕ (d.RA hr).Ki
abbrev WB:=Gi.Kh (I:=d.G7) (r:=r) ⊕ (d.Rz hr).Ki
abbrev He:=d.WE hr ⊕ (d.WC hr ⊕ d.WB hr)
def EX:Sm (d.He hr):=(Bu (fun (_:(d.Ak hr).SR) (_:(d.Ak hr).SQ)=>True)).sum
  ((d.RA hr).link.sum (d.Rz hr).link)
def Bz:(d.Ak hr).AL→ d.He hr
 | (.inl (i,u,v),false)=>.inr (.inl (.inl (i,u,v)))
 | (.inl (i,u,v),true)=>.inr (.inr (.inl (i,v,u)))
 | (.inr (.inl l),false)=>.inl (.inl l)
 | (.inr (.inl l),true)=>.inr (.inl (.inr l))
 | (.inr (.inr s),false)=>.inl (.inr s)
 | (.inr (.inr s),true)=>.inr (.inr (.inr s))
def FS:d.He hr→ Fi 3
  | .inl _=>0
  | .inr (.inl _)=>1
  | .inr (.inr _)=>2
 lemma JI (a:(d.Ak hr).AL):d.FS hr (d.Bz hr a)=(d.Ak hr).Je ((d.Ak hr).AH a):=by
  rcases a with ⟨a,s⟩
  rcases a with ⟨i,u,v⟩|l|s' <;> cases s <;> rfl
 lemma HK:Ij (d.Bz hr):=by
  rintro ⟨a,s⟩ ⟨b,t⟩ h
  rcases a with ⟨i,u,v⟩|l|s'
  all_goals rcases b with ⟨j,u',v'⟩|l'|t'
  all_goals cases s <;> cases t <;> simp_all [Bz]
  all_goals exact Sum.inr.inj h
 lemma NS {a b c:(d.Ak hr).AL}
   (h:(d.Ak hr).Ao a b c) :
   (d.EX hr).Adj (d.Bz hr a)
    (d.Bz hr ((d.Ak hr).AJ b)):=by
  cases h <;> simp only [Al.Da,Al.BH,Al.CE,Al.AJ,Bool.not_true,Bool.not_false,Bz,EX,Sf,SimpleGraph.sum_adj_inr]
  all_goals first | exact Tr | exact ⟨Subtype.prop _,rf,rf⟩
 lemma Kp (a:d.He hr) (p:(d.EX hr).Walk a a)
   (hn:0 < p.length) (hp:B0 p) :
   12 ≤ AX.weight (d.FS hr a)*p.length:=by
  rcases a with a|a|a
  ·let p':=SumWalk.left p
   have hlen:p'.length=p.length:=SumWalk.Jh p
   have hg:=Yx 4 (Gw _) p'
    (by rw [hlen];exact hn) (SumWalk.JT hp)
   rw [hlen] at hg;norm_num only [FS,AX.weight,Fin.zero_eta,iu]
   exact_mod_cast (by omega:12≤3*p.length)
  ·let p':=SumWalk.left (SumWalk.right p)
   have hlen:p'.length=p.length:=(SumWalk.Jh _).trans (SumWalk.GD p)
   have hg:=Yx 14 (d.VH hr) p'
    (by rw [hlen];exact hn) (SumWalk.JT (SumWalk.FW hp))
   rw [hlen] at hg
   norm_num only [FS,AX.weight,show (1:Fi 3)≠0 by decide,ia,oe]
   exact_mod_cast (by omega:12 ≤ p.length)
  ·let p':=SumWalk.right (SumWalk.right p)
   have hlen:p'.length=p.length:=(SumWalk.GD _).trans (SumWalk.GD p)
   have hg:=Yx 14 (d.VG hr) p'
    (by rw [hlen];exact hn) (SumWalk.FW (SumWalk.FW hp))
   rw [hlen] at hg
   norm_num only [FS,AX.weight,show (2:Fi 3)≠0 by decide,ia,oe]
   exact_mod_cast (by omega:12 ≤ p.length)
 lemma OW (i:d.G7) (u v u' v':Fi r)
   (DU:(u,v)≠(u',v'))
   (p:(d.EX hr).Walk (.inr (.inl (.inl (i,u,v)))) (.inr (.inl (.inl (i,u',v')))))
   (hp:B0 p):14 ≤ p.length:=by
  let p':=SumWalk.left (SumWalk.right p)
  have hr':B0 p':=SumWalk.JT (SumWalk.FW hp)
  have hh:=Hh (d.RA hr).projection
   (d.RA hr).cz 14 d.GJ
   (a:=.inl (i,u,v)) (b:=.inl (i,u',v'))
   (by simpa only [ne_eq,Sum.inl.injEq,Prod.mk.injEq,tu] using DU) rf p' hr'
  have hlen:p'.length=p.length:=(SumWalk.Jh _).trans (SumWalk.GD p)
  exact hlen ▸ hh
 lemma OV (i:d.G7) (u v u' v':Fi r)
   (DU:(u,v)≠(u',v'))
   (p:(d.EX hr).Walk (.inr (.inr (.inl (i,u,v)))) (.inr (.inr (.inl (i,u',v')))))
   (hp:B0 p):14 ≤ p.length:=by
  let p':=SumWalk.right (SumWalk.right p)
  have hr':B0 p':=SumWalk.FW (SumWalk.FW hp)
  have hh:=Hh (d.Rz hr).projection
   (d.Rz hr).cz 14 d.GJ
   (a:=.inl (i,u,v)) (b:=.inl (i,u',v'))
   (by simpa only [ne_eq,Sum.inl.injEq,Prod.mk.injEq,tu] using DU) rf p' hr'
  have hlen:p'.length=p.length:=(SumWalk.GD _).trans (SumWalk.GD p)
  exact hlen ▸ hh
end A5.AM
namespace A5.AM
open Equiv AA
open scoped Classical
variable {q r:ℕ} [Fa q.Prime] (d:AM q r) (hr:0 < r)
 lemma E7 (i:d.G7) (u v u' v':Fi r) (s t:Bo)
   (ht:(d.Ak hr).AH ((d.Ak hr).AJ (.inl (i,u',v'),t))=(d.Ak hr).AH (.inl (i,u,v),s))
   (DU:(u,v)≠(u',v'))
   (p:(d.EX hr).Walk (d.Bz hr ((d.Ak hr).AJ (.inl (i,u',v'),t))) (d.Bz hr (.inl (i,u,v),s)))
   (hp:B0 p) :
   5 ≤ AX.weight (d.FS hr (d.Bz hr (.inl (i,u,v),s)))*p.length:=by
  cases s <;> cases t <;> simp only [Al.AJ,Al.AH,Bool.not_false,Bool.not_true] at ht
  ·cases ht
  ·have hh:=d.OW hr i u' v' u v DU.symm p hp
   change (5:ℝ)≤1*p.length;rw [oe];change 14 ≤ p.length at hh
   exact_mod_cast (l0 (by decide:5≤14) hh)
  ·have hh:=d.OV hr i v' u' v u
    (by simpa only [ne_eq,Prod.mk.injEq,and_comm] using DU.symm) p hp
   change (5:ℝ)≤1*p.length;rw [oe];change 14 ≤ p.length at hh
   exact_mod_cast (l0 (by decide:5≤14) hh)
  ·cases ht
variable {w:Li (d.Ak hr).AL}
variable (D:Ab (d.Ak hr).AJ (d.Ak hr).AH (d.Ak hr).Ao w) (b:D.Aq) (hb:b∈D.A4)
abbrev Bs:=D.cZ (d.Ak hr).Je
 (fun _ _ _=>Al.Ao.RH _) b hb
def Cu (a:D.Ck):d.He hr:=d.Bz hr (D.label a)
lemma DI (a:D.Ck):(d.Bs hr D b hb).Dv a↔a.val∈D.A4:=D.JM hb a
lemma Nr (a:D.Ck):(d.Bs hr D b hb).A6 (cl (d.Bs hr D b hb).Ar a)=d.FS hr (d.Cu hr D a) :=by change (D.OH (d.Ak hr).Je) (cl (D.C5*D.C7) a)=_;rw [Ab.OH,U3];exact (d.JI hr (D.label a)).symm
lemma IF (a:D.Ck):d.Cu hr D ((d.Bs hr D b hb).Ar a)=d.Bz hr ((d.Ak hr).AJ (D.label (D.A3 a))) :=by change d.Bz hr (D.label (D.reverse (D.A3 a)))=_;rw [D.Au]
lemma TX (a:D.Ck) (ha:¬(d.Bs hr D b hb).Dv a):(d.EX hr).Adj (d.Cu hr D a) (d.Cu hr D ((d.Bs hr D b hb).Ar a)):=by
 rw [d.IF hr D b hb a]
 exact d.NS hr (D.triangular a a.property (fun h=>ha ((d.DI hr D b hb a).mpr h))).2.2
lemma OJ (hD:IE D.CY) (a:D.Ck) (ha:¬(d.Bs hr D b hb).Dv a) (ha':¬(d.Bs hr D b hb).Dv ((d.Bs hr D b hb).Ar a)):d.Cu hr D a≠d.Cu hr D ((d.Bs hr D b hb).Ar ((d.Bs hr D b hb).Ar a)):=by
 intro he;apply D.G3
  (fun _ _ _=>Al.Ao.RH _)
  (d.Ak hr).NY
  (fun _ _ _=>Al.Ao.mirror _)
  (fun _ _ _ _=>Al.Ao.Ow _) hD a a.property
  (fun h=>ha ((d.DI hr D b hb a).mpr h))
  (fun h=>ha' ((d.DI hr D b hb _).mpr h))
 exact d.HK hr he
lemma Uw (a:D.Ck) (p:(d.EX hr).Walk (d.Cu hr D a) (d.Cu hr D a)) (hn:0 < p.length) (hp:B0 p):10 ≤ AX.weight ((d.Bs hr D b hb).A6 (cl (d.Bs hr D b hb).Ar a))*p.length:=by
 rw [d.Nr hr D b hb a]
 exact l0 (by norm_num) (d.Kp hr _ p hn hp)
end A5.AM
end OAI
end
section
namespace OAI
namespace A5.AM
open scoped Classical
variable {q r:ℕ} [Fa q.Prime] (d:AM q r) (hr:0 < r)
lemma P1 (i:d.G7) (u u' v v':Fi r) (hu:u≠u') (hv:v≠v') (a b:(d.Ak hr).AL) (ha:a∈[(d.Ak hr).BH i u v,(d.Ak hr).AJ ((d.Ak hr).BH i u' v),(d.Ak hr).BH i u' v',(d.Ak hr).AJ ((d.Ak hr).BH i u v')]) (hb:b∈[(d.Ak hr).BH i u v,(d.Ak hr).AJ ((d.Ak hr).BH i u' v),(d.Ak hr).BH i u' v',(d.Ak hr).AJ ((d.Ak hr).BH i u v')]) (ht:(d.Ak hr).AH ((d.Ak hr).AJ b)=(d.Ak hr).AH a) (p:(d.EX hr).Walk (d.Bz hr ((d.Ak hr).AJ b)) (d.Bz hr a)) (hp:B0 p):5 ≤ AX.weight (d.FS hr (d.Bz hr a))*p.length:=by
 simp only [Lc,LI,oa] at ha hb
 rcases ha with rfl|rfl|rfl|rfl
 all_goals rcases hb with rfl|rfl|rfl|rfl
 all_goals simp only [Al.BH,Al.AJ,Al.AH,Bool.not_true,Bool.not_false] at ht
 all_goals cases ht
 all_goals
  first
  | exact d.E7 hr i u v u' v true false rf
     (by intro he;exact hu (cn Prod.fst he)) p hp
  | exact d.E7 hr i u v u v' true false rf
     (by intro he;exact hv (cn Prod.snd he)) p hp
  | exact d.E7 hr i u' v u v false true rf
     (by intro he;exact hu.symm (cn Prod.fst he)) p hp
  | exact d.E7 hr i u' v u' v' false true rf
     (by intro he;exact hv (cn Prod.snd he)) p hp
  | exact d.E7 hr i u' v' u' v true false rf
     (by intro he;exact hv.symm (cn Prod.snd he)) p hp
  | exact d.E7 hr i u' v' u v' true false rf
     (by intro he;exact hu.symm (cn Prod.fst he)) p hp
  | exact d.E7 hr i u v' u v false true rf
     (by intro he;exact hv.symm (cn Prod.snd he)) p hp
  | exact d.E7 hr i u v' u' v' false true rf
     (by intro he;exact hu (cn Prod.fst he)) p hp
lemma KJ:d.Hm hr:=by
 intro i u u' v v' hu hv he
 have hf:=(d.Ak hr).JA i u u' v v' he
 obtain ⟨D,hD⟩:=Ab.NT hf
 have hn:D.A4≠[]:=by
  intro hz
  have hh:=D.Am
  rw [hz] at hh
  cases hh
 obtain ⟨b,hb⟩:=lx D.A4 hn;apply (d.Bs hr D b hb).NE
  (d.EX hr) (d.Cu hr D)
  (d.TX hr D b hb) (d.OJ hr D b hb hD)
  (d.Uw hr D b hb)
 intro a ha p hp
 have ha':a.val∈D.A4:=(d.DI hr D b hb a).mp ha
 have hb':D.A3 a.val∈D.A4:=(D.Ac.mem_iff a.val).mpr ha'
 have ew:D.label a.val∈_:=Lm.mpr ⟨a.val,ha',rf⟩
 have ev:D.label (D.A3 a.val)∈_:=Lm.mpr ⟨D.A3 a.val,hb',rf⟩
 rw [D.Am] at ew ev;rw [d.Nr hr D b hb a]
 have ht:(d.Ak hr).AH ((d.Ak hr).AJ (D.label (D.A3 a.val)))=(d.Ak hr).AH (D.label a.val) :=by rw [← D.Au];exact D.color_next a.val
 have hs:=d.IF hr D b hb a
 let p':=p.copy hs rf
 have hp':B0 p':=by
  intro j hj;simpa only [p',Sk] using
   hp j (by simpa only [p',Sl] using hj)
 have hh:=d.P1 hr i u u' v v' hu hv _ _ ew ev ht p' hp'
 have hlen:p'.length=p.length:=Sl p hs rf
 change 5 ≤ AX.weight (d.FS hr (d.Bz hr (D.label a.val)))*p'.length at hh;rw [hlen] at hh;exact hh
end A5.AM
namespace A5.AM
open Equiv AA
open scoped Classical
variable {q r:ℕ} [Fa q.Prime] (d:AM q r) (hr:0 < r)
variable {w:Li (d.Ak hr).AL}
variable (D:Ab (d.Ak hr).AJ (d.Ak hr).AH (d.Ak hr).Ao w) (b:D.Aq) (hb:b∈D.A4)
lemma P0 (a:D.Ck) (p:(d.EX hr).Walk (d.Cu hr D a) (d.Cu hr D a)) (hn:0 < p.length) (hp:B0 p):12 ≤ AX.weight ((d.Bs hr D b hb).A6 (cl (d.Bs hr D b hb).Ar a))*p.length :=by rw [d.Nr hr D b hb a];exact d.Kp hr _ p hn hp
lemma Ny:(d.Bs hr D b hb).RG.Dr=w.length:=by
 let R:=d.Bs hr D b hb
 change (∑ v:R.Bc,R.CX v)=_;rw [R.TW]
 let e:{a:R.Aq // cl R.face a=R.Iz} ≃ {a:D.Aq // a∈D.A4}:={
  toFun a:=⟨a.val.val,(d.DI hr D b hb a.val).mp a.property⟩
  invFun a:=⟨⟨a.val,D.Um a.property⟩,(d.DI hr D b hb _).mpr a.property⟩
  left_inv _:=rf
  right_inv _:=rf }
 rw [Fp e,Fr]
 have j1:ui.filter (fun a=>a∈D.A4)=D.A4.toFinset :=by ext a;simp
 rw [j1,LL D.Ac.1];exact (Lh D.label).symm.trans (cn List.length D.Am)
include b hb in
lemma JV (hD:IE D.CY):D.BY+36≤19*w.length:=by
 let R:=d.Bs hr D b hb
 have Vr:=R.Jl (d.EX hr) (d.Cu hr D)
  (d.TX hr D b hb) (d.OJ hr D b hb hD) 12
  (d.P0 hr D b hb)
 have H9:=R.RG.Rd Vr
 have hlen:=d.Ny hr D b hb
 change R.RG.Dr=w.length at hlen;rw [hlen] at H9
 have gg:Ft R.Aq=D.BY :=by change Ft D.Ck=_;exact Fr _
 have he:=R.OO
 rw [← R.V2,gg] at he;change R.RG.Dr+3*R.RG.EM=D.BY at he;rw [hlen] at he;omega
lemma G5 (hq:r < q) (PQ:200 ≤ q):¬ GR (d.Ak hr).B3:=d.HR hr hq PQ (d.KJ hr)
end A5.AM
end OAI
end
section
namespace OAI
namespace A5.Al
open CategoryTheory
variable {I B:Type} {r:ℕ} (d:Al I B r)
def AY (e:d.AL):d.B3:=if e.2 then d.edge e.1 else (d.edge e.1)⁻¹
lemma Kn (e:d.AL):d.AY (d.AJ e)=(d.AY e)⁻¹:=by
 rcases e with ⟨e,s⟩
 cases s <;> simp [AY,AJ]
def BG (w:Li d.AL):d.B3:=(w.map d.AY).prod
lemma FV:d.BG []=1:=rf
lemma Gj (e:d.AL) (w:Li d.AL):d.BG (e::w)=d.AY e*d.BG w:=rf
lemma IS (u v:Li d.AL):d.BG (u++v)=d.BG u*d.BG v :=by simp only [BG,La,ld]
abbrev Bv:=d.AL × d.B3
abbrev CZ:=d.Bc × d.B3
def AF (e:d.Bv):d.Bv:=(d.AJ e.1,e.2*(d.AY e.1)⁻¹)
def Ax (e:d.Bv):d.CZ:=(d.AH e.1,e.2)
lemma Ot (e:d.Bv):d.AF (d.AF e)=e:=by
 rcases e with ⟨e,g⟩
 simp [NY,Kn,AF]
lemma Ta (e:d.Bv):d.Ax e≠d.Ax (d.AF e) :=by intro h;exact d.PU e.1 (cn Prod.fst h)
def Bg (a b c:d.Bv):Prop:=d.Ao a.1 b.1 c.1∧d.Ax (d.AF b)=d.Ax a∧d.Ax (d.AF c)=d.Ax b∧d.Ax (d.AF a)=d.Ax c
lemma Bg.rotate {a b c:d.Bv} (h:d.Bg a b c):d.Bg b c a:=⟨Ao.rotate d h.1,h.2.2.1,h.2.2.2,h.2.1⟩
lemma Bg.mirror {a b c:d.Bv} (h:d.Bg a b c):d.Bg (d.AF a) (d.AF c) (d.AF b):=by
 refine ⟨Ao.mirror d h.1,?_,?_,?_⟩
 ·simpa only [Ot] using h.2.2.2.symm
 ·simpa only [Ot] using h.2.2.1.symm
 ·simpa only [Ot] using h.2.1.symm
lemma Bg.RH {a b c:d.Bv} (h:d.Bg a b c):d.Ax a≠d.Ax b∧d.Ax b≠d.Ax c∧d.Ax c≠d.Ax a:=by
 obtain ⟨hab,VR,Xy⟩:=Ao.RH d h.1
 exact ⟨fun he=>hab (cn Prod.fst he),fun he=>VR (cn Prod.fst he),fun he=>Xy (cn Prod.fst he)⟩
lemma Bg.Ow {a b c c':d.Bv} (h:d.Bg a b c) (h':d.Bg a b c'):c=c':=by
 have hc:d.Ax c=d.Ax c':=h.2.2.2.symm.trans h'.2.2.2
 exact Prod.ext (Ao.Ow d h.1 h'.1)
  (cn (fun x:d.CZ=>x.2) hc)
def C8 (g:d.B3):Li d.AL→ Li d.Bv
 | []=>[]
 | e::w=>(e,g*d.AY e)::C8 (g*d.AY e) w
lemma I3 (g:d.B3):d.C8 g []=[]:=rf
lemma Hb (g:d.B3) (e:d.AL) (w):d.C8 g (e::w)=(e,g*d.AY e)::d.C8 (g*d.AY e) w:=rf
lemma Tb (g:d.B3) (w):(d.C8 g w).length=w.length:=by
 induction w generalizing g with
 | nil=>rfl
 | cons e w ih=>simp only [C8,Ln,ih]
lemma Tc (g:d.B3) (u v):d.C8 g (u++v)=d.C8 g u ++ d.C8 (g*d.BG u) v:=by
 induction u generalizing g with
 | nil=>simp only [List.nil_append,I3,FV,mo]
 | cons e u ih =>
  simp only [List.cons_append,Hb,ih,Gj,ml]
lemma V5 {a c:d.Bc} {w:Li d.AL} (h:AQ d.AJ d.AH a c w) (g:d.B3):AQ d.AF d.Ax (a,g) (c,g*d.BG w) (d.C8 g w):=by
 induction h generalizing g with
 | nil a=>simpa only [FV,mo,I3] using
   (AQ.nil (flip:=d.AF) (A6:=d.Ax) (a,g))
 | @cons e tgt w h ih =>
  simp only [Hb,Gj,← ml]
  have hh:=AQ.cons (e,g*d.AY e) (ih _)
  simpa only [Ax,AF,mE] using hh
lemma Ao.value {a b c:d.AL} (h:d.Ao a b c):d.AY a*d.AY b*d.AY c=1:=by
 cases h <;> simp only [AY,Da,BH,CE,AJ,Bool.not_true,Bool.false_eq_true,↓rd]
 all_goals
  rw [show d.edge (.inl _)=_ from d.G8 _ _ _ _]
 all_goals simp only [l,rr,edge] at *
 all_goals group
lemma Ao.lift {a b c:d.AL} (h:d.Ao a b c) (g:d.B3):d.Bg (a,g*d.AY a) (b,g*d.AY a*d.AY b) (c,g):=by
 obtain ⟨hab,VR,Xy⟩:=Ao.typed d h
 have hv:=Ao.value d h
 refine ⟨h,Prod.ext hab ?_,Prod.ext VR ?_,Prod.ext Xy ?_⟩
 ·change g*d.AY a*d.AY b*(d.AY b)⁻¹=g*d.AY a
  group
 ·change g*(d.AY c)⁻¹=g*d.AY a*d.AY b
  rw [ml];exact cn (g*·) (eq_inv_iff_mul_eq_one.mpr hv).symm
 ·change g*d.AY a*(d.AY a)⁻¹=g
  group
lemma KW {a c:d.D8} {p q:a ⟶ c} (h:d.Dt p q):d.BG (d.BC p)=d.BG (d.BC q):=by
 cases h with
 | backtrack h =>
  cases h with
  | step a c f =>
   change d.BG []=d.BG [d.B9 f,d.B9 (Qs f)];simp only [FV,Gj,DR,Kn,mo,m6]
 | Bn b i u v =>
  change d.AY (d.Da b i u v)*d.AY (d.BH i u v)*1=d.AY (d.CE b i u v)*1;simp only [AY,Da,BH,CE,↓rd,mo];exact (en).mp (d.G8 b i u v)
lemma F9 {a c:d.D8} {p q:a ⟶ c} (h:d.Ej p q):d.BG (d.BC p)=d.BG (d.BC q):=by
 induction h with
 | rel p q h =>
  cases h with
  | intro a c u p q v h =>
   simp only [GF,IS,d.KW h]
 | refl p=>rfl
 | symm p q _ ih=>exact ih.symm
 | trans p q s _ _ ih ih'=>exact ih.trans ih'
lemma O6 {a c:d.D8} {p q:a ⟶ c} (h:d.Dt p q) (g:d.B3):AT d.AF d.Ax d.Bg (d.C8 g (d.BC p)) (d.C8 g (d.BC q)):=by
 cases h with
 | backtrack h =>
  cases h with
  | step a c f =>
   change B7 d.AF d.Ax d.Bg
    (AP d.AF (d.C8 g [d.B9 f,d.B9 (Qs f)]))
   simp only [Hb,I3,DR,Kn,VV,V7,List.nil_append,LJ]
   have he:(d.AJ (d.B9 f),g*d.AY (d.B9 f)* (d.AY (d.B9 f))⁻¹)=d.AF (d.B9 f,g*d.AY (d.B9 f)):=rf
   rw [he,d.Ot];exact B7.backtrack d.Ot _
 | Bn b i u v =>
  have hh:=Ao.lift d (Ao.pos₀ (d:=d) b i u v) g
  change B7 d.AF d.Ax d.Bg
   (d.C8 g [d.Da b i u v,d.BH i u v] ++ AP d.AF (d.C8 g [d.CE b i u v]))
  simp only [Hb,I3,VV,V7,List.nil_append,List.cons_append]
  have hr:d.AF (d.CE b i u v,g*d.AY (d.CE b i u v))=(d.AJ (d.CE b i u v),g) :=by simp only [AF,mE]
  rw [hr]
  exact ⟨Ab.Bn d.Ot (fun _ _ _=>Bg.rotate d) _ _ _ hh.2.1.symm hh.2.2.1.symm hh.2.2.2.symm (Bg.mirror d hh)⟩
lemma KA {a c:d.D8} {p q:a ⟶ c} (h:d.Ej p q) (g:d.B3):AT d.AF d.Ax d.Bg (d.C8 g (d.BC p)) (d.C8 g (d.BC q)):=by
 induction h generalizing g with
 | rel p q h =>
  cases h with
  | intro a c u p q v h =>
   have he:=d.KW h
   have hu:=d.V5 (d.Mz u) g
   have hp:=d.V5 (d.Mz p) (g*d.BG (d.BC u))
   have hq:=d.V5 (d.Mz q) (g*d.BG (d.BC u))
   rw [← he] at hq
   have hv:=d.V5 (d.Mz v)
    (g*d.BG (d.BC u)*d.BG (d.BC p))
   have hf:=AT.whiskerLeft d.Ot hu (hp.append hv) (hq.append hv)
    (AT.whiskerRight d.Ot hp hq hv (d.O6 h (g*d.BG (d.BC u))))
   simpa only [GF,Tc,IS,← he,ml,Ld]
    using hf
 | refl p=>exact AT.refl d.Ot (d.V5 (d.Mz p) g)
 | symm p q _ ih =>
  exact AT.symm d.Ot (fun _ _ _=>Bg.mirror d) (ih g)
 | trans p q s hpq kU ih ih' =>
  have hq:=d.V5 (d.Mz q) g
  have hs:=d.V5 (d.Mz s) g
  rw [← d.F9 hpq] at hq;rw [← d.F9 kU,← d.F9 hpq] at hs;exact AT.trans d.Ot d.Ta
   (d.V5 (d.Mz p) g) hq hs (ih g) (ih' g)
lemma Jq {a:d.D8} {p:a ⟶ a} (h:d.Ej p (𝟙 a)) (g:d.B3):B7 d.AF d.Ax d.Bg (d.C8 g (d.BC p)):=by
 simpa only [AT,SS,I3,V7,ln] using
  d.KA h g
end A5.Al
namespace A5.Ab
open Equiv AA
variable {I B:Type} {r:ℕ} {d:Al I B r}
variable {w:Li d.Bv}
def Gc (D:Ab d.AF d.Ax d.Bg w):Ab d.AJ d.AH d.Ao (w.map Prod.fst) where
 Aq:=D.Aq
 reverse:=D.reverse
 A3:=D.A3
 Aa:=D.Aa
 Ay:=D.Ay
 label a:=(D.label a).1
 Au a:=cn Prod.fst (D.Au a)
 color_next a:=cn Prod.fst (D.color_next a)
 Bj:=D.Bj
 A4:=D.A4
 Ac:=D.Ac
 Am :=by simpa only [la,cf] using cn (LK Prod.fst) D.Am
 triangular a ha hb:=let ht:=D.triangular a ha hb;⟨ht.1,ht.2.1,ht.2.2.1⟩
lemma NJ (D:Ab d.AF d.Ax d.Bg w):D.Gc.BY=D.BY:=rf
def CY.lift {D:Ab d.AF d.Ax d.Bg w} (P:D.Gc.CY):D.CY:=by
 have hn (j):D.A3 (P.CG j)=P.CG (AO j):=P.CR j
 have hc (j):d.Ax (d.AF (D.label (P.CG (AO j))))=d.Ax (D.label (P.CG j)):=by
  have hh:=D.color_next (P.CG j)
  change d.Ax (D.label (D.reverse (D.A3 (P.CG j))))=d.Ax (D.label (P.CG j)) at hh;exact (cn d.Ax (D.Au (P.CG (AO j)))).symm.trans
   (by simpa only [hn] using hh)
 have Q0:D.label (P.CG 3)=d.AF (D.label (P.CG 0)) :=by rw [← P.CJ];exact D.Au _
 have h0:=hc 0
 have h5:=hc 5
 simp only [NX] at h0;simp only [QJ,Q0,d.Ot] at h5
 have Yv:D.label (P.CG 5)=d.AF (D.label (P.CG 1)):=Prod.ext P.J2 (cn (fun x:d.CZ=>x.2) (h5.symm.trans h0.symm))
 have h1:=hc 1
 have h4:=hc 4
 simp only [MB] at h1;simp only [Os,Yv,d.Ot] at h4
 have ad:D.label (P.CG 4)=d.AF (D.label (P.CG 2)):=Prod.ext P.Hq (cn (fun x:d.CZ=>x.2) (h4.symm.trans h1.symm))
 exact {
  CG:=P.CG
  CR:=P.CR
  CJ:=P.CJ
  JS:=P.JS
  Vk:=P.Vk
  JQ:=fun h=>P.JQ (cn Prod.fst h)
  JP:=fun h=>P.JP (cn Prod.fst h)
  J2:=Yv
  Hq:=ad }
lemma H3 {D:Ab d.AF d.Ax d.Bg w} (h:IE D.CY):IE D.Gc.CY:=⟨fun P=>h.false P.lift⟩
end A5.Ab
namespace A5.AM
variable {q r:ℕ} [Fa q.Prime] (d:AM q r) (hr:0 < r)
variable {w:Li (d.Ak hr).Bv}
lemma JD (hf:B7 (d.Ak hr).AF (d.Ak hr).Ax (d.Ak hr).Bg w):∃ D:Ab (d.Ak hr).AF (d.Ak hr).Ax (d.Ak hr).Bg w,D.BY≤19*w.length:=by
 classical
 by_cases hw:w=[]
 ·subst w
  refine ⟨Ab.empty,?_⟩
  unfold Ab.BY;apply (cu _).trans;change 0≤_;exact Nat.zero_le _
 ·obtain ⟨D,hD⟩:=Ab.NT hf
  have hn:D.A4≠[] :=by intro he;apply hw;rw [← D.Am,he,List.map_nil]
  obtain ⟨b,hb⟩:=lx D.A4 hn
  have hbound:=d.JV hr D.Gc b hb
   (Ab.H3 hD)
  rw [Ab.NJ,Lh] at hbound
  exact ⟨D,by omega⟩
end A5.AM
end OAI
end
section
namespace OAI
namespace A5
open Equiv AA
structure B1 {E V:Type} (flip:E→ E) (A6:E→ V)
  (face:E→ E→ E→ Prop) where
 Aq:Type
 [dartFintype:Fn Aq]
 reverse:Ei Aq
 A3:Ei Aq
 Aa:Iv reverse
 Ay:∀ a,reverse a≠a
 label:Aq→ E
 Au:∀ a,label (reverse a)=flip (label a)
 color_next:∀ a,A6 (label ((reverse*A3) a))=A6 (label a)
 Bj:An reverse A3
 triangular:∀ a,(A3^3) a=a∧A3 a≠a ∧
  face (label a) (label (A3 a)) (label ((A3^2) a))
instance {E V:Type} {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop} (F:B1 flip A6 face):Fn F.Aq:=F.dartFintype
namespace B1
open scoped Classical
variable {E V:Type} {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop}
variable (D:B1 flip A6 face)
structure CY where
 CG:Fi 6 ↪ D.Aq
 CR:∀ j,D.A3 (CG j)=CG (AO j)
 CJ:D.reverse (CG 0)=CG 3
 JQ:A6 (D.label (CG 1))≠A6 (D.label (CG 0))
 JP:A6 (D.label (CG 2))≠A6 (D.label (CG 1))
 J2:D.label (CG 5)=flip (D.label (CG 1))
 Hq:D.label (CG 4)=flip (D.label (CG 2))
lemma G2 (a:D.Aq) (hf:∀ a b c,face a b c→ A6 a≠A6 b∧A6 b≠A6 c∧A6 c≠A6 a):¬ D.A3.SameCycle a (D.reverse a):=by
 obtain ⟨hp,hn,H9⟩:=D.triangular a;obtain ⟨VT,Xz,iS⟩:=hf _ _ _ H9;intro h
 have hm:D.reverse a∈DK D.A3 a:=(Dw _ _ _).mpr h
 rw [EO D.A3 a (by omega:0<3) hp] at hm
 obtain ⟨i,_,hi⟩:=mg.mp hm;fin_cases i
 ·exact D.Ay a hi.symm
 ·have h:=D.color_next ((D.A3^2) a)
  have h3:D.A3 ((D.A3^2) a)=a:=by simpa only [po,Eu] using hp
  simp only [Eu,h3,← hi] at h;exact Xz h
 ·have h:=D.color_next (D.A3 a)
  have hr:D.reverse ((D.A3^2) a)=a:=by rw [hi,D.Aa]
  change A6 (D.label (D.reverse ((D.A3^2) a)))=A6 (D.label (D.A3 a)) at h;rw [hr] at h;exact VT h
lemma EF (hf:∀ a b c,face a b c→ A6 a≠A6 b∧A6 b≠A6 c∧A6 c≠A6 a) (EU:∀ e,flip (flip e)=e) (Ng:∀ a b c,face a b c→ face (flip a) (flip c) (flip b)) (Nd:∀ a b c c',face a b c→ face a b c'→ c=c') (x:D.Aq) (Z2:D.label x=D.label ((D.reverse*D.A3) ((D.reverse*D.A3) x))):No D.CY:=by
 let a:=D.A3 x
 let b:=D.reverse a
 obtain ⟨hp,DU,UK⟩:=D.triangular a;obtain ⟨hp',hne',Xx⟩:=D.triangular b
 have ib:=(D.triangular x).1
 have bw:(D.A3^2) a=x :=by change (D.A3^2) (D.A3 x)=x;simpa only [ps,Eu] using ib
 have ad:D.label (D.A3 b)=flip (D.label ((D.A3^2) a)):=by
  have he:D.label x=flip (D.label (D.A3 b)):=Z2.trans (D.Au (D.A3 b))
  rw [bw,he,EU]
 have Yv:D.label ((D.A3^2) b)=flip (D.label (D.A3 a)) :=by apply Nd (D.label b) (D.label (D.A3 b)) _ _ Xx;rw [ad];change face (D.label (D.reverse a)) (flip (D.label ((D.A3^2) a))) (flip (D.label (D.A3 a)));rw [D.Au];exact Ng _ _ _ UK
 have hab:¬ D.A3.SameCycle a b:=D.G2 a hf
 let e:=FZ D.A3 a b hp DU hp' hne' hab
 obtain ⟨em,ZY,ce,iK,iJ,iI⟩:=FN D.A3 a b hp DU hp' hne' hab
 have YT:∀ j,D.A3 (e j)=e (AO j):=by
  have h3:D.A3 ((D.A3^2) a)=a:=by simpa only [po,Eu] using hp
  have h3':D.A3 ((D.A3^2) b)=b:=by simpa only [po,Eu] using hp'
  intro j;fin_cases j <;> first | rfl | exact h3 | exact h3'
 obtain ⟨VT,Xz,_⟩:=hf _ _ _ UK
 refine ⟨{
  CG:=e
  CR:=YT
  CJ:=by rw [em,iK]
  JQ:=by rw [ZY,em];exact VT.symm
  JP:=by rw [ce,ZY];exact Xz.symm
  J2:=by rw [iI,ZY];exact Yv
  Hq:=by rw [iJ,ce];exact ad }⟩
lemma G3 (hf:∀ a b c,face a b c→ A6 a≠A6 b∧A6 b≠A6 c∧A6 c≠A6 a) (EU:∀ e,flip (flip e)=e) (Ng:∀ a b c,face a b c→ face (flip a) (flip c) (flip b)) (Nd:∀ a b c c',face a b c→ face a b c'→ c=c') (hD:IE D.CY) (x:D.Aq):D.label x≠D.label ((D.reverse*D.A3) ((D.reverse*D.A3) x)):=by
 intro h;obtain ⟨P⟩:=D.EF hf EU Ng Nd x h;exact hD.false P
abbrev Ar:Ei D.Aq:=D.reverse*D.A3
def YI (q:V→ Fi 3):B5 D.Ar→ Fi 3:=Tt D.Ar (fun a=>q (A6 (D.label a)))
  (fun a=>cn q (D.color_next a))
lemma We (q:V→ Fi 3) (a:D.Aq):D.YI q (cl D.Ar a)=q (A6 (D.label a)):=U3 _ _ _ _
def HG (q:V→ Fi 3) (v:B5 D.Ar):ℝ :=
 AX.weight (D.YI q v)*Ft {a:D.Aq // cl D.Ar a=v}
lemma Xg (q:V ≃ Fi 3) (hf:∀ a b c,face a b c→ A6 a≠A6 b∧A6 b≠A6 c∧A6 c≠A6 a):∑ v,D.HG q v=5*Ft (B5 D.A3):=by
 have dK (c:B5 D.A3) :
   (∑ a:{a:D.Aq // cl D.A3 a=c},
    AX.weight (q (A6 (D.label a))))=5:=by
  obtain ⟨a,rfl⟩:=BL D.A3 c;obtain ⟨hp,hn,H9⟩:=D.triangular a;obtain ⟨hab,VR,Xy⟩:=hf _ _ _ H9
  have hb:=ID D.A3 a (fun a=>q (A6 (D.label a))) hp hn
   (fun h=>hab (q.injective h)) (fun h=>VR (q.injective h))
   (fun h=>Xy (q.injective h))
  have he:=(Eo _ hb).sum_comp AX.weight
  have he':(∑ x:{x:D.Aq // cl D.A3 x=cl D.A3 a},
    AX.weight (q (A6 (D.label x))))=∑ i,AX.weight i:=he
  rw [he'];norm_num [Fc,AX.weight]
 have hv:∑ v,D.HG q v=∑ a:D.Aq,AX.weight (q (A6 (D.label a))):=by
  have he:=(Eg (cl D.Ar)).sum_comp
   (fun a=>AX.weight (q (A6 (D.label a))))
  simp only [Fg,EE] at he;rw [← he];apply su rf;intro v _
  have lB (a:{a:D.Aq // cl D.Ar a=v}) :
    q (A6 (D.label a))=D.YI q v:=by
   rw [← D.We q a,a.property]
  simp only [lB,sn,cd,nm,HG,mc]
 rw [hv]
 have he:=(Eg (cl D.A3)).sum_comp
  (fun a=>AX.weight (q (A6 (D.label a))))
 simp only [Fg,EE] at he;rw [← he];simp only [dK,sn,cd,nm,mc]
lemma Rc (q:V→ Fi 3) (L:Sm E) (Ju:∀ a b c,face a b c→ L.Adj a (flip b)) (Gz:∀ a,D.label a≠D.label (D.Ar (D.Ar a))) (QS:∀ a (p:L.Walk a a),0 < p.length→ B0 p→ 10 ≤ AX.weight (q (A6 a))*p.length) (v:B5 D.Ar):10 ≤ D.HG q v:=by
 obtain ⟨a,rfl⟩:=BL D.Ar v
 let n:=(DK D.Ar a).card
 let seq:=fun i:ℕ=>D.label ((D.Ar^i) a)
 have hn:0 < n :=by change 0<(DK D.Ar a).card;rw [XV];exact WM _ _
 have BU (b:D.Aq):L.Adj (D.label b) (D.label (D.Ar b)) :=by change L.Adj (D.label b) (D.label (D.reverse (D.A3 b)));rw [D.Au];exact Ju _ _ _ (D.triangular b).2.2
 have hs (i:ℕ) (_hi:i < n):L.Adj (seq i) (seq (i+1)) :=by simpa only [seq,po,Eu] using BU ((D.Ar^i) a)
 have j3 (i:ℕ) (_hi:i+2 ≤ n):seq i≠seq (i+2):=by
  simpa only [seq,show i+2=(i+1)+1 by omega,po,Eu] using
   Gz ((D.Ar^i) a)
 have Tw:seq n=D.label a:=cn D.label (Kk D.Ar a)
 let p:=(SequenceWalk.walk L seq n hs).copy (show seq 0=D.label a from rf) Tw
 have hlen:p.length=n:=(Sl _ _ _).trans
  (SequenceWalk.HH L seq n hs)
 have hp:B0 p:=by
  intro i hi;simpa only [p,Sk] using
   SequenceWalk.JR L seq n hs j3 i
    (by simpa only [p,Sl] using hi)
 have h:=QS (D.label a) p (by rw [hlen];exact hn) hp
 simpa only [HG,We,Hz,hlen,n] using h
lemma Tf (q:V ≃ Fi 3) (hf:∀ a b c,face a b c→ A6 a≠A6 b∧A6 b≠A6 c∧A6 c≠A6 a) (YC:∀ v,10 ≤ D.HG q v):IE D.Aq:=by
 have hs:=D.Xg q hf
 have hsum:=sm (s:=ui) (fun v _=>YC v)
 simp only [sn,cd,nm] at hsum;rw [hs] at hsum
 have hr:=WN D.reverse 2
  (Yw D.reverse D.Aa D.Ay)
 have jJ:=WN D.A3 3
  (fun a=>GH D.A3 a (D.triangular a).1 (D.triangular a).2.1)
 have he:=D.Bj
 simp only [An,A8,cr] at he
 have hzero:Ft (Qu (A1 D.reverse D.A3))=0:=by
  have hs':2*Ft (B5 D.Ar) ≤ Ft (B5 D.A3):=by
   have:(2:ℝ)*Ft (B5 D.Ar) ≤ Ft (B5 D.A3) :=by linarith
   exact_mod_cast this
  change 2*Ft (B5 (D.reverse*D.A3)) ≤ Ft (B5 D.A3) at hs';unfold Ae at he;rw [cr] at he;omega
 exact ⟨fun a=>(Fintype.card_pos_iff.mpr ⟨Qo _ a⟩).ne' hzero⟩
end B1
end A5
namespace A5.AM
open Equiv AA
variable {q r:ℕ} [Fa q.Prime] (d:AM q r) (hr:0 < r)
lemma M8 (D:B1 (d.Ak hr).AJ (d.Ak hr).AH (d.Ak hr).Ao) (hD:IE D.CY):IE D.Aq:=by
 let L:=(d.EX hr).comap (d.Bz hr)
 apply D.Tf (d.Ak hr).Je
  (fun _ _ _=>Al.Ao.RH _)
 apply D.Rc (d.Ak hr).Je L
  (fun _ _ _ h=>d.NS hr h)
  (D.G3 (fun _ _ _=>Al.Ao.RH _) (d.Ak hr).NY (fun _ _ _=>Al.Ao.mirror _) (fun _ _ _ _=>Al.Ao.Ow _) hD)
 intro a p hn hp
 let f:L →g d.EX hr:=SimpleGraph.Hom.comap (d.Bz hr) (d.EX hr)
 have h:=d.Kp hr _ (p.map f)
  (by simpa only [SG] using hn)
  (hp.map f (fun _ _ _ _ _ h=>d.HK hr h))
 simp only [SG] at h;change 12 ≤ AX.weight (d.FS hr (d.Bz hr a))*p.length at h;rw [d.JI hr] at h;linarith
end A5.AM
namespace A5.B1
open Equiv AA
open scoped Classical
variable {E V M:Type} [Ad M]
variable {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop}
def RS (D:B1 flip A6 face) (F:E→ E→ E→ M):M:=∑ a,F (D.label a) (D.label (D.A3 a)) (D.label ((D.A3^2) a))
lemma CY.delete {D:B1 flip A6 face} (P:D.CY) (F:E→ E→ E→ M) (PZ:∀ a b c,face a b c→ F b c a=F a b c) (QL:∀ a b c,face a b c→ F (flip a) (flip c) (flip b)=-F a b c):∃ D':B1 flip A6 face,Ft D'.Aq < Ft D.Aq∧D'.RS F=D.RS F:=by
 let e:=P.CG
 have co:A6 (D.label (e 1))=A6 (D.label (e 4)):=by
  have h:=D.color_next (P.CG 1)
  simp only [Eu,P.CR,MB,D.Au] at h;exact h.symm.trans (cn A6 P.Hq.symm)
 obtain ⟨r',hi',hn',hp',hc',he',heq,_⟩:=OM D.reverse D.A3 D.Aa D.Ay
   (A6 ∘ D.label) D.color_next e P.CR P.CJ
   P.JQ P.JP co D.Bj
 have hl₁:∀ z,D.label (BX D.reverse (e 1) (e 5) z)=flip (D.label z):=Dh D.reverse D.label flip D.Au
   ((D.Au (e 1)).trans P.J2.symm)
 have hl':∀ z,D.label (r' z)=flip (D.label z) :=by rw [heq];exact Dh _ D.label flip hl₁ ((hl₁ (e 2)).trans P.Hq.symm)
 let hr:∀ a,(r' a∉ra e)↔(a∉ra e) :=
  fun a=>nt (Hs r' AN e he' a)
 let hf:∀ a,(D.A3 a∉ra e)↔(a∉ra e) :=
  fun a=>nt (Hs D.A3 AO e P.CR a)
 let D':B1 flip A6 face:={
  Aq:={a:D.Aq // a∉ra e}
  reverse:=r'.subtypePerm hr
  A3:=D.A3.subtypePerm hf
  Aa:=fun a=>Su (hi' a.val)
  Ay:=fun a h=>hn' a.val (cn Sb h)
  label:=D.label ∘ Sb
  Au:=fun a=>hl' a.val
  color_next:=fun a=>hc' a.val
  Bj:=by
   simpa only [An,← cr] using
    hp'.restrict (fun a=>a∉ra e) hr hf
  triangular:=fun a=>⟨Su (D.triangular a.val).1,
   fun h=>(D.triangular a.val).2.1 (cn Sb h),(D.triangular a.val).2.2⟩ }
 refine ⟨D',?_,?_⟩
 ·exact Fintype.card_subtype_lt (x:=e 0) (not_not.mpr ⟨0,rf⟩)
 let f:D.Aq→ M:=fun a=>F (D.label a) (D.label (D.A3 a)) (D.label ((D.A3^2) a))
 have Oz (a:D.Aq):f (D.A3 a)=f a:=by
  have h3':(D.A3^2) (D.A3 a)=a :=by simpa only [ps,Eu] using (D.triangular a).1
  change F (D.label (D.A3 a)) (D.label ((D.A3^2) a))
   (D.label ((D.A3^2) (D.A3 a)))=_
  rw [h3'];exact PZ _ _ _ (D.triangular a).2.2
 have Tn (j:Fi 6):f (e (AO j))=f (e j) :=by rw [← P.CR];exact Oz _
 have X8 (j:Fi 6):D.A3 (e j)=e (AO j):=P.CR j
 have jt:D.label (e 4)=flip (D.label (e 2)):=P.Hq
 have js:D.label (e 5)=flip (D.label (e 1)):=P.J2
 have eV:f (e 3)=- f (e 0):=by
  have hz:D.label (e 3)=flip (D.label (e 0)) :=by rw [← P.CJ,D.Au]
  have hs (j:Fi 6):(D.A3^2) (e j)=e (AO (AO j)) :=by simp only [pw,Eu,X8]
  simp only [f,X8,hs,NX,MB,PY,Os];rw [hz,jt,js]
  exact QL _ _ _ (by simpa only [X8,hs,NX,MB] using (D.triangular (e 0)).2.2)
 have j0:∑ j:Fi 6,f (e j)=0:=by
  have h1:=Tn 0
  have h2:=Tn 1
  have h4:=Tn 3
  have h5:=Tn 4
  simp only [NX,MB,PY,Os] at h1 h2 h4 h5;simp only [Fc,Fin.succ_zero_eq_one];change f (e 0)+(f (e 1)+(f (e 2)+(f (e 3)+(f (e 4)+(f (e 5)+0)))))=0;rw [h2,h1,h5,h4,eV]
  abel
 have X1:∑ a:{a:D.Aq // a∈ra e},f a=0:=by
  have h:=(Equiv.ofInjective e e.injective).sum_comp (fun a=>f a.val)
  exact h.symm.trans j0
 have Ja:(∑ a:{a:D.Aq // a∈ra e},f a.val) +
   (∑ a:{a:D.Aq // a∉ra e},f a.val)=∑ a,f a:=by
  simpa only [fm,eC,ey] using
   (EC (fun a=>a∈ra e)).sum_comp f
 rw [X1,ze] at Ja;exact Ja
lemma Rt (Nb:∀ D:B1 flip A6 face,IE D.CY→ IE D.Aq) (F:E→ E→ E→ M) (PZ:∀ a b c,face a b c→ F b c a=F a b c) (QL:∀ a b c,face a b c→ F (flip a) (flip c) (flip b)=-F a b c) (D:B1 flip A6 face):D.RS F=0:=by
 generalize hn:Ft D.Aq=n
 induction n using sg generalizing D with
 | h n ih =>
  by_cases hd:No D.CY
  ·obtain ⟨P⟩:=hd
   obtain ⟨D',LE,he⟩:=P.delete F PZ QL;rw [← he];exact ih (Ft D'.Aq) (hn ▸ LE) D' rf
  ·have:IE D.Aq:=Nb D (not_nonempty_iff.mp hd)
   exact s5 (fun b _=>isEmptyElim b)
end A5.B1
namespace A5.B1
open Equiv AA
variable {I B:Type} {r:ℕ} {d:Al I B r}
def Gc (D:B1 d.AF d.Ax d.Bg):B1 d.AJ d.AH d.Ao where
 Aq:=D.Aq
 reverse:=D.reverse
 A3:=D.A3
 Aa:=D.Aa
 Ay:=D.Ay
 label a:=(D.label a).1
 Au a:=cn Prod.fst (D.Au a)
 color_next a:=cn Prod.fst (D.color_next a)
 Bj:=D.Bj
 triangular a:=let ht:=D.triangular a;⟨ht.1,ht.2.1,ht.2.2.1⟩
def CY.lift {D:B1 d.AF d.Ax d.Bg} (P:D.Gc.CY):D.CY:=by
 have hn (j):D.A3 (P.CG j)=P.CG (AO j):=P.CR j
 have hc (j):d.Ax (d.AF (D.label (P.CG (AO j))))=d.Ax (D.label (P.CG j)):=by
  have hh:=D.color_next (P.CG j)
  change d.Ax (D.label (D.reverse (D.A3 (P.CG j))))=d.Ax (D.label (P.CG j)) at hh;exact (cn d.Ax (D.Au (P.CG (AO j)))).symm.trans
   (by simpa only [hn] using hh)
 have Q0:D.label (P.CG 3)=d.AF (D.label (P.CG 0)) :=by rw [← P.CJ];exact D.Au _
 have h0:=hc 0
 have h5:=hc 5
 simp only [NX] at h0;simp only [QJ,Q0,d.Ot] at h5
 have Yv:D.label (P.CG 5)=d.AF (D.label (P.CG 1)):=Prod.ext P.J2 (cn (fun x:d.CZ=>x.2) (h5.symm.trans h0.symm))
 have h1:=hc 1
 have h4:=hc 4
 simp only [MB] at h1;simp only [Os,Yv,d.Ot] at h4
 have ad:D.label (P.CG 4)=d.AF (D.label (P.CG 2)):=Prod.ext P.Hq (cn (fun x:d.CZ=>x.2) (h4.symm.trans h1.symm))
 exact {
  CG:=P.CG
  CR:=P.CR
  CJ:=P.CJ
  JQ:=fun h=>P.JQ (cn Prod.fst h)
  JP:=fun h=>P.JP (cn Prod.fst h)
  J2:=Yv
  Hq:=ad }
lemma H3 {D:B1 d.AF d.Ax d.Bg} (h:IE D.CY):IE D.Gc.CY:=⟨fun P=>h.false P.lift⟩
end A5.B1
namespace A5.AM
variable {q r:ℕ} [Fa q.Prime] (d:AM q r) (hr:0 < r)
lemma Rx (D:B1 (d.Ak hr).AF (d.Ak hr).Ax (d.Ak hr).Bg) (hD:IE D.CY):IE D.Aq:=d.M8 hr D.Gc (B1.H3 hD)
end A5.AM
end OAI
end
section
namespace OAI
namespace A5
open Equiv AA
structure AK {E V:Type} (flip:E→ E) (A6:E→ V)
  (face:E→ E→ E→ Prop) (w:Li E) where
 Aq:Type
 [dartFintype:Fn Aq]
 reverse:Ei Aq
 A3:Ei Aq
 Aa:Iv reverse
 Ay:∀ a,reverse a≠a
 label:Aq→ E
 Au:∀ a,label (reverse a)=flip (label a)
 color_next:∀ a,A6 (label ((reverse*A3) a))=A6 (label a)
 Bj:An reverse A3
 A4:Li Aq
 Ac:AI A3 A4
 Am:A4.map label=w
 cells:∀ a,a∉A4 →
  ((A3^3) a=a∧A3 a≠a∧face (label a) (label (A3 a)) (label ((A3^2) a))) ∨
   (A3 a=reverse a∧(A3^2) a=a)
instance {E V:Type} {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop} {w:Li E} (F:AK flip A6 face w):Fn F.Aq:=F.dartFintype
lemma AI.RY {A B:Type*} {f:Ei A} {g:Ei B} {l:Li B} {e:B→ A} (he:Ij e) (hg:∀ b,e (g b)=f (e b)) (h:AI f (l.map e)):AI g l:=by
 classical
 refine ⟨h.1.of_map _,?_⟩
 intro b hb;apply he;rw [hg,h.2 _ (Lm.mpr ⟨b,hb,rf⟩)];exact Dc ⟨e,he⟩ l b
namespace Ab
open scoped Classical
variable {E V:Type} {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop}
abbrev full {w:Li E} (D:Ab flip A6 face w):AK flip A6 face w where
 Aq:=D.Ck
 reverse:=D.C5
 A3:=D.C7
 Aa:=D.EG
 Ay:=D.IW
 label a:=D.label a.val
 Au a:=D.Au a.val
 color_next a:=D.color_next a.val
 Bj:=D.PX
 A4:=D.A4.pmap (fun a h=>⟨a,D.Um h⟩) (fun _ h=>h)
 Ac:=by
  apply AI.RY (f:=D.A3) Sy (fun _=>rf)
  simpa only [Lb,LU,List.map_id_fun',id_eq] using D.Ac
 Am:=by simpa only [Lb,LU] using D.Am
 cells:=by
  intro a ha
  have hn:a.val∉D.A4:=by
   intro h
   apply ha
   exact List.mem_pmap.mpr ⟨a.val,h,rf⟩
  have ht:=D.triangular a.val a.property hn
  exact On ⟨Su ht.1,fun he=>ht.2.1 (cn Sb he),ht.2.2⟩
end Ab
namespace AK
open scoped Classical
variable {E V M:Type} [Ad M]
variable {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop}
variable {w:Li E} (D:AK flip A6 face w)
def IB (a:D.Aq):Prop:=D.A3 a=D.reverse a∧(D.A3^2) a=a
lemma PW (a:D.Aq):D.IB (D.reverse a)↔D.IB a:=by
 have step (a:D.Aq) (h:D.IB a):D.IB (D.reverse a):=by
  have Oq:D.A3 (D.reverse a)=a :=by rw [← h.1];exact h.2
  exact ⟨Oq.trans (D.Aa a).symm,by
   simp only [pw,Eu,Oq,h.1]⟩
 exact ⟨fun h=>D.Aa a ▸ step _ h,step _⟩
lemma Xt (a:D.Aq):D.IB (D.A3 a)↔D.IB a:=by
 constructor
 ·intro h
  have Oq:D.A3 a=D.reverse a:=by
   have h2:D.A3 (D.A3 a)=a:=D.A3.injective h.2
   have hh:D.reverse (D.A3 a)=a:=h.1.symm.trans h2
   exact (D.Aa (D.A3 a)).symm.trans (cn D.reverse hh)
  exact ⟨Oq,D.A3.injective h.2⟩
 ·intro h
  rw [h.1];exact (D.PW a).mpr h
def trace (F:E→ E→ E→ M):M:=∑ a,if a∈D.A4 then 0 else
  F (D.label a) (D.label (D.A3 a)) (D.label ((D.A3^2) a))
abbrev rotate (n:ℕ):AK flip A6 face (w.rotate n) where
 Aq:=D.Aq
 reverse:=D.reverse
 A3:=D.A3
 Aa:=D.Aa
 Ay:=D.Ay
 label:=D.label
 Au:=D.Au
 color_next:=D.color_next
 Bj:=D.Bj
 A4:=D.A4.rotate n
 Ac:=D.Ac.rotate n
 Am:=by rw [ay,D.Am]
 cells:=by intro a ha;exact D.cells a (by simpa only [L0] using ha)
lemma VI (n:ℕ) (F:E→ E→ E→ M):(D.rotate n).trace F=D.trace F :=by unfold trace;dsimp only [rotate];simp only [L0]
abbrev mirror (EU:Iv flip) (H9:∀ a b c,face a b c→ face (flip a) (flip c) (flip b)):AK flip A6 face (w.reverse.map flip) where
 Aq:=D.Aq
 reverse:=D.reverse
 A3:=D.A3⁻¹
 Aa:=D.Aa
 Ay:=D.Ay
 label:=flip ∘ D.label
 Au:=by intro a;simp only [cp,D.Au]
 color_next:=by
  intro a
  simp only [cp,Eu,D.Au]
  rw [EU]
  have h:=D.color_next (D.A3⁻¹ a)
  simpa only [Eu,Tu,D.Au] using h.symm
 Bj:=D.Bj.inv_right D.Aa
 A4:=D.A4.reverse
 Ac:=D.Ac.reverse
 Am:=by rw [← la,lv,D.Am]
 cells:=by
  intro a hn
  rcases D.cells a (by simpa only [Lv] using hn) with ht | hb
  ·have he:=Jy D.A3 ht.1
   refine On ⟨he.2.2,?_,?_⟩
   ·intro h
    apply ht.2.1
    have hh:=cn D.A3 h
    simpa only [Tu] using hh.symm
   ·simp only [cp,he.1,he.2.1]
    exact H9 _ _ _ ht.2.2
  ·have he:D.A3⁻¹ a=D.A3 a:=by
    apply D.A3.injective
    simpa only [Tu,pw,Eu] using hb.2.symm
   refine Oi ⟨he.trans hb.1,?_⟩
   rw [pw,Eu,he]
   exact D.A3.symm_apply_apply a
lemma VJ (EU:Iv flip) (H9:∀ a b c,face a b c→ face (flip a) (flip c) (flip b)) (F:E→ E→ E→ M) (QL:∀ a b c,face a b c→ F (flip a) (flip c) (flip b)=-F a b c) (HQ:∀ a b,F a b a=0):(D.mirror EU H9).trace F=- D.trace F:=by
 rw [trace,trace,← sN];apply su rf;intro a _;dsimp only [mirror,cp]
 by_cases ha:a∈D.A4
 ·simp only [Lv,ha,iu,ng]
 simp only [Lv,ha,ia]
 rcases D.cells a ha with ht | hb
 ·have he:=Jy D.A3 ht.1
  rw [he.1,he.2.1];exact QL _ _ _ ht.2.2
 ·have he:((D.A3⁻¹)^2) a=a:=by
   rw [inv_pow];apply (D.A3^2).injective;simpa only [Tu,pw,Eu] using hb.2.symm
  rw [he,hb.2,HQ,HQ,ng]
end AK
end A5
namespace A5.AK
open Equiv AA
open scoped Classical
variable {E V M:Type} [Ad M]
variable {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop}
lemma OE (Nb:∀ D:B1 flip A6 face,IE D.CY→ IE D.Aq) (F:E→ E→ E→ M) (PZ:∀ a b c,face a b c→ F b c a=F a b c) (QL:∀ a b c,face a b c→ F (flip a) (flip c) (flip b)=-F a b c) (HQ:∀ a b,F a b a=0) (D:AK flip A6 face []):D.trace F=0:=by
 have hb:D.A4=[]:=LY.mp D.Am
 let hr:∀ a,¬D.IB (D.reverse a)↔¬D.IB a:=fun a=>nt (D.PW a)
 let hf:∀ a,¬D.IB (D.A3 a)↔¬D.IB a:=fun a=>nt (D.Xt a)
 let S:B1 flip A6 face:={
  Aq:={a:D.Aq // ¬D.IB a}
  reverse:=D.reverse.subtypePerm hr
  A3:=D.A3.subtypePerm hf
  Aa:=fun a=>Su (D.Aa a.val)
  Ay:=fun a h=>D.Ay a.val (cn Sb h)
  label:=D.label ∘ Sb
  Au:=fun a=>D.Au a.val
  color_next:=fun a=>D.color_next a.val
  Bj:=by
   simpa only [An,← cr] using
    D.Bj.restrict (fun a=>¬D.IB a) hr hf
  triangular:=by
   intro a
   have ht:=(D.cells a.val (by simp [hb])).resolve_right a.property
   exact ⟨Su ht.1,fun h=>ht.2.1 (cn Sb h),ht.2.2⟩ }
 have hz:=B1.Rt Nb F PZ QL S
 let f:D.Aq→ M:=fun a=>F (D.label a) (D.label (D.A3 a)) (D.label ((D.A3^2) a))
 have Ja:=(EC D.IB).sum_comp f
 have hsum:(∑ a:{a:D.Aq // D.IB a},f a.val) +
   (∑ a:{a:D.Aq // ¬D.IB a},f a.val)=∑ a,f a:=by
  simpa only [fm,eC,ey] using Ja
 have fh:(∑ a:{a:D.Aq // D.IB a},f a.val)=0 :=by apply s5;intro a _;dsimp only [f];rw [a.property.2,HQ]
 have Uu:(∑ a:{a:D.Aq // ¬D.IB a},f a.val)=0:=hz
 rw [fh,Uu,ze] at hsum;simpa only [trace,hb,LI,ia] using hsum.symm
end A5.AK
namespace A5.AK
open Equiv AA
open scoped Classical
variable {E V M:Type} [Ad M]
variable {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop}
omit [Ad M] in
lemma Tk {w:Li E} (D:AK flip A6 face w) {a b:D.Aq} (ha:D.IB a) (h:A1 D.reverse D.A3 a b):b=a∨b=D.reverse a:=by
 have hn:D.A3 (D.reverse a)=a:=by rw [← ha.1];exact ha.2
 exact (DC D.reverse D.A3 (fun z=>z=a∨z=D.reverse a) (Dq D.reverse rf (D.Aa a)) (Dq D.A3 ha.1 hn) h).mp (On rf)
lemma fold {w:Li E} (D:AK flip A6 face w) (EU:Iv flip) (DU:∀ e,A6 e≠A6 (flip e)) {a b:D.Aq} {l:Li D.Aq} (hb:D.A4=b::a::l) (hl:D.label a=flip (D.label b)) (F:E→ E→ E→ M) (HQ:∀ a b,F a b a=0):∃ D':AK flip A6 face (l.map D.label),D'.trace F=D.trace F:=by
 have hbound:AI D.A3 (b::a::l):=hb ▸ D.Ac
 have hab:a≠b:=fun h=>hbound.1.notMem (by simp [h])
 have iP:D.A3 b=a:=by simpa using hbound.step 0 (by simp)
 obtain ⟨r',f',hi',hn',hp',hl',hc',bW,ZU,UK,Xx,hm,_,heq⟩:=V1 D.reverse D.A3 D.Aa D.Ay D.label flip EU
   A6 DU D.Au D.color_next D.Bj hab iP hl
 have K7:=hbound.Nl
 rw [←heq] at K7
 let D':AK flip A6 face (l.map D.label):={
  Aq:=D.Aq
  reverse:=r'
  A3:=f'
  Aa:=hi'
  Ay:=hn'
  label:=D.label
  Au:=hl'
  color_next:=hc'
  Bj:=hp'
  A4:=l
  Ac:=K7.1
  Am:=rf
  cells:=by
   intro z hz
   by_cases KR:z=a
   ·subst z
    exact Oi ⟨UK.trans bW.symm,by simp only [pw,Eu,UK,Xx]⟩
   by_cases Uj:z=b
   ·subst z
    exact Oi ⟨Xx.trans ZU.symm,by simp only [pw,Eu,UK,Xx]⟩
   have WK:z∉b::a::l:=by simp only [Lc];tauto
   have BU:=K7.2 z WK
   have he (n:ℕ):=WP hbound K7.2 WK n
   rcases D.cells z (by rwa [hb]) with ht | hg
   ·exact On ⟨(he 3).trans ht.1,BU ▸ ht.2.1,by
     simpa only [BU,he 2] using ht.2.2⟩
   ·have kR:r' z=D.reverse z:=by
     apply (D.Tk hg (hm ?_)).resolve_left (hn' z);exact (show EP r' ≤ A1 r' f' from lu)
      (Perm.sameCycle_apply_right.mpr (Ee r' z))
    exact Oi ⟨BU.trans (hg.1.trans kR.symm),(he 2).trans hg.2⟩ }
 refine ⟨D',?_⟩
 unfold trace;apply su rf;intro z _;change (if z∈l then 0 else F (D.label z) (D.label (f' z)) (D.label ((f'^2) z)))=_
 by_cases hz:z∈l
 ·have WK:z∈D.A4:=by rw [hb];simp only [Lc];tauto
  simp only [hz,WK,iu]
 by_cases KR:z=a
 ·subst z
  have WK:a∈D.A4:=by rw [hb];simp
  simp only [hz,WK,ia,iu,pw,Eu,UK,Xx,HQ]
 by_cases Uj:z=b
 ·subst z
  have WK:b∈D.A4:=by rw [hb];simp
  simp only [hz,WK,ia,iu,pw,Eu,UK,Xx,HQ]
 have WK:z∉b::a::l:=by simp only [Lc];tauto
 have hD:z∉D.A4:=by rwa [hb]
 simp only [hz,hD,ia,K7.2 z WK,WP hbound K7.2 WK 2]
end A5.AK
end OAI
end
section
namespace OAI
namespace A5.AK
open Equiv AA
open scoped Classical
variable {E V M:Type} [Ad M]
variable {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop}
lemma wedge {w w':Li E} (D:AK flip A6 face w) (D':AK flip A6 face w') {a:D.Aq} {b:D'.Aq} {l:Li D.Aq} {l':Li D'.Aq} (ha:D.A4=a::l) (hb:D'.A4=b::l') (hc:A6 (flip (D.label a))=A6 (flip (D'.label b))) (F:E→ E→ E→ M):∃ C:AK flip A6 face (w++w'),C.trace F=D.trace F+D'.trace F:=by
 let:De (D.Aq ⊕ D'.Aq):=Cl _
 let r:=D.reverse.sumCongr D'.reverse
 let f:=D.A3.sumCongr D'.A3
 let lab:D.Aq ⊕ D'.Aq→ E:=Sum.elim D.label D'.label
 let g:=Ev (Sum.inl a) (Sum.inr b)*f
 let bd:=(D.A4.map Sum.inl) ++ (D'.A4.map Sum.inr)
 have CW:AI f ((a::l).map Sum.inl):=(ha ▸ D.Ac).conjugate ⟨Sum.inl,Sum.inl_injective⟩ (fun _=>rf)
 have Ci:AI f ((b::l').map Sum.inr):=(hb ▸ D'.Ac).conjugate ⟨Sum.inr,Sum.inr_injective⟩ (fun _=>rf)
 have YE:LD ((a::l).map (@Sum.inl D.Aq D'.Aq))
   ((b::l').map Sum.inr):=by
  intro z hz hz';obtain ⟨x,_,rfl⟩:=Lm.mp hz;obtain ⟨y,_,hy⟩:=Lm.mp hz'
  cases hy
 have ZV:AI g bd :=by dsimp [g,bd];rw [ha,hb];exact CW.join Ci YE
 have YA:¬ A1 r f (Sum.inl a) (Sum.inr b) :=by intro h;exact (DC r f E5 (Va _ _) (Va _ _) h).mp Tr
 have hr:∀ z,lab (r z)=flip (lab z):=by
  intro z;cases z with
  | inl x=>exact D.Au x
  | inr x=>exact D'.Au x
 have WT:∀ z,A6 (lab ((r*f) z))=A6 (lab z):=by
  intro z;cases z with
  | inl x=>exact D.color_next x
  | inr x=>exact D'.color_next x
 have iL:∀ z,A6 (lab ((r*g) z))=A6 (lab z) :=by apply D9 r f (A6 ∘ lab) WT;change A6 (lab (r (Sum.inl a)))=A6 (lab (r (Sum.inr b)));rw [hr,hr];exact hc
 have H8:∀ z,z∉bd→ g z=f z :=by intro z hz;apply CW.Nq Ci z;simpa only [bd,ha,hb,Lo] using hz
 let C:AK flip A6 face (w++w'):={
  Aq:=D.Aq ⊕ D'.Aq
  reverse:=r
  A3:=g
  Aa:=by
   intro z
   cases z with
   | inl x=>exact cn Sum.inl (D.Aa x)
   | inr x=>exact cn Sum.inr (D'.Aa x)
  Ay:=by
   intro z he
   cases z with
   | inl x=>exact D.Ay x (Sum.inl.inj he)
   | inr x=>exact D'.Ay x (Sum.inr.inj he)
  label:=lab
  Au:=hr
  color_next:=iL
  Bj:=(D.Bj.sum D'.Bj).Q4 YA
  A4:=bd
  Ac:=ZV
  Am :=by simp only [bd,La,la];change D.A4.map D.label ++ D'.A4.map D'.label=w++w';rw [D.Am,D'.Am]
  cells:=by
   intro z hn
   have hpow (n:ℕ):(g^n) z=(f^n) z:=by
    symm
    apply WP ZV
    ·intro z hz;exact (H8 z hz).symm
    ·exact hn
   cases z with
   | inl x =>
    have bT:x∉D.A4 :=by intro hx;apply hn;exact LC _ (Lm.mpr ⟨x,hx,rf⟩)
    have he (n:ℕ):(f^n) (Sum.inl x)=Sum.inl ((D.A3^n) x):=(Dp D.A3 f Sum.inl (fun _=>rf) n x).symm
    rcases D.cells x bT with ht | hb
    ·refine On ⟨?_,?_,?_⟩
     ·rw [hpow 3,he 3,ht.1]
     ·rw [H8 _ hn];intro hh;exact ht.2.1 (Sum.inl.inj hh)
     ·rw [H8 _ hn,hpow 2,he 2]
      exact ht.2.2
    ·refine Oi ⟨?_,?_⟩
     ·rw [H8 _ hn];exact cn Sum.inl hb.1
     ·rw [hpow 2,he 2,hb.2]
   | inr x =>
    have bT:x∉D'.A4 :=by intro hx;apply hn;exact LG _ (Lm.mpr ⟨x,hx,rf⟩)
    have he (n:ℕ):(f^n) (Sum.inr x)=Sum.inr ((D'.A3^n) x):=(Dp D'.A3 f Sum.inr (fun _=>rf) n x).symm
    rcases D'.cells x bT with ht | hb
    ·refine On ⟨?_,?_,?_⟩
     ·rw [hpow 3,he 3,ht.1]
     ·rw [H8 _ hn];intro hh;exact ht.2.1 (Sum.inr.inj hh)
     ·rw [H8 _ hn,hpow 2,he 2]
      exact ht.2.2
    ·refine Oi ⟨?_,?_⟩
     ·rw [H8 _ hn];exact cn Sum.inr hb.1
     ·rw [hpow 2,he 2,hb.2] }
 refine ⟨C,?_⟩
 unfold trace;rw [fm];apply cA (·+·)
 ·apply su rf
  intro x _
  have hx:Sum.inl x∈bd↔x∈D.A4 :=by simp only [bd,L2,Lm,Sum.inl.injEq];simp only [Sum.inr_ne_inl,exists_false,and_false,oa,et]
  by_cases bU:x∈D.A4
  ·simp only [C,hx,bU,iu]
  have hn:=nt hx |>.mpr bU
  have hpow (n:ℕ):(g^n) (Sum.inl x)=Sum.inl ((D.A3^n) x):=by
   exact (WP ZV (fun z hz=>(H8 z hz).symm) hn n).symm.trans
    (Dp D.A3 f Sum.inl (fun _=>rf) n x).symm
  simp only [C,hx,bU,ia,hpow 2,H8 _ hn];rfl
 ·apply su rf
  intro x _
  have hx:Sum.inr x∈bd↔x∈D'.A4 :=by simp only [bd,L2,Lm,Sum.inr.injEq];simp only [Sum.inl_ne_inr,exists_false,and_false,false_or,et]
  by_cases bU:x∈D'.A4
  ·simp only [C,hx,bU,iu]
  have hn:=nt hx |>.mpr bU
  have hpow (n:ℕ):(g^n) (Sum.inr x)=Sum.inr ((D'.A3^n) x):=by
   exact (WP ZV (fun z hz=>(H8 z hz).symm) hn n).symm.trans
    (Dp D'.A3 f Sum.inr (fun _=>rf) n x).symm
  simp only [C,hx,bU,ia,hpow 2,H8 _ hn];rfl
end A5.AK
namespace A5.AK
open scoped Classical
variable {E V M:Type} [Ad M]
variable {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop}
abbrev Q2 {w w':Li E} (D:AK flip A6 face w) (h:w=w'):AK flip A6 face w':=h ▸ D
lemma GC {w w':Li E} (D:AK flip A6 face w) (h:w=w') (F:E→ E→ E→ M):(D.Q2 h).trace F=D.trace F :=by subst w';rfl
lemma E8 {u v:Li E} (D:AK flip A6 face (u++v)) (F:E→ E→ E→ M):∃ D':AK flip A6 face (v++u),D'.trace F=D.trace F:=by
 refine ⟨(D.rotate u.length).Q2 (Lq u v),?_⟩
 rw [GC,VI]
lemma TT (hi:Iv flip) (hn:∀ e,A6 e≠A6 (flip e)) {e:E} {w:Li E} (D:AK flip A6 face (e::flip e::w)) (F:E→ E→ E→ M) (HQ:∀ a b,F a b a=0):∃ D':AK flip A6 face w,D'.trace F=D.trace F:=by
 obtain ⟨b,bs,hb,he,iM⟩:=List.map_eq_cons_iff.mp D.Am;obtain ⟨a,l,ha,eQ,hl⟩:=List.map_eq_cons_iff.mp iM
 have hbound:D.A4=b::a::l:=by rw [hb,ha]
 have hab:D.label a=flip (D.label b):=by rw [he,eQ]
 obtain ⟨D',ht⟩:=D.fold hi hn hbound hab F HQ;exact ⟨D'.Q2 hl,(GC D' hl F).trans ht⟩
lemma erase (hi:Iv flip) (hn:∀ e,A6 e≠A6 (flip e)) (u v:Li E) (e:E) (D:AK flip A6 face (u++e::flip e::v)) (F:E→ E→ E→ M) (HQ:∀ a b,F a b a=0):∃ D':AK flip A6 face (u++v),D'.trace F=D.trace F:=by
 obtain ⟨D₁,h₁⟩:=D.E8 F;change AK flip A6 face (e::flip e::(v++u)) at D₁;obtain ⟨D₂,h₂⟩:=D₁.TT hi hn F HQ;obtain ⟨D₃,h₃⟩:=D₂.E8 (u:=v) (v:=u) F;exact ⟨D₃,h₃.trans (h₂.trans h₁)⟩
lemma M6 (hi:Iv flip) (hn:∀ e,A6 e≠A6 (flip e)) (u v p:Li E) (D:AK flip A6 face (u ++ AP flip p ++ p ++ v)) (F:E→ E→ E→ M) (HQ:∀ a b,F a b a=0):∃ D':AK flip A6 face (u++v),D'.trace F=D.trace F:=by
 induction p generalizing u with
 | nil =>
  have he:u ++ AP flip [] ++ [] ++ v=u++v :=by simp only [V7,ln]
  exact ⟨D.Q2 he,GC D he F⟩
 | cons e p ih =>
  have he:u ++ AP flip (e::p) ++ (e::p) ++ v=(u++AP flip p) ++ flip e :: flip (flip e) :: (p++v) :=by simp only [VV,Ld,List.nil_append,List.cons_append,hi e]
  obtain ⟨D₁,h₁⟩:=(D.Q2 he).erase hi hn (u++AP flip p) (p++v) (flip e) F HQ
  have he':(u++AP flip p) ++ (p++v)=u ++ AP flip p ++ p ++ v:=by simp only [Ld]
  obtain ⟨D₂,h₂⟩:=ih u (D₁.Q2 he');exact ⟨D₂,h₂.trans ((GC D₁ he' F).trans (h₁.trans (GC D he F)))⟩
lemma RV (Nb:∀ D:B1 flip A6 face,IE D.CY→ IE D.Aq) (hi:Iv flip) (hn:∀ e,A6 e≠A6 (flip e)) (F:E→ E→ E→ M) (PZ:∀ a b c,face a b c→ F b c a=F a b c) (QL:∀ a b c,face a b c→ F (flip a) (flip c) (flip b)=-F a b c) (HQ:∀ a b,F a b a=0) (w:Li E) (D:AK flip A6 face (AP flip w ++ w)):D.trace F=0:=by
 have he:AP flip w ++ w=[] ++ AP flip w ++ w ++ [] :=by simp only [List.nil_append,ln]
 obtain ⟨D',h⟩:=(D.Q2 he).M6 hi hn [] [] w F HQ;rw [GC] at h;exact h.symm.trans (D'.OE Nb F PZ QL HQ)
lemma bo (Nb:∀ D:B1 flip A6 face,IE D.CY→ IE D.Aq) (hi:Iv flip) (hn:∀ e,A6 e≠A6 (flip e)) (hf:∀ a b c,face a b c→ face (flip a) (flip c) (flip b)) (F:E→ E→ E→ M) (PZ:∀ a b c,face a b c→ F b c a=F a b c) (QL:∀ a b c,face a b c→ F (flip a) (flip c) (flip b)=-F a b c) (HQ:∀ a b,F a b a=0) {x:V} {w:Li E} (hw:AQ flip A6 x x w) (D D':AK flip A6 face w):D.trace F=D'.trace F:=by
 cases w with
 | nil=>rw [OE Nb F PZ QL HQ,OE Nb F PZ QL HQ]
 | cons e es =>
  let B:=D.mirror hi hf
  have DU:AP flip (e::es)≠[] :=by simp only [AP,LY,List.reverse_eq_nil_iff,ne_eq,List.cons_ne_nil,not_false_eq_true]
  obtain ⟨f,fs,he⟩:=List.exists_cons_of_ne_nil DU;obtain ⟨a,l,ha,ew,_⟩:=List.map_eq_cons_iff.mp (B.Am.trans he);obtain ⟨b,l',hb,ev,_⟩:=List.map_eq_cons_iff.mp D'.Am
  have Q0:=hw.reverse hi
  rw [he] at Q0
  obtain ⟨C,hC⟩:=B.wedge D' ha hb (by rw [ew,ev];exact Q0.source.trans hw.source.symm) F
  have hzero:=C.RV Nb hi hn F PZ QL HQ (e::es)
  have hz:B.trace F+D'.trace F=0:=hC.symm.trans hzero
  have hm:B.trace F=-D.trace F:=D.VJ hi hf F QL HQ
  rw [hm] at hz;exact neg_add_eq_zero.mp hz
end A5.AK
namespace A5.AK
open Equiv
open scoped Classical
variable {E V M:Type} [Ad M]
variable {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop}
lemma Np {w:Li E} (D:AK flip A6 face w) (ht:∀ a,a∉D.A4→ (D.A3^3) a=a) (F:E→ E→ E→ M):D.trace (fun a b c=>F b c a)=D.trace F:=by
 let f:D.Aq→ M:=fun a=>if a∈D.A4 then 0 else
  F (D.label a) (D.label (D.A3 a)) (D.label ((D.A3^2) a))
 have hsum:=ec D.A3 f
 rw [trace];change _=∑ a,f a;rw [← hsum];apply su rf;intro a _
 have hm:=D.Ac.mem_iff a
 by_cases ha:a∈D.A4
 ·simp only [f,ha,hm,iu]
 ·have h3:(D.A3^2) (D.A3 a)=a:=by
   simpa only [ps,Eu] using ht a ha
  simp only [f,ha,hm,ia,h3];rw [pw,Eu]
lemma UP {w:Li E} (D:AK flip A6 face w) (F H:E→ E→ E→ M):D.trace (fun a b c=>F a b c+H a b c)=D.trace F+D.trace H :=by unfold trace;rw [← sa];apply su rf;intro a _;split_ifs <;> simp only [ar]
lemma RW {w:Li E} (D:AK flip A6 face w) (ht:∀ a,a∉D.A4→ (D.A3^3) a=a) (F:E→ E→ E→ M):D.trace (fun a b c=>F a b c+F b c a+F c a b)=3 • D.trace F:=by
 rw [UP,UP,Np D ht F]
 have hh:D.trace (fun a b c=>F c a b)=D.trace F:=(D.Np ht (fun a b c=>F b c a)).trans (D.Np ht F)
 rw [hh];simp only [succ_nsmul,zero_nsmul,ze]
end A5.AK
namespace A5.AK
open scoped Classical
variable {E V M N:Type} [Ad M] [Ad N]
variable {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop}
lemma eA {w:Li E} (D:AK flip A6 face w) (F:E→ E→ E→ M) (f:M →+ N):f (D.trace F)=D.trace (fun a b c=>f (F a b c)) :=by unfold trace;rw [map_sum];apply su rf;intro a _;split_ifs <;> simp only [mz]
lemma bS {w:Li E} (D:AK flip A6 face w) {F H:E→ E→ E→ M} (h:∀ a,a∉D.A4→ F (D.label a) (D.label (D.A3 a)) (D.label ((D.A3^2) a))=H (D.label a) (D.label (D.A3 a)) (D.label ((D.A3^2) a))):D.trace F=D.trace H:=by
 unfold trace;apply su rf;intro a _
 split_ifs with ha
 ·rfl
 ·exact h a ha
lemma Xf {w:Li E} (D:AK flip A6 face w) (F:E→ M) (hf:∀ e,F (flip e)=-F e):D.trace (fun a _ _=>F a)=-(w.map F).sum:=by
 let f:D.Aq→ M:=F ∘ D.label
 have hz:∑ a,f a=0:=by
  apply Finset.sum_involution (fun a _=>D.reverse a)
  ·intro a _
   simp only [f,cp,D.Au,hf,add_neg_cancel]
  ·intro a _ _;exact D.Ay a
  ·intro a _;exact me _
  ·intro a _;exact D.Aa a
 have hb:(∑ a,if a∈D.A4 then f a else 0)=(w.map F).sum:=by
  rw [← sv]
  have he:ui.filter (fun a=>a∈D.A4)=D.A4.toFinset:=by ext;simp
  rw [he,List.sum_toFinset _ D.Ac.1];change (D.A4.map (F ∘ D.label)).sum=_;rw [← la,D.Am]
 have Ja:(∑ a,if a∈D.A4 then f a else 0)+D.trace (fun a _ _=>F a)=∑ a,f a :=by rw [trace,← sa];apply su rf;intro a _;split_ifs <;> simp only [ar,ze,f,cp]
 rw [hb,hz] at Ja;apply eq_neg_iff_add_eq_zero.mpr;rw [a7];exact Ja
end A5.AK
namespace A5.Ab
open scoped Classical
variable {E V:Type} {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop}
lemma NQ {w:Li E} (D:Ab flip A6 face w) (a:D.full.Aq) (ha:a∉D.full.A4):(D.full.A3^3) a=a∧D.full.A3 a≠a∧face (D.full.label a) (D.full.label (D.full.A3 a)) (D.full.label ((D.full.A3^2) a)):=by
 have hn:a.val∉D.A4 :=by intro h;apply ha;exact List.mem_pmap.mpr ⟨a.val,h,rf⟩
 have ht:=D.triangular a.val a.property hn
 exact ⟨Su ht.1,fun he=>ht.2.1 (cn Sb he),ht.2.2⟩
end A5.Ab
end OAI
end
section
namespace OAI
namespace A5.Al
open CategoryTheory
variable {I B:Type} {r:ℕ} (d:Al I B r)
def Dm:(a:d.Bc)→ (d.vertex .o ⟶ d.vertex a)
 | .o=>𝟙 _
 | .v=>d.D4
 | .w=>d.E0
private lemma QI {C:Type*} [Groupoid C] {o a b c:C} (A:o ⟶ a) (B:o ⟶ b) (C':o ⟶ c) (f:a ⟶ b) (g:b ⟶ c):(Mu (Ct (A ≫ f ≫ Ca B)):(End o)ᵐᵒᵖ)*Mu (Ct (B ≫ g ≫ Ca C'))=Mu (Ct (A ≫ (f ≫ g) ≫ Ca C')) :=by apply Ml;change ((A ≫ f ≫ Ca B) ≫ (B ≫ g ≫ Ca C'))=_;simp [Co,Cg]
private lemma SI {C:Type*} [Groupoid C] {o a:C} (A:o ⟶ a):(1:(End o)ᵐᵒᵖ)=Mu (Ct (A ≫ (𝟙 a) ≫ Ca A)) :=by apply Ml;change 𝟙 _=A ≫ (𝟙 a) ≫ Ca A;simp
private lemma WA {C:Type*} [Groupoid C] {o a:C} (A:o ⟶ a) (f:a ⟶ a) (h:(A ≫ f ≫ Ca A)=𝟙 o):f=𝟙 a:=by
 have hh:=cn (fun f=>Ca A ≫ f ≫ A) h
 simpa [Cg,Co] using hh
lemma P9 {a c:Qi d.Bc} (f:a ⟶ c):d.BK (d.AY (d.B9 f))=Mu (Ct (d.Dm a ≫ d.Bw.map f.toPath ≫ Ca (d.Dm c))):=by
 change d.Arrow a c ⊕ d.Arrow c a at f
 rcases f with f | f
 ·change d.Arrow a c at f
  cases f with
  | x e=>exact d.WO (.inl e)
  | l e =>
   have h:=d.WO (.inr (.inl e))
   change d.BK (d.edge (.inr (.inl e)))=Mu (Ct ((𝟙 _) ≫ d.SN e ≫ Ca d.D4));simpa only [Category.id_comp,HF] using h
  | rr e =>
   have h:=d.WO (.inr (.inr e))
   change d.BK (d.edge (.inr (.inr e)))=Mu (Ct ((𝟙 _) ≫ d.SM e ≫ Ca d.E0));simpa only [Category.id_comp,HF] using h
 ·change d.Arrow c a at f
  cases f with
  | x e =>
   change d.BK ((d.edge (.inl e))⁻¹)=_;rw [mv,d.WO];apply Ml;change Ca (d.D4 ≫ d.K6 e ≫ Ca d.E0)=d.E0 ≫ Ca (d.K6 e) ≫ Ca d.D4;simp [Cg,Co]
  | l e =>
   change d.BK ((d.edge (.inr (.inl e)))⁻¹)=_;rw [mv,d.WO];apply Ml;change Ca (d.SN e ≫ Ca d.D4)=d.D4 ≫ Ca (d.SN e) ≫ Ca (𝟙 _);simp [Cg]
  | rr e =>
   change d.BK ((d.edge (.inr (.inr e)))⁻¹)=_;rw [mv,d.WO];apply Ml;change Ca (d.SM e ≫ Ca d.E0)=d.E0 ≫ Ca (d.SM e) ≫ Ca (𝟙 _);simp [Cg]
lemma UG {a c:Qi d.Bc} (p:Qv a c):d.BK (d.BG (d.BC p))=Mu (Ct (d.Dm a ≫ d.Bw.map p ≫ Ca (d.Dm c))):=by
 induction p with
 | nil =>
  change 1=Mu (Ct (d.Dm a ≫ d.Bw.map (𝟙 (d.CD a)) ≫ Ca (d.Dm a)));exact (SI (d.Dm a)).trans
   (cn (fun f:d.vertex a ⟶ d.vertex a =>
     Mu (Ct (d.Dm a ≫ f ≫ Ca (d.Dm a))))
    (CT d.Bw (d.CD a)).symm)
 | @cons c e p f ih =>
  change d.BK (d.BG (d.BC p ++ [d.B9 f]))=_;rw [IS,Gj,FV,mo,ma,ih,d.P9];exact (QI (d.Dm a) (d.Dm c) (d.Dm e) _ _).trans
   (cn (fun z:d.vertex a ⟶ d.vertex e =>
     Mu (Ct (d.Dm a ≫ z ≫ Ca (d.Dm e))))
    (Cy d.Bw (show d.CD a ⟶ d.CD c from p) (show d.CD c ⟶ d.CD e from f.toPath)).symm)
lemma O5 {a:Qi d.Bc} (p:Qv a a) (h:d.BG (d.BC p)=1):d.Ej p (𝟙 (d.CD a)):=by
 have hh:=cn d.BK h
 rw [d.UG,mn] at hh
 have hu:=cn MO hh
 change (d.Dm a ≫ d.Bw.map p ≫ Ca (d.Dm a))=𝟙 _ at hu;apply (d.MQ _ _).mp;exact (WA (d.Dm a) _ hu).trans
  (CT d.Bw (d.CD a)).symm
end A5.Al
namespace A5.Al
open CategoryTheory
variable {I B:Type} {r:ℕ} (d:Al I B r)
def Tl (e:d.AL):(show Qi d.Bc from d.AH (d.AJ e)) ⟶ (show Qi d.Bc from d.AH e):=by
 rcases e with ⟨e,s⟩
 rcases e with x | l | rr <;> cases s
 ·exact Sum.inr (Arrow.x x)
 ·exact Sum.inl (Arrow.x x)
 ·exact Sum.inr (Arrow.l l)
 ·exact Sum.inl (Arrow.l l)
 ·exact Sum.inr (Arrow.rr rr)
 ·exact Sum.inl (Arrow.rr rr)
lemma O8 (e:d.AL):d.B9 (d.Tl e)=e:=by
 rcases e with ⟨e,s⟩
 rcases e with x | l | rr <;> cases s <;> rfl
lemma AQ.Xr {a c:d.Bc} {w:Li d.AL} (h:A5.AQ d.AJ d.AH a c w):∃ p:(d.CD a ⟶ d.CD c),d.BC p=w:=by
 induction h with
 | nil a=>exact ⟨𝟙 _,rf⟩
 | cons e h ih =>
  obtain ⟨p,hp⟩:=ih
  refine ⟨(d.Tl e).toPath ≫ p,?_⟩
  exact (d.R8 (d.Tl e).toPath p).trans
   (cA List.append ((d.U6 (d.Tl e)).trans (cn (fun e=>[e]) (d.O8 e))) hp)
lemma IZ {a:d.Bc} {w:Li d.AL} (ht:A5.AQ d.AJ d.AH a a w) (hv:d.BG w=1) (g:d.B3):B7 d.AF d.Ax d.Bg (d.C8 g w) :=by obtain ⟨p,rfl⟩:=AQ.Xr d ht;exact d.Jq (d.O5 p hv) g
end A5.Al
namespace A5.Al
open scoped Classical
variable {I B:Type} {r:ℕ} (d:Al I B r)
lemma AQ.forget {x y:d.CZ} {w:Li d.Bv} (hw:AQ d.AF d.Ax x y w):AQ d.AJ d.AH x.1 y.1 (w.map Prod.fst):=by
 induction hw with
 | nil x=>exact .nil _
 | cons e hw ih=>exact .cons e.1 ih
lemma AQ.VQ {x y:d.CZ} {w:Li d.Bv} (hw:AQ d.AF d.Ax x y w):x.2*d.BG (w.map Prod.fst)=y.2:=by
 induction hw with
 | nil x=>simp [FV]
 | cons e hw ih =>
  change (e.2*(d.AY e.1)⁻¹)*(d.AY e.1*d.BG (_:Li d.AL))=_;simpa only [ml,inv_mul_cancel_left,Ax] using ih
lemma AQ.Wo {x y:d.CZ} {w:Li d.Bv} (hw:AQ d.AF d.Ax x y w):d.C8 x.2 (w.map Prod.fst)=w:=by
 induction hw with
 | nil x=>rfl
 | cons e hw ih =>
  change d.C8 (e.2*(d.AY e.1)⁻¹) (e.1::_)=e::_;simpa only [Hb,ic,Prod.mk.eta,Ax] using cn (e::·) ih
lemma NH {x:d.CZ} {w:Li d.Bv} (hw:AQ d.AF d.Ax x x w):B7 d.AF d.Ax d.Bg w:=by
 have hv:d.BG (w.map Prod.fst)=1:=mh ((AQ.VQ d hw).trans (mo x.2).symm)
 have hf:=d.IZ (AQ.forget d hw) hv x.2
 rwa [AQ.Wo d hw] at hf
end A5.Al
end OAI
end
section
namespace OAI
namespace A5.BD
structure Metric (V:Type) where
 dist:V→ V→ ℕ
 Us:∀ x,dist x x=0
 symm:∀ x y,dist x y=dist y x
 Bn:∀ x y z,dist x z ≤ dist x y+dist y z
variable {V:Type} (M:Metric V)
structure Path (a b:V) where
 length:ℕ
 Ah:ℕ→ V
 zero:Ah 0=a
 Hv:∀ i,length ≤ i→ Ah i=b
 step:∀ i,i < length→ M.dist (Ah i) (Ah (i+1))≤1
namespace Path
variable {M} {a b c:V}
lemma last (p:Path M a b):p.Ah p.length=b:=p.Hv _ lr
def Geodesic (p:Path M a b):Prop:=p.length=M.dist a b
def Mem (p:Path M a b) (x:V):Prop:=∃ i ≤ p.length,p.Ah i=x
lemma K3 (p:Path M a b):p.Mem a:=⟨0,Nat.zero_le _,p.zero⟩
lemma XP (p:Path M a b):p.Mem b:=⟨p.length,lr,p.last⟩
def nil (a:V):Path M a a where
 length:=0
 Ah _:=a
 zero:=rf
 Hv _ _:=rf
 step:=by intro i hi;omega
def append (p:Path M a b) (q:Path M b c):Path M a c where
 length:=p.length+q.length
 Ah i:=if i < p.length then p.Ah i else q.Ah (i-p.length)
 zero:=by
  split_ifs with h
  ·exact p.zero
  ·simpa only [Nat.zero_sub,q.zero] using
    (p.Hv 0 (by omega)).symm.trans p.zero
 Hv i hi :=by rw [ie (by omega),q.Hv _ (by omega)]
 step i hi:=by
  by_cases h:i+1 < p.length
  ·simpa only [ip h,ip (show i < p.length by omega)] using p.step i (by omega)
  ·by_cases h':i < p.length
   ·have he:i+1=p.length:=by omega
    simpa only [ip h',ie h,he,sA,q.zero,p.last,ite_self] using p.step i h'
   ·simpa only [ie h',ie h,show i+1-p.length=(i-p.length)+1 by omega] using
     q.step (i-p.length) (by omega)
lemma length_append (p:Path M a b) (q:Path M b c):(p.append q).length=p.length+q.length:=rf
lemma EQ (p:Path M a b) (q:Path M b c) {i:ℕ} (hi:i ≤ p.length):(p.append q).Ah i=p.Ah i:=by
 change (if i < p.length then _ else _)=_
 split_ifs with h
 ·rfl
 ·have he:i=p.length:=by omega
  simp only [he,sA,q.zero,p.last]
lemma E3 (p:Path M a b) (q:Path M b c) (i:ℕ):(p.append q).Ah (p.length+i)=q.Ah i :=by change (if p.length+i < p.length then _ else _)=_;simp
def reverse (p:Path M a b):Path M b a where
 length:=p.length
 Ah i:=p.Ah (p.length-i)
 zero:=by simpa only [se] using p.last
 Hv i hi:=by simpa only [Nat.sub_eq_zero_of_le hi] using p.zero
 step i hi:=by
  rw [M.symm]
  have he:p.length-i=(p.length-(i+1))+1:=by omega
  rw [he]
  exact p.step _ (by omega)
def sub (p:Path M a b) (i j:ℕ) (hij:i ≤ j) (hj:j ≤ p.length):Path M (p.Ah i) (p.Ah j) where
 length:=j-i
 Ah k:=p.Ah (min (i+k) j)
 zero:=by simp only [ao,mq hij]
 Hv k hk:=by rw [min_eq_right (by omega)]
 step k hk:=by
  rw [mq (show i+k ≤ j by omega),mq (show i+(k+1) ≤ j by omega)]
  simpa only [aa] using p.step (i+k) (by omega)
lemma Hu (p:Path M a b) {i j k:ℕ} (hij:i ≤ j) (hj:j ≤ p.length) (hk:k ≤ j-i):(p.sub i j hij hj).Ah k=p.Ah (i+k):=by
 change p.Ah (min (i+k) j)=_
 rw [mq (by omega)]
lemma mem_reverse_iff (p:Path M a b) (x:V):p.reverse.Mem x↔p.Mem x:=by
 constructor
 ·rintro ⟨i,hi,hx⟩;exact ⟨p.length-i,sb _ _,hx⟩
 ·rintro ⟨i,hi,hx⟩
  exact ⟨p.length-i,sb _ _,by simpa only [reverse,sh hi] using hx⟩
lemma mem_sub (p:Path M a b) {i j:ℕ} (hij:i ≤ j) (hj:j ≤ p.length) {x:V} (hx:(p.sub i j hij hj).Mem x):p.Mem x:=by
 obtain ⟨k,hk,hx⟩:=hx
 exact ⟨i+k,by change k ≤ j-i at hk;omega,(p.Hu hij hj hk).symm.trans hx⟩
lemma mem_append_iff (p:Path M a b) (q:Path M b c) (x:V):(p.append q).Mem x↔p.Mem x∨q.Mem x:=by
 constructor
 ·rintro ⟨i,hi,hx⟩
  by_cases h:i ≤ p.length
  ·exact On ⟨i,h,(p.EQ q h).symm.trans hx⟩
  ·refine Oi ⟨i-p.length,by change i ≤ p.length+q.length at hi;omega,?_⟩
   have he:p.length+(i-p.length)=i:=by omega
   have hh:=p.E3 q (i-p.length)
   rw [he] at hh;exact hh.symm.trans hx
 ·rintro (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
  ·exact ⟨i,by change i ≤ p.length+q.length;omega,p.EQ q hi⟩
  ·exact ⟨p.length+i,by change p.length+i ≤ p.length+q.length;omega,p.E3 q i⟩
lemma Gd (p:Path M a b) {i j:ℕ} (hij:i ≤ j) (hj:j ≤ p.length):M.dist (p.Ah i) (p.Ah j) ≤ j-i:=by
 induction j,hij using Nat.le_induction with
 | base=>simp only [M.Us,sA,le_refl]
 | succ j hij ih =>
  have h:=M.Bn (p.Ah i) (p.Ah j) (p.Ah (j+1))
  have h':=p.step j (by omega)
  have hh:=ih (by omega)
  omega
lemma T4 (p:Path M a b) (hp:p.Geodesic) {i j:ℕ} (hij:i ≤ j) (hj:j ≤ p.length):M.dist (p.Ah i) (p.Ah j)=j-i:=by
 have h₁:=p.Gd (i:=0) (j:=i) (Nat.zero_le _) (hij.trans hj)
 have h₂:=p.Gd (i:=j) (j:=p.length) hj lr
 have h₃:=p.Gd hij hj
 rw [p.zero,se] at h₁;rw [p.last] at h₂
 have h₄:=M.Bn a (p.Ah i) b
 have h₅:=M.Bn (p.Ah i) (p.Ah j) b
 change p.length=M.dist a b at hp;omega
lemma Tv (p:Path M a b) (hp:p.Geodesic) {i:ℕ} (hi:i ≤ p.length):M.dist a (p.Ah i)=i :=by simpa only [p.zero,se] using p.T4 hp (Nat.zero_le _) hi
lemma I9 (p:Path M a b) (hp:p.Geodesic) {i:ℕ} (hi:i ≤ p.length):M.dist (p.Ah i) b=p.length-i :=by simpa only [p.last] using p.T4 hp hi lr
lemma VU (p:Path M a b) (hp:p.Geodesic):p.reverse.Geodesic :=by change p.length=M.dist b a;rw [M.symm];exact hp
lemma R2 (p:Path M a b) (hp:p.Geodesic) {i j:ℕ} (hij:i ≤ j) (hj:j ≤ p.length):(p.sub i j hij hj).Geodesic :=
 (p.T4 hp hij hj).symm
def integral (p:Path M a b) (F:V→ V→ ℤ):ℤ:=∑ i∈rn p.length,F (p.Ah i) (p.Ah (i+1))
lemma C2 (p:Path M a b) (q:Path M b c) (F:V→ V→ ℤ):(p.append q).integral F=p.integral F+q.integral F:=by
 unfold integral;rw [length_append,sB];congr 1
 ·apply su rf
  intro i hi
  rw [p.EQ q (by have:=mr.mp hi;omega),p.EQ q (by have:=mr.mp hi;omega)]
 ·apply su rf
  intro i _
  rw [p.E3 q i,show p.length+i+1=p.length+(i+1) by omega,p.E3]
end Path
namespace Metric
variable {M}
lemma FJ (x y z:V):|(M.dist x y:ℤ)-M.dist x z| ≤ M.dist y z:=by
 have h₁:=M.Bn x y z
 have h₂:=M.Bn x z y
 rw [M.symm z y] at h₂;rw [abs_le];constructor <;> omega
def tent (o:V) (R:ℕ) (x:V):ℤ:=max 0 ((R:ℤ)-M.dist o x)
lemma OF (o:V) (R:ℕ) (x:V):0 ≤ M.tent o R x:=l1 _ _
lemma UQ {o x:V} {R:ℕ} (h:R ≤ M.dist o x):M.tent o R x=0 :=by unfold tent;omega
lemma I6 (o:V) (R:ℕ) (x y:V) :
  |M.tent o R x-M.tent o R y| ≤ M.dist x y:=by
 have h:=M.FJ o x y
 unfold tent;rw [abs_le] at h ⊢;omega
def form (o a:V) (R:ℕ) (x y:V):ℤ:=(M.tent o R x+M.tent o R y)*((M.dist a y:ℤ)-M.dist a x)
lemma V0 (o a:V) (R:ℕ) (x y:V):M.form o a R y x=-M.form o a R x y :=by unfold form;ring
lemma RR (o a x:V) (R:ℕ):M.form o a R x x=0:=by simp [form]
lemma Yn {o a x y:V} {R:ℕ} (hx:R ≤ M.dist o x) (hy:R ≤ M.dist o y):M.form o a R x y=0:=by rw [form,M.UQ hx,M.UQ hy,ze,zero_mul]
lemma PD (o a x y z:V) (R:ℕ)
  (NW:M.dist x y≤1) (_hyz:M.dist y z≤1) (jN:M.dist z x≤1) :
  |M.form o a R x y+M.form o a R y z+M.form o a R z x|≤2:=by
 have hF₁:|M.tent o R y-M.tent o R x|≤1 :=
  (M.I6 o R y x).trans (by rw [M.symm y x];exact_mod_cast NW)
 have hF₂:|M.tent o R z-M.tent o R x|≤1 :=
  (M.I6 o R z x).trans (by exact_mod_cast jN)
 have hG₁:|(M.dist a y:ℤ)-M.dist a x|≤1 :=
  (M.FJ a y x).trans (by rw [M.symm y x];exact_mod_cast NW)
 have hG₂:|(M.dist a z:ℤ)-M.dist a x|≤1 :=
  (M.FJ a z x).trans (by exact_mod_cast jN)
 have he:M.form o a R x y+M.form o a R y z+M.form o a R z x=(M.tent o R y-M.tent o R x)*((M.dist a z:ℤ)-M.dist a x) -
   (M.tent o R z-M.tent o R x)*((M.dist a y:ℤ)-M.dist a x):=by unfold form;ring
 rw [he]
 calc
  _≤|(M.tent o R y-M.tent o R x)*((M.dist a z:ℤ)-M.dist a x)| +
    |(M.tent o R z-M.tent o R x)*((M.dist a y:ℤ)-M.dist a x)|:=abs_sub _ _
  _≤1*1+1*1:=by
   rw [au,au]
   exact a3 (m3 hF₁ hG₂ (an _) (by omega))
    (m3 hF₂ hG₁ (an _) (by omega))
  _=2:=by norm_num
end Metric
end A5.BD
namespace A5.BD
variable {V:Type} {M:Metric V}
namespace Path
variable {a b c d e f:V}
lemma Gk (p:Path M a b) {x:V} (hx:p.Mem x):M.dist a x ≤ p.length:=by
 obtain ⟨i,hi,rfl⟩:=hx
 have h:=p.Gd (Nat.zero_le i) hi
 rw [p.zero,se] at h;omega
lemma VP (p:Path M a b) {x:V} (hx:p.Mem x):M.dist b x ≤ p.length :=by exact p.reverse.Gk ((p.mem_reverse_iff x).mpr hx)
def C9 (T:ℕ) (p:Path M a b) (q:Path M c d) (s:Path M e f):Prop:=∀ x,p.Mem x→ ∃ y,(q.Mem y∨s.Mem y)∧M.dist x y ≤ T
lemma C9.reverse (T:ℕ) {p:Path M a b} {q:Path M c d} {s:Path M e f} (h:C9 T p q s):C9 T p.reverse q s :=by intro x hx;exact h x ((p.mem_reverse_iff x).mp hx)
lemma C9.swap (T:ℕ) {p:Path M a b} {q:Path M c d} {s:Path M e f} (h:C9 T p q s):C9 T p s q :=by intro x hx;obtain ⟨y,hy,hd⟩:=h x hx;exact ⟨y,hy.symm,hd⟩
lemma C9.I2 (T:ℕ) {p:Path M a b} {q:Path M c d} {s:Path M e f} (h:C9 T p q s):C9 T p q.reverse s :=by intro x hx;obtain ⟨y,hy,hd⟩:=h x hx;exact ⟨y,hy.imp ((q.mem_reverse_iff y).mpr) id,hd⟩
lemma C9.J6 (T:ℕ) {p:Path M a b} {q:Path M c d} {s:Path M e f} (h:C9 T p q s):C9 T p q s.reverse :=by exact ((h.swap T).I2 T).swap T
def Df (T:ℕ) (p:Path M a b) (q:Path M b c) (s:Path M a c):Prop:=C9 T p q s∧C9 T q s p∧C9 T s p q
lemma Pt {p:Path M a b} {s:Path M a c} (hp:p.Geodesic) (hs:s.Geodesic) {i j T:ℕ} (hi:i ≤ p.length) (hi':i ≤ s.length) (hj:j ≤ s.length) (h:M.dist (p.Ah i) (s.Ah j) ≤ T):M.dist (p.Ah i) (s.Ah i)≤2*T:=by
 have h₁:=M.Bn a (p.Ah i) (s.Ah j)
 have h₂:=M.Bn a (s.Ah j) (p.Ah i)
 rw [p.Tv hp hi,s.Tv hs hj] at h₁ h₂;rw [M.symm (s.Ah j) (p.Ah i)] at h₂
 have h₃:=M.Bn (p.Ah i) (s.Ah j) (s.Ah i)
 by_cases hij:i ≤ j
 ·rw [M.symm (s.Ah j) (s.Ah i),s.T4 hs hij hj] at h₃
  omega
 ·rw [s.T4 hs (by omega:j ≤ i) hi'] at h₃
  omega
lemma Jf {p:Path M a b} {q:Path M b c} {s:Path M a c} (hp:p.Geodesic) (hq:q.Geodesic) (hs:s.Geodesic) {T i:ℕ} (CV:C9 T p q s) (hi:i≤(p.length+s.length-q.length)/2):M.dist (p.Ah i) (s.Ah i)≤4*T+2:=by
 have hA:p.length ≤ q.length+s.length:=by
  have h:=M.Bn a c b
  change p.length=M.dist a b at hp;change q.length=M.dist b c at hq;change s.length=M.dist a c at hs;rw [M.symm c b] at h;omega
 have hC:s.length ≤ p.length+q.length:=by
  have h:=M.Bn a b c
  change p.length=M.dist a b at hp;change q.length=M.dist b c at hq;change s.length=M.dist a c at hs;omega
 have hB:q.length ≤ p.length+s.length:=by
  have h:=M.Bn b a c
  change p.length=M.dist a b at hp;change q.length=M.dist b c at hq;change s.length=M.dist a c at hs;rw [M.symm b a] at h;omega
 let α:=(p.length+s.length-q.length)/2
 have eL:i ≤ p.length:=by omega
 have iH:i ≤ s.length:=by omega
 by_cases X0:α ≤ T
 ·have h:=M.Bn (p.Ah i) a (s.Ah i)
  rw [M.symm (p.Ah i) a,p.Tv hp eL,s.Tv hs iH] at h;change i≤α at hi;omega
 ·let k:=min i (α-(T+1))
  have gU:k ≤ i:=min_le_left _ _
  have iE:k ≤ p.length:=gU.trans eL
  have lj:k ≤ s.length:=gU.trans iH
  obtain ⟨x,hx,hd⟩:=CV (p.Ah k) ⟨k,iE,rf⟩
  have l8:¬ q.Mem x:=by
   rintro ⟨j,hj,rfl⟩
   have h₁:=M.Bn a (p.Ah k) b
   have h₂:=M.Bn (p.Ah k) (q.Ah j) b
   have h₃:=M.Bn a (p.Ah k) c
   have h₄:=M.Bn (p.Ah k) (q.Ah j) c
   rw [p.Tv hp iE] at h₁ h₃;rw [M.symm (q.Ah j) b,q.Tv hq hj] at h₂;rw [q.I9 hq hj] at h₄;change p.length=M.dist a b at hp;change s.length=M.dist a c at hs;dsimp [k,α] at *
   omega
  obtain ⟨j,hj,lm⟩:=hx.resolve_left l8;rw [←lm] at hd
  have kk:=Pt hp hs iE lj hj hd
  have h₁:=M.Bn (p.Ah i) (p.Ah k) (s.Ah i)
  have h₂:=M.Bn (p.Ah k) (s.Ah k) (s.Ah i)
  rw [M.symm (p.Ah i) (p.Ah k),p.T4 hp gU eL] at h₁;rw [s.T4 hs gU iH] at h₂;change i≤α at hi;dsimp [k] at *
  omega
lemma N2 (p:Path M a b) (hp:p.Geodesic) {t T:ℕ} (ht:t ≤ p.length) (Tw:T ≤ M.dist (p.Ah t) b):((T/2:ℕ):ℤ)^2 ≤ p.integral (M.form (p.Ah t) a T):=by
 let k:=T/2
 have nk:t+k ≤ p.length :=by rw [p.I9 hp ht] at Tw;dsimp [k];omega
 have fW:∀ i∈rn p.length,0 ≤ M.form (p.Ah t) a T (p.Ah i) (p.Ah (i+1)):=by
  intro i hi
  have hi':=mr.mp hi
  rw [Metric.form,p.Tv hp (by omega:i+1 ≤ p.length),p.Tv hp (by omega:i ≤ p.length)]
  have h₁:=M.OF (p.Ah t) T (p.Ah i)
  have h₂:=M.OF (p.Ah t) T (p.Ah (i+1))
  push_cast;nlinarith
 have Ip:Io t (t+k)⊆rn p.length:=by
  intro i hi;simp only [mI,mr] at *
  omega
 have RC:∀ i∈Io t (t+k),(k:ℤ) ≤ M.form (p.Ah t) a T (p.Ah i) (p.Ah (i+1)):=by
  intro i hi;obtain ⟨kL,Yt⟩:=mI.mp hi
  have eL:i+1 ≤ p.length:=by omega
  have lR:=p.T4 hp kL (by omega:i ≤ p.length)
  rw [Metric.form,p.Tv hp eL,p.Tv hp (by omega:i ≤ p.length)]
  have h₁:(k:ℤ) ≤ M.tent (p.Ah t) T (p.Ah i):=by
   rw [Metric.tent,lR];dsimp [k] at *
   omega
  have h₂:=M.OF (p.Ah t) T (p.Ah (i+1))
  push_cast;nlinarith
 calc
  ((T/2:ℕ):ℤ)^2=∑ _i∈Io t (t+k),(k:ℤ) :=by simp [Nat.card_Ico,k,pw]
  _≤∑ i∈Io t (t+k),M.form (p.Ah t) a T (p.Ah i) (p.Ah (i+1)):=sm RC
  _ ≤ p.integral (M.form (p.Ah t) a T) :=by exact sH Ip (fun i hi _=>fW i hi)
lemma Qj (p:Path M a b) {o z:V} {T:ℕ} (KH:∀ x,p.Mem x→ T ≤ M.dist o x):p.integral (M.form o z T)=0:=by
 apply s5;intro i hi
 have hi':=mr.mp hi
 exact M.Yn (KH _ ⟨i,by omega,rf⟩) (KH _ ⟨i+1,by omega,rf⟩)
end Path
def F7 (M:Metric V) (B:ℕ):Prop:=∀ (o a x:V) (T:ℕ) (p:Path M x x),
  |p.integral (M.form o a T)|≤(B:ℤ)*p.length
def Gh (M:Metric V) (T:ℕ) (o:V) (K:ℕ):Prop:=∃ (a b:V) (p:Path M a b) (q:Path M b a),p.Geodesic∧p.Mem o∧(∀ x,q.Mem x→ T ≤ M.dist o x)∧p.length+q.length ≤ K
lemma O3 {B T K:ℕ} {o:V} (hB:F7 M B) (h:Gh M T o K):((T/2:ℕ):ℤ)^2≤(B:ℤ)*K:=by
 obtain ⟨a,b,p,q,hp,⟨t,ht,rfl⟩,KH,hK⟩:=h
 have h₁:=p.N2 hp ht (KH b q.K3)
 have h₂:=hB (p.Ah t) a a T (p.append q)
 rw [p.C2,q.Qj KH,ar] at h₂
 have h₃:=le_abs_self (p.integral (M.form (p.Ah t) a T))
 have hlen:((p.append q).length:ℤ) ≤ K:=by exact_mod_cast hK
 have hmul:=mf hlen (ct B:(0:ℤ) ≤ B)
 omega
end A5.BD
end OAI
end
section
namespace OAI
namespace A5.BD
variable {V:Type} {M:Metric V}
def C6 (M:Metric V):Prop:=∀ a b,∃ p:Path M a b,p.Geodesic
def DH (h:C6 M) (a b:V):Path M a b:=(h a b).choose
lemma Kr (h:C6 M) (a b:V):(DH h a b).Geodesic:=(h a b).choose_spec
lemma V6 (h:C6 M) (a b:V):(DH h a b).length=M.dist a b:=Kr h a b
namespace Path
variable {a b c:V}
def Outside (p:Path M a b) (o:V) (T:ℕ):Prop:=∀ x,p.Mem x→ T ≤ M.dist o x
lemma Outside.append {p:Path M a b} {q:Path M b c} {o:V} {T:ℕ} (hp:p.Outside o T) (hq:q.Outside o T):(p.append q).Outside o T:=by
 intro x hx
 rcases (p.mem_append_iff q x).mp hx with hx | hx
 ·exact hp x hx
 ·exact hq x hx
lemma Outside.reverse {p:Path M a b} {o:V} {T:ℕ} (hp:p.Outside o T):p.reverse.Outside o T :=by intro x hx;exact hp x ((p.mem_reverse_iff x).mp hx)
lemma Outside.sub {p:Path M a b} {o:V} {T i j:ℕ} (hp:p.Outside o T) (hij:i ≤ j) (hj:j ≤ p.length):(p.sub i j hij hj).Outside o T :=by intro x hx;exact hp x (p.mem_sub hij hj hx)
lemma IU (p:Path M a b) {o:V} {T:ℕ} (h:T+p.length ≤ M.dist o a):p.Outside o T:=by
 intro x hx
 have h₁:=p.Gk hx
 have h₂:=M.Bn o x a
 rw [M.symm x a] at h₂;omega
lemma OL (p:Path M a b) {o:V} {T:ℕ} (h:T+p.length ≤ M.dist o b):p.Outside o T:=by
 intro x hx
 have h₁:=p.VP hx
 have h₂:=M.Bn o x b
 rw [M.symm x b] at h₂;omega
lemma MP {p:Path M a b} {q:Path M b c} {s:Path M a c} (hp:p.Geodesic) (hq:q.Geodesic) (hs:s.Geodesic):p.length ≤ q.length+s.length∧q.length ≤ p.length+s.length∧s.length ≤ p.length+q.length:=by
 have h₁:=M.Bn a c b
 have h₂:=M.Bn b a c
 have h₃:=M.Bn a b c
 rw [M.symm c b] at h₁;rw [M.symm b a] at h₂;change p.length=M.dist a b at hp;change q.length=M.dist b c at hq;change s.length=M.dist a c at hs;omega
lemma NN (HU:C6 M) {p:Path M a b} {q:Path M b c} {s:Path M a c} (hp:p.Geodesic) (hq:q.Geodesic) (hs:s.Geodesic) {T R t:ℕ} (hR:4*T+2 ≤ R) (ht:t ≤ p.length) (CV:C9 T p q s) (KH:∀ x,q.Mem x∨s.Mem x→ T ≤ M.dist (p.Ah t) x) (nd:t+4*R<(p.length+s.length-q.length)/2):Gh M T (p.Ah t) (10*R):=by
 obtain ⟨hA,hB,hC⟩:=MP hp hq hs
 let l:=t-2*R
 let u:=t+2*R
 have ej:l ≤ u:=by dsimp [l,u];omega
 have huα:u≤(p.length+s.length-q.length)/2:=by dsimp [u];omega
 have hlα:l≤(p.length+s.length-q.length)/2:=ej.trans huα
 have gO:u ≤ p.length:=by omega
 have jV:u ≤ s.length:=by omega
 have LE:l ≤ t:=sb _ _
 have kK:t ≤ u:=by dsimp [u];omega
 let A:=p.sub l u ej gO
 let S:=s.sub l u ej jV
 let U:=DH HU (p.Ah u) (s.Ah u)
 let L:=DH HU (s.Ah l) (p.Ah l)
 have hU:U.length ≤ R :=by rw [show U.length=M.dist (p.Ah u) (s.Ah u) from V6 HU _ _];exact (Jf hp hq hs CV huα).trans hR
 have hL:L.length ≤ R :=by rw [show L.length=M.dist (s.Ah l) (p.Ah l) from V6 HU _ _,M.symm];exact (Jf hp hq hs CV hlα).trans hR
 have outU:U.Outside (p.Ah t) T :=by apply U.IU;rw [p.T4 hp kK gO];dsimp [u];omega
 have outL:L.Outside (p.Ah t) T:=by
  apply L.OL
  by_cases hl:l=0
  ·have mH:L.length=0:=by
    change (DH HU (s.Ah l) (p.Ah l)).length=0;rw [V6,hl,p.zero,s.zero,M.Us]
   have h:=KH a (Oi s.K3)
   simpa only [mH,ao,hl,p.zero] using h
  ·rw [M.symm (p.Ah t) (p.Ah l),p.T4 hp LE ht]
   dsimp [l] at *
   omega
 have outS:S.reverse.Outside (p.Ah t) T:=by
  apply Outside.reverse
  exact (show s.Outside (p.Ah t) T from fun x hx=>KH x (Oi hx)).sub ej jV
 refine ⟨p.Ah l,p.Ah u,A,(U.append S.reverse).append L,p.R2 hp ej gO,?_,(outU.append outS).append outL,?_⟩
 ·refine ⟨t-l,?_,?_⟩
  ·change t-l ≤ u-l
   omega
  ·rw [show A.Ah (t-l)=p.Ah (l+(t-l)) from p.Hu ej gO (by omega)]
   rw [aj LE]
 ·change (u-l)+(U.length+(u-l)+L.length)≤10*R
  dsimp [u,l];omega
lemma Qa (HU:C6 M) {p:Path M a b} {q:Path M b c} {s:Path M a c} (hp:p.Geodesic) (hq:q.Geodesic) (hs:s.Geodesic) {T R t:ℕ} (hR:4*T+2 ≤ R) (ht:t ≤ p.length) (CV:Df T p q s) (KH:∀ x,q.Mem x∨s.Mem x→ T ≤ M.dist (p.Ah t) x) (hcenter₁:(p.length+s.length-q.length)/2 ≤ t+4*R) (hcenter₂:(p.length+q.length-s.length)/2 ≤ p.length-t+4*R):Gh M T (p.Ah t) (60*R):=by
 obtain ⟨hA,hB,hC⟩:=MP hp hq hs
 let α:=(p.length+s.length-q.length)/2
 let β:=(p.length+q.length-s.length)/2
 let γ:=(q.length+s.length-p.length)/2
 have i5:α+β ≤ p.length∧p.length≤α+β+1∧β+γ ≤ q.length∧q.length≤β+γ+1∧α+γ ≤ s.length∧s.length≤α+γ+1 :=by dsimp [α,β,γ];omega
 change α ≤ t+4*R at hcenter₁;change β ≤ p.length-t+4*R at hcenter₂
 let x:=α-8*R
 let y:=β-8*R
 let z:=γ-8*R
 have hxα:x≤α:=sb _ _
 have hyβ:y≤β:=sb _ _
 have hzγ:z≤γ:=sb _ _
 have i8:x ≤ t:=by dsimp [x];omega
 have jW:t ≤ p.length-y:=by dsimp [y];omega
 have i9:x ≤ p.length-y:=i8.trans jW
 have hyp:p.length-y ≤ p.length:=sb _ _
 have jS:y ≤ q.length-z:=by omega
 have i7:q.length-z ≤ q.length:=sb _ _
 have eI:x ≤ s.length-z:=by omega
 have jO:s.length-z ≤ s.length:=sb _ _
 let P:=p.sub x (p.length-y) i9 hyp
 let Q:=q.sub y (q.length-z) jS i7
 let S:=s.sub x (s.length-z) eI jO
 let X:=DH HU (s.Ah x) (p.Ah x)
 let Y:=DH HU (p.Ah (p.length-y)) (q.Ah y)
 let Z:=DH HU (q.Ah (q.length-z)) (s.Ah (s.length-z))
 have hX:X.length ≤ R :=by rw [show X.length=M.dist (s.Ah x) (p.Ah x) from V6 HU _ _,M.symm];exact (Jf hp hq hs CV.1 hxα).trans hR
 have hY:Y.length ≤ R:=by
  have hn:C9 T p.reverse s q:=(CV.1.reverse T).swap T
  have hd:=Jf (p.VU hp) hs hq hn hyβ
  change M.dist (p.Ah (p.length-y)) (q.Ah y)≤4*T+2 at hd;rw [show Y.length=M.dist (p.Ah (p.length-y)) (q.Ah y) from V6 HU _ _];exact hd.trans hR
 have hZ:Z.length ≤ R:=by
  have hn:C9 T q.reverse p.reverse s.reverse:=(((CV.2.1.swap T).I2 T).J6 T).reverse T
  have hd:=Jf (q.VU hq) (p.VU hp)
   (s.VU hs) hn hzγ
  change M.dist (q.Ah (q.length-z)) (s.Ah (s.length-z))≤4*T+2 at hd;rw [show Z.length=M.dist (q.Ah (q.length-z)) (s.Ah (s.length-z)) from V6 HU _ _];exact hd.trans hR
 have outX:X.Outside (p.Ah t) T:=by
  apply X.OL
  by_cases hx:x=0
  ·have hl:X.length=0:=by
    change (DH HU (s.Ah x) (p.Ah x)).length=0;rw [V6,hx,p.zero,s.zero,M.Us]
   have hf:=KH a (Oi s.K3)
   simpa only [hl,ao,hx,p.zero] using hf
  ·rw [M.symm (p.Ah t) (p.Ah x),p.T4 hp i8 ht]
   dsimp [x] at *
   omega
 have outY:Y.Outside (p.Ah t) T:=by
  apply Y.IU
  by_cases hy:y=0
  ·have hl:Y.length=0:=by
    change (DH HU (p.Ah (p.length-y)) (q.Ah y)).length=0;rw [V6,hy,se,p.last,q.zero,M.Us]
   have hf:=KH b (On q.K3)
   simpa only [hl,ao,hy,se,p.last] using hf
  ·rw [p.T4 hp jW hyp]
   dsimp [y] at *
   omega
 have outZ:Z.Outside (p.Ah t) T:=by
  apply Z.IU
  by_cases hz:z=0
  ·have hl:Z.length=0:=by
    change (DH HU (q.Ah (q.length-z)) (s.Ah (s.length-z))).length=0;simp only [V6,hz,se,q.last,s.last,M.Us]
   have hf:=KH c (On q.XP)
   simpa only [hl,ao,hz,se,q.last] using hf
  ·have ha:=M.Bn a (p.Ah t) c
   rw [p.Tv hp ht] at ha
   have hc:=M.Bn (p.Ah t) (q.Ah (q.length-z)) c
   rw [q.I9 hq i7] at hc
   have gK:z ≤ q.length:=by omega
   rw [sh gK] at hc;change s.length=M.dist a c at hs;dsimp [z] at *
   omega
 have outQ:Q.Outside (p.Ah t) T:=(show q.Outside (p.Ah t) T from fun v hv=>KH v (On hv)).sub jS i7
 have outS:S.reverse.Outside (p.Ah t) T:=((show s.Outside (p.Ah t) T from fun v hv=>KH v (Oi hv)).sub eI jO).reverse
 refine ⟨p.Ah x,p.Ah (p.length-y),P,(((Y.append Q).append Z).append S.reverse).append X,p.R2 hp i9 hyp,?_,(((outY.append outQ).append outZ).append outS).append outX,?_⟩
 ·refine ⟨t-x,?_,?_⟩
  ·change t-x ≤ p.length-y-x
   omega
  ·rw [show P.Ah (t-x)=p.Ah (x+(t-x)) from p.Hu i9 hyp (by omega)]
   rw [aj i8]
 ·change (p.length-y-x)+(Y.length+(q.length-z-y)+Z.length+(s.length-z-x)+X.length)≤60*R
  dsimp [x,y,z] at *
  omega
lemma OX (HU:C6 M) {p:Path M a b} {q:Path M b c} {s:Path M a c} (hp:p.Geodesic) (hq:q.Geodesic) (hs:s.Geodesic) {T:ℕ} (CV:Df T p q s) {o:V} (ho:p.Mem o) (KH:∀ x,q.Mem x∨s.Mem x→ T ≤ M.dist o x):Gh M T o (1000*(T+1)):=by
 obtain ⟨t,ht,rfl⟩:=ho
 let R:=4*T+4
 have hR:4*T+2 ≤ R:=by dsimp [R];omega
 have enlarge {K:ℕ} (hK:K≤1000*(T+1))
   (h:Gh M T (p.Ah t) K):Gh M T (p.Ah t) (1000*(T+1)):=by
  obtain ⟨a,b,A,Q,hA,ho,KH,hlen⟩:=h;exact ⟨a,b,A,Q,hA,ho,KH,hlen.trans hK⟩
 by_cases CW:t+4*R<(p.length+s.length-q.length)/2
 ·apply enlarge (K:=10*R) (by dsimp [R];omega)
  exact NN HU hp hq hs hR ht CV.1 KH CW
 by_cases Ci:p.length-t+4*R<(p.length+q.length-s.length)/2
 ·have hn:C9 T p.reverse s q:=(CV.1.reverse T).swap T
  have hr:=NN HU (p.VU hp) hs hq hR
   (t:=p.length-t) (sb _ _) hn
   (fun x hx=>by
    change T ≤ M.dist (p.Ah (p.length-(p.length-t))) x;rw [sh ht]
    exact KH x hx.symm) Ci
  change Gh M T (p.Ah (p.length-(p.length-t))) (10*R) at hr;rw [sh ht] at hr
  exact enlarge (by dsimp [R];omega) hr
 ·apply enlarge (K:=60*R) (by dsimp [R];omega)
  exact Qa HU hp hq hs hR ht CV KH (by omega) (by omega)
end Path
lemma T7 {B T:ℕ} (h:((T/2:ℕ):ℤ)^2≤(B:ℤ)*(1000*(T+1))):T≤10000*(B+1):=by
 by_contra hn
 let k:=T/2
 have hk:T≤2*k+1:=by dsimp [k];omega
 have li:k ≤ T:=di _ _
 have hT:(8000:ℤ)*B+10000 ≤ T:=by omega
 have hm:=m2 (sub_nonneg.mpr hT) (show (0:ℤ)≤(T:ℤ)+1 by omega)
 have hs:(T:ℤ)^2≤(2*(k:ℤ)+1)^2:=by
  apply sq_le_sq₀ (by positivity) (by positivity) |>.mpr
  exact_mod_cast hk
 change (k:ℤ)^2≤(B:ℤ)*(1000*(T+1)) at h
 have nu:(k:ℤ) ≤ T:=by exact_mod_cast li
 nlinarith
namespace Path
variable {a b c:V}
lemma C9.mono {T U:ℕ} {p:Path M a b} {q:Path M b c} {s:Path M a c} (h:C9 T p q s) (mt:T ≤ U):C9 U p q s :=by intro x hx;obtain ⟨y,hy,hd⟩:=h x hx;exact ⟨y,hy,hd.trans mt⟩
lemma Jw (HU:C6 M) {B T:ℕ} (hB:F7 M B) (RC:10000*(B+1) < T) {p:Path M a b} {q:Path M b c} {s:Path M a c} (hp:p.Geodesic) (hq:q.Geodesic) (hs:s.Geodesic) (CV:Df T p q s):C9 (T-1) p q s:=by
 classical
 intro o ho;by_contra hn
 have KH:∀ x,q.Mem x∨s.Mem x→ T ≤ M.dist o x:=by
  intro x hx
  have hnot:¬ M.dist o x ≤ T-1:=fun h=>hn ⟨x,hx,h⟩
  omega
 have hb:=OX HU hp hq hs CV ho KH
 have hh:=T7 (O3 hB hb)
 omega
lemma Pq (HU:C6 M) {B T:ℕ} (hB:F7 M B) (RC:10000*(B+1) < T) {p:Path M a b} {q:Path M b c} {s:Path M a c} (hp:p.Geodesic) (hq:q.Geodesic) (hs:s.Geodesic) (CV:Df T p q s):Df (T-1) p q s:=by
 refine ⟨Jw HU hB RC hp hq hs CV,?_,?_⟩
 ·have hn:Df T q s.reverse p.reverse:=⟨(CV.2.1.I2 T).J6 T,(CV.2.2.reverse T).I2 T,(CV.1.reverse T).J6 T⟩
  have hh:=Jw HU hB RC hq (s.VU hs)
   (p.VU hp) hn
  intro x hx;obtain ⟨y,hy,hd⟩:=hh x hx;exact ⟨y,hy.imp ((s.mem_reverse_iff y).mp) ((p.mem_reverse_iff y).mp),hd⟩
 ·have hn:Df T s q.reverse p:=⟨(CV.2.2.swap T).I2 T,(CV.2.1.swap T).reverse T,(CV.1.swap T).J6 T⟩
  have hh:=Jw HU hB RC hs (q.VU hq) hp hn
  intro x hx;obtain ⟨y,hy,hd⟩:=hh x hx;exact ⟨y,(hy.imp ((q.mem_reverse_iff y).mp) id).symm,hd⟩
lemma FP (HU:C6 M) {B:ℕ} (hB:F7 M B) {p:Path M a b} {q:Path M b c} {s:Path M a c} (hp:p.Geodesic) (hq:q.Geodesic) (hs:s.Geodesic):Df (10000*(B+1)) p q s:=by
 classical
 have hex:∃ T,Df T p q s:=by
  refine ⟨p.length+q.length+s.length,?_,?_,?_⟩
  ·intro x hx
   refine ⟨a,Oi s.K3,?_⟩
   rw [M.symm]
   exact (p.Gk hx).trans (by omega)
  ·intro x hx
   refine ⟨b,Oi p.XP,?_⟩
   rw [M.symm]
   exact (q.Gk hx).trans (by omega)
  ·intro x hx
   refine ⟨a,On p.K3,?_⟩
   rw [M.symm]
   exact (s.Gk hx).trans (by omega)
 let T:=Nat.find hex
 have CV:Df T p q s:=f1 hex
 have hT:T≤10000*(B+1):=by
  by_contra hn
  have aL:=Pq HU hB (by omega:10000*(B+1) < T) hp hq hs CV
  have hf:=f0 hex aL
  change T ≤ T-1 at hf;omega
 exact ⟨CV.1.mono hT,by
  intro x hx;obtain ⟨y,hy,hd⟩:=CV.2.1 x hx
  exact ⟨y,hy,hd.trans hT⟩,by
  intro x hx;obtain ⟨y,hy,hd⟩:=CV.2.2 x hx
  exact ⟨y,hy,hd.trans hT⟩⟩
end Path
end A5.BD
end OAI
end
section
namespace OAI
namespace A5.BD
variable {V:Type} (X:Sm V) (hX:X.Connected)
def Gg:Metric V where
 dist:=X.dist
 Us _:=X.dist_self
 symm _ _:=X.dist_comm
 Bn _ _ _:=hX.dist_triangle
def FD {a b:V} (p:X.Walk a b):Path (Gg X hX) a b where
 length:=p.length
 Ah:=p.getVert
 zero:=p.getVert_zero
 Hv _ h:=p.getVert_of_length_le h
 step _ h:=by
  change X.dist _ _≤1
  exact (X.dist_eq_one_iff_adj.mpr (p.adj_getVert_succ h)).le
lemma Dd {a b x:V} (p:X.Walk a b):(FD X hX p).Mem x↔x∈p.support:=by
 classical
 constructor
 ·rintro ⟨i,_,rfl⟩
  exact p.getVert_mem_support i
 ·intro hx
  obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hx
  refine ⟨i,by change i ≤ p.length;rw [p.length_support] at hi;omega,?_⟩
  exact (p.getVert_eq_support_getElem (by rw [p.length_support] at hi;omega)).trans he
lemma GW:C6 (Gg X hX) :=by intro a b;obtain ⟨p,hp⟩:=hX.exists_walk_length_eq_dist a b;exact ⟨FD X hX p,hp⟩
end A5.BD
namespace A5.Al
variable {I B:Type} {r:ℕ} (d:Al I B r)
abbrev HX:Sm d.B3:=Si (ra d.edge)
abbrev Cb:BD.Metric d.B3:=BD.Gg d.HX d.Cw
lemma Ti (g:d.B3) (e:d.AL):d.Cb.dist g (g*d.AY e)≤1:=by
 by_cases he:g=g*d.AY e
 ·rw [←he]
  exact (d.Cb.Us g).le.trans (by omega)
 ·suffices d.HX.Adj g (g*d.AY e) by
   exact (d.HX.dist_eq_one_iff_adj.mpr this).le
  apply (SC _ _ _).mpr
  refine ⟨he,d.edge e.1,⟨e.1,rf⟩,?_⟩
  rcases e with ⟨e,s⟩
  cases s
  ·right
   simp [AY]
  ·left
   simp [AY]
lemma Fk (e:d.Bv):d.Cb.dist (d.AF e).2 e.2≤1:=by
 have h:=d.Ti (e.2*(d.AY e.1)⁻¹) e.1
 simpa only [ic,AF] using h
def Cj (o a:d.B3) (T:ℕ) (e:d.Bv):ℤ:=d.Cb.form o a T (d.AF e).2 e.2
lemma NP (o a:d.B3) (T:ℕ) (e:d.Bv):d.Cj o a T (d.AF e)=-d.Cj o a T e :=by rw [Cj,d.Ot,BD.Metric.V0];rfl
lemma Oa (o z:d.B3) (T:ℕ)
  {a b c:d.Bv} (hf:d.Bg a b c) :
  |d.Cj o z T a+d.Cj o z T b+d.Cj o z T c|≤2:=by
 have hab:=cn Prod.snd hf.2.1
 have VR:=cn Prod.snd hf.2.2.1
 have Xy:=cn Prod.snd hf.2.2.2
 change (d.AF b).2=a.2 at hab;change (d.AF c).2=b.2 at VR;change (d.AF a).2=c.2 at Xy
 have ha:=d.Fk a
 have hb:=d.Fk b
 have hc:=d.Fk c
 rw [Xy] at ha;rw [hab] at hb;rw [VR] at hc;simpa only [Cj,hab,VR,Xy] using
  d.Cb.PD o z c.2 a.2 b.2 T ha hb hc
end A5.Al
namespace A5.Ab
variable {E V:Type} {flip:E→ E} {A6:E→ V} {face:E→ E→ E→ Prop}
lemma Ub {w:Li E} (D:Ab flip A6 face w)
  (F:E→ ℤ) (EU:∀ e,F (flip e)=-F e)
  (H9:∀ a b c,face a b c→ |F a+F b+F c|≤2) :
  |(w.map F).sum|≤2*D.BY:=by
 classical
 have fg:=D.full.RW (fun a ha=>(D.NQ a ha).1)
  (fun a _ _=>F a)
 rw [D.full.Xf F EU] at fg
 have G6:Ft D.full.Aq=D.BY:=Fr _
 have hbound:|D.full.trace (fun a b c=>F a+F b+F c)|≤2*D.BY:=by
  unfold AK.trace;apply (a1 _ _).trans
  calc
   _≤∑ _a:D.full.Aq,(2:ℤ):=by
    apply sm;intro a _
    split_ifs with ha
    ·norm_num
    ·exact H9 _ _ _ (D.NQ a ha).2.2
   _=2*D.BY:=by simp only [sn,cd,G6,nm];ring
 rw [fg] at hbound;norm_num only [nm,au,abs_neg] at hbound
 have hn:=an ((w.map F).sum)
 omega
end A5.Ab
namespace A5.AM
variable {q r:ℕ} [Fa q.Prime] (d:AM q r) (hr:0 < r)
lemma O9 {x:(d.Ak hr).CZ}
  {w:Li (d.Ak hr).Bv}
  (hw:AQ (d.Ak hr).AF (d.Ak hr).Ax x x w)
  (o a:(d.Ak hr).B3) (T:ℕ) :
  |(w.map ((d.Ak hr).Cj o a T)).sum|≤38*w.length:=by
 obtain ⟨D,hD⟩:=d.JD hr ((d.Ak hr).NH hw)
 have h:=D.Ub ((d.Ak hr).Cj o a T)
  ((d.Ak hr).NP o a T)
  (fun _ _ _ hf=>(d.Ak hr).Oa o a T hf)
 omega
end A5.AM
end OAI
end
section
namespace OAI
namespace A5.Al
variable {I B:Type} {r:ℕ} (d:Al I B r)
def DG:d.Edge→ Li d.AL
 | .inl e=>[(d.Ty,true),(.inl e,true),(d.Tx,false)]
 | .inr (.inl e)=>[(.inr (.inl e),true),(d.Ty,false)]
 | .inr (.inr e)=>[(.inr (.inr e),true),(d.Tx,false)]
lemma PB (e:d.Edge):AQ d.AJ d.AH .o .o (d.DG e):=by
 rcases e with e | e | e
 ·exact AQ.cons (flip:=d.AJ) (A6:=d.AH) (d.Ty,true)
   (AQ.cons (flip:=d.AJ) (A6:=d.AH) (Sum.inl e,true) (AQ.cons (flip:=d.AJ) (A6:=d.AH) (d.Tx,false) (AQ.nil Bc.o)))
 ·exact AQ.cons (flip:=d.AJ) (A6:=d.AH)
   (.inr (.inl e),true) (AQ.cons (flip:=d.AJ) (A6:=d.AH) (d.Ty,false) (AQ.nil Bc.o))
 ·exact AQ.cons (flip:=d.AJ) (A6:=d.AH)
   (.inr (.inr e),true) (AQ.cons (flip:=d.AJ) (A6:=d.AH) (d.Tx,false) (AQ.nil Bc.o))
lemma PA (e:d.Edge):d.BG (d.DG e)=d.edge e:=by
 rcases e with e | e | e <;>
  simp [Gj,FV,DG,AY,d.QZ,d.QY]
lemma P5 (e:d.Edge):(d.DG e).length≤3 :=by rcases e with e | e | e <;> simp [DG]
lemma NI (e:d.Edge) (g o a:d.B3) (T:ℕ):((d.C8 g (d.DG e)).map (d.Cj o a T)).sum=d.Cb.form o a T g (g*d.edge e):=by
 rcases e with e | e | e <;>
  simp [DG,C8,Cj,AF,AY,d.QZ,d.QY,BD.Metric.RR]
lemma Qf (w:Li d.Bv) (o a:d.B3) (T:ℕ):((AP d.AF w).map (d.Cj o a T)).sum=-(w.map (d.Cj o a T)).sum:=by
 induction w with
 | nil=>simp [V7]
 | cons e w ih =>
  rw [VV,La,L8,ih];simp only [d.NP,Lo,L1]
  abel
lemma IJ (g:d.B3) (e:d.Edge):∃ w:Li d.Bv,AQ d.AF d.Ax (.o,g) (.o,g*d.edge e) w∧w.length≤3∧∀ (o a:d.B3) (T:ℕ),(w.map (d.Cj o a T)).sum=d.Cb.form o a T g (g*d.edge e):=by
 refine ⟨d.C8 g (d.DG e),?_,?_,d.NI e g⟩
 ·simpa only [PA] using d.V5 (d.PB e) g
 ·simpa only [Tb] using d.P5 e
lemma QA {g h:d.B3} (k4:d.Cb.dist g h≤1):∃ w:Li d.Bv,AQ d.AF d.Ax (.o,g) (.o,h) w∧w.length≤3∧∀ (o a:d.B3) (T:ℕ),(w.map (d.Cj o a T)).sum=d.Cb.form o a T g h:=by
 by_cases he:g=h
 ·subst h
  exact ⟨[],.nil _,by simp,fun o a T=>by simp [BD.Metric.RR]⟩
 have Ju:d.HX.Adj g h:=by
  apply d.HX.dist_eq_one_iff_adj.mp
  have Ou:=d.Cw.pos_dist_of_ne he
  change d.HX.dist g h≤1 at k4;exact Nat.le_antisymm k4 Ou
 obtain ⟨_,v,⟨e,rfl⟩,he|he⟩:=(SC _ _ _).mp Ju
 ·subst h
  exact d.IJ g e
 ·subst g
  obtain ⟨w,hw,hlen,kz⟩:=d.IJ h e
  refine ⟨AP d.AF w,hw.reverse d.Ot,?_,?_⟩
  ·simpa only [AP,Lh,LH] using hlen
  ·intro o a T
   rw [d.Qf,kz,d.Cb.V0,neg_neg]
lemma RZ {g h:d.B3} (p:BD.Path d.Cb g h):∃ w:Li d.Bv,AQ d.AF d.Ax (.o,g) (.o,h) w∧w.length≤3*p.length∧∀ (o a:d.B3) (T:ℕ),(w.map (d.Cj o a T)).sum=p.integral (d.Cb.form o a T):=by
 have aQ:∀ n,n ≤ p.length→ ∃ w:Li d.Bv,AQ d.AF d.Ax (.o,p.Ah 0) (.o,p.Ah n) w∧w.length≤3*n∧∀ (o a:d.B3) (T:ℕ),(w.map (d.Cj o a T)).sum=∑ i∈rn n,d.Cb.form o a T (p.Ah i) (p.Ah (i+1)):=by
  intro n
  induction n with
  | zero =>
   intro _
   exact ⟨[],.nil _,by simp,fun o a T=>by simp⟩
  | succ n ih =>
   intro hn
   obtain ⟨u,hu,kj,kJ⟩:=ih (by omega)
   obtain ⟨v,hv,ki,kF⟩:=d.QA (p.step n (by omega))
   refine ⟨u++v,hu.append hv,?_,?_⟩
   ·rw [L5]
    omega
   ·intro o a T
    rw [La,L8,kJ,kF,ss]
 obtain ⟨w,hw,hlen,hF⟩:=aQ p.length lr
 exact ⟨w,by simpa only [p.zero,p.last] using hw,hlen,hF⟩
end A5.Al
end OAI
end
section
namespace OAI
namespace A5.AM
variable {q r:ℕ} [Fa q.Prime] (d:AM q r) (hr:0 < r)
lemma KL:BD.F7 (d.Ak hr).Cb 114:=by
 intro o a x T p;obtain ⟨w,hw,hlen,hF⟩:=(d.Ak hr).RZ p
 have h:=d.O9 hr hw o a T
 rw [hF] at h
 have hlen':(w.length:ℤ)≤3*p.length:=by exact_mod_cast hlen
 omega
lemma JW:WordHyperbolic (d.Ak hr).B3:=by
 let P:=d.Ak hr
 refine ⟨ra P.edge,P.Rk,P.Cw,10000*(114+1),?_⟩
 intro x y z p q s hp hq hs
 let p':=BD.FD P.HX P.Cw p
 let q':=BD.FD P.HX P.Cw q
 let s':=BD.FD P.HX P.Cw s.reverse
 have hp':p'.Geodesic:=hp
 have hq':q'.Geodesic:=hq
 have hs':s'.Geodesic :=by change s.reverse.length=P.HX.dist x z;rw [Sv,P.HX.dist_comm];exact hs
 have CV:=BD.Path.FP
  (BD.GW P.HX P.Cw)
  (d.KL hr) hp' hq' hs'
 have YS (v:P.B3):p'.Mem v↔v∈p.support:=BD.Dd P.HX P.Cw p
 have YP (v:P.B3):q'.Mem v↔v∈q.support:=BD.Dd P.HX P.Cw q
 have YO (v:P.B3):s'.Mem v↔v∈s.support :=by rw [BD.Dd,sG,Lv]
 refine ⟨?_,?_,?_⟩
 ·intro v hv
  obtain ⟨w,hw,hd⟩:=CV.1 v ((YS v).mpr hv);exact ⟨w,hw.imp ((YP w).mp) ((YO w).mp),hd⟩
 ·intro v hv
  obtain ⟨w,hw,hd⟩:=CV.2.1 v ((YP v).mpr hv);exact ⟨w,hw.imp ((YO w).mp) ((YS w).mp),hd⟩
 ·intro v hv
  obtain ⟨w,hw,hd⟩:=CV.2.2 v ((YO v).mpr hv);exact ⟨w,hw.imp ((YS w).mp) ((YP w).mp),hd⟩
end A5.AM
end OAI
end
section
namespace OAI
namespace A5
lemma main:∃ (G:Type) (_:Gr G),WordHyperbolic G∧¬ GR G:=by
 obtain ⟨q,r,hq,hr,it,ZU,⟨d⟩⟩:=Oh
 let:Fa q.Prime:=⟨hq⟩
 have PQ:200 ≤ q:=by
  have hb:200≤100*100^20:=by norm_num
  omega
 exact ⟨(d.Ak hr).B3,ir,d.JW hr,d.G5 hr it PQ⟩
end A5
end OAI
end
open SimpleGraph OAI.A5
open scoped Classical
namespace FU
variable {V:Type} {X:Sm V}
lemma Wl (hc:X.Connected) {a b:V} (p:X.Walk a b) (hp:p.length=X.dist a b) {t:ℕ} (ht:t ≤ p.length):X.dist a (p.getVert t)=t∧X.dist (p.getVert t) b=p.length-t:=by
 have h1:=dist_le (p.take t)
 have h2:=dist_le (p.drop t)
 rw [Sx,inf_eq_left.mpr ht] at h1;rw [Walk.drop_length] at h2
 have h3:=hc.dist_triangle (u:=a) (v:=p.getVert t) (w:=b)
 omega
lemma Zb (hc:X.Connected) {x z a:V} (r:X.Walk x z) (hr:r.length=X.dist x z) (ha:a∈r.support):X.dist x a+X.dist a z=X.dist x z:=by
 have h1:=dist_le (r.takeUntil a ha)
 have h2:=dist_le (r.dropUntil a ha)
 have h3:(r.takeUntil a ha).length+(r.dropUntil a ha).length=r.length :=by rw [← Walk.length_append,Walk.take_spec]
 have h4:=hc.dist_triangle (u:=x) (v:=a) (w:=z)
 omega
lemma UT (hc:X.Connected) {x z a:V} (r:X.Walk x z) (hr:r.length=X.dist x z) (ha:a∈r.support) (w:V):X.dist w x+X.dist w z ≤ X.dist x z+2*X.dist w a:=by
 have h1:=Zb hc r hr ha
 have h2:=hc.dist_triangle (u:=w) (v:=a) (w:=x)
 have h3:=hc.dist_triangle (u:=w) (v:=a) (w:=z)
 have e1:X.dist w a=X.dist a w:=Sp
 have e2:X.dist a x=X.dist x a:=Sp
 omega
lemma Xi (hc:X.Connected) (δ:ℕ) {w x z:V} (p:X.Walk w x) (q:X.Walk w z) (r:X.Walk x z) (hp:p.length=X.dist w x) (hq:q.length=X.dist w z) (_hr:r.length=X.dist x z) (CV:∀ a∈p.support,∃ b,(b∈r.support∨b∈q.support)∧X.dist a b≤δ):∃ b∈r.support,2*X.dist w b+X.dist x z ≤ X.dist w x+X.dist w z+4*δ+2:=by
 classical
 let Q:ℕ→ Prop:=fun t=>∃ a∈q.support,X.dist (p.getVert t) a≤δ
 have mF:Q 0:=⟨w,q.start_mem_support,by simp [SV]⟩
 set t0:=Nat.findGreatest Q p.length with Uk
 have bH:t0 ≤ p.length:=Nat.findGreatest_le _
 have jA:Q t0:=Nat.findGreatest_spec (P:=Q) (Nat.zero_le _) mF
 obtain ⟨a,lX,iQ⟩:=jA;obtain ⟨g1,g2⟩:=Wl hc p hp bH
 have eR:=Zb hc q hq lX
 have c1:=hc.dist_triangle (u:=p.getVert t0) (v:=a) (w:=w)
 have c2:=hc.dist_triangle (u:=w) (v:=a) (w:=p.getVert t0)
 have c3:=hc.dist_triangle (u:=x) (v:=p.getVert t0) (w:=a)
 have c4:=hc.dist_triangle (u:=x) (v:=a) (w:=z)
 have e1:X.dist (p.getVert t0) w=X.dist w (p.getVert t0):=Sp
 have e2:X.dist (p.getVert t0) x=X.dist x (p.getVert t0):=Sp
 have e3:X.dist (p.getVert t0) a=X.dist a (p.getVert t0):=Sp
 have e4:X.dist x a=X.dist a x:=Sp
 have e5:X.dist (p.getVert t0) x=p.length-t0:=g2
 by_cases hL:t0=p.length
 ·refine ⟨x,r.start_mem_support,?_⟩
  have hx:p.getVert t0=x:=by rw [hL];exact Sz p
  rw [hx] at iQ
  have d1:=hc.dist_triangle (u:=w) (v:=a) (w:=x)
  have d2:=hc.dist_triangle (u:=x) (v:=a) (w:=z)
  have e6:X.dist x a=X.dist a x:=Sp
  omega
 ·have LE:t0 < p.length:=l6 bH hL
  have l9:¬ Q (t0+1):=Nat.findGreatest_is_greatest (Nat.lt_succ_self _) LE
  have fz:p.getVert (t0+1)∈p.support:=p.getVert_mem_support _
  obtain ⟨b,hb,ZZ⟩:=CV _ fz
  rcases hb with hb | hb
  ·obtain ⟨g1',g2'⟩:=Wl hc p hp (show t0+1 ≤ p.length from LE)
   refine ⟨b,hb,?_⟩
   have d1:=hc.dist_triangle (u:=w) (v:=p.getVert (t0+1)) (w:=b)
   omega
  ·exact ab ⟨b,hb,ZZ⟩ l9
lemma Xq (hc:X.Connected) (δ:ℕ) (thin:∀ {x y z:V} (p:X.Walk x y) (q:X.Walk y z) (r:X.Walk z x),Geodesic X p→ Geodesic X q→ Geodesic X r→ MF X δ p q r∧MF X δ q r p∧MF X δ r p q) (w x y z:V):min ((X.dist w x:ℤ)+X.dist w y-X.dist x y) ((X.dist w y:ℤ)+X.dist w z-X.dist y z)≤((X.dist w x:ℤ)+X.dist w z-X.dist x z)+2*(3*δ+1):=by
 obtain ⟨p,hp⟩:=hc.exists_walk_length_eq_dist w x;obtain ⟨q,hq⟩:=hc.exists_walk_length_eq_dist w z;obtain ⟨r,hr⟩:=hc.exists_walk_length_eq_dist x z;obtain ⟨s,hs⟩:=hc.exists_walk_length_eq_dist x y;obtain ⟨u,hu⟩:=hc.exists_walk_length_eq_dist y z
 have bu:q.reverse.length=X.dist z w :=by rw [Sv,hq,Sp]
 have gR:r.reverse.length=X.dist z x :=by rw [Sv,hr,Sp]
 have T1:=(thin p r q.reverse hp hr bu).1
 obtain ⟨b,hb,ZV⟩:=Xi hc δ p q r hp hq hr (by
  intro a ha;obtain ⟨b,hb,hd⟩:=T1 a ha
  refine ⟨b,?_,hd⟩
  rcases hb with hb | hb
  ·exact On hb
  ·right
   rw [sG,Lv] at hb
   exact hb)
 have T2:=(thin s u r.reverse hs hu gR).2.2
 have eO:b∈r.reverse.support :=by rw [sG,Lv];exact hb
 obtain ⟨c,hc',ny⟩:=T2 b eO
 have tri:=hc.dist_triangle (u:=w) (v:=b) (w:=c)
 rcases hc' with hc' | hc'
 ·have:=UT hc s hs hc' w
  omega
 ·have:=UT hc u hu hc' w
  omega
end FU
open SimpleGraph OAI.A5
open scoped Classical
namespace FU
variable {G:Type} [Gr G] {S:Se G}
lemma adj_iff (S:Se G) (a b:G):(Si S).Adj a b↔a≠b∧(a⁻¹*b∈S∨b⁻¹*a∈S):=by
 rw [SC];constructor
 ·rintro ⟨h,g,hg,h2 | h2⟩
  ·refine ⟨h,On ?_⟩
   have:a⁻¹*b=g:=by rw [← h2];group
   rwa [this]
  ·refine ⟨h,Oi ?_⟩
   have:b⁻¹*a=g:=by rw [h2];group
   rwa [this]
 ·rintro ⟨h,h2 | h2⟩
  ·exact ⟨h,a⁻¹*b,h2,On (by group)⟩
  ·exact ⟨h,b⁻¹*a,h2,Oi (by group)⟩
lemma RU (S:Se G) {a b:G} (p:(Si S).Walk a b):a⁻¹*b∈Sr S:=by
 induction p with
 | nil=>simp
 | @cons a a' b Ju p ih =>
  have h1:a⁻¹*a'∈Sr S:=by
   rcases ((adj_iff S a a').1 Ju).2 with h | h
   ·exact S5 h
   ·have:=S7 _ (S5 h)
    simpa using this
  have:=S3 _ h1 ih
  simpa [ml] using this
lemma Wx (hc:(Si S).Connected):Sr S=⊤ :=by rw [eq_top_iff];intro x _;obtain ⟨p⟩:=hc.preconnected 1 x;simpa using RU S p
section
variable (hS:S.Finite)
def h8 (hS:S.Finite):S ≃ Fi (c0 S):=haveI:=hS.to_subtype
 Finite.equivFin S
def Na (hS:S.Finite) (N8:Sr S=⊤):Go G (Fi (c0 S)):=(Group.Generators.ofSet N8).reindex (h8 hS).symm
lemma ZR (hS:S.Finite) (N8:Sr S=⊤) (i:Fi (c0 S)):(Na hS N8).val i=((h8 hS).symm i).1:=rf
lemma VM (hS:S.Finite) (N8:Sr S=⊤) (i:Fi (c0 S)):(Na hS N8).val i∈S:=((h8 hS).symm i).2
lemma SY (hS:S.Finite) (N8:Sr S=⊤) {g:G} (hg:g∈S):∃ i,(Na hS N8).val i=g :=
 ⟨h8 hS ⟨g,hg⟩,by rw [ZR,Equiv.symm_apply_apply]⟩
lemma Y1 (hS:S.Finite) (N8:Sr S=⊤) {a b:G} (p:(Si S).Walk a b):∃ l:Li (Fi (c0 S) × Bo),l.length=p.length∧(Na hS N8).wordProd l=a⁻¹*b:=by
 induction p with
 | nil=>exact ⟨[],rf,by rw [GG,iv]⟩
 | @cons a a' b Ju p ih =>
  obtain ⟨l,hl,hw⟩:=ih
  rcases ((adj_iff S a a').1 Ju).2 with h | h
  ·obtain ⟨i,hi⟩:=SY hS N8 h
   refine ⟨(i,true) :: l,by rw [Ln,Sh,hl],?_⟩
   rw [Gp,hw,hi];simp only [cond_true]
   group
  ·obtain ⟨i,hi⟩:=SY hS N8 h
   refine ⟨(i,false) :: l,by rw [Ln,Sh,hl],?_⟩
   rw [Gp,hw];simp only [Bool.cond_false,hi]
   group
lemma Y0 (hS:S.Finite) (N8:Sr S=⊤) (hc:(Si S).Connected) (l:Li (Fi (c0 S) × Bo)) (a:G):(Si S).dist a (a*(Na hS N8).wordProd l) ≤ l.length:=by
 induction l generalizing a with
 | nil =>
  rw [GG,mo,Sd];exact Nat.zero_le _
 | cons e l ih =>
  obtain ⟨i,b⟩:=e
  have h1:(Si S).dist a (a*c6 b ((Na hS N8).val i) ((Na hS N8).val i)⁻¹)≤1:=by
   have Ek:=VM hS N8 i
   by_cases hz:a*c6 b ((Na hS N8).val i) ((Na hS N8).val i)⁻¹=a
   ·rw [hz];simp
   ·apply l3
    apply Sq.2;rw [adj_iff]
    refine ⟨fun h=>hz h.symm,?_⟩
    cases b
    ·right;simpa using Ek
    ·left;simpa using Ek
  have h2:=ih (a*c6 b ((Na hS N8).val i) ((Na hS N8).val i)⁻¹)
  have h3:=hc.dist_triangle (u:=a) (v:=a*c6 b ((Na hS N8).val i) ((Na hS N8).val i)⁻¹)
   (w:=a*(Na hS N8).wordProd ((i,b) :: l))
  rw [Gp];simp only [Ln];rw [← ml];rw [Gp] at h3;rw [← ml] at h3;omega
lemma QB (hS:S.Finite) (N8:Sr S=⊤) (hc:(Si S).Connected) (a b:G):(Si S).dist a b=(Na hS N8).wordLength (a⁻¹*b):=by
 apply ly
 ·obtain ⟨l,hl,hw⟩:=((Na hS N8).wordLength_le_iff (a⁻¹*b)).1 lr
  have h:=Y0 hS N8 hc l a
  rw [hw,mul_inv_cancel_left] at h;exact h.trans hl
 ·obtain ⟨p,hp⟩:=hc.exists_walk_length_eq_dist a b
  obtain ⟨l,hl,hw⟩:=Y1 hS N8 p
  exact ((Na hS N8).wordLength_le_iff (a⁻¹*b)).2 ⟨l,by rw [hl,hp],hw⟩
lemma M4 (h:WordHyperbolic G):Gu G:=by
 obtain ⟨S,hS,hc,δ,CV⟩:=h
 have N8:=Wx hc
 refine ⟨⟨c0 S,Na hS N8,(3*δ+1:ℕ),?_⟩⟩
 intro w x y z
 have hd:∀ a b:G,@dist G (Na hS N8).normedGroup.toPseudoMetricSpace.toDist a b
  =((Si S).dist a b:ℝ):=by
  intro a b;rw [QB hS N8 hc];rfl
 have fp:=Xq hc δ (fun p q r hp hq hr=>CV _ _ _ p q r hp hq hr) w x y z
 simp only [gr,hd]
 have fp':min (((Si S).dist w x:ℝ)+(Si S).dist w y-(Si S).dist x y)
   (((Si S).dist w y:ℝ)+(Si S).dist w z-(Si S).dist y z)
  ≤(((Si S).dist w x:ℝ)+(Si S).dist w z-(Si S).dist x z)
   +2*((3*δ+1:ℕ):ℝ):=by
  have:=(Int.cast_le (R:=ℝ)).2 fp
  push_cast at this ⊢;exact this
 rw [min_div_div_right (by norm_num)]
 linarith
end
end FU
section
namespace OAI
namespace A5.AA
open Equiv
open scoped Classical
variable {A:Type*} [Fn A]
lemma BP (f:Ei A) (n:ℕ) (h:∀ a,(DK f a).card=n):Ft A=n*Ft (B5 f):=by
 classical
 rw [← E1 f]
 have hf (c:B5 f):Ft {a:A // cl f a=c}=n :=by obtain ⟨a,rfl⟩:=BL f c;rw [Hz f a,h a]
 simp [hf,mc]
lemma DS (f:Ei A) (h:Iv f) (DU:∀ a,f a≠a) (a:A):(DK f a).card=2:=by
 apply Ds f a (by omega:0<2)
 ·simpa [pw] using h a
 ·intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [pn,pz,eq_comm]
lemma KX (f:Ei A) (a:A):0 < mi (f:A→ A) a:=mP (f.injective.mem_periodicPts a)
lemma Bp (f:Ei A) (a:A):(DK f a).card=mi (f:A→ A) a:=by
 apply Ds f a (KX f a)
 ·exact il
 ·intro i j hij
  apply Fe;exact ij i.isLt j.isLt hij
lemma Dj (f:Ei A) {a b:A} (DU:a≠b) (hab:f.SameCycle a b):Ft (B5 (Ev a b*f))=Ft (B5 f)+1:=by
 have h:=CM (Ev a b*f) (Gf f DU hab)
 have he:Ev a b*(Ev a b*f)=f :=by rw [← ml,Ea,oe]
 rw [he] at h;exact h.symm
lemma OY (f:Ei A) (s:St A) (h:∀ a,s a (f a)):EP f ≤ s:=by
 intro x y NW;obtain ⟨n,rfl⟩:=NW.exists_nat_pow_eq;clear NW
 induction n with
 | zero=>exact s.refl x
 | succ n ih =>
  rw [po,Eu];exact s.trans ih (h _)
lemma Cd (f g:Ei A):EP (f*g) ≤ A1 f g:=by
 apply OY;intro a;exact (A1 f g).trans
  ((show EP g ≤ A1 f g from lg) ((Em).mpr (Ee g a)))
  ((show EP f ≤ A1 f g from lu) ((Em).mpr (Ee f (g a))))
lemma JZ (f:Ei A) {a b:A} (hab:¬ f.SameCycle a b):A8 (Ev a b*f)+1=A8 f :=by simpa only [A8,cr] using CM f hab
end A5.AA
namespace A5
open Equiv
variable {A:Type*}
lemma GS {f g:Ei A} {l:Li A} (hb:AI f l) (he:∀ z,z∉l→ g z=f z) {a:A} (ha:a∉l) (n:ℕ):(g^n) a=(f^n) a:=by
 have ho (k:ℕ):(f^k) a∉l:=by
  induction k with
  | zero=>exact ha
  | succ k ih =>
   rw [po,Eu];exact (hb.not_mem_iff _).mpr ih
 induction n with
 | zero=>rfl
 | succ n ih=>simp only [po,Eu,ih,he _ (ho n)]
end A5
end OAI
end
section
namespace OAI
namespace A5.BD
namespace Path
variable {V:Type} {M:Metric V} {a b:V}
lemma OQ (p:Path M a b):M.dist a b ≤ p.length :=by simpa only [p.zero,p.last,se] using p.Gd (Nat.zero_le _) lr
lemma Ns (a:V) (F:V→ V→ ℤ):(nil (M:=M) a).integral F=0 :=by simp [integral,nil]
end Path
variable {V:Type} {M:Metric V}
lemma RX (h:C6 M) (a b:V):(DH h a b).length=M.dist a b:=Kr h a b
end A5.BD
end OAI
end
section WD
open OAI.A5.BD
variable {V:Type} {M:Metric V}
def _root_.OAI.A5.BD.Path.Cx {a b c d:V} (p:Path M a b) (ha:a=c) (hb:b=d):Path M c d where
 length:=p.length
 Ah:=p.Ah
 zero:=p.zero.trans ha
 Hv i hi:=(p.Hv i hi).trans hb
 step:=p.step
@[simp] theorem _root_.OAI.A5.BD.Path.castEnds_length {a b c d:V} (p:Path M a b)
 (ha:a=c) (hb:b=d):(p.Cx ha hb).length=p.length:=rf
@[simp] theorem _root_.OAI.A5.BD.Path.castEnds_point {a b c d:V} (p:Path M a b)
 (ha:a=c) (hb:b=d) (k:ℕ):(p.Cx ha hb).Ah k=p.Ah k:=rf
@[simp] theorem _root_.OAI.A5.BD.Path.castEnds_integral {a b c d:V} (p:Path M a b)
 (ha:a=c) (hb:b=d) (F:V→ V→ ℤ) :
 (p.Cx ha hb).integral F=p.integral F:=rf
end WD
namespace Cz
open OAI.A5.BD
section WordMetric
variable {A ι:Type} [Gr A] (P:Go A ι)
def AS:Metric A where
 dist x y:=P.wordLength (x⁻¹*y)
 Us x:=by simp
 symm x y:=by
  have h:(y⁻¹*x)=(x⁻¹*y)⁻¹:=by group
  rw [h,P.wordLength_inv]
 Bn x y z:=by
  have h:x⁻¹*z=(x⁻¹*y)*(y⁻¹*z):=by group
  rw [h]
  exact P.wordLength_mul_le _ _
lemma DA (x y:A):(AS P).dist x y=P.wordLength (x⁻¹*y):=rf
def Kj (x:A) (l:Li (ι × Bo)):Path (AS P) x (x*P.wordProd l) where
 length:=l.length
 Ah k:=x*P.wordProd (l.take k)
 zero:=by simp
 Hv k hk:=by rw [ag hk]
 step k hk:=by
  rw [DA,lk hk,P.wordProd_append]
  have hmul:(x*P.wordProd (l.take k))⁻¹*(x*(P.wordProd (l.take k)*P.wordProd [l[k]])) =
   P.wordProd [l[k]]:=by group
  rw [hmul]
  exact P.wordLength_wordProd_le [l[k]]
lemma Hf:C6 (AS P):=by
 intro x y;obtain ⟨l,hl,GQ⟩:=P.exists_isGeodesic (x⁻¹*y)
 have NW:x*P.wordProd l=y:=by rw [GQ];group
 refine ⟨(Kj P x l).Cx rf NW,?_⟩
 change l.length=P.wordLength (x⁻¹*y);rw [← GQ,hl.eq]
def B8 (x y:A):Path (AS P) x y:=DH (Hf P) x y
lemma DP (x y:A):(B8 P x y).length=P.wordLength (x⁻¹*y):=RX (Hf P) x y
end WordMetric
section LipForm
variable {V:Type} {M:Metric V}
def B2 (F G:V→ ℤ) (x y:V):ℤ:=(F x+F y)*(G y-G x)
lemma R1 (F G:V→ ℤ) (x y:V):B2 F G y x=-B2 F G x y :=by unfold B2;ring
lemma bp (F G:V→ ℤ) (x:V):B2 F G x x=0 :=by unfold B2;ring
lemma NG (F G:V→ ℤ)
  (hF:∀ x y,|F x-F y| ≤ M.dist x y)
  (hG:∀ x y,|G x-G y| ≤ M.dist x y)
  (x y z:V) :
  |B2 F G x y+B2 F G y z+B2 F G z x| ≤
   2*(M.dist x y:ℤ)*(M.dist y z:ℤ):=by
 have he:B2 F G x y+B2 F G y z+B2 F G z x=(F y-F x)*(G z-G y)-(G y-G x)*(F z-F y) :=by unfold B2;ring
 rw [he]
 have mN:|F y-F x| ≤ M.dist x y :=by rw [a2];exact hF x y
 have mL:|G y-G x| ≤ M.dist x y :=by rw [a2];exact hG x y
 have mM:|F z-F y| ≤ M.dist y z :=by rw [a2];exact hF y z
 have mK:|G z-G y| ≤ M.dist y z :=by rw [a2];exact hG y z
 calc
  |(F y-F x)*(G z-G y)-(G y-G x)*(F z-F y)|
  ≤|(F y-F x)*(G z-G y)|+|(G y-G x)*(F z-F y)|:=abs_sub _ _
  _=|F y-F x| *|G z-G y|+|G y-G x| *|F z-F y| :=by rw [au,au]
  _≤(M.dist x y:ℤ)*(M.dist y z:ℤ)+(M.dist x y:ℤ)*(M.dist y z:ℤ):=a3
     (m3 mN mK (an _) (ct _))
     (m3 mL mM (an _) (ct _))
  _=2*(M.dist x y:ℤ)*(M.dist y z:ℤ):=by ring
lemma Hg (F G:V→ ℤ) {a b:V} (p:Path M a b):p.reverse.integral (B2 F G)=-p.integral (B2 F G):=by
 unfold Path.integral;change ∑ i∈rn p.length,B2 F G (p.reverse.Ah i) (p.reverse.Ah (i+1))=-(∑ i∈rn p.length,B2 F G (p.Ah i) (p.Ah (i+1)));rw [← sN,← Finset.sum_range_reflect];apply su rf;intro i hi
 have hi':i < p.length:=mr.mp hi
 have h1:p.reverse.Ah (p.length-1 - i)=p.Ah (i+1) :=by change p.Ah (p.length-(p.length-1 - i))=p.Ah (i+1);congr 1;omega
 have h2:p.reverse.Ah (p.length-1 - i+1)=p.Ah i :=by change p.Ah (p.length-(p.length-1 - i+1))=p.Ah i;congr 1;omega
 rw [h1,h2,R1]
lemma HC (F G:V→ ℤ)
  (hF:∀ x y,|F x-F y| ≤ M.dist x y)
  (hG:∀ x y,|G x-G y| ≤ M.dist x y)
  {x:V} (p:Path M x x) :
  |p.integral (B2 F G)|≤2*(p.length:ℤ)*(p.length:ℤ):=by
 have iZ:p.integral (B2 F G)=∑ i∈rn p.length,(B2 F G x (p.Ah i)+B2 F G (p.Ah i) (p.Ah (i+1))+B2 F G (p.Ah (i+1)) x):=by
  have hsum:(∑ i∈rn p.length,(B2 F G x (p.Ah i)+B2 F G (p.Ah (i+1)) x))=0:=by
   have Zx:∀ i,B2 F G x (p.Ah i)+B2 F G (p.Ah (i+1)) x=B2 F G x (p.Ah i)-B2 F G x (p.Ah (i+1)) :=by intro i;rw [R1 F G (p.Ah (i+1)) x];ring
   simp_rw [Zx]
   rw [Finset.sum_range_sub' (fun i=>B2 F G x (p.Ah i)) p.length,p.zero,p.last,sf]
  unfold Path.integral
  have Jv:(∑ i∈rn p.length,(B2 F G x (p.Ah i)+B2 F G (p.Ah i) (p.Ah (i+1))+B2 F G (p.Ah (i+1)) x))=(∑ i∈rn p.length,B2 F G (p.Ah i) (p.Ah (i+1)))+(∑ i∈rn p.length,(B2 F G x (p.Ah i)+B2 F G (p.Ah (i+1)) x)) :=by rw [← sa];apply su rf;intro i _;ring
  rw [Jv,hsum,ar]
 rw [iZ]
 calc
  |∑ i∈rn p.length,
    (B2 F G x (p.Ah i)+B2 F G (p.Ah i) (p.Ah (i+1))+B2 F G (p.Ah (i+1)) x)|
  ≤∑ i∈rn p.length,
     |B2 F G x (p.Ah i)+B2 F G (p.Ah i) (p.Ah (i+1)) +
      B2 F G (p.Ah (i+1)) x|:=a1 _ _
  _≤∑ _i∈rn p.length,(2*(p.length:ℤ)):=by
    apply sm;intro i hi
    have hi':i < p.length:=mr.mp hi
    have Uu:=NG (M:=M) F G hF hG x (p.Ah i) (p.Ah (i+1))
    have k6:(M.dist x (p.Ah i):ℤ) ≤ p.length:=by
     have:=p.Gd (Nat.zero_le i) (by omega)
     rw [p.zero] at this
     exact_mod_cast (this.trans (by omega:i-0 ≤ p.length))
    have lS:(M.dist (p.Ah i) (p.Ah (i+1)):ℤ)≤1 :=by exact_mod_cast p.step i hi'
    have hle:2*(M.dist x (p.Ah i):ℤ)*(M.dist (p.Ah i) (p.Ah (i+1)):ℤ)≤2*(p.length:ℤ)*1:=by
     apply m3
     ·linarith
     ·exact lS
     ·exact ct _
     ·linarith [ct (α:=ℤ) p.length]
    linarith
  _=2*(p.length:ℤ)*(p.length:ℤ) :=by rw [sn,Finset.card_range,nm];ring
lemma Td {x:V} (p:Path M x x) {s:ℕ} (hs:s ≤ p.length) (F:V→ V→ ℤ):((p.sub s p.length hs lr).append ((p.sub 0 s (Nat.zero_le s) hs).Cx (p.zero.trans p.last.symm) rf)).integral F=p.integral F:=by
 have h1:(p.sub s p.length hs lr).integral F=∑ i∈rn (p.length-s),F (p.Ah (s+i)) (p.Ah (s+i+1)):=by
  unfold Path.integral;apply su rf;intro i hi
  have hi':i < p.length-s:=mr.mp hi
  rw [p.Hu hs lr (by omega),p.Hu hs lr (by omega)]
  rw [aa]
 have h2:(p.sub 0 s (Nat.zero_le s) hs).integral F=∑ i∈rn s,F (p.Ah i) (p.Ah (i+1)):=by
  unfold Path.integral;apply su rf;intro i hi
  have hi':i < s:=mr.mp hi
  rw [p.Hu (Nat.zero_le s) hs (by omega),p.Hu (Nat.zero_le s) hs (by omega)]
  simp
 rw [Path.C2,Path.castEnds_integral,h1,h2,a7];unfold Path.integral
 have hlen:p.length=s+(p.length-s):=by omega
 conv_rhs=>rw [hlen,sB]
lemma N1 (F G:V→ ℤ) {a b:V} (p1:Path M a b) (p2:Path M b a) (γ:Path M a b):(p1.append p2).integral (B2 F G)=(p1.append γ.reverse).integral (B2 F G)+(γ.append p2).integral (B2 F G) :=by rw [Path.C2,Path.C2,Path.C2,Hg F G γ];ring
end LipForm
section HyperbolicLipBound
variable {A ι:Type} [Gr A] (P:Go A ι)
lemma PC {δ:ℝ} (hP:P.IsHyperbolicWith δ) {t:ℕ} (ht:2*δ<(t:ℝ)) {x u y v:A} (jU:P.wordLength (u⁻¹*y) ≤ t) (jQ:P.wordLength (y⁻¹*v) ≤ t) (kG:P.wordLength (x⁻¹*u) ≤ P.wordLength (x⁻¹*y)) (kA:P.wordLength (x⁻¹*v) ≤ P.wordLength (x⁻¹*y)):P.wordLength (u⁻¹*v)<2*t:=by
 have Uu:P.wordLength (u⁻¹*v) ≤ P.wordLength (u⁻¹*y)+P.wordLength (y⁻¹*v):=by
  have h:u⁻¹*v=(u⁻¹*y)*(y⁻¹*v):=by group
  rw [h];exact P.wordLength_mul_le _ _
 by_contra ek
 push Nt at ek
 have h1:P.wordLength (u⁻¹*y)=t:=by omega
 have h2:P.wordLength (y⁻¹*v)=t:=by omega
 have h3:P.wordLength (u⁻¹*v)=2*t:=by omega
 have WH:=hP y u x v
 let _:=P.normedGroup
 have gd:∀ a b:A,dist a b=(P.wordLength (a⁻¹*b):ℝ):=fun _ _=>rf
 have hsymm:∀ a b:A,P.wordLength (a⁻¹*b)=P.wordLength (b⁻¹*a):=fun a b =>
  (AS P).symm a b
 simp only [gr,gd] at WH;rw [hsymm y u,hsymm y x,hsymm u x] at WH;rw [h1,h2,h3] at WH
 have n1:(P.wordLength (x⁻¹*u):ℝ)≤(P.wordLength (x⁻¹*y):ℝ):=by exact_mod_cast kG
 have n0:(P.wordLength (x⁻¹*v):ℝ)≤(P.wordLength (x⁻¹*y):ℝ):=by exact_mod_cast kA
 have g3:((t:ℝ) / 2)≤((t:ℝ)+(P.wordLength (x⁻¹*y):ℝ)-(P.wordLength (x⁻¹*u):ℝ)) / 2:=by linarith
 have g0:((t:ℝ) / 2)≤((P.wordLength (x⁻¹*y):ℝ)+(t:ℝ)-(P.wordLength (x⁻¹*v):ℝ)) / 2:=by linarith
 have YC:(t:ℝ) / 2 ≤ min (((t:ℝ)+(P.wordLength (x⁻¹*y):ℝ)-(P.wordLength (x⁻¹*u):ℝ)) / 2)
    (((P.wordLength (x⁻¹*y):ℝ)+(t:ℝ)-(P.wordLength (x⁻¹*v):ℝ)) / 2) :=
  le_min g3 g0
 have hzero:((t:ℝ)+(t:ℝ)-((2*t:ℕ):ℝ)) / 2=0:=by push_cast;ring
 rw [hzero] at WH;linarith
lemma GV {δ:ℝ} (hP:P.IsHyperbolicWith δ)
  (F G:A→ ℤ)
  (hF:∀ x y,|F x-F y|≤(AS P).dist x y)
  (hG:∀ x y,|G x-G y|≤(AS P).dist x y) :
  let t:=max 1 (c8 (2*δ)+1)
  ∀ (x:A) (p:Path (AS P) x x),
   |p.integral (B2 F G)|≤((32*t*t:ℕ):ℤ)*p.length:=by
 intro t
 have db:1 ≤ t:=l1 _ _
 have fw:2*δ<(t:ℝ):=by
  have h1:(c8 (2*δ)+1:ℕ) ≤ t:=le_max_right _ _
  have h2:2*δ≤(c8 (2*δ):ℝ):=Nat.le_ceil _
  have h3:((c8 (2*δ)+1:ℕ):ℝ)≤(t:ℝ):=by exact_mod_cast h1
  push_cast at h3;linarith
 suffices g4:∀ L:ℕ,∀ (x:A) (p:Path (AS P) x x),p.length ≤ L→ |p.integral (B2 F G)|≤((32*t*t:ℕ):ℤ)*p.length by
  intro x p;exact g4 p.length x p lr
 intro L
 induction L using sg with
 | h L ih =>
  intro x p ns
  by_cases X0:p.length≤2*t
  ·have hq:=HC (M:=AS P) F G hF hG p
   have hlen:(p.length:ℤ)≤2*t:=by exact_mod_cast X0
   have h0:(0:ℤ)≤(p.length:ℤ):=ct _
   have h1:2*(p.length:ℤ)*(p.length:ℤ)≤4*(t:ℤ)*(p.length:ℤ) :=by nlinarith
   have ii:(1:ℤ) ≤ t:=by exact_mod_cast db
   have h2:4*(t:ℤ)≤((32*t*t:ℕ):ℤ) :=by push_cast;nlinarith
   nlinarith
  ·push Nt at X0
   have Ou:0 < p.length:=by omega
   have DU:(rn p.length).Nonempty:=⟨0,mr.mpr Ou⟩
   obtain ⟨m,dD,dE⟩:=Finset.exists_max_image (rn p.length) (fun i=>(AS P).dist x (p.Ah i)) DU
   have kp:m < p.length:=mr.mp dD
   let s:ℕ:=if t ≤ m then m-t else p.length+m-t
   have SO:s ≤ p.length :=by dsimp [s];split_ifs <;> omega
   let p1:=p.sub s p.length SO lr
   let p2:Path (AS P) (p.Ah p.length) (p.Ah s) :=
    (p.sub 0 s (Nat.zero_le s) SO).Cx (p.zero.trans p.last.symm) rf
   let p':Path (AS P) (p.Ah s) (p.Ah s):=p1.append p2
   have i2:p'.length=p.length :=by change (p.length-s)+s=p.length;omega
   have aS:p'.integral (B2 F G)=p.integral (B2 F G):=Td p SO (B2 F G)
   have aR:∀ j,j ≤ p'.length→ ∃ i < p.length,p'.Ah j=p.Ah i:=by
    intro j hj
    by_cases nw:j < p.length-s
    ·refine ⟨s+j,by omega,?_⟩
     have h:=p1.EQ p2 (by change j ≤ p.length-s;omega)
     rw [h]
     exact p.Hu SO lr (by omega)
    ·have nv:p.length-s ≤ j:=by omega
     by_cases lw:j=p'.length
     ·refine ⟨s % p.length,m0 _ Ou,?_⟩
      rw [lw,p'.last]
      by_cases gP:s=p.length
      ·rw [gP,m4,p.last,p.zero]
      ·rw [md (by omega)]
     ·refine ⟨j-(p.length-s),by omega,?_⟩
      have WU:p1.length+(j-(p.length-s))=j :=by change (p.length-s)+(j-(p.length-s))=j;omega
      have h:=p1.E3 p2 (j-(p.length-s))
      rw [WU] at h;rw [h,Path.castEnds_point]
      simpa using p.Hu (Nat.zero_le s) SO (by omega)
   have fS:p'.Ah t=p.Ah m:=by
    by_cases ZT:t ≤ m
    ·have fD:s=m-t:=ip ZT
     have h1:t ≤ p1.length:=by change t ≤ p.length-s;omega
     rw [p1.EQ p2 h1]
     have:=p.Hu SO lr h1
     rw [this];congr 1;omega
    ·have fD:s=p.length+m-t:=ie ZT
     have h1:p1.length+m=t:=by change (p.length-s)+m=t;omega
     have h2:=p1.E3 p2 m
     rw [h1] at h2;rw [h2,Path.castEnds_point]
     simpa using p.Hu (Nat.zero_le s) SO (by omega)
   have Wg:∀ j,j ≤ p'.length→ P.wordLength (x⁻¹*p'.Ah j) ≤ P.wordLength (x⁻¹*p'.Ah t) :=by intro j hj;obtain ⟨i,hi,heq⟩:=aR j hj;rw [heq,fS];exact dE i (mr.mpr hi)
   have Nc:2*t ≤ p'.length:=by omega
   let u:=p'.Ah 0
   let y:=p'.Ah t
   let v:=p'.Ah (2*t)
   have jU:P.wordLength (u⁻¹*y) ≤ t :=by simpa [u,y,DA] using p'.Gd (Nat.zero_le t) (by omega)
   have jQ:P.wordLength (y⁻¹*v) ≤ t:=by
    have:=p'.Gd (i:=t) (j:=2*t) (by omega) Nc
    simpa [y,v,DA,show 2*t-t=t by omega] using this
   have dk:P.wordLength (u⁻¹*v)<2*t:=PC P hP fw jU jQ
     (Wg 0 (Nat.zero_le _)) (Wg (2*t) Nc)
   let γ:=B8 P u v
   have hγ_len:γ.length<2*t :=by rw [DP];exact dk
   let head:Path (AS P) u v:=p'.sub 0 (2*t) (Nat.zero_le _) Nc
   let tail:Path (AS P) v u :=
    (p'.sub (2*t) p'.length Nc lr).Cx rf (p'.last.trans p'.zero.symm)
   have Y7:p'.integral (B2 F G)=(head.append tail).integral (B2 F G):=by
    have h1:head.integral (B2 F G)=∑ i∈rn (2*t),B2 F G (p'.Ah i) (p'.Ah (i+1)):=by
     unfold Path.integral;apply su rf;intro i hi
     have hi':i<2*t:=mr.mp hi
     simpa [head] using cA (B2 F G)
      (p'.Hu (Nat.zero_le _) Nc (k:=i) (by omega))
      (p'.Hu (Nat.zero_le _) Nc (k:=i+1) (by omega))
    have h2:(p'.sub (2*t) p'.length Nc lr).integral (B2 F G)=∑ i∈rn (p'.length-2*t),B2 F G (p'.Ah (2*t+i)) (p'.Ah (2*t+i+1)):=by
     unfold Path.integral;apply su rf;intro i hi
     have hi':i < p'.length-2*t:=mr.mp hi
     have:=cA (B2 F G)
      (p'.Hu Nc lr (k:=i) (by omega))
      (p'.Hu Nc lr (k:=i+1) (by omega))
     simpa [aa] using this
    rw [Path.C2 head tail,Path.castEnds_integral,h1,h2];unfold Path.integral
    have hlen:p'.length=2*t+(p'.length-2*t):=by omega
    conv_lhs=>rw [hlen,sB]
   have Jv:=N1 (M:=AS P) F G head tail γ
   let qloop:Path (AS P) u u:=head.append γ.reverse
   let ploop:Path (AS P) u u:=γ.append tail
   have dp:qloop.length≤4*t :=by change 2*t-0+γ.length≤4*t;omega
   have gB:|qloop.integral (B2 F G)|≤((32*t*t:ℕ):ℤ):=by
    have hq:=HC (M:=AS P) F G hF hG qloop
    have jX:(qloop.length:ℤ)≤4*t:=by exact_mod_cast dp
    have h0:0≤(qloop.length:ℤ):=ct _
    have hmul:(qloop.length:ℤ)*(qloop.length:ℤ)≤(4*t:ℤ)*(4*t:ℤ):=m3 jX jX h0 (by linarith)
    push_cast;linarith
   have Y6:tail.length=p'.length-2*t:=rf
   have U0:ploop.length < p.length :=by change γ.length+tail.length < p.length;rw [Y6];omega
   have bq:|ploop.integral (B2 F G)| ≤
     ((32*t*t:ℕ):ℤ)*ploop.length :=
    ih ploop.length (by omega) u ploop lr
   have hploop_len':(ploop.length:ℤ)+1 ≤ p.length:=by exact_mod_cast U0
   have ks:|p.integral (B2 F G)| ≤
     |qloop.integral (B2 F G)|+|ploop.integral (B2 F G)|:=by
    rw [← aS,Y7,Jv];exact a0 _ _
   have UY:(0:ℤ)≤((32*t*t:ℕ):ℤ):=ct _
   nlinarith
def EZ (x:A):(l:Li A)→ Path (AS P) x (x*l.prod)
 | []=>(Path.nil x).Cx rf (mo x).symm
 | a :: l =>
  (B8 P x (x*a)).append
   ((EZ (x*a) l).Cx rf (by rw [Lr,ml]))
lemma Pz (x:A) (l:Li A):(EZ P x l).length=(l.map P.wordLength).sum:=by
 induction l generalizing x with
 | nil=>rfl
 | cons a l ih =>
  change (B8 P x (x*a)).length+(EZ P (x*a) l).length=P.wordLength a+(l.map P.wordLength).sum;rw [DP,ih]
  have h:x⁻¹*(x*a)=a:=by group
  rw [h]
lemma VS (x:A) (l:Li A) (F:A→ A→ ℤ):(EZ P x l).integral F=∑ k:Fi l.length,(B8 P (x*(l.take k.val).prod) (x*(l.take k.val).prod*l[k.val])).integral F:=by
 induction l generalizing x with
 | nil =>
  change (Path.nil (M:=AS P) x).integral F=0;exact Path.Ns x F
 | cons a l ih =>
  change ((B8 P x (x*a)).append ((EZ P (x*a) l).Cx rf _)).integral F=_;rw [Path.C2,Path.castEnds_integral,ih (x*a)];simp only [Ln,Fc]
  have UM:∀ a₁ a₂ b₁ b₂:A,a₁=a₂→ b₁=b₂→ (B8 P a₁ b₁).integral F=(B8 P a₂ b₂).integral F :=by rintro _ _ _ _ rfl rfl;rfl
  congr 1
  ·exact UM _ _ _ _ (by simp) (by simp)
  ·apply su rf
   intro k _;exact UM _ _ _ _
    (by simp [Lk,Lr,ml])
    (by simp [Lk,Lr,ml])
lemma Ui {δ:ℝ} (hP:P.IsHyperbolicWith δ)
  (F G:A→ ℤ)
  (hF:∀ x y,|F x-F y|≤(AS P).dist x y)
  (hG:∀ x y,|G x-G y|≤(AS P).dist x y)
  (x:A) (l:Li A) (hl:l.prod=1) :
  let t:=max 1 (c8 (2*δ)+1)
  |(EZ P x l).integral (B2 F G)| ≤
   ((32*t*t:ℕ):ℤ)*(l.map P.wordLength).sum:=by
 intro t
 have KS:=GV P hP F G hF hG x
  ((EZ P x l).Cx rf (by rw [hl,mo]))
 simpa only [Path.castEnds_integral,Path.castEnds_length,Pz] using KS
end HyperbolicLipBound
end Cz
namespace Cz
open Equiv OAI.A5.AA
open scoped BigOperators Classical
section CycleProd
variable {D A:Type*} [Fn D] [Gr A]
def Bd (f:Ei D) (c:D→ A) (d:D):Li A:=Lt fun k:Fi (mi f d)=>c ((f ^ (k:ℕ)) d)
def Ai (f:Ei D) (c:D→ A) (d:D):A:=(Bd f c d).prod
omit [Fn D] in
lemma DY (f:Ei D) (k:ℕ) (d:D):(f ^ k) d=f^[k] d:=by
 induction k with
 | zero=>rfl
 | succ k ih =>
  rw [po,Eu,ih,iy]
lemma Az (f:Ei D) (d:D):0 < mi f d:=KX f d
lemma Ag (f:Ei D) (d:D):(f ^ mi f d) d=d :=by rw [DY];exact il
lemma A9 (f:Ei D) (d:D) {k:ℕ} (Pk:0 < k) (Ul:k < mi f d):(f ^ k) d≠d:=by
 rw [DY];intro h
 have hle:mi f d ≤ k:=FI Pk h
 omega
lemma Ap (f:Ei D) (d:D) {m:ℕ} (iC:0 < m) (M1:(f ^ m) d=d) (YC:∀ k,0 < k→ k < m→ (f ^ k) d≠d):mi f d=m:=by
 have hper':IP f m d :=by change f^[m] d=d;rw [← DY];exact M1
 have hle:mi f d ≤ m:=FI iC hper'
 have Ou:=Az f d
 by_contra DU
 have LE:mi f d < m:=l6 hle DU
 exact YC _ Ou LE (Ag f d)
lemma ED (f:Ei D) (d:D):mi f (f d)=mi f d:=by
 apply Ap f (f d) (Az f d)
 ·rw [← Eu,← ps,po,Eu,Ag]
 ·intro k Pk Ul heq
  have h1:f ((f ^ k) d)=f d :=by simpa only [← Eu,← po,ps] using heq
  exact A9 f d Pk Ul (f.injective h1)
lemma Ix (l:Li A):(l.rotate 1).prod=1↔l.prod=1:=by
 cases l with
 | nil=>simp
 | cons a t =>
  simp only [LO,List.rotate_zero,ld,Lr,List.prod_nil,mo];constructor
  ·intro h
   have h1:t.prod=a⁻¹:=eo h
   rw [h1,m6]
  ·intro h
   have h1:t.prod=a⁻¹:=eq_inv_of_mul_eq_one_right h
   rw [h1,iv]
lemma Tg (f:Ei D) (c:D→ A) (d:D):Bd f c (f d)=(Bd f c d).rotate 1:=by
 unfold Bd
 have hm:=ED f d
 have Ou:=Az f d
 apply Lx
 ·simp [hm]
 ·intro i UJ XS
  have hi:i < mi f d:=by simpa [hm] using UJ
  simp only [Lg,LA,Ll]
  have J9:(i+1) % mi f d=if i+1 < mi f d then i+1 else 0:=by
   split_ifs with LE
   ·exact md LE
   ·have heq:i+1=mi f d:=by omega
    rw [heq,m4]
  rw [J9]
  split_ifs with LE
  ·rw [← Eu,← ps]
  ·have heq:i+1=mi f d:=by omega
   rw [← Eu,← ps,heq,Ag,pz,Er]
lemma KG (f:Ei D) (c:D→ A) (d:D):Ai f c (f d)=1↔Ai f c d=1 :=by unfold Ai;rw [Tg,Ix]
lemma Mw (f:Ei D) (c:D→ A) (d:D) (k:ℕ):Ai f c ((f ^ k) d)=1↔Ai f c d=1:=by
 induction k with
 | zero=>simp
 | succ k ih =>
  rw [po,Eu,KG,ih]
lemma A2 (f:Ei D) (a b:D):f.SameCycle a b↔∃ k:ℕ,(f ^ k) a=b:=by
 constructor
 ·intro h
  obtain ⟨n,rfl⟩:=h
  have hm:=Az f a
  let m:ℤ:=mi f a
  have iC:0 < m:=Int.natCast_pos.mpr hm
  let r:ℕ:=(n % m).toNat
  refine ⟨r,?_⟩
  have hr:(r:ℤ)=n % m:=Int.toNat_of_nonneg (Int.emod_nonneg n (ne_of_gt iC))
  have hdiv:n=(r:ℤ)+m*(n / m) :=by rw [hr,a7];exact (Int.mul_ediv_add_emod n m).symm
  have dt:∀ q:ℤ,(f ^ (m*q)) a=a:=by
   intro q;rw [zpow_mul]
   have h1:(f ^ m) a=a :=by simpa [m,zo] using Ag f a
   have h2:∀ t:ℕ,((f ^ m) ^ t) a=a:=by
    intro t
    induction t with
    | zero=>rfl
    | succ t iht=>rw [po,Eu,iht,h1]
   cases q with
   | ofNat t=>simpa [zo] using h2 t
   | negSucc t =>
    have hinv:((f ^ m)⁻¹) a=a :=by apply (f ^ m).injective;change (f ^ m) ((f ^ m).symm a)=(f ^ m) a;rw [(f ^ m).apply_symm_apply,h1]
    have h3:∀ t:ℕ,(((f ^ m)⁻¹) ^ t) a=a:=by
     intro t
     induction t with
     | zero=>rfl
     | succ t iht=>rw [po,Eu,iht,hinv]
    simpa [zpow_negSucc,← inv_pow] using h3 (t+1)
  have BU:(f ^ n) a=(f ^ (r:ℤ)) a :=by rw [hdiv,zpow_add,Eu,dt]
  rw [BU,zo]
 ·rintro ⟨k,rfl⟩
  exact ⟨k,by rw [zo]⟩
lemma Aw (f:Ei D) (c:D→ A) {a b:D} (h:f.SameCycle a b):Ai f c b=1↔Ai f c a=1 :=by obtain ⟨k,rfl⟩:=(A2 f a b).mp h;exact Mw f c a k
lemma NU (f:Ei D) (c:D→ A) {d:D} (h:f d=d):Ai f c d=c d:=by
 have hm:mi f d=1:=by
  apply Ap f d oo (by simpa using h)
  intro k Pk WG;omega
 unfold Ai Bd;rw [hm];simp
lemma DN (f:Ei D) (c:D→ A) {d₁ d₂:D} (DU:d₁≠d₂) (h1:f d₁=d₂) (h2:f d₂=d₁):Ai f c d₁=c d₁*c d₂:=by
 have hm:mi f d₁=2:=by
  apply Ap f d₁ (by omega)
  ·rw [pw,Eu,h1,h2]
  ·intro k Pk XR
   have hk:k=1:=by omega
   subst hk;simpa [h1] using DU.symm
 unfold Ai Bd;rw [hm,LF,LF,List.ofFn_zero];simp [h1]
lemma H5 (f:Ei D) (c:D→ A) {a b z:D} (ha:¬ f.SameCycle z a) (hb:¬ f.SameCycle z b):Ai (Ev a b*f) c z=Ai f c z:=by
 let f':=Ev a b*f
 have hpow:∀ k:ℕ,(f' ^ k) z=(f ^ k) z:=by
  intro k
  induction k with
  | zero=>rfl
  | succ k ih =>
   rw [po,Eu,ih]
   have My:f.SameCycle z ((f ^ (k+1)) z):=(A2 f z _).mpr ⟨k+1,rf⟩
   have BU:f' ((f ^ k) z)=Ev a b ((f ^ (k+1)) z) :=by dsimp only [f'];rw [Eu,po,Eu]
   rw [BU]
   exact Es (fun h=>ha (h ▸ My)) (fun h=>hb (h ▸ My))
 have hm:mi f' z=mi f z:=by
  apply Ap f' z (Az f z)
  ·rw [hpow,Ag]
  ·intro k Pk Ul
   rw [hpow];exact A9 f z Pk Ul
 change (Bd f' c z).prod=(Bd f c z).prod;congr 1;unfold Bd;apply Lx
 ·simp only [Ll];exact hm
 ·intro i UJ XS
  simp only [Lg];rw [hpow]
lemma Gs (f:Ei D) (c:D→ A) {a b:D} (hab:¬ f.SameCycle a b):Ai (Ev a b*f) c a=Ai f c a*Ai f c b:=by
 let f':=Ev a b*f
 let m₁:=mi f a
 let m₂:=mi f b
 have hm₁:0 < m₁:=Az f a
 have hm₂:0 < m₂:=Az f b
 have h1:∀ k,k < m₁→ (f' ^ k) a=(f ^ k) a:=by
  intro k
  induction k with
  | zero=>intro _;rfl
  | succ k ih =>
   intro hk
   rw [po,Eu,ih (by omega)]
   have BU:f' ((f ^ k) a)=Ev a b ((f ^ (k+1)) a) :=by dsimp only [f'];rw [Eu,po,Eu]
   rw [BU]
   have W3:(f ^ (k+1)) a≠a:=A9 f a (Nat.succ_pos k) hk
   have YU:(f ^ (k+1)) a≠b :=by intro h;exact hab ((A2 f a b).mpr ⟨k+1,h⟩)
   exact Es W3 YU
 have g7:(f' ^ m₁) a=b:=by
  have bM:m₁=(m₁ - 1)+1:=by omega
  conv_lhs=>rw [bM,po,Eu,h1 (m₁ - 1) (by omega)]
  have BU:f' ((f ^ (m₁ - 1)) a)=Ev a b ((f ^ ((m₁ - 1)+1)) a) :=by dsimp only [f'];rw [Eu,po,Eu]
  rw [BU,← bM,Ag,Ep]
 have h2:∀ j,j < m₂→ (f' ^ (m₁+j)) a=(f ^ j) b:=by
  intro j
  induction j with
  | zero=>intro _;simpa using g7
  | succ j ih =>
   intro hj
   rw [← aa,po,Eu,ih (by omega)]
   have BU:f' ((f ^ j) b)=Ev a b ((f ^ (j+1)) b) :=by dsimp only [f'];rw [Eu,po,Eu]
   rw [BU]
   have YU:(f ^ (j+1)) b≠b:=A9 f b (Nat.succ_pos j) hj
   have W3:(f ^ (j+1)) b≠a :=by intro h;exact hab ((A2 f b a).mpr ⟨j+1,h⟩).symm
   exact Es W3 YU
 have MD:(f' ^ (m₁+m₂)) a=a:=by
  have g5:m₂=(m₂ - 1)+1:=by omega
  have WU:m₁+m₂=(m₁+(m₂ - 1))+1:=by omega
  rw [WU,po,Eu,h2 (m₂ - 1) (by omega)]
  have BU:f' ((f ^ (m₂ - 1)) b)=Ev a b ((f ^ ((m₂ - 1)+1)) b) :=by dsimp only [f'];rw [Eu,po,Eu]
  rw [BU,← g5,Ag,El]
 have hm':mi f' a=m₁+m₂:=by
  apply Ap f' a (by omega) MD
  intro k Pk Ul
  by_cases LE:k < m₁
  ·rw [h1 k LE]
   exact A9 f a Pk LE
  ·have n7:m₁ ≤ k:=by omega
   have Ip:k=m₁+(k-m₁):=by omega
   rw [Ip,h2 (k-m₁) (by omega)]
   intro h;exact hab ((A2 f b a).mpr ⟨k-m₁,h⟩).symm
 have TB:Bd f' c a=Bd f c a ++ Bd f c b:=by
  unfold Bd;apply Lx
  ·simp only [Ll,L5];exact hm'
  ·intro i UJ XS
   have hi:i < m₁+m₂ :=by rw [Ll] at UJ;exact hm' ▸ UJ
   simp only [Lg,List.getElem_append,Ll]
   split_ifs with LE
   ·rw [h1 i LE]
   ·have Ip:i=m₁+(i-m₁):=by omega
    conv_lhs=>rw [Ip,h2 (i-m₁) (by omega)]
 change (Bd f' c a).prod=(Bd f c a).prod*(Bd f c b).prod;rw [TB,ld]
lemma Gq (f:Ei D) (c:D→ A) {a b:D} (DU:a≠b) (hab:f.SameCycle a b):Ai f c a=Ai (Ev a b*f) c a*Ai (Ev a b*f) c b:=by
 let f':=Ev a b*f
 have HT:¬ f'.SameCycle a b:=Gf f DU hab
 have hinv:Ev a b*f'=f :=by dsimp [f'];rw [← ml,Ea,oe]
 have hm:=Gs f' c HT
 rwa [hinv] at hm
lemma G4 (f:Ei D) (c:D→ A) (p:D→ Prop) (hp:∀ d,p (f d)↔p d) (x:{d:D // p d}):Ai (f.subtypePerm hp) (fun y=>c y.val) x=Ai f c x.val:=by
 let g:=f.subtypePerm hp
 have hpow:∀ k:ℕ,((g ^ k) x).val=(f ^ k) x.val:=by
  intro k
  induction k with
  | zero=>rfl
  | succ k ih =>
   rw [po,Eu,po,Eu];exact cn f ih
 have hm:mi g x=mi f x.val:=by
  apply Ap g x (Az f x.val)
  ·apply Su;rw [hpow,Ag]
  ·intro k Pk Ul heq
   exact A9 f x.val Pk Ul
    ((hpow k).symm.trans (cn Sb heq))
 change (Bd g (fun y=>c y.val) x).prod=(Bd f c x.val).prod
 congr 1;unfold Bd;apply Lx
 ·simp only [Ll];exact hm
 ·intro i UJ XS
  simp only [Lg];rw [hpow]
end CycleProd
section EulerBounds
variable {D:Type*} [Fn D]
open scoped Classical
lemma Bh (f:Ei D):A8 f=Ft (B5 f) :=by simpa [A8] using cr (α:=B5 f)
lemma JG (f:Ei D) (k:ℕ) (hk:∀ d:D,k ≤ mi f d):k*A8 f ≤ Ft D:=by
 have hsum:=E1 f
 rw [← hsum,Bh]
 calc
  k*Ft (B5 f)=∑ _c:B5 f,k :=by rw [sn,cd,s4,mc]
  _≤∑ c:B5 f,Ft {a:D // cl f a=c} :=by apply sm;intro c _;obtain ⟨d,rfl⟩:=BL f c;rw [Hz,Bp];exact hk d
lemma JC (f:Ei D) (c₀:B5 f) (ek:∀ d:D,cl f d≠c₀→ 2 ≤ mi f d):2*A8 f ≤ Ft D+1:=by
 have hsum:=E1 f
 have hle:∑ c:B5 f,(if c=c₀ then 1 else 2) ≤
   ∑ c:B5 f,Ft {a:D // cl f a=c}:=by
  apply sm;intro c _;obtain ⟨d,rfl⟩:=BL f c;rw [Hz,Bp]
  split_ifs with heq
  ·exact Az f d
  ·exact ek d heq
 rw [hsum] at hle
 have CW:(∑ c:B5 f,(if c=c₀ then (1:ℕ) else 2))+1=2*A8 f:=by
  have Jv:∑ c:B5 f,(if c=c₀ then (1:ℕ) else 2)=1+∑ c∈ui.erase c₀,(2:ℕ) :=by rw [← a6 _ _ (me c₀)];simp only [iu];congr 1;apply su rf;intro c hc;simp [nf hc]
  rw [Jv,sn,c9 (me c₀),cd,s4,← Bh]
  have Ou:0 < A8 f :=by rw [Bh];exact Fintype.card_pos_iff.mpr ⟨c₀⟩
  omega
 omega
lemma JX (f:Ei D) (S:Fs D) (ek:∀ d:D,(∀ s∈S,¬ f.SameCycle d s)→ 3 ≤ mi f d):3*A8 f ≤ Ft D+2*S.card:=by
 let Yt:Fs (B5 f):=S.image (cl f)
 have eD:Yt.card ≤ S.card:=ck
 have hsum:=E1 f
 have hle:∑ c:B5 f,(if c∈Yt then 1 else 3) ≤
   ∑ c:B5 f,Ft {a:D // cl f a=c}:=by
  apply sm;intro c _;obtain ⟨d,rfl⟩:=BL f c;rw [Hz,Bp]
  split_ifs with Ek
  ·exact Az f d
  ·apply ek d
   intro s hs My;apply Ek;exact mg.mpr ⟨s,hs,(CF f s d).mpr My.symm⟩
 rw [hsum] at hle
 have CW:(∑ c:B5 f,(if c∈Yt then (1:ℕ) else 3))+2*Yt.card=3*A8 f:=by
  have WU:∑ c:B5 f,((if c∈Yt then (1:ℕ) else 3)+(if c∈Yt then 2 else 0))=∑ _c:B5 f,(3:ℕ) :=by apply su rf;intro c _;split_ifs <;> omega
  rw [sa] at WU
  have h2:∑ c:B5 f,(if c∈Yt then (2:ℕ) else 0)=2*Yt.card:=by
   rw [← sv]
   have jp:ui.filter (fun c:B5 f=>c∈Yt)=Yt :=by ext c;simp
   rw [jp,sn,s4,mc]
  have h3:∑ _c:B5 f,(3:ℕ)=3*A8 f :=by rw [sn,cd,s4,mc,Bh]
  rw [h2,h3] at WU;exact WU
 omega
lemma H6 (r:Ei D) (A0:D→ Bo) (EH:∀ d,A0 (r d)=!A0 d):Ft D=2*Ft {d:D // A0 d=true}∧Ft {d:D // A0 d=false}=Ft {d:D // A0 d=true}:=by
 let e:{d:D // A0 d=true} ≃ {d:D // A0 d=false} :=
  {toFun:=fun x=>⟨r x.val,by rw [EH,x.property];rfl⟩
   invFun:=fun y=>⟨r.symm y.val,by
    have h:=EH (r.symm y.val)
    rw [r.apply_symm_apply,y.property] at h
    cases hb : A0 (r.symm y.val) <;> simp [hb] at h ⊢⟩
   left_inv:=fun x=>Su (r.symm_apply_apply x.val)
   right_inv:=fun y=>Su (r.apply_symm_apply y.val) }
 have heq:Ft {d:D // A0 d=false} =
   Ft {d:D // A0 d=true}:=(Fp e).symm
 have Ja:Ft D =
   Ft {d:D // A0 d=true}+Ft {d:D // A0 d=false}:=by
  have h:=Fb (fun d:D=>A0 d=true)
  have na:Ft {d:D // ¬ (A0 d=true)} =
    Ft {d:D // A0 d=false}:=by
   apply Fp
   exact Et (fun d=>by cases A0 d <;> simp)
  omega
 exact ⟨by omega,heq⟩
lemma Hk (r f:Ei D) (hi:Iv r) (hn:∀ d,r d≠d) (hp:An r f) (DL:Ae r f=1) (A0:D→ Bo) (EH:∀ d,A0 (r d)=!A0 d) (E4:∀ d,A0 ((r*f) d)=A0 d):A8 f+A8 ((r*f).subtypePerm (p:=fun d=>A0 d=true) (fun d=>by rw [E4]))+A8 ((r*f).subtypePerm (p:=fun d=>A0 d=false) (fun d=>by rw [E4])) =
   Ft {d:D // A0 d=true}+2:=by
 have jL:Ft D=2*A8 r:=by
  rw [Bh]
  exact BP r 2 (fun d=>DS r hi hn d)
 have bO:=H6 r A0 EH
 have kc:∀ d,(A0 ((r*f) d)=true)↔(A0 d=true):=fun d=>by rw [E4]
 have Ja:=Cn (r*f) (fun d=>A0 d=true) kc
 have fB:A8 ((r*f).subtypePerm (p:=fun d=>¬ A0 d=true) (fun d=>nt (kc d)))=A8 ((r*f).subtypePerm (p:=fun d=>A0 d=false) (fun d=>by rw [E4])):=by
  apply DT _ _ (Et (fun d=>by cases A0 d <;> simp))
  intro x;rfl
 rw [fB] at Ja;dsimp [An] at hp;rw [DL] at hp;omega
lemma HS (r f:Ei D) (hi:Iv r) (hn:∀ d,r d≠d) (hp:An r f) (DL:Ae r f=1) (A0:D→ Bo) (EH:∀ d,A0 (r d)=!A0 d) (E4:∀ d,A0 ((r*f) d)=A0 d) (Tm:∀ d,mi f d=64) (HY:∀ d,A0 d=false→ 3 ≤ mi (r*f) d) (z₀:D) (hz₀:A0 z₀=true) (VC:∀ d,A0 d=true→ ¬ (r*f).SameCycle d z₀→ 2 ≤ mi (r*f) d):fl:=by
 have Zg:=Hk r f hi hn hp DL A0 EH E4
 have bO:=H6 r A0 EH
 have jM:Ft D=64*A8 f:=by
  rw [Bh]
  exact BP f 64 (fun d=>by rw [Bp];exact Tm d)
 have hH:Ft {d:D // A0 d=true}=32*A8 f:=by omega
 let vB:=(r*f).subtypePerm (p:=fun d=>A0 d=true) (fun d=>by rw [E4])
 let vW:=(r*f).subtypePerm (p:=fun d=>A0 d=false) (fun d=>by rw [E4])
 have YR:∀ x:{d:D // A0 d=true},
   mi vB x=mi (r*f) x.val:=by
  intro x
  have hpow:∀ k,((vB ^ k) x).val=((r*f) ^ k) x.val:=by
   intro k;induction k with
   | zero=>rfl
   | succ k ih=>rw [po,Eu,po,Eu];exact cn (r*f) ih
  apply Ap vB x (Az (r*f) x.val)
  ·apply Su;rw [hpow,Ag]
  ·intro k Pk Ul heq
   exact A9 (r*f) x.val Pk Ul
    ((hpow k).symm.trans (cn Sb heq))
 have YQ:∀ x:{d:D // A0 d=false},
   mi vW x=mi (r*f) x.val:=by
  intro x
  have hpow:∀ k,((vW ^ k) x).val=((r*f) ^ k) x.val:=by
   intro k;induction k with
   | zero=>rfl
   | succ k ih=>rw [po,Eu,po,Eu];exact cn (r*f) ih
  apply Ap vW x (Az (r*f) x.val)
  ·apply Su;rw [hpow,Ag]
  ·intro k Pk Ul heq
   exact A9 (r*f) x.val Pk Ul
    ((hpow k).symm.trans (cn Sb heq))
 have VF:2*A8 vB ≤ Ft {d:D // A0 d=true}+1:=by
  apply JC vB (cl vB ⟨z₀,hz₀⟩);intro x hx;rw [YR];apply VC x.val x.property;intro My;apply hx;rw [CF];obtain ⟨k,hk⟩:=(A2 (r*f) x.val z₀).mp My
  refine (A2 vB x ⟨z₀,hz₀⟩).mpr ⟨k,Su ?_⟩
  have hpow:∀ t,((vB ^ t) x).val=((r*f) ^ t) x.val:=by
   intro t;induction t with
   | zero=>rfl
   | succ t ih=>rw [po,Eu,po,Eu];exact cn (r*f) ih
  rw [hpow,hk]
 have VE:3*A8 vW ≤ Ft {d:D // A0 d=false} :=by apply JG vW 3;intro x;rw [YQ];exact HY x.val x.property
 dsimp only [vB,vW] at VF VE;omega
lemma CU {l:Li D} (SJ:l.Nodup) {x y:D} (hx:x∈l) (hy:y∈l):l.formPerm.SameCycle x y:=by
 have hpow:∀ (k:ℕ) (hk:k < l.length),(l.formPerm ^ k) (l[0]'(by omega))=l[k]:=by
  intro k
  induction k with
  | zero=>intro _;simp
  | succ k ih =>
   intro hk
   rw [po,Eu,ih (by omega)]
   have:=LP l SJ k (by omega)
   simpa using this
 obtain ⟨i,hi,rfl⟩:=Lj hx;obtain ⟨j,hj,rfl⟩:=Lj hy
 have h1:l.formPerm.SameCycle (l[0]'(by omega)) l[i]:=(A2 _ _ _).mpr ⟨i,hpow i hi⟩
 have h2:l.formPerm.SameCycle (l[0]'(by omega)) l[j]:=(A2 _ _ _).mpr ⟨j,hpow j hj⟩
 exact h1.symm.trans h2
lemma S1 (r f:Ei D) (hi:Iv r) (hn:∀ d,r d≠d) (hp:An r f) (DL:Ae r f=1) (A0:D→ Bo) (EH:∀ d,A0 (r d)=!A0 d) (E4:∀ d,A0 ((r*f) d)=A0 d) (bdry:Li D) (W9:OAI.A5.AI f bdry) (B:ℕ) (gw:0 < B) (RQ:bdry.length=2*B) (Wu:(bdry.filter (fun d=>!A0 d)).length=B) (Tm:∀ d,d∉bdry→ mi f d=64) (VC:∀ d,A0 d=true→ 2 ≤ mi (r*f) d) (HY:∀ d,A0 d=false→ (∀ b∈bdry,¬ (r*f).SameCycle d b)→ 3 ≤ mi (r*f) d):26*(A8 f-1)+6≤3*B:=by
 have Zg:=Hk r f hi hn hp DL A0 EH E4
 have bO:=H6 r A0 EH
 have hbdry_inv':∀ d,(f d∈bdry)↔(d∈bdry):=fun d=>W9.mem_iff d
 have dJ:=Cn f (fun d=>d∈bdry) hbdry_inv'
 have ZI:bdry≠[] :=by intro h;rw [h] at RQ;simp at RQ;omega
 have Yl:A8 (f.subtypePerm (p:=fun d=>d∈bdry) hbdry_inv')=1:=by
  obtain ⟨b₀,hb₀⟩:=lx bdry ZI
  have VZ:∀ x:{d:D // d∈bdry},
    (f.subtypePerm (p:=fun d=>d∈bdry) hbdry_inv').SameCycle x ⟨b₀,hb₀⟩:=by
   intro x
   have Q3:bdry.formPerm.SameCycle x.val b₀:=CU W9.1 x.property hb₀
   have Vt:∀ k:ℕ,((f.subtypePerm (p:=fun d=>d∈bdry) hbdry_inv' ^ k) x).val=(bdry.formPerm ^ k) x.val:=by
    intro k
    induction k with
    | zero=>rfl
    | succ k ih =>
     rw [po,Eu,po,Eu]
     have Ek:((f.subtypePerm (p:=fun d=>d∈bdry) hbdry_inv' ^ k) x).val∈bdry:=((f.subtypePerm (p:=fun d=>d∈bdry) hbdry_inv' ^ k) x).property
     change f ((f.subtypePerm (p:=fun d=>d∈bdry) hbdry_inv' ^ k) x).val=bdry.formPerm ((bdry.formPerm ^ k) x.val)
     rw [W9.2 _ Ek,ih]
   obtain ⟨k,hk⟩:=(A2 bdry.formPerm x.val b₀).mp Q3
   exact (A2 _ x ⟨b₀,hb₀⟩).mpr ⟨k,Su (by rw [Vt,hk])⟩
  have Ip:si (B5 (f.subtypePerm (p:=fun d=>d∈bdry) hbdry_inv')) :=by constructor;intro c₁ c₂;obtain ⟨x₁,rfl⟩:=BL _ c₁;obtain ⟨x₂,rfl⟩:=BL _ c₂;exact (CF _ x₁ x₂).mpr ((VZ x₁).trans (VZ x₂).symm)
  let _:Unique (B5 (f.subtypePerm (p:=fun d=>d∈bdry) hbdry_inv')) :=
   uq (cl _ ⟨b₀,hb₀⟩)
  rw [Bh];exact F5
 let WV:=f.subtypePerm (p:=fun d=>d∉bdry) (fun d=>nt (hbdry_inv' d))
 have gH:Ft {d:D // d∉bdry}=64*A8 WV:=by
  rw [Bh];apply BP WV 64;intro x;rw [Bp]
  have hpow:∀ k,((WV ^ k) x).val=(f ^ k) x.val:=by
   intro k;induction k with
   | zero=>rfl
   | succ k ih=>rw [po,Eu,po,Eu];exact cn f ih
  apply Ap WV x (by omega)
  ·apply Su;rw [hpow,← Tm x.val x.property,Ag]
  ·intro k Pk JO heq
   have bx:=Tm x.val x.property
   exact A9 f x.val Pk (by omega)
    ((hpow k).symm.trans (cn Sb heq))
 have eF:Ft {d:D // d∈bdry}=2*B:=by
  have heq:Ft {d:D // d∈bdry}=bdry.toFinset.card :=
   (Fp (Et (fun _=>aw.symm))).trans
    (ft bdry.toFinset)
  rw [heq,LL W9.1,RQ]
 have gI:Ft D=Ft {d:D // d∈bdry}+Ft {d:D // d∉bdry}:=by
  have h1:=Fb (fun d:D=>d∈bdry)
  have h2:=fc (fun d:D=>d∈bdry)
  omega
 have gF:A8 WV=A8 f-1:=by
  have h1:A8 f=1+A8 WV :=by simpa only [Yl,WV] using dJ
  omega
 have hH:Ft {d:D // A0 d=true}=32*(A8 f-1)+B:=by omega
 let vB:=(r*f).subtypePerm (p:=fun d=>A0 d=true) (fun d=>by rw [E4])
 let vW:=(r*f).subtypePerm (p:=fun d=>A0 d=false) (fun d=>by rw [E4])
 have YR:∀ x:{d:D // A0 d=true},
   mi vB x=mi (r*f) x.val:=by
  intro x
  have hpow:∀ k,((vB ^ k) x).val=((r*f) ^ k) x.val:=by
   intro k;induction k with
   | zero=>rfl
   | succ k ih=>rw [po,Eu,po,Eu];exact cn (r*f) ih
  apply Ap vB x (Az (r*f) x.val)
  ·apply Su;rw [hpow,Ag]
  ·intro k Pk Ul heq
   exact A9 (r*f) x.val Pk Ul
    ((hpow k).symm.trans (cn Sb heq))
 have YQ:∀ x:{d:D // A0 d=false},
   mi vW x=mi (r*f) x.val:=by
  intro x
  have hpow:∀ k,((vW ^ k) x).val=((r*f) ^ k) x.val:=by
   intro k;induction k with
   | zero=>rfl
   | succ k ih=>rw [po,Eu,po,Eu];exact cn (r*f) ih
  apply Ap vW x (Az (r*f) x.val)
  ·apply Su;rw [hpow,Ag]
  ·intro k Pk Ul heq
   exact A9 (r*f) x.val Pk Ul
    ((hpow k).symm.trans (cn Sb heq))
 have VF:2*A8 vB ≤ Ft {d:D // A0 d=true} :=by apply JG vB 2;intro x;rw [YR];exact VC x.val x.property
 let SW:Fs {d:D // A0 d=false} :=
  ui.filter (fun x=>x.val∈bdry)
 have ZL:SW.card=B:=by
  have jm:(SW.image Sb)=(bdry.filter (fun d=>!A0 d)).toFinset:=by
   ext d;simp only [mg,SW,mm,me,tu,aw,List.mem_filter,Bool.not_eq_true'];constructor
   ·rintro ⟨⟨d',hd'⟩,Ek,rfl⟩;exact ⟨Ek,hd'⟩
   ·rintro ⟨Ek,hd'⟩;exact ⟨⟨d,hd'⟩,Ek,rf⟩
  have ZH:SW.card=(SW.image Sb).card:=(cv SW Sy).symm
  rw [ZH,jm,LL (W9.1.filter _),Wu]
 have VE:3*A8 vW ≤ Ft {d:D // A0 d=false}+2*B:=by
  rw [← ZL];apply JX vW SW;intro x hx;rw [YQ];apply HY x.val x.property;intro b hb My
  have PO:A0 b=false:=by
   obtain ⟨k,hk⟩:=(A2 (r*f) x.val b).mp My;rw [← hk]
   have hinv:∀ t,A0 (((r*f) ^ t) x.val)=A0 x.val:=by
    intro t;induction t with
    | zero=>rfl
    | succ t ih=>rw [po,Eu,E4,ih]
   rw [hinv,x.property]
  apply hx ⟨b,PO⟩ (by simp [SW,hb])
  obtain ⟨k,hk⟩:=(A2 (r*f) x.val b).mp My
  refine (A2 vW x ⟨b,PO⟩).mpr ⟨k,Su ?_⟩
  have hpow:∀ t,((vW ^ t) x).val=((r*f) ^ t) x.val:=by
   intro t;induction t with
   | zero=>rfl
   | succ t ih=>rw [po,Eu,po,Eu];exact cn (r*f) ih
  rw [hpow,hk]
 dsimp only [vB,vW] at VF VE
 have eE:1 ≤ A8 f:=by omega
 omega
end EulerBounds
end Cz
namespace Cz
open Equiv OAI.A5 OAI.A5.AA
open scoped BigOperators Classical
section RFace
variable {A V R:Type} [Gr A]
 (tag:R→ Fi 32→ V) (A7:R→ Fi 32→ A)
def B6 (ε:Bo) (j₀ k:Fi 32):Fi 32:=if ε then j₀+k else j₀ - k
def BT (r:R) (ε:Bo) (idx:Fi 32):A:=if ε then A7 r idx else (A7 r idx)⁻¹
lemma HA (r:R) (ε:Bo) (idx:Fi 32):BT A7 r (!ε) idx*BT A7 r ε idx=1 :=by cases ε <;> simp [BT]
lemma R7 (HV:∀ r j,A7 r j≠1) (r:R) (ε:Bo) (idx:Fi 32):BT A7 r ε idx≠1:=by
 cases ε
 ·simpa [BT] using HV r idx
 ·exact HV r idx
def Du {D:Type*} [Fn D] (A3:Ei D) (A0:D→ Bo) (BM:D→ V) (Af:D→ A) (d:D):Prop :=
 A0 d=true→ mi A3 d=64∧∃ (r:R) (ε:Bo) (j₀:Fi 32),∀ k:Fi 32,A0 ((A3 ^ (2*k.val)) d)=true∧A0 ((A3 ^ (2*k.val+1)) d)=false∧BM ((A3 ^ (2*k.val)) d)=tag r (B6 ε j₀ k)∧BM ((A3 ^ (2*k.val+1)) d)=tag r (B6 ε j₀ k)∧Af ((A3 ^ (2*k.val)) d)=BT A7 r ε (B6 ε j₀ k)
lemma DZ {D:Type*} (r A3:Ei D) (A0:D→ Bo) (EH:∀ d,A0 (r d)=!A0 d) (E4:∀ d,A0 ((r*A3) d)=A0 d) (d:D):A0 (A3 d)=!A0 d:=by
 have h1:=E4 d
 rw [Eu,EH] at h1
 cases hb : A0 (A3 d) <;> cases hd : A0 d <;> simp [hb,hd] at h1 ⊢
lemma CC {D:Type*} (r A3:Ei D) (A0:D→ Bo) (EH:∀ d,A0 (r d)=!A0 d) (E4:∀ d,A0 ((r*A3) d)=A0 d) (d:D):A0 (A3.symm d)=!A0 d:=by
 have h:=DZ r A3 A0 EH E4 (A3.symm d)
 rw [A3.apply_symm_apply] at h
 cases hb : A0 (A3.symm d) <;> cases hd : A0 d <;> simp [hb,hd] at h ⊢
lemma Du.EL {D:Type*} [Fn D] {r A3:Ei D} {A0:D→ Bo} {BM:D→ V} {Af:D→ A} (EH:∀ d,A0 (r d)=!A0 d) (E4:∀ d,A0 ((r*A3) d)=A0 d) {d:D} (hd:A0 d=false) (hf:Du tag A7 A3 A0 BM Af (A3.symm d)):mi A3 d=64:=by
 have hb:A0 (A3.symm d)=true :=by rw [CC r A3 A0 EH E4,hd];rfl
 have h1:=(hf hb).1
 have h2:=ED A3 (A3.symm d)
 rw [A3.apply_symm_apply] at h2;exact h2.trans h1
lemma Du.PV {D:Type*} [Fn D] {A3:Ei D} {A0:D→ Bo} {BM:D→ V} {Af:D→ A} (HV:∀ r j,A7 r j≠1) {d:D} (hd:A0 d=true) (hf:Du tag A7 A3 A0 BM Af d):Af d≠1:=by
 obtain ⟨_,r,ε,j₀,FB⟩:=hf hd
 have h0:=(FB 0).2.2.2.2
 simp only [Fz,mul_zero,pz,Er] at h0;rw [h0];exact R7 A7 HV r ε _
lemma Du.subtype {D:Type*} [Fn D] {A3:Ei D} {A0:D→ Bo} {BM:D→ V} {Af:D→ A} {p:D→ Prop} (hp:∀ d,p (A3 d)↔p d) {x:{d:D // p d}} (hf:Du tag A7 A3 A0 BM Af x.val):Du tag A7 (A3.subtypePerm hp) (fun y=>A0 y.val) (fun y=>BM y.val) (fun y=>Af y.val) x:=by
 intro hx;obtain ⟨M1,r,ε,j₀,FB⟩:=hf hx
 have hpow:∀ k,((A3.subtypePerm hp ^ k) x).val=(A3 ^ k) x.val:=by
  intro k;induction k with
  | zero=>rfl
  | succ k ih=>rw [po,Eu,po,Eu];exact cn A3 ih
 refine ⟨?_,r,ε,j₀,?_⟩
 ·apply Ap (A3.subtypePerm hp) x (by omega)
  ·apply Su;rw [hpow,← M1,Ag]
  ·intro k Pk JO heq
   exact A9 A3 x.val Pk (by omega)
    ((hpow k).symm.trans (cn Sb heq))
 ·intro k
  simpa only [hpow] using FB k
lemma E2 {D:Type*} [Fn D] {A3:Ei D} {d:D} (bx:mi A3 d=64) (m:ℕ):(A3 ^ m) d=(A3 ^ (m % 64)) d:=by
 have M1:(A3 ^ 64) d=d:=by rw [← bx];exact Ag A3 d
 have hmul:∀ q:ℕ,(A3 ^ (64*q)) d=d:=by
  intro q;induction q with
  | zero=>simp
  | succ q ih =>
   rw [m8,pa,Eu,M1,ih]
 have hdiv:m=m % 64+64*(m / 64):=by omega
 conv_lhs=>rw [hdiv,pa,Eu,hmul]
lemma IH (j:Fi 32):j+1≠j:=by
 intro h
 have h0:(1:Fi 32)=0 :=by have:=cn (fun t=>t-j) h;simpa using this
 exact ab h0 (by decide)
lemma IG (j:Fi 32):j-1≠j:=by
 intro h
 have h0:(1:Fi 32)=0 :=by have:=cn (fun t=>j-t) h;simpa using this
 exact ab h0 (by decide)
lemma MN {D:Type*} [Fn D] {r A3:Ei D} {A0:D→ Bo} {BM:D→ V} {Af:D→ A} (DD:∀ s,Ij (tag s)) (EH:∀ d,A0 (r d)=!A0 d) (E4:∀ d,A0 ((r*A3) d)=A0 d) (BV:∀ d,BM (r d)=BM d) {d:D} (hd:A0 d=false) (hf:Du tag A7 A3 A0 BM Af (A3.symm d)):2 ≤ mi (r*A3) d:=by
 have Ou:=Az (r*A3) d
 by_contra LE
 have h1:mi (r*A3) d=1:=by omega
 have Vd:(r*A3) d=d:=by
  have:=Ag (r*A3) d
  rw [h1,pn] at this;exact this
 have SJ:A3 d=r.symm d :=by apply r.injective;rw [r.apply_symm_apply];exact Vd
 have hb:A0 (A3.symm d)=true :=by rw [CC r A3 A0 EH E4,hd];rfl
 obtain ⟨_,s,ε,j₀,FB⟩:=hf hb
 have h0:=(FB 0).2.2.2.1
 have h1':=(FB 1).2.2.1
 simp only [Fz,mul_zero,ze,pn,A3.apply_symm_apply] at h0
 have fP:(A3 ^ (2*(1:Fi 32).val)) (A3.symm d)=A3 d :=by change (A3 ^ 2) (A3.symm d)=A3 d;rw [pw,Eu,A3.apply_symm_apply]
 rw [fP] at h1'
 have VA:BM (A3 d)=BM d:=by
  rw [SJ]
  have:=BV (r.symm d)
  rw [r.apply_symm_apply] at this;exact this.symm
 rw [VA,h0] at h1'
 have J9:=DD s h1'
 cases ε with
 | false=>exact IG j₀ (by simpa [B6] using J9.symm)
 | true=>exact IH j₀ (by simpa [B6] using J9.symm)
structure Nm {D:Type*} (A3:Ei D) (A0:D→ Bo)
  (BM:D→ V) (Af:D→ A) where
 x:Fi 64→ D
 y:Fi 64→ D
 hx_next:∀ k:Fi 64,A3 (x k)=x (k+1)
 hy_next:∀ k:Fi 64,A3 (y (k+1))=y k
 hx_inj:Ij x
 hy_inj:Ij y
 hxy_disj:∀ i j:Fi 64,x i≠y j
 hx_black:∀ k:Fi 64,A0 (x k)=(k.val % 2 == 1)
 hy_black:∀ k:Fi 64,A0 (y k)=(k.val % 2 == 0)
 hxy_fac:∀ k:Fi 64,BM (y k)=BM (x k)
 hxy_corner:∀ k:Fi 64,k.val % 2=0→ Af (y k)*Af (x (k-1))=1
lemma HM {D:Type*} [Fn D] {r A3:Ei D} {A0:D→ Bo} {BM:D→ V} {Af:D→ A} (DD:∀ s,Ij (tag s)) (Dl:∀ s₁ s₂ j k u v,j≠k→ tag s₁ j=tag s₂ u→ tag s₁ k=tag s₂ v→ s₁=s₂) (hi:Iv r) (EH:∀ d,A0 (r d)=!A0 d) (E4:∀ d,A0 ((r*A3) d)=A0 d) (BV:∀ d,BM (r d)=BM d) {d₁:D} (hd₁:A0 d₁=false) (HQ:mi (r*A3) d₁=2) (hf₁:Du tag A7 A3 A0 BM Af (A3.symm d₁)) (hf₂:Du tag A7 A3 A0 BM Af (A3.symm ((r*A3) d₁))):∃ dip:Nm A3 A0 BM Af,dip.x 0=d₁∧dip.y 0=r d₁∧r (dip.x 0)=dip.y 0:=by
 let d₂:=(r*A3) d₁
 have hd₂_ne:d₂≠d₁:=A9 (r*A3) d₁ oo (by omega)
 have hv₂:(r*A3) d₂=d₁:=by
  have:=Ag (r*A3) d₁
  rw [HQ,pw,Eu] at this;exact this
 have SJ₁:A3 d₁=r d₂:=by
  have:r (A3 d₁)=d₂:=rf
  rw [← this,hi]
 have SJ₂:A3 d₂=r d₁:=by
  have:r (A3 d₂)=d₁:=hv₂
  rw [← this,hi]
 have hd₂B:A0 d₂=false :=by dsimp only [d₂];rw [E4,hd₁]
 have hb₁B:A0 (A3.symm d₁)=true :=by rw [CC r A3 A0 EH E4,hd₁];rfl
 have hb₂B:A0 (A3.symm d₂)=true :=by rw [CC r A3 A0 EH E4,hd₂B];rfl
 obtain ⟨M1₁,r₁,ε₁,j₁,FB₁⟩:=hf₁ hb₁B;obtain ⟨M1₂,r₂,ε₂,j₂,FB₂⟩:=hf₂ hb₂B
 let b₁:=A3.symm d₁
 let b₂:=A3.symm d₂
 have hfd₁:BM d₁=tag r₁ j₁:=by
  have h:=(FB₁ 0).2.2.2.1
  simpa [b₁,B6] using h
 have hfnd₁:BM (A3 d₁)=tag r₁ (B6 ε₁ j₁ 1):=by
  have h:=(FB₁ 1).2.2.1
  have h2:(A3 ^ (2*(1:Fi 32).val)) b₁=A3 d₁ :=by change (A3 ^ 2) (A3.symm d₁)=A3 d₁;rw [pw,Eu,A3.apply_symm_apply]
  rw [← h2];exact h
 have hfd₂:BM d₂=tag r₂ j₂:=by
  have h:=(FB₂ 0).2.2.2.1
  have h1:(A3 ^ (2*(0:Fi 32).val+1)) b₂=d₂ :=by change (A3 ^ 1) (A3.symm d₂)=d₂;rw [pn,A3.apply_symm_apply]
  change BM ((A3 ^ (2*(0:Fi 32).val+1)) b₂)=tag r₂ (B6 ε₂ j₂ 0) at h;rw [h1] at h;simpa [B6] using h
 have hfnd₂:BM (A3 d₂)=tag r₂ (B6 ε₂ j₂ 1):=by
  have h:=(FB₂ 1).2.2.1
  have h2:(A3 ^ (2*(1:Fi 32).val)) b₂=A3 d₂ :=by change (A3 ^ 2) (A3.symm d₂)=A3 d₂;rw [pw,Eu,A3.apply_symm_apply]
  rw [← h2];exact h
 have Zi:tag r₁ j₁=tag r₂ (B6 ε₂ j₂ 1) :=by rw [← hfd₁,← hfnd₂,SJ₂,BV]
 have Zh:tag r₁ (B6 ε₁ j₁ 1)=tag r₂ j₂ :=by rw [← hfnd₁,← hfd₂,SJ₁,BV]
 have aC:j₁≠B6 ε₁ j₁ 1:=by
  cases ε₁ with
  | false=>exact (IG j₁).symm
  | true=>exact (IH j₁).symm
 have PP:r₁=r₂:=Dl r₁ r₂ j₁ (B6 ε₁ j₁ 1) (B6 ε₂ j₂ 1) j₂ aC Zi Zh
 subst PP
 have Vh:j₁=B6 ε₂ j₂ 1:=DD r₁ Zi
 have RD:j₂=B6 ε₁ j₁ 1:=(DD r₁ Zh).symm
 have hε_eq:ε₂=!ε₁:=by
  cases ε₁ <;> cases ε₂ <;> simp [B6] at Vh RD ⊢
  ·have h1:j₁=j₁ - 1-1:=by rw [← RD];exact Vh
   have h0:(2:Fi 32)=0:=by
    have h2:=cn (fun t=>j₁ - t) h1
    have h3:j₁ - (j₁ - 1-1)=(2:Fi 32):=by abel_nf;decide
    rw [sf,h3] at h2;exact h2.symm
   exact ab h0 (by decide)
  ·have h1:j₁=j₁+1+1:=by rw [← RD];exact Vh
   have h0:(2:Fi 32)=0:=by
    have h2:=cn (fun t=>t-j₁) h1
    have h3:j₁+1+1-j₁=(2:Fi 32):=by abel_nf;decide
    rw [sf,h3] at h2;exact h2.symm
   exact ab h0 (by decide)
 subst hε_eq
 have Yc:¬ A3.SameCycle b₁ b₂:=by
  intro My;obtain ⟨m,hm⟩:=(A2 A3 b₁ b₂).mp My
  have hm':=E2 M1₁ m
  rw [hm] at hm'
  have LE:m % 64<64:=m0 _ (by omega)
  have O1:(m % 64) % 2=0:=by
   have jw:∀ t:ℕ,A0 ((A3 ^ t) b₁)=(t % 2 == 0):=by
    intro t;induction t with
    | zero=>simpa [b₁] using hb₁B
    | succ t ih =>
     rw [po,Eu,DZ r A3 A0 EH E4,ih]
     cases ht : (t % 2 == 0) <;> simp at ht ⊢ <;> omega
   have h1:=jw (m % 64)
   rw [← hm',hb₂B] at h1;simpa using h1.symm
  let k:Fi 32:=⟨(m % 64) / 2,by omega⟩
  have XR:2*k.val=m % 64:=by dsimp [k];omega
  have Zm:b₂=(A3 ^ (2*k.val)) b₁:=by rw [XR];exact hm'
  have cS:BM b₂=tag r₁ (B6 ε₁ j₁ k) :=by rw [Zm];exact (FB₁ k).2.2.1
  have hfb2':BM b₂=tag r₁ j₂:=by
   have h:=(FB₂ 0).2.2.1
   have h0:(A3 ^ (2*(0:Fi 32).val)) b₂=b₂:=by simp
   rw [h0] at h;simpa [B6] using h
  have UL:B6 ε₁ j₁ k=j₂:=DD r₁ (cS.symm.trans hfb2')
  have WG:k=1:=by
   rw [RD] at UL
   cases ε₁ with
   | false =>
    simp only [B6,Bool.false_eq_true,↓rd] at UL
    have h:=cn (fun t=>j₁ - t) UL
    simpa using h
   | true =>
    simp only [B6,↓rd] at UL;exact al UL
  have dT:b₂=A3 d₁ :=by rw [Zm,WG];change (A3 ^ 2) (A3.symm d₁)=A3 d₁;rw [pw,Eu,A3.apply_symm_apply]
  have X9:d₂=(A3 ^ 2) d₁:=by
   have:=cn A3 dT
   simpa [b₂,pw,Eu] using this
  have aW:(A3 ^ 4) b₁=b₁:=by
   have h1:(A3 ^ 3) b₁=d₂:=by
    rw [X9,show (3:ℕ)=2+1 by rfl,pa,Eu,pn]
    change (A3 ^ 2) (A3 (A3.symm d₁))=(A3 ^ 2) d₁;rw [A3.apply_symm_apply]
   have h2:A3 d₂=b₁:=by
    have hfb1':BM (A3 d₂)=tag r₁ j₁ :=by rw [hfnd₂,← Vh]
    have ZA:A3 d₂=(A3 ^ 4) b₁ :=by rw [← h1,← Eu,← po]
    have h4:(A3 ^ (2*(2:Fi 32).val)) b₁=A3 d₂:=by simpa using ZA.symm
    have f6:=(FB₁ 2).2.2.1
    rw [h4,hfb1'] at f6
    have J9:=DD r₁ f6
    cases ε₁ with
    | false =>
     have h0:(2:Fi 32)=0:=by
      have:=cn (fun t=>j₁ - t) J9
      simpa [B6] using this
     exact ab h0 (by decide)
    | true =>
     have h0:(2:Fi 32)=0:=by
      have:=cn (fun t=>t-j₁) J9
      simpa [B6] using this
     exact ab h0 (by decide)
   rw [show (4:ℕ)=3+1 by rfl,po,Eu,h1,h2]
  exact A9 A3 b₁ (by omega) (by rw [M1₁];omega) aW
 let x:Fi 64→ D:=fun k=>(A3 ^ k.val) d₁
 let y:Fi 64→ D:=fun k=>(A3.symm ^ k.val) (r d₁)
 have Vu:∀ (t:ℕ) (z:D),(A3 ^ t) ((A3.symm ^ t) z)=z:=by
  intro t;induction t with
  | zero=>intro z;rfl
  | succ t iht =>
   intro z;rw [ps,Eu,po,Eu,A3.apply_symm_apply,iht]
 have hper_d₁:mi A3 d₁=64:=Du.EL tag A7 EH E4 hd₁ hf₁
 have hper_rd₁:mi A3 (r d₁)=64:=by
  rw [← SJ₂]
  have h1:=Du.EL tag A7 EH E4 hd₂B hf₂
  rw [ED,h1]
 have hper_rd₁_symm:mi A3.symm (r d₁)=64:=by
  apply Ap A3.symm (r d₁) (by omega)
  ·apply (A3 ^ 64).injective
   rw [Vu,← hper_rd₁,Ag]
  ·intro k Pk JO heq
   have h1:(A3 ^ k) (r d₁)=r d₁:=by
    have:=cn (A3 ^ k) heq
    rw [Vu] at this;exact this.symm
   exact A9 A3 (r d₁) Pk (by omega) h1
 have hx_eq_b₁:∀ k:Fi 64,x k=(A3 ^ ((k.val+1) % 64)) b₁:=by
  intro k;dsimp only [x]
  have h1:(A3 ^ k.val) d₁=(A3 ^ (k.val+1)) b₁ :=by rw [ps,Eu];simp [b₁]
  rw [h1,E2 M1₁]
 have hy_eq_b₂:∀ k:Fi 64,y k=(A3 ^ ((66-k.val) % 64)) b₂:=by
  intro k;dsimp only [y]
  have h1:r d₁=(A3 ^ 2) b₂ :=by rw [← SJ₂,pw,Eu];simp [b₂]
  rw [h1]
  have ZC:∀ t:ℕ,t≤64→ (A3.symm ^ t) ((A3 ^ 2) b₂)=(A3 ^ (66-t)) b₂:=by
   intro t ht;apply (A3 ^ t).injective;rw [Vu]
   conv_rhs=>rw [← Eu,← pa,show t+(66-t)=66 by omega,E2 M1₂ 66]
  rw [ZC k.val (by omega),E2 M1₂]
 have SU:∀ m:Fi 32,B6 (!ε₁) j₂ (1-m)=B6 ε₁ j₁ m:=by
  intro m;rw [RD]
  cases ε₁ <;> simp [B6] <;> abel
 have VK:∀ m:Fi 32,B6 (!ε₁) j₂ (-m)=B6 ε₁ j₁ (m+1):=by
  intro m;rw [RD]
  cases ε₁ <;> simp [B6] <;> abel
 have ON:∀ m:Fi 32,(1-m).val=(33-m.val) % 32:=by
  intro m;rw [Fv]
  have hm:=m.isLt
  change (32-m.val+1) % 32=(33-m.val) % 32;congr 1;omega
 have U8:∀ k:Fi 64,(k-1).val=(k.val+63) % 64:=by
  intro k;rw [Fv]
  have hk:=k.isLt
  change (64-1+k.val) % 64=(k.val+63) % 64;congr 1;omega
 refine ⟨⟨x,y,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rf,rf,rf⟩
 ·intro k
  dsimp only [x];rw [← Eu,← po];rw [E2 hper_d₁ (k.val+1)];rfl
 ·intro k
  dsimp only [y]
  have hk:(k+1).val=(k.val+1) % 64:=rf
  rw [hk]
  by_cases LE:k.val+1<64
  ·rw [md LE,po,Eu,A3.apply_symm_apply]
  ·have jk:k.val=63:=by omega
   rw [jk];simp only [Nat.reduceAdd,m4,pz,Er]
   have bx:(A3.symm ^ 64) (r d₁)=r d₁ :=by rw [← hper_rd₁_symm];exact Ag A3.symm (r d₁)
   apply A3.symm.injective;rw [A3.symm_apply_apply]
   have h64':A3.symm ((A3.symm ^ 63) (r d₁))=r d₁ :=by simpa only [show (64:ℕ)=63+1 by rfl,po,Eu] using bx
   exact h64'.symm
 ·intro i j hij
  by_contra DU
  rcases l2 (fo DU) with LE | eM
  ·have Ip:(A3 ^ (j.val-i.val)) d₁=d₁:=by
    apply (A3 ^ i.val).injective
    rw [← Eu,← pa,show i.val+(j.val-i.val)=j.val by omega]
    exact hij.symm
   exact A9 A3 d₁ (by omega) (by rw [hper_d₁];omega) Ip
  ·have Ip:(A3 ^ (i.val-j.val)) d₁=d₁:=by
    apply (A3 ^ j.val).injective
    rw [← Eu,← pa,show j.val+(i.val-j.val)=i.val by omega]
    exact hij
   exact A9 A3 d₁ (by omega) (by rw [hper_d₁];omega) Ip
 ·intro i j hij
  by_contra DU
  rcases l2 (fo DU) with LE | eM
  ·have Ip:(A3.symm ^ (j.val-i.val)) (r d₁)=r d₁:=by
    apply (A3.symm ^ i.val).injective
    rw [← Eu,← pa,show i.val+(j.val-i.val)=j.val by omega]
    exact hij.symm
   exact A9 A3.symm (r d₁) (by omega)
    (by rw [hper_rd₁_symm];omega) Ip
  ·have Ip:(A3.symm ^ (i.val-j.val)) (r d₁)=r d₁:=by
    apply (A3.symm ^ j.val).injective
    rw [← Eu,← pa,show j.val+(i.val-j.val)=i.val by omega]
    exact hij
   exact A9 A3.symm (r d₁) (by omega)
    (by rw [hper_rd₁_symm];omega) Ip
 ·intro i j hij
  apply Yc
  have h1:A3.SameCycle b₁ (x i):=(A2 A3 b₁ (x i)).mpr ⟨(i.val+1) % 64,(hx_eq_b₁ i).symm⟩
  have h2:A3.SameCycle b₂ (y j):=(A2 A3 b₂ (y j)).mpr ⟨(66-j.val) % 64,(hy_eq_b₂ j).symm⟩
  rw [hij] at h1;exact h1.trans h2.symm
 ·intro k
  rw [hx_eq_b₁ k]
  by_cases O1:k.val % 2=0
  ·let m:Fi 32:=⟨k.val / 2,by omega⟩
   have J9:(k.val+1) % 64=2*m.val+1:=by dsimp [m];omega
   rw [J9,(FB₁ m).2.1];simp [O1]
  ·let m:Fi 32:=⟨((k.val+1) % 64) / 2,by omega⟩
   have J9:(k.val+1) % 64=2*m.val:=by dsimp [m];omega
   rw [J9,(FB₁ m).1]
   have:k.val % 2=1:=by omega
   simp [this]
 ·intro k
  rw [hy_eq_b₂ k]
  by_cases O1:k.val % 2=0
  ·let m:Fi 32:=⟨((66-k.val) % 64) / 2,by omega⟩
   have J9:(66-k.val) % 64=2*m.val:=by dsimp [m];omega
   rw [J9,(FB₂ m).1];simp [O1]
  ·let m:Fi 32:=⟨((66-k.val) % 64) / 2,by omega⟩
   have J9:(66-k.val) % 64=2*m.val+1:=by dsimp [m];omega
   rw [J9,(FB₂ m).2.1];simp [O1]
 ·intro k
  rw [hx_eq_b₁ k,hy_eq_b₂ k]
  by_cases O1:k.val % 2=0
  ·let m:Fi 32:=⟨k.val / 2,by omega⟩
   have W7:(k.val+1) % 64=2*m.val+1:=by dsimp [m];omega
   have W6:(66-k.val) % 64=2*(1-m).val :=by rw [ON m];dsimp [m];omega
   rw [W7,W6,(FB₁ m).2.2.2.1,(FB₂ (1-m)).2.2.1,SU m]
  ·let m:Fi 32:=⟨k.val / 2,by omega⟩
   have W7:(k.val+1) % 64=2*(m+1).val :=by change (k.val+1) % 64=2*((m.val+1) % 32);dsimp [m];omega
   have W6:(66-k.val) % 64=2*(-m).val+1 :=by change (66-k.val) % 64=2*((32-m.val) % 32)+1;dsimp [m];omega
   rw [W7,W6,(FB₁ (m+1)).2.2.1,(FB₂ (-m)).2.2.2.1,VK m]
 ·intro k O1
  rw [hy_eq_b₂ k,hx_eq_b₁ (k-1)]
  let m:Fi 32:=⟨k.val / 2,by omega⟩
  have W7:((k-1).val+1) % 64=2*m.val :=by rw [U8 k];dsimp [m];omega
  have W6:(66-k.val) % 64=2*(1-m).val :=by rw [ON m];dsimp [m];omega
  rw [W7,W6,(FB₁ m).2.2.2.2,(FB₂ (1-m)).2.2.2.2,SU m];exact HA A7 r₁ ε₁ (B6 ε₁ j₁ m)
end RFace
section Components
variable {D:Type*} [Fn D]
lemma C0 (r f:Ei D) [No D]:Ae r f=1↔∀ a b:D,A1 r f a b:=by
 constructor
 ·intro h a b
  have G6:Ft (Qu (A1 r f))=1 :=by simpa [Ae] using (cr (α:=Qu (A1 r f))).symm.trans h
  have Ip:si (Qu (A1 r f)):=Fintype.card_le_one_iff_subsingleton.mp G6.le
  exact Qe (Ss (Qo (A1 r f) a) (Qo (A1 r f) b))
 ·intro h
  have Ip:si (Qu (A1 r f)) :=by constructor;intro x y;obtain ⟨a,rfl⟩:=Qx x;obtain ⟨b,rfl⟩:=Qx y;exact Qt (h a b)
  obtain ⟨d₀⟩:=‹Nonempty D›
  let _:Unique (Qu (A1 r f)):=uq (Qo _ d₀)
  simpa [Ae] using (cr (α:=Quotient (A1 r f))).trans F5
lemma Ba (r f:Ei D) (a b:D):A1 r f (r a) b↔A1 r f a b:=by
 have h:A1 r f a (r a):=(show EP r ≤ A1 r f from lu)
   (Perm.sameCycle_apply_right.mpr (Ee r a))
 exact ⟨fun h1=>(A1 r f).trans h h1,fun h1=>(A1 r f).trans ((A1 r f).symm h) h1⟩
lemma Bb (r f:Ei D) (a b:D):A1 r f (f a) b↔A1 r f a b:=by
 have h:A1 r f a (f a):=(show EP f ≤ A1 r f from lg)
   (Perm.sameCycle_apply_right.mpr (Ee f a))
 exact ⟨fun h1=>(A1 r f).trans h h1,fun h1=>(A1 r f).trans ((A1 r f).symm h) h1⟩
lemma K1 (r f:Ei D) (d₀:D):Ae (r.subtypePerm (p:=fun d=>A1 r f d d₀) (fun d=>Ba r f d d₀))
   (f.subtypePerm (p:=fun d=>A1 r f d d₀) (fun d=>Bb r f d d₀))=1:=by
 haveI:No {d:D // A1 r f d d₀}:=⟨⟨d₀,(A1 r f).refl d₀⟩⟩
 rw [C0];intro x y
 rw [HD r f (fun d=>A1 r f d d₀) (fun d=>Ba r f d d₀) (fun d=>Bb r f d d₀)]
 exact (A1 r f).trans x.property ((A1 r f).symm y.property)
end Components
section DipoleRepair
variable {A V R Q:Type} [Gr A] [Gr Q]
lemma Kw {D:Type} [Fn D] {r A3:Ei D} {A0:D→ Bo} {BM:D→ V} {Af:D→ A} (hi:Iv r) (hn:∀ d,r d≠d) (hp:An r A3) (DL:Ae r A3=1) (EH:∀ d,A0 (r d)=!A0 d) (E4:∀ d,A0 ((r*A3) d)=A0 d) (BV:∀ d,BM (r d)=BM d) (Cf:∀ d,A0 d=true→ BM ((r*A3) d)=BM d) (dip:Nm A3 A0 BM Af) {k:ℕ} (WG:1 ≤ k) (JO:k<64) (K8:∀ j:Fi 64,j.val < k→ r (dip.x j)=dip.y j) :
  let a:=dip.x ⟨k,JO⟩
  let b:=dip.y ⟨k,JO⟩
  let r':=BX r a b
  let vt:=r*A3
  let vt':=r'*A3
  Iv r' ∧
  (∀ d,r' d≠d) ∧
  An r' A3 ∧
  (∀ d,A0 (r' d)=!A0 d) ∧
  (∀ d,A0 (vt' d)=A0 d) ∧
  (∀ d,BM (r' d)=BM d) ∧
  (∀ d,A0 d=true→ BM (vt' d)=BM d) ∧
  (∀ j:Fi 64,j.val ≤ k→ r' (dip.x j)=dip.y j) ∧
  (r a=b→ r'=r) ∧
  (r a≠b →
   let u:=r a
   let v:=r b
   vt.SameCycle u b∧u≠b ∧
   vt' b=dip.x ⟨k-1,by omega⟩∧vt' (dip.x ⟨k-1,by omega⟩)=b ∧
   b≠dip.x ⟨k-1,by omega⟩ ∧
   (∀ d,A0 d=A0 b→ (¬ vt.SameCycle d u→ Ai vt' Af d=Ai vt Af d)∧(vt.SameCycle d u→ vt'.SameCycle d b∨vt'.SameCycle d u)∧(vt'.SameCycle d b→ d=b∨d=dip.x ⟨k-1,by omega⟩)∧Ai vt Af u=Ai vt' Af u*Ai vt' Af b) ∧
   (∀ d,A0 d=A0 a→ (¬ vt.SameCycle d a→ ¬ vt.SameCycle d v→ Ai vt' Af d=Ai vt Af d)) ∧
   ((Ae r' A3=1∧¬ vt.SameCycle a v∧Ai vt' Af a=Ai vt Af a*Ai vt Af v∧∀ d,A0 d=A0 a→ (vt.SameCycle d a∨vt.SameCycle d v)→ vt'.SameCycle d a)∨(Ae r' A3=2∧vt.SameCycle a v∧a≠v∧¬ A1 r' A3 (dip.x 0) u∧(∀ d,A1 r' A3 d (dip.x 0)∨A1 r' A3 d u)∧A1 r' A3 a (dip.x 0)∧A1 r' A3 v u∧Ai vt Af a=Ai vt' Af a*Ai vt' Af v∧∀ d,A0 d=A0 a→ vt.SameCycle d a→ (vt'.SameCycle d a∨vt'.SameCycle d v)))):=by
 intro a b r' vt vt'
 haveI:No D:=⟨a⟩
 have EJ:A0 a≠A0 b:=by
  dsimp only [a,b];rw [dip.hx_black,dip.hy_black]
  cases h : (k % 2 == 1) <;> simp at h ⊢ <;> omega
 have HZ:A0 (r a)=A0 b :=by rw [EH];cases hb : A0 b <;> cases ha : A0 a <;> simp [ha,hb] at EJ ⊢
 have J4:A0 a=A0 (r b) :=by rw [EH];cases hb : A0 b <;> cases ha : A0 a <;> simp [ha,hb] at EJ ⊢
 have OA:a≠b:=dip.hxy_disj _ _
 let Bk:Fi 64:=⟨k-1,by omega⟩
 have Hw:Bk+1=⟨k,JO⟩ :=by apply Fe;change (k-1+1) % 64=k;omega
 have QN:r (dip.x Bk)=dip.y Bk:=K8 Bk (by dsimp [Bk];omega)
 have Tz:vt b=dip.x Bk :=by change r (A3 (dip.y ⟨k,JO⟩))=dip.x Bk;rw [← Hw,dip.hy_next Bk,← QN,hi]
 have QV:vt (dip.x Bk)=r a :=by change r (A3 (dip.x Bk))=r (dip.x ⟨k,JO⟩);rw [dip.hx_next Bk,Hw]
 have HW:vt.SameCycle (r a) b:=by
  have h2:(vt ^ 2) b=r a:=by rw [pw,Eu,Tz,QV]
  exact ((A2 vt b (r a)).mpr ⟨2,h2⟩).symm
 have hi':Iv r':=CA r hi a b
 have hn':∀ d,r' d≠d:=K4 r hn a b
 have hp':An r' A3:=D5 r A3 hi hn A0 E4 EJ HZ J4 HW hp
 have hrB':∀ d,A0 (r' d)=!A0 d:=Dh r A0 Bool.not EH HZ
 have hvB':∀ d,A0 (vt' d)=A0 d:=GE r A3 hi A0 E4 HZ J4
 have hfacR':∀ d,BM (r' d)=BM d:=Dh r BM id BV (by rw [BV,dip.hxy_fac])
 have hfacB':∀ d,A0 d=true→ BM (vt' d)=BM d:=by
  intro d hd
  have D6:vt'=Ev (r a) b*(Ev a (r b)*vt):=Dg r A3 hi a b
  rw [D6,Eu,Eu]
  have Xv:A0 (vt d)=true:=by rw [E4,hd]
  have b6:BM (vt d)=BM d:=Cf d hd
  have dg:BM (Ev a (r b) (vt d))=BM (vt d) :=by apply Br BM;rw [BV,dip.hxy_fac]
  have df:BM (Ev (r a) b (Ev a (r b) (vt d)))=BM (Ev a (r b) (vt d)) :=by apply Br BM;rw [BV,dip.hxy_fac]
  rw [df,dg,b6]
 have Ov:∀ j:Fi 64,j.val ≤ k→ r' (dip.x j)=dip.y j:=by
  intro j hj
  by_cases Xw:j.val=k
  ·have g8:j=⟨k,JO⟩:=Fe Xw
   rw [g8];exact CI r hn OA
  ·have cO:j.val < k:=by omega
   have aC:j≠⟨k,JO⟩:=fun h=>Xw (cn Fin.val h)
   have h1:dip.x j≠a:=fun h=>aC (dip.hx_inj h)
   have h2:dip.x j≠b:=dip.hxy_disj _ _
   have h3:r (dip.x j)≠a:=by rw [K8 j cO];exact (dip.hxy_disj _ _).symm
   have h4:r (dip.x j)≠b:=by rw [K8 j cO];exact fun h=>aC (dip.hy_inj h)
   rw [D1 r hi h1 h2 h3 h4,K8 j cO]
 have Zv:r a=b→ r'=r :=by intro h;dsimp only [r',BX];rw [h,Ef];change 1*r*1=r;simp
 refine ⟨hi',hn',hp',hrB',hvB',hfacR',hfacB',Ov,Zv,?_⟩
 intro WR
 let u:=r a
 let v:=r b
 have D6:vt'=Ev u b*(Ev a v*vt):=Dg r A3 hi a b
 let vt_mid:=Ev a v*vt
 have IQ:b≠dip.x Bk:=(dip.hxy_disj _ _).symm
 have VD:a≠v :=by intro h;apply WR;rw [h,hi]
 have Wj:∀ d,A0 (vt_mid d)=A0 d :=by intro d;change A0 (Ev a v (vt d))=A0 d;rw [Br A0 J4,E4]
 have Nv:∀ d,A0 d=A0 b→ vt_mid d=vt d:=by
  intro d hd;change Ev a v (vt d)=vt d
  have Xv:A0 (vt d)=A0 b:=by rw [E4,hd]
  apply Es
  ·intro h;rw [h] at Xv;exact EJ Xv
  ·intro h;rw [h,← J4] at Xv;exact EJ Xv
 have Y4:∀ d,A0 d=A0 a→ vt' d=vt_mid d:=by
  intro d hd;rw [D6,Eu]
  have Xv:A0 (vt_mid d)=A0 a:=by rw [Wj,hd]
  apply Es
  ·intro h;rw [h,HZ] at Xv;exact EJ Xv.symm
  ·intro h;rw [h] at Xv;exact EJ Xv.symm
 have RB:vt' b=dip.x Bk:=by
  rw [D6,Eu,Nv b rf,Tz];apply Es
  ·intro h
   have:vt (dip.x Bk)=vt u:=cn vt h
   have kx:dip.x Bk≠u:=fun h'=>by
     have h1:dip.x Bk=r a:=h'
     have h2:dip.y Bk=a:=by rw [← QN,h1,hi]
     exact dip.hxy_disj _ _ h2.symm
   exact kx h
  ·exact IQ.symm
 have K5:vt' (dip.x Bk)=b:=by
  have X2:A0 (dip.x Bk)=A0 b :=by rw [← Tz,E4]
  rw [D6,Eu,Nv _ X2,QV,Ep]
 have Ox:∀ d,A0 d=A0 b→ ∀ n,(vt' ^ n) d=((Ev u b*vt) ^ n) d:=by
  intro d hd n
  induction n with
  | zero=>rfl
  | succ n ih =>
   rw [po,Eu,po,Eu,ih]
   have hB:A0 (((Ev u b*vt) ^ n) d)=A0 b:=by
     clear ih
     induction n with
     | zero=>exact hd
     | succ m ihm =>
      rw [po,Eu];change A0 (Ev u b (vt _))=A0 b;rw [Br A0 HZ,E4,ihm]
   change vt' (((Ev u b*vt) ^ n) d)=(Ev u b*vt) (((Ev u b*vt) ^ n) d);rw [D6,Eu,Nv _ hB];rfl
 have Oy:∀ d,A0 d=A0 a→ ∀ n,(vt' ^ n) d=(vt_mid ^ n) d:=by
  intro d hd n
  induction n with
  | zero=>rfl
  | succ n ih =>
   rw [po,Eu,po,Eu,ih]
   have hB:A0 ((vt_mid ^ n) d)=A0 a:=by
     clear ih
     induction n with
     | zero=>exact hd
     | succ m ihm=>rw [po,Eu,Wj,ihm]
   exact Y4 _ hB
 have Z0:∀ d,A0 d=A0 b→ Ai vt' Af d=Ai (Ev u b*vt) Af d:=by
  intro d hd
  have hm:mi vt' d=mi (Ev u b*vt) d:=by
   apply Ap vt' d (Az _ d)
   ·rw [Ox d hd,Ag]
   ·intro n gT iB
    rw [Ox d hd];exact A9 _ d gT iB
  unfold Ai Bd;congr 1;apply Lx
  ·simp only [Ll];exact hm
  ·intro i UJ XS
   simp only [Lg];rw [Ox d hd]
 have XD:∀ d,A0 d=A0 a→ Ai vt' Af d=Ai vt_mid Af d:=by
  intro d hd
  have hm:mi vt' d=mi vt_mid d:=by
   apply Ap vt' d (Az _ d)
   ·rw [Oy d hd,Ag]
   ·intro n gT iB
    rw [Oy d hd];exact A9 _ d gT iB
  unfold Ai Bd;congr 1;apply Lx
  ·simp only [Ll];exact hm
  ·intro i UJ XS
   simp only [Lg];rw [Oy d hd]
 have UU:∀ d₁ d₂,A0 d₁=A0 b→ (vt'.SameCycle d₁ d₂↔(Ev u b*vt).SameCycle d₁ d₂) :=by intro d₁ d₂ hd₁;simp only [A2,Ox d₁ hd₁]
 have RM:∀ d₁ d₂,A0 d₁=A0 a→ (vt'.SameCycle d₁ d₂↔vt_mid.SameCycle d₁ d₂) :=by intro d₁ d₂ hd₁;simp only [A2,Oy d₁ hd₁]
 have M2:∀ d,A0 d=A0 b→ (¬ vt.SameCycle d u→ Ai vt' Af d=Ai vt Af d)∧(vt.SameCycle d u→ vt'.SameCycle d b∨vt'.SameCycle d u)∧(vt'.SameCycle d b→ d=b∨d=dip.x Bk)∧Ai vt Af u=Ai vt' Af u*Ai vt' Af b:=by
  intro d hd
  refine ⟨?_,?_,?_,?_⟩
  ·intro gS
   rw [Z0 d hd]
   exact H5 vt Af gS (fun h=>gS (h.trans HW.symm))
  ·intro WI
   rw [UU d b hd,UU d u hd];by_contra I0
   push Nt at I0
   have gA:¬ (Ev u b*vt).SameCycle u b:=Gf vt WR HW
   have MD:Ev u b*(Ev u b*vt)=vt :=by rw [← ml,Ea,oe]
   have aT:¬ vt.SameCycle d u:=by
     rw [← MD];intro h;obtain ⟨n,ME⟩:=(A2 _ d u).mp h
     have Ka:∀ t,((Ev u b*(Ev u b*vt)) ^ t) d=((Ev u b*vt) ^ t) d:=by
      intro t;induction t with
      | zero=>rfl
      | succ t iht =>
       rw [po,Eu,iht]
       have T5:(Ev u b*vt).SameCycle d (((Ev u b*vt) ^ (t+1)) d):=(A2 _ d _).mpr ⟨t+1,rf⟩
       have BU:(Ev u b*(Ev u b*vt)) (((Ev u b*vt) ^ t) d)=Ev u b (((Ev u b*vt) ^ (t+1)) d) :=by rw [Eu,← Eu (Ev u b*vt),← po]
       rw [BU];exact Es
        (fun he=>I0.2 ((A2 _ d u).mpr ⟨t+1,he⟩))
        (fun he=>I0.1 ((A2 _ d b).mpr ⟨t+1,he⟩))
     rw [Ka n] at ME;exact I0.2 ((A2 _ d u).mpr ⟨n,ME⟩)
   exact aT WI
  ·intro ZZ
   obtain ⟨n,ME⟩:=(A2 vt' b d).mp ZZ.symm
   have h2:∀ t,(vt' ^ t) b=if t % 2=0 then b else dip.x Bk:=by
     intro t;induction t with
     | zero=>simp
     | succ t iht =>
      rw [po,Eu,iht]
      split_ifs with O1 ko
      ·omega
      ·exact RB
      ·exact K5
      ·omega
   rw [← ME,h2 n];split_ifs <;> simp
  ·rw [Z0 u HZ,Z0 b rf]
   exact Gq vt Af WR HW
 have BO:∀ d,A0 d=A0 a→ ¬ vt.SameCycle d a→ ¬ vt.SameCycle d v→ Ai vt' Af d=Ai vt Af d :=by intro d hd Oq V4;rw [XD d hd];exact H5 vt Af Oq V4
 have hj:A1 r A3=CO (A1 r' A3) u b:=D7 r A3 (Cd r A3 HW)
 have XN:A8 r'=A8 r:=Ib r a b
 have Vw:vt_mid.SameCycle u b:=(EK vt A0 E4 a v u b (by rw [HZ];exact EJ.symm) (by rw [← J4,HZ];exact EJ.symm)).mpr HW
 have eB:A8 vt'=A8 vt_mid+1:=by
  have h:=Dj vt_mid WR Vw
  have heq:Ev u b*vt_mid=vt':=D6.symm
  rw [heq] at h;simpa only [A8,cr] using h
 refine ⟨HW,WR,RB,K5,IQ,M2,BO,?_⟩
 by_cases TR:A1 r' A3 u b
 ·left
  have IK:Ae r' A3=1:=by
   have h:Ae r A3=Ae r' A3 :=by simp only [Ae,hj,DO _ TR]
   omega
  have dN:A8 vt'=A8 vt :=by dsimp [An] at hp hp';change A8 (r'*A3)=A8 (r*A3);omega
  have QO:¬ vt.SameCycle a v:=by
   intro My
   have hs:=Dj vt VD My
   have hs':A8 vt_mid=A8 vt+1 :=by simpa only [vt_mid,A8,cr] using hs
   omega
  refine ⟨IK,QO,?_,?_⟩
  ·rw [XD a rf]
   exact Gs vt Af QO
  ·intro d hd Ys
   rw [RM d a hd]
   have Dk:vt_mid.SameCycle a v:=Jg vt QO
   have Ka:∀ z,¬ vt_mid.SameCycle z a→ ¬ vt_mid.SameCycle z v→ ∀ t,(vt ^ t) z=(vt_mid ^ t) z:=by
     intro z KR WJ t
     induction t with
     | zero=>rfl
     | succ t iht =>
      have MD:Ev a v*vt_mid=vt :=by dsimp [vt_mid];rw [← ml,Ea,oe]
      rw [po,Eu,iht]
      have BU:vt ((vt_mid ^ t) z)=Ev a v ((vt_mid ^ (t+1)) z):=by
       conv_lhs=>rw [← MD,Eu]
       rw [← Eu vt_mid,← po]
      rw [BU]
      have T5:vt_mid.SameCycle z ((vt_mid ^ (t+1)) z):=(A2 vt_mid z _).mpr ⟨t+1,rf⟩
      exact Es
       (fun he=>KR (he ▸ T5)) (fun he=>WJ (he ▸ T5))
   by_contra Oq
   have V4:¬ vt_mid.SameCycle d v:=fun h=>Oq (h.trans Dk.symm)
   rcases Ys with GZ | T0
   ·obtain ⟨n,ME⟩:=(A2 vt d a).mp GZ
    rw [Ka d Oq V4 n] at ME;exact Oq ((A2 vt_mid d a).mpr ⟨n,ME⟩)
   ·obtain ⟨n,ME⟩:=(A2 vt d v).mp T0
    rw [Ka d Oq V4 n] at ME;exact V4 ((A2 vt_mid d v).mpr ⟨n,ME⟩)
 ·right
  have Zl:Ae r' A3=2:=by
   have h:Ae r A3+1=Ae r' A3 :=by simpa only [Ae,hj] using Hc (A1 r' A3) TR
   omega
  have dN:A8 vt'=A8 vt+2 :=by dsimp [An] at hp hp';change A8 (r'*A3)=A8 (r*A3)+2;omega
  have Dk:vt.SameCycle a v:=by
   by_contra HT
   have hm:=JZ vt HT
   change A8 vt_mid+1=A8 vt at hm;omega
  have bE:A1 r' A3 a (dip.x 0):=by
   have hpow:(A3 ^ k) (dip.x 0)=a:=by
     have BU:∀ t (ht:t<64),(A3 ^ t) (dip.x 0)=dip.x ⟨t,ht⟩:=by
      intro t;induction t with
      | zero=>intro _;rfl
      | succ t iht =>
       intro ht
       rw [po,Eu,iht (by omega),dip.hx_next]
       congr 1;apply Fe;change (t+1) % 64=t+1;omega
     exact BU k JO
   have mZ:A1 r' A3 (dip.x 0) a:=(show EP A3 ≤ A1 r' A3 from lg)
      ((A2 A3 (dip.x 0) a).mpr ⟨k,hpow⟩)
   exact (A1 r' A3).symm mZ
  have TS:A1 r' A3 a b:=by
   have cK:r' a=b:=CI r hn OA
   exact (show EP r' ≤ A1 r' A3 from lu)
     (cK ▸ Perm.sameCycle_apply_right.mpr (Ee r' a))
  have bD:A1 r' A3 (dip.x 0) b:=(A1 r' A3).trans ((A1 r' A3).symm bE) TS
  have C3:¬ A1 r' A3 (dip.x 0) u:=fun h =>
   TR ((A1 r' A3).trans ((A1 r' A3).symm h) bD)
  have gM:A1 r' A3 v u:=by
   have cI:r' u=v:=C1 r hn OA
   have kH:A1 r' A3 u v:=(show EP r' ≤ A1 r' A3 from lu)
      (cI ▸ Perm.sameCycle_apply_right.mpr (Ee r' u))
   exact (A1 r' A3).symm kH
  have Ve:∀ d,A1 r' A3 d (dip.x 0)∨A1 r' A3 d u:=by
   intro d
   have VZ:A1 r A3 d (dip.x 0):=(C0 r A3).mp DL d (dip.x 0)
   rw [hj] at VZ
   have lo:∀ x y,CO (A1 r' A3) u b x y→ A1 r' A3 x y∨(A1 r' A3 x u∧A1 r' A3 b y)∨(A1 r' A3 x b∧A1 r' A3 u y):=by
     let s:=A1 r' A3
     let kN:St D :=
      {r:=fun x y=>s x y∨(s x u∧s b y)∨(s x b∧s u y)
       iseqv :=
        {refl:=fun x=>On (s.refl x)
         symm:=fun {x y} h=>by
          rcases h with h | ⟨h1,h2⟩ | ⟨h1,h2⟩
          ·exact On (s.symm h)
          ·exact Oi (Oi ⟨s.symm h2,s.symm h1⟩)
          ·exact Oi (On ⟨s.symm h2,s.symm h1⟩)
         trans:=fun {x y z} h1 h2=>by
          rcases h1 with h1 | ⟨ci,iT⟩ | ⟨ci,iT⟩ <;>
          rcases h2 with h2 | ⟨iR,cg⟩ | ⟨iR,cg⟩
          ·exact On (s.trans h1 h2)
          ·exact Oi (On ⟨s.trans h1 iR,cg⟩)
          ·exact Oi (Oi ⟨s.trans h1 iR,cg⟩)
          ·exact Oi (On ⟨ci,s.trans iT h2⟩)
          ·exact Oi (On ⟨ci,cg⟩)
          ·exact On (s.trans ci cg)
          ·exact Oi (Oi ⟨ci,s.trans iT h2⟩)
          ·exact On (s.trans ci cg)
          ·exact Oi (Oi ⟨ci,cg⟩) } }
     have hle:CO s u b ≤ kN:=Ji (fun _ _ h=>On h) (Oi (On ⟨s.refl u,s.refl b⟩))
     exact fun x y h=>hle h
   rcases lo d (dip.x 0) VZ with h1 | ⟨h1,_⟩ | ⟨h1,_⟩
   ·exact On h1
   ·exact Oi h1
   ·exact On ((A1 r' A3).trans h1 ((A1 r' A3).symm bD))
  refine ⟨Zl,Dk,VD,C3,Ve,bE,gM,?_,?_⟩
  ·rw [XD a rf,XD v J4.symm]
   exact Gq vt Af VD Dk
  ·intro d hd GZ
   rw [RM d a hd,RM d v hd];by_contra I0
   push Nt at I0
   have MD:Ev a v*vt_mid=vt :=by dsimp [vt_mid];rw [← ml,Ea,oe]
   have Ka:∀ t,(vt ^ t) d=(vt_mid ^ t) d:=by
     intro t;induction t with
     | zero=>rfl
     | succ t iht =>
      rw [po,Eu,iht]
      have BU:vt ((vt_mid ^ t) d)=Ev a v ((vt_mid ^ (t+1)) d):=by
       conv_lhs=>rw [← MD,Eu]
       rw [← Eu vt_mid,← po]
      rw [BU]
      have T5:vt_mid.SameCycle d ((vt_mid ^ (t+1)) d):=(A2 vt_mid d _).mpr ⟨t+1,rf⟩
      exact Es
       (fun he=>I0.1 (he ▸ T5)) (fun he=>I0.2 (he ▸ T5))
   obtain ⟨n,ME⟩:=(A2 vt d a).mp GZ;rw [Ka n] at ME;exact I0.1 ((A2 vt_mid d a).mpr ⟨n,ME⟩)
lemma Rr {D:Type} [Fn D] {r A3:Ei D} {A0:D→ Bo} {BM:D→ V} {Af:D→ A} {e:V→ A →* Q} {val:D→ Q} (hi:Iv r) (hn:∀ d,r d≠d) (EH:∀ d,A0 (r d)=!A0 d) (E4:∀ d,A0 ((r*A3) d)=A0 d) (Cf:∀ d,A0 d=true→ BM ((r*A3) d)=BM d) (GO:∀ d,A0 d=false→ val ((r*A3) d)=val d) (GP:∀ d,A0 d=true→ val (A3 d)=val (r d)*e (BM d) (Af d)) (dip:Nm A3 A0 BM Af) {k:ℕ} (WG:1 ≤ k) (JO:k<64) (K8:∀ j:Fi 64,j.val < k→ r (dip.x j)=dip.y j) :
  let a:=dip.x ⟨k,JO⟩
  let b:=dip.y ⟨k,JO⟩
  let r':=BX r a b
  (∀ d,A0 d=false→ val ((r'*A3) d)=val d) ∧
  (∀ d,A0 d=true→ val (A3 d)=val (r' d)*e (BM d) (Af d)):=by
 intro a b r'
 have OA:a≠b:=dip.hxy_disj _ _
 let Bk:Fi 64:=⟨k-1,by omega⟩
 have Hw:Bk+1=⟨k,JO⟩ :=by apply Fe;change (k-1+1) % 64=k;omega
 have QN:r (dip.x Bk)=dip.y Bk:=K8 Bk (by dsimp [Bk];omega)
 have Tz:(r*A3) b=dip.x Bk :=by change r (A3 (dip.y ⟨k,JO⟩))=dip.x Bk;rw [← Hw,dip.hy_next Bk,← QN,hi]
 have QV:(r*A3) (dip.x Bk)=r a :=by change r (A3 (dip.x Bk))=r (dip.x ⟨k,JO⟩);rw [dip.hx_next Bk,Hw]
 have EJ:A0 a≠A0 b:=by
  dsimp only [a,b];rw [dip.hx_black,dip.hy_black]
  cases XR : (k % 2 == 1) <;> simp at XR ⊢ <;> omega
 have J4:A0 a=A0 (r b) :=by rw [EH];cases ha : A0 a <;> cases hb : A0 b <;> simp [ha,hb] at EJ ⊢
 have HZ:A0 (r a)=A0 b :=by rw [EH];cases ha : A0 a <;> cases hb : A0 b <;> simp [ha,hb] at EJ ⊢
 have RK:A0 a=false→ val a=val (r b):=by
  intro SL
  have Hr:k % 2=0:=by
   have:=dip.hx_black ⟨k,JO⟩
   dsimp only [a] at SL;rw [SL] at this;simp at this;omega
  have Rw:A0 b=true :=by dsimp only [b];rw [dip.hy_black];simp [Hr]
  have X2:A0 (dip.x Bk)=true :=by rw [dip.hx_black];dsimp [Bk];simp [show (k-1) % 2=1 by omega]
  have h1:=GP (dip.x Bk) X2
  have h2:=GP b Rw
  have cc:A3 (dip.x Bk)=a:=by rw [dip.hx_next Bk,Hw]
  have l7:A3 b=dip.y Bk:=by dsimp [b];rw [← Hw,dip.hy_next Bk]
  rw [cc,QN] at h1;rw [l7] at h2
  have VA:BM (dip.x Bk)=BM b :=by rw [← Tz];exact Cf b Rw
  have hmul:Af b*Af (dip.x Bk)=1:=by
   have:=dip.hxy_corner ⟨k,JO⟩ Hr
   have Ip:(⟨k,JO⟩:Fi 64)-1=Bk :=by apply Fe;rw [Fv];dsimp [Bk];omega
   rwa [Ip] at this
  rw [h1,h2,VA,ml,← ma,hmul,mn,mo]
 have RJ:A0 b=false→ val b=val (r a):=by
  intro PO
  have h1:=GO b PO
  have dq:A0 (dip.x Bk)=false :=by rw [← Tz,E4,PO]
  have h2:=GO (dip.x Bk) dq
  rw [Tz] at h1;rw [QV] at h2;exact (h2.trans h1).symm
 constructor
 ·intro d hd
  have D6:r'*A3=Ev (r a) b*(Ev a (r b)*(r*A3)):=Dg r A3 hi a b
  rw [D6,Eu,Eu]
  have Xv:A0 ((r*A3) d)=false:=by rw [E4,hd]
  have WY:val (Ev a (r b) ((r*A3) d))=val ((r*A3) d):=by
   by_cases SL:A0 a=false
   ·exact Br val (RK SL) _
   ·have Ry:(r*A3) d≠a:=fun h=>SL (h ▸ Xv)
    have cN:(r*A3) d≠r b:=fun h=>SL (J4.trans (h ▸ Xv))
    rw [Es Ry cN]
  have WX:val (Ev (r a) b (Ev a (r b) ((r*A3) d)))=val (Ev a (r b) ((r*A3) d)):=by
   by_cases PO:A0 b=false
   ·exact Br val (RJ PO).symm _
   ·have bL:A0 (Ev a (r b) ((r*A3) d))=false:=by
     rw [Br A0 J4,Xv]
    have Ry:Ev a (r b) ((r*A3) d)≠b:=fun h=>PO (h ▸ bL)
    have cN:Ev a (r b) ((r*A3) d)≠r a:=fun h=>PO (HZ.symm.trans (h ▸ bL))
    rw [Es cN Ry]
  rw [WX,WY,GO d hd]
 ·intro d hd
  have hval_r':val (r' d)=val (r d):=by
   have ap:A0 (r d)=false:=by rw [EH,hd];rfl
   by_cases h1:d=a
   ·subst h1
    rw [CI r hn OA];exact RJ (HZ.symm.trans ap)
   ·by_cases h2:d=b
    ·subst h2
     have Uv:r' b=a:=by rw [← CI r hn OA,CA r hi]
     rw [Uv];exact RK (J4.trans ap)
    ·by_cases h3:r d=a
     ·have YY:d=r a:=by rw [← h3,hi]
      rw [YY,C1 r hn OA,hi];exact (RK (h3 ▸ ap)).symm
     ·by_cases h4:r d=b
      ·have YY:d=r b:=by rw [← h4,hi]
       have fJ:r' (r b)=r a :=by rw [← C1 r hn OA,CA r hi]
       rw [YY,fJ,hi];exact (RJ (h4 ▸ ap)).symm
      ·rw [D1 r hi h1 h2 h3 h4]
  rw [hval_r'];exact GP d hd
end DipoleRepair
end Cz
namespace Cz
open Equiv OAI.A5 OAI.A5.AA
open scoped BigOperators Classical
section ClosedSphereSection
variable {A V R:Type} [Gr A]
 (tag:R→ Fi 32→ V) (A7:R→ Fi 32→ A)
structure DF where
 Aq:Type
 [finiteDart:Fn Aq]
 reverse:Ei Aq
 A3:Ei Aq
 Aa:Iv reverse
 Ay:∀ d,reverse d≠d
 Bj:An reverse A3
 A0:Aq→ Bo
 Av:∀ d,A0 (reverse d)=!A0 d
 AB:∀ d,A0 ((reverse*A3) d)=A0 d
 BM:Aq→ V
 AZ:∀ d,BM (reverse d)=BM d
 AU:∀ d,A0 d=true→ BM ((reverse*A3) d)=BM d
 Af:Aq→ A
 EM:∀ d,Du tag A7 A3 A0 BM Af d
instance (S:DF tag A7):Fn S.Aq:=S.finiteDart
def DF.restrict {tag:R→ Fi 32→ V} {A7:R→ Fi 32→ A} (S:DF tag A7) (p:S.Aq→ Prop) (hr:∀ d,p (S.reverse d)↔p d) (hn:∀ d,p (S.A3 d)↔p d):DF tag A7 where
 Aq:={d:S.Aq // p d}
 finiteDart:=ir
 reverse:=S.reverse.subtypePerm hr
 A3:=S.A3.subtypePerm hn
 Aa:=fun x=>Su (S.Aa x.val)
 Ay:=fun x h=>S.Ay x.val (cn Sb h)
 Bj:=S.Bj.restrict p hr hn
 A0:=fun x=>S.A0 x.val
 Av:=fun x=>S.Av x.val
 AB:=fun x=>S.AB x.val
 BM:=fun x=>S.BM x.val
 AZ:=fun x=>S.AZ x.val
 AU:=fun x hx=>S.AU x.val hx
 Af:=fun x=>S.Af x.val
 EM:=fun x=>(S.EM x.val).subtype tag A7 hn
lemma CL {D:Type*} (r A3:Ei D) (p:D→ Prop) (hr:∀ d,p (r d)↔p d) (hn:∀ d,p (A3 d)↔p d):r.subtypePerm hr*A3.subtypePerm hn=(r*A3).subtypePerm (fun d=>by rw [Eu];exact (hr (A3 d)).trans (hn d)) :=by ext x;rfl
lemma Bm {D:Type*} [Fn D] (r A3:Ei D) (p:D→ Prop) (hr:∀ d,p (r d)↔p d) (hn:∀ d,p (A3 d)↔p d) (c:D→ A) (x:{d:D // p d}):Ai (r.subtypePerm hr*A3.subtypePerm hn) (fun y=>c y.val) x=Ai (r*A3) c x.val :=by rw [CL r A3 p hr hn,G4]
lemma G0 {D:Type*} [Fn D] (f:Ei D) (p:D→ Prop) (hp:∀ d,p (f d)↔p d) (x y:{d:D // p d}):(f.subtypePerm hp).SameCycle x y↔f.SameCycle x.val y.val:=by
 have hpow:∀ k,((f.subtypePerm hp ^ k) x).val=(f ^ k) x.val:=by
  intro k;induction k with
  | zero=>rfl
  | succ k ih=>rw [po,Eu,po,Eu];exact cn f ih
 simp only [A2,Subtype.ext_iff,hpow]
lemma F8 {D:Type*} [Fn D] (r A3:Ei D) (p:D→ Prop) (hr:∀ d,p (r d)↔p d) (hn:∀ d,p (A3 d)↔p d) (x y:{d:D // p d}):(r.subtypePerm hr*A3.subtypePerm hn).SameCycle x y↔(r*A3).SameCycle x.val y.val :=by rw [CL r A3 p hr hn,G0]
lemma D3 {D:Type*} [Fn D] (p:D→ Prop) {d₁:D} (hnot:¬ p d₁):Ft {d:D // p d} < Ft D:=by
 have h1:=Fb p
 have h2:=fc p
 have Ou:0 < Ft {d:D // ¬ p d}:=Fintype.card_pos_iff.mpr ⟨⟨d₁,hnot⟩⟩
 omega
lemma KE {D:Type*} [Fn D] {r A3:Ei D} {A0:D→ Bo} {BM:D→ V} {Af:D→ A} (hi:Iv r) (dip:Nm A3 A0 BM Af) (K9:∀ j:Fi 64,r (dip.x j)=dip.y j) {d:D} (DJ:A0 d=true) (Ek:d∈ra dip.x∨d∈ra dip.y):Ai (r*A3) Af d=1:=by
 rcases Ek with ⟨j,rfl⟩ | ⟨j,rfl⟩
 ·have jG:j.val % 2=1:=by
   have:=dip.hx_black j;rw [DJ] at this;simp at this;exact this
  let k:Fi 64:=j+1
  have Hr:k.val % 2=0 :=by change (j.val+1) % 64 % 2=0;omega
  have lc:k-1=j:=by dsimp [k];abel
  have h1:(r*A3) (dip.x j)=dip.y k :=by change r (A3 (dip.x j))=dip.y (j+1);rw [dip.hx_next,K9]
  have h2:(r*A3) (dip.y k)=dip.x j :=by change r (A3 (dip.y (j+1)))=dip.x j;rw [dip.hy_next,← K9 j,hi]
  have DU:dip.y k≠dip.x j:=(dip.hxy_disj _ _).symm
  have hp:=DN (r*A3) Af DU h2 h1
  have hmul:Af (dip.y k)*Af (dip.x j)=1 :=by simpa [lc] using dip.hxy_corner k Hr
  rw [hmul] at hp;exact (Aw (r*A3) Af (h2 ▸ Perm.sameCycle_apply_left.mpr (Ee _ _))).mp hp
 ·have b1:j.val % 2=0:=by
   have:=dip.hy_black j;rw [DJ] at this;simp at this;exact this
  let p:Fi 64:=j-1
  have XK:p+1=j:=by dsimp [p];abel
  have h1:(r*A3) (dip.y j)=dip.x p :=by change r (A3 (dip.y j))=dip.x p;rw [← XK,dip.hy_next,← K9 p,hi]
  have h2:(r*A3) (dip.x p)=dip.y j :=by change r (A3 (dip.x p))=dip.y j;rw [dip.hx_next,XK,K9]
  have DU:dip.y j≠dip.x p:=(dip.hxy_disj _ _).symm
  rw [DN (r*A3) Af DU h1 h2];exact dip.hxy_corner j b1
lemma Gm (DD:∀ s,Ij (tag s)) (Dl:∀ s₁ s₂ j k u v,j≠k→ tag s₁ j=tag s₂ u→ tag s₁ k=tag s₂ v→ s₁=s₂) (HV:∀ s j,A7 s j≠1):∀ (N:ℕ) (S:DF tag A7),Ft S.Aq ≤ N→ ∀ (z₀:S.Aq),S.A0 z₀=true→ Ai (S.reverse*S.A3) S.Af z₀≠1→ (∀ d,S.A0 d=true→ ¬ (S.reverse*S.A3).SameCycle d z₀→ Ai (S.reverse*S.A3) S.Af d=1)→ fl:=by
 intro N
 induction N using sg with
 | h N ih =>
  intro S hN z₀ hz₀B f9 YK
  haveI:No S.Aq:=⟨z₀⟩
  by_cases GA:∀ d:S.Aq,A1 S.reverse S.A3 d z₀
  ·have DL:Ae S.reverse S.A3=1:=by
    rw [C0];intro a b;exact (A1 S.reverse S.A3).trans (GA a)
     ((A1 S.reverse S.A3).symm (GA b))
   by_cases HY:∀ d:S.Aq,S.A0 d=false→ 3 ≤ mi (S.reverse*S.A3) d
   ·apply HS S.reverse S.A3
     S.Aa S.Ay S.Bj DL
     S.A0 S.Av S.AB
    ·intro d
     cases hb : S.A0 d with
     | true=>exact (S.EM d hb).1
     | false =>
      exact Du.EL tag A7 S.Av S.AB hb
       (S.EM (S.A3.symm d))
    ·exact HY
    ·exact hz₀B
    ·intro d DJ dx
     have YG:Ai (S.reverse*S.A3) S.Af d=1:=YK d DJ dx
     have cV:S.Af d≠1:=Du.PV tag A7 HV DJ (S.EM d)
     have Ou:=Az (S.reverse*S.A3) d
     by_contra LE
     have h1:mi (S.reverse*S.A3) d=1:=by omega
     have Vd:(S.reverse*S.A3) d=d:=by
      have:=Ag (S.reverse*S.A3) d
      rw [h1,pn] at this;exact this
     rw [NU (S.reverse*S.A3) S.Af Vd] at YG;exact cV YG
   ·push Nt at HY
    obtain ⟨d₁,hd₁W,ba⟩:=HY
    have bb:2 ≤ mi (S.reverse*S.A3) d₁:=MN tag A7 DD S.Av S.AB S.AZ
      hd₁W (S.EM (S.A3.symm d₁))
    have XC:mi (S.reverse*S.A3) d₁=2:=by omega
    obtain ⟨dip,_,_,YX⟩:=HM tag A7 DD Dl
     S.Aa S.Av S.AB S.AZ
     hd₁W XC (S.EM (S.A3.symm d₁)) (S.EM (S.A3.symm ((S.reverse*S.A3) d₁)))
    have apply_ih_sub:∀ (r':Ei S.Aq)
      (hi':Iv r') (hn':∀ d,r' d≠d) (hp':An r' S.A3)
      (hrB':∀ d,S.A0 (r' d)=!S.A0 d)
      (hvB':∀ d,S.A0 ((r'*S.A3) d)=S.A0 d)
      (hfacR':∀ d,S.BM (r' d)=S.BM d)
      (hfacB':∀ d,S.A0 d=true→ S.BM ((r'*S.A3) d)=S.BM d)
      (p:S.Aq→ Prop) (PN:∀ d,p (r' d)↔p d) (SZ:∀ d,p (S.A3 d)↔p d)
      (d_out:S.Aq) (JN:¬ p d_out)
      (z:S.Aq) (eg:p z) (XQ:S.A0 z=true)
      (IA:Ai (r'*S.A3) S.Af z≠1)
      (DW:∀ d,p d→ S.A0 d=true→ ¬ (r'*S.A3).SameCycle d z→ Ai (r'*S.A3) S.Af d=1),fl:=by
     intro r' hi' hn' hp' hrB' hvB' hfacR' hfacB' p PN SZ d_out JN z eg XQ IA DW
     let S':DF tag A7 :=
      {Aq:=S.Aq,finiteDart:=S.finiteDart,reverse:=r',A3:=S.A3,
       Aa:=hi',Ay:=hn',Bj:=hp',
       A0:=S.A0,Av:=hrB',AB:=hvB',
       BM:=S.BM,AZ:=hfacR',AU:=hfacB',
       Af:=S.Af,EM:=S.EM }
     let Ssub:=S'.restrict p PN SZ
     have Ke:Ft Ssub.Aq < N:=(D3 p JN).trans_le hN
     have XW:Ssub.reverse*Ssub.A3=(r'*S.A3).subtypePerm (fun d=>by rw [Eu];exact (PN (S.A3 d)).trans (SZ d)):=CL r' S.A3 p PN SZ
     apply ih (Ft Ssub.Aq) Ke Ssub lr ⟨z,eg⟩ XQ
     ·exact (Bm r' S.A3 p PN SZ S.Af ⟨z,eg⟩).symm ▸ IA
     ·intro x UH Vv
      have hnot_sc':¬ (r'*S.A3).SameCycle x.val z:=fun h=>Vv ((F8 r' S.A3 p PN SZ x ⟨z,eg⟩).mpr h)
      exact (Bm r' S.A3 p PN SZ S.Af x).trans
       (DW x.val x.property UH hnot_sc')
    suffices KS:∀ (rem:ℕ) (k:ℕ),1 ≤ k→ k≤64→ rem=64-k→ ∀ (r:Ei S.Aq),Iv r→ (∀ d,r d≠d)→ An r S.A3→ Ae r S.A3=1→ (∀ d,S.A0 (r d)=!S.A0 d)→ (∀ d,S.A0 ((r*S.A3) d)=S.A0 d)→ (∀ d,S.BM (r d)=S.BM d)→ (∀ d,S.A0 d=true→ S.BM ((r*S.A3) d)=S.BM d)→ (∀ j:Fi 64,j.val < k→ r (dip.x j)=dip.y j)→ ∀ (z:S.Aq),S.A0 z=true→ Ai (r*S.A3) S.Af z≠1→ (∀ d,S.A0 d=true→ ¬ (r*S.A3).SameCycle d z→ Ai (r*S.A3) S.Af d=1)→ fl by
     exact KS 63 1 (by omega) (by omega) rf S.reverse S.Aa S.Ay
      S.Bj DL S.Av S.AB S.AZ S.AU
      (fun j hj=>by have iG:j=0:=Fe (by omega);rw [iG];exact YX)
      z₀ hz₀B f9 YK
    intro rem
    induction rem with
    | zero =>
     intro k WG JO cJ r hi hn hp hc EH E4 BV Cf K8 z XQ IA DW
     have UL:k=64:=by omega
     have K9:∀ j:Fi 64,r (dip.x j)=dip.y j:=fun j=>K8 j (by omega)
     let p:S.Aq→ Prop:=fun d=>d∉ra dip.x∧d∉ra dip.y
     have PN:∀ d,p (r d)↔p d:=by
      have h1:∀ d,(r d∈ra dip.x∨r d∈ra dip.y)↔(d∈ra dip.x∨d∈ra dip.y):=by
       intro d;constructor
       ·rintro (⟨j,hj⟩ | ⟨j,hj⟩)
        ·exact Oi ⟨j,by rw [← K9 j,hj,hi]⟩
        ·exact On ⟨j,by rw [← hi (dip.x j),K9 j,hj,hi]⟩
       ·rintro (⟨j,rfl⟩ | ⟨j,rfl⟩)
        ·exact Oi ⟨j,(K9 j).symm⟩
        ·exact On ⟨j,by rw [← K9 j,hi]⟩
      intro d;have mY:=h1 d;dsimp only [p];tauto
     have SZ:∀ d,p (S.A3 d)↔p d:=by
      have h1:∀ d,S.A3 d∈ra dip.x↔d∈ra dip.x:=by
       intro d;constructor
       ·rintro ⟨j,hj⟩;exact ⟨j-1,S.A3.injective (by rw [dip.hx_next,sx];exact hj)⟩
       ·rintro ⟨j,rfl⟩;exact ⟨j+1,(dip.hx_next j).symm⟩
      have h2:∀ d,S.A3 d∈ra dip.y↔d∈ra dip.y:=by
       intro d;constructor
       ·rintro ⟨j,hj⟩;exact ⟨j+1,S.A3.injective (by rw [dip.hy_next];exact hj)⟩
       ·rintro ⟨j,rfl⟩
        exact ⟨j-1,by symm;have:=dip.hy_next (j-1);rwa [sx] at this⟩
      intro d;dsimp only [p];rw [h1,h2]
     have eg:p z:=by
      dsimp only [p];by_contra hnot
      have Ek:z∈ra dip.x∨z∈ra dip.y:=by tauto
      exact IA (KE hi dip K9 XQ Ek)
     have JN:¬ p (dip.x 0):=fun h=>h.1 ⟨0,rf⟩
     exact apply_ih_sub r hi hn hp EH E4 BV Cf p PN SZ (dip.x 0) JN z eg XQ
      IA (fun d _ DJ HT=>DW d DJ HT)
    | succ rem ih_rem =>
     intro k WG JO cJ r hi hn hp hc EH E4 BV Cf K8 z XQ IA DW
     have Jb:k<64:=by omega
     have BU:=Kw hi hn hp hc EH E4 BV Cf dip WG Jb K8
     let a:=dip.x ⟨k,Jb⟩
     let b:=dip.y ⟨k,Jb⟩
     let r':=BX r a b
     let vt:=r*S.A3
     let vt':=r'*S.A3
     obtain ⟨hi',hn',hp',hrB',hvB',hfacR',hfacB',Ov,H8,JE⟩:=BU
     by_cases Wa:r a=b
     ·have PP:r'=r:=H8 Wa
      exact ih_rem (k+1) (by omega) (by omega) (by omega) r' hi' hn' hp'
       (by rwa [PP]) hrB' hvB' hfacR' hfacB'
       (fun j hj=>Ov j (by omega)) z XQ (by rwa [PP])
       (fun d DJ HT=>by rw [PP] at HT ⊢;exact DW d DJ HT)
     ·obtain ⟨HW,WR,RB,K5,IQ,M2,BO,Jv⟩:=JE Wa
      let u:=r a
      let v:=r b
      let Bk:Fi 64:=⟨k-1,by omega⟩
      by_cases Hr:k % 2=0
      ·
       have Rw:S.A0 b=true:=by dsimp [b];rw [dip.hy_black];simp [Hr]
       have eK:S.A0 u=true:=by
        have SL:S.A0 a=false :=by dsimp [a];rw [dip.hx_black];simp [show k % 2≠1 by omega]
        dsimp [u];rw [EH,SL];rfl
       have TE:Ai vt' S.Af b=1:=by
        rw [DN vt' S.Af IQ RB K5]
        have h:=dip.hxy_corner ⟨k,Jb⟩ Hr
        have Ip:(⟨k,Jb⟩:Fi 64)-1=Bk :=by apply Fe;rw [Fv];dsimp [Bk];omega
        rwa [Ip] at h
       have aE:Ai vt' S.Af u=Ai vt S.Af u:=by
        have h:=(M2 u (eK.trans Rw.symm)).2.2.2
        rw [TE,mo] at h;exact h.symm
       let z':S.Aq:=if vt.SameCycle z u then u else z
       have cE:S.A0 z'=true:=by dsimp [z'];split_ifs <;> assumption
       have WW:Ai vt' S.Af z'≠1:=by
        dsimp [z'];split_ifs with bt
        ·rw [aE]
         intro h1;exact IA ((Aw vt S.Af bt).mp h1)
        ·rw [(M2 z (XQ.trans Rw.symm)).1 bt]
         exact IA
       have Vn:∀ d,S.A0 d=true→ ¬ vt'.SameCycle d z'→ Ai vt' S.Af d=1:=by
        intro d DJ HT
        by_cases WI:vt.SameCycle d u
        ·rcases (M2 d (DJ.trans Rw.symm)).2.1 WI with ZZ | hdu'
         ·exact (Aw vt' S.Af ZZ).mp TE
         ·have gS:¬ vt.SameCycle z u:=by
           intro bt;apply HT;dsimp [z'];rw [ip bt];exact hdu'
          have gh:Ai vt' S.Af u=1:=aE.trans (DW u eK (fun h=>gS h.symm))
          exact (Aw vt' S.Af hdu').mp gh
        ·rw [(M2 d (DJ.trans Rw.symm)).1 WI]
         apply DW d DJ;intro Yq;apply HT
         have kZ:¬ vt.SameCycle z u:=fun h=>WI (Yq.trans h)
         dsimp [z'];rw [ie kZ]
         have Vt:∀ t,(vt' ^ t) d=(vt ^ t) d:=by
          intro t;induction t with
          | zero=>rfl
          | succ t iht =>
           have lO:¬ vt.SameCycle ((vt ^ t) d) u:=fun h =>
            WI (((A2 vt d _).mpr ⟨t,rf⟩).trans h)
           have hdB':S.A0 ((vt ^ t) d)=S.A0 b:=by
            rw [Rw];clear iht lO;induction t with
            | zero=>exact DJ
            | succ m ihm=>rw [po,Eu,E4,ihm]
           have TJ:vt' ((vt ^ t) d)=vt ((vt ^ t) d):=by
            have D6:vt'=Ev u b*(Ev a v*vt):=Dg r S.A3 hi a b
            rw [D6];change Ev u b (Ev a v (vt ((vt ^ t) d)))=vt ((vt ^ t) d)
            have SL:S.A0 a=false :=by dsimp [a];rw [dip.hx_black];simp [show k % 2≠1 by omega]
            have kE:S.A0 v=false:=by dsimp [v];rw [EH,Rw];rfl
            have Vb:S.A0 (vt ((vt ^ t) d))=true :=by rw [E4,hdB',Rw]
            have Yz:Ev a v (vt ((vt ^ t) d))=vt ((vt ^ t) d):=Es
              (fun h=>by rw [h,SL] at Vb;simp at Vb)
              (fun h=>by rw [h,kE] at Vb;simp at Vb)
            rw [Yz]
            have T5:vt.SameCycle d (vt ((vt ^ t) d)):=(A2 vt d _).mpr ⟨t+1,by rw [po];rfl⟩
            exact Es
             (fun h=>WI (by rw [← h];exact T5))
             (fun h=>by
              have j2:vt.SameCycle d b:=by rw [← h];exact T5
              exact WI (j2.trans HW.symm))
           calc (vt' ^ (t+1)) d=vt' ((vt' ^ t) d):=by rw [po];rfl
            _=vt' ((vt ^ t) d):=cn vt' iht
            _=vt ((vt ^ t) d):=TJ
            _=(vt ^ (t+1)) d:=by rw [po];rfl
         obtain ⟨t,ht⟩:=(A2 vt d z).mp Yq
         exact (A2 vt' d z).mpr ⟨t,by rw [Vt,ht]⟩
       rcases Jv with ⟨IK,_,_,_⟩ | ⟨_,_,_,C3,Ve,_,_,_,_⟩
       ·exact ih_rem (k+1) (by omega) (by omega) (by omega) r' hi' hn' hp' IK
         hrB' hvB' hfacR' hfacB' (fun j hj=>Ov j (by omega)) z' cE WW Vn
       ·rcases Ve z' with iW | Y3
        ·exact apply_ih_sub r' hi' hn' hp' hrB' hvB' hfacR' hfacB'
          (fun d=>A1 r' S.A3 d (dip.x 0))
          (fun d=>Ba r' S.A3 d (dip.x 0))
          (fun d=>Bb r' S.A3 d (dip.x 0))
          u (fun h=>C3 ((A1 r' S.A3).symm h))
          z' iW cE WW (fun d _ DJ HT=>Vn d DJ HT)
        ·exact apply_ih_sub r' hi' hn' hp' hrB' hvB' hfacR' hfacB'
          (fun d=>A1 r' S.A3 d u)
          (fun d=>Ba r' S.A3 d u)
          (fun d=>Bb r' S.A3 d u)
          (dip.x 0) C3
          z' Y3 cE WW (fun d _ DJ HT=>Vn d DJ HT)
      ·
       have X7:k % 2=1:=by omega
       have Ga:S.A0 a=true:=by dsimp [a];rw [dip.hx_black];simp [X7]
       have PO:S.A0 b=false:=by dsimp [b];rw [dip.hy_black];simp [Hr]
       have TA:S.A0 v=true:=by dsimp [v];rw [EH,PO];rfl
       have kI:S.A0 u=false:=by dsimp [u];rw [EH,Ga];rfl
       have MI:∀ d,S.A0 d=true→ ¬ vt.SameCycle d a→ ¬ vt.SameCycle d v→ ∀ t,(vt' ^ t) d=(vt ^ t) d:=by
        intro d DJ Oq V4 t
        induction t with
        | zero=>rfl
        | succ t iht =>
         have TJ:vt' ((vt ^ t) d)=vt ((vt ^ t) d):=by
          have D6:vt'=Ev u b*(Ev a v*vt):=Dg r S.A3 hi a b
          rw [D6];change Ev u b (Ev a v (vt ((vt ^ t) d)))=vt ((vt ^ t) d)
          have Vb:S.A0 (vt ((vt ^ t) d))=true:=by
           rw [E4];clear iht;induction t with
           | zero=>exact DJ
           | succ m ihm=>rw [po,Eu,E4,ihm]
          have T5:vt.SameCycle d (vt ((vt ^ t) d)):=(A2 vt d _).mpr ⟨t+1,by rw [po];rfl⟩
          have Yz:Ev a v (vt ((vt ^ t) d))=vt ((vt ^ t) d):=Es
            (fun h=>Oq (by rw [← h];exact T5))
            (fun h=>V4 (by rw [← h];exact T5))
          rw [Yz];exact Es
           (fun h=>by rw [h,kI] at Vb;simp at Vb)
           (fun h=>by rw [h,PO] at Vb;simp at Vb)
         calc (vt' ^ (t+1)) d=vt' ((vt' ^ t) d):=by rw [po];rfl
          _=vt' ((vt ^ t) d):=cn vt' iht
          _=vt ((vt ^ t) d):=TJ
          _=(vt ^ (t+1)) d:=by rw [po];rfl
       rcases Jv with
        ⟨IK,QO,MJ,IL⟩ |
        ⟨_,Dk,_,C3,Ve,J5,J3,Pg,Dx⟩
       ·
        by_cases KR:vt.SameCycle z a
        ·have V4:¬ vt.SameCycle v z:=fun h=>QO (KR.symm.trans h.symm)
         have Q1:Ai vt S.Af v=1:=DW v TA V4
         have hcpa':Ai vt' S.Af a≠1 :=by rw [MJ,Q1,mo];intro h1;exact IA ((Aw vt S.Af KR).mp h1)
         apply ih_rem (k+1) (by omega) (by omega) (by omega) r' hi' hn' hp' IK
          hrB' hvB' hfacR' hfacB' (fun j hj=>Ov j (by omega)) a Ga hcpa'
         intro d DJ HT
         have Oq:¬ vt.SameCycle d a:=fun h=>HT (IL d (DJ.trans Ga.symm) (On h))
         have hnv':¬ vt.SameCycle d v:=fun h=>HT (IL d (DJ.trans Ga.symm) (Oi h))
         rw [BO d (DJ.trans Ga.symm) Oq hnv']
         exact DW d DJ (fun h=>Oq (h.trans KR))
        ·by_cases WJ:vt.SameCycle z v
         ·have Jt:Ai vt S.Af a=1:=DW a Ga (fun h=>KR h.symm)
          have hcpa':Ai vt' S.Af a≠1 :=by rw [MJ,Jt,oe];intro h1;exact IA ((Aw vt S.Af WJ).mp h1)
          apply ih_rem (k+1) (by omega) (by omega) (by omega) r' hi' hn' hp' IK
           hrB' hvB' hfacR' hfacB' (fun j hj=>Ov j (by omega)) a Ga hcpa'
          intro d DJ HT
          have Oq:¬ vt.SameCycle d a:=fun h=>HT (IL d (DJ.trans Ga.symm) (On h))
          have hnv':¬ vt.SameCycle d v:=fun h=>HT (IL d (DJ.trans Ga.symm) (Oi h))
          rw [BO d (DJ.trans Ga.symm) Oq hnv']
          exact DW d DJ (fun h=>hnv' (h.trans WJ))
         ·have Jt:Ai vt S.Af a=1:=DW a Ga (fun h=>KR h.symm)
          have Q1:Ai vt S.Af v=1:=DW v TA (fun h=>WJ h.symm)
          have hcpa':Ai vt' S.Af a=1:=by rw [MJ,Jt,Q1,mo]
          have hzdef':Ai vt' S.Af z≠1 :=by rw [BO z (XQ.trans Ga.symm) KR WJ];exact IA
          apply ih_rem (k+1) (by omega) (by omega) (by omega) r' hi' hn' hp' IK
           hrB' hvB' hfacR' hfacB' (fun j hj=>Ov j (by omega)) z XQ hzdef'
          intro d DJ HT
          by_cases GZ:vt.SameCycle d a∨vt.SameCycle d v
          ·exact (Aw vt' S.Af (IL d (DJ.trans Ga.symm) GZ)).mp hcpa'
          ·push Nt at GZ
           rw [BO d (DJ.trans Ga.symm) GZ.1 GZ.2];apply DW d DJ;intro Yq;apply HT;obtain ⟨t,ht⟩:=(A2 vt d z).mp Yq
           exact (A2 vt' d z).mpr ⟨t,by rw [MI d DJ GZ.1 GZ.2,ht]⟩
       ·
        have BJ:∀ d₁ d₂,A1 r' S.A3 d₁ (dip.x 0)→ A1 r' S.A3 d₂ u→ ¬ vt'.SameCycle d₁ d₂:=by
         intro d₁ d₂ h1 h2 My
         have hc:=Cd r' S.A3 My
         exact C3 ((A1 r' S.A3).trans ((A1 r' S.A3).symm h1) ((A1 r' S.A3).trans hc h2))
        by_cases KR:vt.SameCycle z a
        ·have aV:Ai vt' S.Af a*Ai vt' S.Af v≠1:=by
          rw [← Pg];intro h1;exact IA ((Aw vt S.Af KR).mp h1)
         by_cases hcpa':Ai vt' S.Af a≠1
         ·apply apply_ih_sub r' hi' hn' hp' hrB' hvB' hfacR' hfacB'
           (fun d=>A1 r' S.A3 d (dip.x 0))
           (fun d=>Ba r' S.A3 d (dip.x 0))
           (fun d=>Bb r' S.A3 d (dip.x 0))
           u (fun h=>C3 ((A1 r' S.A3).symm h))
           a J5 Ga hcpa'
          intro d bv DJ HT
          by_cases GZ:vt.SameCycle d a
          ·rcases Dx d (DJ.trans Ga.symm) GZ with h1 | h2
           ·exact ab h1 HT
           ·exact ab h2 (BJ d v bv J3)
          ·have T0:¬ vt.SameCycle d v:=fun h=>GZ (h.trans Dk.symm)
           rw [BO d (DJ.trans Ga.symm) GZ T0]
           exact DW d DJ (fun h=>GZ (h.trans KR))
         ·push Nt at hcpa'
          have hcpv':Ai vt' S.Af v≠1 :=by intro h1;exact aV (by rw [hcpa',h1,mo])
          apply apply_ih_sub r' hi' hn' hp' hrB' hvB' hfacR' hfacB'
           (fun d=>A1 r' S.A3 d u)
           (fun d=>Ba r' S.A3 d u)
           (fun d=>Bb r' S.A3 d u)
           (dip.x 0) C3
           v J3 TA hcpv'
          intro d Jd DJ HT
          by_cases GZ:vt.SameCycle d a
          ·rcases Dx d (DJ.trans Ga.symm) GZ with h1 | h2
           ·exact ab h1.symm (BJ a d J5 Jd)
           ·exact ab h2 HT
          ·have T0:¬ vt.SameCycle d v:=fun h=>GZ (h.trans Dk.symm)
           rw [BO d (DJ.trans Ga.symm) GZ T0]
           exact DW d DJ (fun h=>GZ (h.trans KR))
        ·have WJ:¬ vt.SameCycle z v:=fun h=>KR (h.trans Dk.symm)
         have Kd:Ai vt' S.Af a*Ai vt' S.Af v=1:=by
          rw [← Pg]
          exact DW a Ga (fun h=>KR h.symm)
         have hzdef':Ai vt' S.Af z≠1 :=by rw [BO z (XQ.trans Ga.symm) KR WJ];exact IA
         rcases Ve z with jP | Wf
         ·by_cases hcpv':Ai vt' S.Af v≠1
          ·apply apply_ih_sub r' hi' hn' hp' hrB' hvB' hfacR' hfacB'
            (fun d=>A1 r' S.A3 d u)
            (fun d=>Ba r' S.A3 d u)
            (fun d=>Bb r' S.A3 d u)
            (dip.x 0) C3
            v J3 TA hcpv'
           intro d Jd DJ HT
           by_cases GZ:vt.SameCycle d a
           ·rcases Dx d (DJ.trans Ga.symm) GZ with h1 | h2
            ·exact ab h1.symm (BJ a d J5 Jd)
            ·exact ab h2 HT
           ·have T0:¬ vt.SameCycle d v:=fun h=>GZ (h.trans Dk.symm)
            rw [BO d (DJ.trans Ga.symm) GZ T0];apply DW d DJ;intro Yq;obtain ⟨t,ht⟩:=(A2 vt d z).mp Yq
            have hsc':vt'.SameCycle d z:=(A2 vt' d z).mpr ⟨t,by rw [MI d DJ GZ T0,ht]⟩
            exact BJ z d jP Jd hsc'.symm
          ·push Nt at hcpv'
           have hcpa':Ai vt' S.Af a=1 :=by simpa [hcpv'] using Kd
           apply apply_ih_sub r' hi' hn' hp' hrB' hvB' hfacR' hfacB'
            (fun d=>A1 r' S.A3 d (dip.x 0))
            (fun d=>Ba r' S.A3 d (dip.x 0))
            (fun d=>Bb r' S.A3 d (dip.x 0))
            u (fun h=>C3 ((A1 r' S.A3).symm h))
            z jP XQ hzdef'
           intro d bv DJ HT
           by_cases GZ:vt.SameCycle d a
           ·rcases Dx d (DJ.trans Ga.symm) GZ with h1 | h2
            ·exact (Aw vt' S.Af h1).mp hcpa'
            ·exact ab h2 (BJ d v bv J3)
           ·have T0:¬ vt.SameCycle d v:=fun h=>GZ (h.trans Dk.symm)
            rw [BO d (DJ.trans Ga.symm) GZ T0];apply DW d DJ;intro Yq;obtain ⟨t,ht⟩:=(A2 vt d z).mp Yq
            exact HT ((A2 vt' d z).mpr ⟨t,by rw [MI d DJ GZ T0,ht]⟩)
         ·by_cases hcpa':Ai vt' S.Af a≠1
          ·apply apply_ih_sub r' hi' hn' hp' hrB' hvB' hfacR' hfacB'
            (fun d=>A1 r' S.A3 d (dip.x 0))
            (fun d=>Ba r' S.A3 d (dip.x 0))
            (fun d=>Bb r' S.A3 d (dip.x 0))
            u (fun h=>C3 ((A1 r' S.A3).symm h))
            a J5 Ga hcpa'
           intro d bv DJ HT
           by_cases GZ:vt.SameCycle d a
           ·rcases Dx d (DJ.trans Ga.symm) GZ with h1 | h2
            ·exact ab h1 HT
            ·exact ab h2 (BJ d v bv J3)
           ·have T0:¬ vt.SameCycle d v:=fun h=>GZ (h.trans Dk.symm)
            rw [BO d (DJ.trans Ga.symm) GZ T0];apply DW d DJ;intro Yq;obtain ⟨t,ht⟩:=(A2 vt d z).mp Yq
            have hsc':vt'.SameCycle d z:=(A2 vt' d z).mpr ⟨t,by rw [MI d DJ GZ T0,ht]⟩
            exact BJ d z bv Wf hsc'
          ·push Nt at hcpa'
           have hcpv':Ai vt' S.Af v=1 :=by simpa [hcpa'] using Kd
           apply apply_ih_sub r' hi' hn' hp' hrB' hvB' hfacR' hfacB'
            (fun d=>A1 r' S.A3 d u)
            (fun d=>Ba r' S.A3 d u)
            (fun d=>Bb r' S.A3 d u)
            (dip.x 0) C3
            z Wf XQ hzdef'
           intro d Jd DJ HT
           by_cases GZ:vt.SameCycle d a
           ·rcases Dx d (DJ.trans Ga.symm) GZ with h1 | h2
            ·exact ab h1.symm (BJ a d J5 Jd)
            ·exact (Aw vt' S.Af h2).mp hcpv'
           ·have T0:¬ vt.SameCycle d v:=fun h=>GZ (h.trans Dk.symm)
            rw [BO d (DJ.trans Ga.symm) GZ T0];apply DW d DJ;intro Yq;obtain ⟨t,ht⟩:=(A2 vt d z).mp Yq
            exact HT ((A2 vt' d z).mpr ⟨t,by rw [MI d DJ GZ T0,ht]⟩)
  ·push Nt at GA
   obtain ⟨d_out,JN⟩:=GA
   let p:S.Aq→ Prop:=fun d=>A1 S.reverse S.A3 d z₀
   have PN:∀ d,p (S.reverse d)↔p d:=fun d=>Ba S.reverse S.A3 d z₀
   have SZ:∀ d,p (S.A3 d)↔p d:=fun d=>Bb S.reverse S.A3 d z₀
   let Ssub:=S.restrict p PN SZ
   have Ke:Ft Ssub.Aq < N:=(D3 p JN).trans_le hN
   have XW:Ssub.reverse*Ssub.A3=(S.reverse*S.A3).subtypePerm (fun d=>by rw [Eu];exact (PN (S.A3 d)).trans (SZ d)):=CL S.reverse S.A3 p PN SZ
   apply ih (Ft Ssub.Aq) Ke Ssub lr ⟨z₀,(A1 _ _).refl z₀⟩ hz₀B
   ·exact (Bm S.reverse S.A3 p PN SZ S.Af ⟨z₀,(A1 _ _).refl z₀⟩).symm ▸ f9
   ·intro x UH HT
    have hns':¬ (S.reverse*S.A3).SameCycle x.val z₀:=fun h=>HT ((F8 S.reverse S.A3 p PN SZ x ⟨z₀,(A1 _ _).refl z₀⟩).mpr h)
    exact (Bm S.reverse S.A3 p PN SZ S.Af x).trans
     (YK x.val UH hns')
end ClosedSphereSection
section BipartiteFillingSection
variable {A V R Q:Type} [Gr A] [Gr Q]
 (tag:R→ Fi 32→ V) (A7:R→ Fi 32→ A) (e:V→ A →* Q)
structure Aj (W:Li (V × A)) where
 Aq:Type
 [finiteDart:Fn Aq]
 reverse:Ei Aq
 A3:Ei Aq
 Aa:Iv reverse
 Ay:∀ d,reverse d≠d
 Bj:An reverse A3
 A0:Aq→ Bo
 Av:∀ d,A0 (reverse d)=!A0 d
 AB:∀ d,A0 ((reverse*A3) d)=A0 d
 BM:Aq→ V
 AZ:∀ d,BM (reverse d)=BM d
 AU:∀ d,A0 d=true→ BM ((reverse*A3) d)=BM d
 Af:Aq→ A
 AV:∀ d,A0 d=true→ Ai (reverse*A3) Af d=1
 val:Aq→ Q
 Be:∀ d,A0 d=false→ val ((reverse*A3) d)=val d
 BI:∀ d,A0 d=true→ val (A3 d)=val (reverse d)*e (BM d) (Af d)
 A4:Li Aq
 Ac:AI A3 A4
 AE:A4.length=2*W.length
 AD:∀ (k:ℕ) (hk:k < A4.length),
  A0 A4[k]=(k % 2 == 0)
 Am:∀ (k:ℕ) (hk:k < W.length),
  BM (A4[2*k]'(by omega))=(W[k]).1 ∧
  Af (A4[2*k]'(by omega))=(W[k]).2
 AW:∀ d,d∉A4→ Du tag A7 A3 A0 BM Af d
instance {W:Li (V × A)} (F:Aj tag A7 e W):Fn F.Aq:=F.finiteDart
lemma KQ {D:Type*} (A0:D→ Bo) (bdry:Li D) (B:ℕ) (hlen:bdry.length=2*B) (halt:∀ (k:ℕ) (hk:k < bdry.length),A0 bdry[k]=(k % 2 == 0)):(bdry.filter (fun d=>!A0 d)).length=B:=by
 have YD:∀ (m:ℕ) (l:Li D),l.length=2*m→ (∀ (k:ℕ) (hk:k < l.length),A0 l[k]=(k % 2 == 0))→ (l.filter (fun d=>!A0 d)).length=m:=by
  intro m
  induction m with
  | zero =>
   intro l hl _
   cases l with
   | nil=>rfl
   | cons _ _=>simp at hl
  | succ m ih =>
   intro l hl halt'
   rcases l with _ | ⟨x,_ | ⟨y,t⟩⟩
   ·simp at hl
   ·simp at hl;omega
   ·have hx:A0 x=true:=by have h:=halt' 0 (by simp);simpa using h
    have hy:A0 y=false:=by have h:=halt' 1 (by simp);simpa using h
    have dc:t.length=2*m:=by simp at hl;omega
    have dd:∀ (k:ℕ) (hk:k < t.length),A0 t[k]=(k % 2 == 0):=by
     intro k hk
     have h:=halt' (k+2) (by simp;omega)
     simpa [a5] using h
    simp [List.filter_cons,hx,hy,ih t dc dd]
 exact YD B bdry hlen halt
def Aj.restrict {tag:R→ Fi 32→ V} {A7:R→ Fi 32→ A} {e:V→ A →* Q} {W:Li (V × A)} (F:Aj tag A7 e W) (p:F.Aq→ Prop) (hr:∀ d,p (F.reverse d)↔p d) (hn:∀ d,p (F.A3 d)↔p d) (Pb:∀ d∈F.A4,p d):Aj tag A7 e W where
 Aq:={d:F.Aq // p d}
 finiteDart:=ir
 reverse:=F.reverse.subtypePerm hr
 A3:=F.A3.subtypePerm hn
 Aa:=fun x=>Su (F.Aa x.val)
 Ay:=fun x h=>F.Ay x.val (cn Sb h)
 Bj:=F.Bj.restrict p hr hn
 A0:=fun x=>F.A0 x.val
 Av:=fun x=>F.Av x.val
 AB:=fun x=>F.AB x.val
 BM:=fun x=>F.BM x.val
 AZ:=fun x=>F.AZ x.val
 AU:=fun x hx=>F.AU x.val hx
 Af:=fun x=>F.Af x.val
 AV:=fun x hx=>by
  rw [CL,G4]
  exact F.AV x.val hx
 val:=fun x=>F.val x.val
 Be:=fun x hx=>F.Be x.val hx
 BI:=fun x hx=>F.BI x.val hx
 A4:=F.A4.pmap (fun d hd=>⟨d,Pb d hd⟩) (fun _ h=>h)
 Ac:=by
  have N9:(F.A4.pmap (fun d hd=>(⟨d,Pb d hd⟩:{d // p d})) (fun _ h=>h)).map Sb =
    F.A4:=by
   simp [Lb]
  let emb:{d // p d} ↪ F.Aq:=⟨Sb,Sy⟩
  have X5:(F.A4.pmap (fun d hd=>(⟨d,Pb d hd⟩:{d // p d})) (fun _ h=>h)).Nodup:=by
   have:=F.Ac.1
   rw [← N9] at this
   exact LN _ this
  refine ⟨X5,?_⟩
  intro x hx
  apply Su
  have Yr:x.val∈F.A4 :=by rw [← N9];exact lf hx
  have WH:=Dc emb
   (F.A4.pmap (fun d hd=>(⟨d,Pb d hd⟩:{d // p d})) (fun _ h=>h)) x
  simp only [emb,N9,FE] at WH
  exact (F.Ac.2 x.val Yr).trans WH
 AE:=by rw [lh];exact F.AE
 AD:=fun k hk=>by
  have hk':k < F.A4.length:=by simpa [lh] using hk
  simpa [ll] using F.AD k hk'
 Am:=fun k hk=>by
  simpa [ll] using F.Am k hk
 AW:=fun x hx=>by
  have Yr:x.val∉F.A4:=by
   intro Ek
   apply hx
   exact List.mem_pmap.mpr ⟨x.val,Ek,rf⟩
  exact (F.AW x.val Yr).subtype tag A7 hn
lemma Ig (DD:∀ s,Ij (tag s)) (Dl:∀ s₁ s₂ j k u v,j≠k→ tag s₁ j=tag s₂ u→ tag s₁ k=tag s₂ v→ s₁=s₂) (HV:∀ s j,A7 s j≠1) {W:Li (V × A)} (jy:W≠[]) (ex:∀ p∈W,p.2≠1):∀ (N:ℕ) (F:Aj tag A7 e W),Ft F.Aq ≤ N→ ∃ F':Aj tag A7 e W,Ae F'.reverse F'.A3=1∧26*(A8 F'.A3-1)+6≤3*W.length:=by
 intro N
 induction N using sg with
 | h N ih =>
  intro F hN
  have Wb:0 < W.length:=L9 jy
  have Yk:0 < F.A4.length:=by rw [F.AE];omega
  let b₀:F.Aq:=F.A4[0]
  have hb₀_mem:b₀∈F.A4:=lE Yk
  haveI:No F.Aq:=⟨b₀⟩
  have DB:∀ (r':Ei F.Aq),∀ d∈F.A4,A1 r' F.A3 d b₀:=by
   intro r' d hd
   have Q3:F.A4.formPerm.SameCycle d b₀:=CU F.Ac.1 hd hb₀_mem
   have TK:F.A3.SameCycle d b₀:=by
    obtain ⟨t,ht⟩:=(A2 F.A4.formPerm d b₀).mp Q3
    have hpow:∀ m,(F.A3 ^ m) d=(F.A4.formPerm ^ m) d:=by
     intro m;induction m with
     | zero=>rfl
     | succ m ihm =>
      rw [po,Eu,po,Eu,ihm]
      have Ek:(F.A4.formPerm ^ m) d∈F.A4:=by
       clear ihm;induction m with
       | zero=>exact hd
       | succ j ihj =>
        rw [po,Eu];exact Ly ihj
      exact F.Ac.2 _ Ek
    exact (A2 F.A3 d b₀).mpr ⟨t,by rw [hpow,ht]⟩
   exact (show EP F.A3 ≤ A1 r' F.A3 from lg) TK
  by_cases GA:∀ d:F.Aq,A1 F.reverse F.A3 d b₀
  ·have DL:Ae F.reverse F.A3=1:=by
    rw [C0];intro a b;exact (A1 F.reverse F.A3).trans (GA a)
     ((A1 F.reverse F.A3).symm (GA b))
   by_cases HY:∀ d:F.Aq,F.A0 d=false→ (∀ b∈F.A4,¬ (F.reverse*F.A3).SameCycle d b)→ 3 ≤ mi (F.reverse*F.A3) d
   ·refine ⟨F,DL,?_⟩
    apply S1 F.reverse F.A3 F.Aa F.Ay F.Bj DL
     F.A0 F.Av F.AB F.A4 F.Ac W.length Wb
     F.AE (KQ F.A0 F.A4 W.length F.AE F.AD)
    ·intro d Zk
     cases hb : F.A0 d with
     | true=>exact (F.AW d Zk hb).1
     | false =>
      have ZD:F.A3.symm d∉F.A4:=by
       intro Ek
       have:=(F.Ac.mem_iff (F.A3.symm d)).mpr Ek
       rw [F.A3.apply_symm_apply] at this;exact Zk this
      exact Du.EL tag A7 F.Av F.AB hb
       (F.AW (F.A3.symm d) ZD)
    ·intro d DJ
     have YG:=F.AV d DJ
     have cV:F.Af d≠1:=by
      by_cases Ek:d∈F.A4
      ·obtain ⟨idx,J9,rfl⟩:=Lj Ek
       have gc:idx % 2=0:=by
        have:=F.AD idx J9
        rw [DJ] at this;simp at this;exact this
       have Jb:idx / 2 < W.length:=by rw [F.AE] at J9;omega
       have XT:2*(idx / 2)=idx:=by omega
       have hw:=(F.Am (idx / 2) Jb).2
       have jv:F.Af F.A4[idx]=(W[idx / 2]).2 :=by simpa only [XT] using hw
       rw [jv];exact ex (W[idx / 2]) (lE Jb)
      ·exact Du.PV tag A7 HV DJ (F.AW d Ek)
     have Ou:=Az (F.reverse*F.A3) d
     by_contra LE
     have h1:mi (F.reverse*F.A3) d=1:=by omega
     have Vd:(F.reverse*F.A3) d=d:=by
      have:=Ag (F.reverse*F.A3) d
      rw [h1,pn] at this;exact this
     rw [NU (F.reverse*F.A3) F.Af Vd] at YG;exact cV YG
    ·exact HY
   ·push Nt at HY
    obtain ⟨d₁,hd₁W,hd₁_int,ba⟩:=HY
    have hd₁_not_bdry:d₁∉F.A4:=fun h =>
     hd₁_int d₁ h (Ee _ d₁)
    have hd₂_not_bdry:(F.reverse*F.A3) d₁∉F.A4:=fun h =>
     hd₁_int _ h (Perm.sameCycle_apply_right.mpr (Ee _ d₁))
    have TN:∀ d,d∉F.A4→ F.A3.symm d∉F.A4:=fun d hd hm =>
     hd (by have:=(F.Ac.mem_iff (F.A3.symm d)).mpr hm;rwa [F.A3.apply_symm_apply] at this)
    have bb:2 ≤ mi (F.reverse*F.A3) d₁:=MN tag A7 DD F.Av F.AB F.AZ
      hd₁W (F.AW (F.A3.symm d₁) (TN d₁ hd₁_not_bdry))
    have XC:mi (F.reverse*F.A3) d₁=2:=by omega
    obtain ⟨dip,dM,dL,YX⟩:=HM tag A7 DD Dl
     F.Aa F.Av F.AB F.AZ
     hd₁W XC (F.AW (F.A3.symm d₁) (TN d₁ hd₁_not_bdry))
     (F.AW (F.A3.symm ((F.reverse*F.A3) d₁)) (TN _ hd₂_not_bdry))
    have PS:∀ j:Fi 64,dip.x j∉F.A4∧dip.y j∉F.A4:=by
     have d6:∀ (t:ℕ) (ht:t<64),dip.x ⟨t,ht⟩∉F.A4:=by
      intro t;induction t with
      | zero=>intro _;simpa [dM] using hd₁_not_bdry
      | succ t iht =>
       intro ht hm
       apply iht (by omega)
       have h1:F.A3 (dip.x ⟨t,by omega⟩)=dip.x ⟨t+1,ht⟩ :=by rw [dip.hx_next];congr 1;apply Fe;change (t+1) % 64=t+1;omega
       rw [← h1] at hm;exact (F.Ac.mem_iff _).mp hm
     have aH:dip.y 0∉F.A4:=by
      intro hm
      have X9:F.A3 ((F.reverse*F.A3) d₁)=dip.y 0:=by
       have bV:F.reverse (F.A3 ((F.reverse*F.A3) d₁))=d₁:=by
        have:=Ag (F.reverse*F.A3) d₁
        rw [XC,pw,Eu] at this;exact this
       calc F.A3 ((F.reverse*F.A3) d₁)= F.reverse (F.reverse (F.A3 ((F.reverse*F.A3) d₁))):=(F.Aa _).symm
        _=F.reverse d₁:=cn F.reverse bV
        _=dip.y 0:=dL.symm
      rw [← X9] at hm;exact hd₂_not_bdry ((F.Ac.mem_iff _).mp hm)
     have d5:∀ (t:ℕ) (ht:t<64),dip.y ⟨t,ht⟩∉F.A4:=by
      intro t;induction t with
      | zero=>intro _;exact aH
      | succ t iht =>
       intro ht hm
       apply iht (by omega)
       have h1:F.A3 (dip.y ⟨t+1,ht⟩)=dip.y ⟨t,by omega⟩:=by
        have h:=dip.hy_next ⟨t,by omega⟩
        have heq:(⟨t,by omega⟩:Fi 64)+1=⟨t+1,ht⟩ :=by apply Fe;change (t+1) % 64=t+1;omega
        rwa [heq] at h
       rw [← h1];exact (F.Ac.mem_iff _).mpr hm
     intro j;exact ⟨d6 j.val j.isLt,d5 j.val j.isLt⟩
    have apply_ih_fill:∀ (r':Ei F.Aq)
      (hi':Iv r') (hn':∀ d,r' d≠d) (hp':An r' F.A3)
      (hrB':∀ d,F.A0 (r' d)=!F.A0 d)
      (hvB':∀ d,F.A0 ((r'*F.A3) d)=F.A0 d)
      (hfacR':∀ d,F.BM (r' d)=F.BM d)
      (hfacB':∀ d,F.A0 d=true→ F.BM ((r'*F.A3) d)=F.BM d)
      (hvalW':∀ d,F.A0 d=false→ F.val ((r'*F.A3) d)=F.val d)
      (hvalC':∀ d,F.A0 d=true→ F.val (F.A3 d)=F.val (r' d)*e (F.BM d) (F.Af d))
      (p:F.Aq→ Prop) (PN:∀ d,p (r' d)↔p d) (SZ:∀ d,p (F.A3 d)↔p d)
      (SK:∀ d,p d→ F.A0 d=true→ Ai (r'*F.A3) F.Af d=1)
      (Yu:∀ d∈F.A4,p d)
      (d_out:F.Aq) (JN:¬ p d_out),
      ∃ F':Aj tag A7 e W,Ae F'.reverse F'.A3=1∧26*(A8 F'.A3-1)+6≤3*W.length:=by
     intro r' hi' hn' hp' hrB' hvB' hfacR' hfacB' hvalW' hvalC' p PN SZ SK Yu d_out JN
     let Fsub:Aj tag A7 e W :=
      {Aq:={d:F.Aq // p d}
       finiteDart:=ir
       reverse:=r'.subtypePerm PN
       A3:=F.A3.subtypePerm SZ
       Aa:=fun x=>Su (hi' x.val)
       Ay:=fun x h=>hn' x.val (cn Sb h)
       Bj:=hp'.restrict p PN SZ
       A0:=fun x=>F.A0 x.val
       Av:=fun x=>hrB' x.val
       AB:=fun x=>hvB' x.val
       BM:=fun x=>F.BM x.val
       AZ:=fun x=>hfacR' x.val
       AU:=fun x hx=>hfacB' x.val hx
       Af:=fun x=>F.Af x.val
       AV:=fun x hx=>by
        rw [CL,G4];exact SK x.val x.property hx
       val:=fun x=>F.val x.val
       Be:=fun x hx=>hvalW' x.val hx
       BI:=fun x hx=>hvalC' x.val hx
       A4:=F.A4.pmap (fun d hd=>⟨d,Yu d hd⟩) (fun _ h=>h)
       Ac:=by
        have N9:(F.A4.pmap (fun d hd=>(⟨d,Yu d hd⟩:{d // p d}))
           (fun _ h=>h)).map Sb=F.A4:=by simp [Lb]
        let emb:{d // p d} ↪ F.Aq:=⟨Sb,Sy⟩
        have X5:(F.A4.pmap (fun d hd=>(⟨d,Yu d hd⟩:{d // p d}))
           (fun _ h=>h)).Nodup:=by
         have:=F.Ac.1;rw [← N9] at this;exact LN _ this
        refine ⟨X5,?_⟩
        intro x hx;apply Su
        have Yr:x.val∈F.A4:=by rw [← N9];exact lf hx
        have WH:=Dc emb
         (F.A4.pmap (fun d hd=>(⟨d,Yu d hd⟩:{d // p d})) (fun _ h=>h)) x
        simp only [emb,N9,FE] at WH;exact (F.Ac.2 x.val Yr).trans WH
       AE:=by rw [lh];exact F.AE
       AD:=fun k hk=>by
        have hk':k < F.A4.length:=by simpa [lh] using hk
        simpa [ll] using F.AD k hk'
       Am:=fun k hk=>by
        simpa [ll] using F.Am k hk
       AW:=fun x hx=>by
        have Yr:x.val∉F.A4:=fun hm=>hx (List.mem_pmap.mpr ⟨x.val,hm,rf⟩)
        exact (F.AW x.val Yr).subtype tag A7 SZ }
     have Ke:Ft Fsub.Aq < N:=(D3 p JN).trans_le hN
     exact ih (Ft Fsub.Aq) Ke Fsub lr
    suffices KS:∀ (rem:ℕ) (k:ℕ),1 ≤ k→ k≤64→ rem=64-k→ ∀ (r:Ei F.Aq),Iv r→ (∀ d,r d≠d)→ An r F.A3→ Ae r F.A3=1→ (∀ d,F.A0 (r d)=!F.A0 d)→ (∀ d,F.A0 ((r*F.A3) d)=F.A0 d)→ (∀ d,F.BM (r d)=F.BM d)→ (∀ d,F.A0 d=true→ F.BM ((r*F.A3) d)=F.BM d)→ (∀ d,F.A0 d=true→ Ai (r*F.A3) F.Af d=1)→ (∀ d,F.A0 d=false→ F.val ((r*F.A3) d)=F.val d)→ (∀ d,F.A0 d=true→ F.val (F.A3 d)=F.val (r d)*e (F.BM d) (F.Af d))→ (∀ j:Fi 64,j.val < k→ r (dip.x j)=dip.y j)→ ∃ F':Aj tag A7 e W,Ae F'.reverse F'.A3=1∧26*(A8 F'.A3-1)+6≤3*W.length by
     exact KS 63 1 (by omega) (by omega) rf F.reverse F.Aa F.Ay
      F.Bj DL F.Av F.AB F.AZ F.AU
      F.AV F.Be F.BI
      (fun j hj=>by have iG:j=0:=Fe (by omega);rw [iG];exact YX)
    intro rem
    induction rem with
    | zero =>
     intro k WG JO cJ r hi hn hp hc EH E4 BV Cf SK GO GP K8
     have K9:∀ j:Fi 64,r (dip.x j)=dip.y j:=fun j=>K8 j (by omega)
     let p:F.Aq→ Prop:=fun d=>d∉ra dip.x∧d∉ra dip.y
     have PN:∀ d,p (r d)↔p d:=by
      have h1:∀ d,(r d∈ra dip.x∨r d∈ra dip.y)↔(d∈ra dip.x∨d∈ra dip.y):=by
       intro d;constructor
       ·rintro (⟨j,hj⟩ | ⟨j,hj⟩)
        ·exact Oi ⟨j,by rw [← K9 j,hj,hi]⟩
        ·exact On ⟨j,by rw [← hi (dip.x j),K9 j,hj,hi]⟩
       ·rintro (⟨j,rfl⟩ | ⟨j,rfl⟩)
        ·exact Oi ⟨j,(K9 j).symm⟩
        ·exact On ⟨j,by rw [← K9 j,hi]⟩
      intro d;have mY:=h1 d;dsimp only [p];tauto
     have SZ:∀ d,p (F.A3 d)↔p d:=by
      have h1:∀ d,F.A3 d∈ra dip.x↔d∈ra dip.x:=by
       intro d;constructor
       ·rintro ⟨j,hj⟩;exact ⟨j-1,F.A3.injective (by rw [dip.hx_next,sx];exact hj)⟩
       ·rintro ⟨j,rfl⟩;exact ⟨j+1,(dip.hx_next j).symm⟩
      have h2:∀ d,F.A3 d∈ra dip.y↔d∈ra dip.y:=by
       intro d;constructor
       ·rintro ⟨j,hj⟩;exact ⟨j+1,F.A3.injective (by rw [dip.hy_next];exact hj)⟩
       ·rintro ⟨j,rfl⟩
        exact ⟨j-1,by symm;have:=dip.hy_next (j-1);rwa [sx] at this⟩
      intro d;dsimp only [p];rw [h1,h2]
     have Yu:∀ d∈F.A4,p d:=by
      intro d hd
      exact ⟨fun ⟨j,hj⟩=>(PS j).1 (hj ▸ hd),fun ⟨j,hj⟩=>(PS j).2 (hj ▸ hd)⟩
     exact apply_ih_fill r hi hn hp EH E4 BV Cf GO GP p PN SZ
      (fun d _ DJ=>SK d DJ) Yu (dip.x 0) (fun h=>h.1 ⟨0,rf⟩)
    | succ rem ih_rem =>
     intro k WG JO cJ r hi hn hp hc EH E4 BV Cf SK GO GP K8
     have Jb:k<64:=by omega
     have BU:=Kw hi hn hp hc EH E4 BV Cf dip WG Jb K8
     have hval':=Rr hi hn EH E4 Cf GO GP dip WG Jb K8
     let a:=dip.x ⟨k,Jb⟩
     let b:=dip.y ⟨k,Jb⟩
     let r':=BX r a b
     let vt:=r*F.A3
     let vt':=r'*F.A3
     obtain ⟨hi',hn',hp',hrB',hvB',hfacR',hfacB',Ov,H8,JE⟩:=BU;obtain ⟨hvalW',hvalC'⟩:=hval'
     by_cases Wa:r a=b
     ·have PP:r'=r:=H8 Wa
      exact ih_rem (k+1) (by omega) (by omega) (by omega) r' hi' hn' hp'
       (by rwa [PP]) hrB' hvB' hfacR' hfacB'
       (fun d DJ=>by rw [PP];exact SK d DJ) hvalW' hvalC'
       (fun j hj=>Ov j (by omega))
     ·obtain ⟨HW,WR,RB,K5,IQ,M2,BO,Jv⟩:=JE Wa
      let u:=r a
      let v:=r b
      let Bk:Fi 64:=⟨k-1,by omega⟩
      by_cases Hr:k % 2=0
      ·have Rw:F.A0 b=true:=by dsimp [b];rw [dip.hy_black];simp [Hr]
       have eK:F.A0 u=true:=by
        have SL:F.A0 a=false :=by dsimp [a];rw [dip.hx_black];simp [show k % 2≠1 by omega]
        dsimp [u];rw [EH,SL];rfl
       have TE:Ai vt' F.Af b=1:=by
        rw [DN vt' F.Af IQ RB K5]
        have h:=dip.hxy_corner ⟨k,Jb⟩ Hr
        have Ip:(⟨k,Jb⟩:Fi 64)-1=Bk :=by apply Fe;rw [Fv];dsimp [Bk];omega
        rwa [Ip] at h
       have aE:Ai vt' F.Af u=1:=by
        have h:=(M2 u (eK.trans Rw.symm)).2.2.2
        rw [SK u eK,TE,mo] at h;exact h.symm
       have hbm':∀ d,F.A0 d=true→ Ai vt' F.Af d=1:=by
        intro d DJ
        by_cases WI:vt.SameCycle d u
        ·rcases (M2 d (DJ.trans Rw.symm)).2.1 WI with ZZ | hdu'
         ·exact (Aw vt' F.Af ZZ).mp TE
         ·exact (Aw vt' F.Af hdu').mp aE
        ·rw [(M2 d (DJ.trans Rw.symm)).1 WI];exact SK d DJ
       rcases Jv with ⟨IK,_,_,_⟩ | ⟨_,_,_,C3,Ve,_,_,_,_⟩
       ·exact ih_rem (k+1) (by omega) (by omega) (by omega) r' hi' hn' hp' IK
         hrB' hvB' hfacR' hfacB' hbm' hvalW' hvalC' (fun j hj=>Ov j (by omega))
       ·rcases Ve b₀ with hb₀A | hb₀B
        ·exact apply_ih_fill r' hi' hn' hp' hrB' hvB' hfacR' hfacB' hvalW' hvalC'
           (fun d=>A1 r' F.A3 d (dip.x 0))
           (fun d=>Ba r' F.A3 d (dip.x 0))
           (fun d=>Bb r' F.A3 d (dip.x 0))
           (fun d _ DJ=>hbm' d DJ)
           (fun d hd=>(A1 r' F.A3).trans (DB r' d hd) hb₀A)
           u (fun h=>C3 ((A1 r' F.A3).symm h))
        ·exact apply_ih_fill r' hi' hn' hp' hrB' hvB' hfacR' hfacB' hvalW' hvalC'
           (fun d=>A1 r' F.A3 d u)
           (fun d=>Ba r' F.A3 d u)
           (fun d=>Bb r' F.A3 d u)
           (fun d _ DJ=>hbm' d DJ)
           (fun d hd=>(A1 r' F.A3).trans (DB r' d hd) hb₀B)
           (dip.x 0) C3
      ·have X7:k % 2=1:=by omega
       have Ga:F.A0 a=true:=by dsimp [a];rw [dip.hx_black];simp [X7]
       have PO:F.A0 b=false:=by dsimp [b];rw [dip.hy_black];simp [Hr]
       have TA:F.A0 v=true:=by dsimp [v];rw [EH,PO];rfl
       rcases Jv with
        ⟨IK,_,MJ,IL⟩ |
        ⟨_,Dk,_,C3,Ve,J5,J3,Pg,Dx⟩
       ·have hcpa':Ai vt' F.Af a=1:=by
         rw [MJ,SK a Ga,SK v TA,mo]
        have hbm':∀ d,F.A0 d=true→ Ai vt' F.Af d=1:=by
         intro d DJ
         by_cases Ys:vt.SameCycle d a∨vt.SameCycle d v
         ·exact (Aw vt' F.Af (IL d (DJ.trans Ga.symm) Ys)).mp hcpa'
         ·push Nt at Ys
          rw [BO d (DJ.trans Ga.symm) Ys.1 Ys.2];exact SK d DJ
        exact ih_rem (k+1) (by omega) (by omega) (by omega) r' hi' hn' hp' IK
         hrB' hvB' hfacR' hfacB' hbm' hvalW' hvalC' (fun j hj=>Ov j (by omega))
       ·have Kd:Ai vt' F.Af a*Ai vt' F.Af v=1:=by
         rw [← Pg];exact SK a Ga
        have BJ:∀ d₁ d₂,A1 r' F.A3 d₁ (dip.x 0)→ A1 r' F.A3 d₂ u→ ¬ vt'.SameCycle d₁ d₂:=by
         intro d₁ d₂ h1 h2 My
         have hc:=Cd r' F.A3 My
         exact C3 ((A1 r' F.A3).trans ((A1 r' F.A3).symm h1) ((A1 r' F.A3).trans hc h2))
        rcases Ve b₀ with hb₀A | hb₀B
        ·
         have hcpv':Ai vt' F.Af v=1:=by
           by_contra Ry
           let pB:F.Aq→ Prop:=fun d=>A1 r' F.A3 d u
           have QK:∀ d,pB (r' d)↔pB d:=fun d=>Ba r' F.A3 d u
           have Pm:∀ d,pB (F.A3 d)↔pB d:=fun d=>Bb r' F.A3 d u
           let SB:DF tag A7 :=
            {Aq:={d:F.Aq // pB d}
             finiteDart:=ir
             reverse:=r'.subtypePerm QK
             A3:=F.A3.subtypePerm Pm
             Aa:=fun x=>Su (hi' x.val)
             Ay:=fun x h=>hn' x.val (cn Sb h)
             Bj:=hp'.restrict pB QK Pm
             A0:=fun x=>F.A0 x.val
             Av:=fun x=>hrB' x.val
             AB:=fun x=>hvB' x.val
             BM:=fun x=>F.BM x.val
             AZ:=fun x=>hfacR' x.val
             AU:=fun x hx=>hfacB' x.val hx
             Af:=fun x=>F.Af x.val
             EM:=fun x=>by
              have UI:x.val∉F.A4:=fun hm =>
               C3 ((A1 r' F.A3).trans ((A1 r' F.A3).symm hb₀A) ((A1 r' F.A3).trans ((A1 r' F.A3).symm (DB r' x.val hm)) x.property))
              exact (F.AW x.val UI).subtype tag A7 Pm }
           have XW:SB.reverse*SB.A3=(r'*F.A3).subtypePerm (fun d=>by rw [Eu];exact (QK (F.A3 d)).trans (Pm d)):=CL r' F.A3 pB QK Pm
           apply Gm tag A7 DD Dl HV (Ft SB.Aq)
            SB lr ⟨v,J3⟩ TA
           ·rw [Bm r' F.A3 pB QK Pm F.Af ⟨v,J3⟩];exact Ry
           ·intro x UH HT
            rw [Bm r' F.A3 pB QK Pm F.Af x];rw [XW,G0] at HT
            by_cases GZ:vt.SameCycle x.val a
            ·rcases Dx x.val (UH.trans Ga.symm) GZ with h1 | h2
             ·exact ab h1.symm (BJ a x.val J5 x.property)
             ·exact ab h2 HT
            ·have T0:¬ vt.SameCycle x.val v:=fun h=>GZ (h.trans Dk.symm)
             rw [BO x.val (UH.trans Ga.symm) GZ T0];exact SK x.val UH
         have hcpa':Ai vt' F.Af a=1:=by simpa [hcpv'] using Kd
         have gl:∀ d,A1 r' F.A3 d (dip.x 0)→ F.A0 d=true→ Ai vt' F.Af d=1:=by
           intro d bv DJ
           by_cases GZ:vt.SameCycle d a
           ·rcases Dx d (DJ.trans Ga.symm) GZ with h1 | h2
            ·exact (Aw vt' F.Af h1).mp hcpa'
            ·exact ab h2 (BJ d v bv J3)
           ·have T0:¬ vt.SameCycle d v:=fun h=>GZ (h.trans Dk.symm)
            rw [BO d (DJ.trans Ga.symm) GZ T0];exact SK d DJ
         exact apply_ih_fill r' hi' hn' hp' hrB' hvB' hfacR' hfacB' hvalW' hvalC'
           (fun d=>A1 r' F.A3 d (dip.x 0))
           (fun d=>Ba r' F.A3 d (dip.x 0))
           (fun d=>Bb r' F.A3 d (dip.x 0))
           gl (fun d hd=>(A1 r' F.A3).trans (DB r' d hd) hb₀A)
           u (fun h=>C3 ((A1 r' F.A3).symm h))
        ·
         have hcpa':Ai vt' F.Af a=1:=by
           by_contra Ry
           let pA:F.Aq→ Prop:=fun d=>A1 r' F.A3 d (dip.x 0)
           have XY:∀ d,pA (r' d)↔pA d:=fun d=>Ba r' F.A3 d (dip.x 0)
           have WS:∀ d,pA (F.A3 d)↔pA d:=fun d=>Bb r' F.A3 d (dip.x 0)
           let SA:DF tag A7 :=
            {Aq:={d:F.Aq // pA d}
             finiteDart:=ir
             reverse:=r'.subtypePerm XY
             A3:=F.A3.subtypePerm WS
             Aa:=fun x=>Su (hi' x.val)
             Ay:=fun x h=>hn' x.val (cn Sb h)
             Bj:=hp'.restrict pA XY WS
             A0:=fun x=>F.A0 x.val
             Av:=fun x=>hrB' x.val
             AB:=fun x=>hvB' x.val
             BM:=fun x=>F.BM x.val
             AZ:=fun x=>hfacR' x.val
             AU:=fun x hx=>hfacB' x.val hx
             Af:=fun x=>F.Af x.val
             EM:=fun x=>by
              have UI:x.val∉F.A4:=fun hm =>
               C3 ((A1 r' F.A3).trans ((A1 r' F.A3).symm x.property) ((A1 r' F.A3).trans (DB r' x.val hm) hb₀B))
              exact (F.AW x.val UI).subtype tag A7 WS }
           have XW:SA.reverse*SA.A3=(r'*F.A3).subtypePerm (fun d=>by rw [Eu];exact (XY (F.A3 d)).trans (WS d)):=CL r' F.A3 pA XY WS
           apply Gm tag A7 DD Dl HV (Ft SA.Aq)
            SA lr ⟨a,J5⟩ Ga
           ·rw [Bm r' F.A3 pA XY WS F.Af ⟨a,J5⟩];exact Ry
           ·intro x UH HT
            rw [Bm r' F.A3 pA XY WS F.Af x];rw [XW,G0] at HT
            by_cases GZ:vt.SameCycle x.val a
            ·rcases Dx x.val (UH.trans Ga.symm) GZ with h1 | h2
             ·exact ab h1 HT
             ·exact ab h2 (BJ x.val v x.property J3)
            ·have T0:¬ vt.SameCycle x.val v:=fun h=>GZ (h.trans Dk.symm)
             rw [BO x.val (UH.trans Ga.symm) GZ T0];exact SK x.val UH
         have hcpv':Ai vt' F.Af v=1:=by simpa [hcpa'] using Kd
         have gk:∀ d,A1 r' F.A3 d u→ F.A0 d=true→ Ai vt' F.Af d=1:=by
           intro d Jd DJ
           by_cases GZ:vt.SameCycle d a
           ·rcases Dx d (DJ.trans Ga.symm) GZ with h1 | h2
            ·exact ab h1.symm (BJ a d J5 Jd)
            ·exact (Aw vt' F.Af h2).mp hcpv'
           ·have T0:¬ vt.SameCycle d v:=fun h=>GZ (h.trans Dk.symm)
            rw [BO d (DJ.trans Ga.symm) GZ T0];exact SK d DJ
         exact apply_ih_fill r' hi' hn' hp' hrB' hvB' hfacR' hfacB' hvalW' hvalC'
           (fun d=>A1 r' F.A3 d u)
           (fun d=>Ba r' F.A3 d u)
           (fun d=>Bb r' F.A3 d u)
           gk (fun d hd=>(A1 r' F.A3).trans (DB r' d hd) hb₀B)
           (dip.x 0) C3
  ·push Nt at GA
   obtain ⟨d_out,JN⟩:=GA
   let p:F.Aq→ Prop:=fun d=>A1 F.reverse F.A3 d b₀
   have PN:∀ d,p (F.reverse d)↔p d:=fun d=>Ba F.reverse F.A3 d b₀
   have SZ:∀ d,p (F.A3 d)↔p d:=fun d=>Bb F.reverse F.A3 d b₀
   let Fsub:=F.restrict p PN SZ (DB F.reverse)
   have Ke:Ft Fsub.Aq < N:=(D3 p JN).trans_le hN
   exact ih (Ft Fsub.Aq) Ke Fsub lr
end BipartiteFillingSection
end Cz
namespace Cz
open Equiv Monoid OAI.A5 OAI.A5.AA
open scoped BigOperators Classical
section QuotientDef
variable {A V R:Type} [Gr A]
 (tag:R→ Fi 32→ V) (A7:R→ Fi 32→ A)
abbrev Kf (V A:Type) [Gr A]:=Monoid.CoprodI (fun _:V=>A)
def Hp (r:R):Li (V × A):=Lt fun j:Fi 32=>(tag r j,A7 r j)
def Cp (r:R) (ε:Bo):Li (V × A):=Lt fun j:Fi 32 =>
  (tag r (B6 ε 0 j),BT A7 r ε (B6 ε 0 j))
def Bl (W:Li (V × A)):Kf V A:=(W.map fun p=>Mo (M:=fun _:V=>A) (i:=p.1) p.2).prod
lemma bm:Bl ([]:Li (V × A))=1:=rf
lemma Ez (p:V × A) (W:Li (V × A)):Bl (p :: W)=Mo (M:=fun _:V=>A) (i:=p.1) p.2*Bl W:=rf
lemma CK (W₁ W₂:Li (V × A)):Bl (W₁ ++ W₂)=Bl W₁*Bl W₂ :=by simp only [Bl,La,ld]
def BQ:Sg (Kf V A):=Subgroup.normalClosure (ra fun r:R=>Bl (Hp tag A7 r))
instance:(BQ tag A7).Normal :=by unfold BQ;infer_instance
abbrev Cv:=Kf V A ⧸ BQ tag A7
def BE (v:V):A →* Cv tag A7:=(Qn (BQ tag A7)).comp
  (Mo (M:=fun _:V=>A) (i:=v))
lemma M5 (r:R):(Lt fun j:Fi 32=>BE tag A7 (tag r j) (A7 r j)).prod=1:=by
 have N9:(Lt fun j:Fi 32=>BE tag A7 (tag r j) (A7 r j))=((Hp tag A7 r).map fun p =>
    Mo (M:=fun _:V=>A) (i:=p.1) p.2).map
    (Qn (BQ tag A7)):=by
  simp [Hp,BE,lF,cf]
 rw [N9,← m9];exact (QG _).mpr (S2 ⟨r,rf⟩)
lemma II:(⨆ v:V,(BE tag A7 v).range)=(⊤:Sg (Cv tag A7)):=by
 apply tp;intro q _;obtain ⟨x,rfl⟩:=QuotientGroup.mk'_surjective (BQ tag A7) q
 induction x using Mp with
 | one=>exact S4 _
 | of v a =>
  exact Subgroup.mem_iSup_of_mem v ⟨a,rf⟩
 | mul x y ihx ihy =>
  rw [ma];exact S3 _ (ihx trivial) (ihy trivial)
lemma Kt (r:R):Cp tag A7 r true=Hp tag A7 r :=by unfold Cp Hp;congr 1;ext j <;> simp [B6,BT]
lemma FM (r:R):Bl (Cp tag A7 r false)=(Mo (M:=fun _:V=>A) (i:=tag r 0) (A7 r 0))⁻¹*(Bl (Hp tag A7 r))⁻¹*Mo (M:=fun _:V=>A) (i:=tag r 0) (A7 r 0):=by
 let L:Li (Kf V A):=Lt fun j:Fi 32 =>
  Mo (M:=fun _:V=>A) (i:=tag r j) (A7 r j)
 have hL:Bl (Hp tag A7 r)=L.prod :=by unfold Bl Hp;rw [lF];rfl
 have Q0:(Bl (Hp tag A7 r))⁻¹=(L.reverse.map Inv.inv).prod :=by rw [hL,ak,lv]
 have h1:Bl (Cp tag A7 r false)=(Lt fun j:Fi 32 =>
    (Mo (M:=fun _:V=>A) (i:=tag r (-j)) (A7 r (-j)))⁻¹).prod:=by
  unfold Bl Cp;rw [lF];simp only [cf,B6,BT,Bool.false_eq_true,↓rd,zero_sub,mv]
 have h2:(Lt fun j:Fi 32 =>
    (Mo (M:=fun _:V=>A) (i:=tag r (-j)) (A7 r (-j)))⁻¹) =
   (Mo (M:=fun _:V=>A) (i:=tag r 0) (A7 r 0))⁻¹ ::
   (Lt fun j:Fi 31 =>
    (Mo (M:=fun _:V=>A) (i:=tag r ⟨31-j.val,by omega⟩) (A7 r ⟨31-j.val,by omega⟩))⁻¹):=by
  rw [LF];simp only [ng,List.cons.injEq,tu];congr 1;ext j
  have cM:-(j.succ:Fi 32)=⟨31-j.val,by omega⟩ :=by apply Fe;rw [Fin.val_neg'];simp only [fu];omega
  rw [cM]
 have h3:(L.reverse.map Inv.inv)=(Lt fun j:Fi 31 =>
    (Mo (M:=fun _:V=>A) (i:=tag r ⟨31-j.val,by omega⟩) (A7 r ⟨31-j.val,by omega⟩))⁻¹) ++
   [(Mo (M:=fun _:V=>A) (i:=tag r 0) (A7 r 0))⁻¹]:=by
  apply Lx (by simp [L])
  intro i UJ XS;simp only [L,Lh,LH,Ll] at UJ;simp only [L,L4,LX,Ll,Lg]
  by_cases LE:i<31
  ·rw [L6 (by simp;omega)]
   simp only [Lg]
  ·have cP:i=31:=by omega
   subst cP
   rw [L7 (by simp)]
   simp
 rw [h1,h2,Q0,h3,Lr,ld,Lw]
 group
lemma Uh (r:R) (ε:Bo):Bl (Cp tag A7 r ε)∈BQ tag A7:=by
 cases ε with
 | true =>
  rw [Kt];exact S2 ⟨r,rf⟩
 | false =>
  rw [FM]
  have Ek:(Bl (Hp tag A7 r))⁻¹∈BQ tag A7:=(BQ tag A7).inv_mem (S2 ⟨r,rf⟩)
  have fV:(BQ tag A7).Normal:=ir
  have:=fV.conj_mem _ Ek
   (Mo (M:=fun _:V=>A) (i:=tag r 0) (A7 r 0))⁻¹
  simpa [inv_inv] using this
end QuotientDef
section FillingConstructors
variable {A V R Q:Type} [Gr A] [Gr Q]
 (tag:R→ Fi 32→ V) (A7:R→ Fi 32→ A) (e:V→ A →* Q)
def Aj.empty:Aj tag A7 e [] where
 Aq:=Fi 0
 finiteDart:=ir
 reverse:=1
 A3:=1
 Aa:=fun d=>Fm d
 Ay:=fun d=>Fm d
 Bj:=by simp [An,I7,HE]
 A0:=fun d=>Fm d
 Av:=fun d=>Fm d
 AB:=fun d=>Fm d
 BM:=fun d=>Fm d
 AZ:=fun d=>Fm d
 AU:=fun d=>Fm d
 Af:=fun d=>Fm d
 AV:=fun d=>Fm d
 val:=fun d=>Fm d
 Be:=fun d=>Fm d
 BI:=fun d=>Fm d
 A4:=[]
 Ac:=⟨by simp,by simp⟩
 AE:=rf
 AD:=fun k hk=>by simp at hk
 Am:=fun k hk=>by simp at hk
 AW:=fun d=>Fm d
def Aj.Zq {W:Li (V × A)} (F:Aj tag A7 e W) (g:Q):Aj tag A7 e W where
 Aq:=F.Aq
 finiteDart:=F.finiteDart
 reverse:=F.reverse
 A3:=F.A3
 Aa:=F.Aa
 Ay:=F.Ay
 Bj:=F.Bj
 A0:=F.A0
 Av:=F.Av
 AB:=F.AB
 BM:=F.BM
 AZ:=F.AZ
 AU:=F.AU
 Af:=F.Af
 AV:=F.AV
 val:=fun d=>g*F.val d
 Be:=fun d hd=>by rw [F.Be d hd]
 BI:=fun d hd=>by rw [F.BI d hd,ml]
 A4:=F.A4
 Ac:=F.Ac
 AE:=F.AE
 AD:=F.AD
 Am:=F.Am
 AW:=F.AW
def Aj.rotate {W:Li (V × A)} (F:Aj tag A7 e W) (m:ℕ):Aj tag A7 e (W.rotate m) where
 Aq:=F.Aq
 finiteDart:=F.finiteDart
 reverse:=F.reverse
 A3:=F.A3
 Aa:=F.Aa
 Ay:=F.Ay
 Bj:=F.Bj
 A0:=F.A0
 Av:=F.Av
 AB:=F.AB
 BM:=F.BM
 AZ:=F.AZ
 AU:=F.AU
 Af:=F.Af
 AV:=F.AV
 val:=F.val
 Be:=F.Be
 BI:=F.BI
 A4:=F.A4.rotate (2*m)
 Ac:=F.Ac.rotate (2*m)
 AE:=by rw [LB,LB,F.AE]
 AD:=fun k hk=>by
  rw [LB] at hk
  have DU:0 < F.A4.length:=by omega
  rw [LA]
  have J9:(k+2*m) % F.A4.length < F.A4.length:=m0 _ DU
  rw [F.AD _ J9]
  have O1:((k+2*m) % F.A4.length) % 2=k % 2:=by
   rw [F.AE,Nat.mod_mod_of_dvd _ (dvd_mul_right 2 W.length)]
   omega
  rw [O1]
 Am:=fun k hk=>by
  rw [LB] at hk
  have Wb:0 < W.length:=by omega
  have gw:0 < F.A4.length:=by rw [F.AE];omega
  have XT:2*k < F.A4.length:=by rw [F.AE];omega
  rw [LA,LA]
  have aB:(2*k+2*m) % F.A4.length=2*((k+m) % W.length) :=by rw [F.AE,← mul_add,Nat.mul_mod_mul_left]
  have Ul:(k+m) % W.length < W.length:=m0 _ Wb
  have h1:=F.Am ((k+m) % W.length) Ul
  simpa only [aB] using h1
 AW:=fun d hd=>F.AW d (by simpa [L0] using hd)
lemma Px {α:Type*} {n:ℕ} (hn:0 < n) (f:Ei α) (g:Fi n→ α) (hg:Ij g) (BU:∀ k:Fi n,f (g k)=g ⟨(k.val+1) % n,m0 _ hn⟩):AI f (Lt g):=by
 have SJ:(Lt g).Nodup:=List.nodup_ofFn.mpr hg
 refine ⟨SJ,?_⟩
 intro p hp;obtain ⟨k,rfl⟩:=List.mem_ofFn.mp hp;rw [BU k]
 by_cases hk:k.val+1 < n
 ·have h1:=LP (Lt g) SJ k.val (by rw [Ll];exact hk)
  have aB:(⟨(k.val+1) % n,m0 _ hn⟩:Fi n)=⟨k.val+1,hk⟩ :=by apply Fe;exact md hk
  rw [aB];simpa only [Lg] using h1.symm
 ·have dI:k.val+1=n:=by have:=k.isLt;omega
  obtain ⟨m,rfl⟩:=ei (by omega:n≠0)
  have Z1:Lt g=g 0 :: Lt (fun i:Fi m=>g i.succ):=LF
  have h1:=lL (g 0) (Lt fun i:Fi m=>g i.succ)
  have hlast:(g 0 :: Lt fun i:Fi m=>g i.succ).getLast (List.cons_ne_nil _ _)=g k:=by
   have DU:Lt g≠[]:=by rw [Z1];exact List.cons_ne_nil _ _
   have lG:(g 0 :: Lt fun i:Fi m=>g i.succ).getLast (List.cons_ne_nil _ _)=(Lt g).getLast DU :=by simp only [← Z1]
   rw [lG,List.getLast_eq_getElem];simp only [Lg,Ll];congr 1;apply Fe;change m=k.val;omega
  have fZ:(⟨(k.val+1) % (m+1),m0 _ hn⟩:Fi (m+1))=0 :=by apply Fe;change (k.val+1) % (m+1)=0;rw [dI,m4]
  rw [fZ,Z1];rw [hlast] at h1;exact h1.symm
lemma Ob {α:Type*} (f:Ei α) (g:Fi 64→ α) (hg:Ij g) (BU:∀ k:Fi 64,f (g k)=g (k+1)):AI f (Lt g) :=
 Px (by omega:0<64) f g hg fun k=>by
  rw [BU k];congr 1
def Aj.UR (Zj:∀ r:R,(Lt fun j:Fi 32=>e (tag r j) (A7 r j)).prod=1) (r:R) (ε:Bo):Aj tag A7 e (Cp tag A7 r ε):=by
 let revP:Ei (Bo × Fi 64) :=
  {toFun:=fun p=>(!p.1,(63:Fi 64)-p.2)
   invFun:=fun p=>(!p.1,(63:Fi 64)-p.2)
   left_inv:=fun ⟨s,k⟩=>by
    ext
    ·simp
    ·simp [s8]
   right_inv:=fun ⟨s,k⟩=>by
    ext
    ·simp
    ·simp [s8] }
 let CN:Ei (Bo × Fi 64) :=
  {toFun:=fun p=>(p.1,p.2+1)
   invFun:=fun p=>(p.1,p.2-1)
   left_inv:=fun ⟨s,k⟩=>by ext <;> simp
   right_inv:=fun ⟨s,k⟩=>by ext <;> simp }
 have Kc:Iv revP:=fun p=>revP.left_inv p
 have Nf:∀ p,revP p≠p:=fun ⟨s,k⟩ h=>by
  have:=cn Prod.fst h;cases s <;> simp [revP] at this
 have D6:∀ p:Bo × Fi 64,(revP*CN) p=(!p.1,(62:Fi 64)-p.2):=by
  rintro ⟨s,k⟩;change (!s,(63:Fi 64)-(k+1))=(!s,(62:Fi 64)-k);congr 1;apply Fe;rw [Fv,Fv,fv]
  have:=k.isLt;change (64-(k.val+1) % 64+63) % 64=(64-k.val+62) % 64;omega
 have XG:Iv (revP*CN):=by
  intro ⟨s,k⟩;rw [D6,D6];ext
  ·simp
  ·simp [s8]
 have Zc:∀ p,(revP*CN) p≠p:=fun ⟨s,k⟩ h=>by
  rw [D6] at h
  have:=cn Prod.fst h;cases s <;> simp at this
 have G6:Ft (Bo × Fi 64)=128:=by simp
 have be:A8 revP=64:=by
  have h:=BP revP 2 (fun p=>DS revP Kc Nf p)
  rw [G6,← Bh] at h;omega
 have dQ:A8 (revP*CN)=64:=by
  have h:=BP (revP*CN) 2 (fun p=>DS _ XG Zc p)
  rw [G6,← Bh] at h;omega
 have OC:∀ (t:ℕ) (s:Bo) (k:Fi 64),(CN ^ t) (s,k)=(s,k+Ff 64 t):=by
  intro t;induction t with
  | zero=>intro s k;simp
  | succ t iht =>
   intro s k;rw [po,Eu,iht];change (s,k+Ff 64 t+1)=(s,k+Ff 64 (t+1));congr 1;apply Fe;simp [fv];omega
 have QW:∀ p:Bo × Fi 64,mi CN p=64:=by
  rintro ⟨s,k⟩
  apply Ap CN (s,k) (by omega)
  ·rw [OC];simp
  ·intro t Uk Yy heq
   rw [OC] at heq
   have h1:=cn Prod.snd heq
   have h2:Ff 64 t=0 :=by have:=cn (fun z=>z-k) h1;simpa using this
   have h3:t % 64=0:=by simpa using cn Fin.val h2
   omega
 have bf:A8 CN=2:=by
  have h:=BP CN 64 (fun p=>by rw [Bp];exact QW p)
  rw [G6,← Bh] at h;omega
 have IK:Ae revP CN=1:=by
  rw [C0]
  have IN:∀ (s:Bo) (k₁ k₂:Fi 64),A1 revP CN (s,k₁) (s,k₂):=by
   intro s k₁ k₂;apply (show EP CN ≤ A1 revP CN from lg)
   refine (A2 CN (s,k₁) (s,k₂)).mpr ⟨(k₂ - k₁).val,?_⟩
   rw [OC];ext
   ·rfl
   ·simp
  intro ⟨s₁,k₁⟩ ⟨s₂,k₂⟩
  cases s₁ <;> cases s₂
  ·exact IN false k₁ k₂
  ·have h1:=IN false k₁ 0
   have h2:A1 revP CN (false,0) (true,63):=(show EP revP ≤ A1 revP CN from lu)
     (Perm.sameCycle_apply_right.mpr (Ee revP (false,0)))
   exact (A1 revP CN).trans h1 ((A1 revP CN).trans h2 (IN true 63 k₂))
  ·have h1:=IN true k₁ 63
   have h2:A1 revP CN (true,63) (false,0):=(A1 revP CN).symm
     ((show EP revP ≤ A1 revP CN from lu) (Perm.sameCycle_apply_right.mpr (Ee revP (false,0))))
   exact (A1 revP CN).trans h1 ((A1 revP CN).trans h2 (IN false 0 k₂))
  ·exact IN true k₁ k₂
 have KT:An revP CN :=by dsimp [An];omega
 let isBlk:Bo × Fi 64→ Bo:=fun p=>(p.2.val % 2 == 0)
 have Ni:∀ k:Fi 64,((63:Fi 64)-k).val=63-k.val:=by
  intro k;rw [Fv]
  have hk:=k.isLt
  change (64-k.val+63) % 64=63-k.val;omega
 have Ts:∀ k:Fi 64,((62:Fi 64)-k).val=if k.val≤62 then 62-k.val else 63:=by
  intro k;rw [Fv]
  have hk:=k.isLt
  change (64-k.val+62) % 64=if k.val≤62 then 62-k.val else 63;split_ifs <;> omega
 let DV:Fi 64→ Fi 32:=fun k=>⟨k.val / 2,by omega⟩
 let j₀_int:Fi 32:=if ε then 31 else 1
 have Hx:∀ k:Fi 64,B6 (!ε) j₀_int (DV k)=B6 ε 0 (DV ((63:Fi 64)-k)):=by
  intro k
  have cH:(DV ((63:Fi 64)-k)).val=31-(DV k).val :=by dsimp [DV];rw [Ni];omega
  have heq:DV ((63:Fi 64)-k)=(31:Fi 32)-DV k:=by
   apply Fe;rw [cH,Fv]
   have:=(DV k).isLt
   change 31-(DV k).val=(32-(DV k).val+31) % 32;omega
  rw [heq]
  cases ε <;> simp [B6,j₀_int]
  apply Fe;rw [fv,Fv]
  have:=(DV k).isLt
  change (1+(DV k).val) % 32=(32-31+(DV k).val) % 32;omega
 let facFn:Bo × Fi 64→ V:=fun p =>
  if p.1 then tag r (B6 (!ε) j₀_int (DV p.2))
  else tag r (B6 ε 0 (DV p.2))
 let corFn:Bo × Fi 64→ A:=fun p =>
  if p.1 then BT A7 r (!ε) (B6 (!ε) j₀_int (DV p.2))
  else BT A7 r ε (B6 ε 0 (DV p.2))
 let extLetter:Fi 32→ Q:=fun m =>
  e (tag r (B6 ε 0 m)) (BT A7 r ε (B6 ε 0 m))
 have UC:(Lt extLetter).prod=1:=by
  cases ε with
  | true =>
   have h1:(Lt extLetter)=Lt (fun j:Fi 32=>e (tag r j) (A7 r j)) :=by congr 1;ext j;simp [extLetter,B6,BT]
   rw [h1];exact Zj r
  | false =>
   have h1:(Lt extLetter)=(e (tag r 0) (A7 r 0))⁻¹ :: (Lt fun j:Fi 31=>(e (tag r ⟨31-j.val,by omega⟩) (A7 r ⟨31-j.val,by omega⟩))⁻¹):=by
    rw [LF];congr 1
    ·simp [extLetter,B6,BT]
    ·congr 1;ext j
     have cM:-(j.succ:Fi 32)=⟨31-j.val,by omega⟩ :=by apply Fe;rw [Fin.val_neg'];simp only [fu];omega
     simp [extLetter,B6,BT,cM]
   have h2:(Lt fun j:Fi 32=>e (tag r j) (A7 r j)).reverse.map Inv.inv=(Lt fun j:Fi 31=>(e (tag r ⟨31-j.val,by omega⟩) (A7 r ⟨31-j.val,by omega⟩))⁻¹) ++ [(e (tag r 0) (A7 r 0))⁻¹]:=by
    apply Lx (by simp)
    intro i UJ XS;simp only [Lh,LH,Ll] at UJ;simp only [L4,LX,Ll,Lg]
    by_cases LE:i<31
    ·rw [L6 (by simp;omega)]
     simp only [Lg]
    ·have cP:i=31:=by omega
     subst cP
     rw [L7 (by simp)]
     simp
   have Q0:=ak (Lt fun j:Fi 32=>e (tag r j) (A7 r j))
   rw [Zj r,i0,← lv,h2,ld,Lw] at Q0;rw [h1,Lr]
   have:(Lt fun j:Fi 31 =>
     (e (tag r ⟨31-j.val,by omega⟩) (A7 r ⟨31-j.val,by omega⟩))⁻¹).prod =
     e (tag r 0) (A7 r 0) :=
    eo Q0.symm |> fun h=>by simpa using h
   rw [this,iv]
 let prefProd:ℕ→ Q:=fun t=>((Lt extLetter).take t).prod
 have XJ:prefProd 32=1:=by
  dsimp [prefProd]
  rw [ag (by simp)]
  exact UC
 have Nk:∀ (m:Fi 32),prefProd (m.val+1)=prefProd m.val*extLetter m:=by
  intro m;dsimp [prefProd]
  rw [lk (by simp),ld,Lw,Lg]
 let valExt:Fi 64→ Q:=fun k=>prefProd (((k.val+1) / 2) % 32)
 let valFn:Bo × Fi 64→ Q:=fun p =>
  if p.1 then valExt ((62:Fi 64)-p.2) else valExt p.2
 let bdryList:Li (Bo × Fi 64):=Lt fun k:Fi 64=>(false,k)
 refine
  {Aq:=Bo × Fi 64
   finiteDart:=ir
   reverse:=revP
   A3:=CN
   Aa:=Kc
   Ay:=Nf
   Bj:=KT
   A0:=isBlk
   Av:=fun ⟨s,k⟩=>by
    dsimp [isBlk,revP];rw [Ni]
    have:=k.isLt;cases h : (k.val % 2 == 0) <;> simp at h ⊢ <;> omega
   AB:=fun ⟨s,k⟩=>by
    rw [D6];dsimp [isBlk];rw [Ts]
    have:=k.isLt;split_ifs <;> cases h : (k.val % 2 == 0) <;> simp at h ⊢ <;> omega
   BM:=facFn
   AZ:=fun ⟨s,k⟩=>by
    cases s
    ·dsimp [facFn,revP]
     exact cn (tag r) ((Hx ((63:Fi 64)-k)).trans (by simp [s8]))
    ·dsimp [facFn,revP]
     exact cn (tag r) (Hx k).symm
   AU:=fun ⟨s,k⟩ hk=>by
    rw [D6]
    have O1:k.val % 2=0:=by simpa [isBlk] using hk
    have W5:k.val≤62:=by have:=k.isLt;omega
    have ez:((62:Fi 64)-k).val=62-k.val:=by rw [Ts,ip W5]
    have TQ:DV ((63:Fi 64)-((62:Fi 64)-k))=DV k :=by apply Fe;dsimp [DV];rw [Ni,ez];omega
    cases s
    ·dsimp [facFn]
     rw [Hx ((62:Fi 64)-k),TQ]
    ·dsimp [facFn]
     have RO:DV ((63:Fi 64)-k)=DV ((62:Fi 64)-k) :=by apply Fe;dsimp [DV];rw [Ni,ez];omega
     rw [Hx k,RO]
   Af:=corFn
   AV:=fun ⟨s,k⟩ hk=>by
    have O1:k.val % 2=0:=by simpa [isBlk] using hk
    have W5:k.val≤62:=by have:=k.isLt;omega
    have ez:((62:Fi 64)-k).val=62-k.val:=by rw [Ts,ip W5]
    rw [DN (revP*CN) corFn (Zc (s,k)).symm rf (XG (s,k)),D6]
    have TQ:DV ((63:Fi 64)-((62:Fi 64)-k))=DV k :=by apply Fe;dsimp [DV];rw [Ni,ez];omega
    have RO:DV ((63:Fi 64)-k)=DV ((62:Fi 64)-k) :=by apply Fe;dsimp [DV];rw [Ni,ez];omega
    cases s
    ·dsimp [corFn]
     rw [Hx ((62:Fi 64)-k),TQ]
     have h:=HA A7 r (!ε) (B6 ε 0 (DV k))
     simpa using h
    ·dsimp [corFn]
     rw [Hx k,RO];exact HA A7 r ε (B6 ε 0 (DV ((62:Fi 64)-k)))
   val:=valFn
   Be:=fun ⟨s,k⟩ _=>by
    rw [D6];cases s <;> simp [valFn,s8]
   BI:=fun ⟨s,k⟩ hk=>by
    have O1:k.val % 2=0:=by simpa [isBlk] using hk
    have W5:k.val≤62:=by have:=k.isLt;omega
    have ez:((62:Fi 64)-k).val=62-k.val:=by rw [Ts,ip W5]
    have kd:((63:Fi 64)-k).val=63-k.val:=Ni k
    cases s
    ·
     dsimp [valFn,valExt,CN,revP,facFn,corFn]
     have WG:(k+1).val=k.val+1 :=by change (k.val+1) % 64=k.val+1;omega
     have ed:(62:Fi 64)-((63:Fi 64)-k)=k-1:=by
      apply Fe;rw [Fv,Fv,Fv]
      have:=k.isLt;change (64-(64-k.val+63) % 64+62) % 64=(64-1+k.val) % 64;omega
     rw [ed,WG]
     let m:Fi 32:=DV k
     have dC:m.val=k.val / 2:=rf
     have CW:((k.val+1+1) / 2) % 32=(m.val+1) % 32:=by omega
     have Ci:(((k-1).val+1) / 2) % 32=m.val:=by
      rw [Fv]
      have:=k.isLt
      change (((64-1+k.val) % 64+1) / 2) % 32=k.val / 2
      by_cases Pk:k.val=0 <;> omega
     rw [CW,Ci]
     by_cases jf:m.val<31
     ·rw [md (by omega:m.val+1<32)]
      exact Nk m
     ·have SP:m.val=31:=by have:=m.isLt;omega
      rw [SP,show (31+1) % 32=0 by decide]
      have h0:prefProd 0=1:=rf
      have bz:=Nk m
      rw [SP,XJ] at bz;rw [h0];exact bz
    ·
     dsimp [valFn,valExt,CN,revP,facFn,corFn]
     have e9:((62:Fi 64)-(k+1)).val=if k.val=62 then 63 else 61-k.val:=by
      rw [Fv]
      have WG:(k+1).val=k.val+1:=by change (k.val+1) % 64=k.val+1;omega
      rw [WG];change (64-(k.val+1)+62) % 64=_;split_ifs <;> omega
     rw [Hx k,e9,kd]
     let m:Fi 32:=DV ((63:Fi 64)-k)
     have dC:m.val=(63-k.val) / 2:=by dsimp [m,DV];rw [kd]
     have Ci:((63-k.val+1) / 2) % 32=(m.val+1) % 32:=by omega
     have CW:((if k.val=62 then 63 else 61-k.val)+1) / 2 % 32=m.val :=by split_ifs with n8 <;> omega
     rw [CW,Ci]
     have Yf:e (tag r (B6 ε 0 m)) (BT A7 r (!ε) (B6 ε 0 m))=(extLetter m)⁻¹ :=by dsimp [extLetter];rw [← mv];congr 1;cases ε <;> simp [BT]
     rw [Yf]
     by_cases jf:m.val<31
     ·rw [md (by omega:m.val+1<32),Nk m]
      group
     ·have SP:m.val=31:=by have:=m.isLt;omega
      rw [SP,show (31+1) % 32=0 by decide]
      have h0:prefProd 0=1:=rf
      have bz:=Nk m
      rw [SP,XJ] at bz;rw [h0,bz];group
   A4:=bdryList
   Ac:=Ob CN (fun k=>(false,k))
    (fun _ _ h=>cn Prod.snd h) (fun _=>rf)
   AE:=by simp [bdryList,Cp]
   AD:=fun k hk=>by
    simp only [bdryList,Lg,isBlk]
   Am:=fun k hk=>by
    have jl:k<32:=by simpa [Cp] using hk
    simp only [bdryList,Cp,Lg,facFn,corFn,Bool.false_eq_true,↓rd]
    have b4:DV ⟨2*k,by omega⟩=⟨k,jl⟩ :=by apply Fe;dsimp [DV];omega
    rw [b4];exact ⟨rf,rf⟩
   AW:=fun ⟨s,k⟩ hnot hk=>by
    have hs:s=true:=by
     cases s
     ·exfalso;exact hnot (List.mem_ofFn.mpr ⟨k,rf⟩)
     ·rfl
    subst hs
    have O1:k.val % 2=0:=by simpa [isBlk] using hk
    refine ⟨QW (true,k),r,!ε,B6 (!ε) j₀_int (DV k),?_⟩
    intro m;rw [OC,OC]
    have bG:(k+Ff 64 (2*m.val)).val=(k.val+2*m.val) % 64 :=by simp [fv]
    have bF:(k+Ff 64 (2*m.val+1)).val=(k.val+2*m.val+1) % 64 :=by simp [fv,aa]
    have k3:DV (k+Ff 64 (2*m.val))=DV k+m :=by apply Fe;dsimp only [DV];rw [bG];change (k.val+2*m.val) % 64 / 2=(k.val / 2+m.val) % 32;omega
    have lD:DV (k+Ff 64 (2*m.val+1))=DV k+m :=by apply Fe;dsimp only [DV];rw [bF];change (k.val+2*m.val+1) % 64 / 2=(k.val / 2+m.val) % 32;omega
    have RL:B6 (!ε) j₀_int (DV k+m)=B6 (!ε) (B6 (!ε) j₀_int (DV k)) m :=by cases ε <;> simp [B6] <;> abel
    refine ⟨?_,?_,?_,?_,?_⟩
    ·dsimp only [isBlk];rw [bG];simp [show (k.val+2*m.val) % 64 % 2=0 by omega]
    ·dsimp only [isBlk];rw [bF]
     have h1:(k.val+2*m.val+1) % 64 % 2=1:=by omega
     simp [h1]
    ·dsimp only [facFn];rw [ip rf,k3,RL]
    ·dsimp only [facFn];rw [ip rf,lD,RL]
    ·dsimp only [corFn];rw [ip rf,k3,RL] }
def Aj.whisker (v:V) (a:A):Aj tag A7 e [(v,a),(v,a⁻¹)]:=by
 let revP:Ei (Fi 4) :=
  {toFun:=fun k=>(3:Fi 4)-k
   invFun:=fun k=>(3:Fi 4)-k
   left_inv:=fun k=>by fin_cases k <;> decide
   right_inv:=fun k=>by fin_cases k <;> decide }
 let CN:Ei (Fi 4) :=
  {toFun:=fun k=>k+1
   invFun:=fun k=>k-1
   left_inv:=fun k=>by fin_cases k <;> decide
   right_inv:=fun k=>by fin_cases k <;> decide }
 have Kc:Iv revP:=fun k=>revP.left_inv k
 have Nf:∀ k,revP k≠k:=fun k=>by fin_cases k <;> decide
 have be:A8 revP=2:=by
  have h:=BP revP 2 (fun k=>DS revP Kc Nf k)
  rw [Fy,← Bh] at h;omega
 have QW:∀ k:Fi 4,mi CN k=4:=by
  intro k
  apply Ap CN k (by omega)
  ·fin_cases k <;> decide
  ·intro t Uk nl
   have:t=1∨t=2∨t=3:=by omega
   rcases this with rfl | rfl | rfl <;> fin_cases k <;> decide
 have bf:A8 CN=1:=by
  have h:=BP CN 4 (fun k=>by rw [Bp];exact QW k)
  rw [Fy,← Bh] at h;omega
 have cG:(revP*CN) 0=2:=by decide
 have cF:(revP*CN) 2=0:=by decide
 have eZ:(revP*CN) 1=1:=by decide
 have eY:(revP*CN) 3=3:=by decide
 have dQ:A8 (revP*CN)=3:=by
  let q:Fi 4→ Prop:=fun k=>k=0∨k=2
  have hp:∀ k:Fi 4,q ((revP*CN) k)↔q k :=by intro k;dsimp [q];fin_cases k <;> decide
  have Ja:=Cn (revP*CN) q hp
  have h1:A8 ((revP*CN).subtypePerm hp)=1:=by
   have G6:Ft {k:Fi 4 // q k}=2 :=by convert (by decide:Ft {k:Fin 4 // k=0∨k=2}=2)
   have h2:=BP ((revP*CN).subtypePerm hp) 2 (fun x=>by
    rw [Bp]
    apply Ap _ x (by omega)
    ·rcases x with ⟨k,hk⟩;dsimp [q] at hk
     apply Su;fin_cases k <;> simp at hk ⊢ <;> decide
    ·intro t Uk nn
     have ii:t=1:=by omega
     rcases x with ⟨k,hk⟩;dsimp [q] at hk
     intro h;rw [ii,pn] at h;have h':=cn Sb h;change (revP*CN) k=k at h'
     fin_cases k <;> simp [cG,cF] at hk h')
   rw [G6,← Bh] at h2;omega
  let q':Fi 4→ Prop:=fun k=>¬ q k
  have hp':∀ k:Fi 4,q' ((revP*CN) k)↔q' k:=fun k=>nt (hp k)
  have h2:A8 ((revP*CN).subtypePerm hp')=2:=by
   have G6:Ft {k:Fi 4 // q' k}=2 :=by convert (by decide:Ft {k:Fin 4 // ¬ (k=0∨k=2)}=2)
   have hf:=BP ((revP*CN).subtypePerm hp') 1 (fun x=>by
    rw [Bp];apply Ap _ x oo
    ·rcases x with ⟨k,hk⟩;dsimp [q',q] at hk
     apply Su;rw [pn];change (revP*CN) k=k;fin_cases k <;> simp [eZ,eY] at hk ⊢
    ·intro t Uk ii;omega)
   rw [G6,← Bh] at hf;omega
  omega
 have IK:Ae revP CN=1:=by
  rw [C0];intro x y
  have VZ:∀ k:Fi 4,A1 revP CN 0 k:=by
   intro k;apply (show EP CN ≤ A1 revP CN from lg)
   refine (A2 CN 0 k).mpr ⟨k.val,?_⟩
   fin_cases k <;> decide
  exact (A1 revP CN).trans ((A1 revP CN).symm (VZ x)) (VZ y)
 have KT:An revP CN :=by dsimp [An];rw [Fy];omega
 let isBlk:Fi 4→ Bo:=fun k=>(k.val % 2 == 0)
 let corFn:Fi 4→ A:=fun k=>if k=0 then a else a⁻¹
 let valFn:Fi 4→ Q:=fun k=>if k=1 then e v a else 1
 refine
  {Aq:=Fi 4
   finiteDart:=ir
   reverse:=revP
   A3:=CN
   Aa:=Kc
   Ay:=Nf
   Bj:=KT
   A0:=isBlk
   Av:=fun k=>by fin_cases k <;> decide
   AB:=fun k=>by fin_cases k <;> decide
   BM:=fun _=>v
   AZ:=fun _=>rf
   AU:=fun _ _=>rf
   Af:=corFn
   AV:=fun k hk=>by
    fin_cases k
    ·change Ai (revP*CN) corFn 0=1
     rw [DN (revP*CN) corFn (by decide) cG cF]
     simp [corFn]
    ·simp [isBlk] at hk
    ·change Ai (revP*CN) corFn 2=1
     rw [DN (revP*CN) corFn (by decide) cF cG]
     simp [corFn]
    ·simp [isBlk] at hk
   val:=valFn
   Be:=fun k hk=>by fin_cases k <;> simp [isBlk,valFn,eZ,eY] at hk ⊢
   BI:=fun k hk=>by
    fin_cases k
    ·change valFn 1=valFn 3*e v a;simp [valFn]
    ·simp [isBlk] at hk
    ·change valFn 3=valFn 1*e v a⁻¹;simp [valFn]
    ·simp [isBlk] at hk
   A4:=[0,1,2,3]
   Ac:=by
    have SJ:([0,1,2,3]:Li (Fi 4)).Nodup:=by decide
    refine ⟨SJ,?_⟩
    intro k _
    have h0:=@LP (Fi 4) (Cl _) [0,1,2,3] SJ 0 (by decide)
    have h1:=@LP (Fi 4) (Cl _) [0,1,2,3] SJ 1 (by decide)
    have h2:=@LP (Fi 4) (Cl _) [0,1,2,3] SJ 2 (by decide)
    have h3:=@lL (Fi 4) (Cl _) 0 [1,2,3]
    fin_cases k
    ·exact h0.symm
    ·exact h1.symm
    ·exact h2.symm
    ·exact h3.symm
   AE:=rf
   AD:=fun k hk=>by simp at hk;interval_cases k <;> rfl
   Am:=fun k hk=>by simp at hk;interval_cases k <;> simp [corFn]
   AW:=fun k hk=>by fin_cases k <;> simp at hk }
def Aj.append {W₁ W₂:Li (V × A)} (F₁:Aj tag A7 e W₁) (F₂:Aj tag A7 e W₂):Aj tag A7 e (W₁ ++ W₂):=by
 by_cases hW₁:W₁=[]
 ·subst hW₁;simpa using F₂
 ·by_cases hW₂:W₂=[]
  ·subst hW₂;simpa using F₁
  ·have Z6:0 < F₁.A4.length:=by rw [F₁.AE];have:=L9 hW₁;omega
   have Z5:0 < F₂.A4.length:=by rw [F₂.AE];have:=L9 hW₂;omega
   let x:F₁.Aq:=F₁.A4[0]
   let y:F₂.Aq:=F₂.A4[0]
   let g:Q:=F₁.val (F₁.reverse x)*(F₂.val (F₂.reverse y))⁻¹
   let val2:F₂.Aq→ Q:=fun d=>g*F₂.val d
   have Xl:F₁.val (F₁.reverse x)=val2 (F₂.reverse y) :=by dsimp only [val2,g];group
   have UH:F₁.A0 x=true:=by simpa [x] using F₁.AD 0 Z6
   have kw:F₂.A0 y=true:=by simpa [y] using F₂.AD 0 Z5
   have f4:F₁.A0 (F₁.reverse x)=false:=by rw [F₁.Av,UH];rfl
   have f3:F₂.A0 (F₂.reverse y)=false:=by rw [F₂.Av,kw];rfl
   let revS:Ei (F₁.Aq ⊕ F₂.Aq):=Perm.sumCongr F₁.reverse F₂.reverse
   let LT:Ei (F₁.Aq ⊕ F₂.Aq):=Perm.sumCongr F₁.A3 F₂.A3
   let sw:Ei (F₁.Aq ⊕ F₂.Aq) :=
    @Ev (F₁.Aq ⊕ F₂.Aq) (Cl _) (Sum.inl x) (Sum.inr y)
   let O0:Ei (F₁.Aq ⊕ F₂.Aq):=sw*LT
   have Kc:Iv revS:=by
    rintro (d | d)
    ·exact cn Sum.inl (F₁.Aa d)
    ·exact cn Sum.inr (F₂.Aa d)
   have Nf:∀ d,revS d≠d:=by
    rintro (d | d) h
    ·exact F₁.Ay d (Sum.inl.inj h)
    ·exact F₂.Ay d (Sum.inr.inj h)
   have bZ:An revS LT:=An.sum F₁.Bj F₂.Bj
   have Yd:¬ A1 revS LT (Sum.inl x) (Sum.inr y):=by
    intro hc
    have fO:=DC revS LT E5
     (fun z=>by rcases z with d | d <;> simp [revS,E5])
     (fun z=>by rcases z with d | d <;> simp [LT,E5]) hc
    exact fO.mp trivial
   have kY:An revS O0:=bZ.Q4 Yd
   let swR:Ei (F₁.Aq ⊕ F₂.Aq) :=
    @Ev (F₁.Aq ⊕ F₂.Aq) (Cl _) (Sum.inl (F₁.reverse x)) (Sum.inr (F₂.reverse y))
   have D6:revS*O0=swR*(revS*LT):=by
    ext z;dsimp only [O0,sw,swR,Eu]
    by_cases h1:LT z=Sum.inl x
    ·rw [h1,@Ep _ (Cl _)]
     change Sum.inr (F₂.reverse y)=(@Ev _ (Cl _) (Sum.inl (F₁.reverse x)) (Sum.inr (F₂.reverse y)))
       (Sum.inl (F₁.reverse x))
     rw [@Ep _ (Cl _)]
    ·by_cases h2:LT z=Sum.inr y
     ·rw [h2,@El _ (Cl _)]
      change Sum.inl (F₁.reverse x)=(@Ev _ (Cl _) (Sum.inl (F₁.reverse x)) (Sum.inr (F₂.reverse y)))
        (Sum.inr (F₂.reverse y))
      rw [@El _ (Cl _)]
     ·rw [@Es _ (Cl _) _ _ _ h1 h2]
      symm
      apply @Es _ (Cl _)
      ·intro h;exact h1 (revS.injective h)
      ·intro h;exact h2 (revS.injective h)
   let isBlkS:F₁.Aq ⊕ F₂.Aq→ Bo:=Sum.elim F₁.A0 F₂.A0
   let facS:F₁.Aq ⊕ F₂.Aq→ V:=Sum.elim F₁.BM F₂.BM
   let corS:F₁.Aq ⊕ F₂.Aq→ A:=Sum.elim F₁.Af F₂.Af
   let valS:F₁.Aq ⊕ F₂.Aq→ Q:=Sum.elim F₁.val val2
   have RI:∀ d,isBlkS d=true→ (revS*O0) d=(revS*LT) d:=by
    intro d hd;rw [D6,Eu]
    have bA:isBlkS ((revS*LT) d)=true:=by
     rcases d with d | d
     ·exact (F₁.AB d).trans hd
     ·exact (F₂.AB d).trans hd
    dsimp only [swR];apply @Es _ (Cl _)
    ·intro h;rw [h] at bA;change F₁.A0 (F₁.reverse x)=true at bA;rw [f4] at bA;simp at bA
    ·intro h;rw [h] at bA;change F₂.A0 (F₂.reverse y)=true at bA;rw [f3] at bA;simp at bA
   have Xo:∀ d,isBlkS d=true→ O0 d=LT d:=by
    intro d hd
    have h1:=RI d hd
    exact revS.injective h1
   let xs:Li F₁.Aq:=F₁.A4.tail
   let ys:Li F₂.Aq:=F₂.A4.tail
   have eI:F₁.A4=x :: xs:=by
    cases h : F₁.A4 with
    | nil=>rw [h] at Z6;simp at Z6
    | cons a t=>simp [x,xs,h]
   have jR:F₂.A4=y :: ys:=by
    cases h : F₂.A4 with
    | nil=>rw [h] at Z5;simp at Z5
    | cons b t=>simp [y,ys,h]
   let bdry1:Li (F₁.Aq ⊕ F₂.Aq):=F₁.A4.map Sum.inl
   let bdry2:Li (F₁.Aq ⊕ F₂.Aq):=F₂.A4.map Sum.inr
   have cX:AI LT bdry1:=F₁.Ac.conjugate ⟨Sum.inl,Sum.inl_injective⟩ (fun _=>rf)
   have cW:AI LT bdry2:=F₂.Ac.conjugate ⟨Sum.inr,Sum.inr_injective⟩ (fun _=>rf)
   have gf:LD bdry1 bdry2 :=by intro z ZW eh;obtain ⟨a,_,rfl⟩:=Lm.mp ZW;obtain ⟨b,_,h⟩:=Lm.mp eh;exact Sum.inl_ne_inr h.symm
   have dR:AI O0 (bdry1 ++ bdry2):=by
    have h1:bdry1=Sum.inl x :: xs.map Sum.inl:=by simp [bdry1,eI]
    have h2:bdry2=Sum.inr y :: ys.map Sum.inr:=by simp [bdry2,jR]
    rw [h1,h2]
    exact AI.join (h1 ▸ cX) (h2 ▸ cW) (by rw [← h1,← h2];exact gf)
   refine
    {Aq:=F₁.Aq ⊕ F₂.Aq
     finiteDart:=ir
     reverse:=revS
     A3:=O0
     Aa:=Kc
     Ay:=Nf
     Bj:=kY
     A0:=isBlkS
     Av:=by rintro (d | d) <;> [exact F₁.Av d;exact F₂.Av d]
     AB:=fun d=>by
      rw [D6,Eu];dsimp only [swR]
      have WT:isBlkS (Sum.inl (F₁.reverse x))=isBlkS (Sum.inr (F₂.reverse y)):=f4.trans f3.symm
      rw [Br isBlkS WT]
      rcases d with d | d
      ·exact F₁.AB d
      ·exact F₂.AB d
     BM:=facS
     AZ:=by rintro (d | d) <;> [exact F₁.AZ d;exact F₂.AZ d]
     AU:=fun d hd=>by
      rw [RI d hd]
      rcases d with d | d
      ·exact F₁.AU d hd
      ·exact F₂.AU d hd
     Af:=corS
     AV:=fun d hd=>by
      have hpow:∀ t,((revS*O0) ^ t) d=((revS*LT) ^ t) d:=by
       intro t;induction t with
       | zero=>rfl
       | succ t iht =>
        rw [po,Eu,po,Eu,iht]
        have hB:isBlkS (((revS*LT) ^ t) d)=true:=by
         clear iht;induction t with
         | zero=>exact hd
         | succ m ihm =>
          rw [po,Eu]
          rcases h:((revS*LT) ^ m) d with a | a
          ·rw [h] at ihm;exact (F₁.AB a).trans ihm
          ·rw [h] at ihm;exact (F₂.AB a).trans ihm
        exact RI _ hB
      have TM:∀ t a,((revS*LT) ^ t) (Sum.inl a)=Sum.inl (((F₁.reverse*F₁.A3) ^ t) a):=by
       intro t a;induction t with
       | zero=>rfl
       | succ t iht=>rw [po,Eu,iht,po,Eu];rfl
      have TL:∀ t b,((revS*LT) ^ t) (Sum.inr b)=Sum.inr (((F₂.reverse*F₂.A3) ^ t) b):=by
       intro t b;induction t with
       | zero=>rfl
       | succ t iht=>rw [po,Eu,iht,po,Eu];rfl
      rcases d with a | b
      ·have hm:mi (revS*O0) (Sum.inl a)=mi (F₁.reverse*F₁.A3) a:=by
        apply Ap _ _ (Az _ a)
        ·rw [hpow,TM,Ag]
        ·intro t Uk ZT heq
         rw [hpow,TM] at heq;exact A9 _ a Uk ZT (Sum.inl.inj heq)
       have TB:Bd (revS*O0) corS (Sum.inl a)=Bd (F₁.reverse*F₁.A3) F₁.Af a:=by
        unfold Bd
        apply Lx (by simp only [Ll];exact hm)
        intro i UJ XS;simp only [Lg];rw [hpow,TM];rfl
       unfold Ai;rw [TB];exact F₁.AV a hd
      ·have hm:mi (revS*O0) (Sum.inr b)=mi (F₂.reverse*F₂.A3) b:=by
        apply Ap _ _ (Az _ b)
        ·rw [hpow,TL,Ag]
        ·intro t Uk ZT heq
         rw [hpow,TL] at heq;exact A9 _ b Uk ZT (Sum.inr.inj heq)
       have TB:Bd (revS*O0) corS (Sum.inr b)=Bd (F₂.reverse*F₂.A3) F₂.Af b:=by
        unfold Bd
        apply Lx (by simp only [Ll];exact hm)
        intro i UJ XS;simp only [Lg];rw [hpow,TL];rfl
       unfold Ai;rw [TB];exact F₂.AV b hd
     val:=valS
     Be:=fun d hd=>by
      rw [D6,Eu];dsimp only [swR]
      have kC:valS (Sum.inl (F₁.reverse x))=valS (Sum.inr (F₂.reverse y)):=Xl
      rw [Br valS kC]
      rcases d with a | b
      ·exact F₁.Be a hd
      ·exact cn (g*·) (F₂.Be b hd)
     BI:=fun d hd=>by
      rw [Xo d hd]
      rcases d with a | b
      ·exact F₁.BI a hd
      ·change g*F₂.val (F₂.A3 b)=g*F₂.val (F₂.reverse b)*e (F₂.BM b) (F₂.Af b)
       rw [F₂.BI b hd,← ml]
     A4:=bdry1 ++ bdry2
     Ac:=dR
     AE :=by simp only [L5,bdry1,bdry2,Lh,F₁.AE,F₂.AE];omega
     AD:=fun k hk=>by
      by_cases LE:k < bdry1.length
      ·rw [L6 LE]
       simp only [bdry1,L4,isBlkS,Sum.elim_inl]
       exact F₁.AD k (by simpa [bdry1] using LE)
      ·rw [L7 (by omega)]
       simp only [bdry2,L4,isBlkS,Sum.elim_inr]
       have g6:bdry1.length=2*W₁.length:=by simp [bdry1,F₁.AE]
       have XR:k-bdry1.length < F₂.A4.length :=by simp only [L5,bdry2,Lh] at hk;omega
       rw [F₂.AD _ XR]
       have O1:(k-bdry1.length) % 2=k % 2:=by omega
       rw [O1]
     Am:=fun k hk=>by
      by_cases LE:k < W₁.length
      ·have XT:2*k < bdry1.length:=by simp [bdry1,F₁.AE];omega
       rw [L6 XT,L6 LE];simpa [bdry1,facS,corS] using F₁.Am k LE
      ·have g6:bdry1.length=2*W₁.length:=by simp [bdry1,F₁.AE]
       have XT:bdry1.length≤2*k:=by omega
       rw [L7 XT,L7 (by omega)]
       have XR:k-W₁.length < W₂.length:=by rw [L5] at hk;omega
       have Ip:2*k-bdry1.length=2*(k-W₁.length):=by omega
       simpa [bdry2,facS,corS,Ip] using F₂.Am (k-W₁.length) XR
     AW:=fun d hd=>by
      have JN:∀ z,z∉bdry1 ++ bdry2→ O0 z=LT z:=fun z hz=>by
       have h1:bdry1=Sum.inl x :: xs.map Sum.inl:=by simp [bdry1,eI]
       have h2:bdry2=Sum.inr y :: ys.map Sum.inr:=by simp [bdry2,jR]
       exact AI.Nq (h1 ▸ cX) (h2 ▸ cW) z (by rwa [← h1,← h2])
      have Zy:∀ t,(LT ^ t) d∉bdry1 ++ bdry2:=by
       intro t;induction t with
       | zero=>exact hd
       | succ t iht =>
        rw [po,Eu,L2,not_or];rw [L2,not_or] at iht;exact ⟨(cX.not_mem_iff _).mpr iht.1,(cW.not_mem_iff _).mpr iht.2⟩
      have hpow:∀ t,(O0 ^ t) d=(LT ^ t) d:=by
       intro t;induction t with
       | zero=>rfl
       | succ t iht =>
        rw [po,Eu,po,Eu,iht];exact JN _ (Zy t)
      intro DJ
      rcases d with a | b
      ·have dW:a∉F₁.A4:=fun hm=>hd (LC _ (lf hm))
       obtain ⟨M1,r₀,ε₀,j₀,FB⟩:=F₁.AW a dW DJ
       have Oy:∀ t,(O0 ^ t) (Sum.inl a)=Sum.inl ((F₁.A3 ^ t) a):=by
        intro t;rw [hpow t]
        clear hpow;induction t with
        | zero=>rfl
        | succ t iht=>rw [po,Eu,iht,po,Eu];rfl
       refine ⟨?_,r₀,ε₀,j₀,?_⟩
       ·apply Ap O0 (Sum.inl a) (by omega)
        ·rw [Oy,← M1,Ag]
        ·intro t Uk Yy heq
         rw [Oy] at heq
         exact A9 F₁.A3 a Uk (by omega) (Sum.inl.inj heq)
       ·intro m;simpa only [Oy,isBlkS,facS,corS,Sum.elim_inl] using FB m
      ·have dS:b∉F₂.A4:=fun hm=>hd (LG _ (lf hm))
       obtain ⟨M1,r₀,ε₀,j₀,FB⟩:=F₂.AW b dS DJ
       have Ox:∀ t,(O0 ^ t) (Sum.inr b)=Sum.inr ((F₂.A3 ^ t) b):=by
        intro t;rw [hpow t]
        clear hpow;induction t with
        | zero=>rfl
        | succ t iht=>rw [po,Eu,iht,po,Eu];rfl
       refine ⟨?_,r₀,ε₀,j₀,?_⟩
       ·apply Ap O0 (Sum.inr b) (by omega)
        ·rw [Ox,← M1,Ag]
        ·intro t Uk Yy heq
         rw [Ox] at heq
         exact A9 F₂.A3 b Uk (by omega) (Sum.inr.inj heq)
       ·intro m;simpa only [Ox,isBlkS,facS,corS,Sum.elim_inr] using FB m }
def Aj.conjugate {W:Li (V × A)} (v:V) (a:A) (F:Aj tag A7 e W):Aj tag A7 e (((v,a) :: W) ++ [(v,a⁻¹)]):=by
 have W2:([(v,a),(v,a⁻¹)]:Li (V × A)).rotate 1=[(v,a⁻¹),(v,a)]:=rf
 have fE:(([(v,a⁻¹),(v,a)] ++ W):Li (V × A)).rotate 1=((v,a) :: W) ++ [(v,a⁻¹)] :=by simp [LO]
 have Fw:Aj tag A7 e [(v,a⁻¹),(v,a)]:=W2 ▸ (Aj.whisker tag A7 e v a).rotate tag A7 e 1
 have Fapp:=Fw.append tag A7 e F
 exact fE ▸ Fapp.rotate tag A7 e 1
end FillingConstructors
end Cz
namespace Cz
open Equiv Monoid OAI.A5 OAI.A5.AA
open scoped BigOperators Classical
section SkipMerge
variable {A D:Type*} [Gr A] [Fn D]
lemma NO {D:Type*} (g:Ei D) (x y z:D):g (Ev x y z)=Ev (g x) (g y) (g z):=by
 by_cases h1:z=x
 ·subst h1;simp
 ·by_cases h2:z=y
  ·subst h2;simp
  ·rw [Es h1 h2,Es (fun h=>h1 (g.injective h)) (fun h=>h2 (g.injective h))]
lemma OK {D:Type*} [Fn D] (r:Ei D) (hi:Iv r) {a b:D} (h:r a=b):BX r a b=r:=by
 ext z
 have ZU:r b=a:=by rw [← h,hi]
 simp [BX,h,ZU]
lemma Jm (vt:Ei D) (c:D→ A) {b₁ a:D} (hb₁a:b₁≠a) (BU:vt b₁=a) :
  let vt':=Ev a (vt a)*vt
  let c':D→ A:=fun d=>if d=b₁ then c b₁*c a else c d
  Ai vt' c' b₁=Ai vt c b₁ ∧
  (∀ d,d≠a→ vt.SameCycle d b₁→ vt'.SameCycle d b₁) ∧
  (∀ d,d≠a→ ¬ vt.SameCycle d b₁→ Ai vt' c' d=Ai vt c d):=by
 intro vt' c'
 have jD:vt a≠a:=fun h=>hb₁a (vt.injective (BU.trans h.symm))
 have RB₁:vt' b₁=vt a :=by dsimp only [vt'];rw [Eu,BU,Ep]
 have TZ:∀ d,d≠b₁→ d≠a→ vt' d=vt d:=by
  intro d k6 GZ;dsimp only [vt'];rw [Eu];exact Es
   (fun h=>k6 (vt.injective (h.trans BU.symm)))
   (fun h=>GZ (vt.injective h))
 let m:=mi vt b₁
 have jF:2 ≤ m:=by
  have Ou:=Az vt b₁
  by_contra LE
  have lb:m=1:=by omega
  have Vd:vt b₁=b₁:=by
   have:=Ag vt b₁
   change (vt ^ m) b₁=b₁ at this;rw [lb,pn] at this;exact this
  exact hb₁a (Vd.symm.trans BU)
 have Ox₁:∀ k,1 ≤ k→ k < m→ (vt' ^ k) b₁=(vt ^ (k+1)) b₁:=by
  intro k WG
  induction k with
  | zero=>omega
  | succ k ih =>
   intro Ul
   cases k with
   | zero =>
    rw [pn,RB₁,pw,Eu,BU]
   | succ k =>
    have hk':=ih (by omega) (by omega)
    rw [po,Eu,hk']
    have YU₁:(vt ^ (k+2)) b₁≠b₁:=A9 vt b₁ (by omega) (by omega)
    have W3:(vt ^ (k+2)) b₁≠a:=by
     intro h
     have h1:(vt ^ (k+1)) b₁=b₁:=vt.injective (by
      rw [← Eu,← po,h,BU])
     exact A9 vt b₁ (by omega) (by omega) h1
    rw [TZ _ YU₁ W3,← Eu,← po]
 have hm':mi vt' b₁=m-1:=by
  apply Ap vt' b₁ (by omega)
  ·rw [Ox₁ (m-1) (by omega) (by omega),show m-1+1=m by omega]
   exact Ag vt b₁
  ·intro k Pk n6
   rw [Ox₁ k (by omega) (by omega)]
   exact A9 vt b₁ (by omega) (by omega)
 have Z0₁:Ai vt' c' b₁=Ai vt c b₁:=by
  have TP:Bd vt c b₁=c b₁ :: c a :: Lt (fun j:Fi (m-2)=>c ((vt ^ (j.val+2)) b₁)):=by
   unfold Bd;apply Lx
   ·simp only [Ll,Ln];change m=(m-2)+1+1;omega
   ·intro i UJ XS
    simp only [Lg]
    cases i with
    | zero=>simp
    | succ i =>
     cases i with
     | zero=>simp [BU]
     | succ i =>
      simp only [Lu,Lg]
  have hlist_vt':Bd vt' c' b₁=(c b₁*c a) :: Lt (fun j:Fi (m-2)=>c ((vt ^ (j.val+2)) b₁)):=by
   unfold Bd;apply Lx
   ·simp only [Ll,Ln,hm'];omega
   ·intro i UJ XS
    simp only [Lg]
    cases i with
    | zero=>simp [c']
    | succ i =>
     simp only [Lu,Lg]
     have g9:i+1 < m :=by rw [Ll,hm'] at UJ;omega
     rw [Ox₁ (i+1) (by omega) g9]
     have DU:(vt ^ (i+2)) b₁≠b₁:=A9 vt b₁ (by omega) (by
       rw [Ll,hm'] at UJ;omega)
     simp only [c',ie DU]
  unfold Ai;rw [TP,hlist_vt',Lr,Lr,Lr,ml]
 refine ⟨Z0₁,?_,?_⟩
 ·intro d GZ My
  obtain ⟨t,ht⟩:=(A2 vt b₁ d).mp My.symm
  have TC:(vt ^ (t % m)) b₁=d:=by
   have hdiv:t=t % m+m*(t / m):=(mC t m).symm
   have hmul:∀ q,(vt ^ (m*q)) b₁=b₁:=by
    intro q;induction q with
    | zero=>simp
    | succ q ihq =>
     rw [m8,pa,Eu,Ag,ihq]
   rw [hdiv,pa,Eu,hmul] at ht;exact ht
  have jE:t % m < m:=m0 t (by omega)
  by_cases h0:t % m=0
  ·rw [h0,pz,Er] at TC
   rw [← TC]
  ·have Ry:t % m≠1:=by
    intro h1;rw [h1,pn,BU] at TC;exact GZ TC.symm
   have n9:2 ≤ t % m:=by omega
   have hpow':(vt' ^ (t % m-1)) b₁=d :=by rw [Ox₁ (t % m-1) (by omega) (by omega),show t % m-1+1=t % m by omega,TC]
   exact ((A2 vt' b₁ d).mpr ⟨t % m-1,hpow'⟩).symm
 ·intro d GZ HT
  have X3:∀ k,(vt' ^ k) d=(vt ^ k) d:=by
   intro k;induction k with
   | zero=>rfl
   | succ k ihk =>
    rw [po,Eu,po,Eu,ihk]
    have h1:(vt ^ k) d≠b₁:=fun h=>HT ((A2 vt d b₁).mpr ⟨k,h⟩)
    have h2:(vt ^ k) d≠a:=fun h =>
     HT (((A2 vt d a).mpr ⟨k,h⟩).trans ((A2 vt b₁ a).mpr ⟨1,by rw [pn,BU]⟩).symm)
    exact TZ _ h1 h2
  have je:mi vt' d=mi vt d:=by
   apply Ap vt' d (Az vt d)
   ·rw [X3,Ag]
   ·intro k Pk Ul heq
    rw [X3] at heq;exact A9 vt d Pk Ul heq
  have TB:Bd vt' c' d=Bd vt c d:=by
   unfold Bd
   apply Lx (by simp only [Ll];exact je)
   intro i UJ XS;simp only [Lg,X3]
   have DU:(vt ^ i) d≠b₁:=fun h=>HT ((A2 vt d b₁).mpr ⟨i,h⟩)
   simp only [c',ie DU]
  unfold Ai;rw [TB]
end SkipMerge
section FillingFolds
variable {A V R Q:Type} [Gr A] [Gr Q]
 (tag:R→ Fi 32→ V) (A7:R→ Fi 32→ A) (e:V→ A →* Q)
lemma Aj.Dz {W:Li (V × A)} (F:Aj tag A7 e W) (b₀:F.Aq) (hb₀:b₀∈F.A4) (r':Ei F.Aq):∀ d∈F.A4,A1 r' F.A3 d b₀:=by
 intro d hd
 have Q3:F.A4.formPerm.SameCycle d b₀:=CU F.Ac.1 hd hb₀
 have TK:F.A3.SameCycle d b₀:=by
  obtain ⟨t,ht⟩:=(A2 F.A4.formPerm d b₀).mp Q3
  have hpow:∀ m,(F.A3 ^ m) d=(F.A4.formPerm ^ m) d:=by
   intro m;induction m with
   | zero=>rfl
   | succ m ihm =>
    rw [po,Eu,po,Eu,ihm]
    have Ek:(F.A4.formPerm ^ m) d∈F.A4:=by
     clear ihm;induction m with
     | zero=>exact hd
     | succ j ihj =>
      rw [po,Eu];exact Ly ihj
    exact F.Ac.2 _ Ek
  exact (A2 F.A3 d b₀).mpr ⟨t,by rw [hpow,ht]⟩
 exact (show EP F.A3 ≤ A1 r' F.A3 from lg) TK
def Aj.bl {v:V} {W:Li (V × A)} (F:Aj tag A7 e ((v,1) :: W)):Aj tag A7 e W:=by
 by_cases hW:W=[]
 ·subst hW;exact Aj.empty tag A7 e
 ·have Wb:0 < W.length:=L9 hW
  have Jc:F.A4.length=2*(W.length+1):=by simpa using F.AE
  let b:=F.A4[0]'(by omega)
  let a:=F.A4[1]'(by omega)
  let Gy:=F.A4.drop 2
  have Gb:F.A4=b :: a :: Gy:=by
   match h : F.A4 with
   | []=>rw [h] at Jc;simp at Jc
   | [_]=>rw [h] at Jc;simp at Jc;omega
   | x :: y :: t=>simp [b,a,Gy,h]
  have Rw:F.A0 b=true:=by simpa [b] using F.AD 0 (by omega)
  have SL:F.A0 a=false:=by simpa [a] using F.AD 1 (by omega)
  have hab:a≠b:=fun h=>by rw [h,Rw] at SL;simp at SL
  let r:=F.reverse
  let f:=F.A3
  have FG:f b=a:=F.Ac.step 0 (by omega)
  have Vf:F.BM b=v∧F.Af b=1:=by
   have h:=F.Am 0 (by simp)
   simpa [b] using h
  have QR:F.BM a=F.BM b:=by
   have h1:=F.AU b Rw
   change F.BM (r (f b))=F.BM b at h1;rw [FG,F.AZ] at h1;exact h1
  let hi:=F.Aa
  let hn:=F.Ay
  let r':=BX r a b
  let f':=Ev b (f a)*f
  let label:F.Aq→ Bo × V:=fun d=>(F.A0 d,F.BM d)
  let flip:Bo × V→ Bo × V:=fun p=>(!p.1,p.2)
  have EJ:F.A0 a≠F.A0 b:=by rw [SL,Rw];decide
  have CW:F.A0 (r a)=F.A0 b:=by rw [F.Av,SL,Rw];rfl
  have Ci:F.A0 a=F.A0 (r b):=by rw [F.Av,SL,Rw];rfl
  have bc:(r*f).SameCycle (r a) b:=by
   have h:=Perm.sameCycle_apply_right.mpr (Ee (r*f) b)
   change (r*f).SameCycle b (r (f b)) at h;rw [FG] at h;exact h.symm
  have hi':Iv r':=CA r hi a b
  have hn':∀ z,r' z≠z:=K4 r hn a b
  have dw:An r' f:=D5 r f hi hn F.A0 F.AB EJ CW Ci bc F.Bj
  have YZ:f.SameCycle b (f a):=by
   have hh:f.SameCycle b a:=by
    have h:=Perm.sameCycle_apply_right.mpr (Ee f b)
    rwa [FG] at h
   exact Perm.sameCycle_apply_right.mpr hh
  have hp':An r' f':=dw.swap_right YZ
  have XX:r' a=b:=CI r hn hab
  have Uv:r' b=a:=by rw [← XX,hi']
  have cU:f' a=b:=El b (f a)
  have cT:f' b=a:=by
   dsimp only [f'];rw [Eu,FG]
   exact Es hab (fun h=>hab (f.injective (h.symm.trans FG.symm)))
  have hlabel_r':∀ z,label (r' z)=flip (label z):=Dh r label flip (fun z=>by ext;exact F.Av z;exact F.AZ z)
    (by
      ext
      ·dsimp only [label,flip];rw [F.Av,SL,Rw];rfl
      ·dsimp only [label,flip];rw [F.AZ];exact QR)
  have hrB':∀ z,F.A0 (r' z)=!F.A0 z:=fun z=>cn Prod.fst (hlabel_r' z)
  have hfacR':∀ z,F.BM (r' z)=F.BM z:=fun z=>cn Prod.snd (hlabel_r' z)
  have XH:∀ z,F.A0 ((r'*f) z)=F.A0 z:=GE r f hi F.A0 F.AB CW Ci
  have hvB':∀ z,F.A0 ((r'*f') z)=F.A0 z:=D9 r' f F.A0 XH (by rw [Uv];exact (XH a).symm)
  have TY:r'*f=Ev (r a) b*(Ev a (r b)*(r*f)):=Dg r f hi a b
  have hvt_eq':r'*f'=Ev a (r' (f a))*(r'*f):=by
   ext z;change r' (Ev b (f a) (f z))=Ev a (r' (f a)) (r' (f z))
   have XE:=NO r' b (f a) (f z)
   rw [Uv] at XE;exact XE
  have RP:F.A0 (f a)=true:=by
   have h:=F.AB a
   change F.A0 (r (f a))=F.A0 a at h;rw [F.Av,SL] at h
   cases UK : F.A0 (f a) <;> rw [UK] at h <;> simp at h ⊢
  have Wp:F.A0 (r' (f a))=false:=by rw [hrB',RP];rfl
  have PR:∀ z,F.A0 z=true→ (r'*f') z=Ev (r a) b ((r*f) z):=by
   intro z hz;rw [hvt_eq',Eu,TY,Eu,Eu]
   have ZW:F.A0 ((r*f) z)=true:=(F.AB z).trans hz
   have Yz:Ev a (r b) ((r*f) z)=(r*f) z:=Es
     (fun h=>by rw [h,SL] at ZW;simp at ZW)
     (fun h=>by rw [h,← Ci,SL] at ZW;simp at ZW)
   rw [Yz]
   have eh:F.A0 (Ev (r a) b ((r*f) z))=true :=by rw [Br F.A0 CW];exact ZW
   exact Es
    (fun h=>by rw [h,SL] at eh;simp at eh)
    (fun h=>by rw [h,Wp] at eh;simp at eh)
  have hfacB':∀ z,F.A0 z=true→ F.BM ((r'*f') z)=F.BM z:=by
   intro z hz;rw [PR z hz]
   have ZF:F.BM (r a)=F.BM b:=by rw [F.AZ,QR]
   rw [Br F.BM ZF];exact F.AU z hz
  have hbm':∀ z,F.A0 z=true→ z≠b→ Ai (r'*f') F.Af z=1:=by
   have Q5:∀ z,F.A0 z=true→ ∀ t,((r'*f') ^ t) z=((Ev (r a) b*(r*f)) ^ t) z:=by
    intro z hz t;induction t with
    | zero=>rfl
    | succ t iht =>
     rw [po,Eu,po,Eu,iht]
     have eU:F.A0 (((Ev (r a) b*(r*f)) ^ t) z)=true:=by
      clear iht;induction t with
      | zero=>exact hz
      | succ m ihm =>
       rw [po,Eu,Eu,Br F.A0 CW];exact (F.AB _).trans ihm
     exact PR _ eU
   have dP:∀ z,F.A0 z=true→ Ai (r'*f') F.Af z=Ai (Ev (r a) b*(r*f)) F.Af z:=by
    intro z hz
    have hm:mi (r'*f') z=mi (Ev (r a) b*(r*f)) z:=by
     apply Ap _ _ (Az _ z)
     ·rw [Q5 z hz,Ag]
     ·intro t Uk ZT heq
      rw [Q5 z hz] at heq;exact A9 _ z Uk ZT heq
    unfold Ai Bd;congr 1
    apply Lx (by simp only [Ll];exact hm)
    intro i UJ XS;simp only [Lg,Q5 z hz]
   intro z hz Uj;rw [dP z hz]
   by_cases hu:r a=b
   ·rw [hu,Ef,show eu F.Aq=(1:Ei F.Aq) from rf,oe]
    exact F.AV z hz
   ·let b₁:=(r*f).symm b
    have BU:(r*f) b₁=b:=(r*f).apply_symm_apply b
    have bI:(r*f) b=r a:=by change r (f b)=r a;rw [FG]
    have hb₁b:b₁≠b:=fun h=>hu (by rw [← bI,← h,BU,h])
    have Zt:Ev (r a) b=Ev b ((r*f) b) :=by rw [bI,Equiv.swap_comm]
    rw [Zt]
    have QM:=Jm (r*f) F.Af hb₁b BU
    have Xa:(fun d=>if d=b₁ then F.Af b₁*F.Af b else F.Af d)=F.Af:=by
     funext d;split_ifs with hd
     ·rw [hd,Vf.2,mo]
     ·rfl
    rw [Xa] at QM
    have hb₁B:F.A0 b₁=true :=by have:=F.AB b₁;rw [BU,Rw] at this;exact this.symm
    by_cases My:(r*f).SameCycle z b₁
    ·have hsc':=QM.2.1 z Uj My
     have h1:Ai (Ev b ((r*f) b)*(r*f)) F.Af b₁=1:=QM.1.trans (F.AV b₁ hb₁B)
     exact (Aw _ F.Af hsc').mp h1
    ·rw [QM.2.2 z Uj My]
     exact F.AV z hz
  have Vq:F.val a=F.val (r b):=by
   have h:=F.BI b Rw
   rw [FG,Vf.2,mn,mo] at h;exact h
  have J7:∀ z,F.A0 z=true→ F.val (r' z)=F.val (r z):=by
   intro z hz
   by_cases Uj:z=b
   ·rw [Uj,Uv];exact Vq
   ·by_cases bt:z=r a
    ·by_cases hu:r a=b
     ·exact ab (bt.trans hu) Uj
     ·have dz:a≠b:=hab
      have cL:r' (r a)=r b:=C1 r hn dz
      rw [bt,cL,hi];exact Vq.symm
    ·have KR:z≠a:=fun h=>by rw [h,SL] at hz;simp at hz
     have WJ:r z≠b:=fun h=>by
      have h1:z=r b:=by rw [← h,hi]
      rw [h1,← Ci,SL] at hz;simp at hz
     have bW:r z≠a:=fun h=>bt (by rw [← h,hi])
     rw [D1 r hi KR Uj bW WJ]
  have hvalW':∀ z,F.A0 z=false→ F.val ((r'*f') z)=F.val z:=by
   intro z hz;rw [hvt_eq',Eu,TY,Eu,Eu]
   have ZW:F.A0 ((r*f) z)=false:=(F.AB z).trans hz
   have Y5:F.val a=F.val (r' (f a)) :=by rw [J7 (f a) RP];exact (F.Be a SL).symm
   rw [Br F.val Y5]
   have dh:Ev (r a) b (Ev a (r b) ((r*f) z))=Ev a (r b) ((r*f) z):=by
    have gZ:F.A0 (Ev a (r b) ((r*f) z))=false :=by rw [Br F.A0 Ci];exact ZW
    exact Es
     (fun h=>by rw [h,CW,Rw] at gZ;simp at gZ)
     (fun h=>by rw [h,Rw] at gZ;simp at gZ)
   rw [dh,Br F.val Vq];exact F.Be z hz
  have VL:∀ z,F.A0 z=true→ f' z=f z:=by
   intro z hz;dsimp only [f'];rw [Eu]
   have aD:F.A0 (f z)=false:=by
    have h:=F.AB z
    change F.A0 (r (f z))=F.A0 z at h;rw [F.Av,hz] at h
    cases gW : F.A0 (f z) <;> rw [gW] at h <;> simp at h ⊢
   exact Es
    (fun h=>by rw [h,Rw] at aD;simp at aD)
    (fun h=>by rw [h,RP] at aD;simp at aD)
  have hvalC':∀ z,F.A0 z=true→ F.val (f' z)=F.val (r' z)*e (F.BM z) (F.Af z) :=by intro z hz;rw [VL z hz,J7 z hz];exact F.BI z hz
  have RE:=(Gb ▸ F.Ac).Nl
  let p:F.Aq→ Prop:=fun z=>z≠a∧z≠b
  have PN:∀ z,p (r' z)↔p z:=fun z=>by
   have h:=Dq r' XX Uv z
   dsimp only [p];tauto
  have ZX:∀ z,p (f' z)↔p z:=fun z=>by
   have h:=Dq f' cU cT z
   dsimp only [p];tauto
  have aN:∀ z∈Gy,p z:=by
   intro z hz
   have SJ:=F.Ac.1
   rw [Gb,L3,L3] at SJ
   exact ⟨fun h=>SJ.2.1 (h ▸ hz),fun h=>SJ.1 (Lf a (h ▸ hz))⟩
  let bdrySub:Li {z:F.Aq // p z}:=Gy.pmap (fun z hz=>⟨z,aN z hz⟩) (fun _ h=>h)
  have N9:bdrySub.map Sb=Gy:=by simp [bdrySub]
  refine
   {Aq:={z:F.Aq // p z}
    finiteDart:=@SD F.Aq p (fun z=>Cs (p z)) F.finiteDart
    reverse:=r'.subtypePerm PN
    A3:=f'.subtypePerm ZX
    Aa:=fun x=>Su (hi' x.val)
    Ay:=fun x h=>hn' x.val (cn Sb h)
    Bj:=hp'.restrict p PN ZX
    A0:=fun x=>F.A0 x.val
    Av:=fun x=>hrB' x.val
    AB:=fun x=>hvB' x.val
    BM:=fun x=>F.BM x.val
    AZ:=fun x=>hfacR' x.val
    AU:=fun x hx=>hfacB' x.val hx
    Af:=fun x=>F.Af x.val
    AV:=fun x hx=>by
     rw [Bm r' f' p PN ZX F.Af x];exact hbm' x.val hx x.property.2
    val:=fun x=>F.val x.val
    Be:=fun x hx=>hvalW' x.val hx
    BI:=fun x hx=>hvalC' x.val hx
    A4:=bdrySub
    Ac:=by
     let emb:{z // p z} ↪ F.Aq:=⟨Sb,Sy⟩
     have SJ:bdrySub.Nodup :=by have:=RE.1.1;rw [← N9] at this;exact LN _ this
     refine ⟨SJ,?_⟩
     intro x hx;apply Su
     have Yr:x.val∈Gy:=by rw [← N9];exact lf hx
     have WH:=Dc emb bdrySub x
     simp only [emb,N9,FE] at WH;exact (RE.1.2 x.val Yr).trans WH
    AE :=by simp only [bdrySub,lh,Gy,Lz,Jc];omega
    AD:=fun k hk=>by
     have hk':k < Gy.length:=by simpa [bdrySub] using hk
     have XR:k+2 < F.A4.length :=by simp only [Gy,Lz] at hk';omega
     have Pp:bdrySub[k].val=F.A4[k+2]'XR :=by simp [bdrySub,Gy,a4]
     rw [Pp,F.AD (k+2) XR];simp [a5]
    Am:=fun k hk=>by
     have XR:2*(k+1) < F.A4.length:=by omega
     have Pp:(bdrySub[2*k]'(by simp [bdrySub,Gy,Jc];omega)).val=F.A4[2*(k+1)]'XR :=by simp only [bdrySub,ll,Gy,af];congr 1;omega
     have hw:=F.Am (k+1) (by simp;exact hk)
     simpa only [Pp,Lu] using hw
    AW:=fun x hx=>by
     have HJ:x.val∉F.A4:=by
      rw [Gb,Lc,Lc];rintro (h1 | h2 | h3)
      ·exact x.property.2 h1
      ·exact x.property.1 h2
      ·exact hx (List.mem_pmap.mpr ⟨x.val,h3,rf⟩)
     have hpow:∀ t,(f' ^ t) x.val=(f ^ t) x.val:=fun t =>
      GS (f:=f) (g:=f') (l:=b :: a :: Gy)
       (Gb ▸ F.Ac) RE.2 (Gb ▸ HJ) t
     have hf_int:Du tag A7 f' F.A0 F.BM F.Af x.val:=by
      intro UH;obtain ⟨M1,r₀,ε₀,j₀,FB⟩:=F.AW x.val HJ UH;change mi f x.val=64 at M1
      refine ⟨?_,r₀,ε₀,j₀,?_⟩
      ·apply Ap f' x.val (by omega)
       ·rw [hpow,← M1,Ag]
       ·intro t Uk Yy heq
        rw [hpow] at heq
        exact A9 f x.val Uk (by omega) heq
      ·intro m;simpa only [hpow] using FB m
     exact hf_int.subtype tag A7 ZX }
def Aj.Qz (DD:∀ s,Ij (tag s)) (Dl:∀ s₁ s₂ j k u v,j≠k→ tag s₁ j=tag s₂ u→ tag s₁ k=tag s₂ v→ s₁=s₂) (HV:∀ s j,A7 s j≠1) {v:V} {a₁ a₂:A} {W:Li (V × A)} (F:Aj tag A7 e ((v,a₁) :: (v,a₂) :: W)) (DL:Ae F.reverse F.A3=1):Aj tag A7 e ((v,a₁*a₂) :: W):=by
 have Jc:F.A4.length=2*(W.length+2):=by simpa using F.AE
 let b₁:=F.A4[0]'(by omega)
 let b:=F.A4[1]'(by omega)
 let a:=F.A4[2]'(by omega)
 let w₂:=F.A4[3]'(by omega)
 let Gy:=F.A4.drop 4
 have Gb:F.A4=b₁ :: b :: a :: w₂ :: Gy:=by
  match h : F.A4 with
  | []=>rw [h] at Jc;simp at Jc
  | [_]=>rw [h] at Jc;simp at Jc;omega
  | [_,_]=>rw [h] at Jc;simp at Jc
  | [_,_,_]=>rw [h] at Jc;simp at Jc;omega
  | d0 :: d1 :: d2 :: d3 :: t=>simp [b₁,b,a,w₂,Gy,h]
 have hb₁B:F.A0 b₁=true:=by simpa [b₁] using F.AD 0 (by omega)
 have PO:F.A0 b=false:=by simpa [b] using F.AD 1 (by omega)
 have Ga:F.A0 a=true:=by simpa [a] using F.AD 2 (by omega)
 have hw₂W:F.A0 w₂=false:=by simpa [w₂] using F.AD 3 (by omega)
 have hab:a≠b:=fun h=>by rw [h,PO] at Ga;simp at Ga
 let r:=F.reverse
 let f:=F.A3
 have hconn':Ae r f=1:=DL
 have hnext_b₁b:f b₁=b:=F.Ac.step 0 (by omega)
 have FG:f b=a:=F.Ac.step 1 (by omega)
 have hnext_aw₂:f a=w₂:=F.Ac.step 2 (by omega)
 have Vf:F.BM b₁=v∧F.Af b₁=a₁ :=by have h:=F.Am 0 (by simp);simpa [b₁] using h
 have aF:F.BM a=v∧F.Af a=a₂ :=by have h:=F.Am 1 (by simp);simpa [a] using h
 have hfac_bb₁:F.BM b=F.BM b₁:=by
  have h1:=F.AU b₁ hb₁B
  change F.BM (r (f b₁))=F.BM b₁ at h1;rw [hnext_b₁b,F.AZ] at h1;exact h1
 have QR:F.BM a=F.BM b:=by rw [aF.1,hfac_bb₁,Vf.1]
 have QX:=F.Ac.1
 rw [Gb] at QX
 have hb₁_ne_a:b₁≠a :=by intro h;rw [L3] at QX;exact QX.1 (by simp [h])
 have hb₁_ne_b:b₁≠b:=fun h=>by rw [h,PO] at hb₁B;simp at hb₁B
 let hi:=F.Aa
 let hn:=F.Ay
 let r':=BX r a b
 let f':=Ev b w₂*f
 let u:=r a
 let v₁:=r b
 let vt:=r*f
 let vt₁:=r'*f
 let vt':=r'*f'
 have EJ:F.A0 a≠F.A0 b:=by rw [Ga,PO];decide
 have CW:F.A0 u=F.A0 b:=by dsimp [u];rw [F.Av,Ga,PO];rfl
 have Ci:F.A0 a=F.A0 v₁:=by dsimp [v₁];rw [F.Av,Ga,PO];rfl
 have HW:vt.SameCycle u b:=by
  have h:=Perm.sameCycle_apply_right.mpr (Ee vt b)
  change vt.SameCycle b (r (f b)) at h;rw [FG] at h;exact h.symm
 have hi':Iv r':=CA r hi a b
 have hn':∀ z,r' z≠z:=K4 r hn a b
 have hp₁:An r' f:=D5 r f hi hn F.A0 F.AB EJ CW Ci HW F.Bj
 have YZ:f.SameCycle b w₂:=by
  have h1:f.SameCycle b a:=by
   have h:=Perm.sameCycle_apply_right.mpr (Ee f b)
   rwa [FG] at h
  have h2:=Perm.sameCycle_apply_right.mpr h1
  rwa [hnext_aw₂] at h2
 have hp':An r' f':=hp₁.swap_right YZ
 have XX:r' a=b:=CI r hn hab
 have Uv:r' b=a:=by rw [← XX,hi']
 have cU:f' a=b :=by dsimp only [f'];rw [Eu,hnext_aw₂,El]
 have cT:f' b=a:=by
  dsimp only [f'];rw [Eu,FG]
  exact Es hab (fun h=>by rw [h,hw₂W] at Ga;simp at Ga)
 let label:F.Aq→ Bo × V:=fun d=>(F.A0 d,F.BM d)
 let flip:Bo × V→ Bo × V:=fun p=>(!p.1,p.2)
 have hlabel_r':∀ z,label (r' z)=flip (label z):=Dh r label flip (fun z=>by ext;exact F.Av z;exact F.AZ z)
   (by
     ext
     ·dsimp only [label,flip];rw [F.Av,Ga,PO];rfl
     ·dsimp only [label,flip];rw [F.AZ];exact QR)
 have hrB':∀ z,F.A0 (r' z)=!F.A0 z:=fun z=>cn Prod.fst (hlabel_r' z)
 have hfacR':∀ z,F.BM (r' z)=F.BM z:=fun z=>cn Prod.snd (hlabel_r' z)
 have E4₁:∀ z,F.A0 (vt₁ z)=F.A0 z:=GE r f hi F.A0 F.AB CW Ci
 have hvB':∀ z,F.A0 (vt' z)=F.A0 z:=D9 r' f F.A0 E4₁ (by rw [Uv,← hnext_aw₂];exact (E4₁ a).symm)
 have hvt₁_eq:vt₁=Ev u b*(Ev a v₁*vt):=Dg r f hi a b
 have Cf₁:∀ z,F.A0 z=true→ F.BM (vt₁ z)=F.BM z:=by
  intro z hz;rw [hvt₁_eq,Eu,Eu]
  have b7:F.BM a=F.BM v₁:=by dsimp [v₁];rw [F.AZ];exact QR
  have ac:F.A0 (Ev a v₁ (vt z))=true :=by rw [Br F.A0 Ci];exact (F.AB z).trans hz
  rw [Es (fun h=>by rw [h,CW,PO] at ac;simp at ac) (fun h=>by rw [h,PO] at ac;simp at ac),Br F.BM b7]
  exact F.AU z hz
 have SK₁:∀ z,F.A0 z=true→ Ai vt₁ F.Af z=1:=by
  by_cases YL:u=b
  ·have PP:r'=r:=OK r hi YL
   intro z hz;change Ai (r'*f) F.Af z=1;rw [PP];exact F.AV z hz
  ·have VD₁:a≠v₁:=fun h=>YL (by dsimp [u];rw [h];exact hi b)
   let vt_mid:=Ev a v₁*vt
   have hvt₁_black:∀ z,F.A0 z=true→ vt₁ z=vt_mid z:=by
    intro z hz;rw [hvt₁_eq,Eu]
    have ac:F.A0 (vt_mid z)=true :=by dsimp [vt_mid];rw [Eu,Br F.A0 Ci];exact (F.AB z).trans hz
    exact Es
     (fun h=>by rw [h,CW,PO] at ac;simp at ac)
     (fun h=>by rw [h,PO] at ac;simp at ac)
   have Tp:∀ z,F.A0 z=true→ Ai vt₁ F.Af z=Ai vt_mid F.Af z:=by
    intro z hz
    have hpow:∀ t,(vt₁ ^ t) z=(vt_mid ^ t) z:=by
     intro t;induction t with
     | zero=>rfl
     | succ t iht =>
      rw [po,Eu,po,Eu,iht]
      have eU:F.A0 ((vt_mid ^ t) z)=true:=by
        clear iht;induction t with
        | zero=>exact hz
        | succ m ihm =>
         rw [po,Eu];dsimp [vt_mid];rw [Eu,Br F.A0 Ci];exact (F.AB _).trans ihm
      exact hvt₁_black _ eU
    have hm:mi vt₁ z=mi vt_mid z:=by
     apply Ap _ _ (Az _ z)
     ·rw [hpow,Ag]
     ·intro t Uk ZT heq;rw [hpow] at heq
      exact A9 _ z Uk ZT heq
    unfold Ai Bd;congr 1
    apply Lx (by simp only [Ll];exact hm)
    intro i _ _;simp only [Lg,hpow]
   have Vs:∀ z w,F.A0 z=true→ (vt₁.SameCycle z w↔vt_mid.SameCycle z w):=by
    intro z w hz
    have hpow:∀ t,(vt₁ ^ t) z=(vt_mid ^ t) z:=by
     intro t;induction t with
     | zero=>rfl
     | succ t iht =>
      rw [po,Eu,po,Eu,iht]
      have eU:F.A0 ((vt_mid ^ t) z)=true:=by
        clear iht;induction t with
        | zero=>exact hz
        | succ m ihm =>
         rw [po,Eu];dsimp [vt_mid];rw [Eu,Br F.A0 Ci];exact (F.AB _).trans ihm
      exact hvt₁_black _ eU
    simp only [A2,hpow]
   have Z3:∀ z,F.A0 z=true→ ¬ vt.SameCycle z a→ ¬ vt.SameCycle z v₁→ Ai vt₁ F.Af z=1 :=by intro z hz Oq V4;rw [Tp z hz,H5 vt F.Af Oq V4];exact F.AV z hz
   by_cases Dk:vt.SameCycle a v₁
   ·
    have XN:A8 r'=A8 r:=Ib r a b
    have Vw:vt_mid.SameCycle u b:=(EK vt F.A0 F.AB a v₁ u b (by rw [CW,Ga,PO];decide) (by rw [← Ci,CW,Ga,PO];decide)).mpr HW
    have nc:A8 vt_mid=A8 vt+1:=by
     have h:=Dj vt VD₁ Dk
     simpa only [vt_mid,A8,cr] using h
    have nb:A8 vt₁=A8 vt_mid+1:=by
     have h:=Dj vt_mid YL Vw
     have heq:Ev u b*vt_mid=vt₁:=hvt₁_eq.symm
     rw [heq] at h;simpa only [A8,cr] using h
    have Zl:Ae r' f=2 :=by dsimp [An] at hp₁;have f5:=F.Bj;dsimp [An] at f5;change A8 r'+A8 f+A8 vt₁=Ft F.Aq+2*Ae r' f at hp₁;change A8 r+A8 f+A8 vt=Ft F.Aq+2*Ae r f at f5;omega
    have hj:A1 r f=CO (A1 r' f) u b:=D7 r f (Cd r f HW)
    have XL:¬ A1 r' f u b:=by
     intro Vc
     have:Ae r f=Ae r' f :=by simp only [Ae,hj,DO _ Vc]
     omega
    have TS:A1 r' f a b:=(show EP r' ≤ A1 r' f from lu)
      (XX ▸ Perm.sameCycle_apply_right.mpr (Ee r' a))
    have TI:A1 r' f v₁ u:=by
     have cI:r' u=v₁:=C1 r hn hab
     exact (A1 r' f).symm
      ((show EP r' ≤ A1 r' f from lu) (cI ▸ Perm.sameCycle_apply_right.mpr (Ee r' u)))
    have BJ:∀ d₁ d₂,A1 r' f d₁ b→ A1 r' f d₂ u→ ¬ vt₁.SameCycle d₁ d₂:=by
     intro d₁ d₂ h1 h2 My
     have hc:=Cd r' f My
     exact XL ((A1 r' f).trans ((A1 r' f).symm h2) ((A1 r' f).trans ((A1 r' f).symm hc) h1))
    have Dx:∀ d,F.A0 d=true→ vt.SameCycle d a→ vt₁.SameCycle d a∨vt₁.SameCycle d v₁:=by
     intro d hd GZ;rw [Vs d a hd,Vs d v₁ hd];by_contra hnot;push Nt at hnot
     have Ka:∀ t,(vt ^ t) d=(vt_mid ^ t) d:=by
      intro t;induction t with
      | zero=>rfl
      | succ t iht =>
        have MD:Ev a v₁*vt_mid=vt :=by dsimp [vt_mid];rw [← ml,Ea,oe]
        rw [po,Eu,iht]
        have BU:vt ((vt_mid ^ t) d)=Ev a v₁ ((vt_mid ^ (t+1)) d):=by
         conv_lhs=>rw [← MD,Eu]
         rw [← Eu vt_mid,← po]
        rw [BU];exact Es
         (fun he=>hnot.1 ((A2 vt_mid d a).mpr ⟨t+1,he⟩))
         (fun he=>hnot.2 ((A2 vt_mid d v₁).mpr ⟨t+1,he⟩))
     obtain ⟨t,ht⟩:=(A2 vt d a).mp GZ;rw [Ka t] at ht;exact hnot.1 ((A2 vt_mid d a).mpr ⟨t,ht⟩)
    have Xp:∀ d∈F.A4,A1 r' f d b:=F.Dz tag A7 e b (by rw [Gb];simp) r'
    have Q1₁:Ai vt₁ F.Af v₁=1:=by
     by_contra Ry
     let pB:F.Aq→ Prop:=fun d=>A1 r' f d u
     have QK:∀ d,pB (r' d)↔pB d:=fun d=>Ba r' f d u
     have Pm:∀ d,pB (f d)↔pB d:=fun d=>Bb r' f d u
     let SB:DF tag A7 :=
      {Aq:={d:F.Aq // pB d}
       finiteDart:=ir
       reverse:=r'.subtypePerm QK
       A3:=f.subtypePerm Pm
       Aa:=fun x=>Su (hi' x.val)
       Ay:=fun x h=>hn' x.val (cn Sb h)
       Bj:=hp₁.restrict pB QK Pm
       A0:=fun x=>F.A0 x.val
       Av:=fun x=>hrB' x.val
       AB:=fun x=>E4₁ x.val
       BM:=fun x=>F.BM x.val
       AZ:=fun x=>hfacR' x.val
       AU:=fun x hx=>Cf₁ x.val hx
       Af:=fun x=>F.Af x.val
       EM:=fun x=>by
        have UI:x.val∉F.A4:=fun hm =>
         XL ((A1 r' f).trans ((A1 r' f).symm x.property) (Xp x.val hm))
        exact (F.AW x.val UI).subtype tag A7 Pm }
     have XW:SB.reverse*SB.A3=vt₁.subtypePerm (fun d=>by rw [Eu];exact (QK (f d)).trans (Pm d)):=CL r' f pB QK Pm
     apply Gm tag A7 DD Dl HV (Ft SB.Aq)
      SB lr ⟨v₁,TI⟩ (Ci.symm.trans Ga)
     ·rw [Bm r' f pB QK Pm F.Af ⟨v₁,TI⟩];exact Ry
     ·intro x UH HT
      rw [Bm r' f pB QK Pm F.Af x]
      have hns':¬ vt₁.SameCycle x.val v₁:=fun h=>HT ((F8 r' f pB QK Pm x ⟨v₁,TI⟩).mpr h)
      by_cases GZ:vt.SameCycle x.val a
      ·rcases Dx x.val UH GZ with h1 | h2
       ·exact ab h1.symm (BJ a x.val TS x.property)
       ·exact ab h2 hns'
      ·exact Z3 x.val UH GZ (fun h=>GZ (h.trans Dk.symm))
    have Kd:Ai vt₁ F.Af a*Ai vt₁ F.Af v₁=1 :=by rw [Tp a Ga,Tp v₁ (Ci.symm.trans Ga),← Gq vt F.Af VD₁ Dk];exact F.AV a Ga
    have Jt₁:Ai vt₁ F.Af a=1:=by simpa [Q1₁] using Kd
    intro z hz
    by_cases KR:vt.SameCycle z a
    ·rcases Dx z hz KR with h1 | h2
     ·exact (Aw vt₁ F.Af h1).mp Jt₁
     ·exact (Aw vt₁ F.Af h2).mp Q1₁
    ·exact Z3 z hz KR (fun h=>KR (h.trans Dk.symm))
   ·
    have Jt₁:Ai vt₁ F.Af a=1 :=by rw [Tp a Ga,Gs vt F.Af Dk,F.AV a Ga,F.AV v₁ (Ci.symm.trans Ga),mo]
    intro z hz
    by_cases Ys:vt.SameCycle z a∨vt.SameCycle z v₁
    ·have dl:vt₁.SameCycle z a:=by
      rw [Vs z a hz]
      have hsc_av':vt_mid.SameCycle a v₁:=Jg vt Dk
      by_contra Oq
      have V4:¬ vt_mid.SameCycle z v₁:=fun h=>Oq (h.trans hsc_av'.symm)
      have Ka:∀ t,(vt ^ t) z=(vt_mid ^ t) z:=by
        intro t;induction t with
        | zero=>rfl
        | succ t iht =>
         have MD:Ev a v₁*vt_mid=vt :=by dsimp [vt_mid];rw [← ml,Ea,oe]
         rw [po,Eu,iht]
         have BU:vt ((vt_mid ^ t) z)=Ev a v₁ ((vt_mid ^ (t+1)) z):=by
          conv_lhs=>rw [← MD,Eu]
          rw [← Eu vt_mid,← po]
         rw [BU];exact Es
          (fun he=>Oq ((A2 vt_mid z a).mpr ⟨t+1,he⟩))
          (fun he=>V4 ((A2 vt_mid z v₁).mpr ⟨t+1,he⟩))
      rcases Ys with KR | WJ
      ·obtain ⟨t,ht⟩:=(A2 vt z a).mp KR
       rw [Ka t] at ht;exact Oq ((A2 vt_mid z a).mpr ⟨t,ht⟩)
      ·obtain ⟨t,ht⟩:=(A2 vt z v₁).mp WJ
       rw [Ka t] at ht;exact V4 ((A2 vt_mid z v₁).mpr ⟨t,ht⟩)
     exact (Aw vt₁ F.Af dl).mp Jt₁
    ·push Nt at Ys
     exact Z3 z hz Ys.1 Ys.2
 have hvt₁_b₁:vt₁ b₁=a:=by
  rw [hvt₁_eq,Eu,Eu]
  have Tz₁:vt b₁=v₁:=by change r (f b₁)=r b;rw [hnext_b₁b]
  rw [Tz₁,El];exact Es
   (fun h=>by rw [h,CW,PO] at Ga;simp at Ga)
   (fun h=>by rw [h,PO] at Ga;simp at Ga)
 have Vo:vt'=Ev a (vt₁ a)*vt₁:=by
  ext z;change r' (Ev b w₂ (f z))=Ev a (r' (f a)) (r' (f z));rw [← hnext_aw₂]
  have XE:=NO r' b (f a) (f z)
  rwa [Uv] at XE
 let corner':F.Aq→ A:=fun d=>if d=b₁ then a₁*a₂ else F.Af d
 have hfacB':∀ z,F.A0 z=true→ F.BM (vt' z)=F.BM z :=by intro z hz;rw [Vo,Eu,Br F.BM (Cf₁ a Ga).symm];exact Cf₁ z hz
 have hbm':∀ z,F.A0 z=true→ z≠a→ Ai vt' corner' z=1:=by
  have QM:=Jm vt₁ F.Af hb₁_ne_a hvt₁_b₁
  have Xa:(fun d=>if d=b₁ then F.Af b₁*F.Af a else F.Af d)=corner' :=by funext d;dsimp only [corner'];rw [Vf.2,aF.2]
  rw [Xa,← Vo] at QM;intro z hz KR
  by_cases My:vt₁.SameCycle z b₁
  ·have hsc':=QM.2.1 z KR My
   have h1:Ai vt' corner' b₁=1:=QM.1.trans (SK₁ b₁ hb₁B)
   exact (Aw vt' corner' hsc').mp h1
  ·rw [QM.2.2 z KR My]
   exact SK₁ z hz
 have Vp:F.val u=F.val b:=by
  have h:=F.Be b PO
  change F.val (r (f b))=F.val b at h;rw [FG] at h;exact h
 have hvalW':∀ z,F.A0 z=false→ F.val (vt' z)=F.val z:=by
  intro z hz;rw [Vo,Eu]
  have ex:F.A0 (vt₁ z)=false:=(E4₁ z).trans hz
  have hB_vt₁a:F.A0 (vt₁ a)=true:=(E4₁ a).trans Ga
  rw [Es (fun h=>by rw [h,Ga] at ex;simp at ex) (fun h=>by rw [h,hB_vt₁a] at ex;simp at ex)]
  rw [hvt₁_eq,Eu,Eu]
  have h6:F.A0 (vt z)=false:=(F.AB z).trans hz
  have ik:Ev a v₁ (vt z)=vt z:=Es
    (fun h=>by rw [h,Ga] at h6;simp at h6)
    (fun h=>by rw [h,← Ci,Ga] at h6;simp at h6)
  rw [ik,Br F.val Vp];exact F.Be z hz
 have J7:∀ z,F.A0 z=true→ z≠a→ F.val (r' z)=F.val (r z):=by
  intro z hz KR
  by_cases WJ:z=v₁
  ·by_cases hu:u=b
   ·change F.val (BX r a b z)=F.val (r z)
    rw [OK r hi hu]
   ·have cL:r' u=v₁:=C1 r hn hab
    have j6:r' v₁=u:=by rw [← cL,hi']
    rw [WJ,j6];dsimp [v₁];rw [hi];exact Vp
  ·have Uj:z≠b:=fun h=>by rw [h,PO] at hz;simp at hz
   have kS:r z≠a:=fun h=>by
    have h1:z=u:=by dsimp [u];rw [← h,hi]
    rw [h1,CW,PO] at hz;simp at hz
   have ZU:r z≠b:=fun h=>WJ (by dsimp [v₁];rw [← h,hi])
   rw [D1 r hi KR Uj kS ZU]
 have hvalC':∀ z,F.A0 z=true→ z≠a→ F.val (f' z)=F.val (r' z)*e (F.BM z) (corner' z):=by
  intro z hz KR;rw [J7 z hz KR]
  by_cases Uj₁:z=b₁
  ·subst Uj₁
   have cT₁:f' b₁=w₂ :=by dsimp only [f'];rw [Eu,hnext_b₁b,Ep]
   rw [cT₁];simp only [corner',↓rd,Vf.1,ma,← ml]
   have h1:=F.BI b₁ hb₁B
   change F.val (f b₁)=F.val (r b₁)*e (F.BM b₁) (F.Af b₁) at h1;rw [hnext_b₁b,Vf.1,Vf.2] at h1
   have h2:=F.BI a Ga
   change F.val (f a)=F.val (r a)*e (F.BM a) (F.Af a) at h2;rw [hnext_aw₂,aF.1,aF.2] at h2;rw [h2,show r a=u from rf,Vp,h1]
  ·have jr:f' z=f z:=by
    dsimp only [f'];rw [Eu];exact Es
     (fun h=>Uj₁ (f.injective (h.trans hnext_b₁b.symm)))
     (fun h=>KR (f.injective (h.trans hnext_aw₂.symm)))
   rw [jr];simp only [corner',ie Uj₁];exact F.BI z hz
 have W2:F.A4.rotate 1=b :: a :: (w₂ :: Gy ++ [b₁]) :=by rw [Gb];simp [LO]
 have RE:=(W2 ▸ F.Ac.rotate 1).Nl
 have Y9:(w₂ :: Gy ++ [b₁]).rotate (Gy.length+1)=b₁ :: w₂ :: Gy:=by
  have h:(w₂ :: Gy ++ [b₁]).rotate (w₂ :: Gy).length=[b₁] ++ (w₂ :: Gy):=Lq (w₂ :: Gy) [b₁]
  simpa [Ln] using h
 have UX:AI f' (b₁ :: w₂ :: Gy):=by
  rw [← Y9]
  have h1:=RE.1.rotate (Gy.length+1)
  change AI (Ev b (f a)*f) _ at h1
  rwa [hnext_aw₂] at h1
 let p:F.Aq→ Prop:=fun z=>z≠a∧z≠b
 have PN:∀ z,p (r' z)↔p z:=fun z=>by
  have h:=Dq r' XX Uv z;dsimp only [p];tauto
 have ZX:∀ z,p (f' z)↔p z:=fun z=>by
  have h:=Dq f' cU cT z;dsimp only [p];tauto
 let bdryList:Li F.Aq:=b₁ :: w₂ :: Gy
 have Pb:∀ z∈bdryList,p z:=by
  intro z hz;simp only [bdryList,Lc] at hz
  have SJ:=QX
  rw [L3,L3,L3] at SJ
  rcases hz with rfl | rfl | K7
  ·exact ⟨hb₁_ne_a,hb₁_ne_b⟩
  ·exact ⟨fun h=>by rw [h,Ga] at hw₂W;simp at hw₂W,fun h=>SJ.2.1 (by simp [h])⟩
  ·exact ⟨fun h=>SJ.2.2.1 (by subst h;simp [K7]),fun h=>SJ.2.1 (by subst h;simp [K7])⟩
 let bdrySub:Li {z:F.Aq // p z}:=bdryList.pmap (fun z hz=>⟨z,Pb z hz⟩) (fun _ h=>h)
 have N9:bdrySub.map Sb=bdryList:=by simp [bdrySub]
 refine
  {Aq:={z:F.Aq // p z}
   finiteDart:=@SD F.Aq p (fun z=>Cs (p z)) F.finiteDart
   reverse:=r'.subtypePerm PN
   A3:=f'.subtypePerm ZX
   Aa:=fun x=>Su (hi' x.val)
   Ay:=fun x h=>hn' x.val (cn Sb h)
   Bj:=hp'.restrict p PN ZX
   A0:=fun x=>F.A0 x.val
   Av:=fun x=>hrB' x.val
   AB:=fun x=>hvB' x.val
   BM:=fun x=>F.BM x.val
   AZ:=fun x=>hfacR' x.val
   AU:=fun x hx=>hfacB' x.val hx
   Af:=fun x=>corner' x.val
   AV:=fun x hx=>by
    rw [Bm r' f' p PN ZX corner' x];exact hbm' x.val hx x.property.1
   val:=fun x=>F.val x.val
   Be:=fun x hx=>hvalW' x.val hx
   BI:=fun x hx=>hvalC' x.val hx x.property.1
   A4:=bdrySub
   Ac:=by
    let emb:{z // p z} ↪ F.Aq:=⟨Sb,Sy⟩
    have SJ:bdrySub.Nodup:=by
     have h1:bdryList.Nodup:=UX.1
     rw [← N9] at h1;exact LN _ h1
    refine ⟨SJ,?_⟩
    intro x hx;apply Su
    have Yr:x.val∈bdryList:=by rw [← N9];exact lf hx
    have WH:=Dc emb bdrySub x
    simp only [emb,N9,FE] at WH;exact (UX.2 x.val Yr).trans WH
   AE :=by simp only [bdrySub,lh,bdryList,Ln,Gy,Lz,Jc];omega
   AD:=fun k hk=>by
    have hk':k < bdryList.length:=by simpa [bdrySub] using hk
    have Pp:bdrySub[k].val=bdryList[k]'hk':=by simp [bdrySub]
    rw [Pp]
    cases k with
    | zero=>simpa [bdryList] using hb₁B
    | succ k =>
     cases k with
     | zero=>simpa [bdryList] using hw₂W
     | succ k =>
      have k1:k+4 < F.A4.length :=by simp only [bdryList,Ln,Gy,Lz] at hk';omega
      have ga:bdryList[k+2]'hk'=F.A4[k+4]'k1 :=by simp [bdryList,Gy,a4]
      rw [ga,F.AD (k+4) k1]
      have O1:(k+4) % 2=(k+1+1) % 2:=by omega
      rw [O1]
   Am:=fun k hk=>by
    cases k with
    | zero =>
     have Pp:(bdrySub[0]'(by simp [bdrySub,bdryList])).val=b₁ :=by simp [bdrySub,bdryList]
     simp only [Nat.mul_zero,lz];rw [Pp]
     exact ⟨Vf.1,by simp [corner']⟩
    | succ k =>
     have hk':k < W.length:=by simp at hk;exact hk
     have b0:k+2<((v,a₁) :: (v,a₂) :: W).length:=by simp;omega
     have Zp:2*(k+2) < F.A4.length:=by omega
     have Pp:(bdrySub[2*(k+1)]'(by simp [bdrySub,bdryList,Gy,Jc];omega)).val=F.A4[2*(k+2)]'Zp:=by
      simp only [bdrySub,ll,bdryList,Gy]
      have J9:2*(k+1)=(2*k)+2:=by omega
      simp only [J9,Lu,af];congr 1;omega
     have YU₁:F.A4[2*(k+2)]'Zp≠b₁:=by
      intro h
      have SJ:=F.Ac.1
      have:=(lN SJ).mp h
      omega
     have hw:=F.Am (k+2) b0
     simp only [Lu] at hw ⊢;rw [Pp]
     exact ⟨hw.1,by simp only [corner',ie YU₁];exact hw.2⟩
   AW:=fun x hx=>by
    have HJ:x.val∉F.A4:=by
     rw [Gb,Lc,Lc,Lc,Lc];rintro (h1 | h2 | h3 | h4 | h5)
     ·exact hx (List.mem_pmap.mpr ⟨x.val,by simp [bdryList,h1],rf⟩)
     ·exact x.property.2 h2
     ·exact x.property.1 h3
     ·exact hx (List.mem_pmap.mpr ⟨x.val,by simp [bdryList,h4],rf⟩)
     ·exact hx (List.mem_pmap.mpr ⟨x.val,by simp [bdryList,h5],rf⟩)
    have Xj:x.val∉b :: a :: (w₂ :: Gy ++ [b₁]) :=by rw [← W2,L0];exact HJ
    have hpow:∀ t,(f' ^ t) x.val=(f ^ t) x.val:=fun t =>
     GS (f:=f) (g:=f') (l:=b :: a :: (w₂ :: Gy ++ [b₁]))
      (W2 ▸ F.Ac.rotate 1) (by
        have h2:=RE.2
        intro z hz;change (Ev b w₂*f) z=f z
        rw [← hnext_aw₂];exact h2 z hz) Xj t
    have hf_int:Du tag A7 f' F.A0 F.BM corner' x.val:=by
     intro UH;obtain ⟨M1,r₀,ε₀,j₀,FB⟩:=F.AW x.val HJ UH;change mi f x.val=64 at M1
     refine ⟨?_,r₀,ε₀,j₀,?_⟩
     ·apply Ap f' x.val (by omega)
      ·rw [hpow,← M1,Ag]
      ·intro t Uk Yy heq
       rw [hpow] at heq
       exact A9 f x.val Uk (by omega) heq
     ·intro m
      have hm:=FB m
      have YU₁:(f ^ (2*m.val)) x.val≠b₁:=by
        intro h
        have dy:(f ^ (2*m.val)) x.val∉F.A4:=by
         have:=HJ
         clear hm h;induction (2*m.val) with
         | zero=>exact this
         | succ t iht =>
          rw [po,Eu];exact (F.Ac.not_mem_iff _).mpr iht
        exact dy (h.symm ▸ (by rw [Gb];simp))
      simpa only [hpow,corner',ie YU₁] using hm
    exact hf_int.subtype tag A7 ZX }
def Aj.Yp (DD:∀ s,Ij (tag s)) (Dl:∀ s₁ s₂ j k u v,j≠k→ tag s₁ j=tag s₂ u→ tag s₁ k=tag s₂ v→ s₁=s₂) (HV:∀ s j,A7 s j≠1) {v:V} {a₁ a₂:A} {W:Li (V × A)} (F_in:Aj tag A7 e ((v,a₁) :: (v,a₂) :: W)):Aj tag A7 e ((v,a₁*a₂) :: W):=by
 have gJ:F_in.A4.length=2*(W.length+2):=by simpa using F_in.AE
 let b_seed:=F_in.A4[0]'(by omega)
 let pC:F_in.Aq→ Prop:=fun d=>A1 F_in.reverse F_in.A3 d b_seed
 have j7:∀ d,pC (F_in.reverse d)↔pC d:=fun d=>Ba F_in.reverse F_in.A3 d b_seed
 have j8:∀ d,pC (F_in.A3 d)↔pC d:=fun d=>Bb F_in.reverse F_in.A3 d b_seed
 let F:=F_in.restrict pC j7 j8
  (F_in.Dz tag A7 e b_seed (lE _) F_in.reverse)
 exact F.Qz tag A7 e DD Dl HV
  (K1 F_in.reverse F_in.A3 b_seed)
def Aj.Yo {v:V} {W₁ W₂:Li (V × A)} (F:Aj tag A7 e (W₁ ++ (v,1) :: W₂)):Aj tag A7 e (W₁ ++ W₂):=by
 have h1:(W₁ ++ (v,1) :: W₂).rotate W₁.length=(v,1) :: (W₂ ++ W₁) :=by rw [Lq];rfl
 have h2:(W₂ ++ W₁).rotate W₂.length=W₁ ++ W₂:=Lq W₂ W₁
 have F1:Aj tag A7 e ((v,1) :: (W₂ ++ W₁)):=h1 ▸ F.rotate tag A7 e W₁.length
 have F2:Aj tag A7 e (W₂ ++ W₁):=F1.bl tag A7 e
 exact h2 ▸ F2.rotate tag A7 e W₂.length
def Aj.Ww (DD:∀ s,Ij (tag s)) (Dl:∀ s₁ s₂ j k u v,j≠k→ tag s₁ j=tag s₂ u→ tag s₁ k=tag s₂ v→ s₁=s₂) (HV:∀ s j,A7 s j≠1) {v:V} {a₁ a₂:A} {W₁ W₂:Li (V × A)} (F:Aj tag A7 e (W₁ ++ (v,a₁) :: (v,a₂) :: W₂)):Aj tag A7 e (W₁ ++ (v,a₁*a₂) :: W₂):=by
 have h1:(W₁ ++ (v,a₁) :: (v,a₂) :: W₂).rotate W₁.length=(v,a₁) :: (v,a₂) :: (W₂ ++ W₁) :=by rw [Lq];rfl
 have h2:(((v,a₁*a₂) :: W₂) ++ W₁).rotate (W₂.length+1)=W₁ ++ (v,a₁*a₂) :: W₂ :=by simpa [Ln] using Lq ((v,a₁*a₂) :: W₂) W₁
 have F1:Aj tag A7 e ((v,a₁) :: (v,a₂) :: (W₂ ++ W₁)):=h1 ▸ F.rotate tag A7 e W₁.length
 have F2:Aj tag A7 e (((v,a₁*a₂) :: W₂) ++ W₁):=F1.Yp tag A7 e DD Dl HV
 exact h2 ▸ F2.rotate tag A7 e (W₂.length+1)
end FillingFolds
section ReducedWordsAndInjectivity
variable {A V R:Type} [Gr A]
 (tag:R→ Fi 32→ V) (A7:R→ Fi 32→ A)
def EB (W:Li (V × A)):Prop:=(∀ p∈W,p.2≠1)∧W.IsChain (fun p q=>p.1≠q.1)
lemma J1 {W:Li (V × A)} (h:¬ W.IsChain (fun p q=>p.1≠q.1)):∃ W₁ W₂ v a₁ a₂,W=W₁ ++ (v,a₁) :: (v,a₂) :: W₂:=by
 induction W with
 | nil=>exact ab ax h
 | cons p t ih =>
  cases t with
  | nil=>exact ab (lC p) h
  | cons q t' =>
   rw [LR] at h
   by_cases hpq:p.1=q.1
   ·exact ⟨[],t',p.1,p.2,q.2,by rcases p with ⟨v,a₁⟩;rcases q with ⟨v',a₂⟩;dsimp at hpq;subst hpq;rfl⟩
   ·have hnot:¬ (q :: t').IsChain (fun x y=>x.1≠y.1):=fun hc=>h ⟨hpq,hc⟩
    obtain ⟨W₁,W₂,v,a₁,a₂,heq⟩:=ih hnot
    exact ⟨p :: W₁,W₂,v,a₁,a₂,by rw [heq];rfl⟩
lemma Jr {Q:Type} [Gr Q] {e:V→ A →* Q} (DD:∀ s,Ij (tag s)) (Dl:∀ s₁ s₂ j k u v,j≠k→ tag s₁ j=tag s₂ u→ tag s₁ k=tag s₂ v→ s₁=s₂) (HV:∀ s j,A7 s j≠1):∀ (n:ℕ) (W:Li (V × A)),W.length ≤ n→ No (Aj tag A7 e W)→ ∃ W',EB W'∧Bl W'=Bl W∧No (Aj tag A7 e W'):=by
 intro n
 induction n using sg with
 | h n ih =>
  intro W hlen ⟨F⟩
  by_cases h1:∃ p∈W,p.2=1
  ·obtain ⟨⟨v,a⟩,Ek,eR⟩:=h1
   dsimp at eR;subst eR;obtain ⟨W₁,W₂,rfl⟩:=LW Ek
   have hF':Aj tag A7 e (W₁ ++ W₂):=F.Yo tag A7 e
   have hlen':(W₁ ++ W₂).length < n:=by simp at hlen ⊢;omega
   obtain ⟨W',Gz,heval,W8⟩:=ih (W₁ ++ W₂).length hlen' (W₁ ++ W₂) lr ⟨hF'⟩
   refine ⟨W',Gz,?_,W8⟩
   rw [heval,CK,CK,Ez,mn,oe]
  ·push Nt at h1
   by_cases hc:W.IsChain (fun p q=>p.1≠q.1)
   ·exact ⟨W,⟨h1,hc⟩,rf,⟨F⟩⟩
   ·obtain ⟨W₁,W₂,v,a₁,a₂,rfl⟩:=J1 hc
    have hF':Aj tag A7 e (W₁ ++ (v,a₁*a₂) :: W₂):=F.Ww tag A7 e DD Dl HV
    have hlen':(W₁ ++ (v,a₁*a₂) :: W₂).length < n:=by simp at hlen ⊢;omega
    obtain ⟨W',Gz,heval,W8⟩:=ih (W₁ ++ (v,a₁*a₂) :: W₂).length hlen' (W₁ ++ (v,a₁*a₂) :: W₂) lr ⟨hF'⟩
    refine ⟨W',Gz,?_,W8⟩
    rw [heval,CK,CK,Ez,Ez,Ez,ma,ml]
lemma Pu {W₁ W₂:Li (V × A)} (h1:EB W₁) (h2:EB W₂) (heq:Bl W₁=Bl W₂):W₁=W₂:=by
 let toWord:(W:Li (V × A))→ EB W→ MC (fun _:V=>A) :=
  fun W hW =>
   {toList:=W.map fun p=>⟨p.1,p.2⟩
    ne_one:=fun l hl=>by
     obtain ⟨p,hp,rfl⟩:=Lm.mp hl;exact hW.1 p hp
    chain_ne:=List.isChain_map_of_isChain (fun p:V × A=>(⟨p.1,p.2⟩:Σ _:V,A))
     (fun _ _ h=>h) hW.2 }
 have GQ:∀ W hW,(toWord W hW).prod=Bl W:=fun W hW=>by
  unfold Monoid.CoprodI.Word.prod Bl;simp [toWord,la,cf]
 have fr:toWord W₁ h1=toWord W₂ h2:=MC.equiv.symm.injective (by
   change (toWord W₁ h1).prod=(toWord W₂ h2).prod
   rw [GQ W₁ h1,GQ W₂ h2,heq])
 have ZB:(W₁.map fun p=>(⟨p.1,p.2⟩:Σ _:V,A))=(W₂.map fun p=>(⟨p.1,p.2⟩:Σ _:V,A)):=cn Monoid.CoprodI.Word.toList fr
 have hinj:Ij (fun p:V × A=>(⟨p.1,p.2⟩:Σ _:V,A)):=by
  rintro ⟨v₁,a₁⟩ ⟨v₂,a₂⟩ h
  cases h;rfl
 exact List.map_injective_iff.mpr hinj ZB
lemma Ir {x:Kf V A} (hx:x∈BQ tag A7):∃ W:Li (V × A),Bl W=x∧No (Aj tag A7 (BE tag A7) W):=by
 let P:Kf V A→ Prop:=fun y =>
  ∃ W:Li (V × A),Bl W=y∧No (Aj tag A7 (BE tag A7) W)
 have VB:∀ g y,P y→ P (g*y*g⁻¹):=by
  intro g
  induction g using Mp with
  | one=>intro y hy;simpa using hy
  | of v a =>
   intro y ⟨W,hW,⟨F⟩⟩
   refine ⟨((v,a) :: W) ++ [(v,a⁻¹)],?_,⟨F.conjugate tag A7 (BE tag A7) v a⟩⟩
   rw [CK,Ez,hW];simp [Bl,ml]
  | mul g₁ g₂ ih₁ ih₂ =>
   intro y hy
   have h:=ih₁ (g₂*y*g₂⁻¹) (ih₂ y hy)
   simpa [ml,m5] using h
 let H:Sg (Kf V A) :=
  {carrier:={y | P y∧P y⁻¹}
   one_mem':=⟨⟨[],rf,⟨Aj.empty tag A7 (BE tag A7)⟩⟩,⟨[],by simp [Bl],⟨Aj.empty tag A7 (BE tag A7)⟩⟩⟩
   mul_mem':=fun ⟨⟨W₁,h₁,⟨F₁⟩⟩,⟨W₁',h₁',⟨F₁'⟩⟩⟩ ⟨⟨W₂,h₂,⟨F₂⟩⟩,⟨W₂',h₂',⟨F₂'⟩⟩⟩ =>
    ⟨⟨W₁ ++ W₂,by rw [CK,h₁,h₂],⟨F₁.append tag A7 (BE tag A7) F₂⟩⟩,⟨W₂' ++ W₁',by rw [CK,h₂',h₁',m5],⟨F₂'.append tag A7 (BE tag A7) F₁'⟩⟩⟩
   inv_mem':=fun ⟨h1,h2⟩=>⟨h2,by simpa [inv_inv] using h1⟩ }
 have i6:H.Normal :=
  {conj_mem:=fun y ⟨h1,h2⟩ g =>
    ⟨VB g y h1,by
      have:=VB g y⁻¹ h2
      simpa [m5,ml] using this⟩ }
 have hle:BQ tag A7 ≤ H:=by
  unfold BQ;apply Subgroup.normalClosure_le_normal;rintro _ ⟨r,rfl⟩
  refine ⟨⟨Hp tag A7 r,rf,?_⟩,?_⟩
  ·rw [← Kt tag A7 r]
   exact ⟨Aj.UR tag A7 (BE tag A7) (M5 tag A7) r true⟩
  ·have ZP:=Aj.UR tag A7 (BE tag A7)
    (M5 tag A7) r false
   have b2:(Bl (Hp tag A7 r))⁻¹=Mo (M:=fun _:V=>A) (i:=tag r 0) (A7 r 0)*Bl (Cp tag A7 r false)*(Mo (M:=fun _:V=>A) (i:=tag r 0) (A7 r 0))⁻¹ :=by rw [FM];group
   rw [b2];exact VB _ _ ⟨Cp tag A7 r false,rf,⟨ZP⟩⟩
 exact (hle hx).1
lemma HL (DD:∀ s,Ij (tag s)) (Dl:∀ s₁ s₂ j k u v,j≠k→ tag s₁ j=tag s₂ u→ tag s₁ k=tag s₂ v→ s₁=s₂) (HV:∀ s j,A7 s j≠1) {W:Li (V × A)} (Gz:EB W) (Ek:Bl W∈BQ tag A7):No (Aj tag A7 (BE tag A7) W):=by
 obtain ⟨W_raw,aP,Yb⟩:=Ir tag A7 Ek;obtain ⟨W',hred',heq',hfill'⟩:=Jr tag A7 DD Dl HV W_raw.length W_raw lr Yb
 have gn:W'=W:=Pu hred' Gz (heq'.trans aP)
 exact gn ▸ hfill'
lemma PE (DD:∀ s,Ij (tag s)) (Dl:∀ s₁ s₂ j k u v,j≠k→ tag s₁ j=tag s₂ u→ tag s₁ k=tag s₂ v→ s₁=s₂) (HV:∀ s j,A7 s j≠1) (v:V):Ij (BE tag A7 v):=by
 rw [injective_iff_map_eq_one];intro a ha;by_contra eR
 have Ek:Bl [(v,a)]∈BQ tag A7:=by
  have h1:Bl [(v,a)]=Mo (M:=fun _:V=>A) (i:=v) a :=by simp [Bl]
  rw [h1];exact (QG _).mp ha
 have Gz:EB [(v,a)]:=⟨fun p hp=>by simp at hp;rw [hp];exact eR,lC _⟩
 obtain ⟨F⟩:=HL tag A7 DD Dl HV Gz Ek;obtain ⟨F',_,hbound⟩:=Ig tag A7 (BE tag A7)
  DD Dl HV (by simp) Gz.1 (Ft F.Aq) F lr
 simp only [List.length_singleton] at hbound;omega
end ReducedWordsAndInjectivity
end Cz
namespace Cz
open Equiv Monoid SimpleGraph OAI.A5 OAI.A5.AA OAI.A5.BD
open scoped BigOperators Classical
section CochainToHyperbolic
lemma IY {G:Type} [Gr G] {S:Se G} (hS:S.Finite) (DL:(Si S).Connected) {B:ℕ} (hB:F7 (Gg (Si S) DL) B):WordHyperbolic G:=by
 refine ⟨S,hS,DL,10000*(B+1),?_⟩
 intro x y z p q r hp hq hr
 let M:=Gg (Si S) DL
 let HU:C6 M:=GW (Si S) DL
 have CV:=Path.FP HU hB
  (p:=FD (Si S) DL p)
  (q:=FD (Si S) DL q)
  (s:=FD (Si S) DL r.reverse)
  hp hq (by change r.reverse.length=(Si S).dist x z;rw [Sv,Sp];exact hr)
 have TO:∀ w,(FD (Si S) DL r.reverse).Mem w↔w∈r.support :=by intro w;rw [Dd,sG,Lv]
 refine ⟨?_,?_,?_⟩
 ·intro a ha
  have ha':(FD (Si S) DL p).Mem a:=(Dd _ _ p).mpr ha
  obtain ⟨b,hb,hd⟩:=CV.1 a ha'
  rcases hb with iN | eO
  ·exact ⟨b,On ((Dd _ _ q).mp iN),hd⟩
  ·exact ⟨b,Oi ((TO b).mp eO),hd⟩
 ·intro a ha
  have ha':(FD (Si S) DL q).Mem a:=(Dd _ _ q).mpr ha
  obtain ⟨b,hb,hd⟩:=CV.2.1 a ha'
  rcases hb with eO | Yu
  ·exact ⟨b,On ((TO b).mp eO),hd⟩
  ·exact ⟨b,Oi ((Dd _ _ p).mp Yu),hd⟩
 ·intro a ha
  have ha':(FD (Si S) DL r.reverse).Mem a:=(TO a).mpr ha
  obtain ⟨b,hb,hd⟩:=CV.2.2 a ha'
  rcases hb with Yu | iN
  ·exact ⟨b,On ((Dd _ _ p).mp Yu),hd⟩
  ·exact ⟨b,Oi ((Dd _ _ q).mp iN),hd⟩
lemma Qh:Gu PUnit.{1}:=by
 apply FU.M4
 have DL:(Si (∅:Se PUnit.{1})).Connected :=
  S9 fun a b=>by
   have hab:a=b:=Ss a b
   subst hab;exact ⟨Walk.nil⟩
 refine ⟨∅,Set.finite_empty,DL,0,?_⟩
 intro x y z p q r _ _ _
 refine ⟨?_,?_,?_⟩
 ·intro a _;exact ⟨y,On (sW q),by rw [Ss a y,Sd]⟩
 ·intro a _;exact ⟨z,On (sW r),by rw [Ss a z,Sd]⟩
 ·intro a _;exact ⟨x,On (sW p),by rw [Ss a x,Sd]⟩
lemma NF {G:Type} [Gr G] (S:Se G) (g a b:G) (h:(Si S).Adj a b):(Si S).Adj (g*a) (g*b):=by
 rw [FU.adj_iff] at h ⊢
 refine ⟨fun heq=>h.1 (mh heq),?_⟩
 rcases h.2 with h1 | h1
 ·left;convert h1 using 1;group
 ·right;convert h1 using 1;group
lemma FR {G:Type} [Gr G] (S:Se G) (g a b:G) (h:(Si S).Reachable a b):(Si S).Reachable (g*a) (g*b):=by
 obtain ⟨w⟩:=h
 induction w with
 | nil=>exact Sa _
 | @cons u v w Ju _ ih =>
  exact (S8 (NF S g u v Ju)).trans ih
lemma GN {G:Type} [Gr G] {S:Se G} (N8:Sr S=⊤):(Si S).Connected:=by
 have h1:∀ g:G,(Si S).Reachable 1 g:=by
  intro g
  have hg:g∈Sr S:=by rw [N8];trivial
  induction hg using Sc with
  | mem x hx =>
   by_cases jT:x=1
   ·subst jT;exact Sa 1
   ·apply S8
    rw [FU.adj_iff]
    exact ⟨fun h=>jT h.symm,On (by simpa using hx)⟩
  | one=>exact Sa 1
  | mul x y _ _ ihx ihy =>
   have hy':=FR S x 1 y ihy
   rw [mo] at hy';exact ihx.trans hy'
  | inv x _ ihx =>
   have hinv:=FR S x⁻¹ 1 x ihx
   rw [mo,iv] at hinv;exact hinv.symm
 exact S9 fun a b=>(h1 a).symm.trans (h1 b)
end CochainToHyperbolic
section WordPathHelpers
variable {A ι:Type} [Gr A] (P:Go A ι)
def MH (x₀:A) {a b:A} (p:Path (AS P) a b):Path (AS P) (x₀*a) (x₀*b) where
 length:=p.length
 Ah k:=x₀*p.Ah k
 zero:=by rw [p.zero]
 Hv k hk:=by rw [p.Hv k hk]
 step k hk:=by
  rw [DA]
  have hm:(x₀*p.Ah k)⁻¹*(x₀*p.Ah (k+1))=(p.Ah k)⁻¹*p.Ah (k+1):=by group
  rw [hm]
  exact p.step k hk
@[simp] theorem transPath_length (x₀:A) {a b:A} (p:Path (AS P) a b) :
 (MH P x₀ p).length=p.length:=rf
lemma Kq (x₀:A) {a b:A} (p:Path (AS P) a b) (F:A→ A→ ℤ):(MH P x₀ p).integral F=p.integral (fun x y=>F (x₀*x) (x₀*y)):=rf
def EN:(l:Li A)→ Path (AS P) 1 l.prod
 | []=>Path.nil 1
 | a :: l =>
  (B8 P 1 a).append
   ((MH P a (EN l)).Cx (mo a) Lr.symm)
lemma O2 (l:Li A):(EN P l).length=(l.map P.wordLength).sum:=by
 induction l with
 | nil=>rfl
 | cons a l ih =>
  change (B8 P 1 a).length+(EN P l).length=P.wordLength a+(l.map P.wordLength).sum;rw [DP,i0,oe,ih]
lemma MW (l:Li A) (F:A→ A→ ℤ):(EN P l).integral F=∑ k:Fi l.length,(B8 P 1 l[k.val]).integral (fun x y=>F ((l.take k.val).prod*x) ((l.take k.val).prod*y)):=by
 induction l generalizing F with
 | nil =>
  change (Path.nil (M:=AS P) 1).integral F=0;exact Path.Ns 1 F
 | cons a l ih =>
  change ((B8 P 1 a).append ((MH P a (EN P l)).Cx _ _)).integral F=_;rw [Path.C2,Path.castEnds_integral,Kq,ih];simp only [Ln,Fc];congr 1
  ·simp only [Fz,LV,List.prod_nil,oe]
   rfl
  ·apply su rf
   intro k _;simp only [fu,Lk,Lr,ml,Lu]
def TH {Q:Type} {M_Q:BD.Metric Q} (φ:A→ Q) (hφ:∀ x y,M_Q.dist (φ x) (φ y)≤(AS P).dist x y) {a b:A} (p:Path (AS P) a b):Path M_Q (φ a) (φ b) where
 length:=p.length
 Ah k:=φ (p.Ah k)
 zero:=by rw [p.zero]
 Hv k hk:=by rw [p.Hv k hk]
 step k hk:=(hφ _ _).trans (p.step k hk)
@[simp] theorem liftPath_length {Q:Type} {M_Q:BD.Metric Q} (φ:A→ Q)
 (hφ:∀ x y,M_Q.dist (φ x) (φ y)≤(AS P).dist x y)
 {a b:A} (p:Path (AS P) a b) :
 (TH P φ hφ p).length=p.length:=rf
lemma Rh {Q:Type} {M_Q:BD.Metric Q} (φ:A→ Q) (hφ:∀ x y,M_Q.dist (φ x) (φ y)≤(AS P).dist x y) {a b:A} (p:Path (AS P) a b) (ω:Q→ Q→ ℤ):(TH P φ hφ p).integral ω=p.integral (fun x y=>ω (φ x) (φ y)):=rf
lemma Nw (a:A):P.wordLength a=0↔a=1:=by
 constructor
 ·intro h
  obtain ⟨l,hl,GQ⟩:=(P.wordLength_le_iff a).mp h.le
  cases l with
  | nil=>exact GQ.symm
  | cons _ _=>simp at hl
 ·rintro rfl
  have h0:P.wordLength 1≤0:=(P.wordLength_le_iff 1).mpr ⟨[],lr,rf⟩
  omega
lemma M7 {a:A} (ha:a≠1):1 ≤ P.wordLength a:=by
 by_contra LE
 exact ha ((Nw P a).mp (by omega))
lemma R6 (a:A):P.wordLength a⁻¹=P.wordLength a:=by
 have h:=(AS P).symm 1 a
 simpa [DA] using h.symm
end WordPathHelpers
section QuotCochainBound
variable {A V R:Type} [Gr A] [Fn V] [Fn R]
 (tag:R→ Fi 32→ V) (A7:R→ Fi 32→ A)
structure XA {n:ℕ} (P:Go A (Fi n)) (V:Type) where
 v:V
 a:A
 HP:Path (AS P) 1 a
def BB {n:ℕ} {P:Go A (Fi n)} (L:Li (XA P V)):Li (V × A) :=
 L.map fun s=>(s.v,s.a)
def BW {n:ℕ} {P:Go A (Fi n)} (L:Li (XA P V)):ℕ :=
 (L.map fun s=>s.HP.length).sum
def Bq (W:Li (V × A)):Cv tag A7:=(W.map fun p=>BE tag A7 p.1 p.2).prod
lemma Rq (W:Li (V × A)):Bq tag A7 W=Qn (BQ tag A7) (Bl W) :=by unfold Bq Bl;rw [m9,la];rfl
lemma Jz:Bq tag A7 []=1:=rf
lemma GK (p:V × A) (W:Li (V × A)):Bq tag A7 (p :: W)=BE tag A7 p.1 p.2*Bq tag A7 W:=rf
lemma Kv (W₁ W₂:Li (V × A)):Bq tag A7 (W₁ ++ W₂)=Bq tag A7 W₁*Bq tag A7 W₂ :=by simp only [Bq,La,ld]
def Bx {n:ℕ} {P:Go A (Fi n)}
  (ω:Cv tag A7→ Cv tag A7→ ℤ) :
  Cv tag A7→ Li (XA P V)→ ℤ
 | _,[]=>0
 | x,s :: L =>
   s.HP.integral (fun a₁ a₂=>ω (x*BE tag A7 s.v a₁) (x*BE tag A7 s.v a₂)) +
   Bx ω (x*BE tag A7 s.v s.a) L
private lemma JH {M:Type} [AC M] (l:Li M):l.sum=∑ k:Fi l.length,l[k.val]:=by
 induction l with
 | nil=>simp
 | cons a l ih =>
  simp only [Ln,L1,Fc,Fz,fu,lz,Lu,ih]
lemma Ha {n:ℕ} {P:Go A (Fi n)} (ω:Cv tag A7→ Cv tag A7→ ℤ) (x:Cv tag A7) (L₁ L₂:Li (XA P V)):Bx tag A7 ω x (L₁ ++ L₂)=Bx tag A7 ω x L₁+Bx tag A7 ω (x*Bq tag A7 (BB L₁)) L₂:=by
 induction L₁ generalizing x with
 | nil=>simp [Bx,BB,Bq]
 | cons s L₁ ih =>
  rw [List.cons_append,Bx,Bx,ih,show BB (s :: L₁)=(s.v,s.a) :: BB L₁ from rf,GK,← ml,add_assoc]
def Bf {n:ℕ} (P:Go A (Fi n))
  (ω:Cv tag A7→ Cv tag A7→ ℤ) :
  Cv tag A7→ Li (V × A)→ ℤ
 | _,[]=>0
 | x,(v,a) :: W =>
   (B8 P 1 a).integral
    (fun a₁ a₂=>ω (x*BE tag A7 v a₁) (x*BE tag A7 v a₂)) +
   Bf P ω (x*BE tag A7 v a) W
lemma OU {n:ℕ} (P:Go A (Fi n)) (ω:Cv tag A7→ Cv tag A7→ ℤ) (x:Cv tag A7) (W:Li (V × A)):Bf tag A7 P ω x W=∑ k:Fi W.length,(B8 P 1 (W[k.val]).2).integral (fun a₁ a₂=>ω (x*Bq tag A7 (W.take k.val)*BE tag A7 (W[k.val]).1 a₁) (x*Bq tag A7 (W.take k.val)*BE tag A7 (W[k.val]).1 a₂)):=by
 induction W generalizing x with
 | nil=>simp [Bf]
 | cons p W ih =>
  rcases p with ⟨v,a⟩
  simp only [Bf,Ln,Fc];congr 1
  ·simp only [Fz,LV,Jz,mo,lz]
   rfl
  ·rw [ih]
   apply su rf;intro k _;simp only [fu,Lk,GK,ml,Lu]
lemma PI {n:ℕ} {P:Go A (Fi n)} {L:Li (XA P V)} (h:¬ (BB L).IsChain (fun p q=>p.1≠q.1)):∃ (L₁ L₂:Li (XA P V)) (s₁ s₂:XA P V),L=L₁ ++ s₁ :: s₂ :: L₂∧s₁.v=s₂.v:=by
 induction L with
 | nil=>exact ab ax h
 | cons s t ih =>
  cases t with
  | nil=>exact ab (lC _) h
  | cons s' t' =>
   simp only [BB,Lo,LR] at h
   by_cases hv:s.v=s'.v
   ·exact ⟨[],t',s,s',rf,hv⟩
   ·have hnot:¬ (BB (s' :: t')).IsChain (fun p q=>p.1≠q.1):=by
     simp only [BB,Lo]
     exact fun hc=>h ⟨hv,hc⟩
    obtain ⟨L₁,L₂,s₁,s₂,heq,hv'⟩:=ih hnot
    exact ⟨s :: L₁,L₂,s₁,s₂,by rw [heq];rfl,hv'⟩
lemma NA (DD:∀ s,Ij (tag s)) (Dl:∀ s₁ s₂ j k u v,j≠k→ tag s₁ j=tag s₂ u→ tag s₁ k=tag s₂ v→ s₁=s₂) (HV:∀ s j,A7 s j≠1) {n:ℕ} (P:Go A (Fi n)) {δ:ℝ} (hP:P.IsHyperbolicWith δ) :
  let S_Q:Se (Cv tag A7) :=
   ra fun p:V × Fi n=>BE tag A7 p.1 (P.val p.2)
  ∃ (Vj:S_Q.Finite) (Nh:(Si S_Q).Connected) (B_Q:ℕ),F7 (Gg (Si S_Q) Nh) B_Q:=by
 intro S_Q
 let Q:=Cv tag A7
 let e:=BE tag A7
 have Vj:S_Q.Finite:=f2 _
 have gi:Sr S_Q=⊤:=by
  rw [eq_top_iff,← II tag A7]
  refine iSup_le fun v=>?_
  rintro _ ⟨a,rfl⟩
  have ha:a∈Sr (ra P.val) :=by have:=P.closure_eq_top;rw [this];trivial
  induction ha using Sc with
  | mem x hx =>
   obtain ⟨i,rfl⟩:=hx;exact S5 ⟨(v,i),rf⟩
  | one=>rw [mn];exact S4 _
  | mul x y _ _ ihx ihy=>rw [ma];exact S3 _ ihx ihy
  | inv x _ ihx=>rw [mv];exact S7 _ ihx
 have Nh:(Si S_Q).Connected:=GN gi
 let M_Q:=Gg (Si S_Q) Nh
 have Xc:∀ (v:V) (q:Q) (x y:A),M_Q.dist (q*e v x) (q*e v y)≤(AS P).dist x y:=by
  intro v q x y;obtain ⟨l,hl,GQ⟩:=(P.wordLength_le_iff (x⁻¹*y)).mp lr
  have NW:x*P.wordProd l=y:=by rw [GQ];group
  have fk:∀ (z:Q) (ls:Li (Fi n × Bo)),M_Q.dist z (z*e v (P.wordProd ls)) ≤ ls.length:=by
   intro z ls;induction ls generalizing z with
   | nil=>rw [GG,mn,mo,M_Q.Us];exact Nat.zero_le _
   | cons hd tl ih =>
    rcases hd with ⟨i,b⟩
    rw [Gp,ma,← ml]
    have BU:M_Q.dist z (z*e v (c6 b (P.val i) (P.val i)⁻¹))≤1:=by
     by_cases h1:z=z*e v (c6 b (P.val i) (P.val i)⁻¹)
     ·rw [← h1,M_Q.Us];exact Nat.zero_le _
     ·apply l3
      change (Si S_Q).dist z _=1;rw [Sq,FU.adj_iff]
      refine ⟨h1,?_⟩
      cases b
      ·right
       simp only [Bool.cond_false]
       have hm:(z*e v (P.val i)⁻¹)⁻¹*z=e v (P.val i) :=by rw [mv];group
       rw [hm];exact ⟨(v,i),rf⟩
      ·left
       simp only [Bool.cond_true]
       have hm:z⁻¹*(z*e v (P.val i))=e v (P.val i):=by group
       rw [hm];exact ⟨(v,i),rf⟩
    have h2:=ih (z*e v (c6 b (P.val i) (P.val i)⁻¹))
    have Uu:=M_Q.Bn z (z*e v (c6 b (P.val i) (P.val i)⁻¹))
     (z*e v (c6 b (P.val i) (P.val i)⁻¹)*e v (P.wordProd tl))
    simp only [Ln];omega
  have h:=fk (q*e v x) l
  rw [ml,← ma,NW] at h;exact h.trans hl
 let t:ℕ:=max 1 (c8 (2*δ)+1)
 let C_A:ℕ:=32*t*t
 have Vx:∀ (o b:Q) (T:ℕ) (v:V) (q:Q) (x₀:A) (γ:Path (AS P) x₀ x₀),
   |γ.integral (fun a₁ a₂=>M_Q.form o b T (q*e v a₁) (q*e v a₂))| ≤
    (C_A:ℤ)*γ.length:=by
  intro o b T v q x₀ γ
  let F:A→ ℤ:=fun a=>M_Q.tent o T (q*e v a)
  let G:A→ ℤ:=fun a=>(M_Q.dist b (q*e v a):ℤ)
  have hF:∀ x y,|F x-F y|≤(AS P).dist x y:=fun x y =>
   (M_Q.I6 o T (q*e v x) (q*e v y)).trans (by exact_mod_cast Xc v q x y)
  have hG:∀ x y,|G x-G y|≤(AS P).dist x y:=fun x y =>
   (M_Q.FJ b (q*e v x) (q*e v y)).trans (by exact_mod_cast Xc v q x y)
  exact GV P hP F G hF hG x₀ γ
 let M:ℕ:=ui.sup (fun p:R × Fi 32=>P.wordLength (A7 p.1 p.2))
 have Wk:∀ (r:R) (ε:Bo) (j:Fi 32),P.wordLength (BT A7 r ε j) ≤ M:=by
  intro r ε j
  cases ε
  ·simp only [BT,Bool.false_eq_true,↓rd,R6]
   exact l5 (f:=fun p:R × Fi 32=>P.wordLength (A7 p.1 p.2)) (me (r,j))
  ·simp only [BT,↓rd]
   exact l5 (f:=fun p:R × Fi 32=>P.wordLength (A7 p.1 p.2)) (me (r,j))
 let B_Q:ℕ:=3*C_A+32*M*C_A+2*(32*M)*(32*M)
 refine ⟨Vj,Nh,B_Q,?_⟩
 intro o b x T p
 let ω:Q→ Q→ ℤ:=M_Q.form o b T
 have XM:∀ (m:ℕ),m ≤ p.length→ ∃ L:Li (XA P V),BW L ≤ m∧x*Bq tag A7 (BB L)=p.Ah m∧Bx tag A7 ω x L=∑ i∈rn m,ω (p.Ah i) (p.Ah (i+1)):=by
  intro m
  induction m with
  | zero =>
   intro _
   exact ⟨[],lr,by simp [BB,Bq,p.zero],by simp [Bx]⟩
  | succ m ih =>
   intro hm
   obtain ⟨L,hlen,Tw,hint⟩:=ih (by omega)
   have Xm:M_Q.dist (p.Ah m) (p.Ah (m+1))≤1:=p.step m (by omega)
   by_cases heq:p.Ah m=p.Ah (m+1)
   ·refine ⟨L,by omega,by rw [Tw,heq],?_⟩
    rw [ss,← hint,← heq]
    have h0:ω (p.Ah m) (p.Ah m)=0:=M_Q.RR o b (p.Ah m) T
    omega
   ·have Ju:(Si S_Q).Adj (p.Ah m) (p.Ah (m+1)):=by
     rw [← Sq]
     have Ou:0<(Si S_Q).dist (p.Ah m) (p.Ah (m+1)):=by
      by_contra h0
      have h0':(Si S_Q).dist (p.Ah m) (p.Ah (m+1))=0:=by omega
      exact heq ((Sm.dist_eq_zero_iff_eq_or_not_reachable.mp h0').resolve_right (fun h=>h (Nh (p.Ah m) (p.Ah (m+1)))))
     change (Si S_Q).dist _ _≤1 at Xm;omega
    rw [FU.adj_iff] at Ju
    have b8:∃ (v:V) (a:A) (γ:Path (AS P) 1 a),γ.length=1∧p.Ah m*e v a=p.Ah (m+1)∧γ.integral (fun a₁ a₂=>ω (p.Ah m*e v a₁) (p.Ah m*e v a₂))=ω (p.Ah m) (p.Ah (m+1)):=by
     rcases Ju.2 with ⟨⟨v,i⟩,eJ⟩ | ⟨⟨v,i⟩,eJ⟩
     ·dsimp only at eJ
      let γ0:=Kj P 1 [(i,true)]
      have TD:1*P.wordProd [(i,true)]=P.val i :=by simp [Gp]
      let γ:Path (AS P) 1 (P.val i):=γ0.Cx rf TD
      have bY:p.Ah m*e v (P.val i)=p.Ah (m+1) :=by dsimp only [e];rw [eJ];group
      refine ⟨v,P.val i,γ,rf,bY,?_⟩
      rw [Path.castEnds_integral];unfold Path.integral;change ∑ k∈rn 1,ω (p.Ah m*e v (γ0.Ah k)) (p.Ah m*e v (γ0.Ah (k+1)))=_;rw [sK]
      have bZ:γ0.Ah 0=1:=γ0.zero
      have iz:γ0.Ah 1=P.val i :=by change γ0.Ah γ0.length=P.val i;rw [γ0.last,TD]
      rw [bZ,iz,mn,mo,bY]
     ·dsimp only at eJ
      let γ0:=Kj P 1 [(i,false)]
      have TD:1*P.wordProd [(i,false)]=(P.val i)⁻¹ :=by simp [Gp]
      let γ:Path (AS P) 1 (P.val i)⁻¹:=γ0.Cx rf TD
      have bY:p.Ah m*e v (P.val i)⁻¹=p.Ah (m+1) :=by dsimp only [e];rw [mv,eJ];group
      refine ⟨v,(P.val i)⁻¹,γ,rf,bY,?_⟩
      rw [Path.castEnds_integral];unfold Path.integral;change ∑ k∈rn 1,ω (p.Ah m*e v (γ0.Ah k)) (p.Ah m*e v (γ0.Ah (k+1)))=_;rw [sK]
      have bZ:γ0.Ah 0=1:=γ0.zero
      have iz:γ0.Ah 1=(P.val i)⁻¹ :=by change γ0.Ah γ0.length=(P.val i)⁻¹;rw [γ0.last,TD]
      rw [bZ,iz,mn,mo,bY]
    obtain ⟨v,a,γ,hγlen,bY,hγint⟩:=b8
    let s:XA P V:=⟨v,a,γ⟩
    refine ⟨L ++ [s],?_,?_,?_⟩
    ·simp only [BW,La,L8,LZ,List.sum_singleton]
     change BW L+γ.length ≤ m+1;omega
    ·have ik:BB (L ++ [s])=BB L ++ [(s.v,s.a)]:=by
      simp only [BB,La,LZ]
     rw [ik,Kv,GK,Jz,mo,← ml,Tw];exact bY
    ·rw [Ha,hint,Tw,ss]
     simp only [Bx,ar,s];rw [hγint]
 obtain ⟨L₀,hL₀len,hL₀end,hL₀int⟩:=XM p.length lr;rw [p.last] at hL₀end
 have hL₀int':Bx tag A7 ω x L₀=p.integral ω:=hL₀int
 have aO:∀ (k:ℕ) (L:Li (XA P V)),L.length ≤ k→ ∃ L':Li (XA P V),EB (BB L')∧Bl (BB L')=Bl (BB L)∧BW L' ≤ BW L ∧
    |Bx tag A7 ω x L-Bx tag A7 ω x L'| ≤
     (C_A:ℤ)*((BW L:ℤ)-(BW L':ℤ)):=by
  intro k
  induction k using sg with
  | h k ih =>
   intro L bP
   by_cases h1:∃ s∈L,s.a=1
   ·obtain ⟨s,dn,gQ⟩:=h1
    obtain ⟨L₁,L₂,rfl⟩:=LW dn
    let L_mid:=L₁ ++ L₂
    have Vy:L_mid.length < k:=by simp [L_mid] at bP ⊢;omega
    have Q6:BW (L₁ ++ s :: L₂)=BW L_mid+s.HP.length :=by simp only [BW,L_mid,La,Lo,L8,L1];omega
    have Nu:Bl (BB L_mid)=Bl (BB (L₁ ++ s :: L₂)) :=by simp only [BB,L_mid,La,Lo,CK,Ez,gQ,mn,oe]
    have i4:|Bx tag A7 ω x (L₁ ++ s :: L₂)-Bx tag A7 ω x L_mid| ≤
      (C_A:ℤ)*(s.HP.length:ℤ):=by
     rw [Ha,Ha];simp only [Bx,gQ,mn,mo]
     have Ip:(Bx tag A7 ω x L₁+(s.HP.integral (fun a₁ a₂ =>
        ω (x*Bq tag A7 (BB L₁)*e s.v a₁)
         (x*Bq tag A7 (BB L₁)*e s.v a₂)) +
       Bx tag A7 ω (x*Bq tag A7 (BB L₁)) L₂)) -
       (Bx tag A7 ω x L₁+Bx tag A7 ω (x*Bq tag A7 (BB L₁)) L₂) =
       (s.HP.Cx rf gQ).integral (fun a₁ a₂ =>
        ω (x*Bq tag A7 (BB L₁)*e s.v a₁)
         (x*Bq tag A7 (BB L₁)*e s.v a₂)):=by
      rw [Path.castEnds_integral];ring
     rw [Ip]
     have ZV:=Vx o b T s.v (x*Bq tag A7 (BB L₁)) 1 (s.HP.Cx rf gQ)
     simpa only [Path.castEnds_length] using ZV
    obtain ⟨L',hred',heval',hle',hdiff'⟩:=ih L_mid.length Vy L_mid lr
    refine ⟨L',hred',heval'.trans Nu,by omega,?_⟩
    have Uu:|Bx tag A7 ω x (L₁ ++ s :: L₂)-Bx tag A7 ω x L'| ≤
      |Bx tag A7 ω x (L₁ ++ s :: L₂)-Bx tag A7 ω x L_mid| +
      |Bx tag A7 ω x L_mid-Bx tag A7 ω x L'|:=by
     have:=a0 (Bx tag A7 ω x (L₁ ++ s :: L₂)-Bx tag A7 ω x L_mid)
      (Bx tag A7 ω x L_mid-Bx tag A7 ω x L')
     simpa using this
    have hcast:(BW (L₁ ++ s :: L₂):ℤ)=(BW L_mid:ℤ)+(s.HP.length:ℤ) :=by exact_mod_cast Q6
    rw [hcast];linarith
   ·push Nt at h1
    by_cases hc:(BB L).IsChain (fun p q=>p.1≠q.1)
    ·refine ⟨L,⟨?_,hc⟩,rf,lr,by simp⟩
     intro p hp;obtain ⟨s,hs,rfl⟩:=Lm.mp hp;exact h1 s hs
    ·obtain ⟨L₁,L₂,s₁,s₂,rfl,hv⟩:=PI hc
     let γ₁₂:Path (AS P) 1 (s₁.a*s₂.a) :=
      s₁.HP.append ((MH P s₁.a s₂.HP).Cx (mo s₁.a) rf)
     let s₁₂:XA P V:=⟨s₁.v,s₁.a*s₂.a,γ₁₂⟩
     let L_mid:=L₁ ++ s₁₂ :: L₂
     have Vy:L_mid.length < k:=by simp [L_mid] at bP ⊢;omega
     have Q6:BW L_mid=BW (L₁ ++ s₁ :: s₂ :: L₂) :=by simp only [BW,L_mid,La,Lo,L8,L1];change (L₁.map _).sum+((s₁.HP.length+s₂.HP.length)+(L₂.map _).sum)=_;omega
     have Nu:Bl (BB L_mid)=Bl (BB (L₁ ++ s₁ :: s₂ :: L₂)) :=by simp only [BB,L_mid,s₁₂,La,Lo,CK,Ez,hv,ma,ml]
     have b3:Bx tag A7 ω x L_mid=Bx tag A7 ω x (L₁ ++ s₁ :: s₂ :: L₂) :=by rw [Ha,Ha];simp only [Bx,s₁₂,γ₁₂,Path.C2,Path.castEnds_integral,Kq,ma,← ml,hv,add_assoc]
     obtain ⟨L',hred',heval',hle',hdiff'⟩:=ih L_mid.length Vy L_mid lr
     refine ⟨L',hred',heval'.trans Nu,by omega,?_⟩
     rw [← b3,← Q6];exact hdiff'
 obtain ⟨L,Gz,b9,ZO,gG⟩:=aO L₀.length L₀ lr
 have Yh:∀ (z:Q) (Ls:Li (XA P V)),
   |Bx tag A7 ω z Ls-Bf tag A7 P ω z (BB Ls)| ≤
    2*(C_A:ℤ)*(BW Ls:ℤ):=by
  intro z Ls
  induction Ls generalizing z with
  | nil=>simp [Bx,BB,Bf,BW]
  | cons s Ls ih =>
   simp only [Bx,BB,Lo,Bf,BW,L1]
   have h1:|s.HP.integral (fun a₁ a₂=>ω (z*e s.v a₁) (z*e s.v a₂)) -
     (B8 P 1 s.a).integral (fun a₁ a₂=>ω (z*e s.v a₁) (z*e s.v a₂))| ≤
     2*(C_A:ℤ)*(s.HP.length:ℤ):=by
    let loop:Path (AS P) 1 1:=s.HP.append (B8 P 1 s.a).reverse
    have gD:(B8 P 1 s.a).length ≤ s.HP.length:=by
     rw [DP,i0,oe]
     have hd:=s.HP.OQ
     simpa [DA] using hd
    have Ye:loop.length≤2*s.HP.length :=by change s.HP.length+(B8 P 1 s.a).length≤2*s.HP.length;omega
    have Yg:loop.integral (fun a₁ a₂=>ω (z*e s.v a₁) (z*e s.v a₂))=s.HP.integral (fun a₁ a₂=>ω (z*e s.v a₁) (z*e s.v a₂)) -
      (B8 P 1 s.a).integral (fun a₁ a₂=>ω (z*e s.v a₁) (z*e s.v a₂)):=by
     dsimp only [loop];rw [Path.C2]
     have Q0:=Hg
      (fun a=>M_Q.tent o T (z*e s.v a))
      (fun a=>(M_Q.dist b (z*e s.v a):ℤ))
      (B8 P 1 s.a)
     have hrev':(B8 P 1 s.a).reverse.integral
       (fun a₁ a₂=>ω (z*e s.v a₁) (z*e s.v a₂)) =
       -((B8 P 1 s.a).integral (fun a₁ a₂=>ω (z*e s.v a₁) (z*e s.v a₂))):=Q0
     rw [hrev'];ring
    rw [← Yg]
    calc |loop.integral _|≤(C_A:ℤ)*(loop.length:ℤ):=Vx o b T s.v z 1 loop
     _≤(C_A:ℤ)*(2*(s.HP.length:ℤ)):=mf (by exact_mod_cast Ye) (ct _)
     _=2*(C_A:ℤ)*(s.HP.length:ℤ):=by ring
   have h2:=ih (z*e s.v s.a)
   have Uu:|(s.HP.integral (fun a₁ a₂=>ω (z*e s.v a₁) (z*e s.v a₂)) +
      Bx tag A7 ω (z*e s.v s.a) Ls) -
      ((B8 P 1 s.a).integral (fun a₁ a₂=>ω (z*e s.v a₁) (z*e s.v a₂)) +
      Bf tag A7 P ω (z*e s.v s.a) (BB Ls))| ≤
     |s.HP.integral (fun a₁ a₂=>ω (z*e s.v a₁) (z*e s.v a₂)) -
      (B8 P 1 s.a).integral (fun a₁ a₂=>ω (z*e s.v a₁) (z*e s.v a₂))| +
     |Bx tag A7 ω (z*e s.v s.a) Ls -
      Bf tag A7 P ω (z*e s.v s.a) (BB Ls)|:=by
    have:=a0
     (s.HP.integral (fun a₁ a₂=>ω (z*e s.v a₁) (z*e s.v a₂))-(B8 P 1 s.a).integral (fun a₁ a₂=>ω (z*e s.v a₁) (z*e s.v a₂)))
     (Bx tag A7 ω (z*e s.v s.a) Ls-Bf tag A7 P ω (z*e s.v s.a) (BB Ls))
    simpa [sub_add_sub_comm] using this
   rw [Nat.cast_add]
   change |(s.HP.integral (fun a₁ a₂=>ω (z*e s.v a₁) (z*e s.v a₂)) +
      Bx tag A7 ω (z*e s.v s.a) Ls) -
      ((B8 P 1 s.a).integral (fun a₁ a₂=>ω (z*e s.v a₁) (z*e s.v a₂)) +
      Bf tag A7 P ω (z*e s.v s.a) (BB Ls))| ≤
     2*(C_A:ℤ)*((s.HP.length:ℤ)+(BW Ls:ℤ))
   linarith
 let W:=BB L
 have eG:(W.map fun s=>P.wordLength s.2).sum ≤ BW L:=by
  have YD:∀ Ls:Li (XA P V),((BB Ls).map fun s=>P.wordLength s.2).sum ≤ BW Ls:=by
   intro Ls;induction Ls with
   | nil=>simp [BB,BW]
   | cons s Ls ih =>
    simp only [BB,BW,Lo,L1] at ih ⊢
    have SO:P.wordLength s.a ≤ s.HP.length:=by
     have h:=s.HP.OQ
     simpa [DA] using h
    omega
  exact YD L
 have eH:W.length≤(W.map fun s=>P.wordLength s.2).sum:=by
  have YD:∀ (Ws:Li (V × A)),(∀ q∈Ws,q.2≠1)→ Ws.length≤(Ws.map fun s=>P.wordLength s.2).sum:=by
   intro Ws;induction Ws with
   | nil=>intro _;simp
   | cons hd tl ih =>
    intro Ry;simp only [Ln,Lo,L1]
    have h1:1 ≤ P.wordLength hd.2:=M7 P (Ry hd List.mem_cons_self)
    have h2:=ih (fun q hq=>Ry q (Lf hd hq))
    omega
  exact YD W Gz.1
 have dX:Bl W∈BQ tag A7:=by
  rw [b9,← QG];change Qn (BQ tag A7) (Bl (BB L₀))=1;rw [← Rq]
  exact mh (a:=x) (by rw [hL₀end,mo])
 have br:|Bf tag A7 P ω x W| ≤
   ((C_A+32*M*C_A+2*(32*M)*(32*M):ℕ):ℤ)*(p.length:ℤ):=by
  by_cases Z4:W=[]
  ·rw [Z4];simp [Bf];positivity
  ·obtain ⟨F₀⟩:=HL tag A7 DD Dl HV Gz dX
   obtain ⟨F₁,_,Zg⟩:=Ig tag A7 e DD Dl HV Z4 Gz.1
    (Ft F₀.Aq) F₀ lr
   have Wb:0 < W.length:=L9 Z4
   have Vi:0 < F₁.A4.length:=by rw [F₁.AE];omega
   let g_shift:Q:=x*(F₁.val (F₁.reverse (F₁.A4[0]'Vi)))⁻¹
   let F:=F₁.Zq tag A7 e g_shift
   have kv:A8 F.A3=A8 F₁.A3:=rf
   have Zf:A8 F.A3-1 ≤ p.length:=by omega
   have XF:0 < F.A4.length:=Vi
   have Xk:F.val (F.reverse (F.A4[0]'XF))=x:=by
    change (x*(F₁.val (F₁.reverse (F₁.A4[0]'Vi)))⁻¹)*F₁.val (F₁.reverse (F₁.A4[0]'Vi))=x
    group
   let Blk:={d:F.Aq // F.A0 d=true}
   let Φ:Blk→ ℤ:=fun d =>
    (B8 P 1 (F.Af d.val)).integral
     (fun a₁ a₂=>ω (F.val (F.reverse d.val)*e (F.BM d.val) a₁) (F.val (F.reverse d.val)*e (F.BM d.val) a₂))
   let WL:Blk→ ℕ:=fun d=>P.wordLength (F.Af d.val)
   have aI:∀ d:F.Aq,(F.A0 ((F.reverse*F.A3) d)=true)↔(F.A0 d=true):=fun d=>by rw [F.AB d]
   let vtBlk:Ei Blk:=(F.reverse*F.A3).subtypePerm aI
   have dj:|∑ d:Blk,Φ d|≤(C_A:ℤ)*((∑ d:Blk,WL d:ℕ):ℤ):=by
    have Ja:=(sj (s:=ui) (t:=ui) (g:=cl vtBlk) (f:=Φ) (fun _ _=>me _)).symm
    have du:=(sj (s:=ui) (t:=ui) (g:=cl vtBlk) (f:=WL) (fun _ _=>me _)).symm
    rw [Ja,du,Nat.cast_sum,m1]
    refine (a1 _ _).trans (sm fun c _=>?_)
    obtain ⟨d₀,rfl⟩:=BL vtBlk c
    let m:=mi (F.reverse*F.A3) d₀.val
    have SP:mi vtBlk d₀=m:=by
     have hpow:∀ k,((vtBlk ^ k) d₀).val=((F.reverse*F.A3) ^ k) d₀.val:=by
      intro k;induction k with
      | zero=>rfl
      | succ k ihk =>
       rw [po,Eu,po,Eu];change (F.reverse*F.A3) ((vtBlk ^ k) d₀).val=_;exact cn (F.reverse*F.A3) ihk
     apply Ap vtBlk d₀ (Az _ d₀.val)
     ·apply Su;rw [hpow,Ag]
     ·intro k Pk Ul heq
      exact A9 _ d₀.val Pk Ul
       ((hpow k).symm.trans (cn Sb heq))
    have Wh:∀ {β:Type} [AC β] (f:Blk→ β),
      ∑ d∈ui.filter (fun d:Blk=>cl vtBlk d=cl vtBlk d₀),f d=∑ k:Fi m,f ((vtBlk ^ k.val) d₀):=by
     intro β _ f_fn
     symm
     apply sC (fun k:Fi m=>(vtBlk ^ k.val) d₀)
     ·intro k _
      simp only [mm,me,tu];exact Qt ((A2 vtBlk d₀ _).mpr ⟨k.val,rf⟩).symm
     ·intro k₁ _ k₂ _ heq
      change (vtBlk ^ k₁.val) d₀=(vtBlk ^ k₂.val) d₀ at heq;apply Fe;by_contra DU
      have QQ:∀ (a b:Fi m),a.val < b.val→ (vtBlk ^ a.val) d₀=(vtBlk ^ b.val) d₀→ fl:=by
       intro a b hab heq'
       have JE:(vtBlk ^ (b.val-a.val)) d₀=d₀:=by
        apply (vtBlk ^ a.val).injective
        rw [← Eu,← pa,show a.val+(b.val-a.val)=b.val by omega,heq']
       exact A9 vtBlk d₀ (by omega) (by rw [SP];omega) JE
      rcases l2 DU with LE | eM
      ·exact QQ k₁ k₂ LE heq
      ·exact QQ k₂ k₁ eM heq.symm
     ·intro d hd
      simp only [mw,mm,me,tu] at hd
      have My:vtBlk.SameCycle d₀ d:=(Qe hd).symm
      obtain ⟨t,ht⟩:=(A2 vtBlk d₀ d).mp My
      have dr:0 < m:=Az _ d₀.val
      refine ⟨⟨t % m,m0 t dr⟩,me _,?_⟩
      have hdiv:t=t % m+m*(t / m):=(mC t m).symm
      have hmul:∀ q,(vtBlk ^ (m*q)) d₀=d₀:=by
       intro q;induction q with
       | zero=>simp
       | succ q ihq =>
        have dF:(vtBlk ^ m) d₀=d₀:=by rw [← SP,Ag]
        rw [m8,pa,Eu,dF,ihq]
      rw [hdiv,pa,Eu,hmul] at ht;exact ht
     ·intro _ _;rfl
    rw [Wh Φ,Wh WL]
    let clist:=Bd (F.reverse*F.A3) F.Af d₀.val
    have U2:clist.length=m:=Ll
    have Wr:clist.prod=1:=F.AV d₀.val d₀.property
    have OB:∀ k,((vtBlk ^ k) d₀).val=((F.reverse*F.A3) ^ k) d₀.val:=by
     intro k;induction k with
     | zero=>rfl
     | succ k ihk =>
      rw [po,Eu,po,Eu];exact cn (F.reverse*F.A3) ihk
    have U1:∀ k,F.BM ((vtBlk ^ k) d₀).val=F.BM d₀.val:=by
     intro k;induction k with
     | zero=>rfl
     | succ k ihk =>
      rw [po,Eu]
      have h1:=F.AU ((vtBlk ^ k) d₀).val ((vtBlk ^ k) d₀).property
      exact h1.trans ihk
    have d8:∀ (k:ℕ),k < m→ F.val (F.reverse ((vtBlk ^ k) d₀).val)=F.val (F.reverse d₀.val)*e (F.BM d₀.val) ((clist.take k).prod):=by
     intro k;induction k with
     | zero=>intro _;simp
     | succ k ihk =>
      intro hk
      have Zz:F.reverse ((vtBlk ^ (k+1)) d₀).val=F.A3 ((vtBlk ^ k) d₀).val :=by rw [OB (k+1),po,Eu,Eu,F.Aa,← OB k]
      rw [Zz,F.BI _ ((vtBlk ^ k) d₀).property,ihk (by omega),U1 k,ml,← ma]
      congr 2
      rw [lk (by omega),ld,Lw]
      congr 1;simp only [clist,Bd,Lg,OB]
    let γ_loop:Path (AS P) 1 1:=(EN P clist).Cx rf Wr
    have hγ_int:γ_loop.integral (fun a₁ a₂ =>
      ω (F.val (F.reverse d₀.val)*e (F.BM d₀.val) a₁)
       (F.val (F.reverse d₀.val)*e (F.BM d₀.val) a₂)) =
      ∑ k:Fi m,Φ ((vtBlk ^ k.val) d₀):=by
     rw [Path.castEnds_integral,MW];rw [← Fin.sum_congr' _ U2];apply su rf;intro k _
     have Pp:clist[k.val]'(by omega)=F.Af ((vtBlk ^ k.val) d₀).val :=by simp only [clist,Bd,Lg,OB]
     have UM:∀ a₁ a₂:A,a₁=a₂→ (B8 P 1 a₁).integral (fun u₁ u₂ =>
        ω (F.val (F.reverse d₀.val)*e (F.BM d₀.val) ((clist.take k.val).prod*u₁))
         (F.val (F.reverse d₀.val)*e (F.BM d₀.val) ((clist.take k.val).prod*u₂))) =
       (B8 P 1 a₂).integral (fun u₁ u₂ =>
        ω (F.val (F.reverse ((vtBlk ^ k.val) d₀).val)*e (F.BM ((vtBlk ^ k.val) d₀).val) u₁)
         (F.val (F.reverse ((vtBlk ^ k.val) d₀).val)*e (F.BM ((vtBlk ^ k.val) d₀).val) u₂)):=by
      rintro _ _ rfl;congr 1;funext u₁ u₂
      rw [d8 k.val (by omega),U1 k.val,ma,ml,ma,ml]
     exact UM _ _ Pp
    have hγ_len:γ_loop.length=∑ k:Fi m,WL ((vtBlk ^ k.val) d₀):=by
     rw [Path.castEnds_length,O2,JH]
     have aZ:(clist.map P.wordLength).length=m:=by rw [Lh,U2]
     refine fq (finCongr aZ) _ _ fun k=>?_
     simp only [L4,clist,Bd,Lg,WL,OB];rfl
    rw [← hγ_int,← hγ_len];exact Vx o b T (F.BM d₀.val) (F.val (F.reverse d₀.val)) 1 γ_loop
   let b₀:=F.A4[0]'XF
   let c_bdry:B5 F.A3:=cl F.A3 b₀
   have Q7:∀ d:Blk,cl F.A3 d.val=c_bdry↔d.val∈F.A4:=by
    intro d;constructor
    ·intro h
     have My:F.A3.SameCycle d.val b₀:=Qe h
     obtain ⟨t,ht⟩:=(A2 F.A3 b₀ d.val).mp My.symm;rw [← ht]
     have hb₀m:b₀∈F.A4:=lE XF
     clear ht My h
     induction t with
     | zero=>exact hb₀m
     | succ t iht =>
      rw [po,Eu];exact (F.Ac.mem_iff _).mpr iht
    ·intro hd
     have Q3:=CU F.Ac.1 hd (lE XF)
     obtain ⟨t,ht⟩:=(A2 F.A4.formPerm d.val b₀).mp Q3
     have hpow:∀ k,(F.A3 ^ k) d.val=(F.A4.formPerm ^ k) d.val:=by
      intro k;induction k with
      | zero=>rfl
      | succ k ihk =>
       rw [po,Eu,po,Eu,ihk]
       have hm:(F.A4.formPerm ^ k) d.val∈F.A4:=by
        clear ihk;induction k with
        | zero=>exact hd
        | succ j ihj=>rw [po,Eu];exact Ly ihj
       exact F.Ac.2 _ hm
     exact Qt ((A2 F.A3 d.val b₀).mpr ⟨t,by rw [hpow,ht]⟩)
   let bdryBlk:=ui.filter (fun d:Blk=>cl F.A3 d.val=c_bdry)
   have PT:∀ {β:Type} [AC β] (f:Blk→ β),
     ∑ d∈bdryBlk,f d=∑ k:Fi W.length,f ⟨F.A4[2*k.val]'(by rw [F.AE];omega),by simpa using F.AD (2*k.val) (by rw [F.AE];omega)⟩:=by
    intro β _ f_fn
    symm
    apply sC (fun k:Fi W.length =>
     ⟨F.A4[2*k.val]'(by rw [F.AE];omega),by simpa using F.AD (2*k.val) (by rw [F.AE];omega)⟩)
    ·intro k _
     simp only [bdryBlk,mm,me,tu,Q7];exact lE _
    ·intro k₁ _ k₂ _ heq
     have hv:F.A4[2*k₁.val]'(by rw [F.AE];omega)=F.A4[2*k₂.val]'(by rw [F.AE];omega):=cn Sb heq
     have J9:=(lN F.Ac.1).mp hv
     apply Fe;omega
    ·intro d hd
     simp only [mw,bdryBlk,mm,me,tu,Q7] at hd;obtain ⟨idx,J9,Pp⟩:=Lj hd
     have gc:idx % 2=0:=by
      have:=F.AD idx J9
      rw [Pp,d.property] at this;simp at this;exact this
     have Jb:idx / 2 < W.length:=by rw [F.AE] at J9;omega
     refine ⟨⟨idx / 2,Jb⟩,me _,Su ?_⟩
     have h2:2*(idx / 2)=idx:=by omega
     simpa only [h2] using Pp
    ·intro _ _;rfl
   have Yj:∀ (k:ℕ) (hk:k < W.length),F.val (F.reverse (F.A4[2*k]'(by rw [F.AE];omega)))=x*Bq tag A7 (W.take k):=by
    intro k
    induction k with
    | zero=>intro _;simpa [Bq] using Xk
    | succ k ihk =>
     intro hk
     have kr:F.A4.length=2*W.length:=F.AE
     have XT:2*k < F.A4.length:=by omega
     have W0:2*k+1 < F.A4.length:=by omega
     have fj:2*k+2 < F.A4.length:=by omega
     have WY:F.A3 (F.A4[2*k]'XT)=F.A4[2*k+1]'W0:=F.Ac.step (2*k) W0
     have WX:F.A3 (F.A4[2*k+1]'W0)=F.A4[2*k+2]'fj:=F.Ac.step (2*k+1) fj
     have Rw:F.A0 (F.A4[2*k]'XT)=true :=by simpa using F.AD (2*k) XT
     have ky:F.A0 (F.A4[2*k+1]'W0)=false :=by simpa [a5] using F.AD (2*k+1) W0
     have gN:=F.Be (F.A4[2*k+1]'W0) ky
     rw [Eu,WX] at gN
     have bV:=F.BI (F.A4[2*k]'XT) Rw
     rw [WY] at bV
     have eN:=F.Am k (by omega)
     have mW:2*(k+1)=2*k+2:=by omega
     simp only [mW]
     rw [gN,bV,ihk (by omega),eN.1,eN.2,lk (by omega),Kv,GK,Jz,mo,ml]
   have hbdry_Φ:∑ d∈bdryBlk,Φ d=Bf tag A7 P ω x W:=by
    rw [PT Φ,OU];apply su rf;intro k _
    have eN:=F.Am k.val k.isLt
    have kD:=Yj k.val k.isLt
    dsimp only [Φ]
    have UM:∀ a₁ a₂:A,a₁=a₂→ (B8 P 1 a₁).integral (fun u₁ u₂ =>
       ω (F.val (F.reverse (F.A4[2*k.val]'(by rw [F.AE];omega)))*e (F.BM (F.A4[2*k.val]'(by rw [F.AE];omega))) u₁)
        (F.val (F.reverse (F.A4[2*k.val]'(by rw [F.AE];omega)))*e (F.BM (F.A4[2*k.val]'(by rw [F.AE];omega))) u₂)) =
      (B8 P 1 a₂).integral (fun u₁ u₂ =>
       ω (x*Bq tag A7 (W.take k.val)*e (W[k.val]).1 u₁)
        (x*Bq tag A7 (W.take k.val)*e (W[k.val]).1 u₂)):=by
     rintro _ _ rfl;congr 1;funext u₁ u₂;rw [kD,eN.1]
    exact UM _ _ eN.2
   have ZJ:∑ d∈bdryBlk,WL d=(W.map fun s=>P.wordLength s.2).sum:=by
    rw [PT WL,JH]
    refine fq (finCongr (Lh _).symm) _ _ fun k=>?_
    simp only [finCongr_apply,Fin.val_cast,WL,L4,(F.Am k.val k.isLt).2]
   have UV:∀ c:B5 F.A3,c≠c_bdry →
     |∑ d∈ui.filter (fun d:Blk=>cl F.A3 d.val=c),Φ d| ≤
      2*((32*M:ℕ):ℤ)*((32*M:ℕ):ℤ) ∧
     (∑ d∈ui.filter (fun d:Blk=>cl F.A3 d.val=c),WL d)≤32*M:=by
    intro c hc;obtain ⟨z₀,rfl⟩:=BL F.A3 c
    let d₀:F.Aq:=if F.A0 z₀ then z₀ else F.A3 z₀
    have hd₀B:F.A0 d₀=true:=by
     dsimp only [d₀]
     cases Uj : F.A0 z₀ with
     | true=>simp [Uj]
     | false =>
      simp only [Bool.false_eq_true,↓rd];rw [DZ F.reverse F.A3 F.A0 F.Av F.AB,Uj];rfl
    have hd₀_cl:cl F.A3 d₀=cl F.A3 z₀:=by
     dsimp only [d₀]
     cases Uj : F.A0 z₀ with
     | true=>simp
     | false =>
      simp only [Bool.false_eq_true,↓rd];exact Qt (Perm.sameCycle_apply_left.mpr (Ee F.A3 z₀))
    have hd₀_not:d₀∉F.A4:=fun hm =>
     hc (hd₀_cl.symm.trans ((Q7 ⟨d₀,hd₀B⟩).mpr hm))
    obtain ⟨M1,r₀,ε₀,j₀,FB⟩:=F.AW d₀ hd₀_not hd₀B
    let Pd:=ui.filter (fun d:Blk=>cl F.A3 d.val=cl F.A3 z₀)
    have UW:∀ {β:Type} [AC β] (f:Blk→ β),
      ∑ d∈Pd,f d=∑ k:Fi 32,f ⟨(F.A3 ^ (2*k.val)) d₀,(FB k).1⟩:=by
     intro β _ f_fn
     symm
     apply sC (fun k:Fi 32=>⟨(F.A3 ^ (2*k.val)) d₀,(FB k).1⟩)
     ·intro k _
      simp only [Pd,mm,me,tu];exact (Qt ((A2 F.A3 d₀ _).mpr ⟨2*k.val,rf⟩).symm).trans hd₀_cl
     ·intro k₁ _ k₂ _ heq
      have hv:(F.A3 ^ (2*k₁.val)) d₀=(F.A3 ^ (2*k₂.val)) d₀:=cn Sb heq
      have QQ:∀ a b:Fi 32,a.val < b.val→ (F.A3 ^ (2*a.val)) d₀=(F.A3 ^ (2*b.val)) d₀→ fl:=by
       intro a b LE hab
       have JE:(F.A3 ^ (2*b.val-2*a.val)) d₀=d₀:=by
        apply (F.A3 ^ (2*a.val)).injective
        rw [← Eu,← pa,show 2*a.val+(2*b.val-2*a.val)=2*b.val by omega,hab]
       exact A9 F.A3 d₀ (by omega) (by rw [M1];omega) JE
      apply Fe
      rcases lt_trichotomy k₁.val k₂.val with LE | heq' | eM
      ·exact fa (QQ k₁ k₂ LE hv)
      ·exact heq'
      ·exact fa (QQ k₂ k₁ eM hv.symm)
     ·intro d hd
      simp only [mw,Pd,mm,me,tu] at hd
      have My:F.A3.SameCycle d₀ d.val:=(Qe (hd.trans hd₀_cl.symm)).symm
      obtain ⟨t,ht⟩:=(A2 F.A3 d₀ d.val).mp My;rw [E2 M1 t] at ht
      have Yy:t % 64<64:=m0 t (by omega)
      have h9:(t % 64) % 2=0:=by
       by_contra n2
       let k:Fi 32:=⟨(t % 64) / 2,by omega⟩
       have W0:2*k.val+1=t % 64:=by dsimp [k];omega
       have hW:=(FB k).2.1
       rw [W0,ht,d.property] at hW;simp at hW
      refine ⟨⟨(t % 64) / 2,by omega⟩,me _,Su ?_⟩
      have XT:2*((t % 64) / 2)=t % 64:=by omega
      simpa only [XT] using ht
     ·intro _ _;rfl
    have ZE:∑ d∈Pd,WL d≤32*M:=by
     rw [UW WL]
     calc ∑ k:Fi 32,WL ⟨(F.A3 ^ (2*k.val)) d₀,(FB k).1⟩
      ≤∑ _k:Fi 32,M :=by apply sm;intro k _;dsimp only [WL];rw [(FB k).2.2.2.2];exact Wk r₀ ε₀ (B6 ε₀ j₀ k)
      _=32*M:=by simp
    have Y8:∀ k:Fi 32,F.val (F.reverse ((F.A3 ^ (2*k.val)) d₀))*e (F.BM ((F.A3 ^ (2*k.val)) d₀)) (F.Af ((F.A3 ^ (2*k.val)) d₀))=F.val (F.reverse ((F.A3 ^ (2*(k.val+1))) d₀)):=by
     intro k
     have gN:=F.BI ((F.A3 ^ (2*k.val)) d₀) (FB k).1
     rw [← gN]
     have fU:F.A3 ((F.A3 ^ (2*k.val)) d₀)=(F.A3 ^ (2*k.val+1)) d₀ :=by rw [po,Eu]
     have fT:F.A3 ((F.A3 ^ (2*k.val+1)) d₀)=(F.A3 ^ (2*(k.val+1))) d₀ :=by rw [show 2*(k.val+1)=(2*k.val+1)+1 by omega,po F.A3 (2*k.val+1),Eu]
     rw [fU]
     have bV:=F.Be ((F.A3 ^ (2*k.val+1)) d₀) (FB k).2.1
     rw [Eu,fT] at bV;exact bV.symm
    have Wt:∀ (m:ℕ) (hm:m≤32),∃ (lp:Path M_Q (F.val (F.reverse d₀)) (F.val (F.reverse ((F.A3 ^ (2*m)) d₀)))),lp.length ≤ m*M∧lp.integral ω=∑ i∈rn m,if hi:i<32 then Φ ⟨(F.A3 ^ (2*i)) d₀,(FB ⟨i,hi⟩).1⟩ else 0:=by
     intro m
     induction m with
     | zero =>
      intro _
      exact ⟨(Path.nil _).Cx rf (by simp),by rw [Path.castEnds_length];change 0≤0*M;omega,by rw [Path.castEnds_integral,Path.Ns];simp⟩
     | succ m ihm =>
      intro hm
      obtain ⟨lp,hlen,hint⟩:=ihm (by omega)
      let km:Fi 32:=⟨m,by omega⟩
      let dm:=(F.A3 ^ (2*m)) d₀
      let qm:=F.val (F.reverse dm)
      let vm:=F.BM dm
      let cm:=F.Af dm
      let seg:=TH P (fun a=>qm*e vm a) (Xc vm qm) (B8 P 1 cm)
      have Xn:qm*e vm 1=qm:=by rw [mn,mo]
      have Zu:qm*e vm cm=F.val (F.reverse ((F.A3 ^ (2*(m+1))) d₀)):=Y8 km
      let lp':=lp.append (seg.Cx Xn Zu)
      have jK:P.wordLength cm ≤ M :=by change P.wordLength (F.Af ((F.A3 ^ (2*km.val)) d₀)) ≤ M;rw [(FB km).2.2.2.2];exact Wk r₀ ε₀ (B6 ε₀ j₀ km)
      refine ⟨lp',?_,?_⟩
      ·change lp.length+seg.length≤(m+1)*M
       have aM:seg.length=P.wordLength cm :=by rw [liftPath_length,DP,i0,oe]
       rw [aM,Nat.add_mul,oe];omega
      ·rw [Path.C2,hint,Path.castEnds_integral,Rh,ss,dif_pos (by omega:m<32)]
    obtain ⟨lp,aX,aY⟩:=Wt 32 lr
    have bx:(F.A3 ^ (2*32)) d₀=d₀ :=by change (F.A3 ^ 64) d₀=d₀;rw [← M1,Ag]
    let closedLp:Path M_Q (F.val (F.reverse d₀)) (F.val (F.reverse d₀)) :=
     lp.Cx rf (cn (fun z=>F.val (F.reverse z)) bx)
    have Wq:closedLp.integral ω=∑ d∈Pd,Φ d:=by
     rw [Path.castEnds_integral,aY,UW Φ]
     rw [← F3 (fun i=>if hi:i<32 then Φ ⟨(F.A3 ^ (2*i)) d₀,(FB ⟨i,hi⟩).1⟩ else 0) 32]
     apply su rf;intro k _;simp only [dif_pos k.isLt]
    have fK:=HC (M:=M_Q)
     (M_Q.tent o T) (fun z=>(M_Q.dist b z:ℤ))
     (M_Q.I6 o T) (M_Q.FJ b) closedLp
    have XO:(closedLp.length:ℤ)≤((32*M:ℕ):ℤ):=by exact_mod_cast aX
    have hface_Φ:|∑ d∈Pd,Φ d|≤2*((32*M:ℕ):ℤ)*((32*M:ℕ):ℤ):=by
     rw [← Wq]
     have h1:|closedLp.integral ω|≤2*(closedLp.length:ℤ)*(closedLp.length:ℤ):=fK
     have h2:(closedLp.length:ℤ)*(closedLp.length:ℤ)≤((32*M:ℕ):ℤ)*((32*M:ℕ):ℤ):=m3 XO XO (ct _) (ct _)
     linarith
    exact ⟨hface_Φ,ZE⟩
   have hsum_faces_Φ:∑ d:Blk,Φ d=Bf tag A7 P ω x W+∑ c∈ui.erase c_bdry,∑ d∈ui.filter (fun d:Blk=>cl F.A3 d.val=c),Φ d:=by
    have Ja:=(sj (s:=ui) (t:=ui) (g:=fun d:Blk=>cl F.A3 d.val) (f:=Φ) (fun _ _=>me _)).symm
    rw [Ja,← a6 ui _ (me c_bdry),hbdry_Φ]
   have UB:∑ d:Blk,WL d=(W.map fun s=>P.wordLength s.2).sum+∑ c∈ui.erase c_bdry,∑ d∈ui.filter (fun d:Blk=>cl F.A3 d.val=c),WL d:=by
    have Ja:=(sj (s:=ui) (t:=ui) (g:=fun d:Blk=>cl F.A3 d.val) (f:=WL) (fun _ _=>me _)).symm
    rw [Ja,← a6 ui _ (me c_bdry),ZJ]
   have SX:(ui.erase c_bdry).card=A8 F.A3-1 :=by rw [c9 (me c_bdry),cd,Bh]
   have bi:∑ d:Blk,WL d ≤ p.length+32*M*p.length:=by
    rw [UB]
    have gE:∑ c∈ui.erase c_bdry,∑ d∈ui.filter (fun d:Blk=>cl F.A3 d.val=c),WL d≤(A8 F.A3-1)*(32*M):=by
     calc ∑ c∈ui.erase c_bdry,∑ d∈ui.filter (fun d:Blk=>cl F.A3 d.val=c),WL d
      ≤∑ _c∈ui.erase c_bdry,(32*M):=sm fun c hc=>(UV c (nf hc)).2
      _=(A8 F.A3-1)*(32*M) :=by rw [sn,s4,SX]
    have i3:(A8 F.A3-1)*(32*M) ≤ p.length*(32*M):=mB (32*M) Zf
    have nh:(W.map fun s=>P.wordLength s.2).sum ≤ p.length:=by omega
    linarith
   have hint_Φ_tot:|∑ c∈ui.erase c_bdry,
      ∑ d∈ui.filter (fun d:Blk=>cl F.A3 d.val=c),Φ d| ≤
     ((2*(32*M)*(32*M):ℕ):ℤ)*(p.length:ℤ):=by
    calc |∑ c∈ui.erase c_bdry,
       ∑ d∈ui.filter (fun d:Blk=>cl F.A3 d.val=c),Φ d|
     ≤∑ c∈ui.erase c_bdry,
        |∑ d∈ui.filter (fun d:Blk=>cl F.A3 d.val=c),Φ d| :=
       a1 _ _
     _≤∑ _c∈ui.erase c_bdry,(2*((32*M:ℕ):ℤ)*((32*M:ℕ):ℤ)):=sm fun c hc=>(UV c (nf hc)).1
     _=((A8 F.A3-1:ℕ):ℤ)*(2*((32*M:ℕ):ℤ)*((32*M:ℕ):ℤ)) :=by rw [sn,nm,SX]
     _≤(p.length:ℤ)*(2*((32*M:ℕ):ℤ)*((32*M:ℕ):ℤ)):=mj (by exact_mod_cast Zf) (by positivity)
     _=((2*(32*M)*(32*M):ℕ):ℤ)*(p.length:ℤ):=by push_cast;ring
   have Ym:Bf tag A7 P ω x W=(∑ d:Blk,Φ d) -
     ∑ c∈ui.erase c_bdry,∑ d∈ui.filter (fun d:Blk=>cl F.A3 d.val=c),Φ d:=by
    linarith
   have ZK:((∑ d:Blk,WL d:ℕ):ℤ)≤(p.length:ℤ)+((32*M:ℕ):ℤ)*(p.length:ℤ) :=by exact_mod_cast bi
   have ZQ:|∑ d:Blk,Φ d| ≤
     (C_A:ℤ)*((p.length:ℤ)+((32*M:ℕ):ℤ)*(p.length:ℤ)) :=
    dj.trans (mf ZK (ct _))
   calc |Bf tag A7 P ω x W|≤ |∑ d:Blk,Φ d|+|∑ c∈ui.erase c_bdry,
       ∑ d∈ui.filter (fun d:Blk=>cl F.A3 d.val=c),Φ d|:=by rw [Ym];exact abs_sub _ _
    _≤(C_A:ℤ)*((p.length:ℤ)+((32*M:ℕ):ℤ)*(p.length:ℤ))+((2*(32*M)*(32*M):ℕ):ℤ)*(p.length:ℤ):=a3 ZQ hint_Φ_tot
    _=((C_A+32*M*C_A+2*(32*M)*(32*M):ℕ):ℤ)*(p.length:ℤ) :=by push_cast;ring
 have jH:|Bx tag A7 ω x L-Bf tag A7 P ω x W| ≤
   2*(C_A:ℤ)*(BW L:ℤ):=Yh x L
 have ku:(BW L₀:ℤ)≤(p.length:ℤ):=by exact_mod_cast hL₀len
 have kt:(BW L:ℤ)≤(BW L₀:ℤ):=by exact_mod_cast ZO
 have gz:|p.integral ω| ≤
   |Bx tag A7 ω x L₀ - Bx tag A7 ω x L| +
   |Bx tag A7 ω x L-Bf tag A7 P ω x W| +
   |Bf tag A7 P ω x W|:=by
  rw [← hL₀int']
  have h1:=a0 (Bx tag A7 ω x L₀ - Bx tag A7 ω x L)
   (Bx tag A7 ω x L)
  have h2:=a0 (Bx tag A7 ω x L-Bf tag A7 P ω x W)
   (Bf tag A7 P ω x W)
  have ZY:(Bx tag A7 ω x L₀ - Bx tag A7 ω x L)+Bx tag A7 ω x L=Bx tag A7 ω x L₀:=by ring
  have ce:(Bx tag A7 ω x L-Bf tag A7 P ω x W)+Bf tag A7 P ω x W=Bx tag A7 ω x L:=by ring
  rw [ZY] at h1;rw [ce] at h2;linarith
 have UY:(0:ℤ)≤(C_A:ℤ):=ct _
 have hI:(C_A:ℤ)*((BW L₀:ℤ)-(BW L:ℤ))+2*(C_A:ℤ)*(BW L:ℤ)≤2*(C_A:ℤ)*(p.length:ℤ):=by
  have h1:(BW L₀:ℤ)+(BW L:ℤ)≤2*(p.length:ℤ):=by linarith
  calc (C_A:ℤ)*((BW L₀:ℤ)-(BW L:ℤ))+2*(C_A:ℤ)*(BW L:ℤ)= (C_A:ℤ)*((BW L₀:ℤ)+(BW L:ℤ)):=by ring
   _≤(C_A:ℤ)*(2*(p.length:ℤ)):=mf h1 UY
   _=2*(C_A:ℤ)*(p.length:ℤ):=by ring
 calc |p.integral ω|≤ (C_A:ℤ)*((BW L₀:ℤ)-(BW L:ℤ))+2*(C_A:ℤ)*(BW L:ℤ) +
    ((C_A+32*M*C_A+2*(32*M)*(32*M):ℕ):ℤ)*(p.length:ℤ):=by linarith
  _≤2*(C_A:ℤ)*(p.length:ℤ)+((C_A+32*M*C_A+2*(32*M)*(32*M):ℕ):ℤ)*(p.length:ℤ) :=by linarith
  _=(B_Q:ℤ)*(p.length:ℤ) :=by dsimp only [B_Q];push_cast;ring
end QuotCochainBound
lemma Gx:∀ (A:Type) [Gr A] [Gu A] (V R:Type) [F0 V] [F0 R] (tag:R→ Fi 32→ V) (A7:R→ Fi 32→ A),(∀ r,Ij (tag r))→ (∀ r s j k u v,j≠k→ tag r j=tag s u→ tag r k=tag s v→ r=s)→ (∀ r j,A7 r j≠1)→ ∃ (Q:Type) (_:Gr Q) (_:Gu Q) (e:V→ A →* Q),(∀ v,Ij (e v))∧(⨆ v,(e v).range)=⊤∧∀ r,(Lt fun j=>e (tag r j) (A7 r j)).prod=1:=by
 intro A _ _ V R _ _ tag A7 DD Dl HV
 by_cases hV:IE V
 ·refine ⟨PUnit,ir,Qh,fun v=>hV.elim v,fun v=>hV.elim v,?_,fun r=>hV.elim (tag r 0)⟩
  apply tp;intro x _
  have hx:x=1:=Ss x 1
  rw [hx];exact S4 _
 ·haveI:Fn V:=Fo V
  haveI:Fn R:=Fo R
  obtain ⟨n,P,δ,hP⟩:=GI A;obtain ⟨Vj,Nh,B_Q,mT⟩:=NA tag A7 DD Dl HV P hP
  have jn:Gu (Cv tag A7):=FU.M4 (IY Vj Nh mT)
  exact ⟨Cv tag A7,ir,jn,BE tag A7,PE tag A7 DD Dl HV,II tag A7,M5 tag A7⟩
end Cz
namespace Cz
private lemma Pa {K:Type} [Fl K] (x y:K × K × K) (i l t u v w:K) (DU:t≠u) (h₁:(x.1+t,x.2.1+x.1*t,x.2.2+i*t)=(y.1+v,y.2.1+y.1*v,y.2.2+l*v)) (h₂:(x.1+u,x.2.1+x.1*u,x.2.2+i*u)=(y.1+w,y.2.1+y.1*w,y.2.2+l*w)):x=y∧i=l:=by
 rcases x with ⟨a,b,c⟩
 rcases y with ⟨d,e,f⟩
 obtain ⟨h₁a,h₁b,h₁c⟩:=Prod.mk.inj h₁ |>.imp_right Prod.mk.inj;obtain ⟨h₂a,h₂b,h₂c⟩:=Prod.mk.inj h₂ |>.imp_right Prod.mk.inj;dsimp at *
 have iQ:(a-d)*(t-u)=0:=by linear_combination h₁b-h₂b-d*(h₁a-h₂a)
 have lA:(i-l)*(t-u)=0:=by linear_combination h₁c-h₂c-l*(h₁a-h₂a)
 obtain rfl:a=d:=s7.mp ((mul_eq_zero.mp iQ).resolve_right (sub_ne_zero.mpr DU));obtain rfl:i=l:=s7.mp ((mul_eq_zero.mp lA).resolve_right (sub_ne_zero.mpr DU));obtain rfl:t=v:=al h₁a
 exact ⟨by rw [ai h₁b,ai h₁c],rf⟩
private lemma H0 {p n:ℕ} (hn:n ≤ p):Ij (fun j:Fi n=>(j.val:ZM p)) :=by intro j k h;apply Fe;simpa only [Zd (j.isLt.trans_le hn),Zd (k.isLt.trans_le hn)] using cn ZMod.val h
lemma EI:(∀ (G:Type) [Gr G] [Gu G] [Nn G],∃ H:Sg G,H≠⊤∧H.FiniteIndex)→ ∀ (G:Type) [Gr G] [Gu G],GR G:=by
 classical
 intro bj A _ _;apply Group.residuallyFinite_of_forall_exists_finite_monoidHom;intro a ha;by_contra Wv
 have killed (F:Type) [Gr F] [F0 F] (f:A →* F):f a=1 :=by by_contra h;exact Wv ⟨F,ir,ir,f,h⟩
 obtain ⟨n,P,_,_⟩:=GI A;obtain ⟨p,hp,Vg⟩:=ef (max n 32)
 have:Fa p.Prime:=⟨Vg⟩
 have hn:n ≤ p:=(l1 ..).trans hp
 have bz:32 ≤ p:=(le_max_right ..).trans hp
 let V:=ZM p × ZM p × ZM p
 let R:=V × {i:Fi n // P.val i≠1}
 let tag (r:R) (j:Fi 32):V :=
  let x:=r.1
  let t:ZM p:=j.val
  (x.1+t,x.2.1+x.1*t,x.2.2+(r.2.val.val:ZM p)*t)
 let A7 (r:R):Fi 32→ A:=Fin.cases (P.val r.2.val) (fun _=>a)
 have injTag (r:R):Ij (tag r) :=by intro j k h;exact H0 bz (al (cn Prod.fst h))
 have meet (r s:R) (j k u v:Fi 32) (DU:j≠k)
   (h₁:tag r j=tag s u) (h₂:tag r k=tag s v):r=s:=by
  obtain ⟨hx,hi⟩:=Pa r.1 s.1 (r.2.val.val:ZM p) (s.2.val.val:ZM p)
   j.val k.val u.val v.val (fun h=>DU (H0 bz h)) h₁ h₂
  exact Prod.ext hx (Su (H0 hn hi))
 have nonunit (r:R) (j:Fi 32):A7 r j≠1:=by
  cases j using Fin.cases with
  | zero=>exact r.2.property
  | succ k=>exact ha
 obtain ⟨Q,_,_,e,he,jB,jz⟩:=Gx A V R tag A7 injTag meet nonunit
 let origin:V:=(0,0,0)
 have:Nn Q:=⟨⟨e origin a,e origin 1,(he origin).ne ha⟩⟩
 obtain ⟨H,ZN,bk⟩:=bj Q
 have:H.FiniteIndex:=bk
 let f:=MA Q (Q ⧸ H)
 have factor (x:V):f.comp (e x)=1:=by
  apply P.hom_ext;intro i
  by_cases hi:P.val i=1
  ·simp [hi]
  let r:R:=(x,⟨i,hi⟩)
  have h:=cn f (jz r)
  rw [mn,LF,Lr,ma,m9] at h
  have gp:(LK f (Lt fun j:Fi 31 =>
    e (tag r j.succ) (A7 r j.succ))).prod=1:=by
   apply List.prod_eq_one;intro z hz;obtain ⟨y,hy,rfl⟩:=Lm.mp hz;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hy;exact killed _ (f.comp (e (tag r j.succ)))
  rw [gp,mo] at h;simpa [tag,A7,r] using h
 have jC:(⊤:Sg Q) ≤ f.ker:=by
  rw [← jB]
  refine iSup_le fun x q hq=>?_
  obtain ⟨b,rfl⟩:=hq;exact MonoidHom.mem_ker.mpr (DFunLike.congr_fun (factor x) b)
 apply ZN;apply tp;intro q hq;apply H.normalCore_le;rw [Subgroup.normalCore_eq_ker];exact jC hq
end Cz
theorem OMA.solution : type_of% @HyperbolicGroupsResiduallyFinite.hyperbolic_exists_finiteIndex_ne_top := by
  intro h
  obtain ⟨G, inst, hw, hn⟩ := OAI.A5.main
  exact hn (@Cz.EI h G inst (FU.M4 hw))
