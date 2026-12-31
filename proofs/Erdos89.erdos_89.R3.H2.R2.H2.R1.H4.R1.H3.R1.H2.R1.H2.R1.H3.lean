import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
import Mathlib
noncomputable section
open scoped Classical
/- 依据 Liam Price 的 Planar89 源码改编，Apache-2.0。
 -/
open Filter Finset Real EuclideanGeometry NumberField
open scoped Topology ComplexConjugate nonZeroDivisors Pointwise
section
section
open Real
namespace qa
structure Cap (x a:ℝ):Prop where
 nonneg:0≤ x
 le:x≤ exp a
namespace Cap
variable {x y a b:ℝ}
lemma mono (h:Cap x a) (ha:a≤ b):Cap x b:=⟨h.nonneg,h.le.trans (exp_le_exp.mpr ha)⟩
abbrev _root_.pCa:=@qa.Cap.mono
lemma lt (h:Cap x a) (ha:a < b):x < exp b:=h.le.trans_lt (exp_lt_exp.mpr ha)
abbrev _root_.pCc:=@qa.Cap.lt
lemma out (h:Cap x a) (ha:a≤ b):x≤ exp b:=(h.mono ha).le
abbrev _root_.pCb:=@qa.Cap.out
lemma unit (x:ℝ):Cap (exp x) x:=⟨(exp_pos x).le,le_rfl⟩
abbrev _root_.pCe:=@qa.Cap.unit
lemma one:Cap 1 0:=⟨zero_le_one,by simp⟩
abbrev _root_.pCd:=@qa.Cap.one
lemma small (hx:0≤ x) (hx':x≤10^24):Cap x 100:=by
 refine ⟨hx,hx'.trans ?_⟩
 calc
  (10:ℝ)^24≤2^100:=by norm_num
  _≤ exp 1^100:=pow_le_pow_left₀ (by norm_num)
   (by linarith [Real.exp_one_gt_d9]) _
  _=exp 100:=by rw [←Real.exp_nat_mul];norm_num
abbrev _root_.pCm:=@qa.Cap.small
lemma mul (hx:Cap x a) (hy:Cap y b):Cap (x*y) (a+b):=
 ⟨mul_nonneg hx.nonneg hy.nonneg,(mul_le_mul hx.le hy.le hy.nonneg (exp_pos _).le).trans_eq
  (exp_add _ _).symm⟩
abbrev _root_.pCj:=@qa.Cap.mul
lemma pow (hx:Cap x a) (n:ℕ):Cap (x^n) (n*a):=
 ⟨pow_nonneg hx.nonneg _,(pow_le_pow_left₀ hx.nonneg hx.le n).trans_eq (exp_nat_mul _ _).symm⟩
abbrev _root_.pCi:=@qa.Cap.pow
lemma neg (a:ℝ):Cap (exp a)⁻¹ (-a):=by rw [←exp_neg];exact unit _
abbrev _root_.pCf:=@qa.Cap.neg
lemma div (hx:Cap x a) (b:ℝ):Cap (x/exp b) (a-b):=by
 rw [div_eq_mul_inv,sub_eq_add_neg]
 exact hx.mul (neg b)
abbrev _root_.pCg:=@qa.Cap.div
lemma qaU (hx:Cap x a) (b:ℝ) (n:ℕ):Cap (x/exp b^n) (a-n*b):=by
 rw [←Real.exp_nat_mul]
 exact hx.div _
abbrev _root_.pCh:=@qa.Cap.qaU
lemma sqrt (hx:Cap x a):Cap (√x) (a/2):=
 ⟨Real.sqrt_nonneg _,(Real.sqrt_le_sqrt hx.le).trans_eq (Real.exp_half _).symm⟩
abbrev _root_.pCk:=@qa.Cap.sqrt
lemma add (hx:Cap x a) (hy:Cap y b):Cap (x+y) (max a b+1):=by
 refine ⟨add_nonneg hx.nonneg hy.nonneg,?_⟩
 apply (add_le_add (hx.mono (le_max_left a b)).le (hy.mono (le_max_right a b)).le).trans
 rw [←mul_two,Real.exp_add]
 exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_gt_d9]) (exp_pos _).le
abbrev _root_.pCl:=@qa.Cap.add
lemma ceil (hx:Cap x a) (ha:0≤ a):Cap (⌈x⌉₊:ℝ) (a+1):=by
 have h:=hx.add one
 rw [max_eq_left ha] at h
 exact ⟨Nat.cast_nonneg _,(Nat.ceil_lt_add_one hx.nonneg).le.trans h.le⟩
end Cap
end qa
end
section
open NumberField
namespace qa.qe
variable {K:Type} [Field K] [NumberField K]
def emb (σ:K →+* ℂ):𝓞 K →+* ℂ:=σ.comp (algebraMap (𝓞 K) K)
end qa.qe
namespace qa.qe
variable {K:Type} [Field K] [NumberField K]
open scoped nonZeroDivisors
def qh (v:𝓞 K):Ideal (𝓞 K):=Ideal.span {v}
omit [NumberField K] in
@[simp] theorem qH {v:𝓞 K} : qh v≠0 ↔ v≠0:=
 not_congr Ideal.span_singleton_eq_bot
lemma qae (v:𝓞 K) :
  (Ideal.absNorm (qh v):ℝ) = ∏ σ:K →+* ℂ, ‖emb σ v‖:=by
 have he:(Algebra.norm ℚ) (v:K)=algebraMap ℤ ℚ ((Algebra.norm ℤ) v):=
  Algebra.norm_localization (Rₘ:=ℚ) (Sₘ:=K) ℤ ℤ⁰ v
 rw [qh,Ideal.absNorm_span_singleton,←qmv]
 ·have h : ∀ w:InfinitePlace K, ‖emb w.embedding v‖ = w v:=
   fun w=>InfinitePlace.norm_embedding_eq w _
  simp_rw [h]
  rw [InfinitePlace.prod_eq_abs_norm,he]
  simp
 ·intro σ τ h
  change ‖σ v‖ = ‖τ v‖
  rw [h]
  simp
end qa.qe
end
section
open Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
variable {g:qc} {x y z:ℂ} {s:qf} {c:qj} {H R N X K:ℝ} {m:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι] {M:ι→ℕ}
variable {v w γ:ℂ} {a e h:ℝ} {i j:ℕ}
open NumberField qa.qe
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
lemma qba {x:𝓞 L₀} (hx:x≠0):0 < Ideal.absNorm (qh x):=
 Nat.pos_of_ne_zero fun h=>(qH.mpr hx) (Ideal.absNorm_eq_zero_iff.mp h)
namespace qn
open scoped IntermediateField
open NumberField.mixedEmbedding
open scoped NNReal ENNReal
variable {I:Ideal (𝓞 L₀)} {v₁:𝓞 L₀}
def logN (I:Ideal (𝓞 L₀)):=log (Ideal.absNorm I)
def delta (K:Type) [Field K] [NumberField K]:=log |(NumberField.discr K:ℝ)|
def deg (K:Type) [Field K] [NumberField K]:ℝ:=Module.finrank ℚ K
lemma qbu (hi:I≠0):exp (logN I)=Ideal.absNorm I:=
 exp_log (by exact_mod_cast Nat.pos_of_ne_zero (qaZ hi))
lemma qcO (K:Type) [Field K] [NumberField K]:exp (delta K) = |(NumberField.discr K:ℝ)|:=
 exp_log (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero _)))
lemma jY (K:Type) [Field K] [NumberField K]:0 < deg K:=by
 unfold deg
 exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
lemma qaW (σ:L₀ →+* ℂ) (hv:v₁≠0):0 < ‖emb σ v₁‖:=
 norm_pos_iff.mpr (fun e=>hv ((σ.injective.comp (IsFractionRing.injective (𝓞 L₀) L₀))
  (e.trans (map_zero (emb σ)).symm)))
end qn
namespace qn
open scoped IntermediateField
namespace vc
variable {M₀:Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀] {S₀:Finset M₀} {A₀:Submodule ℤ M₀} {b₀:Module.Basis ι ℤ M₀} {x₀ y₀:M₀} {v₀:ι→ M₀}
def vC (S₀:Finset M₀):=Submodule.span ℤ (S₀:Set M₀)
def qoe (S₀:Finset M₀) (x:S₀):vC S₀:=
 ⟨x.val,Submodule.subset_span x.property⟩
lemma spans (S₀:Finset M₀) :
  Submodule.span ℤ (Set.range (qoe S₀)) = ⊤:=by
 apply Submodule.map_injective_of_injective (vC S₀).subtype_injective
 rw [Submodule.map_subtype_top,Submodule.map_span,←Set.range_comp]
 change Submodule.span ℤ (Set.range (Subtype.val:S₀→ M₀))=_
 rw [Subtype.range_val]
 rfl
lemma qqT (b₀:Module.Basis ι ℤ M₀)
  (hg:Module.finrank ℤ (vC S₀)=Module.finrank ℤ M₀) :
  ∃ v:ι→ S₀,b₀.det (fun i=>(v i).val)≠0:=by
 by_contra! h
 let N:=vC S₀
 have he:Module.finrank ℤ N=Fintype.card ι:=hg.trans (Module.finrank_eq_card_basis b₀)
 let bN:=(Module.finBasis ℤ N).reindex (Fintype.equivFinOfCardEq he.symm).symm
 let c:=b₀.det.toMultilinearMap.compLinearMap (M₁:=fun _=>N) (fun _=>N.subtype)
 have hz:c=0:=MultilinearMap.ext_of_span_eq_top
  (γ:=fun _:ι=>S₀) (g:=fun {_} => qoe S₀) (fun _=>spans S₀) h
 have hf:=congrArg (fun f:MultilinearMap ℤ (fun _:ι=>N) ℤ=>f bN) hz
 change b₀.det (Subtype.val ∘ bN)=0 at hf
 let:=N.finiteQuotientOfFreeOfRankEq hg
 have hn:0 < Nat.card (M₀ ⧸ N):=Nat.card_pos
 rw [←Submodule.natAbs_det_basis_change b₀ N bN,hf] at hn
 exact (lt_irrefl _ hn)
lemma qrN (b₀:Module.Basis ι ℤ M₀)
  (hg:Module.finrank ℤ (vC S₀)=Module.finrank ℤ M₀) :
  ∃ v:ι→ M₀,(∀ i,v i∈S₀)∧b₀.det v≠0 ∧
   ∀ i, ∀ x∈S₀, |b₀.det (Function.update v i x)| ≤ |b₀.det v|:=by
 obtain ⟨v,hv⟩:=qqT b₀ hg
 obtain ⟨w,_,hw⟩:=exists_max_image (univ:Finset (ι→ S₀))
  (fun v => |b₀.det (fun i=>(v i).val)|) ⟨v,mem_univ _⟩
 refine ⟨fun i=>(w i).val,fun i=>(w i).property,abs_pos.mp ?_,fun i x hx => ?_⟩
 ·exact (abs_pos.mpr hv).trans_le (hw v (mem_univ _))
 have he:Function.update (fun i=>(w i).val) i x =
   fun j=>(Function.update w i ⟨x,hx⟩ j).val:=by
  ext j
  by_cases h:j=i <;> simp [h]
 rw [he]
 exact hw _ (mem_univ _)
lemma coord (b₀:Module.Basis ι ℤ M₀) (v:ι→ M₀) (a:ι→ℤ) (i:ι) :
  b₀.det (Function.update v i (∑ j,a j • v j))=a i*b₀.det v:=by
 rw [AlternatingMap.map_update_sum,Finset.sum_eq_single i _ (by simp),
  AlternatingMap.map_update_smul,Function.update_eq_self,smul_eq_mul]
 intro j _ h
 rw [AlternatingMap.map_update_smul,
  b₀.det.map_eq_zero_of_eq _ (i:=j) (j:=i) (by simp [h]) h,smul_zero]
lemma qpi (hb:b₀.det v₀≠0):LinearIndependent ℤ v₀:=by
 refine Fintype.linearIndependent_iff.mpr ?_
 intro a ha i
 have he:=coord b₀ v₀ a i
 rw [ha,AlternatingMap.map_update_zero] at he
 exact (mul_eq_zero.mp he.symm).resolve_right hb
def triple (v:ι→ M₀) (i:ι):=(3:ℤ) • v i
lemma qpV (b₀:Module.Basis ι ℤ M₀) (v:ι→ M₀) :
  b₀.det (triple v)=3^Fintype.card ι*b₀.det v:=by
 unfold triple
 rw [AlternatingMap.map_smul_univ _ (fun _=>(3:ℤ)),
  prod_const,card_univ,smul_eq_mul]
lemma qta (hb:b₀.det v₀≠0)
  (h : ∀ i, ∀ x∈S₀, |b₀.det (Function.update v₀ i x)| ≤ |b₀.det v₀|)
  (hx:x₀∈S₀) (hy:y₀∈S₀)
  (hd:x₀-y₀∈Submodule.span ℤ (Set.range (triple v₀))) :
  x₀=y₀:=by
 obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun ℤ).mp hd
 simp only [triple,smul_smul] at hc
 have hz (i:ι):c i=0:=by
  have he:=coord b₀ v₀ (fun j=>c j*3) i
  rw [hc,AlternatingMap.map_update_sub] at he
  have hu:=(abs_sub _ _).trans (add_le_add (h i x₀ hx) (h i y₀ hy))
  rw [he,abs_mul,abs_mul,abs_of_nonneg (by norm_num:(0:ℤ)≤3)] at hu
  by_contra hn
  nlinarith [Int.one_le_abs hn,Int.one_le_abs hb]
 apply sub_eq_zero.mp
 simpa [hz] using hc.symm
lemma qqz {N:Submodule ℤ M₀} (hl:N≤ A₀) (hn:N.toAddSubgroup.index≠0)
  (ha : ∀ x∈S₀,x∈A₀) (he : ∀ x∈S₀, ∀ y∈S₀,x-y∈N→ x=y) :
  S₀.card*A₀.toAddSubgroup.index≤ N.toAddSubgroup.index:=by
 let K:=A₀.toAddSubgroup
 let H:=N.toAddSubgroup
 have eq:=AddSubgroup.relIndex_mul_index (show H≤ K from hl)
 have ht:H.relIndex K≠0:=left_ne_zero_of_mul (eq.symm ▸ hn:H.relIndex K*K.index≠0)
 let:=Nat.finite_of_card_ne_zero (α:=K ⧸ H.addSubgroupOf K) ht
 let f (x:S₀):K:=⟨x.val,ha _ x.property⟩
 have hi:Function.Injective (fun x:S₀=>(↑(f x):K ⧸ H.addSubgroupOf K)):=by
  intro x y hh
  exact Subtype.ext (he _ x.property _ y.property (QuotientAddGroup.eq_iff_sub_mem.mp hh))
 have hu:S₀.card≤ H.relIndex K:=by
  have H₁:=Nat.card_le_card_of_injective _ hi
  rw [Nat.card_eq_fintype_card (α:=S₀),Fintype.card_coe] at H₁
  exact H₁
 exact (Nat.mul_le_mul_right _ hu).trans_eq eq
lemma qrm (h:b₀.det v₀≠0) :
  (Submodule.span ℤ (Set.range v₀)).toAddSubgroup.index=(b₀.det v₀).natAbs:=by
 have he:=Submodule.natAbs_det_basis_change b₀ _ (Module.Basis.span (qpi h))
 have hh:Subtype.val ∘ (Module.Basis.span (qpi h))=v₀:=by
  funext i
  rw [Function.comp_apply,Module.Basis.span_apply]
 rw [hh] at he
 exact he.symm
lemma qsm (b₀:Module.Basis ι ℤ M₀)
  (hg:Module.finrank ℤ (vC S₀)=Module.finrank ℤ M₀)
  (ha : ∀ x∈S₀,x∈A₀) :
  ∃ v:ι→ M₀,(∀ i,v i∈S₀) ∧
   S₀.card*A₀.toAddSubgroup.index≤3^Fintype.card ι*(b₀.det v).natAbs:=by
 obtain ⟨v,hv,hb,h⟩:=qrN b₀ hg
 have:b₀.det (triple v)≠0:=by rw [qpV]; exact mul_ne_zero (by positivity) hb
 have hn:Submodule.span ℤ (Set.range (triple v))≤ A₀:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact A₀.smul_mem _ (ha _ (hv i))
 have hi:=qrm this
 have he:=qqz hn (by rw [hi]; exact Int.natAbs_ne_zero.mpr this) ha
  (fun _ hx _ hy=>qta hb h hx hy)
 rw [hi,qpV,Int.natAbs_mul,Int.natAbs_pow] at he
 exact ⟨v,hv,he⟩
lemma qsn (hm:1≤ m) (hg:Module.finrank ℤ (vC S₀) < Module.finrank ℤ M₀)
  (ha : ∀ x∈S₀,x∈A₀)
  (he : ∀ x∈S₀, ∀ y∈S₀, ∀ z∈A₀,x-y=m • z→ x=y) :
  S₀.card≤ m^(Module.finrank ℤ M₀-1):=by
 let H:=vC S₀
 have hl:H≤ A₀:=Submodule.span_le.mpr (fun x hx=>ha _ hx)
 let K:AddSubgroup H:=(nsmulAddMonoidHom m).range
 have hk:K.index=m^Module.finrank ℤ H:=AddSubgroup.index_range_nsmul _ _
 have hn:K.index≠0:=hk.symm ▸ pow_ne_zero _ (Nat.ne_of_gt hm)
 let:=Nat.finite_of_card_ne_zero (α:=H ⧸ K) hn
 have hi:Function.Injective (fun x:S₀=>(↑(qoe S₀ x):H ⧸ K)):=by
  intro x y h
  obtain ⟨z,hz⟩:=QuotientAddGroup.eq_iff_sub_mem.mp h
  apply Subtype.ext
  apply he _ x.property _ y.property z.val (hl z.property)
  exact congrArg Subtype.val hz.symm
 have he':=Nat.card_le_card_of_injective _ hi
 rw [Nat.card_eq_fintype_card (α:=S₀),Fintype.card_coe] at he'
 exact (show S₀.card≤ K.index from he').trans (hk.le.trans
  (Nat.pow_le_pow_right hm (Nat.le_sub_one_of_lt hg)))
end vc
namespace vc
abbrev Id (K:Type) [Field K]:=K →+* ℂ
def qdP (K:Type) [Field K] [NumberField K] :
  Module.Basis (Id K) ℤ (𝓞 K):=
 (RingOfIntegers.basis K).reindex (Fintype.equivOfCardEq (by
  rw [←Module.finrank_eq_card_basis (RingOfIntegers.basis K),
   RingOfIntegers.rank,Embeddings.card]))
def cols (v:Id L₀→𝓞 L₀):Matrix (Id L₀) (Id L₀) ℂ:=
 Matrix.of fun i σ=>emb σ (v i)
lemma qqG (v:ι→𝓞 L₀) :
  (Algebra.discr ℤ v:ℚ)=Algebra.discr ℚ (fun i=>(v i:L₀)):=by
 have he:(Int.castRingHom ℚ).mapMatrix (Algebra.traceMatrix ℤ v) =
   Algebra.traceMatrix ℚ (fun i=>(v i:L₀)):=by
  ext i j
  change (Algebra.trace ℤ (𝓞 L₀) (v i*v j):ℚ)=_
  rw [qdB,Algebra.traceMatrix_apply,Algebra.traceForm_apply]
  rfl
 rw [Algebra.discr,Algebra.discr,←he,←RingHom.map_det]
 rfl
lemma qcH (v:Id L₀→𝓞 L₀) :
  ‖(cols v).det‖ = ((qdP L₀).det v).natAbs*exp (delta L₀/2):=by
 have ht:=Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ
  (fun i=>(v i:L₀)) (RingHom.equivRatAlgHom L₀ ℂ)
 have hc:=Algebra.discr_of_matrix_vecMul (qdP L₀) ((qdP L₀).toMatrix v)
 rw [Module.Basis.toMatrix_map_vecMul,NumberField.discr_eq_discr,←Module.Basis.det_apply] at hc
 rw [←qqG,hc] at ht
 have hh:(cols v).det^2=(((qdP L₀).det v:ℂ)^2*(NumberField.discr L₀:ℂ)):=by
  simp only [map_intCast,map_mul,map_pow,Int.cast_mul,Int.cast_pow] at ht
  exact ht.symm
 rw [←sq_eq_sq₀ (by positivity) (by positivity), ←norm_pow,hh,
  norm_mul,norm_pow,Complex.norm_intCast,Complex.norm_intCast,
  mul_pow,exp_half,Real.sq_sqrt (exp_pos _).le,qcO]
 simp
end vc
namespace vc
variable {S₀:Finset (𝓞 L₀)} {I:Ideal (𝓞 L₀)} {f:Id L₀→ℝ}
lemma jP {v:Id L₀→𝓞 L₀} (h : ∀ i σ, ‖emb σ (v i)‖ ≤ exp (f σ)) :
  ‖(cols v).det‖ ≤ exp (deg L₀^2 + ∑ σ,f σ):=by
 rw [Matrix.det_apply',exp_add,exp_sum]
 refine (norm_sum_le _ _).trans ?_
 calc
  _ ≤ ∑ _:Equiv.Perm (Id L₀), ∏ σ,exp (f σ):=by
   refine sum_le_sum fun σ _ => ?_
   have hs : ‖((Equiv.Perm.sign σ:ℤ):ℂ)‖ = 1:=by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
   rw [norm_mul,hs,one_mul,norm_prod]
   exact prod_le_prod (fun _ _=>norm_nonneg _) fun i _=>h _ _
  _≤_:=by
   rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm,Embeddings.card]
   gcongr
   refine (Nat.cast_le.mpr (Nat.factorial_le_pow _)).trans ?_
   rw [Nat.cast_pow]
   have hp:deg L₀≤ exp (deg L₀):=by linarith [add_one_le_exp (deg L₀)]
   exact (pow_le_pow_left₀ (jY L₀).le hp _).trans_eq (by rw [←exp_nat_mul,sq]; rfl)
def qbR (I:Ideal (𝓞 L₀)) (S₀:Finset (𝓞 L₀)) (f:Id L₀→ℝ):=
 ∀ x∈S₀,x∈I ∧ ∀ σ, ‖emb σ x‖ ≤ exp (f σ)
set_option maxHeartbeats 1600000 in
lemma qqi (hi:I≠0) (hs:qbR I S₀ f) (hx : ∑ σ,f σ≤ logN I+X)
  (h:Module.finrank ℤ (vC S₀)=Module.finrank ℤ (𝓞 L₀)) :
  (S₀.card:ℝ)≤ exp (X+deg L₀^2+2*deg L₀ - delta L₀/2):=by
 obtain ⟨v,hv,hc⟩:=qsm (qdP L₀) h (A₀:=I.restrictScalars ℤ)
  (fun x hx=>(hs _ hx).1)
 rw [Embeddings.card] at hc
 have hp:(S₀.card:ℝ)*Ideal.absNorm I ≤
   3^Module.finrank ℚ L₀*((qdP L₀).det v).natAbs:=by
  rw [Ideal.absNorm_apply]
  exact_mod_cast hc
 have hb:=jP (v:=v) (fun i σ=>(hs _ (hv i)).2 σ)
 have h3:(3:ℝ)^Module.finrank ℚ L₀≤ exp (2*deg L₀):=by
  refine (pow_le_pow_left₀ (by norm_num) (show (3:ℝ)≤ exp 2 by
   linarith [add_one_le_exp 2]) _).trans_eq ?_
  rw [←exp_nat_mul,mul_comm]; rfl
 apply le_of_mul_le_mul_right _ (exp_pos (logN I))
 apply le_of_mul_le_mul_right _ (exp_pos (delta L₀/2))
 calc
  _≤3^Module.finrank ℚ L₀ * ‖(cols v).det‖:=by
   rw [qcH,←mul_assoc,qbu hi]
   exact mul_le_mul_of_nonneg_right hp (exp_pos _).le
  _≤ exp (2*deg L₀)*exp (deg L₀^2 + ∑ σ,f σ):=
   mul_le_mul h3 hb (norm_nonneg _) (exp_pos _).le
  _≤_:=by simp only [←exp_add,exp_le_exp]; linarith
lemma qsa {v:𝓞 L₀} (hv:v≠0) (hi:v∈I) :
  (Ideal.absNorm I:ℝ) ≤ ∏ σ:Id L₀, ‖emb σ v‖:=by
 rw [←qae]
 apply Nat.cast_le.mpr
 exact Nat.le_of_dvd (qd.qba hv) (map_dvd _ (Ideal.dvd_span_singleton.mpr hi))
set_option maxHeartbeats 1600000 in
lemma qsZ (hi:I≠0) (hs:qbR I S₀ f) (hx : ∑ σ,f σ≤ logN I+X)
  (hm:3*exp (X/deg L₀)≤ m) (x:𝓞 L₀) (h₁:x∈S₀) (y:𝓞 L₀) (h₂:y∈S₀)
  (z:𝓞 L₀) (hz:z∈I) (he:x-y=m • z):x=y:=by
 by_contra hne
 have hz':z≠0:=by rintro rfl; exact hne (sub_eq_zero.mp (by simpa using he))
 have hu (σ:Id L₀):exp (X/deg L₀) * ‖emb σ z‖ < exp (f σ):=by
  have ht:=(norm_sub_le (emb σ x) (emb σ y)).trans
   (add_le_add ((hs _ h₁).2 σ) ((hs _ h₂).2 σ))
  rw [←map_sub,he,nsmul_eq_mul,map_mul,map_natCast,norm_mul,Complex.norm_natCast] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right hm (norm_nonneg (emb σ z)),exp_pos (f σ)]
 have ht:=prod_lt_prod_of_nonempty (s:=univ)
  (fun σ _=>mul_pos (exp_pos (X/deg L₀)) (qaW σ hz')) (fun σ _=>hu σ) univ_nonempty
 rw [prod_mul_distrib,prod_const,card_univ,Embeddings.card,←exp_nat_mul,←exp_sum,
  show (Module.finrank ℚ L₀:ℝ)=deg L₀ from rfl,mul_div_cancel₀ _ (jY L₀).ne'] at ht
 have hh:=ht.trans_le (exp_le_exp.mpr hx)
 rw [exp_add,qbu hi,mul_comm _ (exp X)] at hh
 exact hh.not_ge (mul_le_mul_of_nonneg_left (qsa hz' hz) (exp_pos _).le)
set_option maxHeartbeats 1600000 in
lemma qgS (hi:I≠0) (hs:qbR I S₀ f) (hx : ∑ σ,f σ≤ logN I+X)
  (hl:deg L₀*delta L₀/2≤ X) :
  (S₀.card:ℝ)≤ exp (X+deg L₀^2+2*deg L₀ - delta L₀/2):=by
 rcases (vC S₀).finrank_le.eq_or_lt with hh|hh
 ·exact qqi hi hs hx hh
 have hd:=jY L₀
 have hd':1≤ Module.finrank ℚ L₀:=Module.finrank_pos
 have hx':delta L₀/2≤ X/deg L₀:=(le_div_iff₀ hd).mpr (by linarith)
 have he:=one_le_exp (le_trans (div_nonneg (jq.qbV L₀) (by norm_num)) hx')
 let m:=⌈3*exp (X/deg L₀)⌉₊
 have hm:3*exp (X/deg L₀)≤ m:=Nat.le_ceil _
 have hm':1≤ m:=by exact_mod_cast (show (1:ℝ)≤ m by linarith)
 have hk:(m:ℝ)≤ exp (2+X/deg L₀):=by
  have hu:(4:ℝ)≤ exp 2:=by
   rw [show (2:ℝ)=1+1 by norm_num,exp_add]; nlinarith [add_one_le_exp 1]
  rw [exp_add]
  exact (Nat.ceil_lt_add_one (by positivity:0≤3*exp (X/deg L₀))).le.trans
   (by linarith only [he,mul_le_mul_of_nonneg_right hu (exp_pos (X/deg L₀)).le])
 have hb:=qsn hm' hh (A₀:=I.restrictScalars ℤ) (fun x hx=>(hs _ hx).1)
  (qsZ hi hs hx hm)
 rw [RingOfIntegers.rank] at hb
 refine (Nat.cast_le.mpr hb).trans ?_
 rw [Nat.cast_pow]
 refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hk _).trans ?_
 rw [←exp_nat_mul,Nat.cast_sub hd',Nat.cast_one,exp_le_exp]
 change (deg L₀-1)*(2+X/deg L₀)≤_
 linarith only [mul_div_cancel₀ X hd.ne',hx',sq_nonneg (deg L₀)]
end vc
end qn
end qa.qd
end
end
open qa.qd.qn
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3:=by
 intro K _ _ I S f X _ _ hi hs hx hl
 exact vc.qgS (L₀:=K) (I:=I) (S₀:=S) (f:=f) (X:=X) hi hs hx hl
end
